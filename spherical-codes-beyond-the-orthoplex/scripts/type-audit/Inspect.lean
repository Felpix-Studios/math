import Lean.CoreM
import Lean.Replay

/-!
# Comparing the compiled public statements with an independent reference

Only the library, reference and statement declarations enter the
comparison environment. The root object's proof terms are checked by
the separate all-module kernel replay.
-/
open Lean

private def readObject (file : String) (imports : List Name) : IO ModuleData := do
  let (data, _) ← readModuleData file
  unless data.imports.map (·.module) == (`Init :: `Init :: imports).toArray &&
      data.constNames.size == data.constants.size && !data.isModule do
    throw <| IO.userError s!"unexpected imports or declaration table in {file}"
  return data

private def restore (env : Environment) (data : ModuleData) : IO Environment := do
  let mut entries : Std.HashMap Name ConstantInfo := {}
  for name in data.constNames, item in data.constants do
    if entries.contains name || name != item.name || item.isAxiom || item.isUnsafe then
      throw <| IO.userError s!"unexpected statement declaration {name}"
    entries := entries.insert name item
  env.replay entries

private def lookup (data : ModuleData) (n : Name) : IO ConstantInfo := do
  let #[c] := data.constants.filter (fun c => c.name == n)
    | throw <| IO.userError s!"expected a single declaration named {n}"
  unless c.levelParams.isEmpty do throw <| IO.userError s!"unexpected universe parameters on {n}"
  return c

private def checkType (env : Environment) (e : Expr) : IO Expr := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then throw <| IO.userError "open expression"
  let .ok t := Kernel.check env {} e | throw <| IO.userError "ill-typed expression"
  return t

private def equal (env : Environment) (a b : Expr) : IO Bool := do
  let .ok value := Kernel.isDefEq env {} a b | throw <| IO.userError "kernel comparison failed"
  return value

private def compareWithControl (env : Environment) (kind : String) (n : Name)
    (actual reference control : Expr) : IO Unit := do
  let t ← checkType env actual
  if kind == "THEOREM" && !(← equal env t (mkSort .zero)) then
    throw <| IO.userError s!"{n} is not a proposition"
  for candidate in [reference, control] do
    unless ← equal env t (← checkType env candidate) do
      throw <| IO.userError s!"reference has the wrong type for {n}"
  unless ← equal env actual reference do throw <| IO.userError s!"mismatch at {n}"
  if ← equal env actual control then throw <| IO.userError s!"accepted a changed version of {n}"
  IO.println s!"{kind}\t{n}\tMATCH\tREJECTED"

/-! ## Package-specific comparisons -/

private def pairName := `EndStatement.StochasticPair
private def pair := mkConst pairName

private def isField (parent : Name) (index : Nat) : Expr → Bool
  | .lam _ _ body _ => isField parent index body
  | .proj n i (.bvar 0) => n == parent && i == index
  | _ => false

/-- Check the actual projections, including the distinction between the
paired and unpaired counts. No derived array enters the reference. -/
private def finiteData (paper : ModuleData) : IO Expr := do
  let inputs : Array (Name × Option Nat) := #[
    (`SC.Pairing, none), (`SC.Pairing.e, some 0),
    (`SC.Projected, none), (`SC.Projected.R, some 0),
    (`SC.Limit.Sample, none), (`SC.Limit.Sample.d, some 0), (`SC.Limit.Sample.s, some 1),
    (`SC.Limit.Sample.x, some 2), (`SC.Limit.Sample.m, some 4), (`SC.Limit.Sample.b, some 5),
    (`SC.Limit.Sample.p, some 6), (`SC.Limit.Sample.Y, some 7), (`SC.Limit.Sample.mk, none)]
  for (n, field) in inputs do
    if let some i := field then
      let .defnInfo f ← lookup paper n | throw <| IO.userError s!"missing projection {n}"
      unless isField n.getPrefix i f.value do throw <| IO.userError s!"wrong projection {n}"
  return mkAppN (mkConst `Reference.Kernels.Data.mk) (inputs.map fun (n, _) => mkConst n)

private def constructors := [
  (pairName, 5, 11, `Reference.stochastic, `Reference.wrongForm),
  (`SC.Pairing, 6, 5, `Reference.Kernels.pairing, `Reference.Kernels.strictPairing),
  (`SC.Projected, 8, 15, `Reference.Kernels.projected, `Reference.Kernels.largerLoss),
  (`SC.Limit.Sample, 1, 8, `Reference.Kernels.sample, `Reference.Kernels.smallerRadius)]

private def compareConstructors (env : Environment) (stmt paper : ModuleData) (data : Expr) :
    IO Unit := do
  for (n, params, fields, ref, wrong) in constructors do
    let src := if n == pairName then stmt else paper
    let .inductInfo p ← lookup src n | throw <| IO.userError s!"expected a structure {n}"
    let ctor := n.str "mk"
    unless p.ctors == [ctor] && p.numParams == params && p.numIndices == 0 &&
        p.all == [n] && !p.isRec do
      throw <| IO.userError s!"unexpected structure shape {n}"
    let .ctorInfo c ← lookup src ctor | throw <| IO.userError s!"missing constructor {ctor}"
    let level := if n == pairName then Level.zero else Level.one
    unless c.induct == n && c.numFields == fields &&
        (← equal env (← checkType env c.type) (mkSort level)) do
      throw <| IO.userError s!"unexpected structure fields or sort {n}"
    let arg := if n == pairName then pair else data
    compareWithControl env "CONSTRUCTOR" ctor c.type (mkApp (mkConst ref) arg)
      (mkApp (mkConst wrong) arg)

private def definitions (data : Expr) := [
  (`EndStatement.ρ, `Reference.rho, `Reference.unsigned, #[]),
  (`SC.Capacity.excess, `Reference.extra, `Reference.short, #[]),
  (`SC.Capacity.boundary, `Reference.threshold, `Reference.raised, #[]),
  (`PaperStatements.Interval.Acts, `Reference.Kernels.acts, `Reference.Kernels.transpose, #[]),
  (`PaperStatements.Interval.Admissible, `Reference.Kernels.admissible, `Reference.Kernels.wrongRank, #[]),
  (`PaperStatements.Interval.OperatorLimit, `Reference.Kernels.operatorLimit, `Reference.Kernels.adjointLimit, #[]),
  (`PaperStatements.Interval.WeakLimit, `Reference.Kernels.weak, `Reference.Kernels.oneTest, #[]),
  (`PaperStatements.Interval.trace, `Reference.Kernels.trace, `Reference.Kernels.infimum, #[]),
  (`PaperStatements.Interval.OnCell, `Reference.Kernels.value, `Reference.Kernels.swapped, #[]),
  (`PaperStatements.Interval.Reciprocal, `Reference.Kernels.reciprocal, `Reference.Kernels.slack, #[]),
  (`PaperStatements.Interval.Grid, `Reference.Kernels.grid, `Reference.Kernels.reversedMixed, #[data])]

private def claims (data : Expr) := [
  (`SphericalCodes.theorem_1_1, `Reference.exact, `Reference.earlier, #[]),
  (`SphericalCodes.all_orders_no_log, `Reference.purePower, `Reference.slower, #[]),
  (`SphericalCodes.theorem_1_2, `Reference.paired, `Reference.strictAtOne, #[]),
  (`SphericalCodes.theorem_1_3, `Reference.transition, `Reference.shifted, #[]),
  (`SphericalCodes.corollary_1_4, `Reference.profile, `Reference.floorProfile, #[]),
  (`SphericalCodes.theorem_3_1, `Reference.classification, `Reference.wrongGram, #[pair]),
  (`SphericalCodes.proposition_3_4, `Reference.matching, `Reference.loose, #[]),
  (`SphericalCodes.proposition_3_6, `Reference.stability, `Reference.wrongCoefficient, #[]),
  (`SphericalCodes.stability_sharp, `Reference.sharpStability, `Reference.changedStability, #[]),
  (`SphericalCodes.proposition_4_1, `Reference.reciprocalMatrix, `Reference.changedMatrix, #[pair]),
  (`SphericalCodes.corollary_4_2, `Reference.simultaneous, `Reference.changedError, #[]),
  (`SphericalCodes.proposition_4_3, `Reference.supportTest, `Reference.changedSupport, #[pair]),
  (`SphericalCodes.lemma_5_1, `Reference.Kernels.projection, `Reference.Kernels.relaxed, #[data]),
  (`SphericalCodes.theorem_6_1_interval, `Reference.Kernels.limits, `Reference.Kernels.evenDimensions, #[data]),
  (`SphericalCodes.theorem_6_1_minimum, `Reference.kernelMinimum, `Reference.extraNullity, #[]),
  (`SphericalCodes.theorem_7_1_interval, `Reference.Kernels.first, `Reference.Kernels.doubleMixed, #[]),
  (`SphericalCodes.corollary_7_2_interval, `Reference.Kernels.equalCells, `Reference.Kernels.halfTrace, #[pair]),
  (`SphericalCodes.theorem_7_3_interval, `Reference.Kernels.sharp, `Reference.Kernels.halfGap, #[data]),
  (`SphericalCodes.theorem_8_1, `Reference.pairing, `Reference.latePairing, #[]),
  (`SphericalCodes.proposition_10_1, `Reference.Kernels.full, `Reference.Kernels.roundDown, #[data]),
  (`SphericalCodes.corollary_10_3, `Reference.lower, `Reference.weakLower, #[]),
  (`SphericalCodes.antipodal_absolute, `Reference.absolute, `Reference.changedAbsolute, #[]),
  (`SphericalCodes.proposition_11_1, `Reference.affine, `Reference.wrongHeight, #[]),
  (`SphericalCodes.unpaired_example, `Reference.unpaired, `Reference.changedUnpaired, #[]),
  (`SphericalCodes.corollary_12_1, `Reference.jumps, `Reference.single, #[pair]),
  (`SphericalCodes.corollary_12_2, `Reference.growing, `Reference.halfSize, #[]),
  (`SphericalCodes.kappa_two_interval, `Reference.kappaTwo, `Reference.changedTwo, #[]),
  (`SphericalCodes.antipodal_minimum_interval, `Reference.antipodal, `Reference.changedAntipodal, #[]),
  (`SphericalCodes.lemma_A_1, `Reference.path, `Reference.changedPath, #[]),
  (`SphericalCodes.lemma_A_2, `Reference.balanced, `Reference.changedBalance, #[])]

def main (args : List String) : IO Unit := do
  let [specFile, endFile, paperFile, proofFile, imports] := args
    | throw <| IO.userError "expected four objects and the root imports"
  initSearchPath (← findSysroot)
  let spec ← readObject specFile [`Mathlib]
  let stmt ← readObject endFile [`Mathlib.Algebra.IsPrimePow,
    `Mathlib.Analysis.InnerProductSpace.PiL2, `Mathlib.Analysis.SpecialFunctions.Pow.Real,
    `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent, `Mathlib.LinearAlgebra.Matrix.Symmetric,
    `Mathlib.Analysis.InnerProductSpace.Positive, `Mathlib.MeasureTheory.Function.L2Space,
    `Mathlib.MeasureTheory.Measure.Lebesgue.Basic, `Mathlib.LinearAlgebra.Matrix.Circulant]
  let paper ← readObject paperFile [`EndStatement]
  let proof ← readObject proofFile ((imports.splitOn ",").map String.toName)
  let mut env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0) (loadExts := false)
  for data in [spec, stmt, paper] do
    env ← restore env data
  let data ← finiteData paper
  let _ ← checkType env data
  compareConstructors env stmt paper data
  let defs := definitions data
  let targets := claims data
  for (n, ref, wrong, params) in defs do
    compareWithControl env "DEFINITION" n (mkConst n)
      (mkAppN (mkConst ref) params) (mkAppN (mkConst wrong) params)
  for (n, ref, wrong, params) in targets do
    let .thmInfo t ← lookup proof n | throw <| IO.userError s!"{n} is not a theorem"
    compareWithControl env "THEOREM" n t.type
      (mkAppN (mkConst ref) params) (mkAppN (mkConst wrong) params)
  IO.println s!"END\t{targets.length}\t{defs.length}\t{constructors.length}"
