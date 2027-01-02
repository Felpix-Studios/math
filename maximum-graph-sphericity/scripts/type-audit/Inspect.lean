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
  if kind != "DEFINITION" && !(← equal env t (mkSort .zero)) then
    throw <| IO.userError s!"{n} is not a proposition"
  for candidate in [reference, control] do
    unless ← equal env t (← checkType env candidate) do
      throw <| IO.userError s!"reference has the wrong type for {n}"
  unless ← equal env actual reference do throw <| IO.userError s!"mismatch at {n}"
  if ← equal env actual control then throw <| IO.userError s!"accepted a changed version of {n}"
  IO.println s!"{kind}\t{n}\tMATCH\tREJECTED"

/-! ## Definitions and theorem types -/

private def endpoints := [
  (`EndStatement.Space, `Reference.Point, `Reference.extraAxis),
  (`EndStatement.Represents, `Reference.closed, `Reference.openEdge),
  (`EndStatement.Strict, `Reference.strict, `Reference.weakNonedge),
  (`EndStatement.sphericity, `Reference.dim, `Reference.collisions),
  (`EndStatement.bound, `Reference.answer, `Reference.shifted),
  (`EndStatement.biclique, `Reference.bipartite, `Reference.twoCliques),
  (`EndStatement.Maximum, `Reference.largest, `Reference.skipTwo),
  (`EndStatement.Balanced, `Reference.balanced, `Reference.roundDown),
  (`EndStatement.Universal, `Reference.universal, `Reference.closedOnly),
  (`EndStatement.Code, `Reference.signed, `Reference.absolute),
  (`EndStatement.OddBound, `Reference.odd, `Reference.allowTie),
  (`EndStatement.Projection, `Reference.projection, `Reference.largerCap)]

private def compareDefs (env : Environment) (data : ModuleData)
    (tests : List (Name × Name × Name)) : IO Unit := do
  for (n, ref, wrong) in tests do
    let .defnInfo _ ← lookup data n | throw <| IO.userError s!"expected a definition at {n}"
    compareWithControl env "DEFINITION" n (mkConst n) (mkConst ref) (mkConst wrong)

private def claims := [
  (`GraphSphericity.maximum, `EndStatement.Maximum,
    `Reference.largest, `Reference.skipTwo),
  (`GraphSphericity.balanced, `EndStatement.Balanced,
    `Reference.balanced, `Reference.roundDown),
  (`GraphSphericity.universal, `EndStatement.Universal,
    `Reference.universal, `Reference.closedOnly),
  (`GraphSphericity.theorem_1_1, `PaperStatements.Theorem_1_1,
    `Reference.formula, `Reference.wrongRounding),
  (`GraphSphericity.theorem_1_2, `PaperStatements.Theorem_1_2,
    `Reference.odd, `Reference.allowTie),
  (`GraphSphericity.strict_iff, `PaperStatements.StrictEquivalence,
    `Reference.equivalence, `Reference.oneWay),
  (`GraphSphericity.attainment, `PaperStatements.Attainment,
    `Reference.least, `Reference.noStrictWitness),
  (`GraphSphericity.upper, `PaperStatements.Upper,
    `Reference.allStrict, `Reference.allClosed),
  (`GraphSphericity.lower, `PaperStatements.Lower,
    `Reference.minimum, `Reference.oneLess),
  (`GraphSphericity.extension, `PaperStatements.Extension,
    `Reference.induced, `Reference.subgraph),
  (`GraphSphericity.lemma_3_1, `PaperStatements.Lemma_3_1,
    `Reference.move, `Reference.positiveTime),
  (`GraphSphericity.lemma_3_2, `PaperStatements.Lemma_3_2,
    `Reference.reduce, `Reference.dropTwo),
  (`GraphSphericity.code_dimension, `PaperStatements.CodeDimension,
    `Reference.axes, `Reference.floorAxes),
  (`GraphSphericity.one_vertex, `PaperStatements.OneVertex,
    `Reference.single, `Reference.oneAxis),
  (`GraphSphericity.lemma_2_1, `PaperStatements.Lemma_2_1,
    `Reference.pairCriterion, `Reference.zeroDisplacement),
  (`GraphSphericity.lemma_4_1, `PaperStatements.Lemma_4_1,
    `Reference.pairLoss, `Reference.changedBaseline),
  (`GraphSphericity.weighted_cut, `PaperStatements.WeightedCut,
    `Reference.halving, `Reference.thirds),
  (`GraphSphericity.dichotomy, `PaperStatements.Dichotomy,
    `Reference.dichotomy, `Reference.boundaryShort)]

def main (args : List String) : IO Unit := do
  let [specFile, endFile, paperFile, proofFile, imports] := args
    | throw <| IO.userError "expected four objects and the root imports"
  initSearchPath (← findSysroot)
  let spec ← readObject specFile [`Mathlib]
  let stmt ← readObject endFile [`Mathlib.Analysis.InnerProductSpace.PiL2,
    `Mathlib.Combinatorics.SimpleGraph.Basic]
  let paper ← readObject paperFile [`EndStatement]
  let proof ← readObject proofFile ((imports.splitOn ",").map String.toName)
  let mut env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0) (loadExts := false)
  for data in [spec, stmt, paper] do
    env ← restore env data
  compareDefs env stmt endpoints
  for (n, statement, ref, wrong) in claims do
    let .thmInfo t ← lookup proof n | throw <| IO.userError s!"{n} is not a theorem"
    unless ← equal env t.type (mkConst statement) do
      throw <| IO.userError s!"{n} disagrees with {statement}"
    compareWithControl env "THEOREM" n t.type (mkConst ref) (mkConst wrong)
  IO.println s!"END\t{claims.length}\t{endpoints.length}"
