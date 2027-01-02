import SphericalCodes.Fixed.Setup
import EndStatement

/-!
# Repeating finite tables

Replace each atom by a regular simplex in a fresh orthogonal space.
The simplex contributes exactly the negative of the signed diagonal
term in the table. Its size can be rounded independently at each atom.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module Finset EndStatement
namespace SC.Fixed

section Simplex

variable {I : Type} [Fintype I] (q : I → ℕ)

abbrev Copies := Σ i, Fin (q i)

def blockSum : EuclideanSpace ℝ (Copies q) →ₗ[ℝ] (I → ℝ) where
  toFun x i := ∑ j : Fin (q i), x ⟨i, j⟩
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' r x := by ext; simp [mul_sum]

private def mean (i : I) : EuclideanSpace ℝ (Copies q) :=
  (q i : ℝ)⁻¹ • ∑ j : Fin (q i), EuclideanSpace.single (ι := Copies q) ⟨i,j⟩ (1 : ℝ)

omit [Fintype I] in
private lemma mean_apply (i : I) (k : Copies q) :
    mean q i k = if k.1 = i then (q i : ℝ)⁻¹ else 0 := by
  rcases k with ⟨l,k⟩
  by_cases h : l = i
  · subst l
    simp [mean, Pi.single_apply]
  · simp [mean, h]

omit [Fintype I] in
private lemma blockSum_mean (hq : ∀ i, 0 < q i) (i l : I) :
    blockSum q (mean q i) l = if l = i then 1 else 0 := by
  change (∑ j : Fin (q l), mean q i ⟨l,j⟩) = _
  by_cases h : l = i
  · subst l
    have hi : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
    simp [mean_apply, hi]
  · simp [mean_apply, h]

lemma blockSum_rank (hq : ∀ i, 0 < q i) :
    Fintype.card I + finrank ℝ (blockSum q).ker = Fintype.card (Copies q) := by
  have hu : (blockSum q).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨∑ i, x i • mean q i, ?_⟩
    ext l
    simp [map_sum, map_smul, Finset.sum_apply, blockSum_mean q hq]
  have he := (blockSum q).finrank_range_add_finrank_ker
  rw [hu] at he
  simpa using he

private def simplex (hq : ∀ i, 0 < q i) (k : Copies q) : (blockSum q).ker :=
  ⟨EuclideanSpace.single k 1 - mean q k.1, by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    ext l
    rw [blockSum_mean q hq]
    rcases k with ⟨i,j⟩
    change (∑ z : Fin (q l), EuclideanSpace.single (ι := Copies q) ⟨i,j⟩ (1 : ℝ) ⟨l,z⟩) = _
    by_cases h : l = i
    · subst l; simp
    · simp [h]⟩

private lemma mean_orthogonal (i : I) (v : (blockSum q).ker) :
    ⟪mean q i, (v : EuclideanSpace ℝ (Copies q))⟫ = 0 := by
  have h : (∑ j : Fin (q i), v.val ⟨i,j⟩) = 0 :=
    congrFun (LinearMap.mem_ker.mp v.property) i
  rw [mean, real_inner_smul_left, sum_inner]
  simp [EuclideanSpace.inner_single_left, h]

private lemma simplex_inner (hq : ∀ i, 0 < q i) (k l : Copies q) :
    ⟪simplex q hq k, simplex q hq l⟫ =
      (if k = l then 1 else 0) - if k.1 = l.1 then (q l.1 : ℝ)⁻¹ else 0 := by
  rw [Submodule.coe_inner]
  change ⟪EuclideanSpace.single k (1 : ℝ) - mean q k.1, (simplex q hq l).val⟫ = _
  rw [inner_sub_left, mean_orthogonal, sub_zero, EuclideanSpace.inner_single_left]
  simp [simplex, mean_apply]

end Simplex

namespace Table

variable {h : ℕ} {c : ℝ} (T : Table h c)

lemma sizes (hh : 0 < h) (d : ℕ) (hd : 2 * Fintype.card T.I < d) :
    ∃ q : T.I → ℕ, (∀ i, 0 < q i) ∧ (∑ i, q i) = d + h ∧
      ∀ i, (d - 2 * (Fintype.card T.I : ℝ)) * T.p i ≤ (q i : ℝ) - 1 := by
  let D : ℝ := d - 2 * (Fintype.card T.I : ℝ)
  have hD : 0 < D := sub_pos.mpr (by exact_mod_cast hd)
  let f (i : T.I) := ⌊D * T.p i⌋₊ + 2
  have hsum : ∑ i, f i ≤ d := by
    have aux : ∀ i, (f i : ℝ) ≤ D * T.p i + 2 := by
      intro i
      have := Nat.floor_le (mul_nonneg hD.le (T.pos i).le)
      simp [f, this]
    have hle : (∑ i, (f i : ℝ)) ≤ d := calc
      _ ≤ ∑ i, (D * T.p i + 2) := sum_le_sum fun i _ => aux i
      _ = D * (∑ i, T.p i) + (Fintype.card T.I : ℝ) * 2 := by
          simp [sum_add_distrib, mul_sum]
      _ ≤ d := by nlinarith [mul_le_mul_of_nonneg_left T.mass hD.le, show D = _ from rfl]
    exact_mod_cast hle
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T.I from
    lt_of_lt_of_le (by omega) T.dim)
  let r := d + h - ∑ i, f i
  let q (i : T.I) := f i + if i = j then r else 0
  refine ⟨q, fun i => by simp [q, f], ?_, ?_⟩
  · simp [q, sum_add_distrib, r]; omega
  · intro i
    have hi : (f i : ℝ) ≤ q i := Nat.cast_le.mpr (Nat.le_add_right _ _)
    simp only [f, Nat.cast_add, Nat.cast_ofNat] at hi
    change D * T.p i ≤ _
    linarith [Nat.lt_floor_add_one (D * T.p i)]

abbrev Ambient (q : T.I → ℕ) := WithLp 2 (T.V × (blockSum q).ker)

def repeatPoint {q : T.I → ℕ} (hq : ∀ i, 0 < q i)
    (k : Copies q) (a : Bool) : T.Ambient q :=
  WithLp.toLp 2 (T.x k.1 a,
    (sign a * Real.sqrt ((q k.1 : ℝ) / T.p k.1)) • simplex q hq k)

private lemma repeat_inner {q : T.I → ℕ} (hq : ∀ i, 0 < q i)
    (k l : Copies q) (a b : Bool) :
    ⟪T.repeatPoint hq k a, T.repeatPoint hq l b⟫ =
      ⟪T.x k.1 a, T.x l.1 b⟫ +
      (if k = l then sign a * sign b * (q k.1 : ℝ) / T.p k.1 else 0) -
      (if k.1 = l.1 then sign a * sign b / T.p k.1 else 0) := by
  change ⟪T.x k.1 a, T.x l.1 b⟫ + ⟪(sign a * Real.sqrt ((q k.1 : ℝ) / T.p k.1)) •
    simplex q hq k, (sign b * Real.sqrt ((q l.1 : ℝ) / T.p l.1)) • simplex q hq l⟫ = _
  have hsml (x y : (blockSum q).ker) (r s : ℝ) :
      ⟪r • x, s • y⟫ = r * (s * ⟪x, y⟫) := by
    exact (real_inner_smul_left x (s • y) r).trans
      (congrArg (r * ·) (real_inner_smul_right x y s))
  rw [hsml, simplex_inner]
  by_cases he : k.1 = l.1
  · have hq' : (0 : ℝ) < q k.1 := by exact_mod_cast hq _
    have hs := Real.sq_sqrt (div_nonneg hq'.le (T.pos k.1).le)
    have hp := T.pos k.1
    simp only [← he, ite_true]
    by_cases hkl : k = l
    · simp only [if_pos hkl]
      generalize Real.sqrt _ = v at *
      field_simp at hs ⊢
      linear_combination (sign a * sign b * (q k.1 - 1 : ℝ)) * hs
    · simp only [if_neg hkl]
      generalize Real.sqrt _ = v at *
      field_simp at hs ⊢
      linear_combination -(sign a * sign b) * hs
  · have hkl : k ≠ l := fun e => he (congrArg Sigma.fst e)
    simp [he, hkl]

lemma repeat_offdiag {q : T.I → ℕ} (hq : ∀ i, 0 < q i)
    (k l : Copies q) (a b : Bool) (hne : (k,a) ≠ (l,b)) :
    ⟪T.repeatPoint hq k a, T.repeatPoint hq l b⟫ ≤ c := by
  rw [repeat_inner]
  have h : (if k = l then sign a * sign b * (q k.1 : ℝ) / T.p k.1 else 0) ≤ 0 := by
    split_ifs with e
    · subst l
      have hab : sign a * sign b = -1 := by
        cases a <;> cases b <;> simp_all [sign]
      rw [hab, neg_one_mul, neg_div]
      exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (T.pos _).le)
    · exact le_rfl
  linarith [T.bound k.1 l.1 a b]

lemma repeat_self {q : T.I → ℕ} (hq : ∀ i, 0 < q i) (D : ℝ)
    (hD : ∀ i, D * T.p i ≤ (q i : ℝ) - 1)
    (k : Copies q) (a : Bool) : D ≤ ⟪T.repeatPoint hq k a, T.repeatPoint hq k a⟫ := by
  rw [repeat_inner, if_pos rfl, if_pos rfl, sign_sq, one_mul]
  have h := (le_div_iff₀ (T.pos k.1)).mpr (hD k.1)
  rw [sub_div] at h
  linarith [real_inner_self_nonneg (x := T.x k.1 a)]

end Table

private lemma normalize {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype I] (x : I → V) {n d : ℕ} {c D : ℝ}
    (hd : finrank ℝ V ≤ d) (hn : Fintype.card I = n)
    (hc : 0 ≤ c) (hD : 0 < D)
    (hself : ∀ i, D ≤ ⟪x i, x i⟫) (hoff : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ c) :
    Feasible d n (c / D) := by
  let S := Space (d - finrank ℝ V)
  let P := WithLp 2 (V × S)
  have hdim : finrank ℝ P = d := by
    rw [(WithLp.linearEquiv 2 ℝ (V × S)).finrank_eq, Module.finrank_prod]
    simp [S, Space, hd]
  let e := (Fintype.equivFinOfCardEq hn).symm
  let y (i : Fin n) : P := WithLp.toLp 2 (x (e i), 0)
  let f := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let z (i : Fin n) := f.repr (y i)
  have hiz (i j : Fin n) : ⟪z i, z j⟫ = ⟪x (e i), x (e j)⟫ := by
    rw [show ⟪z i, z j⟫ = ⟪y i, y j⟫ from f.repr.inner_map_map _ _]
    change ⟪x (e i), x (e j)⟫ + ⟪(0 : S), (0 : S)⟫ = _
    simp
  have hnorm (i : Fin n) : D ≤ ‖z i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hiz]
    exact hself _
  have hpos (i : Fin n) : 0 < ‖z i‖ := by
    nlinarith [hnorm i, norm_nonneg (z i)]
  refine ⟨fun i => ‖z i‖⁻¹ • z i, ?_, ?_⟩
  · intro i
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := hpos i
    field_simp
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hiz, ← mul_assoc, ← mul_inv,
      inv_mul_eq_div]
    have hprod : D ≤ ‖z i‖ * ‖z j‖ := by
      rcases le_total ‖z i‖ ‖z j‖ with hij' | hij'
      · nlinarith [hnorm i, mul_le_mul_of_nonneg_left hij' (hpos i).le]
      · nlinarith [hnorm j, mul_le_mul_of_nonneg_right hij' (hpos j).le]
    exact div_le_div₀ hc (hoff _ _ (e.injective.ne hij)) hD hprod

/-- Repeating the atoms gives the even excess in every sufficiently
large dimension. Rounding costs at most twice the number of atoms. -/
theorem Table.recover {h d : ℕ} {c : ℝ} (T : Table h c)
    (hh : 0 < h) (hc : 0 ≤ c) (hd : 2 * Fintype.card T.I < d) :
    Feasible d (2 * d + 2 * h) (c / (d - 2 * (Fintype.card T.I : ℝ))) := by
  obtain ⟨q,hq,hs,hD⟩ := T.sizes hh d hd
  have hk : Fintype.card (Copies q) = d + h := by simpa [Copies] using hs
  have hr := blockSum_rank q hq
  have hv : finrank ℝ (T.Ambient q) ≤ d := by
    rw [(WithLp.linearEquiv 2 ℝ (T.V × (blockSum q).ker)).finrank_eq, Module.finrank_prod]
    have := T.dim
    omega
  refine normalize (fun i : Copies q × Bool => T.repeatPoint hq i.1 i.2)
    hv ?_ hc (sub_pos.mpr (by exact_mod_cast hd))
    (fun i => T.repeat_self hq _ hD i.1 i.2) (fun i j => T.repeat_offdiag hq i.1 j.1 i.2 j.2)
  rw [Fintype.card_prod, Fintype.card_bool, hk]
  omega

end SC.Fixed
