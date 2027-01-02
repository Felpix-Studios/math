import SphericalCodes.Pairing.Selection

/-!
# Projecting away a well-conditioned block

Let Y have centred Gram A. Solve A a = 1 once. If A b = s1 − Yᵀx,
then x + Yb has constant inner products with all columns. Removing
a multiple of Ya therefore puts it in their orthogonal complement.
-/

noncomputable section
open Matrix Finset EndStatement Submodule
open scoped RealInnerProductSpace
namespace SC.Selection
variable {d l : ℕ} {s : ℝ} {Y : Fin l → Space d}

structure Block (Y : Fin l → Space d) (s : ℝ) : Prop where
  h : Code Y s
  hs : 0 < s
  hl : l*s ≤ 0.01
  lo : ∀ u : Fin l → ℝ, 0.4 * (∑ i, u i^2) ≤ u ⬝ᵥ (centered Y s *ᵥ u)

namespace Block

variable (B : Block Y s)
include B

lemma solve (z : Fin l → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ u, centered Y s *ᵥ u = z ∧ ∀ i, 0 ≤ u i :=
  Positive.solve (by norm_num) B.lo (fun i j hij => sub_nonpos.mpr (B.h.2 i j hij)) z hz

lemma low (u : Fin l → ℝ) : 0.4 * (∑ i, u i ^ 2) ≤ ‖lin Y u‖^2 := by
  have he := B.lo u
  rw [form, real_inner_self_eq_norm_sq] at he
  nlinarith only [he, mul_nonneg B.hs.le (sq_nonneg (∑ i, u i))]

theorem dim : Module.finrank ℝ (span ℝ (Set.range Y)) = l := by
  suffices hi : LinearIndependent ℝ Y by simpa using finrank_span_eq_card hi
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have h0 := B.low u
  rw [show lin Y u = 0 from hu, norm_zero] at h0
  have hi : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
    single_le_sum (f := fun j => u j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

omit B in
lemma equation {a z : Fin l → ℝ} (ha : centered Y s *ᵥ a = z) (i : Fin l) :
    ⟪Y i, lin Y a⟫ = z i + s * ∑ j, a j := by
  rw [← ha]
  simp only [lin, inner_sum, real_inner_smul_right, centered, mulVec, of_apply, dotProduct,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

omit B in
lemma mem (u : Fin l → ℝ) : lin Y u ∈ span ℝ (Set.range Y) :=
  (mem_span_range_iff_exists_fun ℝ).mpr ⟨u, rfl⟩

lemma witness {a : Fin l → ℝ} (ha : centered Y s *ᵥ a = fun _ => 1) (hna : ∀ i, 0 ≤ a i) :
    (∑ i, a i) ≤ 3*l ∧ ‖lin Y a‖ ^ 2 = (∑ i, a i) + s * (∑ i, a i)^2 ∧
      ‖lin Y a‖^2 ≤ 4*l := by
  have h1 := B.lo a
  have h2 := form (s := s) Y a a
  rw [ha] at h1 h2
  simp only [dotProduct, mul_one, real_inner_self_eq_norm_sq] at h1 h2
  have h3 : (∑ i, a i)^2 ≤ l * ∑ i, a i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℝ)) a
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) l)
  have h5 : (∑ i, a i) ≤ 3*l := by nlinarith [sum_nonneg (s := univ) fun i _ => hna i]
  refine ⟨h5, by linarith, ?_⟩
  have h6 := mul_le_mul_of_nonneg_right B.hl (Nat.cast_nonneg (α := ℝ) l)
  have h7 : (∑ i, a i)^2 ≤ (3*l:ℝ)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun i _ => hna i) h5 _
  nlinarith only [h2, h5, h6, mul_le_mul_of_nonneg_left h7 B.hs.le, Nat.cast_nonneg (α:=ℝ) l]

omit B in
lemma orth {v : Space d} (h : ∀ i, ⟪Y i, v⟫ = 0) : v ∈ (span ℝ (Set.range Y))ᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hw
  simp [sum_inner, real_inner_smul_left, h]

omit B in
lemma remove_eq {R : Submodule ℝ (Space d)} {x y : Space d}
    (hy : y ∈ Rᗮ) (hx : x - y ∈ R) : x - R.starProjection x = y := by
  have h0 : x - R.starProjection x - y ∈ Rᗮ :=
    Rᗮ.sub_mem (sub_starProjection_mem_orthogonal x) hy
  have h1 : x - R.starProjection x - y ∈ R := by
    rw [sub_right_comm]
    exact R.sub_mem hx (R.starProjection_apply_mem x)
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ((mem_orthogonal _ _).mp h0 _ h1))

omit B in
lemma inner_remove {R : Submodule ℝ (Space d)} (x y : Space d) :
    ⟪x - R.starProjection x, y - R.starProjection y⟫ = ⟪x - R.starProjection x,y⟫ := by
  rw [inner_sub_right, (mem_orthogonal' _ _).mp (sub_starProjection_mem_orthogonal x)
    _ (R.starProjection_apply_mem y), sub_zero]

omit B in
lemma cost_ge {a : Fin l → ℝ} (hna : ∀ i, 0 ≤ a i)
    {x : Space d} (hx : ∀ i, ⟪Y i,x⟫ ≤ s) : 1 ≤ 1 + s * (∑ i, a i) - ⟪lin Y a,x⟫ := by
  simp only [lin, sum_inner, real_inner_smul_left]
  have h1 : ∑ i, a i * ⟪Y i,x⟫ ≤ s * ∑ i, a i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by simpa only [mul_comm s] using mul_le_mul_of_nonneg_left (hx i) (hna i)
  linarith

theorem projected {a : Fin l → ℝ} (ha : centered Y s *ᵥ a = fun _ => 1) (hna : ∀ i, 0 ≤ a i)
    {x y : Space d} (hx : ∀ i, ⟪Y i,x⟫ ≤ s) (hy : ∀ i, ⟪Y i,y⟫ ≤ s) (hxy : ⟪x,y⟫ ≤ s) :
    let R := span ℝ (Set.range Y)
    let cost := fun z => 1 + s * (∑ i, a i) - ⟪lin Y a,z⟫
    ⟪x - R.starProjection x,y - R.starProjection y⟫ ≤ s * cost x * cost y := by
  let M := ∑ i, a i
  let D := 1 + s*M
  let v := lin Y a
  let cost := fun z => D - ⟪v,z⟫
  let R := span ℝ (Set.range Y)
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg B.hs.le (sum_nonneg fun i _ => hna i))
  have hd : 0 < D := by linarith
  obtain ⟨b,hb,hnb⟩ := B.solve (fun i => s - ⟪Y i,x⟫) fun i => sub_nonneg.mpr (hx i)
  have hm : (∑ i, b i) = cost x - 1 := by
    have he := form (s := s) Y b a
    rw [ha, real_inner_comm] at he
    simp only [dotProduct, mul_one] at he
    have he' := form (s := s) Y a b
    rw [hb] at he'
    simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul] at he'
    have hv : ⟪v,x⟫ = ∑ i, a i * ⟪Y i,x⟫ := by simp only [v,lin,sum_inner,real_inner_smul_left]
    change ∑ i, b i = 1 + s*(∑ i, a i) - ⟪v,x⟫ - 1
    rw [hv]
    linarith
  let c := s * cost x / D
  have hc : c * D = s * cost x := div_mul_cancel₀ _ hd.ne'
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg B.hs.le (zero_le_one.trans (cost_ge hna hx))) hd.le
  have hc1 : c ≤ s * cost x := by nlinarith
  have hh : x - R.starProjection x = x + lin Y b - c • v := by
    apply remove_eq
    · apply orth
      intro i
      rw [inner_sub_right,inner_add_right,real_inner_smul_right,equation hb]
      have hv : ⟪Y i,v⟫ = D := equation ha i
      rw [hv, hc, hm]
      ring
    · rw [show x - (x + lin Y b - c • v) = c • v - lin Y b by abel]
      exact R.sub_mem (R.smul_mem c (mem a)) (mem b)
  have hu : ⟪lin Y b,y⟫ ≤ s * ∑ i, b i := by
    linarith only [cost_ge hnb hy]
  rw [hm] at hu
  change ⟪x - R.starProjection x, y - R.starProjection y⟫ ≤ s * cost x * cost y
  rw [inner_remove, hh, inner_sub_left,inner_add_left,real_inner_smul_left]
  have hcy : ⟪v,y⟫ = D - cost y := by simp [cost]
  rw [hcy]
  have hcy' : 1 ≤ cost y := cost_ge hna hy
  linarith only [hc, hu, hxy, mul_le_mul_of_nonneg_right hc1 (zero_le_one.trans hcy')]

end Block
end SC.Selection
