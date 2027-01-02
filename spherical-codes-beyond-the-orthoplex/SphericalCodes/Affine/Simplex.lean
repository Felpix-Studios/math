import SphericalCodes.Core.Minimum

/-!
# Orthogonal copies of a regular simplex

Within each block subtract the mean of the coordinate vectors and
normalize. The block sums vanish, saving one dimension per block.
-/
noncomputable section
namespace SC.Affine
open Module Finset EndStatement
open scoped RealInnerProductSpace

def alpha (q l : ℕ) : ℝ := 1 / (((q:ℝ)-1) * √(l:ℝ))
def beta (q l : ℕ) : ℝ := ((q:ℝ) - l) / ((l:ℝ) * ((q:ℝ)-1))
def adjusted (q l : ℕ) : ℝ := alpha q l ^ 2 / (2 * alpha q l - beta q l)

lemma alpha_pos {q l : ℕ} (hq : 3 ≤ q) (hl : 2 ≤ l) : 0 < alpha q l := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  unfold alpha
  exact one_div_pos.mpr (mul_pos (sub_pos.mpr hq') (Real.sqrt_pos_of_pos hl'))

variable (K : Type) [Field K] [Fintype K] (l : ℕ)

def block : EuclideanSpace ℝ (Fin l × K) →ₗ[ℝ] (Fin l → ℝ) where
  toFun v i := ∑ y, v (i,y)
  map_add' v w := by ext; simp [sum_add_distrib]
  map_smul' a v := by ext; simp [mul_sum]

abbrev Ambient := (block K l).ker

variable {K l} {q : ℕ} [DecidableEq K]

lemma dimension (hK : Fintype.card K = q) :
    finrank ℝ (Ambient K l) = l * (q-1) := by
  have he : (block K l).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro f
    refine ⟨WithLp.toLp 2 (fun i => if i.2 = 0 then f i.1 else 0),?_⟩
    ext i
    change (∑ y : K, if y = 0 then f i else 0) = f i
    simp
  have h := (block K l).finrank_range_add_finrank_ker
  rw [he, finrank_top, finrank_pi, Fintype.card_fin, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, hK] at h
  unfold Ambient
  rw [Nat.mul_sub, Nat.mul_one]
  omega

def mean (K : Type) [Field K] [Fintype K] [DecidableEq K] (i : Fin l) :
    EuclideanSpace ℝ (Fin l × K) :=
  (Fintype.card K : ℝ)⁻¹ • ∑ y : K, EuclideanSpace.single (i,y) (1:ℝ)

lemma mean_apply (i : Fin l) (k : Fin l × K) :
    mean K i k = if k.1 = i then (Fintype.card K : ℝ)⁻¹ else 0 := by
  rcases k with ⟨j,y⟩
  by_cases h : j = i
  · subst j; simp [mean, Pi.single_apply]
  · simp [mean,h]

def vertex (k : Fin l × K) : Ambient K l :=
  ⟨EuclideanSpace.single k (1 : ℝ) - mean K k.1, by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    rcases k with ⟨i,y⟩
    funext j
    change (∑ z : K, EuclideanSpace.single (ι := Fin l × K) (i,y) (1:ℝ) (j,z)) =
      ∑ z : K, mean K i (j,z)
    by_cases h : j = i
    · subst j
      have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      simp [mean_apply,hq]
    · simp [h,mean_apply]⟩

lemma vertex_inner (i j : Fin l × K) :
    ⟪vertex i, vertex j⟫ =
      (if i = j then 1 else 0) - (if i.1 = j.1 then (Fintype.card K : ℝ)⁻¹ else 0) := by
  have h : (∑ y : K, (vertex j).val (i.1,y)) = 0 :=
    congrFun (LinearMap.mem_ker.mp (vertex j).property) i.1
  have hm : ⟪mean K i.1,(vertex j).val⟫ = 0 := by
    rw [mean, real_inner_smul_left, sum_inner]
    simp [EuclideanSpace.inner_single_left,h]
  rw [Submodule.coe_inner]
  change ⟪EuclideanSpace.single i (1:ℝ) - mean K i.1,(vertex j).val⟫ = _
  rw [inner_sub_left,hm,sub_zero,EuclideanSpace.inner_single_left]
  simp [vertex,mean_apply]

def point (i : Fin l × K) : Ambient K l :=
  √((Fintype.card K:ℝ) / ((Fintype.card K:ℝ)-1)) • vertex i

omit [Field K] [DecidableEq K] in
lemma scale_left (u v : Ambient K l) (a : ℝ) : ⟪a • u,v⟫ = a * ⟪u,v⟫ :=
  real_inner_smul_left u v a

omit [Field K] [DecidableEq K] in
lemma scale_right (u v : Ambient K l) (a : ℝ) : ⟪u,a • v⟫ = a * ⟪u,v⟫ :=
  real_inner_smul_right u v a

lemma point_inner (hK : Fintype.card K = q) (hq : 3 ≤ q) (i j : Fin l × K) :
    ⟪point i,point j⟫ = ((if i = j then (q:ℝ) else 0) -
      (if i.1 = j.1 then 1 else 0)) / ((q:ℝ)-1) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hn : 0 < (q:ℝ)-1 := sub_pos.mpr hq'
  have hp : 0 < (q:ℝ) := by linarith
  simp only [point, hK, scale_left, scale_right,
    ← mul_assoc, Real.mul_self_sqrt (div_nonneg hp.le hn.le), vertex_inner]
  split <;> split <;> field_simp <;> ring

lemma point_unit (hK : Fintype.card K = q) (hq : 3 ≤ q) (i : Fin l × K) :
    ⟪point i,point i⟫ = 1 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  rw [point_inner hK hq, if_pos rfl, if_pos rfl, div_self (sub_ne_zero.mpr hq'.ne')]

lemma point_off (hK : Fintype.card K = q) (hq : 3 ≤ q)
    (i j : Fin l × K) (h : i ≠ j) : ⟪point i,point j⟫ ≤ 0 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  rw [point_inner hK hq, if_neg h]
  exact div_nonpos_of_nonpos_of_nonneg (by split <;> norm_num) (sub_nonneg.mpr hq'.le)

end SC.Affine
