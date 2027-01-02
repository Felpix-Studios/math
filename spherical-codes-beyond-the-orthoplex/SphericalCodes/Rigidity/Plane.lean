import SphericalCodes.Rigidity.Directions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Choosing a relation in a two-dimensional plane -/
noncomputable section
namespace SC.Rigidity.Directions
open scoped InnerProductSpace
open Finset Module

variable {n d : ℕ}

def scaled (W : Fin n → V d) (β : Fin n → ℝ) : V n →ₗ[ℝ] V d where
  toFun x := ∑ i, (x i / √(β i)) • W i
  map_add' a b := by
    simp only [PiLp.add_apply, add_div, add_smul, sum_add_distrib]
  map_smul' t a := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
      mul_smul, smul_sum]

lemma plane (W : Fin n → V d) (β : Fin n → ℝ) (F : Submodule ℝ (V d))
    (hdim : d + 2 ≤ n + finrank ℝ F) :
    ∃ x y : V n, ⟪x,x⟫_ℝ = 1 ∧ ⟪y,y⟫_ℝ = 1 ∧ ⟪x,y⟫_ℝ = 0 ∧
      scaled W β x ∈ F ∧ scaled W β y ∈ F := by
  let T := F.mkQ.comp (scaled W β)
  let K := LinearMap.ker T
  have hk : 2 ≤ finrank ℝ K := by
    have h1 := T.finrank_range_add_finrank_ker
    have h2 := F.finrank_quotient_add_finrank
    have h3 := (LinearMap.range T).finrank_le
    unfold K
    simp only [V, finrank_euclideanSpace_fin] at h1 h2 h3 hdim ⊢
    omega
  let e := stdOrthonormalBasis ℝ K
  let i : Fin (finrank ℝ K) := ⟨0, by omega⟩
  let j : Fin (finrank ℝ K) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have he (k : Fin (finrank ℝ K)) : scaled W β (e k) ∈ F := by
    apply (Submodule.Quotient.mk_eq_zero F).mp
    exact LinearMap.mem_ker.mp (e k).property
  exact ⟨e i,e j,e.inner_eq_one i,e.inner_eq_one j,e.inner_eq_zero hij,he i,he j⟩

lemma inner_sq (x : V n) : (∑ i, (x i)^2) = ⟪x,x⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma relation (W : Fin n → V d) (β : Fin n → ℝ) (F : Submodule ℝ (V d))
    (hdim : d + 2 ≤ n + finrank ℝ F) (hβ : ∀ i, 0 < β i)
    (σ : ℝ) (hσ : 0 < σ) (h : σ * (∑ i, 1 / β i) ≤ 1.001) :
    ∃ a : Fin n → ℝ, (∑ i, a i • W i) ∈ F ∧
      1000000 ≤ (∑ i, β i * (a i)^2) ∧
      1.21 * σ * (∑ i, |a i|)^2 ≤ 1000000 := by
  obtain ⟨x,y,hx,hy,hxy,hFx,hFy⟩ := plane W β F hdim
  obtain ⟨a,b,hab,hl⟩ := weighted x y β ((inner_sq x).trans hx)
    ((inner_sq y).trans hy) hβ σ hσ h
  let z := a • x + b • y
  refine ⟨fun i => z i / √(β i),?_,?_,?_⟩
  · change scaled W β z ∈ F
    rw [show z = _ from rfl, map_add, map_smul, map_smul]
    exact F.add_mem (F.smul_mem a hFx) (F.smul_mem b hFy)
  · have hz : ⟪z,z⟫_ℝ = a^2 + b^2 := by
      simp only [z, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hx, hy, hxy, real_inner_comm x y]
      ring
    refine hab.trans_eq (hz.symm.trans ?_)
    rw [← inner_sq]
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hβ i).le]
    field_simp [(hβ i).ne']
  · exact hl

end SC.Rigidity.Directions
