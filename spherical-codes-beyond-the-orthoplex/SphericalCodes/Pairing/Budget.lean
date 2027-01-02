import SphericalCodes.Pairing.Basic
import SphericalCodes.Spectral.Cube

/-!
# A uniform defect budget for bounded excess
-/

noncomputable section
namespace SC
open Finset Matrix EndStatement
open scoped RealInnerProductSpace
variable {d n k : ℕ} {s : ℝ} {x : Fin n → Space d}

/-- A dimension-free bound in terms of the product of dimension and ceiling. -/
def allowance (c : ℝ) :=
  let L := 1 + 6*c
  48*c + 2*((L^2-1)^2 + (1+L)*L^3)

theorem defect_budget (h : Code x s) (hn : n = 2*d+k) (hk : 0 < k)
    (hn' : n ≤ 3*d) (hs : 0 < s) (hs' : s ≤ 1/2)
    {c : ℝ} (hc : d*s ≤ c) : ∑ i, defect x i ≤ allowance c := by
  let G := gram ℝ x
  let Z := Spectral.shift s G
  let p := s / (1-s)
  let L := 1 + 6*c
  have hlt : s < 1 := by linarith
  have hpos := posSemidef_gram ℝ x
  have hG0 : ∀ i, G i i = 1 := h.1
  have hG1 : ∀ i j, i ≠ j → G i j ≤ s := h.2
  have hN : Fintype.card (Fin n) = 2*d+k := by simpa
  have hN' : (n:ℝ) ≤ 3*d := by exact_mod_cast hn'
  have hP : 0 ≤ p := (div_pos hs (sub_pos.mpr hlt)).le
  have hp : p ≤ 2*s := by
    rw [show p = s/(1-s) from rfl, div_le_iff₀ (sub_pos.mpr hlt)]
    nlinarith
  have hps : (n:ℝ)*p ≤ 6*c := by
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hN' hs.le,hc]
  have hΛ : 1 + Fintype.card (Fin n) * p ≤ L := by rw [Fintype.card_fin]; unfold L; linarith
  have h1 : 1 ≤ L := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hP)).trans hΛ
  have hh := Spectral.shift_h s G hpos
  have hd := (Spectral.shift_num_below hs hlt hpos).trans (gram_rank_le x)
  have ha := Spectral.shift_num_above hlt hpos
  have hz := Spectral.trace_shift hG0 hlt
  obtain ⟨j,hj,_,_⟩ := Spectral.cube_top hh hz hN hd ha hk
    (Spectral.shift_nonneg hlt hG0 hG1)
  have h2 : (Fintype.card (Fin n) : ℝ) ≤ (Z * Z).trace := by
    have ht := Spectral.second_moment hh hz hN hd j hj.le
    change _ ≤ (Spectral.shift s G * Spectral.shift s G).trace
    nlinarith only [ht, hj, Nat.cast_nonneg (α:=ℝ) k]
  have h3 : (∑ i, Spectral.lowerCube (hh.eigenvalues i)) ≤ L^3 := by
    refine le_trans (le_add_of_nonneg_right (by positivity))
      ((Spectral.shift_cube hs hlt hpos hG0 hG1 (gram_rank_le x) hN).trans ?_)
    exact pow_le_pow_left₀ (by unfold p at hP; positivity) hΛ _
  have h4 := Spectral.fourth_moment hh ha h1
    (fun i => (Spectral.shift_abs_bound hs hlt hpos hG0 hG1 i).trans hΛ)
  have h5 : (Fintype.card (Fin n):ℝ) * (1 + 2*p)^2 ≤ Fintype.card (Fin n) + 48*c := by
    rw [Fintype.card_fin]
    linarith only [hps, mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hP)]
  have he (i : Fin n) : defect x i ≤ 1 + s := by
    have hcard : 1 < n := by omega
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hcard
    obtain ⟨j,hj'⟩ := exists_ne i
    exact (defect_le x i j).trans (by linarith [h.2 i j hj'.symm])
  refine (Spectral.defect hs hlt hpos hG0 hG1 _ (defect_nonneg h)
    (fun i j _ => defect_le x i j) he).trans ?_
  change (Fintype.card (Fin n):ℝ) * (1+2*p)^2 - (Z*Z).trace +
    2 * Spectral.frobSq (Z*Z-1) ≤ 48*c + 2*((L^2-1)^2 + (1+L)*L^3)
  linarith! only [h4,h5,h2,mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1+L)]

end SC
