import SphericalCodes.Constructions.Path
import SphericalCodes.Constructions.Reciprocal

/-!
# Opposite endpoint signs and the quantitative upper bound
-/

noncomputable section
namespace SC.Constructions
open EndStatement

namespace Offsets.Choice

variable {m k : ℕ} [NeZero m] {R : ℝ} {ω : Coins (ZMod m)} (C : Choice m k R ω)
include C

lemma dominant : 10^40 * R^2 ≤ cubic (patch k : ZMod m → ℝ) := by
  have hp := C.scale.pos
  have hl := pow_le_pow_left₀ (show 0 ≤ 10^20*R by positivity) C.lower 2
  exact le_trans (by linarith only [hl] : 10^40 * R^2 ≤ (k:ℝ)^2) (patch_cubic C.short)

lemma mixed_bound : |patch k ⬝ᵥ ((outer m k).val ω ⋆ᵣ (outer m k).val ω)| ≤ 10^28 * R^2 :=
  ((patch_on m k).dot _).trans C.total

lemma positive : 10^25 * R^2 ≤ cubic (walk R k ω 0) := by
  rw [walk_start, cubic_add ((outer m k).even _) (patch_even _ _)]
  linarith only [C.dominant, (abs_le.mp C.mixed_bound).1, (abs_le.mp C.mixed).1,
    (abs_le.mp C.cube).1, sq_nonneg R]

lemma negative : cubic (walk R k ω k) ≤ -(10^25 * R^2) := by
  let u : ℕ → ℝ := fun _ ↦ -1
  have hu (j : ℕ) : |u j| = 1 := by simp [u]
  let b := (outer m k).val ω
  let g : ZMod m → ℝ := patch k
  have he : paint k ω u = b-g := by
    ext i
    by_cases hi : idx i ≤ k <;> simp [paint, labeled, b, g, outer_apply, patch, hi, u]
  have hf (i : ZMod m) (hi : i ∉ locked R k ω) : walk R k ω k i = paint k ω u i := by
    rw [he]
    exact walk_finish i hi
  have h := patch_cubic_change C.scale C.size C.total
    (paint_even k ω (colors R k ω k)) (paint_even k ω u) (paint_bound k ω (colors_abs k))
    (paint_bound k ω hu) ((outer m k).small _) (paint_diff k ω (colors_abs k))
    (paint_diff k ω hu) (locked_subset R k ω) C.locked_size hf
  rw [he, cubic_sub ((outer m k).even ω) (patch_even m k)] at h
  unfold walk
  linarith only [C.dominant, (abs_le.mp C.mixed_bound).1, (abs_le.mp C.mixed).2,
    (abs_le.mp C.cube).2, (abs_le.mp h).2, sq_nonneg R]

end Offsets.Choice

theorem sign_route {m : ℕ} [NeZero m] {R : ℝ} (s : Scale (ZMod m) R) :
    Nonempty (Route (ZMod m) R) := by
  obtain ⟨k, ω, C⟩ := Offsets.choice_exists s
  exact ⟨⟨k, Offsets.walk R k ω, (fun n ↦ C.regular (Offsets.colors_abs n)),
    (fun n _ ↦ C.step n), C.positive, C.negative⟩⟩

/-- A log-free approximation in every sufficiently large order. -/
theorem quantitative_upper {d : ℕ} {R : ℝ}
    (s : Scale (ZMod (d+1)) R) :
    ρ d (2*d+2) - 1 / ((d:ℝ)+2) ≤ 10^47 / R^7 := by
  obtain ⟨r⟩ := sign_route s
  obtain ⟨e, h, p, F, hr⟩ := balanced_fixed s r
  have hcode := fixed_feasible s p F hr (by simp [ZMod.card] : Fintype.card (ZMod (d+1)) = d+1)
  have hup := rho_le (by omega) hcode
  have hclose := F.close p s hr
  have hp := s.pos
  have hn := F.diag_nonneg p s
  have he : (d:ℝ)+2 = R^2 + 1 := by
    have hcard := s.card
    rw [ZMod.card, Nat.cast_add, Nat.cast_one] at hcard
    linarith only [hcard]
  rw [he]
  refine (sub_le_sub hup (le_refl _)).trans ?_
  have h₁ : R^2 / 2 ≤ R^2 - 1 + h 0 := by linarith only [s.sq_large, hn]
  have h₂ : R^2 ≤ R^2+1 := by linarith
  have h₃ : 0 < R^2 - 1 + h 0 := by linarith only [h₁, s.sq_large]
  have h₄ : 0 < R^2 + 1 := by positivity
  calc
    _ = (2 - h 0) / ((R^2-1+h 0)*(R^2+1)) := by field_simp; ring
    _ ≤ (10^46/R^3) / (R^2/2*R^2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · linarith only [hclose]
      · exact mul_le_mul h₁ h₂ (sq_nonneg R) h₃.le
    _ ≤ _ := by field_simp; norm_num

end SC.Constructions
