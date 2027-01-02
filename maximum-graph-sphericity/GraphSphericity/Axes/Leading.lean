import GraphSphericity.Axes.Tests

/-! # The leading sign of each comparison -/

noncomputable section
namespace GS.Axes
open Filter Site
open scoped Topology

private lemma leading {σ : ℝ} {g f : ℝ → ℝ}
    (hg : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < g δ) (hf : Continuous f) (h : 0 < σ * f 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < σ * (g δ * f δ) := by
  have ht := ((continuous_const.mul hf).tendsto 0).eventually_const_lt h
  filter_upwards [hg,ht.filter_mono nhdsWithin_le_nhds] with δ hδ hδ'
  rw [mul_left_comm]
  exact mul_pos hδ hδ'

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} [DecidableEq ↥S] {m : ℕ}

def slope (x y : ↥S) := if x = y then (0:ℝ) else sign G x.val y.val

lemma single_good {x y : ↥S} (hxy : x ≠ y) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < sign G x.val y.val *
      test (single (I := Fin m) x (slope G x) δ) (single y (slope G y) δ) := by
  simp_rw [two_singles hxy (show slope G x x = 0 by simp [slope])
    (show slope G y y = 0 by simp [slope])]
  refine leading self_mem_nhdsWithin (by fun_prop) ?_
  simp [slope,hxy,hxy.symm,sign_comm G y.val x.val]
  nlinarith [sign_sq G x.val y.val]

variable (p : Fin m → Bool → V) (r : Fin m → Bool → ℝ)
    (u : Fin m → Bool → ↥S → ℝ) (w : Fin m → Bool → Fin m → ℝ)
    (hw : ∀ i b, w i b i = k G (p i) b * (r i b - u i b ⬝ᵥ u i b / 2))

include hw in
lemma mixed_good (i : Fin m) (b : Bool) (x : ↥S)
    (hu : 0 < sign G (p i b) x.val * u i b x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < sign G (p i b) x.val *
      test (paired i (k G (p i) b) (u i b) (w i b) δ) (single x (slope G x) δ) := by
  simp_rw [pair_single (k_sq G _ _) (hw i b) (show slope G x x = 0 by simp [slope])]
  refine leading self_mem_nhdsWithin (by fun_prop) ?_
  simpa using hu

omit [DecidableEq ↥S] in
lemma within_good (i : Fin m) {b c : Bool} (hbc : b ≠ c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < sign G (p i b) (p i c) *
      test (paired i (k G (p i) b) (u i b) (w i b) δ)
        (paired i (k G (p i) c) (u i c) (w i c) δ) := by
  have hc : Continuous (fun δ : ℝ => sign G (p i b) (p i c) *
      test (paired i (k G (p i) b) (u i b) (w i b) δ)
        (paired i (k G (p i) c) (u i c) (w i c) δ)) := by
    unfold test dot paired
    simp only
    fun_prop
  apply ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt
  have he : k G (p i) b * k G (p i) c = sign G (p i b) (p i c) := by
    cases b <;> cases c <;> simp_all [k,sign_comm G (p i true)]
  simp only [test,dot,paired,zero_smul,zero_pow (by decide : 2 ≠ 0),add_zero,
    single_dotProduct,Pi.single_eq_same,zero_dotProduct,← sq,k_sq,he]
  nlinarith [sign_sq G (p i b) (p i c)]

omit [DecidableEq ↥S] in
include hw in
lemma across_good {i j : Fin m} (hji : j < i) (b c : Bool)
    (ha : 0 < sign G (p i b) (p j c) *
        (u i b ⬝ᵥ u j c - r i b - r j c + w i b j * k G (p j) c + k G (p i) b * w j c i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < sign G (p i b) (p j c) *
      test (paired i (k G (p i) b) (u i b) (w i b) δ)
        (paired j (k G (p j) c) (u j c) (w j c) δ) := by
  simp_rw [two_pairs (k_sq G _ _) (hw i b) (k_sq G _ _) (hw j c),if_neg hji.ne',zero_add]
  refine leading ?_ (by fun_prop) ?_
  · exact (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).mono
      fun _ h => pow_pos h 2
  simpa using ha

end GS.Axes
