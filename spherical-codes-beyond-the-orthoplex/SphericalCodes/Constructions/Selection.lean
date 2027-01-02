import SphericalCodes.Constructions.Moments

/-!
# Simultaneous bounds for one column
-/

noncomputable section
namespace SC.Constructions
open scoped BigOperators

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}

omit [DecidableEq G] in
lemma cubic_diff {f g : G → ℝ} (hf : sym f) (hg : sym g) :
    cubic f - cubic g = (f-g) ⬝ᵥ (f ⋆ᵣ f + (f ⋆ᵣ g) + g ⋆ᵣ g) := by
  have h₁ := hf.dot_cv g f
  rw [dotProduct_comm (_ ⋆ᵣ _) f] at h₁
  have h₂ := hg.dot_cv f g
  rw [cv_comm g f, dotProduct_comm (_ ⋆ᵣ _) g] at h₂
  simp only [cubic, sub_dotProduct, dotProduct_add]
  linarith only [h₁, h₂]

namespace Mask
variable (B : Mask G)

private lemma dot_flip (ω : Coins G) (i : G) (u : G → ℝ) :
    ((B.val (turn i ω) - B.val ω) ⬝ᵥ u)^2 ≤
      16 * ∑ j with B.key j = i, u j ^ 2 := by
  let d := B.val (turn i ω) - B.val ω
  have hlen : ∑ j with B.key j = i, d j ^ 2 ≤ 16 := by
    have hs : ((Finset.univ.filter fun x ↦ B.key x = i).card:ℝ) ≤ 4 := by
      exact_mod_cast B.size i
    refine (sum_bound (c := 4) ?_).trans (by linarith)
    intro j _
    have ha : |d j| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [B.small (turn i ω) j, B.small ω j])
    nlinarith only [sq_abs (d j), pow_le_pow_left₀ (abs_nonneg _) ha 2]
  rw [dotProduct, ← Finset.sum_filter_of_ne (p := fun j ↦ B.key j = i)]
  · exact (Finset.sum_mul_sq_le_sq_mul_sq _ d u).trans
      (mul_le_mul_of_nonneg_right hlen (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · intro j _ hj
    by_contra hn
    simp [B.flip, hn] at hj

lemma dot_second (u : G → ℝ) : (𝔼 ω, (B.val ω ⬝ᵥ u)^2) ≤ 4 * len u ^ 2 := by
  have hzero := odd_expect (fun ω ↦ B.val ω ⬝ᵥ u) (by simp [B.negate, neg_dotProduct])
  refine (coin_variance _).trans ?_
  rw [hzero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  apply Finset.expect_le Finset.univ_nonempty
  intro ω _
  simp_rw [← sub_dotProduct]
  refine (Finset.sum_le_sum (fun i _ ↦ B.dot_flip ω i u)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), len_sq]
  linarith

lemma cubic_flip (ω : Coins G) (i : G) :
    (cubic (B.val (turn i ω)) - cubic (B.val ω))^2 ≤
      16 * ∑ j with B.key j = i, (18 * (B.val ω ⋆ᵣ B.val ω) j ^ 2 + 1152) := by
  rw [cubic_diff (B.even _) (B.even _)]
  apply (B.dot_flip _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  have h₁ := B.turn_corr ω i j
  have h₂ : |(B.val (turn i ω) ⋆ᵣ B.val ω) j - (B.val ω ⋆ᵣ B.val ω) j| ≤ 8 := by
    rw [← Pi.sub_apply, ← sub_cv, cv_comm]
    exact (cv_abs_mass (B.small _) _ _).trans (by simpa using B.turn_mass ω i)
  let A := (B.val (turn i ω) ⋆ᵣ B.val (turn i ω)) j
  let D := (B.val (turn i ω) ⋆ᵣ B.val ω) j
  let C := (B.val ω ⋆ᵣ B.val ω) j
  have hd : |A+D-2*C| ≤ 24 := by
    rw [abs_le] at h₁ h₂ ⊢
    unfold A D C
    constructor <;> linarith only [h₁, h₂]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  change (A+D+C)^2 ≤ 18*C^2 + 1152
  nlinarith only [he, sq_nonneg (A+D-5*C)]

lemma cubic_second (s : Scale G R) :
    (𝔼 ω, cubic (B.val ω)^2) ≤ 10^6 * R^4 := by
  have hzero := odd_expect (fun ω ↦ cubic (B.val ω)) (by
    intro ω
    simp [cubic, B.negate, cv_apply, dotProduct, Finset.sum_neg_distrib])
  refine (coin_variance _).trans ?_
  rw [hzero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  calc
    _ ≤ 𝔼 ω, 16 * (18 * len (B.val ω ⋆ᵣ B.val ω)^2 + R^2 * 1152) := by
      apply Finset.expect_le_expect
      intro ω _
      apply (Finset.sum_le_sum (fun i _ ↦ B.cubic_flip ω i)).trans
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _),
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        s.card, len_sq]
    _ ≤ _ := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
      have hl : R^2 ≤ R^4 := by nlinarith [s.sq_large]
      linarith only [B.fourth s, hl, sq_nonneg R]

/-- A single choice of signs with small fourth and third moments and
small total autocorrelation on the patch. The last bound controls
the mixed term in the endpoint cubics. -/
theorem select (s : Scale G R) {T : Finset G} (hT : (T.card : ℝ) ≤ 10^21 * R)
    {u : G → ℝ} (hu : len u ≤ R^2) :
    ∃ ω, len (B.val ω ⋆ᵣ B.val ω) ≤ 10^3 * R^2 ∧
      |cubic (B.val ω)| ≤ 10^7 * R^2 ∧
      (∑ i ∈ T, |(B.val ω ⋆ᵣ B.val ω) i|) ≤ 10^28 * R^2 ∧
      |B.val ω ⬝ᵥ u| ≤ 10^3 * R^2 := by
  let L (ω : Coins G) := len (B.val ω ⋆ᵣ B.val ω)^2 + cubic (B.val ω)^2 / 10^8 +
    (R^2 / 10^22) * (∑ i ∈ T, |(B.val ω ⋆ᵣ B.val ω) i|) + (B.val ω ⬝ᵥ u)^2
  have he : (𝔼 ω, L ω) ≤ 10^5 * R^4 := by
    unfold L
    simp only [Finset.expect_add_distrib, ← Finset.expect_div, ← Finset.mul_expect]
    have ht := mul_le_mul_of_nonneg_left (B.patch_corr s hT) (sq_nonneg R)
    linarith only [ht, B.cubic_second s, B.fourth s, B.dot_second u,
      pow_le_pow_left₀ (len_nn u) hu 2, show 0 ≤ R^4 by positivity]
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty he
  have ht : 0 ≤ (R^2 / 10^22) * (∑ i ∈ T, |(B.val ω ⋆ᵣ B.val ω) i|) := by positivity
  have hf := sq_nonneg (len (B.val ω ⋆ᵣ B.val ω))
  have hc := sq_nonneg (cubic (B.val ω))
  have hd := sq_nonneg (B.val ω ⬝ᵥ u)
  have hr : 0 < R^2 := pow_pos s.pos 2
  have hr' : 0 ≤ R^4 := by positivity
  unfold L at hω
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hω, ht, hc, hd, hr']
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hω, ht, hf, hd, hr']
  · apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hω, hf, hc, hd, hr']
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hω, ht, hf, hc, hr']

end Mask
end SC.Constructions
