import SphericalCodes.Constructions.Coin
import SphericalCodes.Constructions.Scale

/-!
# A random symmetric column

The same coin may be used on up to four offsets. The autocorrelation
has bounded mean, except at a bounded list of exceptional offsets.
Resampling one coin changes any autocorrelation by at most sixteen.
-/

noncomputable section
namespace SC.Constructions
open scoped BigOperators

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}

def opposite (ω : Coins G) : Coins G := fun i ↦ !(ω i)

structure Mask (G : Type) [Fintype G] [AddCommGroup G] [DecidableEq G] where
  key : G → G
  val : Coins G → G → ℝ
  even : ∀ ω, sym (val ω)
  small : ∀ ω i, |val ω i| ≤ 1
  flip : ∀ i ω j, val (turn i ω) j = if key j = i then -val ω j else val ω j
  negate : ∀ ω, val (opposite ω) = -val ω
  size : ∀ i, (Finset.univ.filter fun x ↦ key x = i).card ≤ 4
  exc : Finset G
  exc_card : exc.card ≤ 3
  fibers : ∀ i ∉ exc, (Finset.univ.filter fun x ↦ key (i-x) = key x).card ≤ 6

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
lemma sum_bound {T : Finset G} {f : G → ℝ} {c : ℝ} (h : ∀ i ∈ T, f i ≤ c) :
    ∑ i ∈ T, f i ≤ T.card * c := by
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T f c h

omit [AddCommGroup G] in
lemma odd_expect (f : Coins G → ℝ) (h : ∀ ω, f (opposite ω) = -f ω) : (𝔼 ω, f ω) = 0 := by
  let e := Function.Involutive.toPerm (opposite (G := G)) (by intro ω; ext; simp [opposite])
  have he := Fintype.expect_equiv e (fun ω ↦ -f ω) f (fun ω ↦ (h ω).symm)
  rw [Finset.expect_neg_distrib] at he
  linarith

namespace Mask
variable (B : Mask G)

lemma turn_mass (ω : Coins G) (i : G) : mass (B.val (turn i ω) - B.val ω) ≤ 8 := by
  rw [mass, ← Finset.sum_filter_of_ne (p := fun x ↦ B.key x = i)]
  · have hs : ((Finset.univ.filter fun x ↦ B.key x = i).card:ℝ) ≤ 4 := by
      exact_mod_cast B.size i
    apply le_trans (sum_bound (c := 2) ?_) (by linarith only [hs])
    intro x _
    exact (abs_sub _ _).trans (by linarith only [B.small (turn i ω) x, B.small ω x])
  · intro x _ hv
    by_contra hn
    simp [B.flip, hn] at hv

lemma turn_corr (ω : Coins G) (i x : G) :
    |(B.val (turn i ω) ⋆ᵣ B.val (turn i ω)) x - (B.val ω ⋆ᵣ B.val ω) x| ≤ 16 := by
  rw [← Pi.sub_apply, cv_sq_sub]
  have h (j : G) : |(B.val (turn i ω) + B.val ω) j| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [B.small (turn i ω) j, B.small ω j])
  exact (cv_abs_mass h _ x).trans (by linarith only [B.turn_mass ω i])

lemma mixed_zero {i j : G} (h : B.key i ≠ B.key j) :
    (𝔼 ω, B.val ω i * B.val ω j) = 0 := by
  have he := turn_expect (B.key i) (fun ω ↦ B.val ω i * B.val ω j)
  simp only [B.flip, if_true, if_neg h.symm, neg_mul, Finset.expect_neg_distrib] at he
  linarith

lemma corr_mean {i : G} (hi : i ∉ B.exc) :
    |𝔼 ω, (B.val ω ⋆ᵣ B.val ω) i| ≤ 6 := by
  simp only [cv_apply]
  rw [Finset.expect_sum_comm,
    ← Finset.sum_filter_of_ne (p := fun x ↦ B.key (i-x) = B.key x)]
  · have hs : ((Finset.univ.filter fun x ↦ B.key (i-x) = B.key x).card:ℝ) ≤ 6 := by
      exact_mod_cast B.fibers i hi
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_bound (c := 1) ?_).trans (by linarith))
    intro j _
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    intro ω _
    rw [abs_mul]
    exact mul_le_one₀ (B.small _ _) (abs_nonneg _) (B.small _ _)
  · intro j _ hj
    exact by_contra (fun hn ↦ hj (B.mixed_zero hn))

lemma corr_second (s : Scale G R) {i : G} (hi : i ∉ B.exc) :
    (𝔼 ω, ((B.val ω ⋆ᵣ B.val ω) i)^2) ≤ 100*R^2 := by
  have h₁ := coin_variance (fun ω ↦ (B.val ω ⋆ᵣ B.val ω) i)
  have h₂ : (𝔼 ω, ∑ j, ((B.val (turn j ω) ⋆ᵣ B.val (turn j ω)) i -
      (B.val ω ⋆ᵣ B.val ω) i)^2) ≤ R^2 * 16^2 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro ω _
    rw [← s.card, ← Finset.card_univ]
    apply sum_bound
    intro j _
    exact sq_le_sq.mpr (by simpa using B.turn_corr ω j i)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (B.corr_mean hi) 2
  rw [sq_abs] at h₃
  linarith only [h₁, h₂, h₃, s.sq_large]

lemma corr_abs (s : Scale G R) {i : G} (hi : i ∉ B.exc) :
    (𝔼 ω, |(B.val ω ⋆ᵣ B.val ω) i|) ≤ 10*R := by
  have hp := s.pos
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Coins G ↦ (1:ℝ))
    (fun ω ↦ |(B.val ω ⋆ᵣ B.val ω) i|)
  simp only [one_mul, one_pow, Fintype.expect_const, sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, B.corr_second s hi]

lemma corr_le (s : Scale G R) (ω : Coins G) (i : G) :
    |(B.val ω ⋆ᵣ B.val ω) i| ≤ R^2 := by
  rw [← s.card]
  simpa using (cv_abs_mass (B.small ω) (B.val ω) i).trans
    (mul_le_mul_of_nonneg_left (sum_bound (c := 1) (fun j _ ↦ B.small ω j)) (by norm_num : (0:ℝ) ≤ 1))

lemma fourth (s : Scale G R) :
    (𝔼 ω, len (B.val ω ⋆ᵣ B.val ω)^2) ≤ 110*R^4 := by
  simp only [len_sq]
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ i : G, (100*R^2 + if i ∈ B.exc then R^4 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ B.exc
      · rw [if_pos hi]
        apply Finset.expect_le Finset.univ_nonempty
        intro ω _
        have h := pow_le_pow_left₀ (abs_nonneg _) (B.corr_le s ω i) 2
        rw [sq_abs] at h
        linarith only [h, sq_nonneg R]
      · rw [if_neg hi, add_zero]
        exact B.corr_second s hi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, s.card]
      have h : (B.exc.card : ℝ) ≤ 3 := by exact_mod_cast B.exc_card
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ R^4 by positivity),
        show 0 ≤ R^4 by positivity]

lemma patch_corr (s : Scale G R) {T : Finset G} (hT : (T.card : ℝ) ≤ 10^21 * R) :
    (𝔼 ω, ∑ i ∈ T, |(B.val ω ⋆ᵣ B.val ω) i|) ≤ 10^23*R^2 := by
  have hp := s.pos
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ i ∈ T, (10*R + if i ∈ B.exc then R^2 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ B.exc
      · rw [if_pos hi]
        apply Finset.expect_le Finset.univ_nonempty
        intro ω _
        linarith only [B.corr_le s ω i, hp]
      · rw [if_neg hi, add_zero]
        exact B.corr_abs s hi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
      have h : ((T ∩ B.exc).card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans B.exc_card
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg R), mul_le_mul_of_nonneg_right hT hp.le,
        sq_nonneg R]

end Mask
end SC.Constructions
