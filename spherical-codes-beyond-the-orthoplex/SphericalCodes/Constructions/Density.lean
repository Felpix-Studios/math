import SphericalCodes.Constructions.Divergence
import SphericalCodes.Constructions.Exact
import SphericalCodes.Constructions.Progression

/-!
# Relative natural density one for any fixed number of codes

For a finite collection of primes the divisibility indicators have
pairwise zero covariance. The sum of their variances is at most the
sum of their means. A second-moment bound on each progression now
allows the collection of primes to be chosen as large as needed.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Filter
open scoped Topology

variable {a b p q N : ℕ} {S : Finset ℕ}

private lemma covariance (a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hbp : b.Coprime p) (hbq : b.Coprime q) :
    meanLimit (fun j ↦ (hit a b p j - 1 / (p:ℝ)) * (hit a b q j - 1 / (q:ℝ)))
      (if p = q then 1 / (p:ℝ) - (1 / (p:ℝ))^2 else 0) := by
  have h := (((hit_product a hp hq hbp hbq).sub
    ((hit_limit a hp.pos hbp).mul_const (1 / (q:ℝ)))).sub
    (((hit_limit a hq.pos hbq).sub (meanLimit.const (1 / (q:ℝ)))).mul_const (1 / (p:ℝ))))
  convert h using 1
  · ext j
    ring
  · by_cases he : p = q
    · subst q
      simp [sq]
    · simp only [if_neg he]
      ring

private def countHits (S : Finset ℕ) (a b j : ℕ) : ℝ :=
  ∑ p ∈ S, hit a b p j

private def expectation (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1 / (p:ℝ)

private def variance (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (1 / (p:ℝ) - (1 / (p:ℝ))^2)

private lemma variance_limit (a : ℕ) (hp : ∀ p ∈ S, p.Prime) (hb : ∀ p ∈ S, b.Coprime p) :
    meanLimit (fun j ↦ (countHits S a b j - expectation S)^2) (variance S) := by
  have h := meanLimit.sum S (fun p hpS ↦ meanLimit.sum S (fun q hqS ↦
    covariance a (hp p hpS) (hp q hqS) (hb p hpS) (hb q hqS)))
  convert h using 1
  · ext j
    rw [countHits, expectation, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  · unfold variance
    apply Finset.sum_congr rfl
    intro p hpS
    simp [hpS]

private lemma many_of_count (hs : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ b < p)
    {j : ℕ} (hd : 8 ≤ a + b*j) (h : (N : ℝ) ≤ countHits S a b j) :
    Many N (a + b*j) := by
  let T := S.filter (fun p ↦ p ∣ a + b*j + 1)
  have ht : N ≤ T.card := by
    simp only [countHits, hit, Finset.sum_boole] at h
    exact_mod_cast h
  obtain ⟨f⟩ : Nonempty (Fin N ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa)
  have hf (i : Fin N) := Finset.mem_filter.mp (f i).property
  exact many_of_divisors hd (fun i ↦ (f i).val)
    (fun _ _ hij ↦ f.injective (Subtype.ext hij))
    (fun i ↦ (hs _ (hf i).1).1.isPrimePow)
    (fun i ↦ (hs _ (hf i).1).2.1)
    (fun i ↦ (hf i).2)

private lemma chebyshev_bound {u : ℝ} (hu : u < 1)
    (hS : max (2 * (N:ℝ)) (4 / (1-u)) < expectation S) :
    u < 1 - variance S / (expectation S - N)^2 := by
  obtain ⟨hn, he⟩ := max_lt_iff.mp hS
  have hμ : 0 < expectation S := (by positivity : (0:ℝ) ≤ 2 * N).trans_lt hn
  have hc : variance S ≤ expectation S := Finset.sum_le_sum fun p _ ↦
    sub_le_self _ (sq_nonneg _)
  rw [lt_sub_comm, div_lt_iff₀ (sq_pos_of_pos (by linarith))]
  have h₁ := (div_lt_iff₀ (by linarith : 0 < 1-u)).mp he
  have h₂ : (expectation S / 2)^2 ≤ (expectation S - N)^2 := by
    gcongr
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-u)
  nlinarith [mul_lt_mul_of_pos_left h₁ hμ]

open scoped Classical in
private lemma fractional_lower (a : ℕ) (hb : 0 < b)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ b < p)
    (hS : 2 * (N:ℝ) < expectation S) (j : ℕ) :
    1 - (countHits S a b j - expectation S)^2 / (expectation S - N)^2 -
        (if j < 10^6 then 1 else 0) ≤
    if 10^6 ≤ a+b*j ∧ Many N (a+b*j) then 1 else 0 := by
  have hpos : 0 < (expectation S - N)^2 := sq_pos_of_pos (by linarith [(Nat.cast_nonneg N : 0 ≤ (N:ℝ))])
  have hnonneg := div_nonneg (sq_nonneg (countHits S a b j - expectation S)) hpos.le
  by_cases hj : j < 10^6
  · rw [if_pos hj]
    split <;> linarith
  rw [if_neg hj, sub_zero]
  have hd : 10^6 ≤ a+b*j := (not_lt.mp hj).trans
    ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _))
  split
  · linarith
  · rename_i hbad
    have hsmall : countHits S a b j < (N:ℝ) :=
      lt_of_not_ge (fun hn ↦ hbad ⟨hd, many_of_count hs (by omega) hn⟩)
    rw [sub_nonpos, le_div_iff₀ hpos, one_mul, ← neg_sq (countHits _ _ _ _ - _), neg_sub]
    gcongr
    linarith [(Nat.cast_nonneg N : 0 ≤ (N:ℝ))]

/-- The multiplicity assertion in Theorem 1.1. -/
theorem multiplicity : Multiplicity := by
  classical
  intro N _ a b hb
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨S, hs, hS⟩ := large_prime_sum b (max (2 * (N:ℝ)) (4 / (1-u)))
    have hbp (p : ℕ) (hp : p ∈ S) : b.Coprime p :=
      ((hs p hp).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hb (hs p hp).2.2)).symm
    have hv := variance_limit a (fun p hp ↦ (hs p hp).1) hbp
    have hl := ((meanLimit.const 1).sub (hv.div_const ((expectation S - N)^2))).sub
      (meanLimit.cutoff (10^6))
    unfold meanLimit at hl
    rw [sub_zero] at hl
    filter_upwards [hl.eventually_const_lt (chebyshev_bound (N := N) (S := S) hu hS)]
      with n hn
    apply lt_of_lt_of_le hn
    rw [← Finset.sum_boole]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    convert! fractional_lower a hb hs (max_lt_iff.mp hS).1 j using 1
    split_ifs <;> rfl
  · intro u hu
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply lt_of_le_of_lt _ hu
    rw [div_le_iff₀ (by positivity), one_mul]
    rw [Nat.cast_le]
    refine le_trans (@Finset.card_filter_le ℕ (Finset.range n)
      (fun j ↦ 10^6 ≤ a+b*j ∧ Many N (a+b*j)) (fun j ↦ Classical.propDecidable _)) ?_
    exact (Finset.card_range n).le

end SC.Constructions
