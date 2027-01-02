import SphericalCodes.Rigidity.Ambient

/-!
# Center tests

Testing the ambient identity on a pair center and scalar coordinate −σ
gives a sum of nonnegative products plus an error. For the exact cutoff
we bound this error in total, and for stability we also bound each term.
-/
noncomputable section
namespace SC.Rigidity.Pair
open scoped InnerProductSpace
open Finset
variable {d : ℕ} (p : Pair d)

def S (i j : Idx d) := 2 * (|⟪p.U i,p.U j⟫_ℝ| + p.σ)
def cost (L : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) :=
  ∑ j, ∑ k, |L j k| * (p.S i j * p.S i k)

lemma S_nn (i j : Idx d) : 0 ≤ p.S i j :=
  mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) p.σ_pos.le)

lemma S_le (i j : Idx d) : p.S i j ≤ 515 * p.r := by
  unfold S
  linarith [p.UU_abs i j, p.σ_le, p.r_pos]

lemma S_sq (j : Idx d) : (∑ i, p.S i j ^ 2) ≤ 2400 * p.r := by
  have h : (∑ i, p.S i j ^ 2) ≤ ∑ i, (4.5 * ⟪p.U i,p.U j⟫_ℝ ^ 2 + 36 * p.σ^2) := by
    apply sum_le_sum
    intro i _
    unfold S
    linarith only [sq_abs ⟪p.U i,p.U j⟫_ℝ,
      sq_nonneg (|⟪p.U i,p.U j⟫_ℝ| - 8 * p.σ)]
  rw [sum_add_distrib, ← mul_sum, sum_const_m] at h
  have hj := p.e_le j
  unfold e at hj
  linarith only [h, hj, p.besselU (p.U j), mul_le_mul_of_nonneg_right p.mσ p.σ_pos.le,
    p.σ_le, p.r_pos]

lemma cost_nn (L : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) : 0 ≤ p.cost L i :=
  sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (p.S_nn i j) (p.S_nn i k))

lemma cost_le (L : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) :
    p.cost L i ≤ mass L * (515 * p.r)^2 := by
  unfold cost mass
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [sq]
  exact mul_le_mul (p.S_le i j) (p.S_le i k) (p.S_nn i k)
    ((p.S_nn i j).trans (p.S_le i j))

lemma cost_sum (L : Matrix (Idx d) (Idx d) ℝ) :
    (∑ i, p.cost L i) ≤ mass L * (2400 * p.r) := by
  unfold cost mass
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h : (∑ i, p.S i j * p.S i k) ≤
      ∑ i, (p.S i j ^ 2 / 2 + p.S i k ^ 2 / 2) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (p.S i j - p.S i k)]
  rw [sum_add_distrib, ← sum_div, ← sum_div] at h
  linarith only [h, p.S_sq j, p.S_sq k]

lemma center_products (i j : Idx d) :
    0 ≤ (⟪p.Y j,p.U i⟫_ℝ - p.σ) * (⟪p.X j,p.U i⟫_ℝ - p.σ) ∧
    |⟪p.Y j,p.U i⟫_ℝ - p.σ| ≤ p.S i j ∧ |⟪p.X j,p.U i⟫_ℝ - p.σ| ≤ p.S i j := by
  rw [real_inner_comm, real_inner_comm (p.U i) (p.X j), S]
  by_cases h : i = j
  · subst j
    rw [p.UY_self, p.UX_self]
    refine ⟨mul_self_nonneg _, ?_, ?_⟩ <;>
      change |p.e i - p.σ| ≤ 2 * (|p.e i| + p.σ) <;>
      rw [abs_of_nonneg (p.e_nn i), abs_le] <;>
      constructor <;> linarith [p.e_nn i, p.σ_pos]
  · have hsum : ⟪p.U i,p.Y j⟫_ℝ + ⟪p.U i,p.X j⟫_ℝ = 2 * ⟪p.U i,p.U j⟫_ℝ := by
      change _ = 2 * ⟪p.U i, (1/2 : ℝ) • (p.X j + p.Y j)⟫_ℝ
      rw [real_inner_smul_right, inner_add_right]
      ring
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (p.UY i j h))
      (sub_nonpos.mpr (p.UX i j h)), ?_, ?_⟩ <;>
      rw [abs_le] <;> constructor <;>
      linarith [neg_abs_le ⟪p.U i,p.U j⟫_ℝ, abs_nonneg ⟪p.U i,p.U j⟫_ℝ,
        p.UY i j h, p.UX i j h, p.σ_pos]

lemma center (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) (i : Idx d) :
    w d * p.Δ i ≤ 2.01 * p.τ + p.cost L i := by
  have ha := p.ambient hsmall hL (p.U i) (p.U i) (-p.σ) (-p.σ)
  simp only [← sub_eq_add_neg] at ha
  have hb := sum_nonneg (s := univ) fun j _ => (p.center_products i j).1
  have hc : -(p.cost L i) ≤ ∑ j, ∑ k, L j k *
      ((⟪p.Y j,p.U i⟫_ℝ - p.σ) * (⟪p.X k,p.U i⟫_ℝ - p.σ)) := by
    rw [cost, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun k _ => ?_
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul, abs_mul]
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left (mul_le_mul (p.center_products i j).2.1
      (p.center_products i k).2.2 (abs_nonneg _) (p.S_nn i j)) (abs_nonneg _)
  have hm : m d * p.σ^2 ≤ w d * s d + 2.01 * p.τ := by
    have hmt := mul_le_mul_of_nonneg_right p.mσ p.ht
    have hst := mul_le_mul_of_nonneg_right (ms d).le p.ht
    have hn : w d ≤ 1 := by unfold w; linarith [s_pos d]
    unfold σ at hmt ⊢
    linarith only [hmt, hst, congrArg (fun a => a * s d) (ms d),
      mul_le_mul_of_nonneg_right hn p.ht, p.ht]
  unfold Δ e
  linarith only [ha, hb, hc, hm]

lemma total (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) :
    w d * p.B ≤ w d * (p.Ξ / 2) + 4.02 * m d * p.τ +
      686000 * p.r * p.B₀ := by
  have h : (∑ i, (w d * |p.Δ i| + w d * p.Δ i)) ≤
      ∑ i, (4.02 * p.τ + 2 * p.cost L i) := by
    apply sum_le_sum
    intro i _
    rcases le_total 0 (p.Δ i) with hi | hi
    · rw [abs_of_nonneg hi]
      linarith only [p.center hsmall hL i]
    · rw [abs_of_nonpos hi]
      linarith only [p.cost_nn L i, p.ht]
  simp only [sum_add_distrib, ← mul_sum, sum_const_m] at h
  have hw : 0 ≤ w d := by linarith [p.w_low]
  have hs := mul_le_mul_of_nonneg_left p.sum_Δ hw
  have hw' : w d ≤ 1 := by unfold w; linarith [s_pos d]
  have hx := mul_le_mul_of_nonneg_right hw' (mul_nonneg p.r_pos.le p.B_nn)
  change w d * p.B + _ ≤ _ at h
  linarith only [h, hs, hx, p.cost_sum L, mul_le_mul_of_nonneg_right
    (p.L_mass hsmall hL) p.r_pos.le, mul_le_mul_of_nonneg_left p.B_le p.r_pos.le,
    mul_nonneg p.r_pos.le p.B₀_nn]

lemma pointwise (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) (i : Idx d) :
    p.Δ i ≤ 3 * p.τ + 40000000 * p.r^2 * p.B₀ := by
  have h := p.center hsmall hL i
  have h1 := (p.cost_le L i).trans
    (mul_le_mul_of_nonneg_right (p.L_mass hsmall hL) (sq_nonneg _))
  have h2 := mul_nonneg (sq_nonneg p.r) p.B₀_nn
  rcases le_total 0 (p.Δ i) with hi | hi
  · linarith only [h, h1, h2, mul_le_mul_of_nonneg_right p.w_low hi, p.ht]
  · linarith only [hi, h2, p.ht]

end SC.Rigidity.Pair
