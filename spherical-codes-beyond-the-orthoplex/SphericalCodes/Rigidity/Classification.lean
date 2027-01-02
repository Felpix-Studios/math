import EndStatement
import SphericalCodes.Rigidity.Matching

/-! # Rigidity and the stochastic pair of Theorem 3.1 -/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset EndStatement
variable {d : ℕ}

lemma mass_zero {A : Matrix (Idx d) (Idx d) ℝ} (h : mass A ≤ 0) : A = 0 := by
  ext i j
  have h1 : row A i ≤ mass A :=
    single_le_sum (f := row A) (fun i _ => row_nn A i) (mem_univ i)
  have h2 : |A i j| ≤ row A i :=
    single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  exact abs_nonpos_iff.mp (h2.trans (h1.trans h))

def C (Z : Idx d → V d) : Matrix (Idx d) (Idx d) ℝ :=
  Matrix.of fun i j => (w d * (if i = j then 1 else 0) + s d - ⟪Z i,Z j⟫_ℝ) / (2 * w d)

lemma C_symm (Z : Idx d → V d) : (C Z).IsSymm := by
  ext i j
  simp only [C, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j) (b := i),
    real_inner_comm (Z i) (Z j)]

lemma C_diag (Z : Idx d → V d) (hZ : ∀ i, ⟪Z i,Z i⟫_ℝ = 1) (i : Idx d) :
    C Z i i = 0 := by
  rw [C, Matrix.of_apply, if_pos rfl, hZ, w]
  ring

lemma C_nonneg (Z : Idx d → V d) (hZ : ∀ i, ⟪Z i,Z i⟫_ℝ = 1)
    (hZZ : ∀ i j, i ≠ j → ⟪Z i,Z j⟫_ℝ ≤ s d) (i j : Idx d) :
    0 ≤ C Z i j := by
  by_cases h : i = j
  · subst j; rw [C_diag _ hZ]
  rw [C, Matrix.of_apply, if_neg h, mul_zero, zero_add]
  exact div_nonneg (sub_nonneg.mpr (hZZ i j h))
    (mul_nonneg (by norm_num) (by rw [← ms]; have := m_ge d; have := s_pos d; positivity))

lemma C_row (Z : Idx d → V d) (h : ∀ z : V d, ∑ j, ⟪Z j,z⟫_ℝ = 0) (i : Idx d) :
    (∑ j, C Z i j) = 1 := by
  have hw : 0 < w d := by rw [← ms]; have := m_ge d; have := s_pos d; positivity
  simp only [C, Matrix.of_apply, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const_m,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, ms]
  have hz : (∑ j, ⟪Z i,Z j⟫_ℝ) = 0 := by
    rw [← h (Z i)] -- use symmetry of the real inner product
    exact sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [hz, sub_zero, ← two_mul]
  exact div_self (by positivity)

lemma C_form (Z : Idx d → V d) (i j : Idx d) :
    w d * ((if i = j then 1 else 0) - 2 * C Z i j) = ⟪Z i,Z j⟫_ℝ - s d := by
  have hw : 0 < w d := by rw [← ms]; have := m_ge d; have := s_pos d; positivity
  rw [C, Matrix.of_apply]
  field_simp
  ring

lemma C_product (X Y : Idx d → V d)
    (h : ∀ i j, (∑ k, (⟪X k,X i⟫_ℝ - s d) * (⟪Y k,Y j⟫_ℝ - s d)) =
      (w d)^2 * if i = j then 1 else 0) :
    C X * C Y + C X * C Y = C X + C Y := by
  ext i j
  have hw : 0 < w d := by rw [← ms]; have := m_ge d; have := s_pos d; positivity
  have h1 : (∑ k, ((if i = k then 1 else 0) - 2 * C X i k) *
      ((if k = j then 1 else 0) - 2 * C Y k j)) = if i = j then 1 else 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hw.ne')
    rw [mul_sum, ← h]
    refine sum_congr rfl fun k _ => ?_
    rw [sq, mul_mul_mul_comm, C_form, C_form, real_inner_comm (X k) (X i)]
  simp only [sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, if_true,
    mul_assoc, mul_left_comm (C X i _) 2, ← mul_sum] at h1
  simp only [Matrix.add_apply, Matrix.mul_apply]
  linarith only [h1]

lemma C_pos (X Y : Idx d → V d)
    (h : ∀ i j, ⟪X i,Y j⟫_ℝ = s d - w d * (if i = j then 1 else 0))
    (a : Idx d → ℝ) (ha : (∑ i, a i) = 0) (ha' : a ≠ 0) :
    0 < dotProduct a ((1 - (2 : ℝ) • C X).mulVec a) := by
  have hw : 0 < w d := by rw [← ms]; have := m_ge d; have := s_pos d; positivity
  let z := ∑ i, a i • X i
  have hz : z ≠ 0 := by
    intro hz
    apply ha'
    funext j
    have h1 : ⟪z,Y j⟫_ℝ = 0 := by rw [hz, inner_zero_left]
    simp only [z, sum_inner, real_inner_smul_left, h, mul_sub, mul_ite, mul_one, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← sum_mul, ha, zero_mul,
      zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hw.ne'
  have hq : w d * dotProduct a ((1 - (2 : ℝ) • C X).mulVec a) = ⟪z,z⟫_ℝ := by
    unfold z
    rw [quad]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ j, (a i * a j * ⟪X i,X j⟫_ℝ - (a i * s d) * a j) := by
        refine sum_congr rfl fun j _ => ?_
        linarith only [congrArg (fun t => a i * a j * t) (C_form X i j)]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ha, mul_zero, sub_zero]
  apply pos_of_mul_pos_right _ hw.le
  rw [hq, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hz)

namespace Pair
variable (p : Pair d)

lemma exact_ambient (hz : p.B₀ = 0) (z z' : V d) (t t' : ℝ) :
    (∑ i, (⟪p.Y i,z'⟫_ℝ + t') * (⟪p.X i,z⟫_ℝ + t)) =
      -(w d * ⟪z,z'⟫_ℝ) + m d * t * t' := by
  have hsmall : p.r * p.B₀ ≤ 0.0000205 := by rw [hz]; norm_num
  obtain ⟨L,hL⟩ := p.exists_L hsmall
  have h0 := p.L_mass hsmall hL
  rw [hz, mul_zero] at h0
  have h := p.ambient hsmall hL z z' t t'
  simpa only [mass_zero h0, Matrix.zero_apply, zero_mul, sum_const_zero, add_zero] using h

lemma exact_gram (ht : p.τ = 0) (hz : p.B₀ = 0) :
    StochasticPair (C p.X) (C p.Y) ∧ EqualityGram p.X p.Y (C p.X) (C p.Y) := by
  have he := p.E_mass
  rw [hz, mul_zero] at he
  have hxy (i j : Idx d) : ⟪p.X i,p.Y j⟫_ℝ = s d - w d * (if i = j then 1 else 0) := by
    have h : p.E i j = 0 := by rw [mass_zero he]; rfl
    rw [E, Matrix.of_apply] at h
    split at h <;> split <;> first | contradiction | linarith
  have hx (z : V d) : (∑ i, ⟪p.X i,z⟫_ℝ) = 0 := by
    simpa only [inner_zero_right, zero_add, add_zero, one_mul, mul_zero, zero_mul, neg_zero]
      using p.exact_ambient hz z 0 0 1
  have hy (z : V d) : (∑ i, ⟪p.Y i,z⟫_ℝ) = 0 := by
    simpa only [inner_zero_left, inner_zero_right, zero_add, add_zero, mul_one, mul_zero,
      zero_mul, neg_zero] using p.exact_ambient hz 0 z 1 0
  have hp (i j : Idx d) :
      (∑ k, (⟪p.X k,p.X i⟫_ℝ - s d) * (⟪p.Y k,p.Y j⟫_ℝ - s d)) =
      (w d)^2 * if i = j then 1 else 0 := by
    have h := p.exact_ambient hz (p.X i) (p.Y j) (-s d) (-s d)
    simp only [← sub_eq_add_neg, hxy] at h
    rw [← sum_congr (s₁ := univ) (f := fun k => (⟪p.Y k,p.Y j⟫_ℝ - s d) *
        (⟪p.X k,p.X i⟫_ℝ - s d)) rfl (fun k _ => mul_comm _ _)]
    linarith only [h, congrArg (fun a => a * s d) (ms d)]
  constructor
  · refine ⟨C_symm _, C_symm _, C_nonneg _ p.hX ?_, C_nonneg _ p.hY ?_,
      C_diag _ p.hX, C_diag _ p.hY, C_row _ hx, C_row _ hy, C_product _ _ hp,
      (C_product p.Y p.X ?_).trans (add_comm _ _), C_pos _ p.Y hxy⟩
    · simpa only [ht, add_zero] using p.hXX
    · simpa only [ht, add_zero] using p.hYY
    · intro i j
      simp only [eq_comm (a := i) (b := j)]
      rw [← hp]
      exact sum_congr rfl fun k _ => mul_comm _ _
  · have hs : 1 / (m d + 1) = s d := by unfold m s; ring
    have hw : m d / (m d + 1) = w d := by
      rw [← ms, ← hs]; ring
    have hs' : w d * (1 / m d) = s d := by
      have hm : 0 < m d := lt_of_lt_of_le zero_lt_one (m_ge d)
      rw [← ms]; field_simp
    simp only [EqualityGram, card, hw]
    exact ⟨fun i j => by linarith only [C_form p.X i j, hs'],
      fun i j => by linarith only [C_form p.Y i j, hs'],
      fun i j => by linarith only [hxy i j, hs']⟩

end Pair

/-- Necessity in Theorem 3.1 after a perfect matching. -/
theorem classify (X Y : Idx d → Space d) (hd : 1000000 ≤ d)
    (hX : ∀ i, ⟪X i,X i⟫_ℝ = 1) (hY : ∀ i, ⟪Y i,Y i⟫_ℝ = 1)
    (hXX : ∀ i j, i ≠ j → ⟪X i,X j⟫_ℝ ≤ 1 / ((d : ℝ)+2))
    (hYY : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℝ ≤ 1 / ((d : ℝ)+2))
    (hXY : ∀ i j, i ≠ j → ⟪X i,Y j⟫_ℝ ≤ 1 / ((d : ℝ)+2))
    (hpair : ∀ i, 1 + ⟪X i,Y i⟫_ℝ ≤ 512 * (1 / ((d : ℝ)+2)))
    (hsum : (∑ i, (1 + ⟪X i,Y i⟫_ℝ)) ≤ 38) :
    ∃ (flip : Idx d → Bool) (C D : Matrix (Idx d) (Idx d) ℝ),
      StochasticPair C D ∧ EqualityGram
        (fun i => if flip i then Y i else X i)
        (fun i => if flip i then X i else Y i) C D := by
  have hr : s d ≤ 0.000001 := by
    rw [s, div_le_iff₀ (by positivity)]
    linarith [show (1000000 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨f,p,hpx,hpy,ht,_,he⟩ := matched X Y 0 (s d) le_rfl
    (by rw [mul_zero]; norm_num) le_rfl hr hX hY
    (by simpa only [s, add_zero] using hXX) (by simpa only [s, add_zero] using hYY)
    (by simpa only [s, add_zero] using hXY) hpair
  have hB : p.B ≤ 20 := by linarith only [p.B_upper he, hsum]
  refine ⟨f,C p.X,C p.Y,?_⟩
  rw [← hpx, ← hpy]
  exact p.exact_gram ht (p.exact_zero ht hB)

end SC.Rigidity
