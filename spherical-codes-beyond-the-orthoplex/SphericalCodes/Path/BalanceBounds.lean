import SphericalCodes.Path.Defs
import SphericalCodes.Constructions.FixedColumn

/-! # Convolution estimates for a single column on the path -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions Finset Matrix

variable {m : ℕ} [NeZero m] {R L : ℝ} {e h g : ZMod m → ℝ}

structure Size (m : ℕ) (R L : ℝ) : Prop where
  pos : 0 < R
  card : (m:ℝ) = R^2
  one : 1 ≤ L
  large : 10^15 * L^2 ≤ R

structure Column (R L : ℝ) (e : ZMod m → ℝ) : Prop where
  sign : signs e
  total : |∑ i, e i| ≤ 2
  off : ∀ i, i ≠ 0 → |(e ⋆ᵣ e) i| ≤ L*R

/-- The unknowns are scaled by the order m. -/
def v (e h : ZMod m → ℝ) := (2:ℝ) • e - e*h

omit [NeZero m] in
lemma v_even (he : sym e) (hh : sym h) : sym (v e h) :=
  (he.smul _).sub (he.mul hh)

lemma v_sub (he : signs e) (h g : ZMod m → ℝ) :
    len (v e h - v e g) ≤ len (h-g) := by
  rw [v,v,sub_sub_sub_cancel_left,← mul_sub]
  have hl := len_mul_le he.le (g-h)
  rw [abs_one,one_mul] at hl
  simpa only [len_sqrt,Pi.sub_apply,sub_sq_comm (a := g _) (b := h _)] using hl

lemma v_error (he : signs e) (h : ZMod m → ℝ) :
    len (v e h - (2:ℝ) • e) ≤ len h := by
  rw [show (2:ℝ) • e = v e 0 by simp [v]]
  simpa using v_sub he h 0

namespace Size
variable (s : Size m R L)
include s

omit [NeZero m] in
lemma lp : 0 < L := zero_lt_one.trans_le s.one

omit [NeZero m] in
lemma l2 : L ≤ L^2 := le_self_pow₀ s.one (by norm_num)

omit [NeZero m] in
lemma lsmall : 10^15 * L ≤ R :=
  (mul_le_mul_of_nonneg_left s.l2 (by norm_num)).trans s.large

omit [NeZero m] in
lemma rlarge : 10^15 ≤ R := by linarith only [s.lsmall,s.one]

lemma sqrt_card : Real.sqrt (Fintype.card (ZMod m)) = R := by
  rw [ZMod.card,s.card,Real.sqrt_sq s.pos.le]

lemma conv (f g : ZMod m → ℝ) : len (f ⋆ᵣ g) ≤ len f * (R * len g) := by
  simpa only [s.sqrt_card] using len_cv f g

lemma ball (hh : len h ≤ 10*L) (f : ZMod m → ℝ) :
    len (h ⋆ᵣ f) ≤ R^2/1000 * len f := by
  refine (s.conv _ _).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (len_nn f)
  linarith only [mul_le_mul_of_nonneg_right hh s.pos.le,
    mul_le_mul_of_nonneg_right s.lsmall s.pos.le,sq_nonneg R]

lemma ball' (hh : len h ≤ 10*L) (f : ZMod m → ℝ) :
    len (h ⋆ᵣ f) ≤ R^2/100 * len f := by
  linarith only [s.ball hh f,mul_nonneg (sq_nonneg R) (len_nn f)]

end Size

namespace Column
variable (p : Column R L e) (s : Size m R L)
include p s

lemma sign_len : len e ≤ R := by
  rw [← s.sqrt_card,len_sqrt]
  apply Real.sqrt_le_sqrt
  exact (sum_le_sum (s := univ) (fun i _ =>
    (show e i ^ 2 ≤ 1 by simpa using (sq_le_sq.mpr
      (show |e i| ≤ |(1:ℝ)| by simpa using p.sign.le i))))).trans_eq (by simp)

lemma fourth : len (e ⋆ᵣ e) ≤ 2*L*R^2 := by
  have hp := s.pos
  have hl := s.lp
  have h0 : |(e ⋆ᵣ e) 0| ≤ R^2 :=
    (cv_abs _ _ _).trans ((mul_self_le_mul_self (len_nn e) (p.sign_len s)).trans_eq (sq R).symm)
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq,← add_sum_erase _ _ (mem_univ (0:ZMod m))]
  have hb : ∑ i ∈ univ.erase (0:ZMod m), (e ⋆ᵣ e) i ^ 2 ≤
      ∑ _ : ZMod m, (L*R)^2 := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.erase (0:ZMod m))
      (fun _ => sq_nonneg (L*R)))
    exact sum_le_sum fun i hi => sq_le_sq.mpr ((p.off i (mem_erase.mp hi).1).trans (le_abs_self _))
  rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card,s.card] at hb
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  rw [sq_abs] at h1
  linarith only [h1,hb,mul_le_mul_of_nonneg_right (s.one.trans s.l2) (show 0 ≤ R^4 by positivity),
    show 0 ≤ R^4 by positivity]

lemma operator (f : ZMod m → ℝ) :
    len (e ⋆ᵣ f) ≤ R^2/1000 * len f := by
  have hr := s.pos
  have hf := len_nn f
  apply le_of_sq_le_sq _ (by positivity)
  refine (p.sign.1.len_cv_sq f).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ha := mass_le_len (e ⋆ᵣ e)
  rw [s.sqrt_card] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left (p.fourth s) hr.le,
    mul_le_mul_of_nonneg_right s.lsmall (show 0 ≤ R^3 by positivity),show 0 ≤ R^4 by positivity]

lemma initial (f : ZMod m → ℝ) :
    len (((2:ℝ) • e) ⋆ᵣ f) ≤ R^2/100 * len f := by
  rw [smul_cv,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [p.operator s f,mul_nonneg (sq_nonneg R) (len_nn f)]

lemma v_len (hh : len h ≤ 10*L) : len (v e h) ≤ 3*R := by
  have ht := len_add (v e h - (2:ℝ) • e) ((2:ℝ) • e)
  rw [sub_add_cancel,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  linarith only [ht,v_error p.sign h,p.sign_len s,hh,s.lsmall,s.lp]

lemma v_op (hh : len h ≤ 10*L) (f : ZMod m → ℝ) :
    len (v e h ⋆ᵣ f) ≤ R^2/100 * len f := by
  have ht := s.ball ((v_error p.sign h).trans hh) f
  rw [sub_cv,smul_cv] at ht
  have hs := len_add (v e h ⋆ᵣ f - (2:ℝ) • (e ⋆ᵣ f)) ((2:ℝ) • (e ⋆ᵣ f))
  rw [sub_add_cancel,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  linarith only [ht,hs,p.operator s f,mul_nonneg (sq_nonneg R) (len_nn f)]

end Column
end SC.Path.Balance
