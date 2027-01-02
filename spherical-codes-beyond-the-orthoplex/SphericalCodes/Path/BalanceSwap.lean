import SphericalCodes.Path.BalanceChange

/-! # The signed sum changes by order L/R before division by m -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions Matrix
variable {m : ℕ} [NeZero m] {R L : ℝ} {e f h g : ZMod m → ℝ}

lemma dot_change (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) (q' : Solution R L f g) :
    |f ⬝ᵥ (g-h)| ≤ 10^5*L/R := by
  have hp := s.pos
  have hl := s.lp
  let a := v f g + v e h
  let W := a ⋆ᵣ f
  let b := v f h - v e h
  let d := v f g - v f h
  have hb : mass b ≤ 24 := shift_mass s t p p' q
  have hd : len d ≤ 100/R := (v_sub p'.sign g h).trans (h_change s t p p' q q')
  have hW : len W ≤ 60*L*R^2 := cross_len s t p p' q q'
  have h₁ : |W ⬝ᵥ b| ≤ 24 * (50*L*R) := by
    rw [dotProduct_comm]
    apply le_trans (abs_dot_mass b W (c := 50*L*R) ?_)
    · exact mul_le_mul_of_nonneg_right hb (by positivity)
    · intro i hi
      exact cross_entry s t p p' q q' i (fun he => hi (by simp [b,v,he]))
  have h₂ : |W ⬝ᵥ d| ≤ 6000*L*R := by
    refine (abs_dot W d).trans ((mul_le_mul hW hd (len_nn _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  have h₃ : |((g+h) ⋆ᵣ f) ⬝ᵥ (g-h)| ≤ 2000*L*R := by
    have ha : len (g+h) ≤ 20*L := (len_add _ _).trans (by linarith only [q.small,q'.small])
    have hc := (s.conv (g+h) f).trans
      (mul_le_mul ha (mul_le_mul_of_nonneg_left (p'.sign_len s) hp.le)
        (mul_nonneg hp.le (len_nn _)) (by positivity))
    refine (abs_dot _ _).trans ((mul_le_mul hc (h_change s t p p' q q') (len_nn _)
      (by positivity)).trans_eq ?_)
    field_simp
    ring
  have he : (2*R^2) • (g-h) = a ⋆ᵣ (d+b) - (g+h) ⋆ᵣ (g-h) := by
    rw [smul_sub,q'.eqn,q.eqn,sub_sub_sub_comm,cv_sq_sub,cv_sq_sub,
      show d+b = v f g - v e h by unfold d b; abel]
  have hv : sym a := (v_even p'.sign.1 q'.even).add (v_even p.sign.1 q.even)
  have he' := congrArg (fun y => f ⬝ᵥ y) he
  change f ⬝ᵥ _ = f ⬝ᵥ _ at he'
  rw [dotProduct_smul,smul_eq_mul,dotProduct_sub f (a ⋆ᵣ (d+b)),hv.dot_cv,
    (q'.even.add q.even).dot_cv,dotProduct_add] at he'
  change 2*R^2*(f ⬝ᵥ (g-h)) = W ⬝ᵥ d + W ⬝ᵥ b - ((g+h) ⋆ᵣ f) ⬝ᵥ (g-h) at he'
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_comm |f ⬝ᵥ (g-h)|,← mul_assoc,← abs_of_pos (show 0 < R*R by positivity),← abs_mul]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [he',h₁,h₂,h₃,mul_pos hl hp]

lemma total_change (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) (q' : Solution R L f g) :
    |total f g - total e h| ≤ 10^6*L/R := by
  have hp := s.pos
  have hl := s.lp
  have h₁ := dot_change s t p p' q q'
  have h₂ : |(f-e) ⬝ᵥ h| ≤ 8 * (100*L/R) := by
    apply le_trans (abs_dot_mass (f-e) h (c := 100*L/R) ?_)
    · exact mul_le_mul_of_nonneg_right (sparse t p.sign p'.sign) (by positivity)
    · intro i hi
      exact q.entry p s i (nonsingle p.sign p'.sign (sub_ne_zero.mp hi))
  rw [total_eq,total_eq,t.1]
  rw [dotProduct_sub,abs_le] at h₁
  rw [sub_dotProduct,abs_le] at h₂
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,mul_pos hl (inv_pos.mpr hp)]

end SC.Path.Balance
