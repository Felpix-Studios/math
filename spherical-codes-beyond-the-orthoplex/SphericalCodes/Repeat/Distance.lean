import SphericalCodes.Repeat.Bounds
import SphericalCodes.Recovery.Distance
import SphericalCodes.Blocks.Projected

/-! # Hilbert–Schmidt error from normalizing the endpoints -/

noncomputable section
namespace SC.Repeat
open SC.Kernel SC.Fixed EndStatement Finset
open scoped RealInnerProductSpace

variable {h m n d b : ℕ} {s δ c : ℝ}

private theorem four_error {k a a' d r : ℝ}
    (h : ∀ u v, |k + sign u * a' + sign v * a - sign u * sign v * d| ≤ r) :
    |d| ≤ r ∧ |a| ≤ r ∧ |k| ≤ r := by
  have h₁ := abs_le.mp (h true true)
  have h₂ := abs_le.mp (h true false)
  have h₃ := abs_le.mp (h false true)
  have h₄ := abs_le.mp (h false false)
  norm_num [sign] at h₁ h₂ h₃ h₄
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

def Close (c : ℝ) (B : Mat m) (F : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, |m * B i j - F i j| ≤ 98*c^2/m + if i=j then 7*c else 0

theorem close_blocks {x : Fin n → Space d} {P : Pairing x δ m b} (Y : Projected P s)
    {T : Table h c} {ι : Fin m ≃ T.I} (hc : 0 ≤ c) (hm : 14*c < m)
    (hp : ∀ i, T.p (ι i) = (m:ℝ)⁻¹)
    (hy : ∀ i j a a', ⟪Y.reduced i a,Y.reduced j a'⟫ = ⟪point T ι i a,point T ι j a'⟫) :
    Close c (Blocks.D Y) (fun i j => T.D (ι i) (ι j)) ∧
    Close c (Blocks.A Y) (fun i j => T.A (ι i) (ι j)) ∧
    Close c (Blocks.K Y) (fun i j => T.K (ι i) (ι j)) := by
  have h (i j : Fin m) :
      let r := 98*c^2/m + if i=j then 7*c else 0
      |m * Blocks.D Y i j - T.D (ι i) (ι j)| ≤ r ∧
      |m * Blocks.A Y i j - T.A (ι i) (ι j)| ≤ r ∧
      |m * Blocks.K Y i j - T.K (ι i) (ι j)| ≤ r := by
    intro r
    apply four_error (a' := m * Blocks.A Y j i - T.A (ι j) (ι i))
    intro u v
    have he := point_error hc hm hp i j u v
    rw [← hy,← Blocks.four_identity] at he
    unfold signed at he
    exact le_trans (le_of_eq (congrArg abs (by ring))) he
  exact ⟨fun i j => (h i j).1,fun i j => (h i j).2.1,fun i j => (h i j).2.2⟩

def error (c : ℝ) (m : ℕ) : ℝ := 2*(98*c^2/m)^2 + 2*(7*c)^2/m

theorem Close.hs_le {B : Mat m} {F : Fin m → Fin m → ℝ} (h : Close c B F) (hm : 0 < m) :
    hs (lift B - lift (Recovery.matrix F)) ≤ Real.sqrt (error c m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have he (i j : Fin m) :
      (B - Recovery.matrix F) i j = (m * B i j - F i j)/m := by
    rw [Matrix.sub_apply,Recovery.matrix,Matrix.of_apply,sub_div,mul_div_cancel_left₀ _ hp.ne']
  have hsq (i j : Fin m) : (m * B i j - F i j)^2 ≤
      2*(98*c^2/m)^2 + if i=j then 2*(7*c)^2 else 0 := by
    have hs := sq_le_sq.mpr ((h i j).trans (le_abs_self _))
    split_ifs at hs ⊢ <;> nlinarith only [hs,sq_nonneg (98*c^2/m - 7*c),sq_nonneg (98*c^2/m)]
  rw [← lift_sub,hs,hsSq_lift]
  apply Real.sqrt_le_sqrt
  simp_rw [he,div_pow,← sum_div]
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hsq i j).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.sum_ite_eq,error]
  apply le_of_eq
  field_simp

theorem Close.transfer {B : Mat m} {F : Fin m → Fin m → ℝ} (h : Close c B F) (hm : 0 < m)
    {A : Op} (hA : HS A) {ε : ℝ} (he : error c m < (ε/2)^2) (hp : 0 < ε)
    (ha : hs (lift (Recovery.matrix F) - A) < ε/2) :
    hs (lift B - A) < ε := by
  rw [show lift B - A = lift B - lift (Recovery.matrix F) +
    (lift (Recovery.matrix F) - A) by abel]
  refine (hs_add_le ((lift_fin _).hs.sub (lift_fin _).hs) ((lift_fin _).hs.sub hA)).trans_lt ?_
  have h1 := (h.hs_le hm).trans_lt (Real.sqrt_lt' (by positivity : 0 < ε/2) |>.mpr he)
  linarith

end SC.Repeat
