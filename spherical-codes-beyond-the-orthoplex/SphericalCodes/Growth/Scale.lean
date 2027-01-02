import SphericalCodes.Growth.CenterEntries
import SphericalCodes.Growth.CenterSpectrum
import SphericalCodes.Growth.Frame

/-!
# Uniform estimates in the transition range

Write T = d^(1/8), so the scale of the defect is H = T⁶. We collect
finite inequalities with explicit constants, allowing a fixed positive
choice of cutoff before the dimension is taken large.
-/

noncomputable section
namespace SC.Growth
open EndStatement Finset Matrix SC.Spectral
open scoped RealInnerProductSpace

variable {d n m b k : ℕ} {s δ T C p : ℝ} {x : Fin n → Space d}

structure Window (T s : ℝ) (n : ℕ) : Prop where
  large : 2 ≤ T
  pos : 0 < s
  small : s*T^6 ≤ 1
  size : (n:ℝ) ≤ 3*T^8

namespace Window

variable (w : Window T s n)
include w

lemma one : 1 ≤ T := by linarith only [w.large]
lemma tpos : 0 < T := by linarith only [w.large]
lemma tiny : s < 1/8 := by
  have hT := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) w.large 6
  linarith only [w.pos, mul_le_mul_of_nonneg_left hT w.pos.le, w.small]
lemma pairs (P : Pairing x δ m b) : (m:ℝ) ≤ 2*T^8 := by
  have h : 2*(m:ℝ)+b = n := by exact_mod_cast P.count
  linarith only [h, w.size, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) n]
lemma ms (P : Pairing x δ m b) : m*s ≤ 2*T^2 := by
  linarith only [mul_le_mul_of_nonneg_right (w.pairs P) w.pos.le,
    mul_le_mul_of_nonneg_right w.small (sq_nonneg T)]
lemma bs (P : Pairing x δ m b) : b*s ≤ 3*T^2 := by
  have hb : (b:ℝ) ≤ 3*T^8 := (Nat.cast_le.mpr (by have := P.count; omega : b ≤ n)).trans w.size
  linarith only [mul_le_mul_of_nonneg_right hb w.pos.le,
    mul_le_mul_of_nonneg_right w.small (sq_nonneg T)]
lemma bs' (hC : 0 < C) (hb : (b:ℝ) ≤ C*T^6) : b*s ≤ C := by
  linarith only [mul_le_mul_of_nonneg_right hb w.pos.le, mul_le_mul_of_nonneg_left w.small hC.le]

end Window

/-- Trace and second moment of the center Gram. -/
def mass (P : Pairing x δ m b) := ∑ i, ‖P.U i‖^2
def moment (P : Pairing x δ m b) := frobSq (gram ℝ P.U)

lemma mass_nn (P : Pairing x δ m b) : 0 ≤ mass P := sum_nonneg fun _ _ => sq_nonneg _
lemma moment_nn (P : Pairing x δ m b) : 0 ≤ moment P := frobSq_nn _

lemma mass_le (P : Pairing x δ m b) (h : Code x s) (hd : δ ≤ 1) : mass P ≤ m := by
  have h1 := sum_le_sum (s := univ) fun i _ =>
    (center_bound P h i).trans (by linarith : δ / 2 ≤ 1)
  simpa [mass] using h1

private def oddConstant (C : ℝ) (N : ℕ) :=
  16*C + 3*C^2 + 2*((N:ℝ)*(1+2*C)^4 + (1+2*C)^(2*N+3)) / N

private lemma odd_bound (w : Window T s n) (hC : 0 < C) (hb : (b:ℝ) ≤ C*T^6)
    (N : ℕ) (hN : 0 < N) : oddError s b N ≤ 2*b/N + oddConstant C N := by
  let q := s/(1-s)
  have hs := w.pos
  have ht : 0 < 1-s := by linarith only [w.tiny]
  have hq : 0 < q := div_pos hs ht
  have hq' : q ≤ 2*s := by
    rw [show q = _ by rfl, div_le_iff₀ ht]
    nlinarith [w.tiny]
  have hb' := w.bs' hC hb
  have h1 : b*q ≤ 2*C := by
    linarith only [hb', mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) b)]
  have h2 : b*(4*q + 4*q^2) ≤ 16*C := by
    have hq2 : q^2 ≤ q := by
      nlinarith only [mul_le_mul_of_nonneg_right (by linarith [w.tiny] : q ≤ 1) hq.le]
    linarith only [h1, mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg (α := ℝ) b)]
  have h3 : 2*((b:ℝ) + (N*(1+b*q)^4 + (1+b*q)^(2*N+3))) / N ≤
      2*((b:ℝ) + (N*(1+2*C)^4 + (1+2*C)^(2*N+3))) / N := by gcongr
  unfold oddError oddConstant
  dsimp only
  unfold q at h2 h3
  conv_rhs at h3 => rw [mul_add, add_div]
  linarith only [h2, h3, pow_le_pow_left₀ (by positivity) hb' 2]

def frameConstant (C : ℝ) (N : ℕ) := 360 + 360*(C+1) + oddConstant C N

lemma frameConstant_pos (hC : 0 < C) (N : ℕ) : 0 < frameConstant C N := by
  unfold frameConstant oddConstant
  positivity

lemma frame_scale (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hn : n = 2*d+k) (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hC : 0 < C) (hb : (b:ℝ) ≤ C*T^6) (N : ℕ) (hN : 0 < N) :
    20*mass P + (∑ i, SC.defect x i) + 6*k ≤
      48*moment P + 24*b*δ + 2*b/N + frameConstant C N * T^5 := by
  have ht := w.tpos
  have hs := w.pos
  have h0 := joint_frame P h hs (by linarith [w.tiny]) hn hk N hN
  have h1 := pow_le_pow_left₀ (by positivity) (w.ms P) 2
  have h2 : s * mass P ≤ 2*T^2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (mass_le P h hd') hs.le).trans (w.ms P)
  have h3 : b*m*s^2 ≤ 6*T^4 := by
    linarith only [mul_le_mul (w.bs P) (w.ms P) (by positivity) (by positivity)]
  have h4 : cross P s ≤ b*δ + 15*(C+1)*T^5 := by
    apply (cross_le P h hs hd hd' w.one w.small (w.pairs P)).trans
    apply add_le_add le_rfl
    rw [div_le_iff₀ ht]
    linarith only [hb]
  have h5 := odd_bound w hC hb N hN
  have h6 : oddConstant C N ≤ oddConstant C N * T^5 := by
    apply le_mul_of_one_le_right (by unfold oddConstant; positivity)
    exact one_le_pow₀ w.one
  have h7 : T^2 ≤ T^5 := pow_le_pow_right₀ w.one (by decide)
  have h8 : T^4 ≤ T^5 := pow_le_pow_right₀ w.one (by decide)
  unfold mass at h2
  unfold mass moment frameConstant
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

lemma center_scale (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) (hpd : 3*δ ≤ 2*p) :
    (2*p - 3*δ)*moment P ≤ p^2 * mass P + (m*s)^3 + 24*T^4 := by
  have ht := w.tpos
  have hs := w.pos
  have h0 := spectral_center hs hd.le hp hpd (posSemidef_gram ℝ P.U)
    (fun i => show gram ℝ P.U i i ≤ δ by
      rw [gram_apply, real_inner_self_eq_norm_sq]
      linarith only [center_bound P h i, hd]) (center_off P h)
  have h1 : p*(m*s)^2 ≤ (2*T^2)^2 := by
    apply (mul_le_of_le_one_left (sq_nonneg _) hp').trans
    exact pow_le_pow_left₀ (by positivity) (w.ms P) 2
  have h2 : p*s*mass P ≤ 2*T^2 := by
    rw [mul_assoc]
    apply (mul_le_of_le_one_left (mul_nonneg hs.le (mass_nn P)) hp').trans
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (mass_le P h hd') hs.le).trans (w.ms P)
  have h3 : T^2 ≤ T^4 := pow_le_pow_right₀ w.one (by decide)
  have ht' : (gram ℝ P.U).trace = mass P := by simp [Spectral.trace_sum, gram_apply, mass]
  simp only [ht', Fintype.card_fin] at h0
  unfold moment
  linarith only [h0,h1,h2,h3]

lemma center_crude (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hd : 0 < δ) (hd' : δ ≤ 1/24) :
    48 * moment P ≤ 8 * mass P + 4096 * T^6 := by
  have h0 := center_scale P h w hd (by linarith) (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith)
  have hs := w.pos
  have h1 := pow_le_pow_left₀ (by positivity) (w.ms P) 3
  have h2 := mul_le_mul_of_nonneg_right hd' (moment_nn P)
  have h3 : T^4 ≤ T^6 := pow_le_pow_right₀ w.one (by decide)
  linarith only [h0,h1,h2,h3]

def total (x : Fin n → Space d) := ∑ i, SC.defect x i

lemma total_mass (P : Pairing x δ m b) (h : Code x s) (hd : 0 < δ) :
    4 * mass P ≤ total x := by
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg b) hd.le)).trans (P.budget h)

lemma initial_scale (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hn : n = 2*d+k) (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1/24)
    (hC : 0 < C) (hb : (b:ℝ) ≤ C*T^6) :
    total x ≤ (4096 + 3*C + frameConstant C 1)*T^6 := by
  have h0 := frame_scale P h w hn hk hd (by linarith) hC hb 1 (by decide)
  norm_num only [Nat.cast_one, div_one] at h0
  have h1 : 24*b*δ ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) b)]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.one (by decide : 5 ≤ 6))
    (frameConstant_pos hC 1).le
  unfold total
  linarith only [h0,h1,h2,hb,center_crude P h w hd hd', mass_nn P, Nat.cast_nonneg (α := ℝ) k]

private lemma entry_terms {M L : ℝ} (w : Window T s n) (hM : 0 ≤ M) (hM' : M ≤ 2*T^8)
    (hL : 0 ≤ L) (hL' : L ≤ T^6) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    2*p*(M*s)^2 + s * (L + M*(T^3)⁻¹)^2 + M^2*(p^2*s^3 / ((T^3)⁻¹)^2) +
      (2*p*δ + (δ+(T^3)⁻¹)^2 + p^2)*L ≤
      p^2 * L + s*L^2 + 4*δ*T^6 + 22*T^5 := by
  have ht := w.tpos
  have hs := w.pos
  have hms : M*s ≤ 2*T^2 := by
    linarith only [mul_le_mul_of_nonneg_right hM' hs.le,
      mul_le_mul_of_nonneg_right w.small (sq_nonneg T)]
  have h1 : 2*p*(M*s)^2 ≤ 8*T^4 := by
    linarith only [mul_le_mul hp' (pow_le_pow_left₀ (by positivity) hms 2)
      (sq_nonneg _) zero_le_one]
  have h2 : M*(T^3)⁻¹ ≤ 2*T^5 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hM']
  have h3 : s * (L + M*(T^3)⁻¹)^2 ≤ s*L^2 + 4*T^5 + 4*T^4 := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h2) 2) hs.le).trans
    have hsl := (mul_le_mul_of_nonneg_left hL' hs.le).trans w.small
    linarith only [mul_le_mul_of_nonneg_right hsl (by positivity : 0 ≤ T^5),
      mul_le_mul_of_nonneg_right w.small (by positivity : 0 ≤ T^4)]
  have h4 : M^2*(p^2*s^3 / ((T^3)⁻¹)^2) ≤ 4*T^4 := by
    rw [inv_pow, div_inv_eq_mul]
    calc
      _ = (M*s)^2 * (p^2 * (s*T^6)) := by ring
      _ ≤ (2*T^2)^2 * (1^2 * (1:ℝ)) := by gcongr; exact w.small
      _ = _ := by ring
  have h5 : (δ+(T^3)⁻¹)^2 ≤ 2*δ + 2*(T^6)⁻¹ := by
    have hi : ((T^3)⁻¹)^2 = (T^6)⁻¹ := by rw [inv_pow, ← pow_mul]
    linarith only [sq_nonneg (δ-(T^3)⁻¹), hi, mul_le_mul_of_nonneg_right hd' hd.le]
  have h6 : (2*p*δ + (δ+(T^3)⁻¹)^2)*L ≤ 4*δ*T^6 + 2 := by
    apply (mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ 2*p*δ + (δ+(T^3)⁻¹)^2)).trans
    have hh : 2*p*δ + (δ+(T^3)⁻¹)^2 ≤ 4*δ + 2*(T^6)⁻¹ := by
      linarith only [h5,mul_le_mul_of_nonneg_right hp' hd.le]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ T^6),
      inv_mul_cancel₀ (by positivity : T^6 ≠ 0)]
  linarith only [h1, h3, h4, h6, pow_le_pow_right₀ w.one (by decide : 4 ≤ 5), one_le_pow₀ w.one (n:=5)]

lemma entry_scale (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) (hl : mass P ≤ T^6) :
    2*p*moment P ≤ p^2 * mass P + s * mass P ^ 2 + 4*δ*T^6 + 22*T^5 := by
  have ht := w.tpos
  have h0 := entry_center w.pos hp (by positivity : 0 < (T^3)⁻¹) (posSemidef_gram ℝ P.U)
    (fun i => show gram ℝ P.U i i ≤ δ by
      rw [gram_apply, real_inner_self_eq_norm_sq]
      linarith only [center_bound P h i, hd]) (center_off P h)
  have ht' : (gram ℝ P.U).trace = mass P := by simp [Spectral.trace_sum, gram_apply, mass]
  simp only [ht', Fintype.card_fin] at h0
  exact h0.trans (entry_terms w (by positivity) (w.pairs P) (mass_nn P) hl hp hp' hd hd')

end SC.Growth
