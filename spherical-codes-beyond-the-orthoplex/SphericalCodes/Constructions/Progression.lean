import Mathlib

/-!
# Divisibility along an arithmetic progression

The mean of the divisibility indicator is 1/p for a modulus coprime
to the common difference. Applying this once more with modulus pq
gives the mixed second moments.
-/

noncomputable section
namespace SC.Constructions
open Filter
open scoped Topology

def meanLimit (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, f j) / n) atTop (𝓝 x)

namespace meanLimit
variable {f g : ℕ → ℝ} {x y : ℝ}

lemma const (x : ℝ) : meanLimit (fun _ ↦ x) x := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma sub (hf : meanLimit f x) (hg : meanLimit g y) :
    meanLimit (fun j ↦ f j - g j) (x - y) := by
  unfold meanLimit at *
  simpa only [Finset.sum_sub_distrib, sub_div] using hf.sub hg

lemma mul_const (hf : meanLimit f x) (c : ℝ) : meanLimit (fun j ↦ f j * c) (x * c) := by
  unfold meanLimit at *
  simpa only [← Finset.sum_mul, div_mul_eq_mul_div] using hf.mul_const c

lemma div_const (hf : meanLimit f x) (c : ℝ) : meanLimit (fun j ↦ f j / c) (x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

lemma sum {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {x : α → ℝ}
    (h : ∀ i ∈ s, meanLimit (f i) (x i)) :
    meanLimit (fun j ↦ ∑ i ∈ s, f i j) (∑ i ∈ s, x i) := by
  unfold meanLimit at *
  simp_rw [Finset.sum_comm (s := Finset.range _), Finset.sum_div (s := s)]
  exact tendsto_finsetSum s h

lemma cutoff (K : ℕ) : meanLimit (fun j ↦ if j < K then 1 else 0) 0 := by
  have hl : Tendsto (fun n : ℕ ↦ (K:ℝ) / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (K:ℝ)
  apply hl.congr'
  filter_upwards [eventually_ge_atTop K] with n hn
  have he : (Finset.range n).filter (fun j ↦ j < K) = Finset.range K := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [Finset.sum_boole, he, Finset.card_range]

end meanLimit

def hit (a b p j : ℕ) : ℝ := if p ∣ a + b*j + 1 then 1 else 0

private lemma divisible_iff_residue (a : ℕ) {b p : ℕ} (hp : 0 < p) (hb : b.Coprime p) :
    ∃ r : ℕ, ∀ j : ℕ, p ∣ a + b*j + 1 ↔ j ≡ r [MOD p] := by
  let : NeZero p := ⟨hp.ne'⟩
  let z : ZMod p := (b : ZMod p)⁻¹ * (-(a : ZMod p) - 1)
  have hu := (ZMod.isUnit_iff_coprime b p).mpr hb
  refine ⟨z.val, fun j ↦ ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    ← hu.mul_right_inj (b := (j:ZMod p)) (c := z), show (b : ZMod p) * z = -(a : ZMod p) - 1 by
      rw [show z = _ from rfl, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]]
  push_cast
  constructor <;> intro he <;> linear_combination he

lemma hit_limit (a : ℕ) {b p : ℕ} (hp : 0 < p) (hb : b.Coprime p) :
    meanLimit (hit a b p) (1 / (p:ℝ)) := by
  obtain ⟨r, hr⟩ := divisible_iff_residue a hp hb
  have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := hi.const_sub (1 / (p:ℝ))
  have hu := hi.const_add (1 / (p:ℝ))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [hit, hr, Finset.sum_boole, ← Nat.count_eq_card_filter_range,
      Nat.count_modEq_card n hp r, Nat.cast_add]
    have hd := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod n p)
    have hm := Nat.mod_lt n hp
    have h₁ : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hm
    have h₂ : 0 ≤ ((n % p : ℕ) : ℝ) := by positivity
    push_cast at hd
    split <;> push_cast <;> field_simp <;> linarith

lemma hit_product (a : ℕ) {b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hbp : b.Coprime p) (hbq : b.Coprime q) :
    meanLimit (fun j ↦ hit a b p j * hit a b q j)
      (if p = q then 1 / (p:ℝ) else 1 / (p:ℝ) * (1 / (q:ℝ))) := by
  by_cases he : p = q
  · subst q
    have heq : (fun j ↦ hit a b p j * hit a b p j) = hit a b p := by
      ext j
      unfold hit
      split <;> simp
    rw [heq, if_pos rfl]
    exact hit_limit a hp.pos hbp
  have hd (n : ℕ) : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h ↦ ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [if_neg he, one_div_mul_one_div]
  have heq : (fun j ↦ hit a b p j * hit a b q j) = hit a b (p*q) := by
    ext j
    unfold hit
    by_cases h₁ : p ∣ a + b*j + 1 <;> by_cases h₂ : q ∣ a + b*j + 1 <;> simp [hd, h₁, h₂]
  rw [heq, ← Nat.cast_mul]
  exact hit_limit a (Nat.mul_pos hp.pos hq.pos) (hbp.mul_right hbq)

end SC.Constructions
