import SphericalCodes.Affine.Padding

/-!
# Choosing the alphabet and the number of arguments

The largest prime at most √d has ratio tending to one by the supply
of primes. Rounding k/(q−2) upwards loses o(q) arguments for k = o(d).
-/
noncomputable section
namespace SC.Affine
open Filter Asymptotics
open scoped Topology

def PrimeSupply : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ x ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1+ε)*x

def order (d : ℕ) : ℕ := Nat.findGreatest Nat.Prime ⌊√(d:ℝ)⌋₊
def args (k : ℕ → ℕ) (d : ℕ) := length (order d) (k d)

lemma root_tendsto : Tendsto (fun d : ℕ => √(d:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma order_le (d : ℕ) : (order d:ℝ) ≤ √(d:ℝ) :=
  (Nat.cast_le.mpr (Nat.findGreatest_le _)).trans (Nat.floor_le (Real.sqrt_nonneg _))

lemma order_sq (d : ℕ) : order d ^ 2 ≤ d := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (order d)) (order_le d) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact_mod_cast h

lemma order_prime : ∀ᶠ d : ℕ in atTop, 3 ≤ order d ∧ (order d).Prime := by
  filter_upwards [root_tendsto.eventually (eventually_ge_atTop (3:ℝ))] with d hd
  have h : 3 ≤ ⌊√(d:ℝ)⌋₊ := Nat.le_floor (by simpa using hd)
  exact ⟨Nat.le_findGreatest h Nat.prime_three, Nat.findGreatest_spec h Nat.prime_three⟩

lemma order_ratio (prime_supply : PrimeSupply) :
    Tendsto (fun d : ℕ => (order d:ℝ) / √(d:ℝ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := 1 - a
    have hε : 0 < ε := sub_pos.mpr ha
    have hε' : 0 < 1+ε := by linarith
    have h1 : a * (1+ε) < 1 := by unfold ε; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]
    have ht := root_tendsto.atTop_div_const hε'
    filter_upwards [ht.eventually (prime_supply ε hε), eventually_gt_atTop 0] with d hp hd
    obtain ⟨p,hp,_,hl,hu⟩ := hp
    rw [mul_div_cancel₀ _ hε'.ne'] at hu
    have hle : p ≤ order d := Nat.le_findGreatest (Nat.le_floor hu) hp
    have hroot : 0 < √(d:ℝ) := by positivity
    rw [lt_div_iff₀ hroot]
    refine (lt_of_lt_of_le ?_ hl).trans_le (Nat.cast_le.mpr hle)
    rw [lt_div_iff₀ hε']
    linarith only [mul_lt_mul_of_pos_right h1 hroot]
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact ((div_le_one (by positivity : 0 < √(d:ℝ))).mpr (order_le d)).trans_lt ha

lemma order_shift (prime_supply : PrimeSupply) (u : ℝ) :
    Tendsto (fun d : ℕ => ((order d:ℝ)-u) / √(d:ℝ)) atTop (𝓝 1) := by
  simpa only [sub_div,sub_zero] using (order_ratio prime_supply).sub (root_tendsto.const_div_atTop u)

lemma cut_ratio (prime_supply : PrimeSupply) (k : ℕ → ℕ)
    (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d => (cut (order d) (k d):ℝ) / √(d:ℝ)) atTop (𝓝 0) := by
  have h := (hk.div (order_shift prime_supply 2) one_ne_zero).add (root_tendsto.const_div_atTop 1)
  simp only [zero_div, zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [order_prime,eventually_gt_atTop 0] with d hd hd'
  have hq : 0 < (order d:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < order d from hd.1))
  have hr : 0 < √(d:ℝ) := by positivity
  have hb := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (k d)) hq.le)
  refine (div_le_div_of_nonneg_right hb.le hr.le).trans_eq ?_
  rw [add_div,Pi.div_apply]
  congr 1
  rw [← Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [Real.sqrt_sq hr.le]
  field_simp

lemma args_ratio (prime_supply : PrimeSupply) (k : ℕ → ℕ)
    (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d => (args k d:ℝ) / √(d:ℝ)) atTop (𝓝 1) := by
  have hq := order_ratio prime_supply
  have hr := cut_ratio prime_supply k hk
  have h := hq.sub hr
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/2), eventually_gt_atTop 0] with d hd hd' hp
  have hle : cut (order d) (k d) ≤ order d := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : 0 < √(d:ℝ))).mp
      (hd'.trans hd)).le
  rw [args,length,Nat.cast_sub hle,sub_div]

lemma args_tendsto (prime_supply : PrimeSupply) (k : ℕ → ℕ)
    (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d => (args k d:ℝ)) atTop atTop := by
  have h := (args_ratio prime_supply k hk).pos_mul_atTop zero_lt_one root_tendsto
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact div_mul_cancel₀ _ (by positivity)

end SC.Affine
