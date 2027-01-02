import SphericalCodes.Spectral.AffinePadding
import SphericalCodes.Affine.Scales

/-! # Failure of pairing at the transition ceiling

The normalized affine core has products bounded below by `-2/√l`.
Padding may spoil the defect bound on twice the number of added axes.
Their contribution is negligible since the core fills asymptotically
all dimensions.
-/

noncomputable section
namespace SC.Spectral.Example
open SC.Affine EndStatement Filter Asymptotics
open scoped Topology

variable (pr : PrimeSupply) (k : ℕ → ℕ)

def dim (d : ℕ) := args k d * (order d-1) + 1

def ceiling (d : ℕ) := adjusted (order d) (args k d)

include pr

private theorem dim_limit (hk : Tendsto (fun d => (k d:ℝ)/d) atTop (𝓝 0)) :
    Tendsto (fun d => (dim k d:ℝ)/d) atTop (𝓝 1) := by
  have ht := ((args_ratio pr k hk).mul (order_shift pr 1)).add
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop 1)
  rw [one_mul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [order_prime] with d hd
  rw [dim,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ order d),
    Nat.cast_one,add_div,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem ratio_limit (hk : Tendsto (fun d => (k d:ℝ)/scale d) atTop (𝓝 0)) :
    Tendsto (ratio k) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun d => by unfold ratio; positivity)) ?_
    (majorant_limit pr k hk)
  filter_upwards [order_prime,eventually_gt_atTop 0] with d hd hd'
  exact ratio_le k hd.1 hd'

private theorem ceiling_limit (hk : Tendsto (fun d => (k d:ℝ)/scale d) atTop (𝓝 0)) :
    Tendsto (fun d => scale d * ceiling k d) atTop (𝓝 (1/2)) := by
  have hr := ratio_limit pr k hk
  have ht := (factor_limit pr k (profile_small k hk) 1).div (hr.const_sub 2) (by norm_num)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [order_prime, hr.eventually_lt_const zero_lt_one,
    (args_tendsto pr k (profile_small k hk)).eventually (eventually_ge_atTop (2:ℝ))] with d hq h hl
  have hl' : 2 ≤ args k d := by exact_mod_cast hl
  rw [Pi.div_apply,factor_eq,ceiling,adjusted,beta_eq k hl',
    show 2*alpha (order d) (args k d) - alpha (order d) (args k d)*ratio k d =
      alpha (order d) (args k d) * (2-ratio k d) by ring]
  have hp := alpha_pos hq.1 hl'
  have hs : 0 < 2-ratio k d := by linarith
  field_simp

private theorem exists_code (hk : Tendsto (fun d => (k d:ℝ)/scale d) atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∃ x : Fin (2*d+k d) → Space d, Code x (ceiling k d) ∧
      ((2*d+k d:ℕ):ℝ)*(1-2*rounding k d) - 2*((d:ℝ)-dim k d) ≤ ∑ i, SC.defect x i := by
  filter_upwards [order_prime,(ratio_limit pr k hk).eventually_lt_const zero_lt_one,
    (args_tendsto pr k (profile_small k hk)).eventually (eventually_ge_atTop (2:ℝ))] with d hq hr hl
  have hl' : 2 ≤ args k d := by exact_mod_cast hl
  have hα := alpha_pos hq.1 hl'
  have hβ : beta (order d) (args k d) ≤ alpha (order d) (args k d) := by
    rw [beta_eq k hl']
    exact mul_le_of_le_one_right hα.le hr.le
  have hs : 0 ≤ ceiling k d := div_nonneg (sq_nonneg _) (by linarith)
  obtain ⟨hd,hn⟩ := sizes (k := k d) hq.1 (order_sq d) hl'
  rw [rounding,mul_one_div]
  exact pad_core (core hq.1 hq.2 hl' (Nat.sub_le _ _) hβ) hs (by positivity) hd hn

/-- The balanced affine codes show that the fixed saving below the
transition ceiling in the pairing theorem is essential. -/
theorem unpaired_example
    (hk : (fun d => (k d:ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)^((3:ℝ)/4))) :
    ∃ (s : ℕ → ℝ) (x : ∀ d, Fin (2*d+k d) → Space d),
      (∀ᶠ d in atTop, Code (x d) (s d)) ∧
      Tendsto (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)*s d) atTop (𝓝 (1/2)) ∧
      Tendsto (fun d => (∑ i, SC.defect (x d) i) / (d:ℝ)) atTop (𝓝 2) := by
  have hk' := profile_small k hk.tendsto_div_nhds_zero
  let f (d : ℕ) := ((2*d+k d:ℕ):ℝ)/d
  have hf : Tendsto f atTop (𝓝 2) := by
    have hh := hk'.const_add 2
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    simp [f,add_div,hd.ne']
  have hu := ceiling_limit pr k hk.tendsto_div_nhds_zero
  have hs : Tendsto (ceiling k) atTop (𝓝 0) := by
    refine (hu.div_atTop scale_top).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact mul_div_cancel_left₀ _ (scale_pos hd).ne'
  obtain ⟨N,hN⟩ := (exists_code pr k hk.tendsto_div_nhds_zero).exists_forall_of_atTop
  let x (d : ℕ) : Fin (2*d+k d) → Space d :=
    if h : N ≤ d then (hN d h).choose else 0
  have hx : ∀ᶠ d in atTop, Code (x d) (ceiling k d) ∧
      ((2*d+k d:ℕ):ℝ)*(1-2*rounding k d) - 2*((d:ℝ)-dim k d) ≤ ∑ i, SC.defect (x d) i := by
    filter_upwards [eventually_ge_atTop N] with d h
    rw [show x d = (hN d h).choose by simp [x,h]]
    exact (hN d h).choose_spec
  have hlo := (hf.mul (((rounding_limit pr k hk').const_mul 2).const_sub 1)).sub
    (((dim_limit pr k hk').const_sub 1).const_mul 2)
  have hhi := hf.mul (hs.const_add 1)
  norm_num at hlo hhi
  refine ⟨ceiling k,x,hx.mono (fun _ h => h.1),hu,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_⟩
  · filter_upwards [hx,eventually_gt_atTop 0] with d h hd
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    refine le_trans ?_ (div_le_div_of_nonneg_right h.2 hp.le)
    unfold f
    apply le_of_eq
    field_simp
  · filter_upwards [hx,eventually_gt_atTop 0] with d h hd
    refine (div_le_div_of_nonneg_right (defect_upper h.1 (by omega)) (Nat.cast_nonneg _)).trans_eq ?_
    unfold f
    ring

end SC.Spectral.Example
