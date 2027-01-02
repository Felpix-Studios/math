import PaperStatements
import SphericalCodes.Bounds.Limits
import SphericalCodes.Bounds.Transition

/-!
# One profile for fixed, growing and oscillating excess

An exceptional set argument removes the hypothesis that the excess
converges. On dimensions where the estimate already holds, replace the
excess by the integer part of √d. The modified excess tends to infinity
because every fixed positive excess eventually satisfies the estimate.
-/

noncomputable section
namespace SC.Profile
open EndStatement Filter Asymptotics Fixed
open scoped Topology

lemma splice {P : ℕ → ℕ → Prop}
    (fixed : ∀ j : ℕ, 0 < j → ∀ᶠ d in atTop, P d j)
    (growing : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      (fun d => (k d:ℝ)) =o[atTop] Affine.scale → ∀ᶠ d in atTop, P d (k d))
    (k : ℕ → ℕ) (hk : ∀ d, 0 < k d) (ho : (fun d => (k d:ℝ)) =o[atTop] Affine.scale) :
    ∀ᶠ d in atTop, P d (k d) := by
  classical
  let j := fun d => if P d (k d) then Nat.sqrt d else k d
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    have ht : ∀ᶠ d in atTop, ∀ i : Fin r, 0 < i.val → P d i.val :=
      eventually_all.mpr fun i => eventually_imp_distrib_left.mpr (fixed i.val)
    filter_upwards [ht,eventually_ge_atTop (r*r)] with d h hd
    unfold j
    split
    · exact Nat.le_sqrt.mpr hd
    · exact le_of_not_gt (fun hlt => ‹¬P d (k d)› (h ⟨_,hlt⟩ (hk d)))
  have hsmall : (fun d => (j d:ℝ)) =o[atTop] Affine.scale := by
    apply isLittleO_iff.mpr
    intro ε hε
    have ht := Real.tendsto_sqrt_atTop.comp Affine.root_tendsto
    filter_upwards [ho.bound hε, ht.eventually (eventually_ge_atTop (1/ε))] with d h hlarge
    unfold j
    split
    · rw [Real.norm_eq_abs, Nat.abs_cast, Affine.scale_eq, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hle : (d.sqrt:ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by
        exact_mod_cast (show d.sqrt ^ 2 ≤ d by simpa [sq] using Nat.sqrt_le d))
      have h1 : 1 ≤ Real.sqrt (Real.sqrt d) * ε := (div_le_iff₀ hε).mp hlarge
      linarith only [hle,mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg d)]
    · exact h
  filter_upwards [growing j hj hsmall] with d hd
  by_contra hx
  exact hx (by simpa only [j,if_neg hx] using hd)

lemma min_equiv {a b t : ℕ → ℝ} (hab : a ~[atTop] b)
    (hb : ∀ᶠ d in atTop, 0 ≤ b d) (ht : ∀ᶠ d in atTop, 0 ≤ t d) :
    (fun d => min (a d) (t d)) ~[atTop] (fun d => min (b d) (t d)) := by
  apply isLittleO_iff.mpr
  intro ε he
  let η := min ε 1
  have hη : 0 < η := lt_min he zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  filter_upwards [(show (a - b) =o[atTop] b from hab).bound hη,hb,ht] with d h h1 h2
  simp only [Real.norm_eq_abs,Pi.sub_apply,abs_of_nonneg h1] at h
  simp only [Real.norm_eq_abs,Pi.sub_apply,abs_of_nonneg (le_min h1 h2)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show η ≤ ε from min_le_left _ _) (le_min h1 h2))
  have ha := abs_le.mp h
  rcases le_total (b d) (t d) with hx|hx
  · rw [min_eq_left hx]
    exact abs_le.mpr ⟨by rw [le_sub_iff_add_le]; exact le_min (by linarith) (by nlinarith),
      by linarith [min_le_left (a d) (t d)]⟩
  · rw [min_eq_right hx]
    refine abs_le.mpr ⟨?_, by nlinarith [min_le_right (a d) (t d)]⟩
    rw [le_sub_iff_add_le]
    exact le_min (by nlinarith) (by nlinarith)

lemma rounded : (fun k : ℕ => Real.sqrt (↑((k+1)/2 : ℕ) : ℝ)) ~[atTop]
    fun k : ℕ => Real.sqrt ((k:ℝ)/2) := by
  apply isLittleO_iff.mpr
  intro ε he
  have ht : Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ)/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (1/ε))] with k hk
  let y : ℝ := ↑((k+1)/2 : ℕ)
  have hl : (k:ℝ) ≤ 2*y := by unfold y; exact_mod_cast (show k ≤ 2*((k+1)/2) by omega)
  have hu : 2*y ≤ (k:ℝ)+1 := by unfold y; exact_mod_cast (show 2*((k+1)/2) ≤ k+1 by omega)
  have h1 : 1 ≤ Real.sqrt ((k:ℝ)/2)*ε := (div_le_iff₀ he).mp hk
  change ‖Real.sqrt y - Real.sqrt ((k:ℝ)/2)‖ ≤ ε * ‖Real.sqrt ((k:ℝ)/2)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))]
  have hu' : Real.sqrt y ≤ Real.sqrt ((k:ℝ)/2) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)/2),
        Real.sqrt_nonneg ((k:ℝ)/2)]
  linarith

def profile (d k : ℕ) := min (kappa ((k+1)/2)) ((d:ℝ)^(1/4:ℝ)/2)

lemma quarter (d : ℕ) : (d:ℝ)^(1/4:ℝ) = Real.sqrt (Real.sqrt d) := by
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num,Real.rpow_mul (by positivity)]
  simp [Real.sqrt_eq_rpow]

lemma large (pr : Affine.PrimeSupply) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (ho : (fun d => (k d:ℝ)) =o[atTop] Affine.scale) :
    (fun d : ℕ => (d:ℝ) * ρ d (2*d+k d)) ~[atTop] fun d => profile d (k d) := by
  have hk' : Tendsto (fun d => (k d+1)/2) atTop atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (2*r))] with d hd
    omega
  have he := ((kappa_equiv pr).comp_tendsto hk').trans (rounded.comp_tendsto hk)
  have hpr : (fun d => profile d (k d)) ~[atTop] fun d => (d:ℝ) * branch d (k d) := by
    refine (min_equiv (t := fun d : ℕ => (d:ℝ)^(1/4:ℝ)/2) he
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (Eventually.of_forall fun _ => by positivity)
      ).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [branch, mul_min_of_nonneg _ _ (Nat.cast_nonneg d), mul_div_cancel₀ _ (by positivity),quarter]
    congr 1
    have ht := Affine.scale_pos hd
    rw [← mul_div_assoc,div_eq_div_iff (by norm_num) (by positivity)]
    linarith [scale_mul (d := d)]
  exact (IsEquivalent.mul (IsEquivalent.refl (u := fun d : ℕ => (d:ℝ))) (phase pr k hk ho)).trans hpr.symm

lemma small (k : ℕ) (hk : 0 < k) :
    (fun d : ℕ => (d:ℝ) * ρ d (2*d+k)) ~[atTop] fun d => profile d k := by
  let h := (k+1)/2
  have hh : 1 ≤ h := by unfold h; omega
  have hp : 0 < kappa h := lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hh)) (kappa_lower hh)
  have he : Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+k)) atTop (𝓝 (kappa h)) := by
    rcases (show k = 2*h-1 ∨ k = 2*h by unfold h; omega) with he|he
    · exact (common_limits hh).1.congr' (Eventually.of_forall fun _ => by
        congr 2; omega)
    · exact (common_limits hh).2.congr' (Eventually.of_forall fun _ => by
        congr 2; omega)
  apply ((isEquivalent_const_iff_tendsto hp.ne').mpr he).congr_right
  filter_upwards [(Real.tendsto_sqrt_atTop.comp Affine.root_tendsto).eventually
    (eventually_ge_atTop (2*kappa h))] with d hd
  unfold profile
  rw [quarter]
  exact (min_eq_left (show kappa h ≤ Real.sqrt (Real.sqrt d) / 2 from
    (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm]; exact hd))).symm

theorem formula (pr : Affine.PrimeSupply) : PaperStatements.Corollary_1_4 := by
  intro κ hκ k hk ho
  have eq (d : ℕ) : κ ((k d+1)/2) = kappa ((k d+1)/2) :=
    tendsto_nhds_unique (hκ _ (by have := hk d; omega)) (common_limits (by have := hk d; omega)).2
  simp_rw [eq]
  apply isLittleO_iff.mpr
  intro ε hε
  let P := fun d j : ℕ => ‖(d:ℝ)*ρ d (2*d+j) - profile d j‖ ≤ ε*‖profile d j‖
  exact splice (P := P) (fun j hj => (show _ =o[atTop] _ from small j hj).bound hε)
    (fun j hj h => (show _ =o[atTop] _ from large pr j hj h).bound hε) k hk ho

end SC.Profile
