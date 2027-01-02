import PaperStatements
import Mathlib

/-! # The lower boundary at excess of order d^(3/4) -/

noncomputable section
namespace SC.Capacity
open Filter EndStatement
open scoped Topology

private def region (c : ℝ) : Set ℝ := {a : ℝ | 0 ≤ a ∧ 2*c ≤ (2*a)^3 ∧
  2 ≤ (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3)}

private theorem region_closed (c : ℝ) : IsClosed (region c) := by
  change IsClosed (Set.Ici (0:ℝ) ∩ ({a : ℝ | 2*c ≤ (2*a)^3} ∩
    {a : ℝ | 2 ≤ (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3)}))
  exact isClosed_Ici.inter ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop (disch := norm_num))))

private theorem region_nonempty {c : ℝ} (hc : 0 ≤ c) : (region c).Nonempty := by
  have h : 2*c ≤ (2*(c+1))^3 := by
    have hx := pow_le_pow_right₀ (show 1 ≤ 2*(c+1) by linarith) (by decide : 1 ≤ 3)
    linarith
  refine ⟨c+1,by positivity,h,?_⟩
  have h4 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
    (show 2 ≤ 2*(c+1) by linarith) 4
  linarith only [h4, Real.rpow_nonneg (sub_nonneg.mpr h) ((4:ℝ)/3)]

theorem boundary_mem {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ boundary c ∧ 2*c ≤ (2*boundary c)^3 ∧
      2 ≤ (2*boundary c)^4 + ((2*boundary c)^3 - 2*c)^((4:ℝ)/3) :=
  (region_closed c).csInf_mem (region_nonempty hc) ⟨0,fun _ ha => ha.1⟩

theorem below_boundary {a c : ℝ} (ha : 0 ≤ a) (hlt : a < boundary c) :
    ¬(2*c ≤ (2*a)^3 ∧ 2 ≤ (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3)) :=
  fun h => hlt.not_ge (csInf_le (s := region c) ⟨0,fun _ hx => hx.1⟩ ⟨ha,h⟩)

theorem boundary_half {c : ℝ} (hc : 0 ≤ c) : 1/2 ≤ boundary c := by
  obtain ⟨h0,h1,h2⟩ := boundary_mem hc
  by_contra! h
  have hh : 2 * boundary c < 1 := by linarith
  have h3 := pow_lt_one₀ (by positivity : 0 ≤ 2 * boundary c) hh (by decide : (3:ℕ) ≠ 0)
  linarith only [h2, pow_lt_one₀ (by positivity : 0 ≤ 2 * boundary c) hh (by decide : (4:ℕ) ≠ 0),
    Real.rpow_lt_one (sub_nonneg.mpr h1) (by linarith) (by norm_num : 0 < (4:ℝ)/3)]

theorem boundary_zero : boundary 0 = 1/2 := by
  apply le_antisymm _ (boundary_half le_rfl)
  apply csInf_le (s := region 0) ⟨0,fun _ hx => hx.1⟩
  norm_num [region]

theorem boundary_gt {c : ℝ} (hc : 0 < c) : 1/2 < boundary c := by
  refine (boundary_half hc.le).lt_of_ne ?_
  intro he
  obtain ⟨_,h1,h2⟩ := boundary_mem hc.le
  rw [← he] at h1 h2
  norm_num at h1 h2
  linarith only [h2, Real.rpow_lt_one (show 0 ≤ 1 - 2*c by linarith)
    (show 1 - 2*c < 1 by linarith) (by norm_num : 0 < (4:ℝ)/3)]

theorem boundary_cube {c : ℝ} (hc : 0 ≤ c) :
    (c/4)^((1:ℝ)/3) ≤ boundary c := by
  obtain ⟨h0,h1,_⟩ := boundary_mem hc
  apply (pow_le_pow_iff_left₀ (by positivity) h0 (by decide : (3:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  linarith

/-- The strict monotonicity makes the minimizing threshold unique. -/
theorem boundary_strict {a b c : ℝ} (ha : 0 ≤ a) (ha' : 2*c ≤ (2*a)^3) (hab : a < b) :
    (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3) <
      (2*b)^4 + ((2*b)^3 - 2*c)^((4:ℝ)/3) := by
  have h : 2*a < 2*b := by linarith
  exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ h (by positivity) (by decide))
    (Real.rpow_le_rpow (sub_nonneg.mpr ha')
      (sub_le_sub_right (pow_le_pow_left₀ (by positivity) h.le 3) _) (by norm_num))

private theorem tight {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) :
    (2*boundary c)^4 + ((2*boundary c)^3 - 2*c)^((4:ℝ)/3) = 2 := by
  let F (a : ℝ) := (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3)
  have h : 1/2 ≤ boundary c := boundary_half hc
  have hp : 0 < boundary c := by linarith
  have h3 : 2*c < (2*boundary c)^3 :=
    lt_of_lt_of_le (by linarith : 2*c < 1) (one_le_pow₀ (by linarith))
  apply le_antisymm _ (boundary_mem hc).2.2
  by_contra! hf
  have hv : Tendsto F (𝓝[<] boundary c) (𝓝 (F (boundary c))) := by
    have hcont : Continuous F := by unfold F; fun_prop (disch := norm_num)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun a : ℝ => (2*a)^3) (𝓝[<] boundary c) (𝓝 ((2*boundary c)^3)) :=
    (show Continuous (fun a : ℝ => (2*a)^3) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hl : ∀ᶠ a in 𝓝[<] boundary c, a < boundary c := self_mem_nhdsWithin
  have hr : ∀ᶠ a in 𝓝[<] boundary c, 0 < a :=
    (eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,hlt,ha,ha3,ha4⟩ := (hl.and (hr.and
    ((hw.eventually_const_lt h3).and (hv.eventually_const_lt hf)))).exists
  exact below_boundary ha.le hlt ⟨ha3.le,ha4.le⟩

private theorem remainder {x c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (hh : (x-1)^2 ≤ 4*c^2) :
    0 ≤ x^3 - 1 - 3*(x-1) ∧ x^3 - 1 - 3*(x-1) ≤ 16*c^2 ∧
    0 ≤ x^4 - 1 - 4*(x-1) ∧ x^4 - 1 - 4*(x-1) ≤ 44*c^2 := by
  rw [show x^3 - 1 - 3*(x-1) = (x+2)*(x-1)^2 by ring,
    show x^4 - 1 - 4*(x-1) = (x^2+2*x+3)*(x-1)^2 by ring]
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · linarith only [mul_le_mul (show x+2 ≤ 4 by linarith) hh (sq_nonneg _) (by norm_num)]
  · linarith only [mul_le_mul (show x^2+2*x+3 ≤ 11 by nlinarith) hh (sq_nonneg _) (by norm_num)]

/-- A quantitative form of the expansion at zero. -/
theorem boundary_error {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) :
    |boundary c - 1/2 - c/6| ≤ 7*c^2 := by
  let u := 2 * boundary c
  let v := (u^3 - 2*c)^((1:ℝ)/3)
  have hu : 1 ≤ u := by unfold u; linarith [boundary_half hc]
  have hu' : 0 ≤ u := by linarith
  have hr : 0 ≤ u^3 - 2*c := sub_nonneg.mpr (boundary_mem hc).2.1
  have hv : 0 ≤ v := Real.rpow_nonneg hr _
  have h3 : v^3 = u^3 - 2*c := by
    unfold v
    rw [← Real.rpow_mul_natCast hr]
    norm_num
  have h4 : u^4 + v^4 = 2 := by
    unfold v
    rw [← Real.rpow_mul_natCast hr, show (1:ℝ)/3 * ↑(4:ℕ) = (4:ℝ)/3 by norm_num]
    exact tight hc hc'
  have hv' : v ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hv zero_le_one (by decide : (4:ℕ) ≠ 0)).mp
    linarith only [one_le_pow₀ hu (n := 4), h4]
  have hu2 : u ≤ 2 := by
    apply (pow_le_pow_iff_left₀ hu' (by norm_num : (0:ℝ) ≤ 2) (by decide : (4:ℕ) ≠ 0)).mp
    linarith only [h4, pow_nonneg hv 4]
  have hd : u-v ≤ 2*c := by
    have h1 : 1 ≤ u^2 + u*v + v^2 := by nlinarith
    linarith only [h3, mul_le_mul_of_nonneg_right h1 (show 0 ≤ u-v by linarith)]
  obtain ⟨hU1,hU2,hU3,hU4⟩ := remainder hu' hu2
    (show (u-1)^2 ≤ 4*c^2 by
      nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hu) (show u-1 ≤ 2*c by linarith) 2])
  obtain ⟨hV1,hV2,hV3,hV4⟩ := remainder hv (show v ≤ 2 by linarith)
    (show (v-1)^2 ≤ 4*c^2 by
      nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hv') (show 1-v ≤ 2*c by linarith) 2])
  rw [abs_le]
  have he : u = 2 * boundary c := rfl
  constructor <;> linarith only [he,h3,h4,hU1,hU2,hU3,hU4,hV1,hV2,hV3,hV4,sq_nonneg c]

end SC.Capacity
