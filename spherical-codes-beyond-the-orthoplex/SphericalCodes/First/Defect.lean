import SphericalCodes.First.Converse
import SphericalCodes.First.Trace

/-! # Trace defect and equality in the cap -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Filter Finset
open scoped RealInnerProductSpace Topology
variable {V B : Op}

lemma hsSq_scale (h : HS B) (a : ℝ) : hsSq (a • B) = a^2 * hsSq B := by
  refine tendsto_nhds_unique (hsSq_columns (h.smul a)) ?_
  simpa only [smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sum] using
    (hsSq_columns h).const_mul (a^2)

def room (V : Op) := (2:ℝ) • J - correction V

lemma room_eq (V : Op) : room V = (2:ℝ) • (J - center V) := by
  rw [room,center]
  module

lemma Parameter.room_hs (p : Parameter V) : HS (room V) := by
  rw [room_eq]
  exact p.admissible.bdD.hs.smul _

theorem trace_defect (p : Parameter V) :
    4 * (1-tr (center V)) = hsSq (room V) - hsSq V ∧ 0 ≤ 4 * (1-tr (center V)) := by
  have h := (hs_identities p.admissible).2
  rw [mixed,hsSq_scale p.bounded.hs] at h
  rw [room_eq,hsSq_scale p.admissible.bdD.hs]
  exact ⟨by linarith only [h], by linarith only [(surviving p.admissible).2.2]⟩

lemma hs_norm_tendsto {U : ℕ → Op} (hb : HS B) (hu : ∀ m, HS (U m))
    (h : Strong U B) : Tendsto (fun m => hs (U m)) atTop (𝓝 (hs B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h
  rw [Real.norm_eq_abs,abs_le]
  have h₁ := hs_add_le ((hu m).sub hb) hb
  rw [sub_add_cancel] at h₁
  have h₂ := hs_sub_le (hu m) ((hu m).sub hb)
  rw [sub_sub_cancel] at h₂
  constructor <;> linarith only [h₁,h₂]

lemma grid_strong (h : HS B) : Strong (fun m => lift (compress m B)) B := by
  simpa only [lift_compress] using h.strong

lemma grid_norm (h : HS B) :
    Tendsto (fun m => hs (lift (compress m B))) atTop (𝓝 (hs B)) :=
  hs_norm_tendsto h (fun _ => (lift_fin _).hs) (grid_strong h)

lemma grid_square (h : HS B) :
    Tendsto (fun m => ∑ i, ∑ j, (compress m B i j)^2) atTop (𝓝 (hsSq B)) := by
  simpa only [hs_sq (lift_fin _).hs,hs_sq h,hsSq_lift] using (grid_norm h).pow 2

lemma room_cap (p : Parameter V) (m : ℕ) (i j : Fin m) :
    |compress m V i j| ≤ compress m (room V) i j := by
  have h₁ := p.upper (e m i) (e m j) (e_nonneg i) (e_nonneg j)
  have h₂ := p.lower (e m i) (e m j) (e_nonneg i) (e_nonneg j)
  simp only [compress,Matrix.of_apply,room,add_apply,sub_apply,smul_apply,inner_add_right,
    inner_sub_right,real_inner_smul_right,J_inner] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

def absCells (m : ℕ) (V : Op) : Mat m := .of fun i j => |compress m V i j|

lemma defect_grid (p : Parameter V) :
    Tendsto (fun m => ∑ i, ∑ j,
      ((compress m (room V) i j)^2 - (compress m V i j)^2)) atTop
      (𝓝 (4 * (1-tr (center V)))) := by
  rw [(trace_defect p).1]
  simp only [sum_sub_distrib]
  exact (grid_square p.room_hs).sub (grid_square p.bounded.hs)

lemma defect_gap (p : Parameter V) (m : ℕ) :
    hsSq (lift (absCells m V) - lift (compress m (room V))) ≤
      ∑ i, ∑ j, ((compress m (room V) i j)^2 - (compress m V i j)^2) := by
  rw [← lift_sub,hsSq_lift]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply,absCells,Matrix.of_apply,← sq_abs (compress m V i j)]
  nlinarith only [mul_le_mul_of_nonneg_left (room_cap p m i j) (abs_nonneg (compress m V i j))]

/-- The equality |V|=2−H holds in L² precisely when the trace is one.
Here |V| is obtained by taking the absolute values of rectangle averages
before passing to the strong limit. -/
theorem trace_one_iff (p : Parameter V) :
    tr (center V) = 1 ↔ Strong (fun m => lift (absCells m V)) (room V) := by
  constructor
  · intro h
    have ht := (defect_grid p).sqrt
    rw [h,sub_self,mul_zero,Real.sqrt_zero] at ht
    have hu := ht.add (show Tendsto _ _ _ from grid_strong p.room_hs)
    rw [zero_add] at hu
    refine squeeze_zero (fun m => hs_nonneg _) (fun m => ?_) hu
    have hb := hs_add_le (((lift_fin (absCells m V)).hs).sub
      (lift_fin (compress m (room V))).hs) ((lift_fin (compress m (room V))).hs.sub p.room_hs)
    rw [sub_add_sub_cancel] at hb
    exact hb.trans (add_le_add_left (Real.sqrt_le_sqrt (defect_gap p m)) _)
  · intro h
    have h₁ := hs_norm_tendsto p.room_hs (fun _ => (lift_fin _).hs) h
    have h₂ : Tendsto (fun m => hs (lift (absCells m V))) atTop (𝓝 (hs V)) := by
      simpa only [hs,hsSq_lift,absCells,Matrix.of_apply,sq_abs] using grid_norm p.bounded.hs
    have he : hsSq (room V) = hsSq V := by
      rw [← hs_sq p.room_hs,← hs_sq p.bounded.hs,tendsto_nhds_unique h₁ h₂]
    linarith only [he,(trace_defect p).1]

end SC.First
