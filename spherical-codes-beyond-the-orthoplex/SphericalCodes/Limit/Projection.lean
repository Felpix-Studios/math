import SphericalCodes.Growth.Majorant
import SphericalCodes.Residual.Transfer
import SphericalCodes.Strong.Norms
import SphericalCodes.Recovery.Minimum
import SphericalCodes.Fixed.Strict

/-! # The projection test on the actual kernel

Compress to intervals and test against the compression of the kernel
projection. Positivity of the entrywise square controls its interaction
with the center block. The test matrix need not itself be a projection.
-/

noncomputable section
namespace SC.Kernel
open Finset Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {c : ℝ} {D A K R Q : Op}

private lemma scalar_test {d k r b t : ℝ} (hd : |d| ≤ b-k) (ht : 0 ≤ t) :
    2*t*(d*r) + t^2*k + k*r^2 ≤ b*(t^2+r^2) := by
  have hp := (abs_nonneg d).trans hd
  have h1 : d*r ≤ (b-k)*|r| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  have h2 := mul_nonneg hp (sq_nonneg (t-|r|))
  rw [sub_sq,sq_abs] at h2
  linarith only [h2,mul_le_mul_of_nonneg_left h1 ht]

private lemma finite_test {m : ℕ} {D K R : Mat m}
    (hm : 0 < m) (hk : K.PosSemidef) (hr : R.PosSemidef)
    (hd : ∀ i j, |D i j| ≤ c/m-K i j) {a : ℝ} (ha : 0 ≤ a) :
    2*a*pairing (lift D) (lift R) ≤ c*(a^2+hsSq (lift R)) := by
  have hs : pairing (lift D) (lift R) = ∑ i, ∑ j, D i j*R i j := by
    rw [pairing,← lift_sub,hsSq_lift,hsSq_lift,hsSq_lift,div_eq_iff (by norm_num)]
    simp only [Matrix.sub_apply,sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
      mul_assoc]
    ring
  have hk0 : 0 ≤ ∑ i, ∑ j, K i j := by
    simpa using Growth.sum_psd hk (fun _ => 1)
  have hk2 : 0 ≤ ∑ i, ∑ j, K i j * R i j^2 := by
    simpa [Matrix.hadamard_apply,sq] using Growth.sum_psd
      (hk.hadamard (hr.hadamard hr)) (fun _ => 1)
  let t := a/m
  have ht : 0 ≤ t := by unfold t; positivity
  have hsum := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    scalar_test (r:=R i j) (hd i j) ht
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hm' : 0 < (m:ℝ) := by positivity
  have he : m*(m*t^2) = a^2 := by unfold t; field_simp
  rw [he] at hsum
  rw [hs,hsSq_lift]
  have hu : 2*t*(∑ i, ∑ j, D i j*R i j) ≤ c/m*(a^2+∑ i, ∑ j, R i j^2) := by
    linarith only [hsum,hk2,mul_nonneg (sq_nonneg t) hk0]
  unfold t at hu
  field_simp at hu
  exact hu

private lemma grid_limit {B : Op} (hb : HS B) :
    Tendsto (fun n => hsSq (lift (compress n B))) atTop (𝓝 (hsSq B)) := by
  simp_rw [lift_compress]
  exact Limit.hsSq_of_strong hb.strong hb (fun n => (hb.mul_left _).mul_right _)

private lemma grid_pairing {B : Op} (hd : HS D) (hb : HS B) :
    Tendsto (fun n => pairing (lift (compress n D)) (lift (compress n B)))
      atTop (𝓝 (pairing D B)) := by
  have ht := (((grid_limit hd).add (grid_limit hb)).sub (grid_limit (hd.sub hb))).div_const 2
  refine ht.congr fun n => ?_
  simp only [pairing,lift_compress,mul_sub,sub_mul]

lemma Admissible.compress_majorant (ha : Admissible h c D A K) {m : ℕ} (i j : Fin m) :
    |compress m D i j| ≤ c/m - compress m K i j := by
  have h1 := (ha.signed 1 1 (by norm_num) (by norm_num)).compress m i j
  have h2 := (ha.signed 1 (-1) (by norm_num) (by norm_num)).compress m i j
  have h3 := (ha.signed (-1) 1 (by norm_num) (by norm_num)).compress m i j
  have h4 := (ha.signed (-1) (-1) (by norm_num) (by norm_num)).compress m i j
  simp only [compress,Matrix.of_apply,add_apply,sub_apply,smul_apply,inner_add_right,
    inner_sub_right,real_inner_smul_right] at h1 h2 h3 h4 ⊢
  rw [abs_le]
  constructor <;> linarith

/-- The projection test works for every positive Hilbert–Schmidt operator. -/
lemma Admissible.projection_test (ha : Admissible h c D A K)
    (hr : R.IsPositive) (hf : HS R) : pairing D R ≤ c*hs R := by
  obtain ⟨U,V,hu⟩ := ha.schur
  have hk := Residual.schur_pos hu
  have htest (a : ℝ) (ha' : 0 ≤ a) : 2*a*pairing D R ≤ c*(a^2+hsSq R) := by
    apply le_of_tendsto_of_tendsto ((grid_pairing ha.bdD.hs hf).const_mul (2*a))
      (((grid_limit hf).const_add (a^2)).const_mul c)
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact finite_test hm (compress_pos hk m) (compress_pos hr m) ha.compress_majorant ha'
  rcases (hs_nonneg R).eq_or_lt with hz|hp
  · apply (le_abs_self _).trans
    exact (pairing_le ha.bdD.hs hf).trans_eq (by rw [← hz,mul_zero,mul_zero])
  apply le_of_mul_le_mul_left _ (show 0 < 2*hs R by positivity)
  have ht := htest _ hp.le
  rw [← hs_sq hf] at ht
  linarith only [ht]

/-- On a finite rank orthogonal projection the positive trace and the
squared Hilbert–Schmidt norm both count its range dimension. -/
lemma projection_hsSq (hf : FinRank R) (hs : star R = R) (hi : R*R = R) :
    hsSq R = rank R := by
  let V := LinearMap.range R.toLinearMap
  have : FiniteDimensional ℝ V := hf
  have h (x : V) : R x = x := by
    obtain ⟨x,y,rfl⟩ := x
    change (R*R) y = R y
    rw [hi]
  have ho := ortho_coe_basis V
  have he : ∑ j, ‖R (stdOrthonormalBasis ℝ V j)‖^2 = (rank R:ℝ) := by
    simp only [h,ho.norm_eq_one,one_pow,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    rfl
  refine le_antisymm ?_ (he.symm.trans_le (sum_norm_le hf.hs ho))
  apply le_of_tendsto (hsSq_columns hf.hs)
  refine Eventually.of_forall fun m => ?_
  have hh := sum_norm_le_range R (e_orthonormal m) V (fun i => ⟨e m i,rfl⟩)
  rw [hs] at hh
  exact hh.trans_eq he

lemma projection_trace (hf : FinRank R) (hs : star R = R) (hi : R*R = R) :
    tr R = rank R := by
  simpa only [hsSq,hs,hi] using projection_hsSq hf hs hi

/-- Section 7, with the actual nullity in place of its prescribed lower bound. -/
theorem Admissible.rank_bound (ha : Admissible h c D A K) (s : Schur h D A K R Q) :
    √(rank R:ℝ) ≤ c := by
  have hr : R.IsPositive := IsPositive.of_isStarProjection ⟨s.inv.pp,s.inv.pstar⟩
  have hf := s.pfin.hs
  have hdr : D*R = R := by
    have ht := s.inv.tp
    rw [sub_mul,one_mul,sub_eq_zero] at ht
    exact ht.symm
  have hid := pairing_mul_right ha.bdD.hs hf R
  rw [hdr,s.inv.pstar,s.inv.pp,pairing_self hf] at hid
  have hb := ha.projection_test hr hf
  rw [← hid,← hs_sq hf] at hb
  rw [← projection_hsSq s.pfin s.inv.pstar s.inv.pp]
  change hs R ≤ c
  rcases (hs_nonneg R).eq_or_lt with hz|hp
  · exact hz.symm.trans_le ha.nonneg
  rw [sq] at hb
  exact le_of_mul_le_mul_right hb hp

theorem Admissible.strict (ha : Admissible h c D A K) (hh : 2 ≤ h) : √(h:ℝ) < c :=
  (Fixed.kappa_strict hh).trans_le ha.kappa_le

end SC.Kernel
