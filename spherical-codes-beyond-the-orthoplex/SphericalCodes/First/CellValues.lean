import SphericalCodes.Kernel.Integral
import SphericalCodes.First.Cells
import SphericalCodes.Sampling.Ordered.Cells

/-!
# Values on the rectangles of an equal partition

The entries of the coefficient matrix are normalized by the cell length.
Reaching the upper bound on every diagonal test exhausts the trace and
forces a positive kernel to be constant on each rectangle. In particular
the cell squares have value one almost everywhere.
-/

noncomputable section
namespace SC
open Kernel MeasureTheory Filter
open scoped RealInnerProductSpace
variable {m : ℕ} {V K : Op} {M : Mat m} {v w : Square}

namespace Kernel

/-- Equality on a rectangle, independent of the representative of the kernel. -/
def ValueOn (w : Square) (i j : Fin m) (c : ℝ) : Prop :=
  ∀ᵐ z ∂μ.prod μ, z.1 ∈ cell i → z.2 ∈ cell j → w z = c

theorem Represents.lift_values (hw : Represents (lift M) w) (i j : Fin m) :
    ValueOn w i j (m * M i j) := by
  rw [hw.unique (represents_lift M),mul_comm]
  exact (Sampling.Ordered.squares_values M).mono fun _ hz => hz i j

private lemma eq_of_rectangles (hm : 0 < m)
    (h : ∀ i j : Fin m, ∀ᵐ z ∂μ.prod μ, z.1 ∈ cell i → z.2 ∈ cell j → v z = w z) :
    v = w := by
  have hi : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i)),
    Measure.quasiMeasurePreserving_fst.ae hi,Measure.quasiMeasurePreserving_snd.ae hi]
    with z hz h₁ h₂
  obtain ⟨i,hi⟩ := cell_exists hm h₁
  obtain ⟨j,hj⟩ := cell_exists hm h₂
  exact hz i j hi hj

theorem Represents.lift_iff (hv : Represents V v) (hm : 0 < m) (M : Mat m) :
    V = lift M ↔ ∀ i j, ValueOn v i j (m * M i j) := by
  constructor
  · rintro rfl
    exact hv.lift_values
  · intro h
    have he : v = Sampling.Ordered.squares M := by
      apply eq_of_rectangles hm
      intro i j
      filter_upwards [h i j,(represents_lift M).lift_values i j] with z hz hz'
      intro hi hj
      exact (hz hi hj).trans (hz' hi hj).symm
    rw [he] at hv
    exact hv.unique_op (represents_lift M)

/-- Being a lift of the compression is exactly the rectangle condition. -/
theorem Represents.step_iff (hv : Represents V v) (hm : 0 < m) :
    V = lift (compress m V) ↔ ∀ i j : Fin m, ∃ c : ℝ, ValueOn v i j c := by
  constructor
  · intro h i j
    exact ⟨_,(hv.lift_iff hm _).mp h i j⟩
  · intro h
    choose c hc using h
    let M : Mat m := Matrix.of fun i j => c i j / m
    have he : V = lift M := by
      refine (hv.lift_iff hm _).mpr fun i j => ?_
      rw [show M i j = c i j / m from rfl,mul_div_cancel₀ _ (by positivity)]
      exact hc i j
    rw [he,compress_lift]

/-- Taking absolute values of the entries corresponds to the pointwise
absolute value of the kernel. -/
theorem Represents.abs_lift (hw : Represents (lift M) w) :
    Represents (lift (M.map fun x => |x|)) |w| := by
  let N := M.map fun x => |x|
  have he : |w| = Sampling.Ordered.squares N := by
    by_cases hm : 0 < m
    · apply eq_of_rectangles hm
      intro i j
      filter_upwards [hw.lift_values i j,(represents_lift N).lift_values i j,Lp.coeFn_abs w]
        with z ha hb h
      intro hi hj
      rw [h,ha hi hj,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
      exact (hb hi hj).symm
    · obtain rfl := Nat.eq_zero_of_not_pos hm
      rw [hw.unique (represents_lift M)]
      simp [Sampling.Ordered.squares]
  rw [he]
  exact represents_lift N

end Kernel

namespace First

private lemma indicator_support (i : Fin m) : ∀ᵐ x ∂μ, x ∉ cell i → e m i x = 0 := by
  unfold e
  filter_upwards [Lp.coeFn_smul (Real.sqrt m)
    (ind ((i:ℝ)/m) (((i:ℝ)+1)/m)),indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top μ (cell i)) (c := (1:ℝ))] with x hs hi
  intro hx
  rw [hs,Pi.smul_apply,smul_eq_mul]
  rw [show ind ((i:ℝ)/m) (((i:ℝ)+1)/m) x = (cell i).indicator (fun _ => (1:ℝ)) x from hi,
    Set.indicator_of_notMem hx,mul_zero]

private lemma diag_of_value (hw : Represents K w) (i : Fin m) (h : ValueOn w i i 1) :
    ⟪e m i,K (e m i)⟫ = 1/(m:ℝ) := by
  have he : ⟪tensor (e m i) (e m i),tensor one one⟫ = 1/(m:ℝ) := by
    rw [tensor_inner,e_one,← mul_inv,Real.mul_self_sqrt (by positivity),one_div]
  rw [hw,← he,tensor_one]
  simp only [L2.inner_def,Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [h,Lp.coeFn_const 2 (μ.prod μ) (1:ℝ),tensor_ae (e m i) (e m i),
    Measure.quasiMeasurePreserving_fst.ae (indicator_support i),
    Measure.quasiMeasurePreserving_snd.ae (indicator_support i)] with z hz hc ht h₁ h₂
  rw [hc,ht]
  by_cases hi : z.1 ∈ cell i
  · by_cases hj : z.2 ∈ cell i
    · rw [hz hi hj]; rfl
    · rw [h₂ hj,mul_zero,zero_mul,zero_mul]
  · rw [h₁ hi,zero_mul,zero_mul,zero_mul]

private lemma diag_step (hp : K.IsPositive) (hu : Upper K 1) (hm : 0 < m)
    (h : ∀ i, ⟪e m i,K (e m i)⟫ = 1/(m:ℝ)) : K = lift (compress m K) := by
  obtain ⟨ht,hb⟩ := trace_bound hp hu
  have he : ∑ i, ⟪e m i,K (e m i)⟫ = 1 := by
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    simp [h,hm'.ne']
  exact exhaust_step ht hp (le_antisymm (trace_le ht (e_orthonormal m))
    (hb.trans_eq he.symm)) hp.isSelfAdjoint.star_eq (fun _ => pos_kernel hp)

/-- For positive kernels bounded above by one, equality on all the
nonnegative cell tests is equivalent to equality almost everywhere on
each whole cell square. -/
theorem fullSquares_iff (hp : K.IsPositive) (hu : Upper K 1) (hw : Represents K w) (hm : 0 < m) :
    FullSquares m K ↔ ∀ i : Fin m, ValueOn w i i 1 := by
  constructor
  · intro h i
    have hv := (hw.lift_iff hm _).mp (diag_step hp hu hm h.diag) i i
    change ValueOn w i i ((m:ℝ) * ⟪e m i,K (e m i)⟫) at hv
    rwa [h.diag,mul_div_cancel₀ _ (by positivity)] at hv
  · intro h
    have hd := fun i => diag_of_value hw i (h i)
    apply squares_of_diag _ hd
    rw [← lift_compress,← diag_step hp hu hm hd]

theorem Parameter.fullSquares_iff (p : Parameter V) (hw : Represents (center V) w) (hm : 2 ≤ m) :
    FullSquares m (center V) ↔ ∀ i : Fin m, ∀ᵐ z ∂μ.prod μ,
      z.1 ∈ Set.Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m) →
      z.2 ∈ Set.Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m) → w z = 1 :=
  First.fullSquares_iff p.normal.pos (p.normal.upper p.admissible.signed) hw (by omega)

/-- Corollary 7.2 with all three assertions written in terms of values
of the kernels on the equal rectangles. -/
theorem cell_values (p : Parameter V) (hv : Represents V v) (hw : Represents (center V) w)
    (hm : 2 ≤ m) :
    ((∃ C D : Mat m, EndStatement.StochasticPair C D ∧
      ∀ i j, ValueOn v i j (m * (C i j - D i j))) ↔
      ∀ i : Fin m, ValueOn w i i 1) ∧
    ((∀ i : Fin m, ValueOn w i i 1) ↔
      (∀ i j : Fin m, ∃ c : ℝ, ValueOn v i j c) ∧ tr (center V) = 1) := by
  have hp : 0 < m := by omega
  have hs : FullSquares m (center V) ↔ ∀ i : Fin m, ValueOn w i i 1 := p.fullSquares_iff hw hm
  simpa only [hs,hv.step_iff hp,hv.lift_iff hp,Matrix.sub_apply] using cells p hm

end First
end SC
