import SphericalCodes.Kernel.Tensor
import SphericalCodes.Kernel.Density

/-!
# Equal grids on the square

The normalized cell products form an orthonormal system. Their projection
converges on elementary tensors by interval approximation. Density and
the norm bound on the complementary projection give the full result.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

theorem tensor_norm (f g : H) : ‖tensor f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,tensor_inner,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,mul_pow]

theorem tensor_one : tensor one one = Lp.const 2 (μ.prod μ) 1 := by
  have h : ∀ᵐ x ∂μ, one x = 1 := Lp.coeFn_const 2 μ 1
  apply Lp.ext
  filter_upwards [tensor_ae one one,Lp.coeFn_const 2 (μ.prod μ) (1:ℝ),
    Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hz hz' hx hy
  rw [hz,hz',hx,hy,one_mul]
  rfl

theorem tensor_span_dense :
    Dense (Submodule.span ℝ (Set.range fun p : H × H => tensor p.1 p.2) : Set Square) := by
  let V := Submodule.span ℝ (Set.range fun p : H × H => tensor p.1 p.2)
  have he : V.topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    rw [eq_bot_iff]
    intro w hw
    change w = 0
    apply tensor_ext
    intro f g
    rw [inner_zero_right]
    exact (V.mem_orthogonal w).mp hw _ (Submodule.subset_span ⟨(f,g),rfl⟩)
  intro x
  change x ∈ V.topologicalClosure
  rw [he]
  exact Submodule.mem_top

theorem tensor_tendsto {f g : ℕ → H} {x y : H}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => tensor (f n) (g n)) atTop (𝓝 (tensor x y)) := by
  have ht := (((hf.norm.mul hg.norm).pow 2).sub
    (((hf.inner (tendsto_const_nhds (x := x))).mul (hg.inner (tendsto_const_nhds (x := y)))).const_mul 2)).add
      (tendsto_const_nhds (x := (‖x‖ * ‖y‖)^2))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert! ht.sqrt using 1
  · ext n
    rw [← Real.sqrt_sq (norm_nonneg (tensor (f n) (g n) - tensor x y)),norm_sub_sq_real,
      tensor_norm,tensor_norm,tensor_inner]
  · simp only [real_inner_self_eq_norm_sq,mul_pow]
    ring_nf
    simp

def squareGrid (n : ℕ) (w : Square) : Square :=
  ∑ i, ∑ j, ⟪tensor (e n i) (e n j),w⟫ • tensor (e n i) (e n j)

theorem tensor_orthonormal (n : ℕ) :
    Orthonormal ℝ (fun p : Fin n × Fin n => tensor (e n p.1) (e n p.2)) := by
  have ho := orthonormal_iff_ite.mp (e_orthonormal n)
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [tensor_inner,ho,hi,hj,tensor_norm,(e_orthonormal n).norm_eq_one]

theorem squareGrid_norm (n : ℕ) (w : Square) :
    ‖squareGrid n w‖^2 = ∑ i, ∑ j, ⟪tensor (e n i) (e n j),w⟫^2 := by
  let c := fun p : Fin n × Fin n => ⟪tensor (e n p.1) (e n p.2),w⟫
  rw [← real_inner_self_eq_norm_sq]
  simpa only [squareGrid,Fintype.sum_prod_type,c,starRingEnd_apply,star_trivial,sq] using
    (tensor_orthonormal n).inner_sum c c Finset.univ

theorem squareGrid_inner (n : ℕ) (u v : Square) :
    ⟪squareGrid n u,v⟫ =
      ∑ i, ∑ j, ⟪tensor (e n i) (e n j),u⟫ * ⟪tensor (e n i) (e n j),v⟫ := by
  simp only [squareGrid,sum_inner,real_inner_smul_left]

theorem squareGrid_tensor (n : ℕ) (f g : H) :
    squareGrid n (tensor f g) = tensor (P n f) (P n g) := by
  apply tensor_ext
  intro x y
  simp only [squareGrid,inner_sum,real_inner_smul_right,tensor_inner,P_apply_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma squareGrid_add (n : ℕ) (u v : Square) :
    squareGrid n (u + v) = squareGrid n u + squareGrid n v := by
  simp only [squareGrid,inner_add_right,add_smul,Finset.sum_add_distrib]

lemma squareGrid_smul (n : ℕ) (a : ℝ) (w : Square) :
    squareGrid n (a • w) = a • squareGrid n w := by
  simp only [squareGrid,real_inner_smul_right,mul_smul,Finset.smul_sum]

lemma squareGrid_error (n : ℕ) (w : Square) : ‖squareGrid n w - w‖ ≤ ‖w‖ := by
  have he : ⟪squareGrid n w,w⟫ = ‖squareGrid n w‖ ^ 2 := by
    rw [squareGrid_inner,squareGrid_norm]
    simp only [sq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,he]
  linarith [sq_nonneg ‖squareGrid n w‖]

private lemma squareGrid_span {w : Square}
    (h : w ∈ Submodule.span ℝ (Set.range fun p : H × H => tensor p.1 p.2)) :
    Tendsto (fun n => squareGrid n w) atTop (𝓝 w) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hz
    simp only [squareGrid_tensor]
    exact tensor_tendsto (P_tendsto f) (P_tendsto g)
  | zero => simp [squareGrid]
  | add _ _ _ _ hu hv => simpa only [squareGrid_add] using hu.add hv
  | smul c _ _ hw => simpa only [squareGrid_smul] using hw.const_smul c

theorem squareGrid_tendsto (w : Square) :
    Tendsto (fun n => squareGrid n w) atTop (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,hu,hd⟩ := tensor_span_dense.exists_dist_lt w (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (squareGrid_span hu) _ (half_pos hε)] with n hn
  rw [dist_eq_norm] at hn hd ⊢
  have he : squareGrid n w - w =
      (squareGrid n (w-u) - (w-u)) + (squareGrid n u - u) := by
    have hx := squareGrid_add n (w-u) u
    rw [sub_add_cancel] at hx
    rw [hx]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith [squareGrid_error n (w-u)])

end SC.Kernel
