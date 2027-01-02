import SphericalCodes.Sampling.Functional

/-!
# Uniform sampling on a compact spectral interval

Extend by constant values past the two endpoints. For a compact
self-adjoint operator, equality on its spectrum gives equality on each
eigenspace, hence equality everywhere by continuity. The same argument
applies to symmetric matrices, including the empty matrix.
-/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter Module.End
open scoped RealInnerProductSpace Topology Matrix

variable {M N l u : ℝ} {f g : ℝ → ℝ}

/-- The extension taking the closer endpoint's value outside the interval. -/
def intervalExt (h : l ≤ u) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Set.projIcc l u h x)

theorem continuous_intervalExt (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u)) :
    Continuous (intervalExt h f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x => (Set.projIcc l u h x).property)

theorem intervalExt_eqOn (h : l ≤ u) (f : ℝ → ℝ) :
    Set.EqOn (intervalExt h f) f (Set.Icc l u) := by
  intro x hx
  rw [intervalExt,Set.projIcc_of_mem h hx]

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {T B C : V →L[ℝ] V}

private lemma spectrum_of_vector {x : V} {r : ℝ} (hx : x ≠ 0) (he : T x = r • x) :
    r ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  intro hu
  apply hx
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  rw [map_zero,sub_apply,he,Algebra.algebraMap_eq_smul_one,
    smul_apply,one_apply_eq_self,sub_self]

private lemma eigen_ext (hd : (⨆ r, eigenspace T.toLinearMap r)ᗮ = ⊥)
    (hg : Set.EqOn f g (spectrum ℝ T))
    (hb : ∀ {r x}, T x = r • x → B x = f r • x)
    (hc : ∀ {r x}, T x = r • x → C x = g r • x) : B = C := by
  let K := LinearMap.ker (B-C).toLinearMap
  have hk : (⨆ r, eigenspace T.toLinearMap r) ≤ K := by
    refine iSup_le fun r x hx => ?_
    have he : T x = r • x := mem_eigenspace_iff.mp hx
    change B x - C x = 0
    by_cases h : x = 0
    · simp [h]
    rw [hb he,hc he,hg (spectrum_of_vector h he),sub_self]
  have hK : Kᗮ = ⊥ := eq_bot_iff.mpr ((Submodule.orthogonal_le hk).trans hd.le)
  let _ : CompleteSpace K := (B-C).isClosed_ker.completeSpace_coe
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  ext x
  apply sub_eq_zero.mp
  have hx : x ∈ K := by rw [htop]; exact Submodule.mem_top
  exact LinearMap.mem_ker.mp hx

end

/-- Continuous extensions need only agree on the spectrum. The norm
bounds and hence the approximation intervals may also differ. -/
theorem opFun_eqOn_spectrum {T : Op} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hg : ContinuousOn g (Set.Icc (-N) N)) (hs : star T = T) (hc : IsCompactOperator T)
    (hm : ‖T‖ ≤ M) (hn : ‖T‖ ≤ N) (he : Set.EqOn f g (spectrum ℝ T)) :
    opFun M f T = opFun N g T :=
  eigen_ext (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs)) he
    (opFun_eigenvector hf hs hm) (opFun_eigenvector hg hs hn)

theorem matFun_eqOn_spectrum {n : ℕ} {T : Mat n} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hg : ContinuousOn g (Set.Icc (-N) N)) (hs : T.IsSymm)
    (hm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) T‖ ≤ M)
    (hn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) T‖ ≤ N)
    (he : Set.EqOn f g (spectrum ℝ T)) : matFun M f T = matFun N g T := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have ha : star (e T) = e T := (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint.map e
  have hd := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).orthogonalComplement_iSup_eigenspaces_eq_bot
  have ht : Set.EqOn f g (spectrum ℝ (e T)) := by rwa [AlgEquiv.spectrum_eq e]
  apply e.injective
  exact eigen_ext hd ht (matFun_eigenvector hf hs hm) (matFun_eigenvector hg hs hn)

variable {a d : ℝ → ℝ → ℝ} {A : ℝ}

/-- For the integral operator, the clamped extension can be replaced by
any continuous extension agreeing on the common spectral interval. -/
theorem opOf_interval (hd : Measurable (Function.uncurry d)) (hM : ∀ u v, |d u v| ≤ M)
    (hs : ∀ u v, d u v = d v u) (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u))
    (hI : spectrum ℝ (opOf d) ⊆ Set.Icc l u)
    (hg : ContinuousOn g (Set.Icc (-M) M)) (he : Set.EqOn f g (Set.Icc l u)) :
    opFun M (intervalExt h f) (opOf d) = opFun M g (opOf d) := by
  obtain ⟨w,hw,_⟩ := opOf_rep hd hM
  exact opFun_eqOn_spectrum (continuous_intervalExt h hf).continuousOn hg
    (opOf_star hd hM hs) hw.hs.compact (opOf_norm hd hM) (opOf_norm hd hM)
    (((intervalExt_eqOn h f).trans he).mono hI)

/-- The same independence holds for each sample in the spectral interval. -/
theorem sample_interval (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u)) {n : ℕ} (x : Fin n → ℝ)
    (hI : spectrum ℝ (sample d x) ⊆ Set.Icc l u)
    (hg : ContinuousOn g (Set.Icc (-M) M)) (he : Set.EqOn f g (Set.Icc l u)) :
    matFun M (intervalExt h f) (sample d x) = matFun M g (sample d x) :=
  matFun_eqOn_spectrum (continuous_intervalExt h hf).continuousOn hg
    (sample_symm hs x) (sample_norm hM x) (sample_norm hM x)
    (((intervalExt_eqOn h f).trans he).mono hI)

/-- Lemma 6.5 on any compact spectral interval. The probability estimate
holds for the indicated clamped extension even without spectral bounds. -/
theorem uniform_interval (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => law n {x | ∃ i j : Fin n, ε ≤
      |n * (sample a x * matFun M (intervalExt h f) (sample d x) * (sample a x)ᵀ) i j -
        ⟪row a (x i),opFun M (intervalExt h f) (opOf d) (row a (x j))⟫|}) atTop (𝓝 0) :=
  uniform_continuous ha hd hA hM hs (continuous_intervalExt h hf).continuousOn he

/-- On a common spectral interval the operator and the samples can use
independent extensions. Even the choice for each sample may vary. -/
theorem uniform_extensions (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u))
    (hI : spectrum ℝ (opOf d) ⊆ Set.Icc l u)
    (hg : ContinuousOn g (Set.Icc (-M) M)) (hfg : Set.EqOn f g (Set.Icc l u))
    (G : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ)
    (hJ : ∀ n x, spectrum ℝ (sample d (x : Fin n → ℝ)) ⊆ Set.Icc l u)
    (hG : ∀ n x, ContinuousOn (G n x) (Set.Icc (-M) M))
    (hfG : ∀ n x, Set.EqOn f (G n x) (Set.Icc l u)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => law n {x | ∃ i j : Fin n, ε ≤
      |n * (sample a x * matFun M (G n x) (sample d x) * (sample a x)ᵀ) i j -
        ⟪row a (x i),opFun M g (opOf d) (row a (x j))⟫|}) atTop (𝓝 0) := by
  have hm (n : ℕ) (x : Fin n → ℝ) :=
    sample_interval hM hs h hf x (hJ n x) (hG n x) (hfG n x)
  simpa only [hm,opOf_interval hd hM hs h hf hI hg hfg] using
    uniform_interval ha hd hA hM hs h hf he

end SC.Sampling
