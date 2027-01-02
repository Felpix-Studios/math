import SphericalCodes.Sampling.Calculus

/-!
# The continuous functional calculus on eigenvectors

Every polynomial acts on an eigenvector by evaluation at the eigenvalue.
A uniform error bound passes this identity to the norm limit. The same
bound makes the result independent of the enclosing interval.
-/

noncomputable section
namespace SC.Sampling
open Kernel Filter Polynomial ContinuousLinearMap
open scoped Topology

variable {M N r : ℝ} {f : ℝ → ℝ}

private lemma eq_of_approx {V : Type*} [NormedAddCommGroup V] {x y : V}
    (C : ℝ) (h : ∀ ε : ℝ, 0 < ε → ‖x - y‖ ≤ ε * C + ε * C) : x = y := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  have hz : ‖x - y‖ ≤ 0 + 0 := by
    rw [zero_mul] at ht
    exact ge_of_tendsto (ht.add ht) (Eventually.of_forall fun n => h _ (by positivity))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hz))

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {T B : V →L[ℝ] V} {x : V}

private lemma poly_apply (he : T x = r • x) (p : Polynomial ℝ) :
    (aeval T p) x = p.eval r • x := by
  have hp (i : ℕ) : (T^i) x = r^i • x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ]
  rw [aeval_eq_sum_range,eval_eq_sum_range,sum_apply,Finset.sum_smul]
  simp only [smul_apply,hp,mul_smul]

private lemma apply_of_approx (hf : ContinuousOn f (Set.Icc (-M) M)) (ht : ‖T‖ ≤ M)
    (he : T x = r • x)
    (hB : ∀ (p : Polynomial ℝ) (ε : ℝ), (∀ y ∈ Set.Icc (-M) M, |f y - p.eval y| ≤ ε) →
      ‖B - aeval T p‖ ≤ ε) : B x = f r • x := by
  by_cases hx : x = 0
  · simp [hx]
  have hr : r ∈ Set.Icc (-M) M := by
    have h := T.le_opNorm x
    rw [he,norm_smul,Real.norm_eq_abs] at h
    exact abs_le.mp ((le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)).trans ht)
  apply eq_of_approx ‖x‖
  intro ε hε
  obtain ⟨p,hp⟩ := exists_approx_poly hf hε
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((aeval T p) x) _).trans (add_le_add ?_ ?_)
  · rw [← sub_apply]
    exact ((B - aeval T p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB p ε hp) (norm_nonneg _))
  · rw [poly_apply he,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hp r hr) (norm_nonneg _)

end

theorem opFun_eigenvector {T : Op} {x : H} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hT : star T = T) (ht : ‖T‖ ≤ M) (he : T x = r • x) :
    opFun M f T x = f r • x :=
  apply_of_approx hf ht he fun _ _ hp => opFun_bound hf hT ht hp

variable {n : ℕ} {T : Mat n}

local notation "Euc" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)

theorem matFun_eigenvector {x : Kernel.E n} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hT : T.IsSymm) (ht : ‖Euc T‖ ≤ M) (he : Euc T x = r • x) :
    Euc (matFun M f T) x = f r • x := by
  apply apply_of_approx hf ht he
  intro p ε hp
  rw [aeval_algHom_apply,← map_sub]
  exact matFun_bound hf hT ht hp

private lemma same_limit {V : Type*} [NormedAddCommGroup V] (g : Polynomial ℝ → V)
    (hf : ContinuousOn f (Set.Icc (-max M N) (max M N))) {x y : V}
    (hx : ContinuousOn f (Set.Icc (-M) M) → ∀ (p : Polynomial ℝ) (ε : ℝ),
      (∀ z ∈ Set.Icc (-M) M, |f z - p.eval z| ≤ ε) → ‖x - g p‖ ≤ ε)
    (hy : ContinuousOn f (Set.Icc (-N) N) → ∀ (p : Polynomial ℝ) (ε : ℝ),
      (∀ z ∈ Set.Icc (-N) N, |f z - p.eval z| ≤ ε) → ‖y - g p‖ ≤ ε) :
    x = y := by
  apply eq_of_approx 1
  intro ε hε
  obtain ⟨p,hp⟩ := exists_approx_poly hf hε
  have i := Set.Icc_subset_Icc (neg_le_neg (le_max_left M N)) (le_max_left M N)
  have j := Set.Icc_subset_Icc (neg_le_neg (le_max_right M N)) (le_max_right M N)
  rw [mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g p) _).trans (add_le_add ?_ ?_)
  · exact hx (hf.mono i) p ε fun z hz => hp z (i hz)
  · rw [norm_sub_rev]
    exact hy (hf.mono j) p ε fun z hz => hp z (j hz)

theorem opFun_eq_of_bounds {A : Op} (hf : ContinuousOn f (Set.Icc (-max M N) (max M N)))
    (hA : star A = A) (hm : ‖A‖ ≤ M) (hn : ‖A‖ ≤ N) :
    opFun M f A = opFun N f A :=
  same_limit (aeval A) hf (fun h _ _ hp => opFun_bound h hA hm hp)
    (fun h _ _ hp => opFun_bound h hA hn hp)

theorem matFun_eq_of_bounds (hf : ContinuousOn f (Set.Icc (-max M N) (max M N)))
    (hT : T.IsSymm) (hm : ‖Euc T‖ ≤ M) (hn : ‖Euc T‖ ≤ N) :
    matFun M f T = matFun N f T := by
  apply (Euc).injective
  apply same_limit (fun p => Euc (aeval T p)) hf
  · intro h p ε hp
    simpa only [map_sub] using! matFun_bound h hT hm hp
  · intro h p ε hp
    simpa only [map_sub] using! matFun_bound h hT hn hp

end SC.Sampling
