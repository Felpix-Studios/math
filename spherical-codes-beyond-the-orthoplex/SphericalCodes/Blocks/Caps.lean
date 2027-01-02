import SphericalCodes.Blocks.Compress

/-! # Uniform control of long columns in a bounded number of dimensions -/

noncomputable section
namespace SC.Blocks
open EndStatement Finset Real Metric
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {N : ℕ} {s L δ η : ℝ}

private lemma finite_poles (N : ℕ) (hη : 0 < η) :
    ∃ P : Finset (Space N), (∀ p ∈ P, ‖p‖ = 1) ∧
      ∀ v : Space N, v ≠ 0 → ∃ p ∈ P, ‖v‖ ≤ ⟪p,v⟫ + η*‖v‖ := by
  classical
  obtain ⟨p,hp,hf,hc⟩ := (isCompact_sphere (0 : Space N) 1).finite_cover_balls hη
  refine ⟨hf.toFinset,fun x hx => ?_,?_⟩
  · simpa [mem_sphere] using hp (hf.mem_toFinset.mp hx)
  intro v hv
  let u := ‖v‖⁻¹ • v
  have h0 := norm_pos_iff.mpr hv
  have hu : u ∈ sphere (0 : Space N) 1 := by
    simp [u,norm_smul,h0.ne']
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hc hu)
  obtain ⟨hq',hq''⟩ := Set.mem_iUnion.mp hq
  refine ⟨q,hf.mem_toFinset.mpr hq',?_⟩
  have hn : ‖u-q‖ ≤ η := by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp hq'').le
  have h1 := (abs_le.mp (abs_real_inner_le_norm (u-q) v)).2
  have h2 : ⟪u,v⟫ = ‖v‖ := by
    rw [show u = _ by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left,h2] at h1
  linarith only [h1,mul_le_mul_of_nonneg_right hn h0.le]

private lemma cap (v : ι → Space N) (hs : 0 ≤ s) (hL : 0 ≤ L) (p : Space N) (hp : ‖p‖ = 1)
    (ht : ∀ i, ‖v i‖^2 ≤ δ)
    (h : ∀ S : Finset ι, ‖∑ i ∈ S, v i‖^2 ≤ L + S.card^2*s) :
    ∑ i, max (⟪p,v i⟫ - √s) 0 ^ 2 ≤ √δ*√L := by
  classical
  let S := univ.filter (fun i => √s < ⟪p,v i⟫)
  have h1 : ‖∑ i ∈ S, v i‖ ≤ √L + S.card*√s := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (h S).trans
    rw [add_sq, Real.sq_sqrt hL,mul_pow,Real.sq_sqrt hs]
    linarith only [show 0 ≤ 2*√L*S.card*√s by positivity]
  have h2 := (abs_le.mp (abs_real_inner_le_norm p (∑ i ∈ S, v i))).2
  rw [hp,one_mul,inner_sum] at h2
  have h3 : ∑ i, max (⟪p,v i⟫ - √s) 0 ≤ √L := by
    have he : (∑ i, max (⟪p,v i⟫ - √s) 0) = ∑ i ∈ S, (⟪p,v i⟫ - √s) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [h1,h2]
  apply le_trans _ (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg δ))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := (abs_le.mp (abs_real_inner_le_norm p (v i))).2
  rw [hp,one_mul] at hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith [le_sqrt_of_sq_le (ht i),sqrt_nonneg s])
    (sqrt_nonneg δ)) (le_max_right _ _)

/-- The number of poles depends on N and η, independently of the family
of vectors and the product bound. -/
lemma length_sum (N : ℕ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s L δ : ℝ} (v : ι → Space N),
      0 ≤ s → 0 ≤ L → (∀ i, ‖v i‖^2 ≤ δ) → (∑ i, ‖v i‖^2) ≤ L →
      (∀ S : Finset ι, ‖∑ i ∈ S, v i‖^2 ≤ L + S.card^2*s) →
      ∑ i, max (‖v i‖-√s) 0 ^ 2 ≤ 2*η^2*L + C*√δ*√L := by
  obtain ⟨P,hP,hv⟩ := finite_poles N hη
  refine ⟨2*P.card, by positivity,?_⟩
  intro ι _ s L δ v hs hL ht hsum h
  have h1 (i : ι) : max (‖v i‖-√s) 0 ^ 2 ≤ 2*η^2*‖v i‖^2 +
      2*(∑ p ∈ P, max (⟪p,v i⟫ - √s) 0 ^ 2) := by
    by_cases hz : v i = 0
    · rw [hz,norm_zero,max_eq_right (by linarith [sqrt_nonneg s]),zero_pow (by decide)]
      positivity
    obtain ⟨p,hp,hp'⟩ := hv (v i) hz
    have h2 : max (‖v i‖-√s) 0 ≤ max (⟪p,v i⟫ - √s) 0 + η*‖v i‖ := by
      apply max_le
      · linarith only [hp',le_max_left (⟪p,v i⟫ - √s) 0]
      · positivity
    have h3 := single_le_sum (f := fun p => max (⟪p,v i⟫ - √s) 0 ^ 2)
      (fun _ _ => sq_nonneg _) hp
    linarith only [pow_le_pow_left₀ (le_max_right _ _) h2 2,h3,
      sq_nonneg (max (⟪p,v i⟫ - √s) 0 - η*‖v i‖)]
  have h2 := sum_le_sum (s := P) fun p hp => cap v hs hL p (hP p hp) ht h
  rw [sum_const,nsmul_eq_mul,sum_comm] at h2
  have h3 := sum_le_sum (s := univ) fun i _ => h1 i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h3
  linarith only [h2,h3,mul_le_mul_of_nonneg_left hsum (sq_nonneg η)]

end SC.Blocks
