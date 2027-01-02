import SphericalCodes.Residual.Transfer

/-! # Closure of the Schur condition at a compact defect -/

noncomputable section
namespace SC.Residual
open Kernel Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {D A K P Q : Op} {Dm Am Km Pm Qm : ℕ → Op}

private lemma eval_tendsto (ha : Tendsto Am atTop (𝓝 A)) (y : H) :
    Tendsto (fun n => Am n y) atTop (𝓝 (A y)) :=
  ((ContinuousLinearMap.apply ℝ H y).continuous.tendsto A).comp ha

lemma positive_closed (ha : Tendsto Am atTop (𝓝 A)) (hp : ∀ᶠ n in atTop, (Am n).IsPositive) :
    A.IsPositive := by
  refine (isPositive_iff' _).mpr ⟨?_,fun y => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq ha.star ha
      (hp.mono fun _ hn => hn.isSelfAdjoint)
  · exact ge_of_tendsto ((eval_tendsto ha y).inner tendsto_const_nhds)
      (hp.mono fun _ hn => hn.inner_nonneg_left y)

lemma block_pos (s : Schur h D A K P Q) (x y : H) :
    0 ≤ ⟪x,K x⟫ + 2*⟪x,A y⟫ + ⟪(1-D) y,y⟫ := by
  let z := Q (star A x)
  have sp : P*star A = 0 := by
    simpa only [star_mul,s.inv.pstar,star_zero] using congrArg star s.ap
  have hz : (1-D) z = star A x := by
    change ((1-D)*Q*star A) x = _
    rw [s.inv.tq,sub_mul,one_mul,sp,sub_zero]
  have hi (v : H) : ⟪star A x,v⟫ = ⟪x,A v⟫ := adjoint_inner_left A v x
  have hj : ⟪(1-D) y,z⟫ = ⟪x,A y⟫ := by
    rw [show ⟪(1-D) y,z⟫ = ⟪y,(1-D) z⟫ from s.pos.isSymmetric y z,
      hz,real_inner_comm,hi]
  have h1 := s.pos.inner_nonneg_left (z+y)
  rw [map_add,hz,inner_add_left,inner_add_right,inner_add_right,hi,hi,hj] at h1
  have h2 : 0 ≤ ⟪x,K x - A z⟫ := s.residual.inner_nonneg_right x
  rw [inner_sub_right] at h2
  linarith only [h1,h2]

private lemma ap_limit
    (hs : ∀ᶠ n in atTop, Schur h (Dm n) (Am n) (Km n) (Pm n) (Qm n))
    (hd : Tendsto Dm atTop (𝓝 D)) (ha : Tendsto Am atTop (𝓝 A))
    (hk : Tendsto Km atTop (𝓝 K)) (hp : (1-D)*P = 0) : A*P = 0 := by
  have hpos (x y : H) : 0 ≤ ⟪x,K x⟫ + 2*⟪x,A y⟫ + ⟪(1-D) y,y⟫ :=
    ge_of_tendsto (((tendsto_const_nhds.inner (eval_tendsto hk x)).add
      ((tendsto_const_nhds.inner (eval_tendsto ha y)).const_mul 2)).add
      ((eval_tendsto (hd.const_sub 1) y).inner tendsto_const_nhds))
      (hs.mono fun _ hn => block_pos hn x y)
  apply ContinuousLinearMap.ext
  intro y
  let x := A (P y)
  change x = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  by_contra h
  have hz : (1-D) (P y) = 0 := by change ((1-D)*P) y = 0; rw [hp]; rfl
  let t := (-(⟪x,K x⟫+1)/2)/⟪x,x⟫
  have ht : t*⟪x,x⟫ = -(⟪x,K x⟫+1)/2 := div_mul_cancel₀ _ h
  have h' := hpos x (t • P y)
  rw [map_smul,map_smul,hz,smul_zero,inner_zero_left,real_inner_smul_right] at h'
  change 0 ≤ ⟪x,K x⟫ + 2*(t*⟪x,x⟫) + 0 at h'
  linarith only [ht,h']

/-- The auxiliary inverses use the limiting kernel projection at every
index. They converge in norm and give the uniform rank bound needed for
the trace estimate, including when the nullity increases in the limit. -/
theorem limit_schur
    (hs : ∀ᶠ n in atTop, Schur h (Dm n) (Am n) (Km n) (Pm n) (Qm n))
    (hd : Tendsto Dm atTop (𝓝 D)) (ha : Tendsto Am atTop (𝓝 A))
    (hk : Tendsto Km atTop (𝓝 K)) (hc : IsCompactOperator D) :
    ∃ P Q : Op, ∃ Q' : ℕ → Op, Schur h D A K P Q ∧
      Tendsto Q' atTop (𝓝 Q) ∧ ∀ᶠ n in atTop,
        (Q' n).IsPositive ∧ Q' n - 1 = Q' n * Dm n * (1-P) - P ∧
        (Km n - Am n*Q' n*star (Am n)).IsPositive ∧
        FinRank (Km n - Am n*Q' n*star (Am n)) ∧
        rank (Km n - Am n*Q' n*star (Am n)) ≤ rank P - h := by
  have ht := hd.const_sub 1
  have hp := positive_closed ht (hs.mono fun _ hn => hn.pos)
  obtain ⟨P,hsP,hfP,hz,hu⟩ := kernel_proj hp hc
  let Q := cutInv (1-D) P
  let Q' n := cutInv (1-Dm n) P
  obtain ⟨hq,hu'⟩ := cutInv_cont ht hu
  have he : ∀ᶠ n in atTop, Restricted (1-Dm n) P (Q' n) :=
    (hs.and hu').mono fun _ hn => cutInv_restricted hn.1.pos hsP hn.2
  have hm := (hs.and he).mono fun _ hn => transfer hn.1 hfP hn.2
  have htF := hk.sub ((ha.mul hq).mul ha.star)
  have hf := positive_closed htF (hm.mono fun _ hn => hn.2.1)
  have hr := rank_closed htF (hm.mono fun _ hn => hn.2.2)
  refine ⟨P,Q,Q',⟨hp,(cutInv_restricted hp hsP hu).inverse hp hz,hfP,
    hm.exists.choose_spec.1,ap_limit hs hd ha hk hz,hf,hr.1,hr.2⟩,hq,?_⟩
  filter_upwards [hs,he,hm] with n hn hq' hm'
  exact ⟨hq'.positive hn.pos,hq'.id,hm'.2⟩

end SC.Residual
