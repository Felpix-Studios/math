import SphericalCodes.First.Orient
import SphericalCodes.Kernel.Density

/-! # Saturating a kernel bound on constants -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Filter Finset
open scoped RealInnerProductSpace Topology
variable {D A K B : Op}

/-- A functional of constant sign vanishing on the constant function is zero. -/
lemma test_zero {x : H} (h : ∀ f : H, 0 ≤ f → ⟪f,x⟫ ≤ 0) (hz : ⟪one,x⟫ = 0) : x = 0 := by
  have ht : (fun n => P n x) =ᶠ[atTop] fun _ => (0:H) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : ∑ i, (Real.sqrt n)⁻¹ * ⟪e n i,x⟫ = 0 := by
      have he : ⟪P n one,x⟫ = 0 := by rw [P_one hn,hz]
      simpa only [P_apply_sum,sum_inner,real_inner_smul_left,e_one] using he
    have hnn (i : Fin n) : (Real.sqrt n)⁻¹ * ⟪e n i,x⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (h _ (e_nonneg i))
    have hi (i : Fin n) : ⟪e n i,x⟫ = 0 := by
      have ha := (sum_eq_zero_iff_of_nonpos (fun i _ => hnn i)).mp hs i (mem_univ i)
      exact (mul_eq_zero.mp ha).resolve_left (by positivity)
    simp [P_apply_sum,hi]
  exact tendsto_nhds_unique (P_tendsto x) (tendsto_const_nhds.congr' ht.symm)

lemma test_ext (h : ∀ f g : H, 0 ≤ f → 0 ≤ g → ⟪f,B g⟫ = 0) : B = 0 := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  have h' : ⟪f⁺-f⁻,B (g⁺-g⁻)⟫ = 0 := by
    simp only [map_sub,inner_sub_left,inner_sub_right,
      h _ _ (posPart_nonneg _) (posPart_nonneg _),h _ _ (posPart_nonneg _) (negPart_nonneg _),
      h _ _ (negPart_nonneg _) (posPart_nonneg _),h _ _ (negPart_nonneg _) (negPart_nonneg _),
      sub_zero]
  simpa only [posPart_sub_negPart,zero_apply,inner_zero_right] using h'

lemma saturated (h : Upper B 1) (hz : ⟪one,B one⟫ = 1) : B = J := by
  have hh (f g : H) (hf : 0 ≤ f) (hg : 0 ≤ g) : ⟪f,(B-J) g⟫ ≤ 0 := by
    rw [sub_apply,J_apply,inner_sub_right,real_inner_smul_right,real_inner_comm g one]
    linarith only [h f g hf hg]
  have h0 : (B-J) one = 0 := by
    refine test_zero (fun f hf => hh f one hf one_nonneg) ?_
    rw [sub_apply,J_apply,one_inner,one_smul,inner_sub_right,hz,one_inner,sub_self]
  apply sub_eq_zero.mp
  apply test_ext
  intro f g hf hg
  have h1 : (B-J).adjoint f = 0 := by
    refine test_zero ?_ ?_
    · intro g hg
      rw [adjoint_inner_right,real_inner_comm]
      exact hh f g hf hg
    · rw [adjoint_inner_right,h0,inner_zero_left]
  rw [← adjoint_inner_left,h1,inner_zero_left]

lemma J_inner (f g : H) : ⟪f,J g⟫ = ⟪f,one⟫ * ⟪g,one⟫ := by
  rw [J_apply,real_inner_smul_right,real_inner_comm g one,mul_comm]

lemma saturated_sides (h : Four D A K 1) (hD : D one = one) (hK : K.IsPositive) :
    D = J-K ∧ star A = A := by
  have hc : Upper (K+D) 1 := by
    intro f g hf hg
    simpa only [add_apply,inner_add_right,abs_of_nonneg hf,abs_of_nonneg hg] using four_avg h f g
  have hd : K+D = J := by
    refine saturated hc ?_
    have hu := hc one one one_nonneg one_nonneg
    simp only [add_apply,inner_add_right,hD,one_inner] at hu ⊢
    linarith only [hu,hK.inner_nonneg_right one]
  refine ⟨eq_sub_of_add_eq' hd,sub_eq_zero.mp (test_ext ?_)⟩
  intro f g hf hg
  have h₁ := h 1 (-1) (by norm_num) (by norm_num) f g hf hg
  have h₂ := h (-1) 1 (by norm_num) (by norm_num) f g hf hg
  have he : ⟪f,(K+D) g⟫ = ⟪f,one⟫ * ⟪g,one⟫ := by rw [hd,J_inner]
  simp only [add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,real_inner_smul_right]
    at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he]

end SC.First
