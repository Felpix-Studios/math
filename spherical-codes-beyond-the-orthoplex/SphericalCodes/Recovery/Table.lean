import SphericalCodes.Recovery.Cells
import SphericalCodes.Fixed.Table

/-!
# From a selected grid to an exact finite table

Each omitted row gets a fresh antipodal axis. Thus the total mass is
one, and neither the signed bounds nor the rank deficit loses anything
in the padding step.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module SC.Kernel SC.Fixed
namespace SC

variable {h m : ℕ} {c δ b : ℝ} {D A K R Q : Op}

lemma Kernel.Admissible.nonneg (ha : Admissible h c D A K) : 0 ≤ c := by
  obtain ⟨R,Q,hs⟩ := ha.schur
  have ht := hs.pos.inner_nonneg_right (Q (star A one))
  have he : ⟪Q (star A one), (1-D) (Q (star A one))⟫ = ⟪one,(A*Q*star A) one⟫ := by
    have hp : R * star A = 0 := by
      simpa only [star_mul, hs.inv.pstar, star_zero] using congrArg star hs.ap
    have hm : (1-D) (Q (star A one)) = star A one := by
      rw [← mul_apply_eq_comp, hs.inv.tq, sub_apply, one_apply_eq_self,
        ← mul_apply_eq_comp, hp, zero_apply, sub_zero]
    rw [hm, real_inner_comm,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [he] at ht
  have hr := hs.residual.inner_nonneg_right one
  rw [sub_apply, inner_sub_right] at hr
  have hp (a b : ℝ) (ha' : |a| = 1) (hb' : |b| = 1) :=
    ha.signed a b ha' hb' _ _ one_nonneg one_nonneg
  have h₁ := hp 1 1 (by norm_num) (by norm_num)
  have h₂ := hp 1 (-1) (by norm_num) (by norm_num)
  have h₃ := hp (-1) 1 (by norm_num) (by norm_num)
  have h₄ := hp (-1) (-1) (by norm_num) (by norm_num)
  simp only [add_apply,sub_apply,
    smul_apply,inner_add_right,inner_sub_right,real_inner_smul_right,
    one_inner] at h₁ h₂ h₃ h₄
  linarith

namespace Recovery

variable (s : Finset (Fin m))

def Tests (s : Finset (Fin m)) (D A Q : Op) (δ : ℝ) : Prop :=
  ∀ (i : Fin m) (a : Bool), ∀ z ∈ (space s)ᗮ,
    |⟪z,(1-D) (direction A Q (kept s i) a)⟫| ≤ ‖z‖ * δ

def Accurate (s : Finset (Fin m)) (D A K : Op) (δ : ℝ)
    (T : Table h b) (ι : Fin m ≃ T.I) : Prop :=
  (∀ i, T.p (ι i) = (m:ℝ)⁻¹) ∧
  ∀ i j a b, |⟪T.x (ι i) a,T.x (ι j) b⟫ -
    (⟪kept s i,signed D A K a b (kept s j)⟫ +
      if i = j then sign a * sign b * (m:ℝ) else 0)| ≤ 2*δ^2

theorem table_exists_with_opposites (hm : 0 < m) (ha : Admissible h c D A K)
    (h₀ : Schur h D A K R Q)
    (hs : Small D (space s)) (ht : Tests s D A Q δ) (hd : 0 ≤ δ) (hb : c + 2*δ^2 ≤ b) :
    ∃ (T : Table h b) (ι : Fin m ≃ T.I), Accurate s D A K δ T ι ∧
      (A = 0 → K = 0 → ∀ i, T.x i false = -T.x i true) := by
  let I := Fin m × Bool
  let f (u : I) := kept s u.1
  let x (u : I) := direction A Q (f u) u.2
  let w (u : I) := pad s u.1 u.2
  choose y hy hz using fun u : I => hs.correct (x u)
  let t (u : I) := x u - y u
  let G := form (1-D) t + form (K - A * Q * star A) f + form (1 : Op) w
  have hg : G.PosSemidef :=
    ((form_pos h₀.pos t).add (form_pos h₀.residual f)).add
      (form_pos ContinuousLinearMap.isPositive_one w)
  have hr : G.rank + h ≤ m := by
    have h₁ := (projected_rank h₀ hs f t hz).trans (space_dim s)
    have h₂ : (form (1 : Op) w).rank ≤ sᶜ.card := pad_rank s
    have h₃ : G.rank ≤ (form (1-D) t + form (K - A * Q * star A) f).rank +
        (form (1 : Op) w).rank := rank_add_le _ _
    have hc : s.card + sᶜ.card = m := by simp
    omega
  obtain ⟨Y⟩ := realize hg
  have he (i j : Fin m) (a b : Bool) :
      |⟪Y.x (i,a),Y.x (j,b)⟫ - (⟪kept s i,signed D A K a b (kept s j)⟫ +
        if i = j then sign a * sign b * (m:ℝ) else 0)| ≤ 2*δ^2 := by
    have hn := hs.norm_bound hd (hy (i,a)) (hz (i,a)) (ht i a)
    have hu := corrected_pair h₀ _ _ _ _ a b (hy (i,a)) (hy (j,b))
      (hz (i,a)) hn hd (ht j b)
    rw [Y.gram, ← kept_pad s]
    simp only [G,Matrix.add_apply,form_apply,w,one_apply_eq_self]
    rw [← add_assoc,add_sub_add_right_eq_sub]
    exact hu
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let T : Table h b := {
    I := Fin m
    V := Y.V
    dim := by rw [Fintype.card_fin]; exact le_trans (Nat.add_le_add_right Y.dim _) hr
    p := fun _ => (m:ℝ)⁻¹
    pos := fun _ => by positivity
    mass := by simp [hp.ne']
    x := fun i a => Y.x (i,a)
    bound := by
      intro i j a b
      have hsign (a : Bool) : |sign a| = 1 := by cases a <;> norm_num [sign]
      have hu : ⟪kept s i,signed D A K a b (kept s j)⟫ ≤ c :=
        kept_upper s ha.nonneg (ha.signed _ _ (hsign _) (hsign _)) i j
      rw [div_inv_eq_mul]
      have hx := (abs_le.mp (he i j a b)).2
      by_cases hij : i = j <;> simp only [hij,ite_true,ite_false] at * <;> linarith
  }
  refine ⟨T,Equiv.refl _,⟨fun _ => rfl,he⟩,?_⟩
  -- A correction is orthogonal to every corrected image. Thus opposite
  -- inputs still give opposite Gram rows when the center form vanishes.
  intro hA hK i
  change Y.x (i,false) = -Y.x (i,true)
  have hx : x (i,false) = -x (i,true) := by simp [x,f,direction,hA,sign]
  have hw : w (i,false) = -w (i,true) := by simp [w,pad,sign]
  have hres : K - A * Q * star A = 0 := by simp [hA,hK]
  have hpair (j : I) : ⟪Y.x (i,false) + Y.x (i,true),Y.x j⟫ = 0 := by
    have ho (k : I) : ⟪y k,(1-D) (x j - y j)⟫ = 0 :=
      ((space s).mem_orthogonal' _).mp (hy k) _ (hz j)
    rw [inner_add_left,Y.gram,Y.gram]
    simp only [G,hres,Matrix.add_apply,form_apply,zero_apply,inner_zero_right,t,
      inner_sub_left,ho,hx,hw,inner_neg_left]
    ring
  have hz' : ⟪Y.x (i,false) + Y.x (i,true),Y.x (i,false) + Y.x (i,true)⟫ = 0 := by
    rw [inner_add_right,hpair,hpair,add_zero]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hz')

theorem table_exists (hm : 0 < m) (ha : Admissible h c D A K) (h₀ : Schur h D A K R Q)
    (hs : Small D (space s)) (ht : Tests s D A Q δ) (hd : 0 ≤ δ) (hb : c + 2*δ^2 ≤ b) :
    ∃ (T : Table h b) (ι : Fin m ≃ T.I), Accurate s D A K δ T ι := by
  obtain ⟨T,ι,hT,-⟩ := table_exists_with_opposites s hm ha h₀ hs ht hd hb
  exact ⟨T,ι,hT⟩

end Recovery
end SC
