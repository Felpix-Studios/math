import SphericalCodes.First.Positive

/-!
# A real operator square root

For positive B solve X²+2X=B. Write a=‖B‖ and Y=aI-X. The equation
for Y is a contraction on the closed ball of radius a. This gives the
positive square root I+X of I+B directly on the real Hilbert space.
-/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Metric
open scoped RealInnerProductSpace NNReal
variable {A B X Y : Op} {a : ℝ}

structure Root (B X : Op) : Prop where
  pos : X.IsPositive
  square : X*X + X + X = B

lemma Root.unique (h : Root B X) (g : Root B Y) : X = Y := by
  apply sub_eq_zero.mp
  apply rayleigh_sylvester h.pos g.pos
  rw [show X*(X-Y) + (X-Y)*Y + (X-Y+(X-Y)) =
    (X*X+X+X) - (Y*Y+Y+Y) by noncomm_ring,h.square,g.square,sub_self]

lemma Root.comm (h : Root B X) (hc : A*B = B*A) : A*X = X*A := by
  apply sub_eq_zero.mp
  apply rayleigh_sylvester h.pos h.pos
  rw [show X*(A*X-X*A) + (A*X-X*A)*X + (A*X-X*A+(A*X-X*A)) =
    A*(X*X+X+X) - (X*X+X+X)*A by noncomm_ring,h.square,hc,sub_self]

lemma Root.is_sqrt (h : Root B X) :
    (1+X).IsPositive ∧ (1+X)*(1+X) = 1+B := by
  refine ⟨isPositive_one.add h.pos,?_⟩
  rw [← h.square]; noncomm_ring

private def iterate (B : Op) (a : ℝ) (X : Op) :=
  (a+a+2)⁻¹ • ((a*(a+2)) • (1:Op) - B + X*X)

private lemma maps_ball (hb : B.IsPositive) (ha : ‖B‖ ≤ a) :
    Set.MapsTo (iterate B a) (closedBall 0 a) (closedBall 0 a) := by
  have ha' := (norm_nonneg B).trans ha
  intro X hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [iterate,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (a+a+2)⁻¹),
    inv_mul_eq_div,div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  have h₁ := shifted_norm hb (show ‖B‖ ≤ a*(a+2) by nlinarith)
  have h₂ := (norm_mul_le X X).trans (mul_self_le_mul_self (norm_nonneg X) hx)
  linarith only [h₁,h₂]

private lemma contracts (B : Op) (ha : 0 ≤ a) (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ a) :
    dist (iterate B a X) (iterate B a Y) ≤ ((a+a)/(a+a+2)) * dist X Y := by
  rw [dist_eq_norm,dist_eq_norm,iterate,iterate,← smul_sub,add_sub_add_left_eq_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (a+a+2)⁻¹),
    inv_mul_eq_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  rw [show X*X-Y*Y = X*(X-Y) + (X-Y)*Y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  linarith only [norm_mul_le X (X-Y),norm_mul_le (X-Y) Y,
    mul_le_mul_of_nonneg_right hx (norm_nonneg (X-Y)),
    mul_le_mul_of_nonneg_left hy (norm_nonneg (X-Y))]

private lemma exists_fixed (hb : B.IsPositive) (ha : ‖B‖ ≤ a) :
    ∃ X, ‖X‖ ≤ a ∧ star X = X ∧ iterate B a X = X := by
  have ha' := (norm_nonneg B).trans ha
  let S := closedBall (0:Op) a
  have hf := maps_ball hb ha
  let F := Set.MapsTo.restrict (iterate B a) S S hf
  let k : ℝ≥0 := ⟨(a+a)/(a+a+2),by positivity⟩
  have hc : ContractingWith k F := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul (fun X Y => ?_)⟩
    · change (a+a)/(a+a+2) < 1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    · exact contracts B ha' (mem_closedBall_zero_iff.mp X.2) (mem_closedBall_zero_iff.mp Y.2)
  obtain ⟨X,hx,h,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hf hc (mem_closedBall_self (x := (0:Op)) ha') (edist_ne_top _ _)
  have hx' := mem_closedBall_zero_iff.mp hx
  change iterate B a X = X at h
  refine ⟨X,hx',?_,h⟩
  have hs : iterate B a (star X) = star X := by
    have h' := congrArg star h
    simpa only [iterate,star_smul,star_trivial,star_add,star_sub,star_one,star_mul,
      hb.isSelfAdjoint.star_eq] using h'
  have hd := contracts B ha' (show ‖star X‖ ≤ a by rwa [star_eq_adjoint,adjoint.norm_map]) hx'
  rw [hs,h] at hd
  have hk : (a+a)/(a+a+2) < 1 := hc.1
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := star X) (y := X)])

theorem root_exists (hb : B.IsPositive) : ∃! X, Root B X := by
  let a := ‖B‖
  have ha : 0 ≤ a := norm_nonneg B
  obtain ⟨X,hx,hs,h⟩ := exists_fixed hb (le_refl a)
  let Y := a • (1:Op) - X
  suffices hr : Root B Y from ⟨Y,hr,fun Z hz => hz.unique hr⟩
  refine ⟨shifted_pos hs hx,?_⟩
  have he := congrArg (fun Z : Op => (a+a+2) • Z) h
  dsimp only [iterate] at he
  rw [smul_inv_smul₀ (by positivity : a+a+2 ≠ 0)] at he
  have he' : (a*(a+2)) • (1:Op) + X*X - (a+a+2) • X = B := by
    rw [← he]; abel
  rw [← he',show a*(a+2) = a*a + (a+a) by ring]
  simp only [Y,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    add_smul,two_smul,smul_sub,smul_smul]
  abel

end SC.First
