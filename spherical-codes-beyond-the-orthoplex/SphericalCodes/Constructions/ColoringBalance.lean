import SphericalCodes.Constructions.ColoringError
import SphericalCodes.Constructions.Endpoints
import SphericalCodes.Reciprocal.Transitive

/-!
# The uncentered coloring equation

The signs selected by the centered construction also give a small common
row sum for the original equation of Proposition 4.3. The residual in
that equation is the slope adjustment and the centering correction.
-/

noncomputable section
namespace SC.Constructions
open Matrix SC.Reciprocal
open scoped Matrix.Norms.Frobenius

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e h : G → ℝ}

omit [DecidableEq G] in
lemma SignRow.coloring (p : SignRow R e) : Coloring (circulant e) := by
  refine ⟨circulant_isSymm_iff.mpr p.even,fun i => by simp [p.zero],?_⟩
  intro i j hij
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (p.signs _ (sub_ne_zero.mpr hij))

def scaled (R : ℝ) (f : G → ℝ) := (R^2)⁻¹ • circulant f

private lemma scaled_len (s : Scale G R) (f : G → ℝ) : ‖scaled R f‖ = len f / R := by
  have hp := s.pos
  have hc : ‖circulant f‖ = R * len f := by
    have hf := len_nn f
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    have he (i : G) : ∑ j, circulant f i j ^ 2 = len f ^ 2 := by
      rw [len_sq]
      exact (Equiv.subLeft i).sum_comp fun j => f j ^ 2
    simp only [frob_sq,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card,mul_pow]
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hc]
  field_simp

lemma scaled_root (s : Scale G R) (p : SignRow R e) (F : Fixed R e h) :
    H (scaled R (col R e h)) = scaled R h := by
  have hp := s.pos
  apply H_unique
  · refine PosSemidef.one.add (PosSemidef.smul ?_ (by positivity))
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (circulant_isSymm_iff.mpr F.even)) ?_
    intro x
    rw [star_trivial]
    exact F.positive p s x
  · have he := congrArg circulant F.eqn
    rw [circulant_smul,circulant_sub] at he
    have hf : circulant (col R e h) * circulant (col R e h) =
        (2 * R^2) • circulant h + circulant h * circulant h := by
      rw [circulant_mul,circulant_mul]
      exact (eq_sub_iff_add_eq.mp he).symm
    simp only [scaled,Matrix.smul_mul,Matrix.mul_smul,hf,smul_add]
    rw [smul_smul _ (2*R^2),show (R^2)⁻¹ * (2*R^2) = 2 by field_simp,two_smul]
    simp only [smul_add]
    abel

private lemma residual (s : Scale G R) (p : SignRow R e) (F : Fixed R e h)
    (hr : |rowError R e h| ≤ 10^44/R) :
    ‖step (circulant e) (scaled R (col R e h)) - scaled R (col R e h)‖ ≤ 10^46/R^3 := by
  have hp := s.pos
  let z := 10^45/R^3
  let r := rowError R e h
  have he : step (circulant e) (scaled R (col R e h)) - scaled R (col R e h) =
      scaled R (z • e + r • off G) := by
    ext i j
    rw [Matrix.sub_apply,step,Matrix.of_apply,S_apply,scaled_root s p F,s.card]
    simp only [scaled,Matrix.smul_apply,circulant_apply,smul_eq_mul,col,center,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply]
    unfold r z rowError
    simp only [raw,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,slope]
    ring
  rw [he,scaled_len s]
  have ha := len_add (z • e) (r • off G)
  rw [len_smul,len_smul,abs_of_pos (by unfold z; positivity)] at ha
  have hb := mul_le_mul_of_nonneg_left (p.len s) (by unfold z; positivity : 0 ≤ z)
  have hc := mul_le_mul hr s.off_len (len_nn _) (by positivity)
  rw [div_le_iff₀ hp]
  have hz : z * R + 10^44/R * (2/R) ≤ 10^46/R^3 * R := by
    unfold z
    field_simp
    norm_num
  unfold r at *
  linarith only [ha,hb,hc,hz]

private lemma common_bound (X : Matrix G G ℝ) (r : ℝ) (h : ∀ i, ∑ j, X i j = r) :
    |r| ≤ ‖X‖ := by
  have hm : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht (i : G) : r^2 ≤ Fintype.card G * ∑ j, (X i j)^2 := by
    simpa only [one_mul,h,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G => (1:ℝ)) (X i)
  apply le_of_sq_le_sq _ (norm_nonneg X)
  rw [sq_abs,frob_sq]
  apply (mul_le_mul_iff_right₀ hm).mp
  simpa only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)

private lemma common_rows (p : Coloring (circulant e)) {X : Matrix G G ℝ}
    (hx : X.IsSymm) (he : X = step (circulant e) X) (i : G) :
    ∑ j, X i j = ∑ j, X 0 j := by
  let u := Equiv.addRight i
  have hu : (circulant e).submatrix u u = circulant e := by
    ext j k
    simp [u]
  have h := Coloring.permute_fixed hx he u
  rw [hu] at h
  have ht := p.unique (hx.submatrix u) hx h he
  rw [← Equiv.sum_comp u (X i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Matrix.submatrix_apply,u,Equiv.coe_addRight,zero_add] using
    congrArg (fun A : Matrix G G ℝ => A 0 j) ht

/-- The selected column also balances the unprojected coloring equation. -/
theorem coloring_balance (s : Scale G R) (p : SignRow R e) (F : Fixed R e h)
    (hr : |rowError R e h| ≤ 10^44/R) :
    ∃ (V : Matrix G G ℝ) (r : ℝ), V.IsSymm ∧ V = step (circulant e) V ∧
      (∀ i, ∑ j, V i j = r) ∧ |r| ≤ 10^48/R^3 := by
  obtain ⟨V,⟨hv,he⟩,_⟩ := p.coloring.fixed
  have hc := common_rows p.coloring hv he
  refine ⟨V,_,hv,he,hc,?_⟩
  let Y := scaled R (col R e h)
  have hs : Y.IsSymm := (circulant_isSymm_iff.mpr (col_sym p F.even)).smul _
  have hp := s.pos
  have hy : ‖Y‖ ≤ 4 := by
    unfold Y
    rw [scaled_len s,div_le_iff₀ hp]
    linarith only [col_len p s F.small,hp]
  have ht (i : G) : ∑ j, (V-Y) i j = ∑ j, V 0 j := by
    rw [show (∑ j, (V-Y) i j) = (∑ j, V i j) - ∑ j, Y i j by
      simp only [Matrix.sub_apply,Finset.sum_sub_distrib],hc,
      show ∑ j, Y i j = 0 from correction_row R (s.center_total _) i,sub_zero]
  exact (common_bound _ _ ht).trans ((coloring_error p.coloring hv he hs hy).trans
    ((mul_le_mul_of_nonneg_left (residual s p F hr) (by norm_num : (0:ℝ) ≤ 50)).trans
      (by field_simp; norm_num)))

/-- On every route of the centered construction, the actual fixed point has
a common row sum of order at most m^(-3/2) at some intermediate step. -/
theorem coloring_on_route (s : Scale G R) (u : Route G R) :
    ∃ n ≤ u.last, ∃ (V : Matrix G G ℝ) (r : ℝ), V.IsSymm ∧
      V = step (circulant (u.sign n)) V ∧ (∀ i, ∑ j, V i j = r) ∧ |r| ≤ 10^48/R^3 := by
  obtain ⟨n,hn,h,F,hr⟩ := balanced_on_route s u
  exact ⟨n,hn,coloring_balance s (u.regular n) F hr⟩

end SC.Constructions
