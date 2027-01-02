import PaperStatements
import SphericalCodes.Reciprocal.Theorems

/-!
# Reciprocal blocks and the coloring test

The full Gram equality uses the normalization of Proposition 4.1.
The fixed point is unique among all symmetric solutions, regardless
of whether its row sums vanish.
-/

noncomputable section
namespace SC.FiniteStatements
open EndStatement PaperStatements Reciprocal
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma S_eq (V : Matrix ι ι ℝ) : Finite.S V = S V := by
  ext i j
  exact (S_apply i j).symm

lemma step_eq (E V : Matrix ι ι ℝ) : Finite.step E V = step E V := by
  rw [Finite.step,S_eq]
  rfl

private lemma eligible_iff (V : Matrix ι ι ℝ) (a : ℝ) :
    Finite.Eligible V a ↔ Admissible V a := by
  constructor
  · rintro ⟨hs,hd,hr,ha,hc⟩
    exact ⟨hs,hd,hr,ha,hc⟩
  · intro h
    exact ⟨h.symm,h.diag,h.row,h.hdiag,h.cap⟩

private lemma gram_eq {d : ℕ} {V : Matrix ι ι ℝ} {a : ℝ} {X Y : ι → Space d}
    (h : Gram V a X Y) :
    Matrix.gram ℝ (Sum.elim X Y) = ξ (Fintype.card ι) a • Finite.block V := by
  obtain ⟨hx,hy,hxy⟩ := h
  change _ = ξ (Fintype.card ι) a • block V
  ext (i|i) (j|j) <;>
    simp only [Matrix.gram_apply,Sum.elim_inl,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul,
      block,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,mul_neg,hx,hy,hxy]
  rw [real_inner_comm,hxy,Constructions.proj_symm.apply]

theorem proposition_4_1 : Proposition_4_1 := by
  intro ι _ _ d hm hd m
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_,fun C D h => ⟨(eligible_iff ..).mpr (from_pair h).1,by rw [S_eq,dictionary_S h]⟩⟩
  intro V a hp
  have p := (eligible_iff V a).mp hp
  obtain ⟨ha,X,Y,hG,hx,hxy⟩ := construction p hm hd
  refine ⟨ha,X,Y,?_,hx,hxy,?_,?_⟩
  · have hm' : m ≠ 0 := by unfold m; exact_mod_cast Fintype.card_pos.ne'
    have he : 1 - 1/m + a = (m - 1 + m*a)/m := by field_simp
    rw [he,div_div_eq_mul_div,one_mul]
    exact gram_eq hG
  · intro he
    subst a
    have hv : V = left V - right V := by
      ext i j
      simp only [left,right,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      ring
    refine ⟨_,_,to_pair p,hv,?_,(gram_equality X Y).mp hG⟩
    rw [S_eq,← dictionary_S (to_pair p),← hv]
  · rintro ⟨C,D,h,rfl,_⟩
    obtain ⟨i⟩ := this
    exact (p.hdiag i).symm.trans ((from_pair h).1.hdiag i)

theorem corollary_4_2 : Corollary_4_2 := by
  intro d hd m s τ ht hmt x h
  exact simultaneous hd τ ht hmt x h

theorem proposition_4_3 : Proposition_4_3 := by
  intro ι _ _ E hm hs hd he
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have p : Coloring E := ⟨hs,hd,he⟩
  simp only [step_eq,S_eq]
  refine ⟨p.fixed,?_⟩
  intro V hv hV
  obtain ⟨W,⟨hw,hW,h⟩,_⟩ := p.test hm
  rw [p.unique hv hw hV hW]
  exact h

end SC.FiniteStatements
