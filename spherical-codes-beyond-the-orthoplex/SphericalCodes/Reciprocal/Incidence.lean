import SphericalCodes.Reciprocal.LineCounting

/-! # Nonincidence on a finite projective space -/
noncomputable section
namespace SC.Reciprocal
open Matrix Finset
open scoped Classical LinearAlgebra.Projectivization
variable {F E : Type} [Field F] [AddCommGroup E] [Module F E]
variable {b : E →ₗ[F] E →ₗ[F] F}

/-- A nondegenerate form whose orthogonality relation is symmetric. -/
structure Form (b : E →ₗ[F] E →ₗ[F] F) : Prop where
  inj : Function.Injective b
  orth : ∀ x y, b x y = 0 ↔ b y x = 0

def support (b : E →ₗ[F] E →ₗ[F] F) : Matrix (ℙ F E) (ℙ F E) ℝ :=
  .of fun x y => hit (b x.rep y.rep)

lemma support_entries (x y : ℙ F E) : support b x y = 0 ∨ support b x y = 1 := by
  simp only [support,Matrix.of_apply,hit]
  split <;> simp

namespace Form
variable (p : Form b)
include p

lemma symm : (support b).IsSymm := by
  ext i j
  simp only [support,Matrix.transpose_apply,Matrix.of_apply,hit,p.orth j.rep i.rep]

lemma nonzero (x : ℙ F E) : b x.rep ≠ 0 := by
  rw [← map_zero b]
  exact p.inj.ne x.rep_nonzero

lemma independent (x y : ℙ F E) (h : x ≠ y) (a : F) : a • b x.rep ≠ b y.rep := by
  intro he
  rw [← map_smul] at he
  have h' := (Projectivization.mk_eq_mk_iff' F _ _ y.rep_nonzero x.rep_nonzero).mpr
    ⟨a,p.inj he⟩
  rw [Projectivization.mk_rep,Projectivization.mk_rep] at h'
  exact h h'.symm

variable [Fintype F] [Fintype E] [Fintype (ℙ F E)]

lemma row (x : ℙ F E) :
    (Fintype.card F:ℝ) * (∑ y, support b x y) = Fintype.card E :=
  line_degree (b x.rep) (p.nonzero x)

omit [Fintype F] [Fintype E] in
lemma diagonal (x : ℙ F E) : (support b * support b) x x = ∑ y, support b x y := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [p.symm.apply x y]
  exact hit_sq _

lemma off (x y : ℙ F E) (h : x ≠ y) :
    (Fintype.card F:ℝ) * (support b * support b) x y =
      ((Fintype.card F:ℝ)-1) * ∑ z, support b x z := by
  rw [Matrix.mul_apply]
  simp_rw [p.symm.apply y]
  exact line_common _ _ (p.nonzero x) (p.independent x y h)

end Form
end SC.Reciprocal
