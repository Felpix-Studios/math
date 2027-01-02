import SphericalCodes.Limit.Defs

/-! # Common relabeling of the three projected blocks -/

noncomputable section
namespace SC.Limit
open EndStatement Kernel

namespace Sample
variable {k : ℕ} (Z : Sample k) (σ : Equiv.Perm (Fin Z.m))

def pairs : Pairing Z.x (Real.sqrt Z.d)⁻¹ Z.m Z.b where
  e := (Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.refl (Fin Z.b))).trans Z.p.e
  close i := Z.p.close (σ i)
  far := Z.p.far
  left_min i := Z.p.left_min (σ i)
  right_min i := Z.p.right_min (σ i)

lemma endpoint (i : Fin Z.m) (a : Bool) : (Z.pairs σ).endpoint i a = Z.p.endpoint (σ i) a :=
  rfl

def projection : Projected (Z.pairs σ) Z.s where
  R := Z.Y.R
  dim := Z.Y.dim
  M := Z.Y.M
  Mnn := Z.Y.Mnn
  Mle := Z.Y.Mle
  v := Z.Y.v
  vmem := Z.Y.vmem
  vnorm := Z.Y.vnorm
  vle := Z.Y.vle
  t := Z.Y.t ∘ σ
  tge i := Z.Y.tge (σ i)
  teq i := Z.Y.teq (σ i)
  offdiag i j h := Z.Y.offdiag (σ i) (σ j) (σ.injective.ne h)
  loss i := Z.Y.loss (σ i)
  selected := Z.Y.selected

def relabel : Sample k := { Z with p := Z.pairs σ, Y := Z.projection σ }

lemma relabel_K : Blocks.K (Z.relabel σ).Y = (Blocks.K Z.Y).submatrix σ σ := rfl
lemma relabel_A : Blocks.A (Z.relabel σ).Y = (Blocks.A Z.Y).submatrix σ σ := rfl

lemma relabel_D : Blocks.D (Z.relabel σ).Y = (Blocks.D Z.Y).submatrix σ σ := by
  have he : (1 : Mat Z.m).submatrix σ σ = 1 := by
    ext i j
    simp [Matrix.one_apply]
  exact congrArg (fun C => C - (Matrix.gram ℝ (Blocks.difference Z.Y)).submatrix σ σ) he.symm

end Sample
end SC.Limit
