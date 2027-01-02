import SphericalCodes.Kernel.Defs
import SphericalCodes.Blocks.Errors

/-! # A code with its selected pairs and projection -/

noncomputable section
namespace SC.Limit
open EndStatement Kernel Filter
open scoped Topology

variable {k : ℕ}

namespace Sample
variable (Z : Sample k)

def D : Op := lift (Blocks.D Z.Y)
def A : Op := lift (Blocks.A Z.Y)
def K : Op := lift (Blocks.K Z.Y)
def absA : Op := lift ((Blocks.A Z.Y).map fun r => |r|)
def err : Op := lift (Blocks.common Z.Y)

end Sample

structure Regime (X : ℕ → Sample k) (c : ℝ) : Prop where
  dim : Tendsto (fun n => (X n).d) atTop atTop
  scale : Tendsto (fun n => (X n).d * (X n).s) atTop (𝓝 c)

structure Converges (X : ℕ → Sample k) (D A K : Op) : Prop where
  d : Tendsto (fun n => (X n).D) atTop (𝓝 D)
  a : Tendsto (fun n => (X n).A) atTop (𝓝 A)
  k : Tendsto (fun n => (X n).K) atTop (𝓝 K)

def AllStrong {k : ℕ} (X : ℕ → Sample k) (D A K : Op) : Prop :=
  Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) A ∧ Strong (fun n => (X n).K) K

def TraceLoss (X : ℕ → Sample k) (A K : Op) : Prop :=
  Tendsto (fun n => tr (X n).K - hsSq ((X n).A - A)) atTop (𝓝 (tr K))

end SC.Limit
