import SphericalCodes.Kernel.Defs

/-! # Independent uniform samples of a kernel -/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory

def law (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => μ

instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

/-- Samples use the given representative only at pairs of distinct labels. -/
def sample {n : ℕ} (b : ℝ → ℝ → ℝ) (x : Fin n → ℝ) : Mat n :=
  Matrix.of fun i j => if i = j then 0 else b (x i) (x j) / n

end SC.Sampling
