import Mathlib
import EndStatement

/-! # The shift and quartic polynomial for odd codes -/

noncomputable section
namespace GS.Odd
open EndStatement Matrix
open scoped RealInnerProductSpace

def ceiling (d : ℕ) : ℝ := 1 / (2*(d:ℝ)+1)
def param (d : ℕ) : ℝ := 1 / (2*(d:ℝ))

def C (p : ℝ) := 1 + 2*p
def L (p : ℝ) := 2 + p
def ν (p : ℝ) := 2 + 22*p
def A (p : ℝ) := 2 + ν p
def v (p : ℝ) := 1 + 2*p*L p
def α (p : ℝ) := 3/2 + p + 14*p^2
def b (p : ℝ) := 17/24 + 33*p/16

def F (p u : ℝ) := (u^2-1)^2 - ν p * (u^2-1)

def E (d : ℕ) (p : ℝ) :=
  F p (L p) + d*F p (v p) + α p * (d + L p ^ 3 - d * v p ^ 3)

variable {d : ℕ} {ι : Type} [DecidableEq ι]

def shift (s : ℝ) (x : ι → Space d) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then 0 else (s-⟪x i,x j⟫)/(1-s)

def quartic [Fintype ι] (p : ℝ) (P : Matrix ι ι ℝ) :=
  ((P*P-1)*(P*P-1) - ν p • (P*P-1)).trace

lemma ceiling_pos (d : ℕ) : 0 < ceiling d := by unfold ceiling; positivity

lemma ceiling_lt (hd : 1 ≤ d) : ceiling d < 1 := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma ratio (hd : 1 ≤ d) : ceiling d / (1-ceiling d) = param d := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_eq_iff (sub_pos.mpr (ceiling_lt hd)).ne']
  unfold ceiling param
  field_simp
  ring

end GS.Odd
