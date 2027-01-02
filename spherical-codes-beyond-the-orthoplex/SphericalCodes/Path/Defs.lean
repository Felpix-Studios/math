import SphericalCodes.Constructions.Window

/-!
# Signed circulants for Appendix A

Use one independent bit for each nonzero radius. The raw walk reverses
the signs in order of increasing radius. A correction will pair these
moves into swaps, preserving the signed count.
-/

noncomputable section
namespace SC.Path
open Constructions

variable {m : ℕ} [NeZero m]

def signs (e : ZMod m → ℝ) : Prop :=
  sym e ∧ e 0 = 0 ∧ ∀ i, i ≠ 0 → |e i| = 1

def raw (e : ZMod m → ℝ) (n : ℕ) (x : ZMod m) : ℝ :=
  if Offsets.radius x ≤ n then -e x else e x

def swap (e f : ZMod m → ℝ) : Prop :=
  (∑ x, e x) = (∑ x, f x) ∧ (Finset.univ.filter fun x => e x ≠ f x).card = 4

def rkey (x : ZMod m) : ZMod m := (Offsets.radius x : ZMod m)

def column (w : ZMod m → Bool) (x : ZMod m) : ℝ :=
  if x = 0 then 0 else if w (rkey x) then 1 else -1

def prob (a : ZMod m → ℝ) (x : ZMod m) : ℝ := (1 + a x)/2

omit [NeZero m] in
lemma signs.le {e : ZMod m → ℝ} (he : signs e) (x : ZMod m) : |e x| ≤ 1 := by
  by_cases h : x = 0
  · simp [h,he.2.1]
  exact (he.2.2 _ h).le

lemma signs.raw {e : ZMod m → ℝ} (he : signs e) (n : ℕ) : signs (raw e n) := by
  refine ⟨fun i => ?_,by simp [Path.raw,he.2.1],fun i hi => ?_⟩
  · simp [Path.raw,Offsets.radius_neg,he.1 i]
  · unfold Path.raw
    split <;> simp [he.2.2 i hi]

lemma column_signs (w : ZMod m → Bool) : signs (column w) := by
  refine ⟨fun i => ?_,by simp [column],fun i hi => ?_⟩
  · simp [column,rkey,Offsets.radius_neg]; rfl
  · simp only [column,if_neg hi]
    split <;> simp

lemma raw_zero {e : ZMod m → ℝ} (he : e 0 = 0) : raw e 0 = e := by
  ext x
  by_cases h : x = 0 <;> simp [raw,Offsets.radius_zero,h,he]

omit [NeZero m] in
lemma raw_last (e : ZMod m → ℝ) : raw e m = -e := by
  ext x
  have hx := Offsets.radius_bound x
  simp [raw,show Offsets.radius x ≤ m by omega]

end SC.Path
