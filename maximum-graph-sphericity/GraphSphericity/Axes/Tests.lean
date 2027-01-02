import GraphSphericity.Axes.Sites

/-! # Exact polynomials for the three kinds of distance test -/

noncomputable section
namespace GS.Axes.Site

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def paired (i : I) (s : ℝ) (u : X → ℝ) (w : I → ℝ) (δ : ℝ) : Site I X :=
  (Pi.single i s + δ^2 • w, δ • u)

def single (x : X) (v : X → ℝ) (δ : ℝ) : Site I X :=
  (0, Pi.single x (1:ℝ) + δ • v)

variable {i j : I} {s t r q : ℝ} {u v : X → ℝ} {w z : I → ℝ} {x y : X}

omit [DecidableEq I] in
private lemma single_sq (hv : v x = 0) (δ : ℝ) :
    dot (single (I := I) x v δ) (single x v δ) = 1 + δ^2 * (v ⬝ᵥ v) := by
  simp only [dot,single,zero_dotProduct,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,single_dotProduct,dotProduct_single,smul_eq_mul,
    Pi.add_apply,Pi.single_eq_same,Pi.smul_apply,hv]
  ring

omit [DecidableEq X] in
private lemma paired_sq (hs : s^2 = 1) (hw : w i = s * (r - u ⬝ᵥ u / 2)) (δ : ℝ) :
    dot (paired i s u w δ) (paired i s u w δ) =
      1 + 2*r*δ^2 + δ^4 * (w ⬝ᵥ w) := by
  simp only [dot,paired,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,single_dotProduct,dotProduct_single,smul_eq_mul,
    Pi.add_apply,Pi.single_eq_same,Pi.smul_apply,hw]
  linear_combination (1 + 2*δ^2*(r - u ⬝ᵥ u / 2)) * hs

omit [DecidableEq I] in
lemma two_singles (hxy : x ≠ y) (hu : u x = 0) (hv : v y = 0) (δ : ℝ) :
    test (single (I := I) x u δ) (single y v δ) =
      δ * (u y + v x + δ * (u ⬝ᵥ v - (u ⬝ᵥ u + v ⬝ᵥ v) / 2)) := by
  rw [test,single_sq hu,single_sq hv]
  simp [dot,single,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    single_dotProduct,dotProduct_single,hxy.symm]
  ring

lemma pair_single (hs : s^2 = 1) (hw : w i = s * (r - u ⬝ᵥ u / 2))
    (hv : v x = 0) (δ : ℝ) :
    test (paired i s u w δ) (single x v δ) =
      δ * (u x + δ * (u ⬝ᵥ v - r - v ⬝ᵥ v / 2 - δ^2 * (w ⬝ᵥ w) / 2)) := by
  rw [test,paired_sq hs hw,single_sq hv]
  simp [dot,paired,single,dotProduct_add,smul_dotProduct,dotProduct_smul,dotProduct_single]
  ring

omit [DecidableEq X] in
lemma two_pairs (hs : s^2 = 1) (hw : w i = s * (r - u ⬝ᵥ u / 2))
    (ht : t^2 = 1) (hz : z j = t * (q - v ⬝ᵥ v / 2)) (δ : ℝ) :
    test (paired i s u w δ) (paired j t v z δ) =
      (if i = j then s*t else 0) +
      δ^2 * (u ⬝ᵥ v - r - q + w j * t + s * z i +
        δ^2 * (w ⬝ᵥ z - (w ⬝ᵥ w + z ⬝ᵥ z)/2)) := by
  rw [test,paired_sq hs hw,paired_sq ht hz]
  by_cases h : i = j
  · subst j
    simp [dot,paired,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      single_dotProduct,dotProduct_single]
    ring
  simp [dot,paired,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    single_dotProduct,dotProduct_single,h,Ne.symm h]
  ring

end GS.Axes.Site
