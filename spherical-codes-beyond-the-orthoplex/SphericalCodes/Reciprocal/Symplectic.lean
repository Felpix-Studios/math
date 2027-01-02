import SphericalCodes.Reciprocal.Incidence
import SphericalCodes.Reciprocal.Regular

/-! # The symplectic family over the field of two elements -/
noncomputable section
namespace SC.Reciprocal
open Matrix EndStatement
open scoped Classical LinearAlgebra.Projectivization

abbrev Binary (a : ℕ) := (Fin a → ZMod 2) × (Fin a → ZMod 2)
abbrev Vertex (a : ℕ) := ℙ (ZMod 2) (Binary a)

def alternating (a : ℕ) : Binary a →ₗ[ZMod 2] Binary a →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ _ (fun x y => x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,add_dotProduct]; abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_sub])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,dotProduct_add]; abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_sub])

lemma alternating_form (a : ℕ) : Form (alternating a) := by
  constructor
  · intro x y h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have he := DFunLike.congr_fun h (0,Pi.single i 1)
      simpa only [alternating,LinearMap.mk₂_apply,dotProduct_zero,dotProduct_single_one,sub_zero] using he
    · have he := DFunLike.congr_fun h (Pi.single i 1,0)
      simpa only [alternating,LinearMap.mk₂_apply,dotProduct_zero,dotProduct_single_one,zero_sub,
        neg_inj] using he
  · intro x y
    simp only [alternating,LinearMap.mk₂_apply,sub_eq_zero]
    rw [dotProduct_comm x.1,dotProduct_comm x.2,eq_comm]

lemma binary_card (a : ℕ) : Fintype.card (Binary a) = 4^a := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← mul_pow]
  rfl

variable {a : ℕ} [Fintype (Vertex a)]

lemma vertex_card : Fintype.card (Vertex a) + 1 = 4^a := by
  have h := Projectivization.card' (ZMod 2) (Binary a)
  simpa only [Nat.card_eq_fintype_card,binary_card,ZMod.card,show 2-1 = (1:ℕ) by decide,
    mul_one] using h.symm

lemma symplectic_degree (i : Vertex a) :
    ∑ j, support (alternating a) i j = (4:ℝ)^a / 2 := by
  have h := (alternating_form a).row i
  rw [binary_card,ZMod.card] at h
  push_cast at h
  linarith only [h]

lemma symplectic_common (i j : Vertex a) (hij : i ≠ j) :
    (support (alternating a) * support (alternating a)) i j = (4:ℝ)^a/4 := by
  have h := (alternating_form a).off i j hij
  rw [ZMod.card,symplectic_degree] at h
  push_cast at h
  linarith only [h]

/-- Over the field of two elements, each line contains precisely one
nonzero vector. The graph has order 4^a−1 and degree 4^a/2. -/
theorem symplectic (ha : 2 ≤ a) :
    let B := support (alternating a)
    StochasticPair (color B ((4:ℝ)^a/2)) (complement B ((4:ℝ)^a/2)) := by
  have hm : (Fintype.card (Vertex a):ℝ) + 1 = 4^a := by exact_mod_cast vertex_card (a := a)
  have hl : (4:ℝ)^2 ≤ 4^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : Regular (support (alternating a)) ((4:ℝ)^a/2) := by
    refine ⟨(alternating_form a).symm,?_,support_entries,symplectic_degree,
      by positivity,by linarith only [hm,hl]⟩
    intro i
    simp only [support,Matrix.of_apply,alternating,LinearMap.mk₂_apply,hit,
      sub_eq_zero,dotProduct_comm (i.rep.1),if_true]
  apply hp.pair_iff.mpr
  intro i j hij
  rw [symplectic_common i j hij]
  split <;> linarith only [hm]

end SC.Reciprocal
