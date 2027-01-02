import SphericalCodes.Discrepancy.Sample
import SphericalCodes.Constructions.Paley

/-!
# Unrepeated Paley pairs

For a field of order m the mixed matrix is a scalar multiple of
the character matrix. The center block is a multiple of the
projection onto the vectors of sum zero.
-/

noncomputable section
open scoped RealInnerProductSpace Matrix
open EndStatement SC.Kernel SC.Limit SC.Constructions
namespace SC.Discrepancy

variable {m d : ℕ}

def cost (m : ℕ) := 1 / ((m:ℝ)+1)
def weight (m : ℕ) := (m:ℝ) / (m+1)
def factor (m : ℕ) := weight m / ((m:ℝ)-1)

def center (m : ℕ) : Mat m := factor m • proj (Fin m)
def cross (E : Mat m) : Mat m := (-factor m) • E
def difference (m : ℕ) : Mat m :=
  cost m • (1 : Mat m) + weight m • avg (Fin m) - center m

structure Character (E : Mat m) : Prop where
  pair : StochasticPair (paley E) (paley (-E))
  gram : E * Eᵀ = (m:ℝ) • (1 : Mat m) - ones (Fin m)

lemma character_exists (hp : IsPrimePow m) (hr : m % 4 = 1) :
    ∃ E : Mat m, Character E := by
  obtain ⟨hF⟩ := Fintype.nonempty_field_iff.mpr (show IsPrimePow (Fintype.card (Fin m)) by simpa)
  have hodd : ringChar (Fin m) ≠ 2 := fun he => by
    have h := FiniteField.even_card_of_char_two he
    rw [Fintype.card_fin] at h
    omega
  exact ⟨charMatrix (Fin m),paley_pair (by simpa),
    by simpa only [Fintype.card_fin] using char_mul_transpose hodd⟩

lemma cost_eq (hm : m = d+1) : cost m = 1 / ((d:ℝ) + 2) := by
  rw [cost,hm,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]

private lemma close (hm : m = d+1) (hd : 16 ≤ d) :
    1 + weight m * (1 / (m:ℝ) - 1) ≤ (Real.sqrt d)⁻¹ := by
  have hp : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : 0 < (d:ℝ) := by linarith
  rw [weight,hm,Nat.cast_add,Nat.cast_one,← one_div]
  field_simp
  nlinarith [Real.sq_sqrt hp'.le,sq_nonneg (Real.sqrt d-1)]

private lemma block_formulas {E : Mat m} {X Y : Fin m → Space d}
    (hg : EqualityGram X Y (paley E) (paley (-E))) (hm : m = d+1) (hd : 16 ≤ d)
    (i j : Fin m) :
    ((if i = j then 1 else 0) -
      (⟪X i,X j⟫ - ⟪X i,Y j⟫ - ⟪Y i,X j⟫ + ⟪Y i,Y j⟫)/4 = difference m i j) ∧
    (⟪X i,X j⟫ - ⟪X i,Y j⟫ + ⟪Y i,X j⟫ - ⟪Y i,Y j⟫)/4 = cross E i j ∧
    (⟪X i,X j⟫ + ⟪X i,Y j⟫ + ⟪Y i,X j⟫ + ⟪Y i,Y j⟫)/4 = center m i j := by
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have h0 : 0 < (m:ℝ) := by linarith
  obtain ⟨hx,hy,hxy⟩ := hg
  have he : (if j = i then (1:ℝ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
  rw [real_inner_comm (X j) (Y i)]
  simp only [hx,hy,hxy,he,difference,center,cross,paley,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,proj,Matrix.one_apply,
    ones_apply,avg_apply,Fintype.card_fin,weight,cost,factor]
  have h1 := sub_pos.mpr hp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

lemma Character.sample {E : Mat m} (he : Character E) (hm : m = d+1) (hd : 16 ≤ d) :
    ∃ Z : Sample 2, Z.d = d ∧ Z.s = cost m ∧ Z.m = m ∧ Z.b = 0 ∧
      Z.D = lift (difference m) ∧ Z.A = lift (cross E) ∧ Z.K = lift (center m) ∧
      ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = Z.s := by
  obtain ⟨X,Y,hg,hc,_⟩ := pair_realization (d := d) (by simpa using hm) he.pair
  rw [← cost_eq hm] at hc
  have hp : 16 < (m:ℝ) := by exact_mod_cast (show 16 < m by omega)
  have hm' : 0 < (m:ℝ) := by linarith
  have hs : 0 < cost m := by unfold cost; positivity
  have hs' : cost m < 1/8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hxy (i j : Fin m) : ⟪X i,Y j⟫ = weight m * (1/(m:ℝ) - if i=j then 1 else 0) := by
    simpa only [Fintype.card_fin,weight] using hg.2.2 i j
  have hf := block_formulas hg hm hd
  refine SC.Discrepancy.sample hm hd hs hs' hc ?_ ?_ _ _ _
    (fun i j => (hf i j).1) (fun i j => (hf i j).2.1) (fun i j => (hf i j).2.2)
  · intro i
    rw [hxy,if_pos rfl]
    exact close hm hd
  · intro i j hij
    rw [hxy,if_neg hij,sub_zero,weight,cost]
    field_simp

end SC.Discrepancy
