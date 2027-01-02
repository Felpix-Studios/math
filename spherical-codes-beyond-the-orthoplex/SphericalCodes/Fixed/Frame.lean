import SphericalCodes.Fixed.Table

/-!
# Weighted projection kernels

A family of orthonormal coefficient functions gives a projection.
Using the nullspace of the half-differences gives at least h such
functions. We also use h+1 after projecting off one direction.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset Module
namespace SC.Fixed.Table

variable {h n : ℕ} {c : ℝ} (T : Table h c)

structure Frame (n : ℕ) where
  z : Fin n → T.I → ℝ
  ortho : ∀ a b, T.E (fun i => z a i * z b i) = if a = b then 1 else 0

def weighted (X : T.I → T.V) : EuclideanSpace ℝ T.I →ₗ[ℝ] T.V where
  toFun f := ∑ i, (Real.sqrt (T.p i) * f i) • X i
  map_add' f g := by simp [mul_add, add_smul, sum_add_distrib]
  map_smul' a f := by simp [mul_left_comm _ a, mul_smul, smul_sum, smul_comm a]

theorem frame_kernel (X : T.I → T.V) (hn : finrank ℝ (T.weighted X).range + n ≤
    Fintype.card T.I) :
    ∃ F : T.Frame n, ∀ a, T.vec X (F.z a) = 0 := by
  let L := T.weighted X
  have hle : n ≤ finrank ℝ L.ker := by
    have ht := L.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace] at ht
    exact Nat.le_of_add_le_add_left (hn.trans_eq ht.symm)
  let b := stdOrthonormalBasis ℝ L.ker
  let y (a : Fin n) := (b (Fin.castLE hle a)).val
  let z (a : Fin n) (i : T.I) := y a i / Real.sqrt (T.p i)
  have hz (a : Fin n) (i : T.I) : Real.sqrt (T.p i) * z a i = y a i :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (T.pos i)).ne'
  have ho (a d : Fin n) : T.E (fun i => z a i * z d i) = if a = d then 1 else 0 := by
    calc
      _ = ⟪y d,y a⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, star_trivial, E]
        refine sum_congr rfl fun i _ => ?_
        rw [← hz a i, ← hz d i, mul_mul_mul_comm, ← sq, Real.sq_sqrt (T.pos i).le]
      _ = _ := by
        change ⟪b (Fin.castLE hle d), b (Fin.castLE hle a)⟫ = _
        rw [b.inner_eq_ite]
        simp [(Fin.castLE_injective hle).eq_iff, eq_comm]
  refine ⟨⟨z,ho⟩, ?_⟩
  intro a
  change T.vec X (z a) = 0
  have hy : L (y a) = 0 := (b (Fin.castLE hle a)).property
  refine Eq.trans ?_ hy
  change (∑ i, (T.p i * z a i) • X i) = ∑ i, (Real.sqrt (T.p i) * y a i) • X i
  refine sum_congr rfl fun i _ => ?_
  rw [← hz a i, ← mul_assoc, ← sq, Real.sq_sqrt (T.pos i).le]

theorem frame_exists : ∃ F : T.Frame h, ∀ a, T.vec T.W (F.z a) = 0 :=
  T.frame_kernel T.W ((Nat.add_le_add_right (T.weighted T.W).range.finrank_le _).trans T.dim)

namespace Frame

variable {T} (F : T.Frame n)

def P (i j : T.I) := ∑ a, F.z a i * F.z a j
def l (i : T.I) := F.P i i

lemma symm (i j : T.I) : F.P i j = F.P j i := by simp [P,mul_comm]

lemma norm_z (a : Fin n) : T.E (fun i => F.z a i ^ 2) = 1 := by
  simp [sq, F.ortho]

lemma trace_l : T.E F.l = n := by
  unfold l P; simp [T.E_sum, F.ortho]

lemma l_nonneg (i : T.I) : 0 ≤ F.l i :=
  by unfold l P; exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma reproduce (i : T.I) (a : Fin n) : T.E (fun j => F.P i j * F.z a j) = F.z a i := by
  simp only [P, sum_mul, mul_assoc, T.E_sum, T.scale, F.ortho]
  simp

lemma row_sq (i : T.I) : T.E (fun j => F.P i j ^ 2) = F.l i := by
  simp_rw [sq, show ∀ j, F.P i j * F.P i j =
    ∑ a, F.z a i * (F.P i j * F.z a j) by
      intro j
      simp only [P, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring]
  simp only [T.E_sum, T.scale, F.reproduce]
  rfl

lemma norm_sq : T.E2 (fun i j => F.P i j ^ 2) = n := by
  simp only [E2,F.row_sq,F.trace_l]

lemma sq_expand (i j : T.I) :
    F.P i j ^ 2 =
      ∑ a, ∑ b, F.z a i * F.z b i * (F.z a j * F.z b j) := by
  rw [P,sq,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

lemma K_sq_nonneg : 0 ≤ T.E2 (fun i j => T.K i j * F.P i j ^ 2) := by
  simp_rw [F.sq_expand, mul_sum, T.E2_sum]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
    T.K_positive (fun i => F.z a i * F.z b i)

lemma H_sq_le : T.E2 (fun i j => T.H i j * F.P i j ^ 2) ≤ c * n := by
  simp only [H,sub_mul,T.sub₂,T.scale₂,F.norm_sq]
  exact sub_le_self _ F.K_sq_nonneg

lemma trace_D :
    T.E2 (fun i j => T.D i j * F.P i j) =
      (n : ℝ) - ∑ a, ‖T.vec T.W (F.z a)‖^2 := by
  simp_rw [P, mul_sum, T.E2_sum, T.vec_W, F.norm_z, sum_sub_distrib]
  simp

lemma bessel (f : T.I → ℝ) :
    ∑ a, T.E (fun i => f i * F.z a i) ^ 2 ≤ T.E (fun i => f i ^ 2) := by
  let y (a : Fin n) := T.E (fun i => f i * F.z a i)
  let g (i : T.I) := ∑ a, y a * F.z a i
  have hg (a : Fin n) : T.E (fun i => g i * F.z a i) = y a := by
    simp [g, sum_mul, mul_assoc, T.E_sum, T.scale, F.ortho]
  have hfg (w : T.I → ℝ) : T.E (fun i => w i * g i) =
      ∑ a, y a * T.E (fun i => w i * F.z a i) := by
    simp only [g, mul_sum, T.E_sum, ← T.scale]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_left_comm (y a)]
  have hsq : 0 ≤ T.E (fun i => f i*f i - 2 * (f i * g i) + g i*g i) :=
    T.nonneg fun i => by nlinarith [sq_nonneg (f i - g i)]
  rw [T.add, T.sub, T.scale, hfg, hfg] at hsq
  simp only [hg, y, ← sq] at hsq
  linarith

end Frame
end SC.Fixed.Table
