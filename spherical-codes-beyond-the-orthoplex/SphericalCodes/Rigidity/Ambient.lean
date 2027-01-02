import SphericalCodes.Rigidity.Inverse

/-!
# A rank-one correction and the ambient identity

The inverse argument uses one extra scalar coordinate. The corrected
cross Gram factors through the (d+1)-dimensional space V d × ℝ. Both
factors are then bijections. The scalar coordinate lets us center the
test vectors at the ceiling, so the small terms are products of two
differences from that ceiling.
-/
noncomputable section
namespace SC.Rigidity.Pair
open scoped InnerProductSpace
open Finset
variable {d : ℕ} (p : Pair d)

def liftX : (V d × ℝ) →ₗ[ℝ] (Idx d → ℝ) where
  toFun z i := ⟪p.X i, z.1⟫_ℝ + z.2
  map_add' a b := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Pi.add_apply]
    ring
  map_smul' t a := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, real_inner_smul_right, mul_add]

def liftY (a : Idx d → ℝ) : V d × ℝ :=
  (-(∑ i, a i • p.Y i), s d * ∑ i, a i)

lemma M_factor (a : Idx d → ℝ) : p.liftX (p.liftY a) = p.M a := by
  funext i
  change ⟪p.X i, -(∑ j, a j • p.Y j)⟫_ℝ + s d * (∑ j, a j) =
    w d * a i - ∑ j, p.E i j * a j
  simp only [inner_neg_right, inner_sum, real_inner_smul_right,
    E, Matrix.of_apply, add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum,
    mul_comm (a _) ⟪_, _⟫_ℝ]
  ring

lemma liftX_inj (hsmall : p.r * p.B₀ ≤ 0.0000205) : Function.Injective p.liftX := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
  · intro b
    obtain ⟨a, ha⟩ := p.M_surj hsmall b
    exact ⟨p.liftY a, (p.M_factor a).trans ha⟩
  · simp [Module.finrank_prod, V, Idx]

def correct (L : Matrix (Idx d) (Idx d) ℝ) (a : Idx d → ℝ) (i : Idx d) :=
  a i + ∑ j, L i j * a j

lemma M_correct {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) (a : Idx d → ℝ) :
    p.M (correct L a) = w d • a := by
  ext i
  change w d * (a i + ∑ j, L i j * a j) -
      (∑ k, p.E i k * (a k + ∑ j, L k j * a j)) = w d * a i
  have h : ∑ j, w d * (L i j * a j) =
      ∑ j, (p.E i j * a j + ∑ k, p.E i k * (L k j * a j)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hL, add_mul, sum_mul]
    simp only [mul_assoc]
  rw [sum_add_distrib, sum_comm (f := fun j k => p.E i k * (L k j * a j))] at h
  simp only [mul_add, mul_sum, sum_add_distrib, h]
  ring

lemma ambient (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) (z z' : V d) (t t' : ℝ) :
    (∑ i, (⟪p.Y i,z'⟫_ℝ + t') * (⟪p.X i,z⟫_ℝ + t)) +
    (∑ i, ∑ j, L i j * ((⟪p.Y i,z'⟫_ℝ + t') * (⟪p.X j,z⟫_ℝ + t))) =
      -(w d * ⟪z,z'⟫_ℝ) + m d * t * t' := by
  let a := p.liftX (z,t)
  let c := correct L a
  have h : p.liftY c = w d • (z,t) := by
    apply p.liftX_inj hsmall
    rw [p.M_factor, map_smul]
    exact p.M_correct hL a
  have h1 := congrArg (fun y : V d × ℝ => ⟪y.1,z'⟫_ℝ) h
  have h2 := congrArg Prod.snd h
  change ⟪-(∑ i, c i • p.Y i),z'⟫_ℝ = ⟪w d • z,z'⟫_ℝ at h1
  change s d * (∑ i, c i) = w d * t at h2
  rw [← ms, mul_right_comm, mul_comm (m d * t)] at h2
  have h3 := mul_left_cancel₀ (s_pos d).ne' h2
  simp only [inner_neg_left, sum_inner, real_inner_smul_left] at h1
  calc
    _ = ∑ i, c i * (⟪p.Y i,z'⟫_ℝ + t') := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change _ = ((⟪p.X i,z⟫_ℝ + t) + ∑ j, L i j * (⟪p.X j,z⟫_ℝ + t)) *
        (⟪p.Y i,z'⟫_ℝ + t')
      conv_rhs => rw [add_mul, sum_mul]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, h3]
      linarith only [h1]

end SC.Rigidity.Pair
