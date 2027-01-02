import SphericalCodes.First.Cells
import SphericalCodes.First.Continuity
import SphericalCodes.Reciprocal.StableGram
import SphericalCodes.Reciprocal.Transitive
import SphericalCodes.Kernel.Rectangle

/-! # The four endpoint blocks of the stable matching -/
noncomputable section
namespace SC.First
open Kernel Matrix Finset Filter EndStatement
open SC.Rigidity (Idx Labels s m w s_pos m_ge ms)
open SC.Constructions (proj avg avg_apply)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {d : ℕ}

def side (a : Bool) : Idx d → Idx d ⊕ Idx d := if a then Sum.inl else Sum.inr

lemma side_inj (a : Bool) : Function.Injective (side (d := d) a) := by
  cases a <;> [exact Sum.inr_injective; exact Sum.inl_injective]

def baseBlock (d : ℕ) (a b : Bool) : Mat (d+1) :=
  if a = b then proj _ else -proj _

def deviation (x : Fin (2*d+2) → Space d) (e : Labels d) (a b : Bool) : Op :=
  lift ((gram ℝ (x ∘ e)).submatrix (side a) (side b) - w d • baseBlock d a b)

def target (V : Op) (a b : Bool) : Op :=
  if a = b then if a then correction V - V else correction V + V else 0

lemma target_eq {V : Mat (d+1)} (hv : V.IsSymm) (a b : Bool) :
    lift ((Reciprocal.block V).submatrix (side a) (side b)) =
      lift (baseBlock d a b) + target (lift V) a b := by
  cases a <;> cases b
  · change lift (Reciprocal.minus V) = lift (proj _) + (correction (lift V) + lift V)
    rw [Reciprocal.minus,lift_add,lift_add,correction_lift hv,add_assoc]
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · change lift (Reciprocal.plus V) = lift (proj _) + (correction (lift V) - lift V)
    rw [Reciprocal.plus,lift_sub,lift_add,correction_lift hv,add_sub_assoc]

lemma selected_sum (a : Bool) (f : Idx d ⊕ Idx d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (side a i) ≤ ∑ i, f i := by
  rw [← sum_image (side_inj a).injOn]
  exact sum_le_univ_sum_of_nonneg hf

lemma selected_bound (M : Matrix (Idx d ⊕ Idx d) (Idx d ⊕ Idx d) ℝ) (a b : Bool) :
    ‖lift (M.submatrix (side a) (side b))‖ ≤ ‖M‖ := by
  refine (norm_lift_le _).trans (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
  rw [Reciprocal.frob_sq]
  refine le_trans ?_ (selected_sum a (fun i => ∑ j, M i j ^ 2) (fun _ => by positivity))
  exact sum_le_sum fun i _ => selected_sum b (fun j => M (side a i) j ^ 2) (fun _ => sq_nonneg _)

lemma deviation_bound (x : Fin (2*d+2) → Space d) (e : Labels d)
    {V : Mat (d+1)} (hv : V.IsSymm) (a b : Bool) :
    ‖deviation x e a b - w d • target (lift V) a b‖ ≤
      ‖gram ℝ (x ∘ e) - w d • Reciprocal.block V‖ := by
  refine le_trans (le_of_eq ?_) (selected_bound _ a b)
  rw [submatrix_sub,submatrix_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    lift_sub,lift_smul,target_eq hv,smul_add,deviation,lift_sub,lift_smul]
  rw [sub_sub]

lemma deviation_upper (x : Fin (2*d+2) → Space d) (e : Labels d)
    {σ : ℝ} (hc : Code x σ) (hs : s d ≤ σ) (a : Bool) :
    Upper (deviation x e a a) (m d * (σ + s d)) := by
  have he : m d = ((d+1:ℕ):ℝ) := by simp [m]
  rw [he]
  refine upper_lift (by omega) (fun i j => ?_)
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have hw : w d * (m d)⁻¹ = s d := by rw [← ms]; field_simp
  simp only [Matrix.sub_apply,submatrix_apply,gram_apply,Function.comp_apply,
    Matrix.smul_apply,smul_eq_mul,baseBlock,if_true,proj,Matrix.one_apply,avg_apply,
    Fintype.card_fin,← he,mul_sub,hw]
  by_cases hij : i = j
  · subst j; rw [if_pos rfl,hc.1,w]; linarith
  · rw [if_neg hij]; linarith only [hc.2 _ _ (e.injective.ne ((side_inj a).ne hij))]

lemma lift_row {V : Mat (d+1)} (hr : ∀ i, ∑ j, V i j = 0) : lift V one = 0 := by
  rw [← P_one (show 0 < d + 1 by omega),P_apply_sum,map_sum]
  simp only [e_one,map_smul,← Finset.smul_sum,lift_e]
  rw [sum_comm]
  simp only [← Finset.sum_smul,hr,zero_smul,sum_const_zero,smul_zero]

lemma permute_block (V : Mat (d+1)) (hv : V.IsSymm) (p : Equiv.Perm (Idx d)) :
    Reciprocal.block (V.submatrix p p) =
      (Reciprocal.block V).submatrix (Equiv.sumCongr p p) (Equiv.sumCongr p p) := by
  ext (i|i) (j|j) <;>
    simp [Reciprocal.block,Reciprocal.plus,Reciprocal.minus,Reciprocal.root_permutation hv,
      proj,Matrix.one_apply]

lemma permute_norm (x : Fin (2*d+2) → Space d) (e : Labels d)
    {V : Mat (d+1)} (hv : V.IsSymm) (p : Equiv.Perm (Idx d)) :
    ‖gram ℝ (x ∘ ((Equiv.sumCongr p p).trans e)) - w d • Reciprocal.block (V.submatrix p p)‖ =
      ‖gram ℝ (x ∘ e) - w d • Reciprocal.block V‖ := by
  let q := Equiv.sumCongr p p
  let M := gram ℝ (x ∘ e) - w d • Reciprocal.block V
  rw [permute_block V hv p]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Reciprocal.frob_sq,Reciprocal.frob_sq]
  change (∑ i, ∑ j, M (q i) (q j) ^ 2) = ∑ i, ∑ j, M i j ^ 2
  rw [← Equiv.sum_comp q (fun i => ∑ j, M i j ^ 2)]
  exact sum_congr rfl fun i _ => Equiv.sum_comp q (fun j => M (q i) j ^ 2)

end SC.First
