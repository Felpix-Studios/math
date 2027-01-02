import GraphSphericity.Lorentz.Combinations
import GraphSphericity.Core.Realize

/-! # Realizing the spatial complement of a timelike direction -/

noncomputable section
namespace GS.Core
open EndStatement GS.Lorentz Matrix Module Finset
open scoped RealInnerProductSpace

/-- The timelike direction supplies one further independent constraint.
The Gram map factors through the common kernel of all constraints. -/
theorem spatial {D p : ℕ} {ι : Type} [Fintype ι] (b : Fin p → V D) (f : V D)
    (hs : Function.Surjective (fun x : V D => fun j => B x (b j)))
    (hf : B f f < 0) (hb : ∀ j, B f (b j) = 0)
    (u : ι → V D) (hu : ∀ i j, B (u i) (b j) = 0) (huf : ∀ i, B (u i) f = 0) :
    ∃ y : ι → Space (D+1-p), ∀ i j, ⟪y i,y j⟫ = B (u i) (u j) := by
  let q : V D →ₗ[ℝ] (Fin p → ℝ) × ℝ :=
    (LinearMap.pi fun j => dot (b j)).prod (dot f)
  have hq : Function.Surjective q := by
    rintro ⟨a,t⟩
    obtain ⟨x,hx⟩ := hs a
    let r := (t-B x f)/B f f
    refine ⟨x + r • f,Prod.ext ?_ ?_⟩
    · funext j
      change B (x + r • f) (b j) = a j
      rw [B_add,B_smul,hb,mul_zero,add_zero]
      exact congrFun hx j
    · change B (x + r • f) f = t
      rw [B_add,B_smul,show r * B f f = t-B x f from div_mul_cancel₀ _ hf.ne]
      ring
  have hk : finrank ℝ (LinearMap.ker q) = D+1-p := by
    have h := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq,finrank_top,finrank_prod,finrank_pi,Fintype.card_fin,
      finrank_self,GS.Lorentz.dim] at h
    omega
  let G := Matrix.of fun i j => B (u i) (u j)
  have hp : G.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr ?_,fun a => ?_⟩
    · ext i j
      exact B_comm _ _
    · have h := orth_nonneg hf (x := L u a) (by simp [B_L,huf])
      rw [expand] at h
      simpa only [star_trivial,dotProduct,mulVec,G,of_apply,mul_sum,mul_assoc,mul_left_comm,
        mul_comm] using h
  let eval : LinearMap.ker q →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i => (dot (u i)).comp (LinearMap.ker q).subtype
  have hr : LinearMap.range G.mulVecLin ≤ LinearMap.range eval := by
    rintro _ ⟨a,rfl⟩
    have hm : L u a ∈ LinearMap.ker q := by
      refine LinearMap.mem_ker.mpr (Prod.ext ?_ ?_)
      · funext j
        change B (L u a) (b j) = 0
        simp [B_L,hu]
      · change B (L u a) f = 0
        simp [B_L,huf]
    refine ⟨⟨L u a,hm⟩,?_⟩
    funext i
    change B (L u a) (u i) = ∑ j, B (u i) (u j) * a j
    rw [B_comm,B_L']
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hrank : G.rank ≤ D+1-p :=
    (Submodule.finrank_mono hr).trans (eval.finrank_range_le.trans_eq hk)
  obtain ⟨y,hy⟩ := gram_realization hp hrank
  exact ⟨y,fun i j => congrArg (fun M : Matrix ι ι ℝ => M i j) hy⟩

end GS.Core
