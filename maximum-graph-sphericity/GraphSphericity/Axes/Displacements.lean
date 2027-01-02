import GraphSphericity.Axes.Rows
import GraphSphericity.Axes.Signs

/-! # Displacements along the singleton axes -/

noncomputable section
namespace GS.Axes
open Finset

variable {V : Type}

private lemma filter_card (S : Finset V) (P : V → Prop) [DecidablePred P] :
    (S.filter P).card = (univ.filter fun x : ↥S => P x).card := by
  symm
  refine card_bij (fun x _ => x.val) (fun x hx => mem_filter.mpr ⟨x.property,
    (mem_filter.mp hx).2⟩) (fun _ _ _ _ he => Subtype.ext he) ?_
  intro y hy
  exact ⟨⟨y,(mem_filter.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩

def diff {X : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (p : Bool → V)
    (u : Bool → X → ℝ) := u false - sign G (p false) (p true) • u true

theorem displacements {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (p : Fin m → Bool → V) (S : Finset V)
    (h : ℕ) (r : Fin m → Bool → ℝ)
    (hr : ∀ i j : Fin m, i.val < h → j < i → conflict G (p i) (p j) →
      0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j))
    (hf : ∀ i : Fin m, h ≤ i.val →
      (Finset.univ.filter fun j => j < i ∧ conflict G (p i) (p j)).card ≤
        (S.filter fun x => triangle G (p i false) (p i true) x = 1).card) :
    ∃ u : Fin m → Bool → ↥S → ℝ,
      (∀ i b x, 0 < sign G (p i b) x.val * u i b x) ∧
      ∀ i j, j < i → conflict G (p i) (p j) →
        0 < sign G (p i false) (p j false) *
          (diff G (p i) (u i) ⬝ᵥ diff G (p j) (u j) +
            residual G (p i) (p j) (r i) (r j)) := by
  let F (i : Fin m) := univ.filter fun x : ↥S => triangle G (p i false) (p i true) x.val = 1
  let C (i : Fin m) := univ.filter fun j => j < i ∧ conflict G (p i) (p j)
  let σ (i : Fin m) (x : ↥S) := sign G (p i false) x.val
  let η (i j : Fin m) := sign G (p i false) (p j false)
  let R (i j : Fin m) := residual G (p i) (p j) (r i) (r j)
  have hc (i : Fin m) : (∀ j ∈ C i, 0 < η i j * R i j) ∨ (C i).card ≤ (F i).card := by
    rcases lt_or_ge i.val h with hi|hi
    · exact .inl fun j hj => hr i j hi (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
    · exact .inr ((hf i hi).trans_eq (filter_card _ _))
  obtain ⟨d,hd,hd'⟩ := rows F C σ η R (fun _ _ => sign_ne G _ _) (fun _ _ => sign_ne G _ _)
    (fun _ _ hj => (mem_filter.mp hj).2.1) hc
  choose y hy hy' using fun (i : Fin m) (x : ↥S) =>
    split_row G (p i) x.val (d i x) (fun hx => hd i x (by simp [F,hx]))
  let u (i : Fin m) (b : Bool) (x : ↥S) := y i x b
  have hu (i : Fin m) : diff G (p i) (u i) = d i := funext fun x => hy i x
  refine ⟨u,fun i b x => hy' i x b,fun i j hij hij' => ?_⟩
  rw [hu,hu]
  exact hd' i j (mem_filter.mpr ⟨mem_univ _,hij,hij'⟩)

end GS.Axes
