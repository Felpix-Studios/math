import GraphSphericity.Axes.Realize
import GraphSphericity.Core.Strict
import GraphSphericity.Core.Three
import GraphSphericity.Selection.Greedy
import PaperStatements

/-! # The universal upper bound -/

namespace GS.Core
open EndStatement Axes Selection Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Empty and singleton graphs have a strict representation in dimension zero. -/
theorem trivial_graph (hn : Fintype.card V ≤ 1) : Strict G 0 := by
  have ht := Fintype.card_le_one_iff.mp hn
  exact ⟨fun _ => 0,fun i j _ => ht i j,fun i j h => (h (ht i j)).elim⟩

/-- The strict conclusion of the pair lemma, including separation of sites. -/
theorem shared [DecidableRel G.Adj] {m : ℕ}
    (p : Fin m → Bool → V) (S : Finset V) (e : ((Fin m × Bool) ⊕ ↥S) ≃ V)
    (ep : ∀ i b, e (.inl (i,b)) = p i b) (es : ∀ x, e (.inr x) = x.val)
    (h : ℕ) (r : Fin m → Bool → ℝ)
    (hr : ∀ i j : Fin m, i.val < h → j < i → conflict G (p i) (p j) →
      0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j))
    (hf : ∀ i : Fin m, h ≤ i.val →
      (univ.filter fun j => j < i ∧ conflict G (p i) (p j)).card ≤
        (S.filter fun x => triangle G (p i false) (p i true) x = 1).card) :
    Strict G (Fintype.card V - m) := by
  have hc : 2*m+S.card = Fintype.card V := by simpa [mul_comm] using Fintype.card_congr e
  rw [show Fintype.card V - m = m + S.card by omega]
  by_cases hpos : 0 < m + S.card
  · obtain ⟨x,hx⟩ := pairLemma G p S e ep es h r hr hf
    exact separate hpos x hx
  · rw [show m + S.card = 0 by omega]
    exact trivial_graph G (by omega)

/-- All feasible savings up to the bound are available. -/
theorem saving (m : ℕ) (hn : 2*m ≤ Fintype.card V) (hm : 4*m ≤ Fintype.card V + 5) :
    Strict G (Fintype.card V - m) := by
  classical
  obtain ⟨P⟩ := Selection.select G univ m (by simpa) (by simpa)
  obtain ⟨e,ep,es⟩ := P.labels
  exact shared G P.p P.S e ep es P.h P.r P.radial P.free

theorem upper : PaperStatements.Upper := by
  intro V inst G hn
  by_cases h3 : Fintype.card V = 3
  · rw [h3]
    exact three G h3
  exact saving G ((Fintype.card V + 5)/4) (by omega) (by omega)

theorem strict_bound : Strict G (bound (Fintype.card V)) := by
  by_cases h : 2 ≤ Fintype.card V
  · exact upper G h
  rw [show bound (Fintype.card V) = 0 by unfold bound; omega]
  exact trivial_graph G (by omega)

theorem attainment : PaperStatements.Attainment := by
  intro V inst G
  have h := least (strict_bound G)
  exact ⟨⟨represents h.1,fun _ hd => Nat.sInf_le hd⟩,h⟩

end GS.Core
