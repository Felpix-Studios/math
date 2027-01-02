import GraphSphericity.Core.Lower
import GraphSphericity.Core.Upper

/-! # Maximum sphericity and the extremal graphs -/

namespace GS.Core
open EndStatement

theorem strict_fin {N : ℕ} (G : SimpleGraph (Fin N)) : Strict G (bound N) := by
  simpa using strict_bound G

theorem induced_le {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : W → V} (hf : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : sphericity H ≤ sphericity G := by
  have he : H = G.comap f := SimpleGraph.ext (funext fun i => funext fun j => propext (hadj i j).symm)
  rw [he]
  exact sphericity_le (restrict (attainment G).2.1 hf)

theorem comap_eq {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : W ≃ V) : sphericity (G.comap e) = sphericity G := by
  refine le_antisymm (induced_le (G := G) e.injective (fun _ _ => Iff.rfl))
    (induced_le (G := G.comap e) e.symm.injective ?_)
  intro i j
  simp

theorem balanced : Balanced := by
  intro N hn
  let G := biclique (N/2) ((N+1)/2)
  have hc : Fintype.card (Fin (N/2) ⊕ Fin ((N+1)/2)) = N := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hu := strict_bound G
  rw [hc] at hu
  exact le_antisymm (sphericity_le hu) (lower N hn _ (attainment G).1.1)

/-- The witness is the actual balanced biclique, relabeled on Fin N. -/
theorem maximum : Maximum := by
  intro N hn
  refine ⟨?_,?_⟩
  · let e := (Fintype.equivFinOfCardEq (α := Fin (N/2) ⊕ Fin ((N+1)/2))
      (n := N) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)).symm
    exact ⟨_, (comap_eq (biclique (N/2) ((N+1)/2)) e).trans (balanced N hn)⟩
  · rintro _ ⟨G,rfl⟩
    exact sphericity_le (strict_fin G)

theorem universal : Universal := by
  intro N hn
  refine ⟨fun G => strict_fin G,fun d hd => ?_⟩
  obtain ⟨G,hG⟩ := (maximum N hn).1
  exact hG ▸ sphericity_le (hd G)

theorem main : PaperStatements.Theorem_1_1 := by
  intro N hn
  dsimp only
  rw [balanced N hn, formula N hn]
  exact ⟨maximum N hn,rfl,rfl⟩

theorem extension : PaperStatements.Extension := by
  intro k G f hf hadj
  have h := induced_le (G := G) (H := biclique (2*k+1) (2*k+1)) hf hadj
  have h₁ := balanced (4*k+2) (by omega)
  rw [show (4*k+2)/2 = 2*k+1 by omega,show (4*k+2+1)/2 = 2*k+1 by omega] at h₁
  rw [h₁] at h
  exact le_antisymm (sphericity_le (strict_fin G))
    ((show bound (4*k+3) = bound (4*k+2) by unfold bound; omega).le.trans h)

theorem one_vertex : PaperStatements.OneVertex := by
  intro G
  exact Nat.eq_zero_of_le_zero (sphericity_le (strict_fin G))

theorem odd_bound : OddBound := by
  intro d hd x h
  by_contra! hbad
  exact Loss.odd hd x ⟨h,hbad⟩

end GS.Core
