import GraphSphericity.Lorentz.Spatial

/-! # The complete bipartite projection lemma -/

noncomputable section
namespace GS.Lorentz
open EndStatement

variable {p q D : ℕ}

lemma lift_off {x : Fin p ⊕ Fin q → Space D}
    (h : ∀ i j, i ≠ j → ((biclique p q).Adj i j → dist (x i) (x j) < 1) ∧
      (¬ (biclique p q).Adj i j → 1 < dist (x i) (x j))) :
    Off (signed (fun j => lift (x (.inl j))) (fun i => lift (x (.inr i)))) := by
  have h₁ (i j) (hij : i ≠ j) (ha : (biclique p q).Adj i j) :
      0 < B (lift (x i)) (lift (x j)) := by
    rw [B_lift]
    nlinarith only [(h i j hij).1 ha,dist_nonneg (x := x i) (y := x j)]
  have h₂ (i j) (hij : i ≠ j) (ha : ¬ (biclique p q).Adj i j) :
      B (lift (x i)) (lift (x j)) < 0 := by
    rw [B_lift]
    nlinarith only [(h i j hij).2 ha]
  rintro (i|i) (j|j) hij <;>
    simp only [signed,Sum.elim_inl,Sum.elim_inr,B_neg,B_neg',neg_neg,neg_lt_zero]
  · exact h₂ _ _ hij (by simp [biclique])
  · exact h₁ _ _ hij (by simp [biclique])
  · exact h₁ _ _ hij (by simp [biclique])
  · exact h₂ _ _ hij (by simp [biclique])

/-- Lemma 3.2. One ordering of the two parts yields the strict
spherical code in the predicted dimension. -/
theorem projection (hp : 0 < p) (hq : 0 < q) (hn : D+3 ≤ p+q)
    (h : Strict (completeBipartiteGraph (Fin p) (Fin q)) D) :
    Projection p q D ∨ Projection q p D := by
  obtain ⟨x,_,hx⟩ := h
  let P : Pair p q D :=
    ⟨fun j => lift (x (.inl j)),fun i => lift (x (.inr i)),
      fun _ => rfl,fun _ => rfl,fun _ => B_lift_self _,fun _ => B_lift_self _,lift_off hx⟩
  rcases P.order hn with hQ | hQ
  · obtain ⟨Q⟩ := hQ
    exact .inl (Q.normalized hp hq)
  · obtain ⟨Q⟩ := hQ
    exact .inr (Q.normalized hq hp)

end GS.Lorentz
