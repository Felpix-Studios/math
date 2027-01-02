import GraphSphericity.Axes.Corrections
import GraphSphericity.Axes.Leading

/-!
# Sharing one coordinate per pair

The finite intersection of the leading sign conditions supplies a single
positive displacement scale. We then reindex the orthogonal coordinates
and rescale all points to threshold one.
-/

noncomputable section
namespace GS.Axes
open EndStatement Filter Site
open scoped Topology

theorem realize {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (p : Fin m → Bool → V) (S : Finset V) (e : ((Fin m × Bool) ⊕ ↥S) ≃ V)
    (ep : ∀ i b, e (.inl (i,b)) = p i b) (es : ∀ x, e (.inr x) = x.val)
    (h : ℕ) (r : Fin m → Bool → ℝ)
    (hr : ∀ i j : Fin m, i.val < h → j < i → conflict G (p i) (p j) →
      0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j))
    (hf : ∀ i : Fin m, h ≤ i.val →
      (Finset.univ.filter fun j => j < i ∧ conflict G (p i) (p j)).card ≤
        (S.filter fun x => triangle G (p i false) (p i true) x = 1).card) :
    ∃ x : V → Space (m+S.card), ∀ i j, i ≠ j →
      (G.Adj i j → dist (x i) (x j) < 1) ∧ (¬G.Adj i j → 1 < dist (x i) (x j)) := by
  classical
  obtain ⟨u,hu,hd⟩ := displacements G p S h r hr hf
  obtain ⟨w,hw,ha⟩ := corrections G p r u hd
  let L := (Fin m × Bool) ⊕ ↥S
  let z (δ : ℝ) : L → Site (Fin m) ↥S :=
    Sum.elim (fun a => paired a.1 (k G (p a.1) a.2) (u a.1 a.2) (w a.1 a.2) δ)
      (fun x => single x (slope G x) δ)
  let good (a b : L) := ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < sign G (e a) (e b) * test (z δ a) (z δ b)
  have flip {a b : L} (h : good a b) : good b a := by
    unfold good
    simp_rw [sign_comm G (e b) (e a),test_comm (z _ b) (z _ a)]
    exact h
  have mixed (i : Fin m) (b : Bool) (x : ↥S) : good (.inl (i,b)) (.inr x) := by
    unfold good
    rw [ep,es]
    exact mixed_good G p r u w hw i b x (hu i b x)
  have across (i j : Fin m) (hji : j < i) (b c : Bool) :
      good (.inl (i,b)) (.inl (j,c)) := by
    unfold good
    rw [ep,ep]
    exact across_good G p r u w hw hji b c (ha i j hji b c)
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b : L, a ≠ b →
      0 < sign G (e a) (e b) * test (z δ a) (z δ b) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    suffices good a b from this.mono fun _ h _ => h
    rcases a with ⟨i,b'⟩|x <;> rcases b with ⟨j,c⟩|y
    · rcases lt_trichotomy j i with hji|rfl|hij
      · exact across i j hji b' c
      · unfold good
        rw [ep,ep]
        exact within_good G p u w j (by simpa [L] using hab)
      · exact flip (across j i hij c b')
    · exact mixed i b' y
    · exact flip (mixed j c x)
    · unfold good
      rw [es,es]
      exact single_good G (by simpa [L] using hab)
  obtain ⟨δ,hδ⟩ := he.exists
  let f := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin m ⊕ ↥S) = m + S.card by simp)).symm
  refine ⟨fun x => point f (z δ (e.symm x)),fun x y hxy => ?_⟩
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  simp only [Equiv.symm_apply_apply]
  exact Site.compare f (hδ a b (fun h => hxy (congrArg e h)))

/-- Lemma 2.1 up to the generic separation of coincident sites. -/
theorem pairLemma : PairLemma := @realize

end GS.Axes
