import EndStatement
import Mathlib

/-!
# The choice of threshold and distinct sites

A contraction makes the short inequalities strict. A second small
perturbation separates any coincident sites in positive dimension.
Both choices use finiteness of the list of tests.
-/

noncomputable section
namespace GS.Core
open EndStatement Filter
open scoped Topology

variable {V W : Type} {G : SimpleGraph V} {d : ℕ}

/-- Both strict comparisons imply the closed edge convention. -/
theorem represents (h : Strict G d) : Represents G d := by
  obtain ⟨x,hx,ht⟩ := h
  refine ⟨x,hx,fun i j hij => ⟨fun h => ((ht i j hij).1 h).le,fun h => ?_⟩⟩
  by_contra hn
  exact h.not_gt ((ht i j hij).2 hn)

theorem strict_iff [Finite V] : Strict G d ↔ Represents G d := by
  refine ⟨represents,?_⟩
  rintro ⟨x,hx,ht⟩
  have tests : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ i j, i ≠ j → ¬ G.Adj i j →
      1 < r * dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => eventually_all.mpr fun hn => ?_
    have hr : 1 < dist (x i) (x j) := lt_of_not_ge ((ht i j hij).not.mp hn)
    have hc : Continuous fun r : ℝ => r * dist (x i) (x j) := by fun_prop
    exact (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 1)).eventually_const_lt (by simpa)
  have pos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_const_lt zero_lt_one
  obtain ⟨r,hr,hr',ht'⟩ := (pos.and ((show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from
    self_mem_nhdsWithin).and tests)).exists
  refine ⟨fun i => r • x i,fun i j e => hx (smul_right_injective _ hr.ne' e),fun i j hij => ?_⟩
  rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨fun h => (mul_le_of_le_one_right hr.le ((ht i j hij).mp h)).trans_lt hr',
    ht' i j hij⟩

private lemma eventually_distinct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y u v : E) (hne : u ≠ v) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, x + δ • u ≠ y + δ • v := by
  by_cases he : x = y
  · subst y
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact hp.mono fun δ hδ h => hne (smul_right_injective _ hδ.ne' (add_left_cancel h))
  have hc : Continuous fun δ : ℝ => x + δ • u - (y + δ • v) := by fun_prop
  have hm := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
    (hc.tendsto 0)).eventually_ne (b₂ := 0) (by simpa [sub_ne_zero] using he)
  exact hm.mono fun _ h => sub_ne_zero.mp h

/-- Any strict realization in positive dimension can be made injective. -/
theorem separate [Fintype V] (hd : 0 < d) (x : V → Space d)
    (ht : ∀ i j, i ≠ j → (G.Adj i j → dist (x i) (x j) < 1) ∧
      (¬ G.Adj i j → 1 < dist (x i) (x j))) : Strict G d := by
  let : NeZero d := ⟨hd.ne'⟩
  let u (i : V) := Infinite.natEmbedding (Space d) (Fintype.equivFin V i).val
  have hu : Function.Injective u := (Infinite.natEmbedding (Space d)).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin V).injective)
  let z (δ : ℝ) (i : V) := x i + δ • u i
  have tests : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      z δ i ≠ z δ j ∧ (G.Adj i j → dist (z δ i) (z δ j) < 1) ∧
        (¬ G.Adj i j → 1 < dist (z δ i) (z δ j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => ?_
    have hc : Continuous fun δ : ℝ => dist (z δ i) (z δ j) := by unfold z; fun_prop
    have hs := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (hc.tendsto 0)
    refine (eventually_distinct (x i) (x j) (u i) (u j) (hu.ne hij)).and ?_
    by_cases ha : G.Adj i j
    · have h := hs.eventually_lt_const (u := 1) (by simpa [z] using (ht i j hij).1 ha)
      exact h.mono fun _ e => ⟨fun _ => e,fun hn => (hn ha).elim⟩
    · have h := hs.eventually_const_lt (u := 1) (by simpa [z] using (ht i j hij).2 ha)
      exact h.mono fun _ e => ⟨fun ha' => (ha ha').elim,fun _ => e⟩
  obtain ⟨δ,hδ⟩ := tests.exists
  exact ⟨z δ,fun i j e => by_contra fun h => (hδ i j h).1 e,fun i j h => (hδ i j h).2⟩

/-- Restrict a strict representation to any injected set of labels. -/
theorem restrict (h : Strict G d) {f : W → V} (hf : Function.Injective f) :
    Strict (G.comap f) d := by
  obtain ⟨x,hx,ht⟩ := h
  exact ⟨x ∘ f,hx.comp hf,fun _ _ hij => ht _ _ (hf.ne hij)⟩

theorem least [Finite V] {D : ℕ} (h : Strict G D) :
    IsLeast {d | Strict G d} (sphericity G) := by
  have hn : {d | Represents G d}.Nonempty := ⟨D,represents h⟩
  exact ⟨strict_iff.mpr (Nat.sInf_mem hn),fun _ hd => Nat.sInf_le (represents hd)⟩

theorem sphericity_le (h : Strict G d) : sphericity G ≤ d :=
  Nat.sInf_le (represents h)

end GS.Core
