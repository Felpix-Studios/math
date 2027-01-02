import GraphSphericity.Axes.Generic

/-! # Successively imposing signs and strict dot product inequalities -/

noncomputable section
namespace GS.Axes
open Finset Filter
open scoped Topology

variable {X : Type} [Fintype X] {m : ℕ}

private def Good (F : Finset X) (C : Finset (Fin m)) (σ : X → ℝ) (η R : Fin m → ℝ)
    (d : Fin m → X → ℝ) (u : X → ℝ) : Prop :=
  (∀ x ∉ F, 0 < σ x * u x) ∧ ∀ j ∈ C, 0 < η j * (u ⬝ᵥ d j + R j)

private lemma good_open {F : Finset X} {C : Finset (Fin m)} {σ : X → ℝ} {η R : Fin m → ℝ}
    {d : Fin m → X → ℝ} {u : X → ℝ} (h : Good F C σ η R d u) :
    ∀ᶠ v in 𝓝 u, Good F C σ η R d v := by
  refine Eventually.and (eventually_all.mpr fun x => ?_)
    ((eventually_all_finite C.finite_toSet).mpr fun j hj => ?_)
  · by_cases hx : x ∈ F
    · exact Eventually.of_forall fun _ hn => (hn hx).elim
    have hc : Continuous (fun v : X → ℝ => σ x * v x) := by fun_prop
    exact ((hc.tendsto u).eventually_const_lt (h.1 x hx)).mono fun _ hv _ => hv
  · have hc : Continuous (fun v : X → ℝ => η j * (v ⬝ᵥ d j + R j)) :=
      continuous_const.mul ((continuous_id.dotProduct continuous_const).add continuous_const)
    exact (hc.tendsto u).eventually_const_lt (h.2 j hj)

private lemma good_exists {F : Finset X} {C : Finset (Fin m)} {σ : X → ℝ}
    {η R : Fin m → ℝ} {d : Fin m → X → ℝ} {U : Finset (Fin m)} (hd : Controls d U)
    (hc : C ⊆ U) (hs : ∀ x, σ x ≠ 0) (he : ∀ j, η j ≠ 0)
    (h : (∀ j ∈ C, 0 < η j * R j) ∨ C.card ≤ F.card) :
    ∃ u, Good F C σ η R d u := by
  rcases h with h|h
  · have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ C, 0 < η j * ((t • σ) ⬝ᵥ d j + R j) := by
      refine (eventually_all_finite C.finite_toSet).mpr fun j hj => ?_
      have hf : Continuous (fun t : ℝ => η j * ((t • σ) ⬝ᵥ d j + R j)) :=
        continuous_const.mul (((continuous_id.smul continuous_const).dotProduct
          continuous_const).add continuous_const)
      exact ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (by
        simpa using h j hj)
    obtain ⟨t,ht',ht⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ht).exists
    refine ⟨t • σ,fun x _ => ?_,ht⟩
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm,← sq]
    exact mul_pos ht' (sq_pos_of_ne_zero (hs x))
  · obtain ⟨y,hy,hy'⟩ := hd C hc F h (fun j => η j - R j - σ ⬝ᵥ d j)
    refine ⟨σ + y,fun x hx => ?_,fun j hj => ?_⟩
    · rw [Pi.add_apply,hy x hx,add_zero,← sq]
      exact sq_pos_of_ne_zero (hs x)
    · rw [add_dotProduct,hy' j hj,add_sub_cancel,sub_add_cancel,← sq]
      exact sq_pos_of_ne_zero (he j)

/-- The first alternative allows a sufficiently small new row. The second
uses the free coordinates to interpolate all earlier conflict constraints. -/
theorem rows (F : Fin m → Finset X) (C : Fin m → Finset (Fin m))
    (σ : Fin m → X → ℝ) (η R : Fin m → Fin m → ℝ) (hs : ∀ i x, σ i x ≠ 0)
    (he : ∀ i j, η i j ≠ 0) (hc : ∀ i, ∀ j ∈ C i, j < i)
    (h : ∀ i, (∀ j ∈ C i, 0 < η i j * R i j) ∨ (C i).card ≤ (F i).card) :
    ∃ d : Fin m → X → ℝ, (∀ i, ∀ x ∉ F i, 0 < σ i x * d i x) ∧
      ∀ i, ∀ j ∈ C i, 0 < η i j * (d i ⬝ᵥ d j + R i j) := by
  let U (n : ℕ) := univ.filter fun i : Fin m => i.val < n
  have step (n : ℕ) (hn : n ≤ m) : ∃ d, Controls d (U n) ∧
      ∀ i ∈ U n, Good (F i) (C i) (σ i) (η i) (R i) d (d i) := by
    induction n with
    | zero => exact ⟨0,by simp [U,controls_empty]⟩
    | succ n ih =>
      let i : Fin m := ⟨n,hn⟩
      have hU : U (n+1) = insert i (U n) := by
        ext j
        simp [U,i,Fin.ext_iff]
        omega
      rw [hU]
      obtain ⟨d,hd,hg⟩ := ih (by omega)
      have hC : C i ⊆ U n := fun j hj => mem_filter.mpr ⟨mem_univ _,hc _ _ hj⟩
      obtain ⟨u,hu⟩ := good_exists hd hC (hs i) (he i) (h i)
      obtain ⟨v,hv,hd'⟩ := hd.extend i _ u (good_open hu)
      refine ⟨_,hd',fun k hk => ?_⟩
      rcases mem_insert.mp hk with rfl|hk
      · rw [Function.update_self]
        refine ⟨hv.1,fun j hj => ?_⟩
        rw [Function.update_of_ne (hc _ _ hj).ne]
        exact hv.2 _ hj
      · have hki : k < i := (mem_filter.mp hk).2
        rw [Function.update_of_ne hki.ne]
        refine ⟨(hg k hk).1,fun j hj => ?_⟩
        rw [Function.update_of_ne ((hc _ _ hj).trans hki).ne]
        exact (hg k hk).2 _ hj
  obtain ⟨d,_,hd⟩ := step m le_rfl
  have hall (i : Fin m) := hd i (mem_filter.mpr ⟨mem_univ _,i.isLt⟩)
  exact ⟨d,fun i => (hall i).1,fun i => (hall i).2⟩

end GS.Axes
