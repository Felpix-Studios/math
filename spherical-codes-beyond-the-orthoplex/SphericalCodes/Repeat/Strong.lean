import SphericalCodes.Repeat.Theorems
import SphericalCodes.Limit.Defs

/-! # Strong recovery along every sufficiently large dimension -/

noncomputable section
namespace SC.Repeat
open SC.Limit SC.Kernel Filter
open scoped Topology

/-- Choose a tolerance tending to zero, with the corresponding witness
at dimension `d` for every sufficiently large `d`. -/
theorem diagonal {α : Type} (p : ℕ → ℝ → α → Prop)
    (h : ∀ ε > 0, ∀ᶠ d in atTop, ∃ x, p d ε x) :
    ∃ (ε : ℕ → ℝ) (X : ℕ → α), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ d in atTop, p d (ε d) (X d) := by
  let e (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  choose N hN using fun j => (h (e j) (by unfold e; positivity)).exists_forall_of_atTop
  let g (d : ℕ) := Nat.findGreatest (fun j => N j ≤ d) d
  have hg : Tendsto g atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (N j)] with d hd hd'
    exact Nat.le_findGreatest (P := fun i => N i ≤ d) hd hd'
  obtain ⟨x₀,-⟩ := hN 0 (N 0) le_rfl
  have hw (d : ℕ) : ∃ x, N 0 ≤ d → p d (e (g d)) x := by
    by_cases hd : N 0 ≤ d
    · obtain ⟨x,hx⟩ := hN (g d) d
        (Nat.findGreatest_spec (P := fun i => N i ≤ d) (Nat.zero_le d) hd)
      exact ⟨x,fun _ => hx⟩
    exact ⟨x₀,fun h' => (hd h').elim⟩
  choose X hX using hw
  exact ⟨e ∘ g,X,tendsto_one_div_add_atTop_nhds_zero_nat.comp hg,
    (eventually_ge_atTop (N 0)).mono hX⟩

theorem strong (h k : ℕ) (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h)
    {c : ℝ} {D A K : Op} (ha : Admissible h c D A K) :
    ∃ X : ℕ → Sample k, (∀ᶠ n in atTop, (X n).d = n) ∧ Regime X c ∧
      Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) A ∧
      Strong (fun n => (X n).K) K := by
  let p (n : ℕ) (ε : ℝ) (Z : Sample k) := Z.d = n ∧ Z.d * Z.s = c+ε ∧
    hs (Z.D - D) < ε ∧ hs (Z.A - A) < ε ∧ hs (Z.K - K) < ε
  have hw (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∃ Z, p n ε Z := by
    filter_upwards [eventually_gt_atTop 0,recover h k hh hk ha ε he] with n hn hr
    obtain ⟨x,hx,r,b,P,Y,hD,hA,hK⟩ := hr
    exact ⟨⟨n,(c+ε)/n,x,hx,r,b,P,Y⟩,rfl,mul_div_cancel₀ _ (by positivity),hD,hA,hK⟩
  obtain ⟨ε,X,he,hx⟩ := diagonal p hw
  have hd : ∀ᶠ n in atTop, (X n).d = n := hx.mono fun _ h => h.1
  refine ⟨X,hd,⟨tendsto_id.congr' (hd.mono fun _ h => h.symm),?_⟩,?_,?_,?_⟩
  · have ht := he.const_add c
    rw [add_zero] at ht
    exact ht.congr' (hx.mono fun _ h => h.2.1.symm)
  · exact squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _)
      (hx.mono fun _ h => h.2.2.1.le) he
  · exact squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _)
      (hx.mono fun _ h => h.2.2.2.1.le) he
  · exact squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _)
      (hx.mono fun _ h => h.2.2.2.2.le) he

end SC.Repeat
