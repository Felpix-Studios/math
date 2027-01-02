import SphericalCodes.Limit.Forward
import SphericalCodes.Strong.Gap
import SphericalCodes.First.Trace
import SphericalCodes.Gap.Maximum
import SphericalCodes.Sharpness.Theorem
import SphericalCodes.Discrepancy.Theorem

/-!
# The second-order gap at the first minimum

The mixed estimate uses the greatest product of distinct labels, even
when a sequence was supplied with larger ceilings. The liminf statement
is expressed by eventual inequalities so that an infinite liminf is
allowed. The sharpness witnesses attain their displayed ceilings.
-/

noncomputable section
namespace SC.Limit
open EndStatement Kernel Filter
open scoped RealInnerProductSpace Topology

def gap (Z : Sample 2) := ((Z.d:ℝ)+1)*Z.d*(Gap.maximum Z - 1/((Z.d:ℝ)+2))

def ConvergenceCriterion : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ (X : ℕ → Sample k) (D A K : Op),
    Regime X 1 → Converges X D A K →
    Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).K) K ∧
    (AllStrong X D A K ↔ Tendsto (fun n => tr (X n).K) atTop (𝓝 (tr K)))

def GapBound : Prop :=
  ∀ (X : ℕ → Sample 2) (D A K : Op), Regime X 1 → Converges X D A K →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1 - tr K - ε ≤
      1/2 * gap (X n) + hsSq ((X n).A - A)) ∧
    (AllStrong X D A K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 2*(1-tr K)-ε ≤ gap (X n)) ∧
    (Gap.OptimalMaximum X → Gap.SmallMaximum X) ∧
    (Gap.SmallMaximum X →
      Strong (fun n => (X n).absA) (J-K) ∧ (AllStrong X D A K ↔ tr K = 1))

def SharpGap : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ (X : ℕ → Sample 2) (D A K : Op), Regime X 1 ∧ Converges X D A K ∧
      Admissible 1 1 D A K ∧ tr K = t ∧ AllStrong X D A K ∧
      Tendsto (fun n => gap (X n)) atTop (𝓝 (2*(1-t)))

def Theorem_7_3 : Prop := ConvergenceCriterion ∧ GapBound ∧ SharpGap

theorem convergence_criterion : ConvergenceCriterion := by
  intro k hk X D A K hr hc
  have hp : 0 < k := by omega
  have h := forward (h := 1) le_rfl hk hr hc
  have hd := (First.hs_identities h.admissible).1
  exact ⟨strong_D hr hp h.admissible h.weakD h.strongK hd,h.strongK,
    strong_iff hr hp h.admissible h.weakD h.strongK hd h.trace⟩

theorem gap_bound : GapBound := by
  intro X D A K hr hc
  have h := forward (h := 1) le_rfl (.inr rfl) hr hc
  have ht := convergence_criterion 2 (.inr rfl) X D A K hr hc
  refine ⟨?_,fun ha => Gap.second_order_max hr h.trace ha.2.1,
    Gap.optimal_maximum_small hr.dim,?_⟩
  · intro ε he
    simpa only [gap,← mul_assoc] using Gap.mixed_max hr h.trace ε he
  · intro hs
    have hi := (First.hs_identities h.admissible).2
    exact ⟨strong_absA hr (by decide) h.admissible h.weakA h.strongK hi h.trace
        (Gap.trace_max hr hs),
      ⟨fun ha => (Gap.strong_max_iff hr h.trace hs).mp ha.2.1,
       fun htr => ⟨ht.1,(Gap.strong_max_iff hr h.trace hs).mpr htr,ht.2.1⟩⟩⟩

theorem gap_sharp : SharpGap := by
  intro t ht hu
  obtain ⟨X,D,A,K,hr,hD,hA,hK,htr,hd,ha,hk,hg,hx⟩ := Sharpness.sharpness t ht hu
  have hc : Converges X D A K :=
    ⟨hd.op hD (.of_forall fun _ => (lift_fin _).hs),
     ha.op hA (.of_forall fun _ => (lift_fin _).hs),
     hk.op hK (.of_forall fun _ => (lift_fin _).hs)⟩
  refine ⟨X,D,A,K,hr,hc,(forward (h := 1) le_rfl (.inr rfl) hr hc).admissible,
    htr,⟨hd,ha,hk⟩,hg.congr fun n => ?_⟩
  obtain ⟨i,j,hij,he⟩ := hx n
  have hm := (Gap.maximum_spec (X n)).1.2 i j hij
  rw [he] at hm
  rw [gap,le_antisymm (Gap.maximum_le _) hm]

theorem strong_and_gap : Theorem_7_3 := ⟨convergence_criterion,gap_bound,gap_sharp⟩

end SC.Limit
