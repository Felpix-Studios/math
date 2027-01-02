import GraphSphericity.Residue.Color
import GraphSphericity.Residue.Packing
import GraphSphericity.Residue.Small

/-!
# Choosing the first pairs and their radial corrections

Use radius coefficient one on all but the last pair. Its second coefficient
is −1, cancelling both contributions from that endpoint. Choosing the
first coefficient as −1−η then gives residual 2η against every earlier
pair, whatever the sign within the last pair.
-/

noncomputable section
namespace GS.Residue
open Axes

private lemma last_residual {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : Bool → V) (hv : sign G (v false) (v true) = -1) (η : ℝ) :
    residual G u v (fun b => if b then -1 else -1-η) (fun _ => 1) = 2*η := by
  simp [Axes.residual,a,hv]
  ring

/-- The residual part of the greedy construction in Section 2. -/
theorem radial {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (m : ℕ) (hn : 2*m ≤ U.card) (hm : 4*m ≤ U.card + 5)
    (hr : U.card = 2*m ∨ ¬ ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1) :
    ∃ (p : Fin m → Bool → V) (r : Fin m → Bool → ℝ),
      (∀ i b, p i b ∈ U) ∧ Function.Injective (fun z : Fin m × Bool => p z.1 z.2) ∧
      ∀ i j : Fin m, j < i → conflict G (p i) (p j) →
        0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j) := by
  by_cases hp : ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1
  · exact small G U m (hr.resolve_right (not_not.mpr hp)) hm hp
  cases m with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,0,fun i => Fin.elim0 i,
      fun z => Fin.elim0 z.1,fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨T,η,ht,ht',hc,hs⟩ := large_class G U n hn hm hp
    obtain ⟨p,hu,hin,hp'⟩ := pack U T n ht ht' hn
    let r (i : Fin (n+1)) (b : Bool) : ℝ :=
      if i.val < n then 1 else if b then -1 else -1-η (p i false)
    have hneg (i : Fin (n+1)) (hi : i.val < n) :
        sign G (p i false) (p i true) = -1 :=
      (hs _ (hu i false) _ (hp' i hi true)).trans (hc _ (hp' i hi false))
    refine ⟨p,r,hu,hin,fun i j hji _ => ?_⟩
    have hj : j.val < n := by omega
    have hrj : r j = fun _ => 1 := by funext b; simp [r,hj]
    have hη := hs _ (hu i false) _ (hp' j hj false)
    rw [hrj]
    by_cases hi : i.val < n
    · rw [hη,hc _ (hp' i hi false)]
      norm_num [Axes.residual,a,hneg i hi,hneg j hj,r,hi]
    have hri : r i = fun b => if b then -1 else -1-η (p i false) := by funext b; simp [r,hi]
    rw [hri,last_residual G _ _ (hneg j hj),← hη]
    nlinarith [sign_sq G (p i false) (p j false)]

end GS.Residue
