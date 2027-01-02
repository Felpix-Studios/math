import GraphSphericity.Residue.Radial
import GraphSphericity.Selection.Count
import GraphSphericity.Selection.Extend

/-!
# Peeling positive triangles

Remove one triangle and decrease the requested number of savings by
one. On the way back up, commit one of its three possible pairs. The
argument only uses 2m ≤ N and 4m ≤ N + 5, even at intermediate stages.
-/

noncomputable section
namespace GS.Selection
open Axes Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma from_triangle {U W : Finset V} {m : ℕ} (P : Plan G U m)
    (hsub : U ⊆ W) (hsize : W.card = U.card + 3) (hm : 4*(m+1) ≤ W.card + 5)
    (x y z : V) (hx : x ∈ W \ U) (hy : y ∈ W \ U) (hz : z ∈ W \ U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ht : triangle G x y z = 1) :
    Nonempty (Plan G W (m+1)) := by
  obtain ⟨a,b,c,ho,hc⟩ := choose_pair G P.p P.S (by have := P.count; omega) x y z ht
  have hs : a ∈ W \ U ∧ b ∈ W \ U ∧ c ∈ W \ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      triangle G a b c = 1 := by
    rcases ho with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨hx,hy,hz,hxy,hxz,hyz,ht⟩
    · refine ⟨hy,hz,hx,hyz,hxy.symm,hxz.symm,?_⟩
      rw [triangle,sign_comm G a c,sign_comm G b c]
      unfold triangle at ht
      linarith only [ht]
    · refine ⟨hz,hx,hy,hxz.symm,hyz.symm,hxy,?_⟩
      rw [triangle,sign_comm G a b,sign_comm G a c]
      unfold triangle at ht
      linarith only [ht]
  obtain ⟨ha,hb,hc',hab,hac,hbc,ht'⟩ := hs
  let u : Bool → V := fun t => if t then b else a
  have hi : Function.Injective u := by
    intro i j
    cases i <;> cases j <;> simp [u,hab,hab.symm]
  have hu (i) : u i ∈ W \ U := by cases i; exact ha; exact hb
  exact ⟨P.extend hsub hsize u c hi (fun i => (mem_sdiff.mp (hu i)).1)
    (fun i => (mem_sdiff.mp (hu i)).2) (mem_sdiff.mp hc').1 (mem_sdiff.mp hc').2
    (by intro i; cases i; exact hac; exact hbc) ht' hc⟩

theorem select (W : Finset V) (m : ℕ) (hn : 2*m ≤ W.card) (hm : 4*m ≤ W.card + 5) :
    Nonempty (Plan G W m) := by
  induction m generalizing W with
  | zero =>
    exact ⟨⟨fun i => i.elim0,W,0,0,le_rfl,fun i => i.elim0,
      fun i => i.1.elim0,Subset.rfl,fun i => i.elim0,by simp,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ m ih =>
    by_cases hr : W.card = 2*(m+1) ∨ ¬ ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1
    · obtain ⟨p,r,hp,hi,hs⟩ := Residue.radial G W (m+1) hn hm hr
      exact ⟨ofRadial p r hp hi hs⟩
    obtain ⟨hne,hneg⟩ := not_or.mp hr
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,ht⟩ := not_not.mp hneg
    let T := ({x,y,z} : Finset V)
    let U := W \ T
    have hs : T ⊆ W := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have hc : T.card = 3 := by simp [T,hxy,hxz,hyz]
    have hd : W.card = U.card + 3 := by
      rw [show U.card = W.card - 3 by rw [show U = W \ T from rfl,card_sdiff_of_subset hs,hc]]
      omega
    obtain ⟨P⟩ := ih U (by omega) (by omega)
    apply from_triangle G P sdiff_subset hd hm x y z _ _ _ hxy hxz hyz ht <;>
      simp [U,T,hx,hy,hz]

end GS.Selection
