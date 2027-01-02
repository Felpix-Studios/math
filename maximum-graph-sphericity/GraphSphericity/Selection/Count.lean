import GraphSphericity.Axes.Signs

/-! # Choosing a pair from a positive triangle -/
noncomputable section
namespace GS.Selection
open GS.Axes Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex makes a positive triangle with at least one candidate pair. -/
private lemma covers {x y z : V} (hxyz : triangle G x y z = 1) (w : V) :
    triangle G x y w = 1 ∨ triangle G y z w = 1 ∨ triangle G z x w = 1 := by
  have ht : triangle G x y w * triangle G y z w * triangle G z x w = 1 := by
    calc
      _ = triangle G x y z * sign G x w ^ 2 * sign G y w ^ 2 * sign G z w ^ 2 := by
        unfold triangle
        rw [sign_comm G z x]
        ring
      _ = 1 := by rw [hxyz,sign_sq,sign_sq,sign_sq]; norm_num
  have hn (a b : V) (h : triangle G a b w ≠ 1) : triangle G a b w = -1 := by
    have hs : triangle G a b w ^ 2 = 1 := by simp [triangle,mul_pow,sign_sq]
    exact (sq_eq_one_iff.mp hs).resolve_left h
  by_contra! h
  rw [hn _ _ h.1,hn _ _ h.2.1,hn _ _ h.2.2] at ht
  norm_num at ht

/-- One vertex of an earlier pair already rules out one of the three conflicts. -/
private lemma misses {x y z : V} (hxyz : triangle G x y z = 1) (q : Bool → V) :
    ¬ conflict G (fun t : Bool => if t then y else x) q ∨
    ¬ conflict G (fun t : Bool => if t then z else y) q ∨
    ¬ conflict G (fun t : Bool => if t then x else z) q := by
  have h (a b : V) (ht : triangle G a b (q false) = 1) :
      ¬ conflict G (fun t : Bool => if t then b else a) q := by
    intro hu
    have hm : triangle G a b (q false) = -1 := hu.1 false
    linarith only [ht,hm]
  exact (covers G hxyz (q false)).imp (h x y) (Or.imp (h y z) (h z x))

theorem choose_pair {m : ℕ} (p : Fin m → Bool → V) (S : Finset V)
    (h : 2*m ≤ S.card + 4) (x y z : V) (hxyz : triangle G x y z = 1) :
    ∃ a b c : V, ((a = x ∧ b = y ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
      (a = z ∧ b = x ∧ c = y)) ∧
      (univ.filter fun i => conflict G (fun t : Bool => if t then b else a) (p i)).card ≤
        (S.filter fun w => triangle G a b w = 1).card + 1 := by
  let F a b := (S.filter fun w => triangle G a b w = 1).card
  let C a b := (univ.filter fun i => conflict G (fun t : Bool => if t then b else a) (p i)).card
  have hf : S.card ≤ F x y + F y z + F z x := by
    have hs (w : V) : 1 ≤ (if triangle G x y w = 1 then 1 else 0) +
        (if triangle G y z w = 1 then 1 else 0) + (if triangle G z x w = 1 then 1 else 0) := by
      rcases covers G hxyz w with hw | hw | hw <;> rw [if_pos hw] <;> omega
    simpa only [F,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] using
      sum_le_sum (s := S) fun w _ => hs w
  have hc : C x y + C y z + C z x ≤ 2*m := by
    have hs (i : Fin m) :
        (if conflict G (fun t : Bool => if t then y else x) (p i) then 1 else 0) +
        (if conflict G (fun t : Bool => if t then z else y) (p i) then 1 else 0) +
        (if conflict G (fun t : Bool => if t then x else z) (p i) then 1 else 0) ≤ 2 := by
      rcases misses G hxyz (p i) with hi | hi | hi <;> rw [if_neg hi] <;> split_ifs <;> omega
    simpa only [C,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,card_univ,
      Fintype.card_fin,mul_comm m 2] using sum_le_sum (s := univ) fun i _ => hs i
  by_cases hxy : C x y ≤ F x y + 1
  · exact ⟨x,y,z,Or.inl ⟨rfl,rfl,rfl⟩,hxy⟩
  by_cases hyz : C y z ≤ F y z + 1
  · exact ⟨y,z,x,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),hyz⟩
  exact ⟨z,x,y,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),show C z x ≤ F z x + 1 by omega⟩

end GS.Selection
