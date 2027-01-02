import SphericalCodes.Path.Defs

/-!
# Correcting the signs along a path

The raw row sum changes by at most four and goes from one value to
its negative. First take a balanced row at a crossing and improve it
towards the initial row by swaps. At every subsequent radius one swap
suffices. The target moves by at most four in absolute mass, and an
improving swap saves eight while preserving the row sum.
-/

noncomputable section
namespace SC.Path
open Constructions Finset

variable {m : ℕ} [NeZero m] {e f v : ZMod m → ℝ} {B : ℝ}

private lemma move (he : signs e) (n : ℕ) :
    mass (raw e n - raw e (n+1)) ≤ 4 := by
  let a := ((n+1 : ℕ) : ZMod m)
  let S : Finset (ZMod m) := {a,-a}
  have hs : (S.card:ℝ) ≤ 2 := by
    exact_mod_cast show S.card ≤ 2 from (card_insert_le _ _).trans (by simp)
  rw [mass,← sum_subset (subset_univ S) (by
    intro i _ hi
    have h : Offsets.radius i ≠ n+1 := by
      intro h
      have hx := Offsets.endpoints i
      rw [h] at hx
      exact hi (by simpa [S,a] using hx)
    simp [raw,show Offsets.radius i ≤ n+1 ↔ Offsets.radius i ≤ n by omega])]
  refine (sum_bound (c := 2) ?_).trans (by linarith)
  intro i _
  exact (abs_sub _ _).trans (by linarith [(he.raw n).le i,(he.raw (n+1)).le i])

private lemma seed (he : signs e) : ∃ f : ZMod m → ℝ, signs f ∧ |∑ x, f x| ≤ 2 := by
  let a (n : ℕ) := ∑ x, raw e n x
  have hstep (n : ℕ) : |a n - a (n+1)| ≤ 4 := by
    simpa only [a,Pi.sub_apply,sum_sub_distrib] using
      (abs_total _).trans (move he n)
  have hend : a m = -a 0 := by simp [a,raw_zero he.2.1,raw_last]
  by_contra! h
  have hfar (n : ℕ) : 2 < |a n| := h _ (he.raw n)
  have same (n : ℕ) : 2 < a 0 ∧ 2 < a n ∨ a 0 < -2 ∧ a n < -2 := by
    induction n with
    | zero => rcases lt_abs.mp (hfar 0) with hp|hp <;> grind
    | succ n ih =>
      have hh := abs_le.mp (hstep n)
      have hnext := lt_abs.mp (hfar (n+1))
      grind
  rcases same m with h|h <;> linarith

/-- Outside the two possible solutions of 2x=0, a large discrepancy
must have at least one positive mismatch. -/
private lemma positive (hf : signs f) (hv : signs v)
    (h : (∑ x, v x) - (∑ x, f x) ≤ B+2) (hd : B+10 < mass (f-v)) :
    ∃ x, x ≠ -x ∧ f x - v x = 2 := by
  by_contra! hn
  have bound (x : ZMod m) : |f x - v x| ≤ v x - f x + if x+x = 0 then 4 else 0 := by
    by_cases hx : x+x = 0
    · rw [if_pos hx]
      linarith [(abs_sub (f x) (v x)),abs_le.mp (hf.le x),abs_le.mp (hv.le x),hf.le x,hv.le x]
    have hx0 : x ≠ 0 := by intro he; simp [he] at hx
    have hne : f x - v x ≠ 2 := hn x (mt eq_neg_iff_add_eq_zero.mp hx)
    rw [if_neg hx,add_zero]
    have h₁ := eq_or_eq_neg_of_abs_eq (hf.2.2 x hx0)
    have h₂ := eq_or_eq_neg_of_abs_eq (hv.2.2 x hx0)
    rw [abs_le]
    grind
  have ht : (∑ x : ZMod m, if x+x = 0 then (4:ℝ) else 0) ≤ 8 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((Offsets.halves (0 : ZMod m)).card:ℝ) ≤ 2 := by
      exact_mod_cast Offsets.halves_size (0 : ZMod m)
    unfold Offsets.halves at hc
    linarith
  have hh := sum_le_sum (s := univ) fun x _ => bound x
  rw [sum_add_distrib,sum_sub_distrib] at hh
  simp only [mass,Pi.sub_apply] at hd
  linarith

private lemma improve (hf : signs f) (hv : signs v)
    (hs : |∑ x, f x| ≤ 2) (hb : |∑ x, v x| ≤ B) (hd : B+10 < mass (f-v)) :
    ∃ g, signs g ∧ swap f g ∧ mass (f-v) = mass (g-v) + 8 := by
  obtain ⟨x,hx,dx⟩ := positive hf hv (by linarith [abs_le.mp hs,abs_le.mp hb]) hd
  have hm : mass (v-f) = mass (f-v) := by simp only [mass,Pi.sub_apply,abs_sub_comm (v _)]
  obtain ⟨y,hy,dy⟩ := positive hv hf (by linarith [abs_le.mp hs,abs_le.mp hb]) (hm.symm ▸ hd)
  have hxy : x ≠ y := by intro h; rw [h] at dx; linarith
  have hneg : x ≠ -y := by intro h; rw [h,hf.1,hv.1] at dx; linarith
  have ha : x ∉ ({-x,y,-y} : Finset (ZMod m)) := by simp [hx,hxy,hneg]
  have hb' : -x ∉ ({y,-y} : Finset (ZMod m)) := by simp [neg_eq_iff_eq_neg,hxy,hneg]
  have hc : y ∉ ({-y} : Finset (ZMod m)) := by simp [hy]
  let S : Finset (ZMod m) := {x,-x,y,-y}
  have size : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem ha,card_insert_of_notMem hb',
      card_insert_of_notMem hc,card_singleton]
  have same (z : ZMod m) : -z ∈ S ↔ z ∈ S := by
    simp only [S,mem_insert,mem_singleton,neg_eq_iff_eq_neg,neg_neg]
    tauto
  have err (z : ZMod m) (hz : z ∈ S) : |f z - v z| = 2 := by
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · rw [dx]; norm_num
    · rw [hf.1,hv.1,dx]; norm_num
    · rw [abs_sub_comm,dy]; norm_num
    · rw [hf.1,hv.1,abs_sub_comm,dy]; norm_num
  let g := fun z => if z ∈ S then v z else f z
  have onS (z : ZMod m) (hz : z ∈ S) : g z = v z := if_pos hz
  have offS (z : ZMod m) (hz : z ∉ S) : g z = f z := if_neg hz
  have hg : signs g := by
    refine ⟨fun i => ?_,by simp [g,hf.2.1,hv.2.1],fun i hi => ?_⟩
    · simp [g,same,hf.1 i,hv.1 i]
    · unfold g
      split
      · exact hv.2.2 _ hi
      · exact hf.2.2 _ hi
  have he : (univ.filter fun z => f z ≠ g z) = S := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨fun hz => by_contra fun h => hz (offS z h).symm,fun h hz => ?_⟩
    have hh := err z h
    rw [hz,onS z h,sub_self,abs_zero] at hh
    norm_num at hh
  have total : (∑ z, f z) = ∑ z, g z := by
    rw [← sub_eq_zero,← sum_sub_distrib,
      ← sum_subset (subset_univ S) (by intro z _ h; rw [offS z h,sub_self])]
    refine (sum_congr rfl (show ∀ z ∈ S, f z - g z = f z - v z by
      intro z hz; rw [onS z hz])).trans ?_
    unfold S
    rw [sum_insert ha,sum_insert hb',sum_insert hc,sum_singleton,hf.1,hv.1,hf.1,hv.1]
    linarith
  refine ⟨g,hg,⟨total,he ▸ size⟩,?_⟩
  rw [← sub_eq_iff_eq_add']
  simp only [mass,Pi.sub_apply,← sum_sub_distrib]
  rw [← sum_subset (subset_univ S) (by intro z _ h; rw [offS z h,sub_self])]
  refine (sum_congr rfl (show ∀ z ∈ S, |f z - v z| - |g z - v z| = 2 by
    intro z hz; rw [err z hz,onS z hz,sub_self,abs_zero,sub_zero])).trans ?_
  norm_num [size]

private lemma initial (he : signs e) (hp : 1 ≤ B) (hc : |∑ x, e x| ≤ B) :
    ∃ f, signs f ∧ |∑ x, f x| ≤ 2 ∧ mass (f-e) ≤ B+10 := by
  obtain ⟨f,hf,hs⟩ := seed he
  obtain ⟨k,hk⟩ := exists_nat_ge (mass (f-e))
  induction k generalizing f with
  | zero => exact ⟨f,hf,hs,by norm_num at hk; linarith⟩
  | succ k ih =>
    by_cases hd : mass (f-e) ≤ B+10
    · exact ⟨f,hf,hs,hd⟩
    obtain ⟨g,hg,hsw,heq⟩ := improve hf he hs hc (not_le.mp hd)
    rw [hsw.1] at hs
    exact ih g hg hs (by push_cast at hk; linarith)

private def good (e : ZMod m → ℝ) (B : ℝ) (v : ZMod m → ℝ) : Prop :=
  signs v ∧ |∑ x, v x| ≤ 2 ∧ ∃ t ≤ m, mass (v - raw e t) ≤ 100*B

private lemma path_to (he : signs e) (hp : 1 ≤ B) (hc : ∀ n ≤ m, |∑ x, raw e n x| ≤ B)
    (n : ℕ) (hn : n ≤ m) :
    ∃ (l : ℕ) (f : ℕ → ZMod m → ℝ), (∀ j ≤ l, good e B (f j)) ∧
      (∀ j < l, swap (f j) (f (j+1))) ∧ mass (f 0 - e) ≤ 100*B ∧
      mass (f l - raw e n) ≤ B+10 := by
  induction n with
  | zero =>
    obtain ⟨f,hf,hs,hh⟩ := initial he hp (by simpa [raw_zero he.2.1] using hc 0 (Nat.zero_le _))
    have hbase : good e B f :=
      ⟨hf,hs,0,Nat.zero_le _,by rw [raw_zero he.2.1]; linarith⟩
    exact ⟨0,fun _ => f,fun _ _ => hbase,fun _ h => (Nat.not_lt_zero _ h).elim,
      by linarith,by rw [raw_zero he.2.1]; exact hh⟩
  | succ n ih =>
    obtain ⟨l,f,hf,hs,hstart,hend⟩ := ih (by omega)
    by_cases hd : mass (f l - raw e (n+1)) ≤ B+10
    · exact ⟨l,f,hf,hs,hstart,hd⟩
    obtain ⟨hfl,hsl,_⟩ := hf l le_rfl
    obtain ⟨g,hg,hsw,heq⟩ := improve hfl (he.raw _) hsl (hc _ hn) (not_le.mp hd)
    have hg' : mass (g - raw e (n+1)) ≤ B+10 := by
      have ht := mass_add (f l - raw e n) (raw e n - raw e (n+1))
      rw [sub_add_sub_cancel] at ht
      linarith only [move he n,heq,hend,ht]
    have hgood : good e B g :=
      ⟨hg,by rw [← hsw.1]; exact hsl,n+1,hn,by linarith⟩
    let F := fun j => if j ≤ l then f j else g
    refine ⟨l+1,F,?_,?_,by simpa [F] using hstart,by simpa [F] using hg'⟩
    · intro j _
      unfold F
      split
      · exact hf j ‹_›
      · exact hgood
    · intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | h
      · simpa [F] using hsw
      · simpa [F,h.le,h] using hs j h

/-- The combinatorial correction in Lemma A.1. Equal successive rows
are omitted. Every retained move interchanges two opposite pairs. -/
theorem correct (hs : signs e) (hp : 1 ≤ B) (hc : ∀ n ≤ m, |∑ x, raw e n x| ≤ B) :
    ∃ (l : ℕ) (f : ℕ → ZMod m → ℝ),
      (∀ n ≤ l, signs (f n) ∧ |∑ x, f n x| ≤ 2 ∧ ∃ t ≤ m, mass (f n - raw e t) ≤ 100*B) ∧
      (∀ n < l, swap (f n) (f (n+1))) ∧
      mass (f 0 - e) ≤ 100*B ∧ mass (f l - -e) ≤ 100*B := by
  obtain ⟨l,f,hf,hstep,hstart,hend⟩ := path_to hs hp hc m le_rfl
  rw [raw_last] at hend
  exact ⟨l,f,hf,hstep,hstart,by linarith⟩

end SC.Path
