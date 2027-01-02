import GraphSphericity.Lorentz.Dependence

/-! # Ordering the parts by the future cone -/

noncomputable section
namespace GS.Lorentz
open EndStatement Finset

variable {p q D : ℕ}

def signed (b : Fin p → V D) (a : Fin q → V D) : Fin p ⊕ Fin q → V D :=
  Sum.elim (fun j => -b j) a

structure Pair (p q D : ℕ) where
  b : Fin p → V D
  a : Fin q → V D
  tb : ∀ j, T (b j) = 1
  ta : ∀ i, T (a i) = 1
  bb : ∀ j, B (b j) (b j) = 1
  aa : ∀ i, B (a i) (a i) = 1
  off : Off (signed b a)

structure Ordered (p q D : ℕ) extends Pair p q D where
  X : V D
  witness : Witness (signed b a) X
  future : 0 < T X

namespace Pair

variable (P : Pair p q D)

lemma same_b : Off P.b := by
  intro j k hjk
  simpa [signed] using P.off (.inl j) (.inl k) (by simp [hjk])

lemma same_a : Off P.a :=
  fun i j hij => P.off (.inr i) (.inr j) (by simp [hij])

lemma across (i : Fin q) (j : Fin p) : 0 < B (P.a i) (P.b j) := by
  simpa [signed] using P.off (.inr i) (.inl j) (by simp)

lemma flip (i : Fin q ⊕ Fin p) :
    signed P.a P.b i = -signed P.b P.a ((Equiv.sumComm _ _) i) := by
  cases i <;> simp [signed]

def swap : Pair q p D where
  b := P.a
  a := P.b
  tb := P.ta
  ta := P.tb
  bb := P.aa
  aa := P.bb
  off i j hij := by
    rw [P.flip,P.flip,B_neg,B_neg',neg_neg]
    exact P.off _ _ ((Equiv.sumComm _ _).injective.ne hij)

lemma swap_witness {X : V D} (h : Witness (signed P.b P.a) X) :
    Witness (signed P.a P.b) (-X) := by
  refine ⟨by simpa using h.neg,fun i => ?_⟩
  let e := Equiv.sumComm (Fin q) (Fin p)
  obtain ⟨c,hc,hi,hx⟩ := h.omitLabel (e i)
  refine ⟨fun j => c (e j),fun j => hc (e j),hi,?_⟩
  rw [← hx,Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    ← Equiv.sum_comp e (fun j => c j • signed P.b P.a j)]
  simp only [P.flip,smul_neg,sum_neg_distrib,e]

include P in
lemma order (hn : D+3 ≤ p+q) : Nonempty (Ordered p q D) ∨ Nonempty (Ordered q p D) := by
  obtain ⟨X,h⟩ := P.off.witness (by simpa using hn)
  have ht : T X ≠ 0 := fun he => h.neg.not_ge (flat he)
  rcases ht.lt_or_gt with hx|hx
  · exact .inr ⟨⟨P.swap,-X,P.swap_witness h,neg_pos.mpr hx⟩⟩
  · exact .inl ⟨⟨P,X,h,hx⟩⟩

end Pair

namespace Ordered

variable (P : Ordered p q D)

private lemma uses_a {c : Fin p ⊕ Fin q → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hx : L (signed P.b P.a) c = P.X) : ∃ i, 0 < c (.inr i) := by
  by_contra! h
  apply P.future.not_ge
  rw [← hx,T_L]
  apply sum_nonpos
  rintro (j|i) _
  · simpa [signed,P.tb] using hc (.inl j)
  · simpa [signed,P.ta] using h i

include P in
lemma many (hq : 0 < q) : 2 ≤ q := by
  let i : Fin q := ⟨0,hq⟩
  obtain ⟨c,hc,hi,hx⟩ := P.witness.omitLabel (.inr i)
  obtain ⟨j,hj⟩ := P.uses_a hc hx
  have he : i ≠ j := fun h => hj.ne (by rw [← h,hi])
  omega

/-- Pair a representation omitting the given negative label against
that label. Every positive contribution has the required strict sign. -/
lemma positive_b (j : Fin p) : 0 < B P.X (P.b j) := by
  let v := signed P.b P.a
  obtain ⟨c,hc,hj,hx⟩ := P.witness.omitLabel (.inl j)
  obtain ⟨i,hi⟩ := P.uses_a hc hx
  have ht : B P.X (v (.inl j)) < 0 := by
    rw [← hx,B_L]
    refine sum_neg' (fun k _ => ?_) ⟨.inr i,mem_univ _,?_⟩
    · by_cases h : k = .inl j
      · simp [h,hj]
      exact mul_nonpos_of_nonneg_of_nonpos (hc k) (P.off _ _ h).le
    · exact mul_neg_of_pos_of_neg hi (P.off _ _ (by simp))
  simpa [v,signed] using ht

lemma negative_on {z : V D} {i : Fin q} (hb : ∀ j, B (P.b j) z = 0)
    (ha : ∀ k, k ≠ i → B (P.a k) z < 0) : B P.X z < 0 := by
  obtain ⟨c,hc,hi,hx⟩ := P.witness.omitLabel (.inr i)
  obtain ⟨j,hj⟩ := P.uses_a hc hx
  have hji : j ≠ i := fun h => hj.ne (by rw [h,hi])
  rw [← hx,B_L]
  refine sum_neg' ?_ ⟨.inr j,mem_univ _,mul_neg_of_pos_of_neg hj (ha j hji)⟩
  rintro (l|k) _
  · simp [signed,hb]
  · by_cases hk : k = i
    · simp [hk,hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hc _) (ha k hk).le

end Ordered
end GS.Lorentz
