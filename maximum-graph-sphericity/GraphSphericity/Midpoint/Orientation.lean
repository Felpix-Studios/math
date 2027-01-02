import GraphSphericity.Midpoint.Matching
import GraphSphericity.Midpoint.Selection

/-! # Orienting and normalizing a dependence of the pair differences -/

noncomputable section
namespace GS.Midpoint
open EndStatement GS.Spectral GS.Odd Finset
open scoped RealInnerProductSpace

structure Witness {M : ℕ} (c : Fin M → ℝ) (s μ : ℝ) (d k : ℕ) where
  a : Fin M → Space d
  b : Fin M → Space d
  Y : Fin k → Space d
  q : Fin M → ℝ
  h : Fin k → ℝ
  qa : ∀ i, 0 ≤ q i
  total : ∑ i, q i = 1
  unitA : ∀ i, ⟪a i,a i⟫ = 1
  unitB : ∀ i, ⟪b i,b i⟫ = 1
  paired : ∀ i, ⟪a i,b i⟫ = s-(1-s)*c i
  cross : ∀ i j, i ≠ j → ⟪a i,b j⟫ ≤ s
  left : ∀ i j, ⟪Y i,a j⟫ ≤ s
  right : ∀ i j, ⟪Y i,b j⟫ ≤ s
  code : Code Y s
  lower : ∀ t : Fin k → ℝ, μ * (∑ i, t i^2) ≤ ‖∑ i, t i • Y i‖^2
  relation : (∑ i, q i • a i) - (∑ i, q i • b i) = ∑ j, h j • Y j

variable {d M m k : ℕ} {s p : ℝ}

/-- Swap the endpoints of the pairs that carry negative coefficients. -/
private theorem normalize {A B : Fin M → Space d} {Y : Fin k → Space d}
    {r : Fin M → ℝ} {h : Fin k → ℝ} (T : ℝ)
    (hr : (∑ i, r i • (A i - B i)) = ∑ j, h j • Y j) :
    (∑ i, (|r i|/T) • (if 0 ≤ r i then A i else B i)) -
    (∑ i, (|r i|/T) • (if 0 ≤ r i then B i else A i)) = ∑ j, (h j/T) • Y j := by
  rw [← sum_sub_distrib]
  calc
    _ = T⁻¹ • (∑ i, r i • (A i - B i)) := by
      rw [smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_sub,div_eq_inv_mul,mul_smul]
      by_cases hi : 0 ≤ r i
      · rw [if_pos hi,if_pos hi,abs_of_nonneg hi]
      rw [if_neg hi,if_neg hi,abs_of_neg (lt_of_not_ge hi),neg_smul,← smul_neg,neg_sub]
    _ = _ := by simp only [hr,smul_sum,div_eq_inv_mul,mul_smul]

theorem orient {x : Fin (2*d+1) → Space d} (hx : Code x s) (hs : 0 < s)
    (hs' : s < 1) (he : s/(1-s) = p) (R : Matching (shift s x) (b p) M m)
    (hk : 2*k = m+1) (hm : (m:ℝ)*p < 1) :
    Nonempty (Witness R.c s ((1-s)*(1-m*p)/2) d k) := by
  let A (i : Fin M) := R.e (.inl (.inl i))
  let B (i : Fin M) := R.e (.inl (.inr i))
  let Z (j : Fin m) := R.e (.inr j)
  have hz : Function.Injective Z := fun _ _ h => Sum.inr.inj (R.e.injective h)
  obtain ⟨u,hu,hY⟩ := select (subcode hx hz) hs hs' he hk
  let Y := (x ∘ Z) ∘ u
  have hμ : 0 < (1-s)*(1-m*p)/2 :=
    div_pos (mul_pos (sub_pos.mpr hs') (sub_pos.mpr hm)) (by norm_num)
  have hd : d < M+k := by have := R.count; omega
  obtain ⟨r,h,hr,hT⟩ := dependence (fun i => x (A i) - x (B i)) (Y := Y) hμ hY hd
  let T := ∑ i, |r i|
  let a i := if 0 ≤ r i then x (A i) else x (B i)
  let b i := if 0 ≤ r i then x (B i) else x (A i)
  have heq (i) : ⟪x (A i),x (B i)⟫ = s-(1-s)*R.c i := by
    have hne : A i ≠ B i := R.e.injective.ne (by simp)
    change _ = s-(1-s)*shift s x (A i) (B i)
    rw [shift_offdiag s x hne,mul_div_cancel₀ _ (sub_pos.mpr hs').ne']
    ring
  refine ⟨a,b,Y,fun i => |r i|/T,fun j => h j/T,fun i => div_nonneg (abs_nonneg _) hT.le,
    ?_,?_,?_,?_,?_,?_,?_,subcode (subcode hx hz) hu,hY,normalize T hr⟩
  · rw [← sum_div]
    exact div_self hT.ne'
  · intro i
    unfold a
    split <;> exact hx.1 _
  · intro i
    unfold b
    split <;> exact hx.1 _
  · intro i
    unfold a b
    split
    · exact heq i
    rw [real_inner_comm]
    exact heq i
  · intro i j hij
    unfold a b
    split <;> split <;> exact hx.2 _ _ (R.e.injective.ne (by simp [hij]))
  · intro i j
    unfold a
    split <;> exact hx.2 (Z (u i)) _ (R.e.injective.ne (by simp))
  · intro i j
    unfold b
    split <;> exact hx.2 (Z (u i)) _ (R.e.injective.ne (by simp))

end GS.Midpoint
