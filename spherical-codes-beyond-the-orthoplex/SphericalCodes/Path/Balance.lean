import SphericalCodes.Path.BalanceMatrix
import SphericalCodes.Path.BalanceSwap

/-!
# Lemma A.2 for arbitrary paths

Write R for the square root of the order. The off-diagonal
autocorrelations only need to be bounded by L R. A column of the fixed
matrix, multiplied by the order, is `Balance.v`. The scaled square-root
correction has length at most 10 L and off-diagonal entries at most
100 L/R. The two endpoint cubics force opposite signs of the common
row sum. A single swap changes that sum by at most 10^6 L/R³.
-/
noncomputable section
namespace SC.Path
open SC.Constructions Matrix Balance

private lemma crossing {l : ℕ} {u : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h₀ : 0 ≤ u 0) (h₁ : u l ≤ 0) (ht : ∀ n < l, |u (n+1) - u n| ≤ a) :
    ∃ n ≤ l, |u n| ≤ a := by
  induction l with
  | zero => exact ⟨0,le_rfl,by rw [le_antisymm h₁ h₀,abs_zero]; exact ha⟩
  | succ l ih =>
    by_cases h : u l ≤ 0
    · obtain ⟨n,hn,hu⟩ := ih h (fun n hn => ht n (by omega))
      exact ⟨n,by omega,hu⟩
    refine ⟨l,by omega,?_⟩
    rw [abs_of_pos (lt_of_not_ge h)]
    linarith only [h₁,(abs_le.mp (ht l (by omega))).1]

/-- The scaled column form of the balancing assertion. -/
theorem balance_column {m l : ℕ} [NeZero m] {R L : ℝ} (hR : 0 < R) (hc : (m:ℝ) = R^2)
    (hL : 1 ≤ L) (hbig : 10^15 * L^2 ≤ R) (e : ℕ → ZMod m → ℝ)
    (hs : ∀ n ≤ l, signs (e n)) (hb : ∀ n ≤ l, |∑ i, e n i| ≤ 2)
    (hu : ∀ n ≤ l, ∀ i, i ≠ 0 → |(e n ⋆ᵣ e n) i| ≤ L*R)
    (ht : ∀ n < l, swap (e n) (e (n+1)))
    (h₀ : cubic (e 0) ≤ -(1000 * L^2 * R^2)) (h₁ : 1000 * L^2 * R^2 ≤ cubic (e l)) :
    ∃ n ≤ l, ∃ h, Solution R L (e n) h ∧ |total (e n) h| ≤ 10^6 * L / R := by
  let s : Size m R L := ⟨hR,hc,hL,hbig⟩
  have p (n : ℕ) (hn : n ≤ l) : Column R L (e n) := ⟨hs n hn,hb n hn,hu n hn⟩
  let f := fun n => if hn : n ≤ l then ((p n hn).solve s).choose else 0
  have q (n : ℕ) (hn : n ≤ l) : Solution R L (e n) (f n) := by
    simp only [f,dif_pos hn]
    exact ((p n hn).solve s).choose_spec
  let u n := total (e n) (f n)
  have hp : 0 < 2 * R^2 := by positivity
  have hl := s.lp
  have h0 : 0 ≤ u 0 := by
    apply nonneg_of_mul_nonneg_right _ hp
    have h := (abs_le.mp ((q 0 (Nat.zero_le _)).endpoint (p 0 (Nat.zero_le _)) s)).1
    unfold u
    linarith only [h,h₀,mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos hR)]
  have h1 : u l ≤ 0 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have h := (abs_le.mp ((q l le_rfl).endpoint (p l le_rfl) s)).2
    unfold u
    linarith only [h,h₁,mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos hR)]
  have h2 (n : ℕ) (hn : n < l) : |u (n+1) - u n| ≤ 10^6 * L / R :=
    total_change s (ht n hn) (p n hn.le) (p (n+1) hn) (q n hn.le) (q (n+1) hn)
  obtain ⟨n,hn,hh⟩ := crossing (by positivity) h0 h1 h2
  exact ⟨n,hn,f n,q n hn,hh⟩

/-- Lemma A.2. This is the exact coloring fixed point, including its
common row sum. -/
theorem balance {m l : ℕ} [NeZero m] {R L : ℝ} (hR : 0 < R) (hc : (m:ℝ) = R^2)
    (hL : 1 ≤ L) (hbig : 10^15 * L^2 ≤ R) (e : ℕ → ZMod m → ℝ)
    (hs : ∀ n ≤ l, signs (e n)) (hb : ∀ n ≤ l, |∑ i, e n i| ≤ 2)
    (hu : ∀ n ≤ l, ∀ i, i ≠ 0 → |(e n ⋆ᵣ e n) i| ≤ L*R)
    (ht : ∀ n < l, swap (e n) (e (n+1)))
    (h₀ : cubic (e 0) ≤ -(1000 * L^2 * R^2)) (h₁ : 1000 * L^2 * R^2 ≤ cubic (e l)) :
    ∃ n ≤ l, ∃ (V : Matrix (ZMod m) (ZMod m) ℝ) (r : ℝ),
      V.IsSymm ∧ V = SC.Reciprocal.step (circulant (e n)) V ∧
      (∀ i, ∑ j, V i j = r) ∧ |r| ≤ 10^6 * L / R^3 := by
  obtain ⟨n,hn,h,q,ha⟩ := balance_column hR hc hL hbig e hs hb hu ht h₀ h₁
  have p : Column R L (e n) := ⟨hs n hn,hb n hn,hu n hn⟩
  obtain ⟨hv,hf,hr⟩ := q.fixed p ⟨hR,hc,hL,hbig⟩
  refine ⟨n,hn,_,_,hv,hf,hr,?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < R^2)]
  exact (div_le_div_of_nonneg_right ha (sq_nonneg R)).trans_eq (by rw [div_div]; ring)

end SC.Path
