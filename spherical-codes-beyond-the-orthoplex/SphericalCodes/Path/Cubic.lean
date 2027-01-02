import SphericalCodes.Path.Means
import SphericalCodes.Path.Probability
import SphericalCodes.Constructions.Selection

/-!
# Cubic moments of the biased sign column

In the cubic expansion, three distinct radius keys give the product of
the three biases. There are at most six exceptional summands for each
nonzero first offset. For the variance, resampling changes the cubic
by a sum of autocorrelations over the affected offsets.
-/

noncomputable section
namespace SC.Path
open SC.Constructions

variable {m : ℕ} [NeZero m] {a : ZMod m → ℝ} {M : ℝ}

private lemma abs_avg_le {p : ZMod m → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {f : Coins (ZMod m) → ℝ} {C : ℝ} (hf : ∀ w, |f w| ≤ C) : |avg p f| ≤ C := by
  rw [abs_le]
  exact ⟨by simpa using avg_mono hp (f := fun _ => -C) (g := f) fun w => (abs_le.mp (hf w)).1,
    by simpa using avg_mono hp (f := f) (g := fun _ => C) fun w => (abs_le.mp (hf w)).2⟩

omit [NeZero m] in
private lemma flip_other {i j : ZMod m} (h : rkey i ≠ rkey j) (w : Coins (ZMod m)) :
    column (flip (rkey i) w) j = column w j := by
  simp only [column,flip_of_ne h.symm]

private lemma triple_mean (hs : sym a) (hz : a 0 = 0) {i j k : ZMod m}
    (hij : rkey i ≠ rkey j) (hik : rkey i ≠ rkey k) (hjk : rkey j ≠ rkey k) :
    avg (prob a) (fun w => column w i * (column w j * column w k)) =
      a i * (a j * a k) := by
  have hk : avg (prob a) (fun w => column w k) = a k := by
    simpa using column_factor hs hz k (fun _ => 1) (fun _ => rfl)
  rw [column_factor hs hz i (fun w => column w j * column w k)
    (by intro w; rw [flip_other hij,flip_other hik]),
    column_factor hs hz j (fun w => column w k) (flip_other hjk),hk]

omit [NeZero m] in
private lemma triple_abs {b : ZMod m → ℝ} (hb : ∀ x, |b x| ≤ 1) (i j k : ZMod m) :
    |b i * (b j * b k)| ≤ 1 := by
  rw [abs_mul,abs_mul]
  exact mul_le_one₀ (hb i) (by positivity) (mul_le_one₀ (hb j) (abs_nonneg _) (hb k))

private lemma row_mean (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M)
    (hp : M ≤ 1) (i : ZMod m) :
    |∑ j, (avg (prob a) (fun w => column w i * (column w (i-j) * column w j)) -
      a i * (a (i-j) * a j))| ≤ 12 := by
  by_cases hi : i = 0
  · simp [hi,column,hz]
  let B := ({0,i,-i,i+i} : Finset (ZMod m)) ∪
    (Finset.univ.filter fun j => rkey (i-j) = rkey j)
  have hb : (B.card:ℝ) ≤ 6 := by
    have ht : ({0,i,-i,i+i} : Finset (ZMod m)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    have h : B.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add ht (rkey_collision hi))
    exact_mod_cast h
  rw [← Finset.sum_subset (Finset.subset_univ B) ?_]
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (sum_bound (c := 2) ?_).trans (by linarith only [hb])
    intro j _
    apply (abs_sub _ _).trans
    have hc := abs_avg_le (admissible_prob ha hp)
      (fun w => triple_abs (column_signs w).le i (i-j) j)
    have hd := triple_abs (b := a) (fun x => (ha x).trans hp) i (i-j) j
    linarith only [hc,hd]
  · intro j _ hj
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter,
      Finset.mem_univ,true_and,not_or] at hj
    apply sub_eq_zero.mpr
    apply triple_mean hs hz _ _ hj.2
    · intro h
      rcases rkey_eq.mp h with h | h
      · exact hj.1.1 (by linear_combination h)
      · exact hj.1.2.2.2 (by linear_combination -h)
    · intro h
      rcases rkey_eq.mp h with h | h
      · exact hj.1.2.1 h.symm
      · exact hj.1.2.2.1 (by linear_combination h)

theorem cubic_mean (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M) (hp : M ≤ 1)
    (_hm : (m:ℝ) * M^2 ≤ Real.sqrt m) :
    |avg (prob a) (fun w => cubic (column w)) - cubic a| ≤ 100 * (m:ℝ) := by
  simp only [cubic,dotProduct,cv_apply,Finset.mul_sum,avg_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_bound (fun i _ => row_mean hs hz ha hp i)).trans ?_)
  rw [Finset.card_univ,ZMod.card]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

private lemma corr_second (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M)
    (hp : M ≤ 1) (hm : (m:ℝ) * M^2 ≤ Real.sqrt m) (n : ℕ) (i : ZMod m) :
    avg (prob a) (fun w => (((mask m n).val w ⋆ᵣ (mask m n).val w) i)^2) ≤
      300 * (m:ℝ) + if i = 0 then (m:ℝ)^2 else 0 := by
  let B := mask m n
  let f (w : Coins (ZMod m)) := (B.val w ⋆ᵣ B.val w) i
  have h := admissible_prob ha hp
  by_cases hi : i = 0
  · rw [if_pos hi]
    refine le_trans (b := (m:ℝ)^2) ?_ (le_add_of_nonneg_left (by positivity))
    conv_rhs => rw [← avg_const (prob a) ((m:ℝ)^2)]
    apply avg_mono h
    intro w
    have h₁ : mass (B.val w) ≤ m := by
      simpa only [mass,Finset.card_univ,ZMod.card,mul_one] using
        sum_bound (T := Finset.univ) (c := 1) (fun j _ => B.small w j)
    exact sq_le_sq.mpr ((cv_abs_mass (B.small w) (B.val w) i).trans
      (by rw [one_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact h₁))
  rw [if_neg hi,add_zero]
  have h₁ : avg (prob a) (fun w => (f w - avg (prob a) f)^2) ≤ (m:ℝ)*16^2 := by
    refine (variance h f).trans ?_
    refine (sum_bound (c := 16^2) ?_).trans (by rw [Finset.card_univ,ZMod.card])
    intro j _
    conv_rhs => rw [← avg_const (prob a) (16^2)]
    exact avg_mono h fun w => sq_le_sq.mpr ((B.turn_corr w j i).trans (by norm_num))
  have h₂ : (avg (prob a) f)^2 ≤ 9 * (m:ℝ) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (corr_mean hs hz ha hp hm n hi) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at ht
    exact ht.trans_eq (by norm_num)
  have hv : avg (prob a) (fun w => (f w - avg (prob a) f)^2) =
      avg (prob a) (fun w => (f w)^2) - (avg (prob a) f)^2 := by
    simp only [sub_sq,avg_add,avg_sub,avg_mul_right,avg_mul,avg_const]
    ring
  change avg (prob a) (fun w => (f w)^2) ≤ _
  linarith only [h₁,h₂,hv,Nat.cast_nonneg (α := ℝ) m]

lemma fourth_mean (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M) (hp : M ≤ 1)
    (hm : (m:ℝ) * M^2 ≤ Real.sqrt m) (n : ℕ) :
    avg (prob a) (fun w => len ((mask m n).val w ⋆ᵣ (mask m n).val w)^2) ≤
      301 * (m:ℝ)^2 := by
  simp only [len_sq,avg_sum]
  refine (Finset.sum_le_sum (fun i _ => corr_second hs hz ha hp hm n i)).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  exact le_of_eq (by ring)

theorem cubic_variance (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M) (hp : M ≤ 1)
    (hm : (m:ℝ) * M^2 ≤ Real.sqrt m) :
    avg (prob a) (fun w => (cubic (column w) - avg (prob a) (fun v => cubic (column v)))^2) ≤
      10^8 * (m:ℝ)^2 := by
  let B := mask m 0
  have h := admissible_prob ha hp
  have he := variance h (fun w => cubic (B.val w))
  rw [← avg_sum] at he
  have hv : avg (prob a) (fun w => (cubic (B.val w) - avg (prob a) (fun v => cubic (B.val v)))^2) ≤
      avg (prob a) (fun w => 16 * (18 * len (B.val w ⋆ᵣ B.val w)^2 + m * (1152:ℝ))) := by
    refine he.trans (avg_mono h (fun w => ?_))
    refine (Finset.sum_le_sum (fun i _ => B.cubic_flip w i)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,ZMod.card,len_sq]
  have hf := fourth_mean hs hz ha hp hm 0
  simp only [B,avg_mul,avg_add,avg_const,mask_zero] at hv hf
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  linarith only [hv,hf,le_self_pow₀ hm₁ (by norm_num : (2:ℕ) ≠ 0),sq_nonneg (m:ℝ)]

end SC.Path
