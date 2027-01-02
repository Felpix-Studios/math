import SphericalCodes.Spectral.Directions
import SphericalCodes.Limit.Prepare
import SphericalCodes.Limit.Forward

/-! # Antipodal codes give admissible triples with vanishing center blocks -/

noncomputable section
namespace SC.Antipodal
open EndStatement Kernel Filter
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {c : ℝ}

private lemma signed {d : ℕ} {s : ℝ} (hm : 2 ≤ d+h)
    (hx : Spectral.Directions d (d+h) s) :
    ∃ x : Fin (2*d+2*h) → Space d, Code x s ∧ ∀ i, defect x i = 0 := by
  obtain ⟨u,hu,hb⟩ := hx
  have hs : 0 ≤ s := (abs_nonneg _).trans (hb ⟨0,by omega⟩ ⟨1,hm⟩ (by simp))
  have hneg (i j) : -⟪u i,u j⟫ ≤ s := by
    by_cases he : i = j
    · rw [he,hu]; linarith
    exact (neg_le_abs _).trans (hb _ _ he)
  let v := Sum.elim u (-u)
  have hv : Code v s := by
    constructor
    · rintro (i|i) <;> simp only [v,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
        inner_neg_left,inner_neg_right,neg_neg,hu]
    rintro (i|i) (j|j) hij <;> simp [v] at hij ⊢
    · exact (le_abs_self _).trans (hb _ _ hij)
    · exact hneg _ _
    · exact hneg _ _
    · exact (le_abs_self _).trans (hb _ _ hij)
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin (d+h) ⊕ Fin (d+h)) = 2*d+2*h by simp; omega)
  have hw := code_comp hv e.symm.injective
  refine ⟨_,hw,fun i => le_antisymm ((defect_le _ i (e (e.symm i).swap)).trans ?_)
    (defect_nonneg hw i)⟩
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases e.symm i with j|j <;>
    simp only [v,Sum.swap_inl,Sum.swap_inr,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      inner_neg_left,inner_neg_right,hu,add_neg_cancel,le_refl]

/-- The projected center blocks vanish for every matching of an antipodal code. -/
lemma zero_blocks {k : ℕ} (Z : Limit.Sample k) (hx : ∀ i, defect Z.x i = 0) :
    Z.A = 0 ∧ Z.K = 0 := by
  have hu (i) : Z.p.U i = 0 := by
    have h := (Z.p.center Z.code i).trans (Z.p.left_min i).symm
    rw [hx] at h
    exact norm_eq_zero.mp (by nlinarith)
  have ha : Blocks.A Z.Y = 0 := by
    ext i j
    simp [Blocks.A,Blocks.mixed,Blocks.center,hu]
  have hk : Blocks.K Z.Y = 0 := by
    ext i j
    simp [Blocks.K,Matrix.gram_apply,Blocks.center,hu]
  simp [Limit.Sample.A,Limit.Sample.K,ha,hk,lift_zero]

/-- An arbitrary matching of an antipodal code has zero centers. This survives
the projection, the common relabeling and passage to the operator limit. -/
theorem from_codes (hh : 1 ≤ h) (d : ℕ → ℕ) (s : ℕ → ℝ)
    (x : ∀ n, Fin (2*d n+2*h) → Space (d n)) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n:ℝ) * s n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, Code (x n) (s n) ∧ ∀ i, defect (x n) i = 0) :
    ∃ D, Admissible h c D 0 0 := by
  obtain ⟨X,hX,hf⟩ := Limit.prepare_sequence (show 0 < 2*h by omega) d s x hd hs
    (hx.mono fun _ h => h.1)
  have hz : ∀ᶠ n in atTop, ∀ i, defect (X n).x i = 0 := by
    filter_upwards [hf,hx] with n hn hn'
    obtain ⟨_,_,_,_,_,he⟩ := hn
    rw [he]
    exact hn'.2
  obtain ⟨φ,σ,D,A,K,hφ,hconv,hconc⟩ := Limit.limit hh (.inr rfl) hX
  let Y := Limit.subsequence X φ σ
  have ht : ∀ᶠ n in atTop, (Y n).A = 0 ∧ (Y n).K = 0 :=
    (hφ.tendsto_atTop.eventually hz).mono fun n hn => zero_blocks (Y n) hn
  have ha : A = 0 := tendsto_nhds_unique hconv.a
    (tendsto_const_nhds.congr' (ht.mono fun _ hn => hn.1.symm))
  have hk : K = 0 := tendsto_nhds_unique hconv.k
    (tendsto_const_nhds.congr' (ht.mono fun _ hn => hn.2.symm))
  exact ⟨D,by simpa only [ha,hk] using hconc.admissible⟩

/-- Every limiting cost for antipodal codes is achieved by a triple (D,0,0). -/
theorem forward (hh : 1 ≤ h) (d : ℕ → ℕ) (s : ℕ → ℝ)
    (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n:ℝ) * s n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, Spectral.Directions (d n) (d n+h) (s n)) :
    ∃ D, Admissible h c D 0 0 := by
  have he (n : ℕ) : ∃ x : Fin (2*d n+2*h) → Space (d n),
      (2 ≤ d n+h ∧ Spectral.Directions (d n) (d n+h) (s n)) →
        Code x (s n) ∧ ∀ i, defect x i = 0 := by
    by_cases hn : 2 ≤ d n+h ∧ Spectral.Directions (d n) (d n+h) (s n)
    · obtain ⟨x,ht⟩ := signed hn.1 hn.2
      exact ⟨x,fun _ => ht⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose x hcode using he
  refine from_codes hh d s x hd hs ?_
  filter_upwards [hd.eventually (eventually_ge_atTop 2),hx] with n hn hn'
  exact hcode n ⟨by omega,hn'⟩

end SC.Antipodal
