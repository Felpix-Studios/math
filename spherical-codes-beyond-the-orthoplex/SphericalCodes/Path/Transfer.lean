import SphericalCodes.Path.Correction
import SphericalCodes.Path.Fourier
import SphericalCodes.Path.Perturb

/-! # Transferring the raw estimates to a balanced path of swaps -/

noncomputable section
namespace SC.Path
open Constructions

variable {m : ℕ} [NeZero m] {e f : ZMod m → ℝ} {B U : ℝ}

private lemma endpoint_error (hs : signs e) (hf : signs f) (hb : 1 ≤ B)
    (hc : ∀ i, i ≠ 0 → |(e ⋆ᵣ e) i| ≤ B) (hd : mass (f-e) ≤ 100*B) :
    |cubic f - cubic e| ≤ 40000*B^2 := by
  have hp : 0 ≤ B := by linarith
  have hn := mass_nn (f-e)
  refine (mass_cube hf hs hc).trans ?_
  calc
    _ ≤ 3 * (100*B) * (B + 100*B) := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg B]

/-- Traverse the corrected path from the negative column to the positive
one. Every row has the same signed count and each step is a genuine swap. -/
theorem transfer (hs : signs e) (hb : 1 ≤ B) (hu : B ≤ U)
    (hc : ∀ n ≤ m, |∑ x, raw e n x| ≤ B)
    (hf : ∀ n ≤ m, ∀ i, |∑ x, weight i x * raw e n x| ≤ U)
    (ha : ∀ n ≤ m, ∀ i, i ≠ 0 → |(raw e n ⋆ᵣ raw e n) i| ≤ B) :
    ∃ (l : ℕ) (f : ℕ → ZMod m → ℝ),
      (∀ n ≤ l, signs (f n) ∧ |∑ x, f n x| ≤ 2 ∧
        (∀ v, len (f n ⋆ᵣ v) ≤ 101 * U * len v) ∧
        ∀ i, i ≠ 0 → |(f n ⋆ᵣ f n) i| ≤ 201*B) ∧
      (∀ n < l, swap (f n) (f (n+1))) ∧
      |cubic (f 0) + cubic e| ≤ 40000 * B^2 ∧
      |cubic (f l) - cubic e| ≤ 40000 * B^2 := by
  have hn : signs (-e) := by
    refine ⟨fun i => ?_,by simp [hs.2.1],fun i hi => ?_⟩
    · simp [hs.1 i]
    · simp [hs.2.2 i hi]
  have hr (n : ℕ) : raw (-e) n = -raw e n := by
    ext x
    simp only [raw,Pi.neg_apply]
    split <;> rfl
  have hc' (n : ℕ) (h : n ≤ m) : |∑ x, raw (-e) n x| ≤ B := by
    simpa only [hr,Pi.neg_apply,Finset.sum_neg_distrib,abs_neg] using hc n h
  have ha' (n : ℕ) (h : n ≤ m) (i : ZMod m) (hi : i ≠ 0) :
      |(raw (-e) n ⋆ᵣ raw (-e) n) i| ≤ B := by
    simpa only [hr,cv_apply,Pi.neg_apply,neg_mul_neg] using ha n h i hi
  obtain ⟨l,f,hgood,hstep,hstart,hend⟩ := correct hn hb hc'
  refine ⟨l,f,?_,hstep,?_,?_⟩
  · intro n h
    obtain ⟨hfn,hcount,t,ht,hd⟩ := hgood n h
    refine ⟨hfn,hcount,?_,?_⟩
    · apply fourier_bound hfn.1 (by linarith)
      intro i
      have hraw : |∑ x, weight i x * raw (-e) t x| ≤ U := by
        simpa only [hr,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,abs_neg] using hf t ht i
      have hh := (mass_fourier (weight i) (weight_small i) (f n) (raw (-e) t)).trans hd
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hraw,abs_le.mp hh,hu]
    · intro i hi
      have hh := mass_corr hfn (hn.raw t) i
      rw [abs_le]
      constructor <;> linarith only [hd,abs_le.mp hh,abs_le.mp (ha' t ht i hi)]
  · have h := ha' 0 (Nat.zero_le _)
    rw [raw_zero hn.2.1] at h
    simpa only [cubic_neg,sub_neg_eq_add] using
      endpoint_error hn (hgood 0 (Nat.zero_le _)).1 hb h hstart
  · have h := ha 0 (Nat.zero_le _)
    rw [raw_zero hs.2.1] at h
    rw [neg_neg] at hend
    exact endpoint_error hs (hgood l le_rfl).1 hb h hend

end SC.Path
