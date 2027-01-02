import GraphSphericity.Spectral.Top

/-! # The spectrum and its first, cubic and quartic moments -/

noncomputable section
namespace GS.Spectral
open EndStatement GS.Odd Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} {d : ℕ}

lemma param_pos (hd : 1 ≤ d) : 0 < param d := by
  unfold param
  positivity

lemma param_eq (hd : 1 ≤ d) : 2*param d*d = 1 := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  unfold param
  field_simp

private lemma radius (hP : P.IsHermitian) (hp : ∀ i j, 0 ≤ P i j)
    {t : ℝ} (hb : ∀ i, hP.eigenvalues i ≤ t) (i : ι) :
    -hP.eigenvalues i ≤ t := by
  let x := fun j => basisMat hP j i
  let a := fun j => |x j|
  have h1 : a ⬝ᵥ a = 1 := by
    simp only [dotProduct,a,← sq,sq_abs]
    simpa [x,mul_apply,sq] using congrArg (fun M : Matrix ι ι ℝ => M i i) (basis_left hP)
  have he : hP.eigenvalues i = x ⬝ᵥ (P *ᵥ x) := by
    have hh := basis_diag hP
    rw [Matrix.mul_assoc] at hh
    simpa [x,mul_apply,mulVec,dotProduct] using
      (congrArg (fun M : Matrix ι ι ℝ => M i i) hh).symm
  have ha : -(x ⬝ᵥ (P *ᵥ x)) ≤ a ⬝ᵥ (P *ᵥ a) := by
    simp only [dotProduct,mulVec,mul_sum,← sum_neg_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    exact (neg_le_abs _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hp j k)])
  rw [he]
  exact ha.trans ((rayleigh_le hP hb a).trans_eq (by rw [h1,mul_one]))

private lemma cubic_nonneg (hp : ∀ i j, 0 ≤ P i j) : 0 ≤ (P^3).trace := by
  rw [show P^3 = P*P*P by noncomm_ring,Matrix.trace]
  exact sum_nonneg fun i _ => by
    simp only [diag_apply,mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg
      (sum_nonneg fun k _ => mul_nonneg (hp _ _) (hp _ _)) (hp _ _)

/-- The bottom `d` eigenvalues are written as `-u i`. Copies of one may
occur here as well as in the middle block. -/
structure Moments (d : ℕ) (p t : ℝ) (B : Finset ι) (u : ι → ℝ) : Prop where
  card : B.card = d
  lower : 2 ≤ t
  upper : t ≤ L p
  range : ∀ i ∈ B, -1 ≤ u i ∧ u i ≤ t
  first : ∑ i ∈ B, u i = d + t
  third : ∑ i ∈ B, (u i)^3 ≤ d + t^3

/-- Choose the top index, fill out the bottom block to size `d`, and
sum over the remaining `d` copies of one. -/
theorem moments {x : ι → Space d} (hd : 1 ≤ d) (h : Code x (ceiling d))
    (hn : Fintype.card ι = 2*d+1) :
    let e := (shift_h (ceiling d) x).eigenvalues
    ∃ (j : ι) (B : Finset ι), B ⊆ univ.erase j ∧
      (∀ i ∈ univ.erase j \ B, e i = 1) ∧
      Moments d (param d) (e j) B (fun i => -e i) ∧
      quartic (param d) (shift (ceiling d) x) =
        F (param d) (e j) + ∑ i ∈ B, F (param d) (-e i) := by
  intro e
  have hs := ceiling_pos d
  have ht := ceiling_lt hd
  have hP := shift_h (ceiling d) x
  have h₀ := shift_nonneg h ht
  obtain ⟨ha,hb⟩ := counts h hs ht
  have hn' : (univ : Finset ι).Nonempty := card_pos.mp (by rw [card_univ,hn]; omega)
  obtain ⟨j,_,hmax⟩ := exists_max_image univ e hn'
  have htop (i : ι) : e i ≤ e j := hmax _ (mem_univ _)
  have hl : 2 ≤ e j := top_lower h hs ht hn htop
  have hu : e j ≤ L (param d) := by
    refine (eigenvalue_le hP (shift_upper h hs ht) j).trans_eq ?_
    rw [ratio hd,hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,L]
    linarith only [param_eq hd]
  have hj : 1 < e j := by linarith
  have ho (i : ι) (hi : i ≠ j) : e i ≤ 1 := by
    by_contra! hgt
    exact hi (card_le_one.mp ha i (mem_filter.mpr ⟨mem_univ _,hgt⟩) j
      (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have hsub : ({i | e i < 1} : Finset ι) ⊆ univ.erase j := by
    intro i hi
    have hi' : e i < 1 := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨fun hij => by subst i; exact hj.not_ge hi'.le,mem_univ _⟩
  have hsize : #(univ.erase j) = 2*d := by rw [card_erase_of_mem (mem_univ j),card_univ,hn]; omega
  obtain ⟨B,hB,hB',hc⟩ := exists_subsuperset_card_eq hsub hb (by omega)
  have hone (i : ι) (hi : i ∈ univ.erase j \ B) : e i = 1 := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact (ho i (mem_erase.mp hi).1).antisymm (le_of_not_gt fun hgt =>
      hni (hB (mem_filter.mpr ⟨mem_univ _,hgt⟩)))
  have hsum (f : ℝ → ℝ) :
      ∑ i, f (e i) = d * f 1 + (∑ i ∈ B, f (e i)) + f (e j) := by
    rw [← sum_erase_add _ _ (mem_univ j),← sum_sdiff hB',
      sum_congr rfl (fun i hi => congrArg f (hone i hi)),sum_const,nsmul_eq_mul,
      card_sdiff_of_subset hB',hsize,hc,show 2*d-d = d by omega]
  refine ⟨j,B,hB',hone,⟨hc,hl,hu,fun i hi => ⟨?_,radius hP h₀ htop i⟩,?_,?_⟩,?_⟩
  · exact neg_le_neg (ho i (mem_erase.mp (hB' hi)).1)
  · have hz : (shift (ceiling d) x).trace = 0 := by simp [Matrix.trace,shift_diag]
    have he : ∑ i, e i = 0 := by simpa [hz] using (trace_pow hP 1).symm
    have ht' := hsum id
    simp only [id_eq,he,mul_one] at ht'
    rw [sum_neg_distrib]
    linarith only [ht']
  · have h3 := cubic_nonneg h₀
    rw [trace_pow hP,hsum (fun z => z^3)] at h3
    simp only [one_pow,mul_one] at h3
    simp only [show ∀ z : ℝ, (-z)^3 = -z^3 by intro z; ring,sum_neg_distrib]
    linarith only [h3]
  · rw [trace_quartic hP,hsum (F (param d))]
    simp [F,add_comm]

end GS.Spectral
