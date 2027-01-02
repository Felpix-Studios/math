import SphericalCodes.Spectral.Cube

/-! # Operator norms and the exact spectral partition of the shift -/

noncomputable section
namespace SC.Spectral
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q G : Matrix ι ι ℝ}
  {s : ℝ} {d k : ℕ}

theorem opNorm_eigenvalues (hQ : Q.IsHermitian) : ‖Q‖ = ‖hQ.eigenvalues‖ := by
  have h := congrArg (fun A : Matrix ι ι ℝ => ‖A‖) hQ.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal] at h
  exact h

theorem rayleigh_le (hQ : Q.IsHermitian) {C : ℝ} (hb : ∀ i, hQ.eigenvalues i ≤ C)
    (x : ι → ℝ) : x ⬝ᵥ (Q *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  let y := x ᵥ* basisMat hQ
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := by
    unfold y
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, basis_right, one_mulVec]
  rw [← hy, diag_basis hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  change y ⬝ᵥ (diagonal hQ.eigenvalues *ᵥ y) ≤ C * (y ⬝ᵥ y)
  simp only [dotProduct, mulVec_diagonal, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm (y i)]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _)

theorem opNorm_top (hQ : Q.IsHermitian) (hnn : ∀ i j, 0 ≤ Q i j) (j : ι)
    (hj : ∀ i, hQ.eigenvalues i ≤ hQ.eigenvalues j) : ‖Q‖ = hQ.eigenvalues j := by
  have hb := ev_abs_bound hQ (hQ.eigenvalues j) fun x => by
    refine (abs_dot_mulVec_le Q hnn x).trans ?_
    simpa only [dotProduct, ← sq, sq_abs] using rayleigh_le hQ hj (fun i => |x i|)
  rw [opNorm_eigenvalues hQ]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hb j))).mpr ?_) ?_
  · simpa only [Real.norm_eq_abs] using hb
  · refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hQ.eigenvalues j

theorem shift_opNorm (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) :
    ‖shift s G‖ ≤ 1 + Fintype.card ι * (s / (1 - s)) := by
  have : 0 < 1 - s := sub_pos.mpr hs'
  rw [opNorm_eigenvalues (shift_h s G hpos), pi_norm_le_iff_of_nonneg (by positivity)]
  simpa only [Real.norm_eq_abs] using shift_abs_bound hs hs' hpos hdiag hceil

theorem gram_opNorm (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) :
    ‖G‖ ≤ 2 * (1 - s) * (1 + Fintype.card ι * (s / (1 - s))) := by
  have : 0 < 1 - s := sub_pos.mpr hs'
  rw [opNorm_eigenvalues hpos.isHermitian, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  apply ev_abs_bound
  intro x
  rw [abs_of_nonneg (show 0 ≤ x ⬝ᵥ (G *ᵥ x) by simpa using hpos.dotProduct_mulVec_nonneg x)]
  exact gram_le_dot hs hs' hpos hdiag hceil x

private theorem cube_partition (hQ : Q.IsHermitian) (hz : Q.trace = 0)
    (hn : Fintype.card ι = 2 * d + k) (j : ι) (B : Finset ι) (hb : B ⊆ univ.erase j)
    (hc : B.card = d) (ho : ∀ i ∈ univ.erase j \ B, hQ.eigenvalues i = 1) :
    (∑ i ∈ B, (1 + hQ.eigenvalues i)^2 * (2 - hQ.eigenvalues i)) +
      (Q ^ 3).trace + 2 * k = (hQ.eigenvalues j - 1)^2 * (hQ.eigenvalues j + 2) := by
  let f (i : ι) := (1 + hQ.eigenvalues i)^2 * (2 - hQ.eigenvalues i)
  have hsum : (∑ i, f i) = 2 * (Fintype.card ι : ℝ) - (Q ^ 3).trace := by
    have hzero := (trace_eig hQ).symm.trans hz
    simp only [f, show ∀ t : ℝ, (1+t)^2 * (2-t) = 2 + 3*t - t^3 by intro t; ring,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, hzero, sum_const, nsmul_eq_mul, card_univ,
      trace_pow hQ]
    ring
  have hsize : #(univ.erase j \ B) + d + 1 = Fintype.card ι := by
    have h := card_le_card hb
    rw [card_sdiff_of_subset hb, ← hc, Nat.sub_add_cancel h, card_erase_add_one (mem_univ j),
      card_univ]
  have hsize' : (#(univ.erase j \ B) : ℝ) + d + 1 = Fintype.card ι := by
    exact_mod_cast hsize
  have hrest : (∑ i ∈ univ.erase j \ B, f i) = #(univ.erase j \ B) * (4 : ℝ) := by
    rw [sum_congr rfl (show ∀ i ∈ univ.erase j \ B, f i = 4 from
      fun i hi => by unfold f; rw [ho i hi]; norm_num), sum_const, nsmul_eq_mul]
  have hnr : (Fintype.card ι : ℝ) = 2 * d + k := by exact_mod_cast hn
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_sdiff hb, hrest] at hsum
  unfold f at hsum
  linarith only [hsum, hsize', hnr]

/-- The top index, the bottom `d` indices and the remaining copies of one
give the exact cubic identity, including any repeated ones in the bottom. -/
theorem shift_spectrum (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k) (hk : 0 < k) :
    let e := (shift_h s G hpos).eigenvalues
    ∃ (j : ι) (B : Finset ι), j ∉ B ∧ B.card = d ∧ #(univ.erase j \ B) = d+k-1 ∧
      1 < e j ∧ ‖shift s G‖ = e j ∧ e j ≤ 1 + Fintype.card ι * (s / (1 - s)) ∧
      (∀ i ∈ B, e i ≤ 1) ∧ (∀ i ∈ univ.erase j \ B, e i = 1) ∧
      (Fintype.card ι : ℝ) ≤ ((shift s G)^2).trace ∧
      (∑ i ∈ B, (1 + e i)^2 * (2 - e i)) + ((shift s G)^3).trace + 2*k =
        (e j - 1)^2 * (e j + 2) ∧
      (e j - 1)^2 * (e j + 2) ≤
        (Fintype.card ι * (s / (1 - s)))^2 * (Fintype.card ι * (s / (1 - s)) + 3) := by
  intro e
  have hd := (shift_num_below hs hs' hpos).trans hrank
  have hz := trace_shift hdiag hs'
  have hnn := shift_nonneg hs' hdiag hceil
  obtain ⟨j, hj, hrest, -⟩ := cube_top (shift_h s G hpos) hz hn hd (shift_num_above hs' hpos) hk hnn
  have hsml : ({i | e i < 1} : Finset ι) ⊆ univ.erase j := by
    intro i hi
    have h : e i < 1 := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨fun he => by subst i; exact hj.not_ge h.le, mem_univ _⟩
  have hsize : #(univ.erase j) = 2*d+k-1 := by rw [card_erase_of_mem (mem_univ j), card_univ, hn]
  obtain ⟨B, hsub, hb, hc⟩ := exists_subsuperset_card_eq hsml hd (by omega)
  have hg (i : ι) (hi : i ∈ univ.erase j \ B) : e i = 1 := by
    obtain ⟨hi,hb'⟩ := mem_sdiff.mp hi
    exact (hrest i (mem_erase.mp hi).1).antisymm (le_of_not_gt fun h =>
      hb' (hsub (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have ht : e j ≤ 1 + Fintype.card ι * (s / (1 - s)) :=
    (abs_le.mp (shift_abs_bound hs hs' hpos hdiag hceil j)).2
  refine ⟨j, B, fun h => notMem_erase j _ (hb h), hc, ?_, hj, ?_, ht,
    fun i hi => hrest i (mem_erase.mp (hb hi)).1, hg, ?_,
    cube_partition (shift_h s G hpos) hz hn j B hb hc hg, ?_⟩
  · rw [card_sdiff_of_subset hb]
    omega
  · apply opNorm_top (shift_h s G hpos) hnn j
    intro i
    rcases eq_or_ne i j with rfl | hi
    · exact le_rfl
    exact (hrest i hi).trans hj.le
  · rw [sq]
    have ht' := second_moment (shift_h s G hpos) hz hn hd j hj.le
    linarith only [ht', Nat.cast_nonneg (α := ℝ) k,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ 1 + e j by linarith) 2]
  · have h1 : 1 ≤ 1 + Fintype.card ι * (s / (1 - s)) := hj.le.trans ht
    have h := upperCube_le h1 ht
    rw [upperCube, if_pos hj] at h
    linarith only [h]

end SC.Spectral
