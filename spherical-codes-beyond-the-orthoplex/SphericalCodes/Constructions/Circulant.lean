import SphericalCodes.Constructions.ColoringBalance

/-!
# Circulants near the optimal diagonal

Divide the two fixed columns by m to obtain the matrices V and H of
Proposition 4.1. A bound of order m^(-3/2) for the scaled diagonal
translates into an error of order m^(-5/2) for the diagonal of H.
-/

noncomputable section
namespace SC.Constructions
open Matrix Filter Asymptotics

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e h : G → ℝ}

/-- The centered fixed point satisfies every hypothesis of Proposition 4.1. -/
theorem Fixed.admissible (F : Fixed R e h) (p : SignRow R e) (s : Scale G R)
    (hr : |rowError R e h| ≤ 10^44/R) :
    Reciprocal.Admissible (scaled R (col R e h)) (h 0 / R^2) := by
  refine ⟨(circulant_isSymm_iff.mpr (col_sym p F.even)).smul _,fun i => ?_,
    correction_row R (s.center_total _),fun i => ?_,fun i j hij => ?_⟩
  · simp [scaled,col_zero p]
  · rw [scaled_root s p F,scaled,Matrix.smul_apply,circulant_apply,sub_self,smul_eq_mul,
      div_eq_mul_inv,mul_comm]
  · rw [scaled_root s p F,scaled,scaled,Matrix.smul_apply,Matrix.smul_apply,
      circulant_apply,circulant_apply,smul_eq_mul,smul_eq_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),← mul_add,s.card,div_eq_mul_inv,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (F.cap p s hr _ (sub_ne_zero.mpr hij))
      (inv_nonneg.mpr (sq_nonneg R))

/-- Section 4.7, with an explicit cutoff and no logarithmic factor. -/
theorem circulant_admissible {m : ℕ} [NeZero m] (hm : 10^120 ≤ Real.sqrt m) :
    ∃ (v : ZMod m → ℝ) (a : ℝ), Reciprocal.Admissible (circulant v) a ∧
      0 ≤ 2/(m:ℝ) - a ∧ 2/(m:ℝ) - a ≤ 10^46 / (m:ℝ)^((5:ℝ)/2) := by
  let R := Real.sqrt m
  have hs : R^2 = (m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have s : Scale (ZMod m) R := ⟨by rw [ZMod.card,hs],hm⟩
  obtain ⟨u⟩ := sign_route s
  obtain ⟨e,h,p,F,hr⟩ := balanced_fixed s u
  have ha := F.admissible p s hr
  refine ⟨(R^2)⁻¹ • col R e h,h 0/R^2,?_,?_,?_⟩
  · rw [circulant_smul]
    exact ha
  · exact sub_nonneg.mpr (by simpa only [ZMod.card] using ha.bound)
  · have hp := s.pos
    have h5 : R^5 = (m:ℝ)^((5:ℝ)/2) := by
      unfold R
      rw [Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      norm_num
    rw [← h5,← hs,← sub_div]
    refine (div_le_div_of_nonneg_right
      (show 2 - h 0 ≤ 10^46/R^3 by linarith only [F.close p s hr]) (sq_nonneg R)).trans_eq ?_
    field_simp

/-- The diagonal asymptotic of Section 4.7, together with the stronger
estimate used in the log-free all-orders theorem. -/
theorem circulant_diagonal :
    ∃ a : ℕ → ℝ,
      (∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∃ v : ZMod m → ℝ,
        Reciprocal.Admissible (circulant v) (a m)) ∧
      (fun m : ℕ => a m - 2/(m:ℝ)) =O[atTop] (fun m => 1 / (m:ℝ)^((5:ℝ)/2)) ∧
      (fun m : ℕ => a m - 2/(m:ℝ)) =O[atTop]
        (fun m => Real.sqrt (Real.log m) / (m:ℝ)^((5:ℝ)/2)) := by
  have h (m : ℕ) : ∃ a : ℝ, 10^120 ≤ Real.sqrt m → ∀ [NeZero m],
      (∃ v : ZMod m → ℝ, Reciprocal.Admissible (circulant v) a) ∧
      0 ≤ 2/(m:ℝ) - a ∧ 2/(m:ℝ) - a ≤ 10^46 / (m:ℝ)^((5:ℝ)/2) := by
    by_cases hm : 10^120 ≤ Real.sqrt m
    · have : NeZero m := ⟨by rintro rfl; norm_num at hm⟩
      obtain ⟨v,a,hv,ha⟩ := circulant_admissible hm
      exact ⟨a,fun _ _ => ⟨⟨v,hv⟩,ha⟩⟩
    exact ⟨0,fun he => (hm he).elim⟩
  choose a ha using h
  have hM := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (10^120))
  have hb : (fun m : ℕ => a m - 2/(m:ℝ)) =O[atTop] (fun m => 1 / (m:ℝ)^((5:ℝ)/2)) := by
    refine IsBigO.of_bound (10^46) ?_
    filter_upwards [hM,eventually_gt_atTop 0] with m hm hm'
    have : NeZero m := ⟨hm'.ne'⟩
    obtain ⟨_,hl,hu⟩ := ha m hm
    rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hl,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ)^((5:ℝ)/2)),← mul_div_assoc,mul_one]
    exact hu
  refine ⟨a,?_,hb,hb.trans (IsBigO.of_bound 1 ?_)⟩
  · filter_upwards [hM] with m hm
    intro _
    exact (ha m hm).1
  · have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with m hm
    rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ)^((5:ℝ)/2)),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (Real.log m) / (m:ℝ)^((5:ℝ)/2))]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hm) (by positivity)

end SC.Constructions
