import SphericalCodes.Growth.Lower

/-! # Pairing along sequences of growing dimensions -/

noncomputable section
namespace SC.Growth
open EndStatement Filter Asymptotics Real Finset
open scoped Topology

variable {d k : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ i, Fin (2*d i+k i) → Space (d i)}

def largeScale (d : ℕ) := (d:ℝ)^((3:ℝ)/4)

def exceptions {d n : ℕ} (x : Fin n → Space d) (δ : ℝ) :=
  #{i | δ < SC.defect x i}

lemma exceptions_eq {d n m b : ℕ} {x : Fin n → Space d} {δ : ℝ}
    (P : Pairing x δ m b) : exceptions x δ = b := by
  let f (j : Fin b) : Fin n := P.e (.inr j)
  have he : ({i | δ < SC.defect x i} : Finset (Fin n)) = univ.image f := by
    apply Finset.ext
    intro i
    obtain ⟨(j|j)|j,rfl⟩ := P.e.surjective i
    · simp [f,P.left_min,not_lt.mpr (P.close j)]
    · simp [f,P.right_min,not_lt.mpr (P.close j)]
    · simp [f,P.far]
  rw [exceptions,he,card_image_of_injective _ (show Function.Injective f from P.e.injective.comp Sum.inr_injective),
    card_univ,Fintype.card_fin]

lemma exceptions_le {d n : ℕ} {x : Fin n → Space d} {δ s : ℝ} (h : Code x s) :
    exceptions x δ * δ ≤ total x := by
  let S : Finset (Fin n) := {i | δ < SC.defect x i}
  calc
    _ = ∑ _i ∈ S, δ := by simp [exceptions,S]
    _ ≤ ∑ i ∈ S, SC.defect x i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ total x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => SC.defect_nonneg h _

/-- Sequence conclusions of Theorem 8.1. The count at any fixed positive
cutoff is little-o of the scale, strengthening the big-O in Proposition 8.4. -/
structure Paired (d k : ℕ → ℕ) (s : ℕ → ℝ)
    (x : ∀ i, Fin (2*d i+k i) → Space (d i)) : Prop where
  labels : (fun i => ((2*d i+k i:ℕ):ℝ)) ~[atTop] (fun i => 2*(d i:ℝ))
  defect : (fun i => total (x i)) =o[atTop] (fun i => largeScale (d i))
  excess : (fun i => (k i:ℝ)) =O[atTop] (fun i => largeScale (d i))
  ceiling : ∀ᶠ i in atTop, s i * largeScale (d i) ≤ 1
  few : ∀ δ : ℝ, 0 < δ →
    (fun i => (exceptions (x i) δ:ℝ)) =o[atTop] (fun i => largeScale (d i))

private lemma pairing_of_below (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ Code (x i) (s i))
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1)
    (hp : ∀ᶠ i in atTop, ∃ B, Below (2*d i+k i) (k i) (s i) B γ) :
    Paired d k s x := by
  have h1 (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop,
      s i * largeScale (d i) ≤ 1 ∧ k i ≤ 2*largeScale (d i) ∧
        total (x i) ≤ ε*largeScale (d i) := by
    obtain ⟨T,hT⟩ := pairing γ ε hg hg' he
    filter_upwards [h,hp,(scale_top.comp hd).eventually (eventually_ge_atTop T)]
      with i hi hpi ht
    obtain ⟨B,hB⟩ := hpi
    obtain ⟨w,hk,htot⟩ := hT hi.2.2.2 hi.2.1 hi.2.2.1 hi.1 rfl (scale_eight _) ht hB
    simp only [largeScale,← scale_six]
    exact ⟨w.small,hk,htot⟩
  have h2 := h1 1 zero_lt_one
  have htot : (fun i => total (x i)) =o[atTop] (fun i => largeScale (d i)) := by
    apply isLittleO_iff.mpr
    intro ε he
    filter_upwards [h,h1 ε he] with i hi hi'
    rw [Real.norm_eq_abs,abs_of_nonneg (total_nn hi.2.2.2),Real.norm_eq_abs,
      abs_of_nonneg (by unfold largeScale; positivity)]
    exact hi'.2.2
  refine ⟨?_,htot,?_,h2.mono fun _ hi => hi.1,?_⟩
  · apply isLittleO_iff.mpr
    intro ε he
    have ht : Tendsto (fun i => scale (d i)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (scale_top.comp hd)
    filter_upwards [h2,ht.eventually (eventually_ge_atTop (1/ε))] with i hi hε
    simp only [Pi.sub_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_sub_cancel_left,
      Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ 2*(d i:ℝ))]
    apply hi.2.1.trans
    rw [largeScale,← scale_six,← scale_eight (d i)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hε)
      (by positivity : 0 ≤ scale (d i)^6)]
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [h2] with i hi
    rw [Real.norm_eq_abs,Nat.abs_cast,Real.norm_eq_abs,abs_of_nonneg (by unfold largeScale; positivity)]
    exact hi.2.1
  · intro δ hδ
    apply isLittleO_iff.mpr
    intro ε he
    filter_upwards [h,h1 (ε*δ) (by positivity)] with i hi hε
    rw [Real.norm_eq_abs,Nat.abs_cast,Real.norm_eq_abs,abs_of_nonneg (by unfold largeScale; positivity)]
    apply le_of_mul_le_mul_right _ hδ
    linarith only [exceptions_le (δ:=δ) hi.2.2.2,hε.2.2]

/-- An eventual strict uniform margin is the limsup hypothesis,
including when the sequence is considered in the extended reals. -/
theorem pairing_limit (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ Code (x i) (s i))
    {γ : ℝ} (hg : 0 < γ)
    (hp : ∀ᶠ i in atTop, psi (2*d i+k i) (k i) (s i) ≤ 1-γ) :
    Paired d k s x := by
  refine pairing_of_below hd h (show 0 < min γ 1 by positivity) (min_le_right _ _) ?_
  filter_upwards [h,hp] with i hi hpi
  exact below_of_psi hi.2.2.2 hi.2.1 hi.2.2.1 rfl (by have := hi.1; omega)
    (hpi.trans (sub_le_sub_left (min_le_left _ _) _))

/-- The special case below any fixed multiple smaller than one half. -/
theorem pairing_half (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ Code (x i) (s i))
    (hn : (fun i => ((2*d i+k i:ℕ):ℝ)) ~[atTop] (fun i => 2*(d i:ℝ)))
    {α : ℝ} (ha : α < 1/2) (hs : ∀ᶠ i in atTop, s i * largeScale (d i) ≤ α) :
    Paired d k s x := by
  have ht := scale_top.comp hd
  have ht2 : Tendsto (fun i => scale (d i)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have ht6 : Tendsto (fun i => scale (d i)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp ht
  have hd' := hd.eventually (eventually_gt_atTop 0)
  have hs' : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero' (h.mono fun _ hi => hi.2.1.le) ?_ (ht6.const_div_atTop α)
    filter_upwards [hs,hd'] with i hi hi'
    rw [le_div_iff₀ (by have := scale_pos hi'; positivity),scale_six]; exact hi
  have hr := (isEquivalent_iff_tendsto_one
    (hd'.mono fun i hi => by positivity : ∀ᶠ i in atTop, 2*(d i:ℝ) ≠ 0)).mp hn
  let t := max 0 (2*α)
  obtain ⟨β,hβ,hβ'⟩ := exists_between (show t < 1 by unfold t; exact max_lt zero_lt_one (by linarith))
  have hb : 0 < β := (le_max_left _ _).trans_lt hβ
  have hb4 : β^4 < 1 := pow_lt_one₀ hb.le hβ' (by decide)
  have hu := (ht2.const_div_atTop 1).add
    ((hr.mul_const (2*α)).div (hs'.const_sub 1) (by norm_num))
  rw [one_mul,sub_zero,div_one,zero_add] at hu
  refine pairing_of_below hd h (sub_pos.mpr hb4) (sub_le_self _ (by positivity)) ?_
  filter_upwards [hu.eventually_lt_const ((le_max_right _ _).trans_lt hβ),hd',h,hs]
    with i hi hd0 hh hα
  let n := 2*d i+k i
  let T := scale (d i)
  let L := 1+(n:ℝ)*(s i/(1-s i))
  have ht' : 0 < T := scale_pos hd0
  have hs1 := sub_pos.mpr hh.2.2.1
  have hpos : 0 ≤ L := by have := hh.2.1; unfold L; positivity
  change 1/T^2 + ((n:ℝ)/(2*d i))*(2*α)/(1-s i) < β at hi
  have hsc : s i*T^6 ≤ α := by rw [show T^6 = largeScale (d i) from scale_six _]; exact hα
  have hL : L ≤ β*T^2 := by
    rw [← div_le_iff₀ (by positivity : 0 < T^2)]
    refine le_trans ?_ hi.le
    have hT : T^8 = d i := scale_eight _
    calc
      L/T^2 = 1/T^2 + ((n:ℝ)/(2*d i))*(2*(s i*T^6))/(1-s i) := by
        unfold L
        rw [← hT]
        field_simp
      _ ≤ _ := by gcongr
  refine ⟨L,hpos,sub_le_self _ (by positivity),?_⟩
  have hN : 2*T^8 ≤ (n:ℝ) := by
    rw [show T^8 = (d i:ℝ) from scale_eight _]
    exact_mod_cast Nat.le_add_right (2*d i) (k i)
  change L^4 + L^4 ≤ (1-(1-β^4))*n
  linarith only [pow_le_pow_left₀ hpos hL 4,
    mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ β^4)]

/-- Last assertion of Corollary 10.3. Eventual inequalities also cover
the case of a divergent normalized optimum. -/
theorem large_excess (k : ℕ → ℕ)
    (hk : Tendsto (fun d => (k d:ℝ)/√(d:ℝ)) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 1/2-ε ≤ (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d) := by
  filter_upwards [lower_uniform ε he,hk.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with d hu h hd
  have hp := scale_pos hd
  have ht : scale d ^ 4 = √(d:ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ scale d ^ 4),← pow_mul,scale_eight]
  have hk' := (one_le_div (by positivity : 0 < √(d:ℝ))).mp h
  have hkd : 0 < k d := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < √(d:ℝ)) hk')
  have he' : (k d:ℝ) ≤ 2*(↑((k d+1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show k d ≤ 2*((k d+1)/2) by omega)
  have hh : scale d ^ 2/2 ≤ √(↑((k d+1)/2 : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← ht] at hk'
    linarith only [hk',he',show 0 ≤ scale d ^ 4 by positivity]
  have hmin : 1/(2*scale d ^ 6) ≤ √(↑((k d+1)/2 : ℕ) : ℝ)/d := by
    rw [← scale_eight d]
    calc
      _ = (scale d ^ 2/2)/scale d ^ 8 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hh (by positivity)
  rw [← scale_six]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu _ hkd) (by positivity : 0 ≤ scale d^6))
  rw [← scale_six,min_eq_right hmin]
  field_simp
  linarith

end SC.Growth
