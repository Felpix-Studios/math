import SphericalCodes.Rigidity.RemovePair
import SphericalCodes.Rigidity.Classification
import SphericalCodes.Rigidity.Stability

/-! # Rigidity, the sharp lower bound and stability with two extra points -/
noncomputable section
namespace SC.Rigidity
open Finset EndStatement
open scoped InnerProductSpace
variable {d : ℕ}

abbrev Labels (d : ℕ) := (Idx d ⊕ Idx d) ≃ Fin (2*d+2)

/-- Proposition 3.4, including slightly larger ceilings. -/
theorem perfectMatching (hd : 1000000 ≤ d) (σ : ℝ) (hσ : 0 < σ)
    (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001)
    (x : Fin (2*d+2) → Space d) (h : Code x σ) :
    ∃ e : Labels d,
      (∀ i, 1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ < 512 * σ) ∧
      (∑ i, (1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ)) ≤ 38 := by
  obtain ⟨P,hsum,hc⟩ := initial hd hσ hds h
  let e : Labels d := (Equiv.sumEmpty _ (Fin 0)).symm.trans P.e
  have hP : Code (Sum.elim P.X P.Y) σ := by
    have he : Sum.elim P.X P.Y = x ∘ e := by
      funext i; cases i <;> rfl
    rw [he]
    exact code_comp h e.injective
  have hsmall := small_ceiling hd hσ hds
  have hp := all_close P.X P.Y σ hσ (circle_ceiling hσ hds hsmall (by omega))
    hsmall hP P.xy hsum
  refine ⟨e,hp,?_⟩
  have hq (i : Idx d) :
      1.94 * (1 + ⟪P.X i,P.Y i⟫_ℝ) ≤ charge σ (1 + ⟪P.X i,P.Y i⟫_ℝ) := by
    have hn : 0 ≤ 1 + ⟪P.X i,P.Y i⟫_ℝ := by
      have ha : |⟪P.X i,P.Y i⟫_ℝ| ≤ 1 := code_abs hP (.inl i) (.inr i)
      linarith [(abs_le.mp ha).1]
    have hu : (1 + ⟪P.X i,P.Y i⟫_ℝ) / (1 + σ) ≤ 0.06 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hp i]
    unfold charge
    rw [mul_comm 1.94]
    exact mul_le_mul_of_nonneg_left (by linarith) hn
  have hh := (sum_le_sum (s := univ) fun i _ => hq i).trans hc
  rw [← mul_sum] at hh
  change (∑ i, (1 + ⟪P.X i,P.Y i⟫_ℝ)) ≤ 38
  linarith only [hh]

def perm (f : Idx d → Bool) : Equiv.Perm (Idx d ⊕ Idx d) :=
  let g : Idx d ⊕ Idx d → Idx d ⊕ Idx d :=
    Sum.elim (fun i => if f i then .inr i else .inl i)
      (fun i => if f i then .inl i else .inr i)
  have h : Function.Involutive g := by
    rintro (i|i) <;> cases hf : f i <;> simp [g,hf]
  ⟨g,g,h,h⟩

lemma oriented (x : Fin (2*d+2) → Space d) (e : Labels d) (f : Idx d → Bool) :
    (fun i => x (((perm f).trans e) (.inl i))) =
      (fun i => if f i then x (e (.inr i)) else x (e (.inl i))) ∧
    (fun i => x (((perm f).trans e) (.inr i))) =
      (fun i => if f i then x (e (.inl i)) else x (e (.inr i))) := by
  constructor <;> funext i <;> cases hf : f i <;> simp [perm,hf]

/-- Necessity in Theorem 3.1 with a permutation of the original labels. -/
theorem necessity (hd : 10^6 ≤ d) (x : Fin (2*d+2) → Space d)
    (h : Code x (1 / ((d:ℝ)+2))) :
    ∃ (e : Labels d) (C D : Matrix (Idx d) (Idx d) ℝ),
      StochasticPair C D ∧
      EqualityGram (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) C D := by
  have hds : ((d:ℝ)+2) * (1/((d:ℝ)+2)) ≤ 1.00000000001 := by
    rw [mul_one_div_cancel (by positivity)]
    norm_num
  obtain ⟨e,hp,hs⟩ := perfectMatching hd _ (by positivity) hds x h
  obtain ⟨f,C,D,hCD,hg⟩ := classify (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) hd
    (fun _ => h.1 _) (fun _ => h.1 _)
    (fun _ _ hij => h.2 _ _ (e.injective.ne (Sum.inl_injective.ne hij)))
    (fun _ _ hij => h.2 _ _ (e.injective.ne (Sum.inr_injective.ne hij)))
    (fun _ _ _ => h.2 _ _ (e.injective.ne (by simp))) (fun i => (hp i).le) hs
  refine ⟨(perm f).trans e,C,D,hCD,?_⟩
  rw [(oriented x e f).1,(oriented x e f).2]
  exact hg

/-- The lower bound in Theorem 1.1. -/
theorem twoExtraLower : TwoExtraLower := by
  intro d hd
  obtain ⟨x,hx⟩ := feasible_rho (show 0 < d by omega) (show 2 ≤ 2*d+2 by omega)
  by_contra! h
  obtain ⟨e,C,D,_,hg⟩ := necessity hd x (code_mono hx h.le)
  let i : Idx d := ⟨0, by omega⟩
  let j : Idx d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hc := hg.2.2 i j
  rw [if_neg hij,sub_zero,card] at hc
  have hm : 0 < m d := lt_of_lt_of_le zero_lt_one (m_ge d)
  have hm' : (m d / (m d + 1)) * (1 / m d) = 1/((d:ℝ)+2) := by
    rw [show (d:ℝ)+2 = m d + 1 by unfold m; ring]
    field_simp
  rw [hm'] at hc
  have hu := hx.2 (e (.inl i)) (e (.inr j)) (e.injective.ne (by simp))
  exact h.not_ge (hc.symm.trans_le hu)

/-- Common orientation and estimates for stability and the reciprocal approximation. -/
theorem stablePair (hd : 10^15 ≤ d) (τ : ℝ) (ht : 0 ≤ τ)
    (hmt : τ ≤ 1 / 10^15 / ((d:ℝ)+1))
    (x : Fin (2*d+2) → Space d) (h : Code x (1 / ((d:ℝ)+2) + τ)) :
    ∃ (e : Labels d) (p : Pair d),
      p.X = (fun i => x (e (.inl i))) ∧ p.Y = (fun i => x (e (.inr i))) ∧
      p.τ = τ ∧ m d * p.r ≤ 4 ∧ p.B ≤ 101 := by
  have hτ := (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hmt
  have hτ' : ((d:ℝ)+2)*τ ≤ 2/10^15 := by linarith only [hτ,mul_nonneg (Nat.cast_nonneg d) ht]
  have hs : ((d:ℝ)+2) * (1/((d:ℝ)+2)) = 1 := mul_one_div_cancel (by positivity)
  have hds : ((d:ℝ)+2) * (1/((d:ℝ)+2)+τ) ≤ 1.00000000001 := by
    linarith only [hs,hτ']
  obtain ⟨e,hp,hsum⟩ := perfectMatching (by omega) _ (by positivity) hds x h
  have hp' (i : Idx d) :
      1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ ≤ 2048 * (1/((d:ℝ)+2)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+2 by positivity)
    linarith only [hs,hτ',mul_le_mul_of_nonneg_left (hp i).le (show 0 ≤ (d:ℝ)+2 by positivity)]
  have hd' : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hr : 4 * s d ≤ 0.000001 := by
    rw [s, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨f,p,hpx,hpy,hpt,hpr,he⟩ :=
    matched (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) τ (4 * s d) ht
      (by unfold m; linarith only [hτ]) (by linarith [s_pos d]) hr
      (fun _ => h.1 _) (fun _ => h.1 _)
      (fun _ _ hij => h.2 _ _ (e.injective.ne (Sum.inl_injective.ne hij)))
      (fun _ _ hij => h.2 _ _ (e.injective.ne (Sum.inr_injective.ne hij)))
      (fun _ _ _ => h.2 _ _ (e.injective.ne (by simp)))
      (fun i => by unfold s; linarith only [hp' i])
  refine ⟨(perm f).trans e,p,hpx.trans (oriented x e f).1.symm,
    hpy.trans (oriented x e f).2.symm,hpt,?_,?_⟩
  · rw [hpr,mul_left_comm,ms,w]
    linarith [s_pos d]
  · linarith only [p.B_upper he, hsum]

/-- Explicit finite form of Proposition 3.6 on stability. -/
theorem stableMatching (hd : 10^15 ≤ d) (τ : ℝ) (ht : 0 ≤ τ)
    (hmt : τ ≤ 1 / 10^15 / ((d:ℝ)+1))
    (x : Fin (2*d+2) → Space d) (h : Code x (1 / ((d:ℝ)+2) + τ)) :
    ∃ e : Labels d,
      let m : ℝ := d + 1
      let s : ℝ := 1 / ((d:ℝ)+2)
      let Δ := fun i => (1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ) / 2 - s
      (∀ i, Δ i ≤ 2000000000 * τ) ∧
      (∑ i, |Δ i|) ≤ (1/2 + 2000000000 / m) * (m * d * τ) ∧
      (∑ i, ∑ j, |⟪x (e (.inl i)),x (e (.inr j))⟫_ℝ - s +
        (if i = j then m * s else 0)|) ≤ 2000000000 * m^2 * τ := by
  obtain ⟨e,p,hpx,hpy,hpt,hr,hB⟩ := stablePair hd τ ht hmt x h
  have hd' : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hτ := (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hmt
  have hp := p.stable (by unfold m; linarith)
    (by rw [hpt,m,mul_comm]; exact hτ) hr hB
  refine ⟨e,?_⟩
  simp only [Pair.B,Pair.Δ,Pair.e_eq,Pair.Ξ,mass,Pair.E,
    Matrix.of_apply,hpt,hpx,hpy,← ms,m,add_sub_cancel_right,s] at hp
  exact hp

end SC.Rigidity
