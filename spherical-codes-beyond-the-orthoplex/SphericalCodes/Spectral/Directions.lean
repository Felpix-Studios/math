import SphericalCodes.Fixed.Repeat
import SphericalCodes.Core.Minimum

/-! # Repeating a table of opposite pairs preserves opposite pairs -/
noncomputable section
namespace SC.Spectral
open EndStatement Module SC.Fixed
open scoped RealInnerProductSpace

def Directions (d m : ℕ) (s : ℝ) : Prop :=
  ∃ u : Fin m → Space d, (∀ i, ⟪u i,u i⟫ = 1) ∧ ∀ i j, i ≠ j → |⟪u i,u j⟫| ≤ s

variable {d m n k : ℕ} {s t : ℝ}

lemma Directions.mono (h : Directions d m s) (hn : n ≤ m) (hst : s ≤ t) :
    Directions d n t := by
  obtain ⟨u,hu,hb⟩ := h
  exact ⟨u ∘ Fin.castLE hn,fun _ => hu _,fun _ _ hij =>
    (hb _ _ ((Fin.castLE_injective hn).ne hij)).trans hst⟩

lemma Directions.signed (h : Directions d m s) (hm : 2 ≤ m) :
    Feasible d (2*m) s := by
  obtain ⟨u,hu,hb⟩ := h
  have hs : 0 ≤ s := (abs_nonneg _).trans (hb ⟨0,by omega⟩ ⟨1,hm⟩ (by simp))
  let f := fun z : Fin m × Bool => sign z.2 • u z.1
  have hf : Code f s := by
    constructor
    · intro i
      simp only [f,real_inner_smul_left,real_inner_smul_right,← mul_assoc,sign_sq,hu,one_mul]
    rintro ⟨i,a⟩ ⟨j,b⟩ hij
    simp only [f,real_inner_smul_left,real_inner_smul_right]
    by_cases he : i = j
    · subst j
      rw [hu]
      cases a <;> cases b <;> simp_all [sign] <;> linarith
    have h := abs_le.mp (hb i j he)
    cases a <;> cases b <;> norm_num [sign] <;> linarith
  have he : Fintype.card (Fin m × Bool) = 2*m := by simp [mul_comm]
  exact ⟨_,code_comp hf (Fintype.equivFinOfCardEq he).symm.injective⟩

lemma Directions.rho (hd : 2 ≤ d) (h : Directions d (d+(k+1)/2) s) :
    ρ d (2*d+k) ≤ s := by
  refine (SC.rho_mono (by omega : 0 < d) (by omega : 2 ≤ 2*d+k)
    (by omega : 2*d+k ≤ 2*(d+(k+1)/2))).trans ?_
  exact rho_le (by omega) (h.signed (by omega))

private lemma normalize {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (x : Fin m → V) (hd : finrank ℝ V ≤ d)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hself : ∀ i, D ≤ ⟪x i, x i⟫) (hoff : ∀ i j, i ≠ j → |⟪x i, x j⟫| ≤ c) :
    Directions d m (c / D) := by
  let S := Space (d - finrank ℝ V)
  let P := WithLp 2 (V × S)
  have hdim : finrank ℝ P = d := by
    rw [(WithLp.linearEquiv 2 ℝ (V × S)).finrank_eq, Module.finrank_prod]
    simp [S, Space, hd]
  let f := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let z (i : Fin m) := f.repr (WithLp.toLp 2 (x i,(0:S)))
  have hiz (i j : Fin m) : ⟪z i, z j⟫ = ⟪x i, x j⟫ := by
    unfold z
    rw [f.repr.inner_map_map]
    change ⟪x i, x j⟫ + ⟪(0 : S), (0 : S)⟫ = _
    simp
  have hn (i : Fin m) : D ≤ ‖z i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hiz]
    exact hself _
  have hp (i : Fin m) : 0 < ‖z i‖ := by
    nlinarith [hn i, norm_nonneg (z i)]
  refine ⟨fun i => ‖z i‖⁻¹ • z i, ?_, ?_⟩
  · intro i
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := hp i
    field_simp
  intro i j hij
  rw [real_inner_smul_left, real_inner_smul_right, hiz, ← mul_assoc, ← mul_inv,
    inv_mul_eq_div,abs_div,abs_of_pos (mul_pos (hp i) (hp j))]
  have hprod : D ≤ ‖z i‖ * ‖z j‖ := by
    rcases le_total ‖z i‖ ‖z j‖ with h|h
    · nlinarith [hn i, mul_le_mul_of_nonneg_left h (hp i).le]
    · nlinarith [hn j, mul_le_mul_of_nonneg_right h (hp j).le]
  exact div_le_div₀ hc (hoff _ _ hij) hD hprod

/-- The table produces actual unit representatives with absolute products controlled. -/
theorem opposite {h : ℕ} {c : ℝ} (T : Table h c) (hh : 0 < h) (hc : 0 ≤ c)
    (hd : 2 * Fintype.card T.I < d) (hx : ∀ i, T.x i false = -T.x i true) :
    Directions d (d+h) (c / (d - 2 * (Fintype.card T.I : ℝ))) := by
  obtain ⟨q,hq,hs,hD⟩ := T.sizes hh d hd
  have hk : Fintype.card (Copies q) = d + h := by simpa [Copies] using hs
  have hr := blockSum_rank q hq
  have hv : finrank ℝ (T.Ambient q) ≤ d := by
    rw [(WithLp.linearEquiv 2 ℝ (T.V × (blockSum q).ker)).finrank_eq, Module.finrank_prod]
    have := T.dim
    omega
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine normalize (fun i => T.repeatPoint hq (e i) true) hv hc
    (sub_pos.mpr (by exact_mod_cast hd)) (fun i => T.repeat_self hq _ hD (e i) true) ?_
  intro i j hij
  have hn (a : Bool) : (e i,true) ≠ (e j,a) := fun h => hij (e.injective (congrArg Prod.fst h))
  have he : T.repeatPoint hq (e j) false = -T.repeatPoint hq (e j) true := by
    simp [Table.repeatPoint,hx,sign]
    rfl
  have hneg := T.repeat_offdiag hq (e i) (e j) true false (hn false)
  rw [he,inner_neg_right] at hneg
  exact abs_le.mpr ⟨neg_le.mp hneg,T.repeat_offdiag hq _ _ _ _ (hn true)⟩

end SC.Spectral
