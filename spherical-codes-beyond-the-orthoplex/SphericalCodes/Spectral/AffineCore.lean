import SphericalCodes.Affine.Construction

/-! # The affine construction with a lower bound on every product -/

noncomputable section
namespace SC.Spectral.Example
open SC.Affine EndStatement Module Finset
open scoped RealInnerProductSpace

def Core (d n : ℕ) (s η : ℝ) : Prop :=
  ∃ x : Fin n → Space d, Code x s ∧ ∀ i j, -η ≤ ⟪x i,x j⟫

private theorem normalize {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d n : ℕ} {s η : ℝ} (x : I → E)
    (hd : finrank ℝ E = d) (hn : Fintype.card I = n) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hu : ∀ i, 1 ≤ ⟪x i,x i⟫)
    (hoff : ∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ s) (hmin : ∀ i j, -η ≤ ⟪x i,x j⟫) :
    Core d n s η := by
  let f := (Fintype.equivFinOfCardEq hn).symm
  let B := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let y (i : Fin n) : Space d := B.repr (x (f i))
  have hy (i j : Fin n) : ⟪y i,y j⟫ = ⟪x (f i),x (f j)⟫ := B.repr.inner_map_map _ _
  have hl (i : Fin n) : 1 ≤ ‖y i‖ := by
    have h := hu (f i)
    rw [← hy,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (y i)]
  have hp (i : Fin n) : 0 < ‖y i‖ := zero_lt_one.trans_le (hl i)
  have h1 (i j : Fin n) : 1 ≤ ‖y i‖ * ‖y j‖ := one_le_mul_of_one_le_of_one_le (hl i) (hl j)
  refine ⟨fun i => ‖y i‖⁻¹ • y i, ⟨?_,?_⟩,?_⟩
  · intro i
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [(hp i).ne']
  · intro i j hij
    rw [real_inner_smul_left,real_inner_smul_right,hy,← mul_assoc,← mul_inv,
      inv_mul_le_iff₀ (mul_pos (hp i) (hp j))]
    exact (hoff _ _ (f.injective.ne hij)).trans (le_mul_of_one_le_left hs (h1 i j))
  · intro i j
    rw [real_inner_smul_left,real_inner_smul_right,hy,← mul_assoc,← mul_inv,
      le_inv_mul_iff₀ (mul_pos (hp i) (hp j))]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right (h1 i j) hη]) (hmin _ _)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q l : ℕ}

private theorem lower_terms (e : Fin l ↪ K) (hK : Fintype.card K = q) (hq : 3 ≤ q)
    (hl : 2 ≤ l) (hlq : l ≤ q) :
    let η := 1 / √(l:ℝ)
    (∀ i j : Fin l × K, -η ≤ ⟪point i,point j⟫) ∧
    (∀ i j, -η ≤ ⟪line e i,line e j⟫) ∧
    (∀ i j, -η ≤ ⟪point i,line e j⟫) ∧ alpha q l ≤ η := by
  intro η
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ)-1 := by linarith
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hs : 0 < √(l:ℝ) := by positivity
  have h : 1 / ((q:ℝ)-1) ≤ η := by
    refine one_div_le_one_div_of_le hs (Real.sqrt_le_iff.mpr ⟨hq0.le,?_⟩)
    nlinarith [show (l:ℝ) ≤ q by exact_mod_cast hlq]
  refine ⟨?_,?_,?_,one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le (by linarith))⟩
  · intro i j
    refine (neg_le_neg h).trans ?_
    rw [point_inner hK hq,← neg_div]
    apply div_le_div_of_nonneg_right _ hq0.le
    split_ifs <;> linarith
  · intro i j
    refine (neg_le_neg h).trans ?_
    rw [line_inner e hK hq,← neg_div,div_le_div_iff₀ hq0 (by positivity)]
    linarith only [show 0 ≤ (agreements e i j:ℝ)*q*((q:ℝ)-1) by positivity]
  · intro i j
    rw [point_line e hK hq]
    unfold η
    split <;> field_simp <;> linarith

private theorem affine_core (e : Fin l ↪ K) (hK : Fintype.card K = q) (hq : 3 ≤ q)
    (hl : 2 ≤ l) (hlq : l ≤ q) (hb : beta q l ≤ alpha q l) :
    Core (l*(q-1)+1) (l*q+q^2) (adjusted q l) (2/√(l:ℝ)) := by
  obtain ⟨u,v,hu,hv,hxy⟩ := heights _ _ (alpha_pos hq hl) hb
  obtain ⟨hp,hl',hc,ha⟩ := lower_terms e hK hq hl hlq
  let E := WithLp 2 (Ambient K l × ℝ)
  let X (i : Fin l × K) : E := WithLp.toLp 2 (point i,u)
  let Y (a : K × K) : E := WithLp.toLp 2 (line e a,-v)
  have hd : finrank ℝ E = l * (q-1) + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (Ambient K l × ℝ)).finrank_eq,finrank_prod,dimension hK,finrank_self]
  have hX (i j : Fin l × K) : ⟪X i,X j⟫ = ⟪point i,point j⟫ + u^2 := by
    change ⟪point i,point j⟫ + ⟪u,u⟫ = _
    rw [Real.inner_apply,sq]
  have hY (a b : K × K) : ⟪Y a,Y b⟫ = ⟪line e a,line e b⟫ + v^2 := by
    change ⟪line e a,line e b⟫ + ⟪-v,-v⟫ = _
    rw [Real.inner_apply,neg_mul_neg,sq]
  have hXY (i : Fin l × K) (a : K × K) :
      -(2/√(l:ℝ)) ≤ ⟪X i,Y a⟫ ∧ ⟪X i,Y a⟫ ≤ u^2 := by
    change _ ≤ ⟪point i,line e a⟫ + ⟪u,-v⟫ ∧ ⟪point i,line e a⟫ + ⟪u,-v⟫ ≤ _
    rw [Real.inner_apply,show (2:ℝ) / √(l:ℝ) = 1/√(l:ℝ) + 1/√(l:ℝ) by ring]
    constructor <;> linarith only [hc i a,ha,hxy,sq_nonneg u,point_line_le e hK hq hl i a]
  rw [adjusted,← hu]
  refine normalize (Sum.elim X Y) hd ?_ (sq_nonneg _) (by positivity) ?_ ?_ ?_
  · simp [hK, sq]
  · rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr,hX,hY,point_unit hK hq,
      line_unit e hK hq hl] <;> nlinarith
  · rintro (i|i) (j|j) hij
    · rw [Sum.elim_inl,Sum.elim_inl,hX]
      linarith only [point_off hK hq i j (by simpa using hij)]
    · exact (hXY i j).2
    · rw [real_inner_comm]; exact (hXY j i).2
    · rw [Sum.elim_inr,Sum.elim_inr,hY]
      linarith only [line_off e hK hq i j (by simpa using hij),hv]
  · have hlower : -(2/√(l:ℝ)) ≤ -(1/√(l:ℝ)) :=
      neg_le_neg (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    rintro (i|i) (j|j)
    · rw [Sum.elim_inl,Sum.elim_inl,hX]
      exact (hlower.trans (hp i j)).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (hXY i j).1
    · rw [real_inner_comm]; exact (hXY j i).1
    · rw [Sum.elim_inr,Sum.elim_inr,hY]
      exact (hlower.trans (hl' i j)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem core (hq : 3 ≤ q) (hp : q.Prime) (hl : 2 ≤ l) (hlq : l ≤ q)
    (hb : beta q l ≤ alpha q l) :
    Core (l*(q-1)+1) (l*q+q^2) (adjusted q l) (2/√(l:ℝ)) := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l) (β := ZMod q)
    (by rwa [Fintype.card_fin,ZMod.card])
  exact affine_core e (ZMod.card q) hq hl hlq hb

end SC.Spectral.Example
