import SphericalCodes.Affine.Lines

/-!
# Balancing the two families

The additional coordinate is constant on each family. Choosing its two
values to make the three product bounds equal yields Proposition 11.1.
-/
noncomputable section
namespace SC.Affine
open EndStatement Module Finset
open scoped RealInnerProductSpace

theorem realize {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {d n : ℕ} {s : ℝ} (x : I → E)
    (hd : finrank ℝ E = d) (hn : Fintype.card I = n) (hs : 0 ≤ s)
    (hu : ∀ i, 1 ≤ ⟪x i,x i⟫)
    (hoff : ∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ s) : Feasible d n s := by
  let f := (Fintype.equivFinOfCardEq hn).symm
  let B := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let y (i : Fin n) : Space d := B.repr (x (f i))
  have hy (i j : Fin n) : ⟪y i,y j⟫ = ⟪x (f i),x (f j)⟫ := B.repr.inner_map_map _ _
  have hl (i : Fin n) : 1 ≤ ‖y i‖ := by
    have h := hu (f i)
    rw [← hy,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (y i)]
  have hp (i : Fin n) : 0 < ‖y i‖ := zero_lt_one.trans_le (hl i)
  refine ⟨fun i => ‖y i‖⁻¹ • y i,?_,?_⟩
  · intro i
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [(hp i).ne']
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hy,
      inv_mul_le_iff₀ (hp i), inv_mul_le_iff₀ (hp j)]
    exact (hoff _ _ (f.injective.ne hij)).trans
      ((le_mul_of_one_le_left hs (hl i)).trans
        (le_mul_of_one_le_left (mul_nonneg (hp i).le hs) (hl j)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q l : ℕ}
variable (e : Fin l ↪ K)

include e in
lemma plain (hK : Fintype.card K = q) (hq : 3 ≤ q) (hl : 2 ≤ l) :
    Feasible (l * (q-1)) (l*q + q^2) (max (alpha q l) (beta q l)) := by
  have h := (alpha_pos hq hl).le.trans (le_max_left (alpha q l) (beta q l))
  refine realize (Sum.elim point (line e)) (dimension hK) ?_ h ?_ ?_
  · simp [hK, sq]
  · rintro (i|i)
    · exact (point_unit hK hq i).ge
    · exact (line_unit e hK hq hl i).ge
  · rintro (i|i) (j|j) hij
    · exact (point_off hK hq i j (by simpa using hij)).trans h
    · exact (point_line_le e hK hq hl i j).trans (le_max_left _ _)
    · rw [real_inner_comm]; exact (point_line_le e hK hq hl j i).trans (le_max_left _ _)
    · exact (line_off e hK hq i j (by simpa using hij)).trans (le_max_right _ _)

omit [Field K] [Fintype K] [DecidableEq K] in
lemma heights (a b : ℝ) (ha : 0 < a) (hb : b ≤ a) :
    ∃ u v : ℝ, u^2 = a^2 / (2*a-b) ∧ b + v^2 = u^2 ∧ a - u * v = u^2 := by
  have hp : 0 < 2*a-b := by linarith
  refine ⟨a / √(2*a-b),(a-b) / √(2*a-b),?_,?_,?_⟩
  · rw [div_pow,Real.sq_sqrt hp.le]
  · rw [div_pow,div_pow,Real.sq_sqrt hp.le,
      eq_div_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
    ring
  · rw [div_pow,div_mul_div_comm,Real.mul_self_sqrt hp.le,Real.sq_sqrt hp.le,
      eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
    ring

include e in
lemma lifted (hK : Fintype.card K = q) (hq : 3 ≤ q) (hl : 2 ≤ l)
    (hb : beta q l ≤ alpha q l) :
    Feasible (l * (q-1)+1) (l*q + q^2) (adjusted q l) := by
  obtain ⟨u,v,hu,hv,huv⟩ := heights _ _ (alpha_pos hq hl) hb
  let E := WithLp 2 (Ambient K l × ℝ)
  let X : Fin l × K → E := fun i => WithLp.toLp 2 (point i,u)
  let Y : K × K → E := fun a => WithLp.toLp 2 (line e a,-v)
  have hd : finrank ℝ E = l * (q-1) + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (Ambient K l × ℝ)).finrank_eq,finrank_prod,
      dimension hK,finrank_self]
  have hX (i j : Fin l × K) : ⟪X i,X j⟫ = ⟪point i,point j⟫ + u^2 := by
    change ⟪point i,point j⟫ + ⟪u,u⟫ = _
    rw [Real.inner_apply,sq]
  have hY (a b : K × K) : ⟪Y a,Y b⟫ = ⟪line e a,line e b⟫ + v^2 := by
    change ⟪line e a,line e b⟫ + ⟪-v,-v⟫ = _
    rw [Real.inner_apply,neg_mul_neg,sq]
  have hXY (i : Fin l × K) (a : K × K) : ⟪X i,Y a⟫ ≤ u^2 := by
    change ⟪point i,line e a⟫ + ⟪u,-v⟫ ≤ _
    rw [Real.inner_apply]
    linarith only [point_line_le e hK hq hl i a,huv]
  rw [adjusted,← hu]
  refine realize (Sum.elim X Y) hd ?_ (sq_nonneg _) ?_ ?_
  · simp [hK, sq]
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr, hX, hY, point_unit hK hq,
      line_unit e hK hq hl] <;> nlinarith
  · rintro (i|i) (j|j) hij
    · rw [Sum.elim_inl,Sum.elim_inl,hX]
      linarith only [point_off hK hq i j (by simpa using hij)]
    · exact hXY i j
    · rw [real_inner_comm]; exact hXY j i
    · rw [Sum.elim_inr,Sum.elim_inr,hY]
      linarith only [line_off e hK hq i j (by simpa using hij),hv]

/-- The affine construction for every prime-power alphabet. -/
theorem construction (hq : 3 ≤ q) (hp : IsPrimePow q) (hl : 2 ≤ l) (hlq : l ≤ q) :
    Feasible (l * (q-1)) (l*q + q^2) (max (alpha q l) (beta q l)) ∧
    (beta q l ≤ alpha q l → Feasible (l * (q-1)+1) (l*q + q^2) (adjusted q l)) := by
  classical
  obtain ⟨p,n,hprime,hn,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let : Fact p.Prime := ⟨hprime⟩
  let K := GaloisField p n
  let : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = p^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn.ne'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l) (β := K)
    (by rw [Fintype.card_fin,hK]; exact hlq)
  exact ⟨plain e hK hq hl, lifted e hK hq hl⟩

theorem affine (hq : 3 ≤ q) (hp : IsPrimePow q) (hl : 2 ≤ l) (hlq : l ≤ q) :
    ρ (l * (q-1)) (l*q + q^2) ≤ max (alpha q l) (beta q l) ∧
    (beta q l ≤ alpha q l → ρ (l * (q-1)+1) (l*q + q^2) ≤ adjusted q l) := by
  obtain ⟨hu,hv⟩ := construction hq hp hl hlq
  have hn : 2 ≤ l*q + q^2 := by nlinarith
  exact ⟨rho_le hn hu, fun hb => rho_le hn (hv hb)⟩

end SC.Affine
