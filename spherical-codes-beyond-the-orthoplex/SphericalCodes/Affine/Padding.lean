import SphericalCodes.Affine.Construction

/-! # Adding an orthoplex and deleting extra labels -/
noncomputable section
namespace SC.Affine
open EndStatement Module Finset
open scoped RealInnerProductSpace
variable {d n D N q l k : ℕ} {s : ℝ}

lemma orthoplex (d : ℕ) : ∃ z : Fin d ⊕ Fin d → Space d, Code z 0 := by
  let e := fun i : Fin d => EuclideanSpace.single i (1:ℝ)
  have h (i j : Fin d) : ⟪e i,e j⟫ = if i = j then 1 else 0 := by
    simp [e,EuclideanSpace.inner_single_left]
  refine ⟨Sum.elim e (fun i => -e i), ?_, ?_⟩
  · rintro (i|i) <;>
      simp only [Sum.elim_inl,Sum.elim_inr,inner_neg_left,inner_neg_right,h,if_true,neg_neg]
  · rintro (i|i) (j|j) hij
    · rw [Sum.elim_inl,Sum.elim_inl,h,if_neg (by simpa using hij)]
    · rw [Sum.elim_inl,Sum.elim_inr,inner_neg_right,h]
      split <;> norm_num
    · rw [Sum.elim_inr,Sum.elim_inl,inner_neg_left,h]
      split <;> norm_num
    · rw [Sum.elim_inr,Sum.elim_inr,inner_neg_left,inner_neg_right,neg_neg,h,
        if_neg (by simpa using hij)]

theorem pad (h : Feasible d n s) (hs : 0 ≤ s) (hd : d ≤ D)
    (hn : N + 2*d ≤ n + 2*D) : Feasible D N s := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz⟩ := orthoplex (D-d)
  let E := WithLp 2 (Space d × Space (D-d))
  let y : Fin n ⊕ (Fin (D-d) ⊕ Fin (D-d)) → E :=
    Sum.elim (fun i => WithLp.toLp 2 (x i,0)) (fun j => WithLp.toLp 2 (0,z j))
  have hE : finrank ℝ E = D := by
    rw [(WithLp.linearEquiv 2 ℝ (Space d × Space (D-d))).finrank_eq,finrank_prod]
    simp [Space,hd]
  have hu (i) : 1 ≤ ⟪y i,y i⟫ := by
    rcases i with i|j
    · change 1 ≤ ⟪x i,x i⟫ + ⟪(0 : Space (D-d)),(0 : Space (D-d))⟫
      rw [hx.1,inner_zero_left,add_zero]
    · change 1 ≤ ⟪(0 : Space d),(0 : Space d)⟫ + ⟪z j,z j⟫
      rw [hz.1,inner_zero_left,zero_add]
  have ho (i j) (hij : i ≠ j) : ⟪y i,y j⟫ ≤ s := by
    rcases i with i|i <;> rcases j with j|j
    · change ⟪x i,x j⟫ + ⟪(0 : Space (D-d)),(0 : Space (D-d))⟫ ≤ s
      rw [inner_zero_left,add_zero]
      exact hx.2 i j (by simpa using hij)
    · change ⟪x i,(0 : Space d)⟫ + ⟪(0 : Space (D-d)),z j⟫ ≤ s
      rwa [inner_zero_right,inner_zero_left,zero_add]
    · change ⟪(0 : Space d),x j⟫ + ⟪z i,(0 : Space (D-d))⟫ ≤ s
      rwa [inner_zero_right,inner_zero_left,zero_add]
    · change ⟪(0 : Space d),(0 : Space d)⟫ + ⟪z i,z j⟫ ≤ s
      rw [inner_zero_left,zero_add]
      exact (hz.2 _ _ (by simpa using hij)).trans hs
  obtain ⟨u,huc⟩ := realize y hE rfl hs hu ho
  have hN : N ≤ Fintype.card (Fin n ⊕ (Fin (D-d) ⊕ Fin (D-d))) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  exact ⟨_, code_comp huc (Fin.castLE_injective hN)⟩

/-- Round upwards before trimming the set of arguments. -/
def cut (q k : ℕ) := ⌈(k:ℝ) / ((q:ℝ)-2)⌉₊

def length (q k : ℕ) := q - cut q k

lemma cut_bound (hq : 3 ≤ q) : k ≤ cut q k * (q - 2) := by
  have h : 0 < (q:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < q by omega))
  have he := (div_le_iff₀ h).mp (Nat.le_ceil ((k:ℝ) / ((q:ℝ)-2)))
  change (k:ℝ) ≤ (cut q k:ℝ) * ((q:ℝ)-2) at he
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_sub (show 2 ≤ q by omega),← Nat.cast_mul] at he
  exact_mod_cast he

lemma sizes (hq : 3 ≤ q) (hd : q^2 ≤ d) (hl : 2 ≤ length q k) :
    length q k * (q-1)+1 ≤ d ∧
    2*d+k + 2*(length q k * (q-1) + 1) ≤ length q k * q + q^2 + 2*d := by
  have hle : length q k ≤ q := Nat.sub_le _ _
  have hlq : length q k + cut q k = q := by unfold length at *; omega
  have h1 := congrArg (fun a => a * q) hlq
  have h2 := cut_bound (k := k) hq
  rw [Nat.mul_sub] at h2
  have h3 := Nat.mul_le_mul_left (cut q k) (show 2 ≤ q by omega)
  have h4 := Nat.mul_le_mul_left (length q k) (show 1 ≤ q by omega)
  have h5 := Nat.mul_le_mul_right q hle
  rw [Nat.mul_sub, Nat.mul_one]
  simp only [add_mul] at h1
  rw [sq] at hd ⊢
  omega

lemma bounds (hq : 3 ≤ q) (hp : q.Prime) (hd : q^2 ≤ d) (hl : 2 ≤ length q k)
    (hd' : 1 ≤ d) :
    ρ d (2*d+k) ≤ max (alpha q (length q k)) (beta q (length q k)) ∧
    (beta q (length q k) ≤ alpha q (length q k) →
      ρ d (2*d+k) ≤ adjusted q (length q k)) := by
  obtain ⟨ha,hb⟩ := construction hq hp.isPrimePow hl (Nat.sub_le _ _)
  obtain ⟨hD,hN⟩ := sizes hq hd hl
  have hα := alpha_pos hq hl
  have hn : 2 ≤ 2*d+k := by omega
  refine ⟨rho_le hn (pad ha (hα.le.trans (le_max_left _ _)) (by omega) (by omega)),?_⟩
  intro hβ
  have h : 0 ≤ adjusted q (length q k) :=
    div_nonneg (sq_nonneg _) (by linarith)
  exact rho_le hn (pad (hb hβ) h hD hN)

end SC.Affine
