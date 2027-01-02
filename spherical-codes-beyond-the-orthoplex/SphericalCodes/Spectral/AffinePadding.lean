import SphericalCodes.Spectral.AffineCore
import SphericalCodes.Spectral.Tail
import SphericalCodes.Affine.Padding
import SphericalCodes.Pairing.Basic

/-! # Defect after orthogonal padding and deletion of surplus labels -/

noncomputable section
namespace SC.Spectral.Example
open EndStatement Module Finset
open scoped RealInnerProductSpace

variable {d D n N : ℕ} {s η : ℝ}

theorem defect_upper {x : Fin N → Space D} (hx : Code x s) (hN : 2 ≤ N) :
    ∑ i, SC.defect x i ≤ N * (1+s) := by
  have h (i : Fin N) : SC.defect x i ≤ 1+s := by
    let a : Fin N := ⟨0,by omega⟩
    let b : Fin N := ⟨1,by omega⟩
    by_cases hi : i = a
    · exact (SC.defect_le x i b).trans (add_le_add_right (hx.2 i b (by simp [hi,a,b])) _)
    exact (SC.defect_le x i a).trans (add_le_add_right (hx.2 i a hi) _)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using sum_le_sum (s := univ) fun i _ => h i

theorem pad_core (h : Core d n s η) (hs : 0 ≤ s) (he : 0 ≤ η) (hd : d ≤ D)
    (hn : N + 2*d ≤ n + 2*D) :
    ∃ x : Fin N → Space D, Code x s ∧
      (N:ℝ)*(1-η) - 2*((D:ℝ)-d) ≤ ∑ i, SC.defect x i := by
  obtain ⟨u,hu,hl⟩ := h
  obtain ⟨v,hv⟩ := Affine.orthoplex (D-d)
  let E := WithLp 2 (Space d × Space (D-d))
  let I := Fin n ⊕ (Fin (D-d) ⊕ Fin (D-d))
  let y : I → E := Sum.elim (fun i => WithLp.toLp 2 (u i,0)) (fun j => WithLp.toLp 2 (0,v j))
  have hE : finrank ℝ E = D := by
    rw [(WithLp.linearEquiv 2 ℝ (Space d × Space (D-d))).finrank_eq,finrank_prod]
    simp [Space,hd]
  let f := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr
  let z (i : I) := f (y i)
  have h₁ (i j : Fin n) : ⟪z (.inl i),z (.inl j)⟫ = ⟪u i,u j⟫ := by
    unfold z
    rw [f.inner_map_map]
    change ⟪u i,u j⟫ + ⟪(0:Space (D-d)),0⟫ = _
    simp
  have h₂ (i j : Fin (D-d) ⊕ Fin (D-d)) : ⟪z (.inr i),z (.inr j)⟫ = ⟪v i,v j⟫ := by
    unfold z
    rw [f.inner_map_map]
    change ⟪(0:Space d),0⟫ + ⟪v i,v j⟫ = _
    simp
  have h₃ (i : Fin n) (j : Fin (D-d) ⊕ Fin (D-d)) : ⟪z (.inl i),z (.inr j)⟫ = 0 := by
    unfold z
    rw [f.inner_map_map]
    change ⟪u i,0⟫ + ⟪(0:Space (D-d)),v j⟫ = _
    simp
  have hz : Code z s := by
    constructor
    · rintro (i|i)
      · rw [h₁,hu.1]
      rw [h₂,hv.1]
    rintro (i|i) (j|j) hij
    · rw [h₁]; exact hu.2 _ _ (fun h => hij (by rw [h]))
    · exact (h₃ _ _).trans_le hs
    · rw [real_inner_comm]; exact (h₃ _ _).trans_le hs
    rw [h₂]; exact (hv.2 _ _ (fun h => hij (by rw [h]))).trans hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card I by
      simp only [I,Fintype.card_sum,Fintype.card_fin]; omega)
  let w : I → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hw : ∑ i, w (e i) ≤ 2*((D:ℝ)-d) := by
    refine (sum_inj_le e e.injective w (by rintro (i|i) <;> simp [w])).trans_eq ?_
    change (∑ i : Fin n ⊕ (Fin (D-d) ⊕ Fin (D-d)), w i) = _
    rw [Fintype.sum_sum_type]
    simp [w,Nat.cast_sub hd,two_mul]
  have hlo (i j : I) : 1-η-w i ≤ 1 + ⟪z i,z j⟫ := by
    rcases i with i|i
    · change 1-η-0 ≤ _
      rcases j with j|j
      · rw [h₁]; linarith [hl i j]
      rw [h₃]; linarith
    change 1-η-1 ≤ _
    linarith only [he,(abs_le.mp (code_abs hz (.inr i) j)).1]
  have hrow (i : Fin N) : 1-η-w (e i) ≤ SC.defect (z ∘ e) i :=
    le_inf' _ _ fun j _ => hlo _ _
  refine ⟨_,code_comp hz e.injective,?_⟩
  refine le_trans ?_ (sum_le_sum fun i _ => hrow i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact sub_le_sub_left hw _

end SC.Spectral.Example
