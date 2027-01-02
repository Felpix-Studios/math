import SphericalCodes.Growth.Scale
import SphericalCodes.Pairing.Extract
import SphericalCodes.Spectral.Few

/-!
# Choosing a pairing cutoff

An initial fixed cutoff bounds the total defect. Halving a cutoff δ
lowers the sum of defects capped at δ by at least bδ/2. Hence among
finitely many cutoffs one has small bδ. The number of levels depends
only on the requested error, even when the dimension varies.
-/

noncomputable section
namespace SC.Growth
open EndStatement Finset

variable {d n m b k : ℕ} {s δ T C γ B : ℝ} {x : Fin n → Space d}

/-- Polynomial formulation of the strict ceiling on Ψ. -/
structure Below (n k : ℕ) (s B γ : ℝ) : Prop where
  pos : 0 ≤ B
  cube : (1+n*(s/(1-s)))^3 - 2*k ≤ B^3
  fourth : (1+n*(s/(1-s)))^4 + B^4 ≤ (1-γ)*n

/-- Coarse bound on the total pairing defect, uniform for fixed γ. -/
lemma total_bound (γ : ℝ) (hg : 0 < γ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ {d k n : ℕ} {s T B : ℝ} {x : Fin n → Space d},
      Window T s n → Code x s → 1 ≤ k → n = 2*d+k → T^8 = d → T₀ ≤ T →
      Below n k s B γ → total x ≤ C*T^6 := by
  obtain ⟨d₀, hd, hf⟩ := Spectral.few γ hg
  let δ := min d₀ (1/24)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/24 := min_le_right _ _
  obtain ⟨C,T₀,hC,hfew⟩ := hf δ hδ (min_le_left _ _)
  have hF := frameConstant_pos hC 1
  refine ⟨4096+3*C+frameConstant C 1,T₀,by positivity,?_⟩
  intro d k n s T B x w h hk hn hT ht hB
  obtain ⟨m,b,⟨P⟩⟩ := SC.extract h w.tiny (by linarith : δ ≤ 1/4)
  have hb := hfew P h hk hn hT ht w.pos w.small w.size hB.pos hB.cube hB.fourth
  exact initial_scale P h w hn hk hδ hδ' hC hb

private def capped (x : Fin n → Space d) (δ : ℝ) :=
  ∑ i, min δ (SC.defect x i)

private lemma halve (P : Pairing x δ m b) (hd : 0 < δ) :
    b*δ ≤ 2 * (capped x δ - capped x (δ/2)) := by
  let f := fun i => min δ (SC.defect x i) - min (δ/2) (SC.defect x i)
  have h1 : 0 ≤ ∑ i, f (P.e (.inl i)) := by
    refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
    exact min_le_min (by linarith) le_rfl
  have h2 : (∑ i, f (P.e (.inr i))) = b*(δ/2) := by
    have h3 (i) : f (P.e (.inr i)) = δ/2 := by
      unfold f
      rw [min_eq_left (P.far i).le, min_eq_left (by linarith [P.far i])]
      ring
    simp [h3]
  have h4 : capped x δ - capped x (δ/2) =
      (∑ i, f (P.e (.inl i))) + (∑ i, f (P.e (.inr i))) := by
    unfold capped
    rw [← sum_sub_distrib, ← Fintype.sum_equiv P.e (fun i => f (P.e i)) f (fun _ => rfl),
      Fintype.sum_sum_type]
  linarith only [h1,h2,h4]

private lemma levels (h : Code x s) (hs : s < 1/8) (A : ℝ) (N : ℕ)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hN : 2*capped x δ < N*A) :
    ∃ (r : ℝ) (m b : ℕ), Nonempty (Pairing x r m b) ∧
      δ / 2^N ≤ r ∧ r ≤ δ ∧ b*r ≤ A := by
  induction N generalizing δ with
  | zero =>
    have hc : 0 ≤ capped x δ := sum_nonneg fun i _ => le_min hd.le (SC.defect_nonneg h i)
    norm_num at hN
    linarith
  | succ N ih =>
    obtain ⟨m,b,⟨P⟩⟩ := SC.extract h hs hd'
    by_cases ha : b*δ ≤ A
    · exact ⟨δ,m,b,⟨P⟩, div_le_self hd.le (one_le_pow₀ (by norm_num)), le_rfl, ha⟩
    have h1 := halve P hd
    push_cast at hN
    obtain ⟨r,m',b',p,hr,hr',hh⟩ := ih (δ := δ/2) (by positivity) (by linarith) (by linarith)
    refine ⟨r,m',b',p,?_,by linarith,hh⟩
    rw [pow_succ', ← div_div]
    exact hr

lemma choose_cutoff (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4) {η : ℝ} (he : 0 < η) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {d n : ℕ} {s T : ℝ} {x : Fin n → Space d},
      0 < T → Code x s → s < 1/8 → total x ≤ C*T^6 →
      ∃ (r : ℝ) (m b : ℕ), Nonempty (Pairing x r m b) ∧
        0 < r ∧ r ≤ δ ∧ b*r ≤ η*T^6 ∧ (b:ℝ) ≤ C'*T^6 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/η)
  have h0 := (div_lt_iff₀ he).mp hN
  let r₀ := δ / 2^N
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  refine ⟨η/r₀, by positivity, ?_⟩
  intro d n s T x ht h hs hx
  have h1 : capped x δ ≤ total x := sum_le_sum fun _ _ => min_le_right _ _
  have h2 : 2*capped x δ < N*(η*T^6) := by
    linarith only [h1, hx, mul_lt_mul_of_pos_right h0 (by positivity : 0 < T^6)]
  obtain ⟨r,m,b,p,hr,hr',hh⟩ := levels h hs _ N hd hd' h2
  refine ⟨r,m,b,p,hr₀.trans_le hr,hr',hh,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hh

end SC.Growth
