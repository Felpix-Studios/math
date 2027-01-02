import SphericalCodes.Reciprocal.Isometry
import SphericalCodes.Rigidity.Theorems

/-! # Isometry classification on the original labels -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions EndStatement
open scoped RealInnerProductSpace

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In every reciprocal construction of order at least nine, the
paired product is strictly smaller than every unpaired product. -/
theorem intrinsic (hm : 9 ≤ Fintype.card ι) {V : Matrix ι ι ℝ} {a : ℝ}
    (p : Admissible V a) {X Y : ι → Space d} (h : Gram V a X Y)
    {i j : ι} (hij : i ≠ j) (b c : Bool) :
    ⟪X i,Y i⟫ < ⟪endpoint X Y (i,b),endpoint X Y (j,c)⟫ := by
  have : Nonempty ι := ⟨i⟩
  have hm' : (9:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hp : 0 < (Fintype.card ι:ℝ) := by linarith
  have ht : 0 < ξ (Fintype.card ι) a := div_pos hp (denominator p (by omega))
  have h1 := (abs_le.mp (entry_bound (H_psd p.symm) (fun i => (p.hdiag i).le) i j)).1
  have h2 := p.cap i j hij
  have h3 := p.bound
  have h4 : 8/(Fintype.card ι:ℝ) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  simp only [div_eq_mul_inv] at h2 h3 h4
  have h5 : ∀ i j, ⟪Y i,X j⟫ = ⟪X j,Y i⟫ := fun _ _ => real_inner_comm _ _
  cases b <;> cases c <;>
    simp only [endpoint,Bool.false_eq_true,if_false,if_true,h.1,h.2.1,h5,h.2.2,
      plus,minus,proj,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,
      if_neg hij,if_neg hij.symm,avg_apply,← mul_neg,
      mul_lt_mul_iff_right₀ ht] <;>
    linarith only [h1,h2,h3,h4,le_abs_self (V i j),neg_abs_le (V i j)]

def endpointEquiv : ι × Bool ≃ ι ⊕ ι where
  toFun u := if u.2 then .inl u.1 else .inr u.1
  invFun := Sum.elim (fun i => (i,true)) (fun i => (i,false))
  left_inv := by rintro ⟨i,b⟩; cases b <;> rfl
  right_inv := by rintro (i|i) <;> rfl

lemma endpoint_label (x : Fin (2*d+2) → Space d) (e : Labels d) (u : Idx d × Bool) :
    endpoint (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) u =
      x ((endpointEquiv.trans e) u) := by
  rcases u with ⟨i,b⟩
  cases b <;> rfl

lemma congruent_iff (x y : Fin (2*d+2) → Space d) (e f : Labels d) :
    EndStatement.Congruent x y ↔ Isometric (fun i => x (e (.inl i))) (fun i => x (e (.inr i)))
      (fun i => y (f (.inl i))) (fun i => y (f (.inr i))) := by
  let a := endpointEquiv.trans e
  let b := endpointEquiv.trans f
  simp only [EndStatement.Congruent,Isometric,endpoint_label]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨(a.trans g).trans b.symm,fun i j => ?_⟩
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,a,b] using hg (a i) (a j)
  · rintro ⟨g,hg⟩
    refine ⟨(a.symm.trans g).trans b,fun i j => ?_⟩
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,a,b] using hg (a.symm i) (a.symm j)

/-- A classification of the full set of equality codes, without an
assumption about common label conventions for the two inputs. -/
theorem classification (hd : 10^6 ≤ d) (x y : Fin (2*d+2) → Space d)
    (hx : Code x (s d)) (hy : Code y (s d)) :
    ∃ (e f : Labels d) (C D C' D' : Matrix (Idx d) (Idx d) ℝ),
      StochasticPair C D ∧ StochasticPair C' D' ∧
      EqualityGram (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) C D ∧
      EqualityGram (fun i => y (f (.inl i))) (fun i => y (f (.inr i))) C' D' ∧
      (EndStatement.Congruent x y ↔ ∃ g : Equiv.Perm (Idx d),
        (∀ i j, C i j = C' (g i) (g j) ∧ D i j = D' (g i) (g j)) ∨
        (∀ i j, C i j = D' (g i) (g j) ∧ D i j = C' (g i) (g j))) := by
  obtain ⟨e,C,D,p,h⟩ := necessity hd x hx
  obtain ⟨f,C',D',p',h'⟩ := necessity hd y hy
  have hm : 9 ≤ Fintype.card (Idx d) := by rw [Fintype.card_fin]; omega
  exact ⟨e,f,C,D,C',D',p,p',h,h',(congruent_iff x y e f).trans (isometry_iff hm p p' h h')⟩

end SC.Reciprocal
