import SphericalCodes.Pairing.Endpoints
import SphericalCodes.Pairing.Projected
import SphericalCodes.Pairing.Loss

/-! # The weighted projection lemma with numerical constants -/
noncomputable section
open EndStatement Finset Submodule
open scoped RealInnerProductSpace
namespace SC
open Selection
variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}

theorem project_span (P : Pairing x δ m b) (h : Code x s)
    (hs : 0 < s) (hs' : s ≤ 0.01) (hb : b*s ≤ 0.01) :
    ∃ (Z : Projected P s) (e : Fin ((b+1)/2) ↪ Fin b),
      Z.R = span ℝ (Set.range (P.Z ∘ e)) := by
  obtain ⟨e,he⟩ := Selection.select P.Z (P.zcode h) hs hs' hb
  let l := (b+1)/2
  let Y := P.Z ∘ e
  have hl : (l:ℝ) ≤ b := by exact_mod_cast (show l ≤ b by unfold l; omega)
  have B : Block Y s := ⟨code_comp (P.zcode h) e.injective, hs,
    (mul_le_mul_of_nonneg_right hl hs.le).trans hb,he⟩
  obtain ⟨a, ha, hna⟩ := B.solve (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨ham,hav,hvl⟩ := B.witness ha hna
  let M := ∑ i, a i
  let v := lin Y a
  let cost := fun z => 1 + s*M - ⟪v,z⟫
  let t := fun i => (1 + 2*s*M) - 2 * ⟪v,P.U i⟫
  have hc (i) (r : Bool) : 1 ≤ cost (P.endpoint i r) :=
    Block.cost_ge hna fun j => P.offZ h i r (e j)
  have ht (i) (r : Bool) : cost (P.endpoint i r) ≤ t i := by
    have hh : cost (P.endpoint i r) + cost (P.endpoint i (!r)) = t i + 1 := by
      cases r <;> simp only [cost,t,Pairing.endpoint,Pairing.U,real_inner_smul_right,
        inner_add_right,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte] <;> ring
    linarith only [hh,hc i (!r)]
  refine ⟨⟨span ℝ (Set.range Y), B.dim, M, sum_nonneg fun _ _ => hna _, ?_,
    v, Block.mem a, hav, ?_, t, fun i => (hc i true).trans (ht i true), fun _ => rfl, ?_, ?_,
    ⟨e,rfl⟩⟩,e,rfl⟩
  · change (∑ i, a i) ≤ _
    change (∑ i, a i) ≤ 3*(l:ℝ) at ham
    linarith [Nat.cast_nonneg (α:=ℝ) b]
  · change ‖lin Y a‖^2 ≤ _
    change ‖lin Y a‖^2 ≤ 4*(l:ℝ) at hvl
    linarith [Nat.cast_nonneg (α:=ℝ) b]
  · intro i j hij r r'
    refine (B.projected ha hna (fun k => P.offZ h i r (e k)) (fun k => P.offZ h j r' (e k))
      (P.endpoint_le h i j hij r r')).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ht i r) hs.le) (ht j r')
      (zero_le_one.trans (hc j r')) (mul_nonneg hs.le (zero_le_one.trans ((hc i r).trans (ht i r))))
  · intro i
    refine (B.loss (by linarith : s < 1) (fun j => P.wz h i (e j))).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) _) (by norm_num)

theorem project (P : Pairing x δ m b) (h : Code x s)
    (hs : 0 < s) (hs' : s ≤ 0.01) (hb : b*s ≤ 0.01) : Nonempty (Projected P s) := by
  obtain ⟨Z,_,_⟩ := project_span P h hs hs' hb
  exact ⟨Z⟩

end SC
