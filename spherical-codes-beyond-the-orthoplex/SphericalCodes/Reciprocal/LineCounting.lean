import Mathlib

/-! # Counting nonzero evaluations of linear functionals -/
noncomputable section
namespace SC.Reciprocal
open Finset
open scoped Classical LinearAlgebra.Projectivization
variable {F E : Type} [Field F] [AddCommGroup E] [Module F E]

def hit (a : F) : ℝ := if a = 0 then 0 else 1

lemma hit_smul (a : Fˣ) (x : F) : hit ((a : F) * x) = hit x := by
  simp [hit,a.ne_zero]

lemma hit_sq (x : F) : hit x * hit x = hit x := by
  unfold hit; split <;> norm_num

lemma unit_test_exists {f : E →ₗ[F] F} (h : f ≠ 0) : ∃ x, f x = 1 := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra! hz
    exact h (LinearMap.ext hz)
  obtain ⟨x,hx⟩ := hx
  exact ⟨(f x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]⟩

lemma independent_test {f g : E →ₗ[F] F} (hf : f ≠ 0) (hne : ∀ a : F, a • f ≠ g) :
    ∃ x, f x = 0 ∧ g x = 1 := by
  obtain ⟨v,hv⟩ := unit_test_exists hf
  have ht : ∃ x, f x = 0 ∧ g x ≠ 0 := by
    by_contra! h
    apply hne (g v)
    ext x
    have hu := h (x - f x • v) (by rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hu
    rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
    exact hu.symm
  obtain ⟨x,hf',hg⟩ := ht
  exact ⟨(g x)⁻¹ • x,by rw [map_smul,hf',smul_zero],by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hg]⟩

def repMul (F E : Type) [Field F] [AddCommGroup E] [Module F E] :
    (ℙ F E × Fˣ) → {x : E // x ≠ 0} :=
  fun p => ⟨(p.2:F) • p.1.rep,smul_ne_zero p.2.ne_zero p.1.rep_nonzero⟩

lemma rep_line (p : ℙ F E × Fˣ) : Projectivization.mk' F (repMul F E p) = p.1 := by
  exact ((Projectivization.mk_eq_mk_iff F _ _ _ p.1.rep_nonzero).mpr ⟨p.2,rfl⟩).trans
    (Projectivization.mk_rep _)

lemma rep_bijective (F E : Type) [Field F] [AddCommGroup E] [Module F E] :
    Function.Bijective (repMul F E) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have he : x = y := (rep_line (x,a)).symm.trans
      ((congrArg (Projectivization.mk' F) h).trans (rep_line (y,b)))
    subst y
    have ha : (a:F) • x.rep = (b:F) • x.rep := congrArg Subtype.val h
    have hb : a = b := Units.ext (smul_left_injective F x.rep_nonzero ha)
    rw [hb]
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
    refine ⟨(Projectivization.mk F x hx,a⁻¹),Subtype.ext ?_⟩
    change (↑a⁻¹:F) • (Projectivization.mk F x hx).rep = x
    rw [← ha,Units.smul_def,smul_smul,Units.inv_mul,one_smul]

variable [Fintype F] [Fintype E]
variable [Fintype (ℙ F E)]

lemma line_sum (g : E → ℝ) (h₀ : g 0 = 0)
    (h : ∀ (a : Fˣ) (x : E), g ((a:F) • x) = g x) :
    (∑ x : E, g x) = ((Fintype.card F:ℝ)-1) * ∑ p : ℙ F E, g p.rep := by
  have he : (∑ x : E, g x) = ∑ x : {x : E // x ≠ 0}, g x := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x : E => x ≠ 0) g]
    exact add_eq_left.mpr (sum_eq_zero fun x _ => by rw [not_not.mp x.2,h₀])
  let e := Equiv.ofBijective (repMul F E) (rep_bijective F E)
  rw [he,← e.sum_comp (fun x => g x),Fintype.sum_prod_type]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [e,Equiv.ofBijective_apply,repMul,h,sum_const,card_univ,Fintype.card_units,
    nsmul_eq_mul,Nat.cast_sub hq,Nat.cast_one,← mul_sum]

omit [Fintype E] in
lemma hit_sum (x : F) : ∑ c : F, hit (x+c) = (Fintype.card F:ℝ)-1 := by
  have he : ∑ c : F, hit (x+c) = ∑ c : F, hit c := Equiv.sum_comp (Equiv.addLeft x) hit
  rw [he]
  have h : ∑ c : F, (1-hit c) = 1 := by
    rw [Fintype.sum_eq_single 0]; simp [hit]
    intro c hc; simp [hit,hc]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  linarith

omit [Fintype (ℙ F E)] in
lemma hit_weighted (f : E →ₗ[F] F) (g : E → ℝ) {u : E} (hu : f u = 1)
    (hg : ∀ x (c : F), g (x + c • u) = g x) :
    (Fintype.card F:ℝ) * (∑ x, g x * hit (f x)) =
      ((Fintype.card F:ℝ)-1) * ∑ x, g x := by
  calc
    _ = ∑ c : F, ∑ x, g (x + c • u) * hit (f (x + c • u)) := by
      have h (c : F) : ∑ x, g (x+c • u) * hit (f (x+c • u)) = ∑ x, g x * hit (f x) :=
        Equiv.sum_comp (Equiv.addRight (c • u)) (fun x => g x * hit (f x))
      simp only [h,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [hg,map_add,map_smul,hu,smul_eq_mul,mul_one,← mul_sum,hit_sum,← sum_mul]
      ring

lemma line_degree (f : E →ₗ[F] F) (hf : f ≠ 0) :
    (Fintype.card F:ℝ) * (∑ p : ℙ F E, hit (f p.rep)) = Fintype.card E := by
  obtain ⟨u,hu⟩ := unit_test_exists hf
  have h := hit_weighted f (fun _ => 1) hu (fun _ _ => rfl)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have he := line_sum (F := F) (fun x => hit (f x)) (by simp [hit]) (fun a x => by
    rw [map_smul,smul_eq_mul,hit_smul])
  have hq : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  apply mul_left_cancel₀ (sub_pos.mpr hq).ne'
  rw [mul_left_comm,← he]
  exact h

lemma line_common (f g : E →ₗ[F] F) (hf : f ≠ 0) (hne : ∀ a : F, a • f ≠ g) :
    (Fintype.card F:ℝ) * (∑ p : ℙ F E, hit (f p.rep) * hit (g p.rep)) =
      ((Fintype.card F:ℝ)-1) * ∑ p : ℙ F E, hit (f p.rep) := by
  obtain ⟨u,hu,hu'⟩ := independent_test hf hne
  have h := hit_weighted g (fun x => hit (f x)) hu' (fun x c => by
    rw [map_add,map_smul,hu,smul_zero,add_zero])
  have he := line_sum (F := F) (fun x => hit (f x)) (by simp [hit]) (fun a x => by
    rw [map_smul,smul_eq_mul,hit_smul])
  have he' := line_sum (F := F) (fun x => hit (f x) * hit (g x)) (by simp [hit]) (fun a x => by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,hit_smul,hit_smul])
  have hq : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  apply mul_left_cancel₀ (sub_pos.mpr hq).ne'
  rw [mul_left_comm _ (Fintype.card F:ℝ),← he,← he']
  exact h

end SC.Reciprocal
