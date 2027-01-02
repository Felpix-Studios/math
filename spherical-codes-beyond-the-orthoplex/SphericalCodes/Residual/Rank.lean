import SphericalCodes.Kernel.Defs

/-! # Range estimates for the residual operator -/

noncomputable section
namespace SC.Residual
open Kernel Filter
open scoped Topology

variable {F A X P R : Op}

lemma rank_closed {r : ℕ} {Fn : ℕ → Op} (ht : Tendsto Fn atTop (𝓝 F))
    (hf : ∀ᶠ n in atTop, FinRank (Fn n) ∧ rank (Fn n) ≤ r) :
    FinRank F ∧ rank F ≤ r := by
  have h : F.toLinearMap.rank < ↑(r+1) := by
    by_contra! hn
    have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := H) (F := H) (r+1)
    obtain ⟨n,⟨hd,hr⟩,hle⟩ := (hf.and (ht.eventually (ho.mem_nhds hn))).exists
    change ↑(r+1) ≤ (Fn n).toLinearMap.rank at hle
    unfold FinRank at hd
    rw [LinearMap.rank,← Module.finrank_eq_rank,Nat.cast_le] at hle
    exact (Nat.not_succ_le_self r) (hle.trans hr)
  have hd : FinRank F := Module.rank_lt_aleph0_iff.mp
    (h.trans Cardinal.natCast_lt_aleph0)
  refine ⟨hd,?_⟩
  unfold FinRank at hd
  rw [LinearMap.rank,← Module.finrank_eq_rank,Nat.cast_lt] at h
  exact Nat.le_of_lt_succ h

lemma rank_add_mul (hf : FinRank F) (ha : FinRank A) (B : Op) :
    FinRank (F + A*B) ∧ rank (F + A*B) ≤ rank F + rank A := by
  unfold FinRank at hf ha
  have h : LinearMap.range (F+A*B).toLinearMap ≤
      LinearMap.range F.toLinearMap ⊔ LinearMap.range A.toLinearMap :=
    (LinearMap.range_add_le F.toLinearMap (A.toLinearMap.comp B.toLinearMap)).trans
      (sup_le_sup_left (LinearMap.range_comp_le_range _ _) _)
  refine ⟨Submodule.finiteDimensional_of_le h,(Submodule.finrank_mono h).trans ?_⟩
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)

/-- If X factors through P, fixes the range of R, and A annihilates this
last range, multiplication by A loses at least rank R dimensions. -/
lemma rank_loss (hp : FinRank P) (hx : X*P = X) (hr : X*R = R) (ha : A*R = 0) :
    FinRank (A*X) ∧ rank (A*X) + rank R ≤ rank P := by
  unfold FinRank at hp
  let S := LinearMap.range X.toLinearMap
  have hs : S = (LinearMap.range P.toLinearMap).map X.toLinearMap := by
    rw [← LinearMap.range_comp]
    change S = LinearMap.range (X*P).toLinearMap
    rw [hx]
  have hsd : FiniteDimensional ℝ S := by rw [hs]; infer_instance
  have hsr : Module.finrank ℝ S ≤ rank P := by
    rw [hs]; exact Submodule.finrank_map_le _ _
  let f := A.toLinearMap.domRestrict S
  have hf : LinearMap.range (A*X).toLinearMap = LinearMap.range f := by
    rw [show f = A.toLinearMap.domRestrict S from rfl,LinearMap.range_domRestrict]
    exact LinearMap.range_comp _ _
  have hk : LinearMap.range R.toLinearMap ≤ (LinearMap.ker f).map S.subtype := by
    rintro _ ⟨x,rfl⟩
    have hm : R x ∈ S := ⟨R x,show (X*R) x = R x by rw [hr]⟩
    exact ⟨⟨R x,hm⟩,show (A*R) x = 0 by rw [ha]; rfl,rfl⟩
  have hk' : rank R ≤ Module.finrank ℝ (LinearMap.ker f) :=
    (Submodule.finrank_mono hk).trans_eq (Submodule.finrank_map_subtype_eq _ _)
  unfold FinRank rank
  rw [hf]
  exact ⟨inferInstance,(Nat.add_le_add_left hk' _).trans
    ((LinearMap.finrank_range_add_finrank_ker f).le.trans hsr)⟩

end SC.Residual
