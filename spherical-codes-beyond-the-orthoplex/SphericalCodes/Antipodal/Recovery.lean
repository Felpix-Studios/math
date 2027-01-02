import SphericalCodes.Antipodal.Forward
import SphericalCodes.Repeat.Strong

/-!
# Antipodal recovery on every sufficiently fine grid

The equal-grid construction has opposite Gram rows for each pair.
Normalization preserves this identity. There are no exceptional labels,
so the projected products are also the original products.
-/

noncomputable section
namespace SC.Antipodal
open EndStatement Kernel Filter Repeat
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {c : ℝ} {D : Op}

/-- The original code has exactly zero centers, while the projected
difference block approximates the prescribed operator. -/
theorem paired (ha : Admissible h c D 0 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ x : Fin (2*d+2*h) → Space d, Code x ((c+ε)/d) ∧
      ∃ (P : Pairing x (Real.sqrt d)⁻¹ (d+h) 0) (Y : Projected P ((c+ε)/d)),
        (∀ i, P.Y i = -P.X i) ∧ hs (lift (Blocks.D Y) - D) < ε := by
  have ht : Tendsto (fun d : ℕ => d+h) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_add_right d h) tendsto_id
  have hc := ha.nonneg
  have hC : 0 ≤ c + ε/2 := by positivity
  filter_upwards [large hc he, ht.eventually (Recovery.eventually_table_with_opposites ha
    (by positivity : 0 < ε/2)), ht.eventually ((error_tendsto (c+ε/2)).eventually_lt_const
      (by positivity : 0 < (ε/2)^2))] with d hlarge htable herr
  obtain ⟨hm₀,hm₁,hceil,hs,hclose,hδ⟩ := hlarge (d+h) (by omega)
  obtain ⟨T,ι,hp,hD,_,_,hop⟩ := htable
  have hdim : Module.finrank ℝ T.V + 0 ≤ d := by
    have hT := T.dim
    rw [← Fintype.card_congr ι,Fintype.card_fin] at hT
    omega
  have hn : 2*(d+h) + 0 = 2*d+2*h := by omega
  obtain ⟨x,hx,P,Y,hy⟩ := realize (point T ι) hdim (by decide) hn (by positivity) hs hδ
    (point_self hC hm₁ hp) (fun i j a a' h => (point_upper hC hm₁ hp i j a a' h).trans hceil)
    (fun i => (point_close hC hm₁ hp i).trans hclose)
  have hd := (close_blocks Y hC hm₁ hp hy).1
  refine ⟨x,hx,P,Y,?_,hd.transfer hm₀ ha.bdD.hs herr he hD⟩
  have hR : Y.R = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using Y.dim)
  intro i
  have hv : point T ι i false = -point T ι i true := by simp [point,hop rfl rfl]
  have h := hy i i true false
  rw [Y.ip,hR,hv,inner_neg_right,point_self hC hm₁ hp] at h
  have hxy : ⟪P.X i,P.Y i⟫ = -1 := by simpa [Pairing.endpoint] using h
  have hu : P.U i = 0 := by
    have := P.center hx i
    exact norm_eq_zero.mp (by nlinarith)
  unfold Pairing.U at hu
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact (smul_eq_zero.mp hu).resolve_left (by norm_num)

/-- Recovery of unit representatives at the prescribed limiting cost. -/
theorem recover (_hh : 1 ≤ h) (ha : Admissible h c D 0 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, Spectral.Directions d (d+h) ((c+ε)/d) := by
  filter_upwards [paired ha ε he] with d hd
  obtain ⟨x,hx,P,_,hop,-⟩ := hd
  refine ⟨P.X,fun _ => hx.1 _,fun i j hij => abs_le.mpr ⟨?_,P.endpoint_le hx i j hij true true⟩⟩
  have ht : ⟪P.X i,P.Y j⟫ ≤ _ := P.endpoint_le hx i j hij true false
  rw [hop,inner_neg_right] at ht
  exact neg_le.mp ht

end SC.Antipodal
