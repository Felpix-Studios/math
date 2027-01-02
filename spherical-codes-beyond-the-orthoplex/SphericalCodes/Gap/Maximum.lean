import SphericalCodes.Gap

/-! # The gap for the largest signed product

The projection in a sample can use a loose ceiling. All gap terms below use
the largest product attained by distinct labels of the original code. -/

noncomputable section
namespace SC.Gap
open EndStatement Limit Kernel Filter Asymptotics
open scoped Topology RealInnerProductSpace

private lemma offDiag_nonempty (Z : Sample 2) :
    (Finset.univ : Finset (Fin (2*Z.d+2))).offDiag.Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
  simp

def maximum (Z : Sample 2) : ℝ :=
  Finset.univ.offDiag.sup' (offDiag_nonempty Z) fun ij => ⟪Z.x ij.1, Z.x ij.2⟫

theorem maximum_spec (Z : Sample 2) : Code Z.x (maximum Z) ∧
    ∃ i j, i ≠ j ∧ ⟪Z.x i, Z.x j⟫ = maximum Z := by
  refine ⟨⟨Z.code.1, fun i j hij => ?_⟩, ?_⟩
  · exact Finset.le_sup' (s := Finset.univ.offDiag) (b := (i,j)) (fun ij => ⟪Z.x ij.1, Z.x ij.2⟫)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)
  · obtain ⟨⟨i,j⟩, hij, h⟩ := Finset.exists_mem_eq_sup' (offDiag_nonempty Z)
      (fun ij => ⟪Z.x ij.1, Z.x ij.2⟫)
    exact ⟨i, j, (Finset.mem_offDiag.mp hij).2.2, h.symm⟩

lemma maximum_le (Z : Sample 2) : maximum Z ≤ Z.s := by
  obtain ⟨i,j,hij,h⟩ := (maximum_spec Z).2
  exact h ▸ Z.code.2 i j hij

lemma rho_le_maximum (Z : Sample 2) : ρ Z.d (2*Z.d+2) ≤ maximum Z :=
  rho_le (by omega) ⟨Z.x, (maximum_spec Z).1⟩

lemma valid_maximum : ValidGap (fun Z => maximum Z - base Z.d) where
  code Z := by rw [add_sub_cancel]; exact (maximum_spec Z).1
  le Z := sub_le_sub_right (maximum_le Z) _

variable {X : ℕ → Sample 2} {A K : Op}

theorem mixed_max (hg : Regime X 1) (hl : TraceLoss X A K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 - tr K - ε ≤
      1/2*((X n).d+1:ℝ)*(X n).d*(maximum (X n) - 1/((X n).d+2:ℝ)) + hsSq ((X n).A - A) :=
  valid_maximum.mixed hg hl ε he

theorem second_order_max (hg : Regime X 1) (hl : TraceLoss X A K)
    (ha : Strong (fun n => (X n).A) A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 2*(1 - tr K) - ε ≤
      ((X n).d+1:ℝ)*(X n).d*(maximum (X n) - 1/((X n).d+2:ℝ)) :=
  valid_maximum.second_order hg hl ha ε he

def SmallMaximum (X : ℕ → Sample 2) : Prop :=
  (fun n => maximum (X n) - base (X n).d) =o[atTop] (fun n => 1/((X n).d+1:ℝ)^2)

theorem trace_max (hg : Regime X 1) (hs : SmallMaximum X) :
    Tendsto (fun n => tr (X n).K) atTop (𝓝 1) :=
  valid_maximum.trace_tendsto hg hs

theorem mixed_loss_max (hg : Regime X 1) (hl : TraceLoss X A K) (hs : SmallMaximum X) :
    Tendsto (fun n => hsSq ((X n).A-A)) atTop (𝓝 (1-tr K)) :=
  ((trace_max hg hs).sub hl).congr fun _ => sub_sub_cancel _ _

theorem strong_max_iff (hg : Regime X 1) (hl : TraceLoss X A K) (hs : SmallMaximum X) :
    Strong (fun n => (X n).A) A ↔ tr K = 1 :=
  strong_iff_of_trace hl (trace_max hg hs)

/-- Optimality of the vectors, independently of the recorded ceiling. -/
def OptimalMaximum (X : ℕ → Sample 2) : Prop :=
  ∀ᶠ n in atTop, maximum (X n) = ρ (X n).d (2*(X n).d+2)

theorem optimal_maximum_small (hd : Tendsto (fun n => (X n).d) atTop atTop)
    (ho : OptimalMaximum X) : SmallMaximum X := by
  refine (optimum_rate.comp_tendsto hd).congr' ?_ EventuallyEq.rfl
  filter_upwards [ho] with n hn
  rw [hn]
  rfl

theorem optimal_small_max (hd : Tendsto (fun n => (X n).d) atTop atTop) (ho : Optimal X) :
    SmallMaximum X := by
  apply optimal_maximum_small hd
  filter_upwards [ho] with n hn
  exact le_antisymm ((maximum_le _).trans_eq hn) (rho_le_maximum _)

end SC.Gap
