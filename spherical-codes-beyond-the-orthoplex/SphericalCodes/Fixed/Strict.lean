import SphericalCodes.Fixed.Limits
import SphericalCodes.Fixed.Transfer

/-!
# Strictness of the paired limit for h ≥ 2

If c approaches √h, the mixed symmetry forces the Gram K to tend to
zero in mean square. The projection test would then force the centered
tensor squares to have vanishing Gram. Their norm is at least one.
-/

noncomputable section
open scoped RealInnerProductSpace Classical Topology
open Finset Filter
namespace SC.Fixed

namespace Table.Frame
open Error

variable {h : ℕ} {c : ℝ} {T : Table h c} (F : T.Frame h)

private lemma inside (hf : F.Null) (hh : 2 ≤ h) (hc : 0 < c) (hg : 0 < gap h c) :
    T.E2 (fun i j => |F.P i j ^ 2 - h|) ≤
      (support h c + (M c ^ 2 + h) * Real.sqrt (boundK h c)) / c := by
  have hk : T.E2 (fun i j => |T.K i j|) ≤ Real.sqrt (boundK h c) := by
    apply Real.le_sqrt_of_sq_le
    refine (T.sq_E2 _).trans ?_
    simp only [sq_abs]
    rw [boundK,le_div_iff₀ (by positivity : 0 < gap h c ^ 2)]
    exact (T.K_bound hc.le hg).trans (F.B_bound hf hh hc.le)
  have hp (i j : T.I) : c * |F.P i j ^ 2 - h| ≤
      T.H i j * |F.P i j ^ 2 - h| + (M c ^ 2 + h) * |T.K i j| := by
    have hx : |F.P i j ^ 2 - h| ≤ M c ^ 2 + h := by
      have hs := sq_le_sq.mpr ((F.P_abs hf hc.le i j).trans (le_abs_self _))
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (M c),Nat.cast_nonneg (α := ℝ) h]
    have ht := mul_le_mul (le_abs_self (T.K i j)) hx (abs_nonneg _) (abs_nonneg _)
    unfold H
    linarith
  rw [le_div_iff₀ hc,mul_comm,← T.scale₂]
  refine (T.mono₂ hp).trans ?_
  rw [T.add₂,T.scale₂]
  exact add_le_add (F.support_bound hf hc.le) (mul_le_mul_of_nonneg_left hk (by positivity))

lemma obstruction (hf : F.Null) (hh : 2 ≤ h) (hc : 0 < c) (hg : 0 < gap h c) :
    1 ≤ final h c := by
  let N := M c ^ 2 + 2*M c + h
  have hn : 0 ≤ N := by unfold N M; positivity
  let f i := |F.l i - h|
  have hp (i j : T.I) : F.R i j ^ 2 ≤ N * (|F.P i j ^ 2 - h| + f i + f j) := by
    have hs := sq_le_sq.mpr ((F.P_abs hf hc.le i j).trans (le_abs_self _))
    have ha : |F.R i j| ≤ N := by
      unfold R N
      rw [abs_le]
      constructor <;> linarith [F.l_le hf hc.le i, F.l_le hf hc.le j,
        F.l_nonneg i,F.l_nonneg j,Nat.cast_nonneg (α := ℝ) h,sq_nonneg (M c),
        sq_nonneg (F.P i j)]
    have hb : |F.R i j| ≤ |F.P i j ^ 2 - h| + f i + f j := by
      have he : F.R i j = F.P i j ^ 2 - h - (F.l i - h) - (F.l j - h) := by
        unfold R; ring
      rw [he]
      exact (abs_sub ..).trans (add_le_add_left (abs_sub ..) _)
    rw [← sq_abs,sq]
    exact mul_le_mul ha hb (abs_nonneg _) hn
  have hu : T.E2 (fun i _ => f i) ≤ Error.length h c :=
    (T.mono (fun i => T.const_le (abs_nonneg (F.l i - h)))).trans
      (F.length_bound hf (by omega) hc.le)
  have hv : T.E2 (fun _ j => f j) ≤ Error.length h c :=
    (T.swap (fun i _ => f i)).le.trans hu
  refine (F.R_lower hh).trans ((T.mono₂ hp).trans ?_)
  rw [T.scale₂,T.add₂,T.add₂]
  exact mul_le_mul_of_nonneg_left (by linarith [F.inside hf hh hc hg]) hn

end Table.Frame

theorem kappa_strict {h : ℕ} (hh : 2 ≤ h) : Real.sqrt h < kappa h := by
  have hp : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < h))
  have hg : ContinuousAt (Table.Error.gap h) (Real.sqrt h) := by unfold Table.Error.gap; fun_prop
  have ha := hg.eventually (lt_mem_nhds (Table.Error.gap_pos h))
  have hb := (Table.Error.continuous hh).eventually (gt_mem_nhds
    (show Table.Error.final h (Real.sqrt h) < 1 by rw [Table.Error.final_zero]; norm_num))
  have he : ∀ᶠ c : ℝ in 𝓝 (Real.sqrt h), c ∉ costs h := by
    filter_upwards [ha,hb,lt_mem_nhds hp] with c hgap hlt hc
    rintro ⟨_,⟨T⟩⟩
    obtain ⟨F,hF⟩ := T.frame_exists
    exact (not_le.mpr hlt) (F.obstruction hF hh hc hgap)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  have hm : Real.sqrt h + δ ≤ kappa h := by
    refine le_csInf (s := costs h) ⟨_,trivial_table (by omega : 1 ≤ h)⟩ ?_
    intro c hc
    have hu := (show Nonempty (Table h c) from hc.2).some.lower hc.1
    by_contra! hlt
    exact hd (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu)]; linarith) hc
  exact (lt_add_of_pos_right _ hδ).trans_le hm

end SC.Fixed
