import SphericalCodes.Sharpness.Five
import SphericalCodes.Sharpness.Sample
import SphericalCodes.Sharpness.Limits

/-!
# Sharpness of the second-order gap

Take a scaled Paley pair of order five and subdivide every cell into
n + 4 equal parts. This gives dimension 5n + 19 and the exact
ceiling 1 / (5n + 19 + 2t). The three operator limits are independent
of the number of subdivisions.
-/

noncomputable section
namespace SC.Sharpness
open Constructions Reciprocal Limit Filter
open Kernel hiding H Admissible
open scoped RealInnerProductSpace Topology

variable {t : ℝ} {V : Mat 5}

private lemma trace_center (hv : Admissible V (2*t/5)) : tr (centerOp V) = t := by
  have hp := (H_psd hv.symm).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [centerOp,← lift_smul,(tr_lift hp).2,Matrix.trace_smul]
  simp [Matrix.trace,hv.hdiag]
  ring

private lemma repeat_sample (ht : 0 ≤ t) (hu : t ≤ 1) (hv : Admissible V (2*t/5))
    {n d m : ℕ} (hn : 0 < n) (hd : 16 ≤ d) (he : m = 5*n) (hm : m = d+1) :
    let r := (m:ℝ) / (d + 2*t)
    ∃ Z : Sample 2, Z.d = d ∧ Z.s = 1 / (d + 2*t) ∧
      Z.D = (1-r) • P m + r • defectOp V ∧ Z.A = r • mixedOp V ∧
      Z.K = r • centerOp V ∧ ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = Z.s := by
  subst m
  have h : Admissible (expand n V) (2*t/(↑(5*n:ℕ):ℝ)) := by
    rw [Nat.cast_mul,div_mul_eq_div_div]
    norm_num
    exact expand_admissible hn hv
  have hg : lift (avg (Fin (5*n))) = lift (avg (Fin 5)) := by
    rw [← expand_avg,lift_expand hn]
  simpa only [defectOp,centerOp,mixedOp,expand_H hn hv.symm,hg,lift_expand hn] using
    realize hm hd ht hu h

theorem sharpness (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ (X : ℕ → Sample 2) (D A K : Op), Regime X 1 ∧ HS D ∧ HS A ∧ HS K ∧ tr K = t ∧
      Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) A ∧
      Strong (fun n => (X n).K) K ∧
      Tendsto (fun n => ((X n).d + 1 : ℝ) * (X n).d *
        ((X n).s - 1 / ((X n).d + 2 : ℝ))) atTop (𝓝 (2*(1-t))) ∧
      ∀ n, ∃ i j, i ≠ j ∧ ⟪(X n).x i,(X n).x j⟫ = (X n).s := by
  obtain ⟨V,hv⟩ := five ht hu
  let d (n : ℕ) := 5*n + 19
  let m (n : ℕ) := 5*(n + 4)
  have hm (n) : m n = d n + 1 := by unfold m d; omega
  have hd : Tendsto d atTop atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [eventually_ge_atTop b] with n hn
    unfold d
    omega
  choose X hxd hxs hxD hxA hxK hxatt using fun n : ℕ =>
    repeat_sample ht hu hv (m := m n) (n := n+4) (by omega) (by unfold d; omega) rfl (hm n)
  have hc : HS (centerOp V) := (lift_fin _).hs.smul _
  have hb : HS (mixedOp V) := (lift_fin _).hs.smul _
  have ha : HS (defectOp V) := (lift_fin _).hs.sub hc
  obtain ⟨hr,hs,hg⟩ := normalization hd ht
  refine ⟨X,defectOp V,mixedOp V,centerOp V,⟨?_,?_⟩,ha,hb,hc,trace_center hv,?_,?_,?_,?_,hxatt⟩
  · simpa only [hxd] using hd
  · simpa only [hxd,hxs] using hs
  · simp only [hxD]
    exact defect_strong ha hd hm ht (fun _ => rfl)
  · simp only [hxA,hm,Nat.cast_add,Nat.cast_one]
    exact scalar_strong hb hr
  · simp only [hxK,hm,Nat.cast_add,Nat.cast_one]
    exact scalar_strong hc hr
  · simpa only [hxd,hxs] using hg

end SC.Sharpness
