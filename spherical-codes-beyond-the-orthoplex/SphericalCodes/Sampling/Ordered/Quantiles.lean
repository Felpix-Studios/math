import SphericalCodes.Sampling.Ordered.Distribution
import SphericalCodes.Kernel.Density

/-!
# Controlling the sorted coordinates

Bracket each sorted point by two consecutive cutoffs of a fixed grid.
Below the left cutoff there are at most i points. Up to the right cutoff
there are at least i+1. These inequalities allow ties.
-/

noncomputable section
namespace SC.Sampling.Ordered
open Kernel MeasureTheory Filter Set
open scoped Topology

variable {n k : ℕ}

def sorted (x : Fin n → ℝ) := x ∘ Tuple.sort x

def Tracks (x : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∀ i, sorted x i ∈ Ioc (0:ℝ) 1 ∧ ∀ u ∈ cell i, dist u (sorted x i) < δ

private lemma count_sorted (t : ℝ) (x : Fin n → ℝ) :
    hits t x = ((Finset.univ.filter fun i => sorted x i ∈ Ioc (0:ℝ) t).card : ℝ) := by
  classical
  unfold hits
  rw [← Equiv.sum_comp (Tuple.sort x) (fun i => (Ioc 0 t).indicator (fun _ => (1:ℝ)) (x i))]
  simp only [indicator, Finset.sum_boole, sorted, Function.comp_apply]
  congr!

private lemma below {x : Fin n → ℝ} {t : ℝ} {i : Fin n} (hi : t < sorted x i) :
    hits t x ≤ (i:ℝ) := by
  rw [count_sorted]
  apply Nat.cast_le.mpr
  rw [← Fin.card_Iio]
  refine Finset.card_le_card fun j hj => Finset.mem_Iio.mpr ?_
  by_contra! h
  have hle : sorted x i ≤ sorted x j := Tuple.monotone_sort x h
  exact (not_le.mpr hi) (hle.trans (Finset.mem_filter.mp hj).2.2)

private lemma above {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioc (0:ℝ) 1)
    {t : ℝ} {i : Fin n} (hi : sorted x i ≤ t) : (i:ℝ) + 1 ≤ hits t x := by
  rw [count_sorted,← Nat.cast_one (R := ℝ),← Nat.cast_add]
  apply Nat.cast_le.mpr
  rw [← Fin.card_Iic]
  refine Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  have hle : sorted x j ≤ sorted x i := Tuple.monotone_sort x (Finset.mem_Iic.mp hj)
  exact ⟨(hx _).1,hle.trans hi⟩

private lemma bracket {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioc (0:ℝ) 1)
    {δ : ℝ} (hk : 0 < k) (hd : 1/(k:ℝ) < δ/2)
    (h : ∀ j : Fin (k+1), |hits ((j:ℝ)/k) x - n * ((j:ℝ)/k)| < n * (δ/2)) :
    Tracks x δ := by
  intro i
  have hi : sorted x i ∈ Ioc (0:ℝ) 1 := hx _
  refine ⟨hi, fun u hu => ?_⟩
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨r,hr⟩ := cell_exists hk hi
  let a := (r:ℝ)/k
  let b := ((r:ℝ)+1)/k
  have hlo : |hits a x - n * a| < n * (δ/2) := h r.castSucc
  have hhi : |hits b x - n * b| < n * (δ/2) := by
    simpa [b] using h r.succ
  have h1 : a - δ/2 < (i:ℝ)/n := by
    apply (lt_div_iff₀ hn).mpr
    linarith only [(abs_lt.mp hlo).1,below hr.1]
  have h2 : ((i:ℝ)+1)/n < b + δ/2 := by
    apply (div_lt_iff₀ hn).mpr
    linarith only [(abs_lt.mp hhi).2,above hx hr.2]
  have hab : b - a < δ/2 := by
    simpa only [b,a,← sub_div,add_sub_cancel_left] using hd
  change a < sorted x i ∧ sorted x i ≤ b at hr
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h1,h2,hab,hr.1,hr.2,hu.1,hu.2]

theorem quantiles {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (law n).real {x | ¬ Tracks x δ}) atTop (𝓝 0) := by
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hd)))).exists
  let bad (j : Fin (k+1)) (n : ℕ) : Set (Fin n → ℝ) :=
    {x | n * (δ/2) ≤ |hits ((j:ℝ)/k) x - n * ((j:ℝ)/k)|}
  have hj (j : Fin (k+1)) : (j:ℝ)/k ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < k)).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_
    (union_limit bad (fun j => empirical (hj j) (half_pos hd)))
  intro n
  apply ENNReal.toReal_mono (measure_ne_top (law n) _)
  apply measure_mono_ae
  have hmem : ∀ᵐ x ∂law n, ∀ i, x i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (coord i).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂μ, y ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with x hx
  intro h
  by_contra hc
  exact h (bracket hx hk hk' fun j => lt_of_not_ge fun hj => hc (mem_iUnion.mpr ⟨j,hj⟩))

end SC.Sampling.Ordered
