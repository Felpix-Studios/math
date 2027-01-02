import SphericalCodes.First.Endpoint
import SphericalCodes.Compactness.Theorems

/-! # Direct passage from the finite reciprocal estimate to a first minimizer -/
noncomputable section
namespace SC.First
open Kernel Matrix Finset Filter EndStatement
open SC.Rigidity (Idx Labels s m w s_pos m_ge ms)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

structure Matching {d : ℕ} (x : Fin (2*d+2) → Space d) (σ : ℝ) where
  e : Labels d
  V : Mat (d+1)
  code : Code x σ
  lower : s d ≤ σ
  sym : V.IsSymm
  row : ∀ i, ∑ j, V i j = 0
  bound : ∀ i j, |V i j| ≤ 17600 / m d
  error : ‖gram ℝ (x ∘ e) - w d • Reciprocal.block V‖ ≤
    219000 * Real.sqrt (m d * (σ - s d))

namespace Matching
variable {d : ℕ} {x : Fin (2*d+2) → Space d} {σ : ℝ}

lemma exists_of_code (hd : 10^15 ≤ d) (hc : Code x σ)
    (ht : m d * (σ - s d) ≤ 1/10^15) : Nonempty (Matching x σ) := by
  have hs : s d ≤ σ := (Rigidity.twoExtraLower d (by omega)).trans (rho_le (by omega) ⟨x,hc⟩)
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  obtain ⟨e,V,hv,hr,hb,he⟩ := Reciprocal.stableGram hd _ (sub_nonneg.mpr hs)
    ((le_div_iff₀ hm).mpr (by rwa [mul_comm])) x (by change Code x (s d + (σ - s d)); simpa)
  exact ⟨e,V,hc,hs,hv,hr,hb,he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩

def permute (r : Matching x σ) (p : Equiv.Perm (Idx d)) : Matching x σ where
  e := (Equiv.sumCongr p p).trans r.e
  V := r.V.submatrix p p
  code := r.code
  lower := r.lower
  sym := r.sym.submatrix p
  row i := (Equiv.sum_comp p (r.V (p i))).trans (r.row _)
  bound i j := r.bound (p i) (p j)
  error := (permute_norm x r.e r.sym p).trans_le r.error

end Matching

variable {d : ℕ → ℕ} {σ : ℕ → ℝ} {x : ∀ n, Fin (2*d n+2) → Space (d n)} {V : Op}

lemma limits (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => d n * σ n) atTop (𝓝 1)) :
    Tendsto (fun n => w (d n)) atTop (𝓝 1) ∧
    Tendsto (fun n => m (d n) * (σ n - s (d n))) atTop (𝓝 0) ∧
    Tendsto (fun n => m (d n) * (σ n + s (d n))) atTop (𝓝 2) := by
  have ht : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hσ : Tendsto σ atTop (𝓝 0) := by
    refine (hs.div_atTop ht).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  have hw : Tendsto (fun n => w (d n)) atTop (𝓝 1) := by
    have hb : Tendsto (fun n => s (d n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) ht)
    simpa [w] using hb.const_sub 1
  have he : Tendsto (fun n => m (d n) * σ n) atTop (𝓝 1) := by
    simpa [m,add_mul] using hs.add hσ
  exact ⟨hw,by simpa only [mul_sub,ms,sub_self] using he.sub hw,
    by simpa only [mul_add,ms,one_add_one_eq_two] using he.add hw⟩

lemma target_continuous (a b : Bool) : Continuous (fun V => target V a b) := by
  cases a <;> cases b <;> simp [target]
  · exact continuous_correction.add continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_correction.sub continuous_id

lemma pass (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => d n * σ n) atTop (𝓝 1))
    (R : ∀ n, Matching (x n) (σ n))
    (hv : Tendsto (fun n => lift (R n).V) atTop (𝓝 V)) :
    Parameter V ∧ ∀ a b, Tendsto (fun n => deviation (x n) (R n).e a b) atTop (𝓝 (target V a b)) := by
  obtain ⟨hw,he,hu⟩ := limits hd hs
  have hall (a b : Bool) : Tendsto (fun n => deviation (x n) (R n).e a b) atTop (𝓝 (target V a b)) := by
    have h₁ := hw.smul (((target_continuous a b).tendsto V).comp hv)
    rw [one_smul] at h₁
    have h₂ : Tendsto (fun n => deviation (x n) (R n).e a b -
        w (d n) • target (lift (R n).V) a b) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h₃ := he.sqrt.const_mul 219000
      rw [Real.sqrt_zero,mul_zero] at h₃
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (deviation_bound _ _ (R n).sym a b).trans (R n).error) h₃
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h₂.add h₁
  have hupper (a : Bool) : Upper (target V a a) 2 :=
    upper_limit (hall a a) hu (Eventually.of_forall fun n =>
      deviation_upper _ _ (R n).code (R n).lower a)
  refine ⟨⟨⟨17600,by norm_num,?_⟩,?_,?_,hupper false,hupper true⟩,hall⟩
  · apply bound_limit hv (tendsto_const_nhds (x := (17600:ℝ)))
    refine Eventually.of_forall fun n => ?_
    have h := bound_lift (show 0 < d n + 1 by omega) (R n).bound
    rw [show ((d n + 1:ℕ):ℝ) = m (d n) by simp [m],
      mul_div_cancel₀ _ (zero_lt_one.trans_le (m_ge _)).ne'] at h
    exact h
  · refine tendsto_nhds_unique hv.star (hv.congr fun n => ?_)
    rw [← lift_transpose,(R n).sym.eq]
  · have h := (show Continuous (fun A : Op => A one) by fun_prop).tendsto V
    exact tendsto_nhds_unique (h.comp hv) (tendsto_const_nhds.congr fun n => (lift_row (R n).row).symm)

/-- In the stability orientation one obtains the reciprocal form directly.
The four blocks of the actual Gram, after subtracting the signed projection,
converge in operator norm on one subsequence and labelling. -/
theorem direct (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => d n * σ n) atTop (𝓝 1))
    (hx : ∀ᶠ n in atTop, Code (x n) (σ n)) :
    ∃ (φ : ℕ → ℕ) (R : ∀ n, Matching (x (φ n)) (σ (φ n))) (V : Op),
      StrictMono φ ∧ Parameter V ∧ Tendsto (fun n => lift (R n).V) atTop (𝓝 V) ∧
      ∀ a b, Tendsto (fun n => deviation (x (φ n)) (R n).e a b) atTop (𝓝 (target V a b)) := by
  have he := (limits hd hs).2.1
  have hev : ∀ᶠ n in atTop, Nonempty (Matching (x n) (σ n)) := by
    filter_upwards [hd.eventually (eventually_ge_atTop (10^15)),hx,
      he.eventually_le_const (by norm_num : (0:ℝ) < 1/10^15)] with n h₁ h₂ h₃
    exact Matching.exists_of_code h₁ h₂ h₃
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let Q (n : ℕ) := Classical.choice (hN (n+N) (by omega))
  have hb (n : ℕ) (_ : Unit) (i j : Idx (d (n+N))) :
      ((d (n+N) + 1:ℕ):ℝ) * |(Q n).V i j| ≤ 17600 := by
    rw [show ((d (n+N) + 1:ℕ):ℝ) = m (d (n+N)) by simp [m],mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (m_ge _))).mp ((Q n).bound i j)
  obtain ⟨p,ψ,A,hψ,hA⟩ := Compactness.simultaneous (fun n => d (n+N)+1)
    (fun n (_ : Unit) => (Q n).V) 17600 (by norm_num) hb
  let φ := fun n => ψ n + N
  let R := fun n => (Q (ψ n)).permute (p (ψ n))
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ h) N
  have hv : Tendsto (fun n => lift (R n).V) atTop (𝓝 (A ())) := hA ()
  obtain ⟨hp,hall⟩ := pass (d := d ∘ φ) (σ := σ ∘ φ) (x := fun n => x (φ n))
    (hd.comp hφ.tendsto_atTop) (hs.comp hφ.tendsto_atTop) R hv
  exact ⟨φ,R,_,hφ,hp,hv,hall⟩

end SC.First
