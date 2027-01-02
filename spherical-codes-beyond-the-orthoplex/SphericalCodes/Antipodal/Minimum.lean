import SphericalCodes.Antipodal.Recovery
import SphericalCodes.Capacity.KernelExamples

/-!
# When do antipodal codes give the fixed-excess constant?

The absolute-product problem on d+h directions has an attained limit
problem of its own. Its costs are precisely those obtained by setting
both center blocks to zero. This gives the equivalence in Section 12
without assuming that either unrestricted or antipodal optimizers are
unique.
-/

noncomputable section
namespace SC.Antipodal
open EndStatement Kernel Filter Spectral
open scoped Topology

def optimum (d n : ℕ) := sInf {t | Directions d n t}
def costs (h : ℕ) := {c : ℝ | ∃ D, Admissible h c D 0 0}
def constant (h : ℕ) := sInf (costs h)

variable {d n h : ℕ} {s : ℝ}

lemma optimum_le (hn : 2 ≤ n) (hs : Directions d n s) : optimum d n ≤ s := by
  refine csInf_le (s := {t | Directions d n t}) ⟨0,?_⟩ hs
  rintro _ ⟨x,_,hx⟩
  exact (abs_nonneg _).trans (hx ⟨0,by omega⟩ ⟨1,hn⟩ (by simp))

lemma directions_of_lt (hd : 0 < d) (hs : optimum d n < s) : Directions d n s := by
  obtain ⟨x,hx⟩ := feasible_one (n := n) hd
  have hu : Directions d n 1 := ⟨x,hx.1,fun i j _ => code_abs hx i j⟩
  obtain ⟨t,ht,h⟩ := exists_lt_of_csInf_lt (s := {t | Directions d n t}) ⟨_,hu⟩ hs
  exact Directions.mono ht le_rfl h.le

lemma constant_le (hs : s ∈ costs h) : constant h ≤ s := by
  refine csInf_le (s := costs h) ⟨0,?_⟩ hs
  rintro _ ⟨D,ha⟩
  exact ha.nonneg

/-- A bound that recurs infinitely often gives a feasible cost. -/
lemma frequent (hh : 1 ≤ h) (hs : ∃ᶠ d : ℕ in atTop, (d:ℝ) * optimum d (d+h) < s) :
    s ∈ costs h := by
  have hx (n : ℕ) : ∃ d : ℕ, n < d ∧ (d:ℝ) * optimum d (d+h) < s :=
    ((eventually_gt_atTop n).and_frequently hs).exists
  choose f hf hu using hx
  have htop : Tendsto f atTop atTop := tendsto_atTop_mono (fun n => (hf n).le) tendsto_id
  have hp (n : ℕ) : 0 < (f n:ℝ) := Nat.cast_pos.mpr (by have := hf n; omega)
  refine forward hh f (fun n => s/(f n:ℝ)) htop ?_ (.of_forall fun n => ?_)
  · exact tendsto_const_nhds.congr fun n => (mul_div_cancel₀ s (hp n).ne').symm
  · exact directions_of_lt (Nat.cast_pos.mp (hp n)) ((lt_div_iff₀' (hp n)).mpr (hu n))

theorem limit (hh : 1 ≤ h) :
    Tendsto (fun d : ℕ => (d:ℝ)*optimum d (d+h)) atTop (𝓝 (constant h)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨s,hs,hb'⟩ := exists_between hb
    by_contra hf
    exact hb'.not_ge (constant_le (frequent hh ((not_eventually.mp hf).mono fun d hd =>
      lt_of_le_of_lt (le_of_not_gt hd) hs)))
  · have he : (costs h).Nonempty := ⟨_,_,Capacity.intervals_admissible hh⟩
    obtain ⟨c,⟨D,ha⟩,hc⟩ := exists_lt_of_csInf_lt he hb
    obtain ⟨r,hr,hr'⟩ := exists_between hc
    filter_upwards [eventually_ge_atTop 2,recover hh ha (r-c) (sub_pos.mpr hr)] with d hd hd'
    have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hl := optimum_le (by omega : 2 ≤ d+h) hd'
    rw [add_sub_cancel] at hl
    exact ((le_div_iff₀' hp).mp hl).trans_lt hr'

theorem minimum (hh : 1 ≤ h) : IsLeast (costs h) (constant h) := by
  let s (d : ℕ) := optimum d (d+h) + 1/(d:ℝ)^2
  refine ⟨forward hh id s tendsto_id ?_ ?_,fun _ => constant_le⟩
  · have ht : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := (limit hh).add ht
    rw [add_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    simp only [s,id,mul_add]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact directions_of_lt hd (lt_add_of_pos_right _ (by positivity))

theorem comparison (hh : 1 ≤ h) : Fixed.kappa h ≤ constant h ∧
    (Fixed.kappa h = constant h ↔ ∃ D, Admissible h (Fixed.kappa h) D 0 0) := by
  obtain ⟨D,ha⟩ := (minimum hh).1
  refine ⟨ha.kappa_le,fun he => ⟨D,he.symm ▸ ha⟩,fun ht => ?_⟩
  exact le_antisymm ha.kappa_le (constant_le ht)

end SC.Antipodal
