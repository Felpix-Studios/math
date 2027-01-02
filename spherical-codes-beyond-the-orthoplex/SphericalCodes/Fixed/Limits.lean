import SphericalCodes.Core.Minimum
import SphericalCodes.Fixed.Compression
import SphericalCodes.Fixed.Repeat
import SphericalCodes.Fixed.Defect

/-!
# The common constant for the two adjacent excesses

The infimum over finite tables suffices for the paired limits. Every
table gives codes in all sufficiently large dimensions. In the opposite
direction compression uses just one sufficiently accurate finite array.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Filter EndStatement
namespace SC.Fixed

def costs (h : ℕ) : Set ℝ := {c | 0 ≤ c ∧ Nonempty (Table h c)}

def kappa (h : ℕ) := sInf (costs h)

theorem trivial_table {h : ℕ} (hh : 1 ≤ h) : (h:ℝ) ∈ costs h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  refine ⟨hp.le, ⟨{
    I := Fin h
    V := Space 0
    dim := by simp [Space]
    p := fun _ => (h:ℝ)⁻¹
    pos := fun _ => inv_pos.mpr hp
    mass := by simp [hp.ne']
    x := fun _ _ => 0
    bound := ?_
  }⟩⟩
  intro i j a b
  rw [inner_zero_left]
  split
  · cases a <;> cases b <;> norm_num [sign]
  · linarith

lemma kappa_le {h : ℕ} {c : ℝ} (hc : 0 ≤ c) (ht : Nonempty (Table h c)) :
    kappa h ≤ c :=
  csInf_le (s := costs h) ⟨0,fun _ h => h.1⟩ ⟨hc,ht⟩

lemma kappa_upper {h : ℕ} (hh : 1 ≤ h) : kappa h ≤ h :=
  kappa_le (trivial_table hh).1 (trivial_table hh).2

lemma kappa_lower {h : ℕ} (hh : 1 ≤ h) : Real.sqrt h ≤ kappa h := by
  refine le_csInf (s := costs h) ⟨_,trivial_table hh⟩ ?_
  rintro c ⟨hc,⟨T⟩⟩
  exact T.lower hc

lemma kappa_one : kappa 1 = 1 := by
  have hi := kappa_lower (h := 1) le_rfl
  have hj := kappa_upper (h := 1) le_rfl
  norm_num at *
  exact le_antisymm hj hi

/-- The only input needed from the pairing and projection argument. -/
def Extraction : Prop := ∀ (h : ℕ), 1 ≤ h → ∀ c : ℝ, 0 < c →
  (∃ᶠ d : ℕ in atTop, (d:ℝ) * ρ d (2*d+2*h-1) < c) → ∀ c' : ℝ, c < c' →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ A : Approx h c' C ε, M ≤ A.m

lemma eventually_odd (ex : Extraction) {h : ℕ} (hh : 1 ≤ h)
    {b : ℝ} (hb : b < kappa h) :
    ∀ᶠ d : ℕ in atTop, b < (d:ℝ) * ρ d (2*d+2*h-1) := by
  have hk : 0 < kappa h :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hh : (0:ℝ) < h)) (kappa_lower hh)
  obtain ⟨c,hc,hck⟩ := exists_between (max_lt hb hk)
  obtain ⟨hbc,hc⟩ := max_lt_iff.mp hc
  obtain ⟨c',hcc',hc'⟩ := exists_between hck
  obtain ⟨a,ha,hak⟩ := exists_between hc'
  by_contra hf
  have hf' : ∃ᶠ d : ℕ in atTop, (d:ℝ) * ρ d (2*d+2*h-1) < c := by
    exact (not_eventually.mp hf).mono fun d hd => lt_of_le_of_lt (le_of_not_gt hd) hbc
  obtain ⟨C,hC⟩ := ex h hh c hc hf' c' hcc'
  have hp := hc.trans hcc'
  have ht := compress (h := h) (C := C) hp.le ha fun ε he => by
    obtain ⟨A,_⟩ := hC ε he 0
    exact ⟨A⟩
  exact hak.not_ge (kappa_le (hp.trans ha).le ht)

lemma eventually_even {h : ℕ} (hh : 1 ≤ h)
    {b : ℝ} (hb : kappa h < b) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ) * ρ d (2*d+2*h) < b := by
  obtain ⟨c,⟨hc,⟨T⟩⟩,hcb⟩ := exists_lt_of_csInf_lt (s := costs h) ⟨_,trivial_table hh⟩ hb
  let m := Fintype.card T.I
  obtain ⟨D,hD⟩ := exists_nat_gt (b * (2*m) / (b-c))
  filter_upwards [eventually_gt_atTop (2*m), eventually_ge_atTop D] with d hd hd'
  have hp : 0 < (d:ℝ) - 2*m := sub_pos.mpr (by exact_mod_cast hd)
  have he := (div_lt_iff₀ (sub_pos.mpr hcb)).mp
    (hD.trans_le (Nat.cast_le.mpr hd' : (D:ℝ) ≤ d))
  have hu := SC.rho_le (by omega : 2 ≤ 2*d+2*h) (T.recover hh hc hd)
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  linarith

theorem paired (ex : Extraction) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h-1)) atTop (nhds (kappa h)) ∧
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h)) atTop (nhds (kappa h)) := by
  have hm : ∀ᶠ d : ℕ in atTop, (d:ℝ) * ρ d (2*d+2*h-1) ≤ (d:ℝ) * ρ d (2*d+2*h) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact mul_le_mul_of_nonneg_left (SC.rho_mono hd (by omega) (by omega)) (Nat.cast_nonneg _)
  exact ⟨tendsto_order.mpr ⟨fun _ hb => eventually_odd ex hh hb,
    fun _ hb => hm.mp ((eventually_even hh hb).mono fun _ hd hle => hle.trans_lt hd)⟩,
    tendsto_order.mpr ⟨fun _ hb => hm.mp ((eventually_odd ex hh hb).mono
      fun _ hd hle => hd.trans_le hle), fun _ hb => eventually_even hh hb⟩⟩

end SC.Fixed
