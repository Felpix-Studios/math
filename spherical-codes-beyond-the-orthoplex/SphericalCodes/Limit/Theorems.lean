import SphericalCodes.Bounds.Limits
import SphericalCodes.Kernel.Admissible
import SphericalCodes.Limit.Prepare
import SphericalCodes.Limit.Forward
import SphericalCodes.Limit.Projection
import SphericalCodes.Recovery.Minimum
import SphericalCodes.Repeat.Strong

/-! # The limit problem, including attainment -/

noncomputable section
namespace SC.Limit
open EndStatement Kernel Filter
open scoped Topology

def costs (h : ℕ) := {c : ℝ | ∃ D A K, Admissible h c D A K}

theorem minimum (h : ℕ) (hh : 1 ≤ h) : IsLeast (costs h) (Fixed.kappa h) := by
  obtain ⟨X,hX⟩ := optimal_samples hh
  obtain ⟨_,_,D,A,K,_,_,hc⟩ := limit hh (.inr rfl) hX
  exact ⟨⟨D,A,K,hc.admissible⟩,fun _ ⟨_,_,_,ha⟩ => ha.kappa_le⟩

/-- The same cost set written with actual L² kernels and one common
exceptional null set for the four sign choices. -/
theorem kernel_costs (h : ℕ) :
    costs h = {c : ℝ | ∃ d a k, KernelTriple h c d a k} := by
  ext c
  constructor
  · rintro ⟨D,A,K,p⟩
    obtain ⟨d,a,k,_,_,_,q⟩ := (admissible_iff ..).mp p
    exact ⟨d,a,k,q⟩
  · rintro ⟨d,a,k,q⟩
    exact ⟨_,_,_,(kernel_iff ..).mpr q⟩

/-- The projection comes from the input code even when its labels or its
ceiling vary with the dimension. -/
theorem from_codes {h k : ℕ} (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h)
    (d : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ i, Fin (2*d i+k) → Space (d i))
    (c : ℝ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun i => d i * s i) atTop (𝓝 c))
    (hx : ∀ᶠ i in atTop, Code (x i) (s i)) :
    ∃ (X : ℕ → Sample k) (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m))
      (D A K : Op), (∀ᶠ i in atTop, ∃ (hc : Code (x i) (s i)) (m b : ℕ)
        (q : Pairing (x i) (Real.sqrt (d i))⁻¹ m b) (Y : Projected q (s i)),
        X i = ⟨d i,s i,x i,hc,m,b,q,Y⟩) ∧
      StrictMono φ ∧ Converges (subsequence X φ p) D A K ∧
        Conclusion (subsequence X φ p) h c D A K := by
  obtain ⟨X,hX,hx'⟩ := prepare_sequence (by omega : 0 < k) d s x hd hs hx
  obtain ⟨φ,p,D,A,K,hφ,hc,he⟩ := limit hh hk hX
  exact ⟨X,φ,p,D,A,K,hx',hφ,hc,he⟩

/-- The compactness and recovery assertions, quantified over both
parities. Preparation from unpaired input is proved in from_codes. -/
def Theorem_6_1 : Prop :=
  ∀ h : ℕ, 1 ≤ h → IsLeast (costs h) (Fixed.kappa h) ∧
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h-1)) atTop (𝓝 (Fixed.kappa h)) ∧
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h)) atTop (𝓝 (Fixed.kappa h)) ∧
    ∀ k : ℕ, (k = 2*h-1 ∨ k = 2*h) → ∀ c : ℝ,
      (∀ X : ℕ → Sample k, Regime X c →
        (∃ (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m)) (D A K : Op),
          StrictMono φ ∧ Converges (subsequence X φ p) D A K ∧
          Conclusion (subsequence X φ p) h c D A K) ∧
        ∀ D A K, Converges X D A K → Conclusion X h c D A K) ∧
      ∀ D A K, Admissible h c D A K →
        ∃ X : ℕ → Sample k, (∀ᶠ n in atTop, (X n).d = n) ∧ Regime X c ∧
          Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) A ∧
          Strong (fun n => (X n).K) K

theorem limit_and_recovery : Theorem_6_1 := by
  intro h hh
  refine ⟨minimum h hh,(common_limits hh).1,(common_limits hh).2,fun k hk c => ?_⟩
  exact ⟨fun X hr => ⟨limit hh hk hr,fun _ _ _ => forward hh hk hr⟩,
    fun _ _ _ => Repeat.strong h k hh hk⟩

end SC.Limit
