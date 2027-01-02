import SphericalCodes.Compactness.Theorems
import SphericalCodes.Limit.Clipping

/-! # Common compactness for the actual projected code matrices -/

noncomputable section
namespace SC.Limit
open Kernel Filter
open scoped Topology

variable {k : ℕ} {X : ℕ → Sample k} {c : ℝ}

def subsequence (X : ℕ → Sample k) (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m)) :
    ℕ → Sample k := fun n => (X (φ n)).relabel (p n)

lemma Regime.subseq (hr : Regime X c) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m)) : Regime (subsequence X φ p) c :=
  ⟨hr.dim.comp hφ.tendsto_atTop,hr.scale.comp hφ.tendsto_atTop⟩

theorem compact (hr : Regime X c) (hp : 0 < k) :
    ∃ (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m)) (D A K : Op),
      StrictMono φ ∧ Converges (subsequence X φ p) D A K := by
  have hev := (hr.s_pos hp).and ((hr.ms hp).eventually_le_const (lt_add_one c))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let Y (n : ℕ) := X (n+N)
  have hc := hr.nonneg hp
  have hb (n : ℕ) (t : Part) (i j : Fin (Y n).m) :
      (Y n).m * |(Y n).cut t i j| ≤ 2*(c+1) := by
    have h := hN (n+N) (by omega)
    refine (mul_le_mul_of_nonneg_left ((Y n).cut_le h.1 t i j) (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 (by norm_num)
  obtain ⟨p,ψ,L,hψ,hL⟩ := Compactness.simultaneous (fun n => (Y n).m)
    (fun n => (Y n).cut) _ (by positivity) hb
  let φ := fun n => ψ n + N
  let σ := fun n => p (ψ n)
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right (hψ hij) N
  let Z := subsequence X φ σ
  have hz : Regime Z c := hr.subseq hφ σ
  have ht (t : Part) : Tendsto (fun n => lift ((Z n).raw t)) atTop (𝓝 (L t)) := by
    refine (hz.cut_iff hp t _).mp ((hL t).congr fun n => ?_)
    exact congrArg (fun B : Mat (Y (ψ n)).m => lift B) ((Y (ψ n)).cut_relabel (σ n) t).symm
  exact ⟨φ,σ,_,_,_,hφ,ht .diff,ht .mixed,ht .center⟩

end SC.Limit
