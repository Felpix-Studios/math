import SphericalCodes.Kernel.Integral

/-!
# The four inequalities on the unit square

Here the exceptional null set is common to the four choices of signs.
This gives a literal kernel formulation of admissibility and shows that
the operator tests in the compactness proof express the same condition.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter

variable {D A K : Op} {d a k : Square} {h : ℕ} {c : ℝ}

def transpose (b : Square) : Square :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap b

lemma transpose_ae (b : Square) : ∀ᵐ z ∂μ.prod μ, transpose b z = b z.swap :=
  Lp.coeFn_compMeasurePreserving b Measure.measurePreserving_swap

lemma Represents.symmetric (hd : Represents D d) :
    star D = D ↔ ∀ᵐ z ∂μ.prod μ, d z = d z.swap := by
  constructor
  · intro hD
    have ht : Represents D (transpose d) := hD ▸ hd.adjoint (transpose_ae d)
    have ht' := hd.unique ht
    refine (transpose_ae d).mono fun z hz => ?_
    exact (congrArg (fun b : Square => b z) ht').trans hz
  · exact fun he => (hd.adjoint he).unique_op hd

def EssentialBound (d : Square) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.prod μ, |d z| ≤ C

lemma Represents.bounded (hd : Represents D d) : Bounded D ↔ EssentialBound d := by
  unfold Bounded EssentialBound
  simp only [hd.bound_ae]

def Four (c : ℝ) (d a k : Square) : Prop :=
  ∀ᵐ z ∂μ.prod μ, ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 →
    k z + σ * a z.swap + τ * a z - (σ*τ) * d z ≤ c

lemma signed_ae (hd : Represents D d) (ha : Represents A a) (hk : Represents K k)
    (σ τ : ℝ) :
    Upper (K + σ • star A + τ • A - (σ*τ) • D) c ↔
      ∀ᵐ z ∂μ.prod μ, k z + σ * a z.swap + τ * a z - (σ*τ) * d z ≤ c := by
  have ht := ha.adjoint (transpose_ae a)
  rw [(((hk.add (ht.smul σ)).add (ha.smul τ)).sub (hd.smul (σ*τ))).upper_ae]
  apply eventually_congr
  filter_upwards [Lp.coeFn_sub (k + σ • transpose a + τ • a) ((σ*τ) • d),
    Lp.coeFn_add (k + σ • transpose a) (τ • a),Lp.coeFn_add k (σ • transpose a),
    Lp.coeFn_smul σ (transpose a),Lp.coeFn_smul τ a,Lp.coeFn_smul (σ*τ) d,transpose_ae a]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,h₄,h₅,h₆,Pi.smul_apply,smul_eq_mul,h₇]

lemma four_iff (hd : Represents D d) (ha : Represents A a) (hk : Represents K k) :
    (∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → Upper (K + σ • star A + τ • A - (σ*τ) • D) c) ↔
      Four c d a k := by
  simp only [signed_ae hd ha hk]
  constructor
  · intro hu
    filter_upwards [hu 1 1 (by norm_num) (by norm_num),hu 1 (-1) (by norm_num) (by norm_num),
      hu (-1) 1 (by norm_num) (by norm_num),hu (-1) (-1) (by norm_num) (by norm_num)]
      with z h₁ h₂ h₃ h₄
    intro σ τ hσ hτ
    rcases (abs_eq zero_le_one).mp hσ with rfl | rfl <;>
      rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> assumption
  · exact fun hu σ τ hσ hτ => hu.mono fun _ he => he σ τ hσ hτ

structure KernelTriple (h : ℕ) (c : ℝ) (d a k : Square) : Prop where
  bdD : EssentialBound d
  bdA : EssentialBound a
  bdK : EssentialBound k
  symD : ∀ᵐ z ∂μ.prod μ, d z = d z.swap
  symK : ∀ᵐ z ∂μ.prod μ, k z = k z.swap
  schur : ∃ P Q, Schur h (integralOp d) (integralOp a) (integralOp k) P Q
  four : Four c d a k

theorem kernel_iff (h : ℕ) (c : ℝ) (d a k : Square) :
    Admissible h c (integralOp d) (integralOp a) (integralOp k) ↔ KernelTriple h c d a k := by
  have hd := represents_op d
  have ha := represents_op a
  have hk := represents_op k
  constructor
  · intro p
    exact ⟨hd.bounded.mp p.bdD,ha.bounded.mp p.bdA,hk.bounded.mp p.bdK,
      hd.symmetric.mp p.symD,hk.symmetric.mp p.symK,p.schur,(four_iff hd ha hk).mp p.signed⟩
  · intro p
    exact ⟨hd.bounded.mpr p.bdD,ha.bounded.mpr p.bdA,hk.bounded.mpr p.bdK,
      hd.symmetric.mpr p.symD,hk.symmetric.mpr p.symK,p.schur,(four_iff hd ha hk).mpr p.four⟩

theorem admissible_iff (h : ℕ) (c : ℝ) (D A K : Op) :
    Admissible h c D A K ↔ ∃ d a k : Square, Represents D d ∧ Represents A a ∧
      Represents K k ∧ KernelTriple h c d a k := by
  constructor
  · intro p
    obtain ⟨d,hd,_⟩ := p.bdD.hs.represents
    obtain ⟨a,ha,_⟩ := p.bdA.hs.represents
    obtain ⟨k,hk,_⟩ := p.bdK.hs.represents
    refine ⟨d,a,k,hd,ha,hk,(kernel_iff ..).mp ?_⟩
    rwa [(represents_op d).unique_op hd,(represents_op a).unique_op ha,(represents_op k).unique_op hk]
  · rintro ⟨d,a,k,hd,ha,hk,p⟩
    rw [hd.unique_op (represents_op d),ha.unique_op (represents_op a),hk.unique_op (represents_op k)]
    exact (kernel_iff ..).mpr p

end SC.Kernel
