import SphericalCodes.Kernel.Representation

/-!
# Equivalence of the operator and kernel formulations

Every Hilbert–Schmidt operator has a unique square-integrable kernel.
This identification preserves the two inner products, weak and strong
convergence, and all pointwise upper bounds in the limit problem.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {A B : Op} {a b : Square}

theorem Represents.pair (ha : Represents A a) (hb : Represents B b) :
    pairing A B = ⟪a,b⟫ := by
  rw [pairing,ha.hsSq_eq,hb.hsSq_eq,(ha.sub hb).hsSq_eq,norm_sub_sq_real]
  ring

lemma Represents.strong_iff {F : ℕ → Op} {w : ℕ → Square}
    (h : ∀ n, Represents (F n) (w n)) (hb : Represents B b) :
    Strong F B ↔ Tendsto w atTop (𝓝 b) := by
  rw [Strong,tendsto_iff_norm_sub_tendsto_zero (f := w)]
  simp only [(fun n => ((h n).sub hb).norm)]

theorem HS.represents (hb : HS B) : ∃! b : Square, Represents B b := by
  let U := fun n => P n * B * P n
  let v := fun n : ℕ => ∑ i, ∑ j, compress n B i j • tensor (e n i) (e n j)
  have h (n : ℕ) : Represents (U n) (v n) := by
    unfold U
    rw [← lift_compress]
    exact represents_lift _
  have hc : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((show Tendsto (fun n => hs (U n - B)) atTop (𝓝 0) from hb.strong).eventually_lt_const
        (half_pos he))
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm,← ((h m).sub (h n)).norm,
      show U m - U n = U m - B - (U n - B) by abel]
    exact (hs_sub_le ((h m).hs.sub hb) ((h n).hs.sub hb)).trans_lt
      (by linarith [hN m hm,hN n hn])
  obtain ⟨b,ht⟩ := cauchySeq_tendsto_of_complete hc
  have hu : Tendsto U atTop (𝓝 B) := hb.strong.op hb (Eventually.of_forall fun n => (h n).hs)
  have hr : Represents B b := by
    intro f g
    have ht' : Tendsto (fun n => ⟪f,U n g⟫) atTop (𝓝 ⟪f,B g⟫) :=
      (show Continuous (fun T : Op => ⟪f,T g⟫) by fun_prop).continuousAt.tendsto.comp hu
    refine tendsto_nhds_unique ht' ?_
    exact (tendsto_const_nhds.inner ht).congr fun n => (h n f g).symm
  exact ⟨b,hr,fun _ h' => h'.unique hr⟩

lemma Represents.weak_iff {F : ℕ → Op} {w : ℕ → Square}
    (h : ∀ n, Represents (F n) (w n)) (hb : Represents B b) :
    Weak F B ↔ ∀ z : Square, Tendsto (fun n => ⟪w n,z⟫) atTop (𝓝 ⟪b,z⟫) := by
  constructor
  · intro hw z
    simpa only [fun n => (h n).pair (represents_op z),hb.pair (represents_op z)]
      using hw _ (represents_op z).hs
  · intro hw T hT
    obtain ⟨z,hz,_⟩ := hT.represents
    simp only [fun n => (h n).pair hz,hb.pair hz]
    exact hw z

theorem bounded_iff (A : Op) : Bounded A ↔ ∃ w : Square, Represents A w ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.prod μ, |w z| ≤ C := by
  constructor
  · intro h
    obtain ⟨w,hw,_⟩ := h.hs.represents
    obtain ⟨C,hC,hb⟩ := h
    exact ⟨w,hw,C,hC,(hw.bound_ae C).mp hb⟩
  · rintro ⟨w,hw,C,hC,hb⟩
    exact ⟨C,hC,(hw.bound_ae C).mpr hb⟩

end SC.Kernel
