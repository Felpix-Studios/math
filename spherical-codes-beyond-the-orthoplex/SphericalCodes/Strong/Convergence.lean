import SphericalCodes.Strong.Envelope

/-!
# Equality in the upper bound on the squared norms

The upper bounds converge strongly to the constant kernel minus
the limiting center block. Equality in their squared norms gives
strong convergence of D. For the absolute mixed block the same
conclusion follows when the center traces tend to one.
-/

noncomputable section
open scoped Topology
open Filter SC.Kernel
namespace SC.Limit

variable {k : ℕ} {X : ℕ → Sample k} {D A K : Op}

lemma strong_envelope (hm : ∀ᶠ n in atTop, 0 < (X n).m)
    (hc : Tendsto (fun n => (X n).m * (X n).s) atTop (𝓝 1))
    (he : Tendsto (fun n => hs (X n).err) atTop (𝓝 0)) (hf : HS K)
    (hk : Strong (fun n => (X n).K) K) :
    Strong (fun n => (X n).envelope) (J-K) := by
  have ht : Tendsto (fun n =>
      (|((X n).m:ℝ)*(X n).s - 1| * hs J + hs (X n).err) + hs ((X n).K-K))
      atTop (𝓝 0) := by
    simpa using ((((hc.sub_const 1).abs.mul_const (hs J)).add he).add hk)
  refine squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _) ?_ ht
  filter_upwards [hm] with n hn
  let Z := X n
  let a : ℝ := Z.m * Z.s - 1
  have h : Z.envelope - (J-K) = (a • J + Z.err) - (Z.K-K) := by
    rw [Z.envelope_eq hn]
    unfold a
    rw [sub_smul,one_smul]
    abel
  have herr : HS Z.err := (lift_fin _).hs
  have hK : HS Z.K := (lift_fin _).hs
  rw [h]
  refine (hs_sub_le ((hs_J.smul a).add herr) (hK.sub hf)).trans ?_
  exact add_le_add_left ((hs_add_le (hs_J.smul a) herr).trans
    (add_le_add_left (hs_smul_le hs_J a) _)) _

lemma envelope_D (hpos : ∀ᶠ n in atTop, 0 < (X n).s)
    (he : Strong (fun n => (X n).envelope) (J-K))
    (ha : Admissible 1 1 D A K) (hw : Weak (fun n => (X n).D) D)
    (hd : hsSq D = hsSq (J-K)) : Strong (fun n => (X n).D) D := by
  have hu := hsSq_of_strong he (hs_J.sub ha.bdK.hs) (fun _ => (lift_fin _).hs)
  rw [← hd] at hu
  exact strong_of_upper hw ha.bdD.hs (fun _ => (lift_fin _).hs) hu
    (hpos.mono fun n hn => (X n).D_upper hn.le)

lemma envelope_absA (hpos : ∀ᶠ n in atTop, 0 < (X n).s)
    (he : Strong (fun n => (X n).envelope) (J-K))
    (ha : Admissible 1 1 D A K) (hw : Weak (fun n => (X n).A) A)
    (hA : hsSq A + 1 - tr K = hsSq (J-K)) (hl : TraceLoss X A K)
    (ht : Tendsto (fun n => tr (X n).K) atTop (𝓝 1)) :
    Strong (fun n => (X n).absA) (J-K) := by
  have hf : ∀ n, HS (X n).envelope := fun _ => (lift_fin _).hs
  have hg : ∀ n, HS (X n).absA := fun _ => (lift_fin _).hs
  have hd : Tendsto (fun n => hsSq ((X n).A - A)) atTop (𝓝 (1-tr K)) := by
    simpa only [sub_sub_cancel] using ht.sub hl
  have hm := hsSq_of_distance hw ha.bdA.hs hd
  have hu := hsSq_of_strong he (hs_J.sub ha.bdK.hs) hf
  have hzero := hu.sub hm
  rw [← hA, show hsSq A + 1 - tr K - (hsSq A + (1 - tr K)) = 0 by ring] at hzero
  refine strong_trans he ?_ (hs_J.sub ha.bdK.hs) hf hg
  have h := squeeze_zero' (Eventually.of_forall fun n => hsSq_nonneg ((hg n).sub (hf n)))
    (hpos.mono fun n hn => (X n).absA_distance hn.le) hzero
  simpa only [hs, Real.sqrt_zero] using h.sqrt

/-- The exact criterion for strong convergence of the mixed block. -/
theorem strong_A_iff (hf : HS A) (hl : TraceLoss X A K) :
    Strong (fun n => (X n).A) A ↔ Tendsto (fun n => tr (X n).K) atTop (𝓝 (tr K)) := by
  constructor
  · intro h
    have ht : Tendsto (fun n => hsSq ((X n).A - A)) atTop (𝓝 0) := by
      have he (n : ℕ) := hs_sq ((show HS (X n).A from (lift_fin _).hs).sub hf)
      simpa only [he, zero_pow (by norm_num : 2 ≠ 0)] using
        (show Tendsto _ _ _ from h).pow 2
    simpa only [sub_add_cancel,add_zero] using (show Tendsto _ _ _ from hl).add ht
  · intro h
    have ht := h.sub hl
    simpa only [Strong,hs,sub_sub_cancel,sub_self,Real.sqrt_zero] using ht.sqrt

end SC.Limit
