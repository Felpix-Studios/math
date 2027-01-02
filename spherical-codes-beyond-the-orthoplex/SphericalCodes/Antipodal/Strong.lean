import SphericalCodes.Antipodal.Recovery

/-! # Strong recovery of the prescribed difference kernel by antipodal codes -/

noncomputable section
namespace SC.Antipodal
open EndStatement Kernel Limit Filter
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {c : ℝ} {D : Op}

/-- All labels occur in opposite pairs. Both projected center blocks
vanish before passage to the limit. -/
structure Opposite (Z : Sample (2*h)) : Prop where
  pairs : Z.m = Z.d + h
  full : Z.b = 0
  opposite : ∀ i, Z.p.Y i = -Z.p.X i
  center : ∀ i, Z.p.U i = 0
  defects : ∀ i, defect Z.x i = 0
  mixed : Z.A = 0
  gram : Z.K = 0

private lemma opposite_of_full (Z : Sample (2*h)) (hb : Z.b = 0)
    (hop : ∀ i, Z.p.Y i = -Z.p.X i) : Opposite Z := by
  have hu (i) : Z.p.U i = 0 := by simp [Pairing.U,hop]
  have hz (i) : 1 + ⟪Z.p.X i,Z.p.Y i⟫ = 0 := by
    rw [← Z.p.center Z.code,hu]
    norm_num
  have hd (i) : defect Z.x i = 0 := by
    obtain ⟨(j|j)|j,rfl⟩ := Z.p.e.surjective i
    · exact (Z.p.left_min j).trans (hz j)
    · exact (Z.p.right_min j).trans (hz j)
    have := j.isLt
    omega
  obtain ⟨ha,hk⟩ := zero_blocks Z hd
  exact ⟨by have := Z.p.count; omega,hb,hop,hu,hd,ha,hk⟩

/-- The dimensions eventually run through every integer. No relabeling
or subsequence is needed to recover the original operator in HS norm. -/
theorem strong (ha : Admissible h c D 0 0) :
    ∃ X : ℕ → Sample (2*h), (∀ n, Opposite (X n)) ∧
      (∀ᶠ n in atTop, (X n).d = n) ∧ Regime X c ∧
      Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) 0 ∧
      Strong (fun n => (X n).K) 0 := by
  let p (n : ℕ) (ε : ℝ) (Z : {Z : Sample (2*h) // Opposite Z}) :=
    Z.val.d = n ∧ Z.val.d * Z.val.s = c + ε ∧ hs (Z.val.D - D) < ε
  have hw (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∃ Z, p n ε Z := by
    filter_upwards [eventually_gt_atTop 0,paired ha ε he] with n hn hr
    obtain ⟨x,hx,P,Y,hop,hD⟩ := hr
    let Z : Sample (2*h) := ⟨n,(c+ε)/n,x,hx,n+h,0,P,Y⟩
    exact ⟨⟨Z,opposite_of_full Z rfl hop⟩,rfl,mul_div_cancel₀ _ (by positivity),hD⟩
  obtain ⟨ε,X,he,hx⟩ := Repeat.diagonal p hw
  have hd : ∀ᶠ n in atTop, (X n).val.d = n := hx.mono fun _ h => h.1
  have hzero : hs 0 = 0 := by rw [hs,← lift_zero 0,hsSq_lift]; simp
  refine ⟨fun n => (X n).val,fun n => (X n).property,hd,
    ⟨tendsto_id.congr' (hd.mono fun _ h => h.symm),?_⟩,?_,?_,?_⟩
  · have ht := he.const_add c
    rw [add_zero] at ht
    exact ht.congr' (hx.mono fun _ h => h.2.1.symm)
  · exact squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _)
      (hx.mono fun _ h => h.2.2.le) he
  · simpa only [Strong,fun n => (X n).property.mixed,sub_zero,hzero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  · simpa only [Strong,fun n => (X n).property.gram,sub_zero,hzero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

end SC.Antipodal
