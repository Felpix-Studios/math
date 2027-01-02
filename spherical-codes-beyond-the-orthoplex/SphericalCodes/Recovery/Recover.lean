import SphericalCodes.Recovery.Distance

/-!
# Deterministic recovery on every sufficiently fine grid

Given an admissible triple, use a common equal grid for all three
kernels. A small set of discarded cells suffices to make the tests
uniform on all other cells. Orthogonal correction and antipodal
padding then produce an exact table with the desired excess.
-/

noncomputable section
open scoped Topology
open Filter SC.Kernel SC.Fixed
namespace SC.Recovery

variable {h : ℕ} {c : ℝ} {D A K : Op}

private lemma convergence {B : Op} (hb : HS B) :
    Tendsto (fun m => hs (residual m B)) atTop (𝓝 0) := hb.strong

private lemma common_bound (ha : Admissible h c D A K) :
    ∃ M : ℝ, ∀ m, RowBound D M m ∧ RowBound A M m ∧ RowBound K M m := by
  obtain ⟨d,_,hd⟩ := ha.bdD
  obtain ⟨a,_,ha'⟩ := ha.bdA
  obtain ⟨k,_,hk⟩ := ha.bdK
  refine ⟨max d (max a k),fun _ => ⟨?_,?_,?_⟩⟩
  · exact fun i j => (cell_bound hd i j).trans (le_max_left _ _)
  · exact fun i j => (cell_bound ha' i j).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun i j => (cell_bound hk i j).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem eventually_table_with_opposites (ha : Admissible h c D A K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ (T : Table h (c+ε)) (ι : Fin m ≃ T.I),
      (∀ i, T.p (ι i) = (m:ℝ)⁻¹) ∧
      hs (lift (matrix (fun i j => T.D (ι i) (ι j))) - D) < ε ∧
      hs (lift (matrix (fun i j => T.A (ι i) (ι j))) - A) < ε ∧
      hs (lift (matrix (fun i j => T.K (ι i) (ι j))) - K) < ε ∧
      (A = 0 → K = 0 → ∀ i, T.x i false = -T.x i true) := by
  obtain ⟨R,Q,h₀⟩ := ha.schur
  obtain ⟨M,hM⟩ := common_bound ha
  let τ := min (1/32) (ε/5)
  have hp : 0 < τ := by unfold τ; positivity
  have hu : τ ≤ 1/32 := min_le_left _ _
  have hε : 4*τ < ε := by linarith [show τ ≤ ε/5 from min_le_right _ _]
  have hb : c + 2*(4*τ)^2 ≤ c+ε := by nlinarith
  have hd := ha.bdD.hs
  have ha' := ha.bdA.hs
  have hk := ha.bdK.hs
  have ht : Tendsto (fun m => (hs (residual m D)^2 + hs (residual m A)^2) * M^2)
      atTop (𝓝 0) := by
    simpa using (((convergence hd).pow 2).add ((convergence ha').pow 2)).mul_const (M^2)
  filter_upwards [eventually_gt_atTop 0, (convergence hd).eventually_lt_const hp,
    (convergence ha').eventually_lt_const hp, (convergence hk).eventually_lt_const hp,
    ht.eventually_lt_const (pow_pos hp 4)] with m hm hD hA hK herr
  obtain ⟨hdm,ham,hkm⟩ := hM m
  have htiny := selected_tiny hd ha' hp herr.le
  have hsmall := hdm.small hm htiny hp.le (by linarith) hd (by linarith)
  have htest := selected_tests h₀ hdm ham htiny hp.le
  obtain ⟨T,ι,hT,hop⟩ := table_exists_with_opposites _ hm ha h₀ hsmall htest (by positivity) hb
  obtain ⟨h₁,h₂,h₃⟩ := hT.entries
  exact ⟨T,ι,hT.1,(h₁.distance hm hdm htiny hp.le hu hd hD.le).trans_lt hε,
    (h₂.distance hm ham htiny hp.le hu ha' hA.le).trans_lt hε,
    (h₃.distance hm hkm htiny hp.le hu hk hK.le).trans_lt hε,hop⟩

theorem eventually_table (ha : Admissible h c D A K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ (T : Table h (c+ε)) (ι : Fin m ≃ T.I),
      (∀ i, T.p (ι i) = (m:ℝ)⁻¹) ∧
      hs (lift (matrix (fun i j => T.D (ι i) (ι j))) - D) < ε ∧
      hs (lift (matrix (fun i j => T.A (ι i) (ι j))) - A) < ε ∧
      hs (lift (matrix (fun i j => T.K (ι i) (ι j))) - K) < ε := by
  filter_upwards [eventually_table_with_opposites ha he] with m hm
  obtain ⟨T,ι,hp,hD,hA,hK,-⟩ := hm
  exact ⟨T,ι,hp,hD,hA,hK⟩

theorem table (ha : Admissible h c D A K) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (T : Table h (c+ε)) (ι : Fin m ≃ T.I), 0 < m ∧
      (∀ i, T.p (ι i) = (m:ℝ)⁻¹) ∧
      hs (lift (Matrix.of fun i j => T.D (ι i) (ι j) / m) - D) < ε ∧
      hs (lift (Matrix.of fun i j => T.A (ι i) (ι j) / m) - A) < ε ∧
      hs (lift (Matrix.of fun i j => T.K (ι i) (ι j) / m) - K) < ε := by
  obtain ⟨m,hm,T,ι,ht⟩ := ((eventually_gt_atTop 0).and (eventually_table ha he)).exists
  exact ⟨m,T,ι,hm,ht⟩

end SC.Recovery
