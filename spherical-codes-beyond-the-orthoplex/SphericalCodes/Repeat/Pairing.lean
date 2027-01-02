import SphericalCodes.Pairing.Errors
import SphericalCodes.Pairing.Endpoints

/-! # Realizing paired vectors with an optional orthogonal point -/

noncomputable section
namespace SC.Repeat
open EndStatement Module Submodule
open scoped RealInnerProductSpace

variable {d m n b : ℕ} {s δ : ℝ}

private theorem extend {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (x : Fin m → Bool → V) (hd : finrank ℝ V + b ≤ d) :
    ∃ (u : Fin m → Bool → Space d) (z : Fin b → Space d),
      (∀ i j a a', ⟪u i a,u j a'⟫ = ⟪x i a,x j a'⟫) ∧
      (∀ i j a, ⟪z j,u i a⟫ = 0) ∧ Orthonormal ℝ z := by
  let W := Space (d - finrank ℝ V)
  let E := WithLp 2 (V × W)
  have hdim : finrank ℝ E = d := by
    rw [(WithLp.linearEquiv 2 ℝ (V × W)).finrank_eq, Module.finrank_prod]
    simp [W,Space]
    omega
  let f := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let y (i : Fin m) (a : Bool) : E := WithLp.toLp 2 (x i a,0)
  let g : Fin b → Fin (d-finrank ℝ V) := Fin.castLE (by omega)
  let t (j : Fin b) : E := WithLp.toLp 2 (0, EuclideanSpace.single (g j) (1:ℝ))
  refine ⟨fun i a => f (y i a),fun j => f (t j),?_,?_,?_⟩
  · intro i j a a'
    rw [f.inner_map_map]
    change ⟪x i a,x j a'⟫ + ⟪(0:W),(0:W)⟫ = _
    simp
  · intro i j a
    rw [f.inner_map_map]
    change ⟪(0:V),x i a⟫ + ⟪(EuclideanSpace.single (g j) 1:W),0⟫ = _
    simp
  · rw [orthonormal_iff_ite]
    intro i j
    rw [f.inner_map_map]
    change ⟪(0:V),(0:V)⟫ + ⟪(EuclideanSpace.single (g i) 1:W),EuclideanSpace.single (g j) 1⟫ = _
    have hg : Function.Injective g := Fin.castLE_injective _
    simp [EuclideanSpace.inner_single_left,hg.eq_iff,eq_comm]

private theorem matching (u : Fin m → Bool → Space d) (z : Fin b → Space d)
    (hn : 2*m+b = n) (hs : 0 ≤ s) (hs' : s < 1/8) (hδ : δ ≤ 1/4)
    (hu : ∀ i a, ⟪u i a,u i a⟫ = 1)
    (ho : ∀ i j a a', (i,a) ≠ (j,a') → ⟪u i a,u j a'⟫ ≤ s)
    (hc : ∀ i, 1 + ⟪u i true,u i false⟫ ≤ δ)
    (hz : ∀ i j a, ⟪z j,u i a⟫ = 0) (hor : Orthonormal ℝ z) :
    ∃ x : Fin n → Space d, Code x s ∧ ∃ P : Pairing x δ m b,
      P.Z = z ∧ ∀ i a, P.endpoint i a = u i a := by
  let I := (Fin m ⊕ Fin m) ⊕ Fin b
  let e := Fintype.equivFinOfCardEq (show Fintype.card I = n by simp [I,← hn,two_mul])
  let v : I → Space d := Sum.elim (Sum.elim (fun i => u i true) (fun i => u i false)) z
  let x := v ∘ e.symm
  have hzz := orthonormal_iff_ite.mp hor
  have hv : Code v s := by
    constructor
    · rintro ((i|i)|i)
      · exact hu _ _
      · exact hu _ _
      · simpa [v] using hzz i i
    rintro ((i|i)|i) ((j|j)|j) hij
    · exact ho i j true true (fun h => hij (by rw [show i = j from congrArg Prod.fst h]))
    · exact ho i j true false (by simp)
    · change ⟪u i true,z j⟫ ≤ _
      rw [real_inner_comm,hz]; exact hs
    · exact ho i j false true (by simp)
    · exact ho i j false false (fun h => hij (by rw [show i = j from congrArg Prod.fst h]))
    · change ⟪u i false,z j⟫ ≤ _
      rw [real_inner_comm,hz]; exact hs
    · exact (hz j i true).trans_le hs
    · exact (hz j i false).trans_le hs
    · have h : i ≠ j := fun he => hij (by rw [he])
      simpa [v,hzz,h] using hs
  have hx : Code x s := code_comp hv e.symm.injective
  have he (i : I) : x (e i) = v i := by simp [x]
  have hclose (i : Fin m) :
      1 + ⟪x (e (.inl (.inl i))),x (e (.inl (.inr i)))⟫ ≤ δ := by
    rw [he,he]
    exact hc i
  have hfar (i : Fin b) : δ < defect x (e (.inr i)) := by
    refine lt_of_lt_of_le (by linarith : δ < 1) (Finset.le_inf' _ _ fun j _ => ?_)
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [he,he]
    rcases k with (k|k)|k
    · change 1 ≤ 1 + ⟪z i,u k true⟫
      rw [hz,add_zero]
    · change 1 ≤ 1 + ⟪z i,u k false⟫
      rw [hz,add_zero]
    change 1 ≤ 1 + ⟪z i,z k⟫
    rw [hzz]
    split <;> norm_num
  have hright (i : Fin m) : defect x (e (.inl (.inr i))) =
      1 + ⟪x (e (.inl (.inl i))),x (e (.inl (.inr i)))⟫ := by
    rw [real_inner_comm]
    exact partner_min hx hs' hδ (by rw [real_inner_comm]; exact hclose i)
  let P : Pairing x δ m b :=
    ⟨e,hclose,hfar,fun i => partner_min hx hs' hδ (hclose i),hright⟩
  refine ⟨x,hx,P,funext fun i => he (.inr i),?_⟩
  intro i a
  cases a
  · exact he (.inl (.inr i))
  exact he (.inl (.inl i))

private theorem projection {x : Fin n → Space d} (P : Pairing x δ m b) (hx : Code x s)
    (hb : b ≤ 1) (ho : Orthonormal ℝ P.Z) (hz : ∀ i j a, ⟪P.Z j,P.endpoint i a⟫ = 0) :
    ∃ Y : Projected P s, ∀ i j a a', ⟪Y.reduced i a,Y.reduced j a'⟫ =
      ⟪P.endpoint i a,P.endpoint j a'⟫ := by
  let R := Submodule.span ℝ (Set.range P.Z)
  have hr : finrank ℝ R = (b+1)/2 := by
    rw [show finrank ℝ R = Fintype.card (Fin b) from finrank_span_eq_card ho.linearIndependent,
      Fintype.card_fin]
    omega
  have hp (i : Fin m) (a : Bool) : R.starProjection (P.endpoint i a) = 0 := by
    have h : R ≤ (ℝ ∙ P.endpoint i a)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr (hz i j a)
    rw [starProjection_apply_eq_zero_iff,mem_orthogonal]
    exact fun y hy => mem_orthogonal_singleton_iff_inner_left.mp (h hy)
  have hw (i : Fin m) : R.starProjection (P.W i) = 0 := by
    rw [Pairing.W,map_smul,map_sub,show R.starProjection (P.X i) = 0 from hp i true,
      show R.starProjection (P.Y i) = 0 from hp i false,sub_zero,smul_zero]
  let Y : Projected P s := {
    R := R, dim := hr, M := 0, Mnn := le_rfl, Mle := by positivity
    v := 0, vmem := R.zero_mem, vnorm := by simp
    vle := by simp
    t := fun _ => 1, tge := fun _ => le_rfl, teq := by simp
    selected := by
      let e := finCongr (show (b+1)/2 = b by omega)
      refine ⟨e.toEmbedding,?_⟩
      simp [R,Set.range_comp]
    offdiag := by
      intro i j hij a a'
      rw [hp,hp,sub_zero,sub_zero,mul_one,mul_one]
      exact P.endpoint_le hx i j hij a a'
    loss := by intro i; rw [hw,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity }
  refine ⟨Y,fun i j a a' => ?_⟩
  rw [Y.ip,show Y.R = R from rfl,hp,hp,sub_zero,sub_zero]

/-- The optional last label is orthogonal to every pair. Projecting onto
its span therefore leaves all pair products unchanged. -/
theorem realize {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u : Fin m → Bool → V) (hd : finrank ℝ V + b ≤ d)
    (hb : b ≤ 1) (hn : 2*m+b = n) (hs : 0 ≤ s) (hs' : s < 1/8) (hδ : δ ≤ 1/4)
    (hu : ∀ i a, ⟪u i a,u i a⟫ = 1)
    (ho : ∀ i j a a', (i,a) ≠ (j,a') → ⟪u i a,u j a'⟫ ≤ s)
    (hc : ∀ i, 1 + ⟪u i true,u i false⟫ ≤ δ) :
    ∃ x : Fin n → Space d, Code x s ∧ ∃ (P : Pairing x δ m b) (Y : Projected P s),
      ∀ i j a a', ⟪Y.reduced i a,Y.reduced j a'⟫ = ⟪u i a,u j a'⟫ := by
  obtain ⟨v,z,hv,hz,hor⟩ := extend u hd
  obtain ⟨x,hx,P,hP,he⟩ := matching v z hn hs hs' hδ
    (fun i a => (hv _ _ _ _).trans (hu i a)) (fun i j a a' h =>
      (hv _ _ _ _).trans_le (ho i j a a' h)) (by simpa only [hv] using hc) hz hor
  obtain ⟨Y,hY⟩ := projection P hx hb (hP.symm ▸ hor) (by simp only [hP,he,hz,implies_true])
  exact ⟨x,hx,P,Y,by simp only [hY,he,hv,implies_true]⟩

end SC.Repeat
