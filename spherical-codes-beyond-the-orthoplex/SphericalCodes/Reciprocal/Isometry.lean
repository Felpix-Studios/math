import SphericalCodes.Reciprocal.Twins

/-! # Recovering the stochastic pair up to relabelling and reversal -/
noncomputable section
namespace SC.Reciprocal
open Matrix EndStatement
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {C D C' D' : Matrix ι ι ℝ} {X Y X' Y' : ι → Space d}

def endpoint (X Y : ι → Space d) (a : ι × Bool) := if a.2 then X a.1 else Y a.1

def Isometric (X Y X' Y' : ι → Space d) : Prop :=
  ∃ e : Equiv.Perm (ι × Bool), ∀ i j,
    ⟪endpoint X Y i,endpoint X Y j⟫ = ⟪endpoint X' Y' (e i),endpoint X' Y' (e j)⟫

lemma off_strict (hm : 9 ≤ Fintype.card ι) (p : StochasticPair C D)
    (h : EqualityGram X Y C D) {i j : ι} (hij : i ≠ j) (a b : Bool) :
    let m : ℝ := Fintype.card ι
    m/(m+1) * (1/m - 1) < ⟪endpoint X Y (i,a),endpoint X Y (j,b)⟫ := by
  have hm' : (9:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hp : 0 < (Fintype.card ι:ℝ) := by linarith
  have hcap := pair_cap p i j
  have hlt : 4/(Fintype.card ι:ℝ) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hw : 0 < (Fintype.card ι:ℝ)/(Fintype.card ι+1) := by positivity
  cases a <;> cases b <;> simp only [endpoint,Bool.false_eq_true,if_false,if_true]
  · rw [h.2.1,if_neg hij]
    exact mul_lt_mul_of_pos_left (by linarith [p.hCnonneg i j]) hw
  · rw [real_inner_comm,h.2.2,if_neg hij.symm]
    exact mul_lt_mul_of_pos_left (by linarith) hw
  · rw [h.2.2,if_neg hij]
    exact mul_lt_mul_of_pos_left (by linarith) hw
  · rw [h.1,if_neg hij]
    exact mul_lt_mul_of_pos_left (by linarith [p.hDnonneg i j]) hw

lemma matched (hm : 9 ≤ Fintype.card ι) (p' : StochasticPair C' D')
    (h : EqualityGram X Y C D) (h' : EqualityGram X' Y' C' D')
    (e : Equiv.Perm (ι × Bool))
    (he : ∀ i j, ⟪endpoint X Y i,endpoint X Y j⟫ =
      ⟪endpoint X' Y' (e i),endpoint X' Y' (e j)⟫) (i : ι) :
    e (i,false) = ((e (i,true)).1,!(e (i,true)).2) := by
  have ha := he (i,true) (i,false)
  change ⟪X i,Y i⟫ = _ at ha
  rw [h.2.2,if_pos rfl] at ha
  obtain ⟨u,a,hua⟩ : ∃ u a, e (i,true) = (u,a) := ⟨_,_,rfl⟩
  obtain ⟨v,b,hvb⟩ : ∃ v b, e (i,false) = (v,b) := ⟨_,_,rfl⟩
  rw [hua,hvb] at ha ⊢
  have huv : u = v := by
    by_contra hne
    exact (off_strict hm p' h' hne a b).ne ha
  subst v
  have hab : a ≠ b := fun hab => by
    have heq := e.injective (hua.trans (by rw [hab,hvb]))
    simp at heq
  cases a <;> cases b <;> simp_all only [Bool.not_false,Bool.not_true,ne_eq,not_true_eq_false]

lemma on_same_side (hm : 9 ≤ Fintype.card ι) (h : EqualityGram X Y C D)
    (h' : EqualityGram X' Y' C' D') (f : Equiv.Perm ι) (b : ι → Bool)
    (hx : ∀ i j, ⟪X i,X j⟫ = ⟪endpoint X' Y' (f i,b i),endpoint X' Y' (f j,b j)⟫)
    (hy : ∀ i j, ⟪Y i,Y j⟫ = ⟪endpoint X' Y' (f i,!b i),endpoint X' Y' (f j,!b j)⟫)
    (i j : ι) (hne : b i ≠ b j) : C i j = 0 ∧ D i j = 0 := by
  have hm' : (9:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hp : 0 < (Fintype.card ι:ℝ) := by linarith
  have hw : (Fintype.card ι:ℝ)/(Fintype.card ι+1) ≠ 0 := by positivity
  have hij : i ≠ j := fun hij => hne (congrArg b hij)
  have hrev (r s : ι) : ⟪Y' r,X' s⟫ = ⟪X' s,Y' r⟫ := real_inner_comm _ _
  specialize hx i j
  specialize hy i j
  cases hi : b i <;> cases hj : b j <;> simp only [hi,hj,ne_eq,not_true_eq_false] at hne
  all_goals
    try contradiction
    simp only [endpoint,hi,hj,Bool.false_eq_true,Bool.not_true,Bool.not_false,if_false,if_true,
      h.1,h.2.1,hrev,h'.2.2,if_neg hij,if_neg (f.injective.ne hij),
      if_neg (f.injective.ne hij.symm),mul_right_inj' hw] at hx hy
    exact ⟨by linarith only [hx],by linarith only [hy]⟩

/-- Lemma 4.4. The Gram relabellings are induced by a permutation of
the pairs and one common choice of orientation. -/
theorem isometry_iff (hm : 9 ≤ Fintype.card ι)
    (p : StochasticPair C D) (p' : StochasticPair C' D')
    (h : EqualityGram X Y C D) (h' : EqualityGram X' Y' C' D') :
    Isometric X Y X' Y' ↔
      ∃ f : Equiv.Perm ι,
        (∀ i j, C i j = C' (f i) (f j) ∧ D i j = D' (f i) (f j)) ∨
        (∀ i j, C i j = D' (f i) (f j) ∧ D i j = C' (f i) (f j)) := by
  constructor
  · rintro ⟨e,he⟩
    let g (i : ι) := (e (i,true)).1
    let b (i : ι) := (e (i,true)).2
    have h₁ (i : ι) : e (i,true) = (g i,b i) := rfl
    have h₀ (i : ι) : e (i,false) = (g i,!b i) := matched hm p' h h' e he i
    have hi : Function.Injective g := by
      intro i j hij
      by_cases hb : b i = b j
      · exact congrArg Prod.fst (e.injective ((h₁ i).trans (by rw [hij,hb,← h₁])))
      · have hb' : b i = !b j := by cases hbi : b i <;> cases hbj : b j <;> simp_all
        have ha := e.injective ((h₁ i).trans (by rw [hij,hb',← h₀]))
        simp at ha
    let f : Equiv.Perm ι := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
    have hx (i j : ι) : ⟪X i,X j⟫ = ⟪endpoint X' Y' (f i,b i),endpoint X' Y' (f j,b j)⟫ :=
      he (i,true) (j,true)
    have hy (i j : ι) : ⟪Y i,Y j⟫ = ⟪endpoint X' Y' (f i,!b i),endpoint X' Y' (f j,!b j)⟫ := by
      have ht := he (i,false) (j,false)
      rw [h₀,h₀] at ht
      exact ht
    have hb := constant_on_support p b (on_same_side hm h h' f b hx hy)
    have hm' : (9:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
    have hp : 0 < (Fintype.card ι:ℝ) := by linarith
    have hw : (Fintype.card ι:ℝ)/(Fintype.card ι+1) ≠ 0 := by positivity
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    refine ⟨f,?_⟩
    cases hk : b k <;> [right; left]
    all_goals
      intro i j
      specialize hx i j
      specialize hy i j
      simp only [hb i k,hb j k,hk,endpoint,Bool.false_eq_true,Bool.not_true,Bool.not_false,
        if_false,if_true,h.1,h.2.1,h'.1,h'.2.1,f.injective.eq_iff,mul_right_inj' hw] at hx hy
      exact ⟨by linarith only [hx],by linarith only [hy]⟩
  · rintro ⟨f,hf|hf⟩
    · refine ⟨Equiv.prodCongr f (Equiv.refl _),?_⟩
      rintro ⟨i,a⟩ ⟨j,b⟩
      cases a <;> cases b <;>
        simp only [Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,endpoint,Bool.false_eq_true,if_false,
          if_true,h.1,h.2.1,h.2.2,h'.1,h'.2.1,h'.2.2,f.injective.eq_iff,
          (hf i j).1,(hf i j).2]
      rw [real_inner_comm,h.2.2,real_inner_comm,h'.2.2]
      simp only [f.injective.eq_iff]
    · let swap : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
      refine ⟨Equiv.prodCongr f swap,?_⟩
      rintro ⟨i,a⟩ ⟨j,b⟩
      have hrev (i j : ι) : ⟪Y i,X j⟫ = ⟪X j,Y i⟫ := real_inner_comm _ _
      have hrev' (i j : ι) : ⟪Y' i,X' j⟫ = ⟪X' j,Y' i⟫ := real_inner_comm _ _
      cases a <;> cases b <;>
        simp only [Equiv.prodCongr_apply,Prod.map_apply,show swap false = true by rfl,show swap true = false by rfl,
          endpoint,Bool.false_eq_true,if_false,if_true,hrev,hrev',
          h.1,h.2.1,h.2.2,h'.1,h'.2.1,h'.2.2,f.injective.eq_iff,
          (hf i j).1,(hf i j).2,eq_comm (a := j) (b := i)]

end SC.Reciprocal
