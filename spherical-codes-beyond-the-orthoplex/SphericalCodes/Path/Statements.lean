import PaperStatements
import SphericalCodes.Path.Theorems
import SphericalCodes.Reciprocal.Statements

/-!
# The two sign-path statements in matrix form

The normalized trace of the cube gives the endpoint statistic.
One column determines the circulant fixed point of the selected coloring.
-/

noncomputable section
namespace SC.FiniteStatements
open Constructions Filter Matrix
open PaperStatements.Finite (SignPath cubicMean)

variable {m : ℕ} [NeZero m]

private lemma square_entry {e : ZMod m → ℝ} (he : sym e) (i : ZMod m) :
    (circulant e ^ 2) 0 i = (e ⋆ᵣ e) i := by
  rw [sq,circulant_mul,circulant_apply,zero_sub]
  exact he.cv he i

private lemma cubic_mean {e : ZMod m → ℝ} (he : sym e) : cubicMean e = cubic e := by
  rw [cubicMean,Path.trace_cube he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma path_iff {l : ℕ} {e : ℕ → ZMod m → ℝ} :
    SignPath l e ↔ Path.Walk l e := by
  constructor
  · rintro ⟨hs,⟨r,hr,hc⟩,ht,ho,hb,h₀,h₁⟩
    rw [cubic_mean (hs 0 (Nat.zero_le l)).1] at h₀
    rw [cubic_mean (hs l le_rfl).1] at h₁
    refine ⟨hs,fun n hn => ?_,fun n hn => ⟨(hc n hn.le).trans (hc (n+1) hn).symm,ht n hn⟩,
      fun n hn v => ho n hn (WithLp.toLp 2 v),?_,h₀,h₁⟩
    · rwa [hc n hn]
    · intro n hn i hi
      rw [← square_entry (hs n hn).1]
      exact hb n hn i hi
  · intro h
    refine ⟨h.sign,⟨_,h.count 0 (Nat.zero_le _),h.common⟩,fun n hn => (h.move n hn).2,
      fun n hn v => h.operator n hn (WithLp.ofLp v),?_,?_,?_⟩
    · intro n hn i hi
      rw [square_entry (h.sign n hn).1]
      exact h.corr n hn i hi
    · rw [cubic_mean (h.sign 0 (Nat.zero_le _)).1]
      exact h.start
    · rw [cubic_mean (h.sign l le_rfl).1]
      exact h.finish

theorem lemma_A_1 : PaperStatements.Lemma_A_1 := by
  refine ⟨Path.error_small,?_⟩
  filter_upwards [Path.walk] with m h
  intro inst
  obtain ⟨l,e,he⟩ := h
  exact ⟨l,e,path_iff.mpr he⟩

/-- Translation preserves the coloring, hence its unique symmetric fixed point. -/
private lemma fixed_circulant {e : ZMod m → ℝ} (he : Path.signs e)
    {V : Matrix (ZMod m) (ZMod m) ℝ} (hv : V.IsSymm)
    (h : V = Reciprocal.step (circulant e) V) : ∃ v, V = circulant v := by
  refine ⟨fun i => V i 0,?_⟩
  ext i j
  let u := Equiv.addRight (-j)
  have hu : (circulant e).submatrix u u = circulant e := by ext; simp [u]
  have hf := Reciprocal.Coloring.permute_fixed hv h u
  rw [hu] at hf
  have ht := (Path.Balance.coloring he).unique (hv.submatrix u) hv hf h
  simpa [u,sub_eq_add_neg] using
    congrArg (fun A : Matrix (ZMod m) (ZMod m) ℝ => A i j) ht.symm

theorem lemma_A_2 : PaperStatements.Lemma_A_2 := by
  filter_upwards [Path.balance_on_walk] with m h
  intro inst l e hp
  have hw := path_iff.mp hp
  obtain ⟨n,hn,V,r,hv,hf,hs,hr⟩ := h l e hw
  obtain ⟨v,rfl⟩ := fixed_circulant (hw.sign n hn) hv hf
  exact ⟨n,hn,v,r,hv,hf.trans (step_eq _ _).symm,hs,hr⟩

end SC.FiniteStatements
