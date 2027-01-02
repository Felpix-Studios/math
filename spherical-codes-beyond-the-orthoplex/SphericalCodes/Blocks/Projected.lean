import SphericalCodes.Blocks.Clip
import SphericalCodes.Blocks.Residual
import SphericalCodes.Growth.Pairs
import SphericalCodes.Pairing.Errors

/-! # The three projected blocks and their signed inequalities -/

noncomputable section
namespace SC.Blocks
open EndStatement Finset Spectral Matrix
open scoped RealInnerProductSpace

variable {d n m b h : ℕ} {s δ L : ℝ} {x : Fin n → Space d}
variable {P : Pairing x δ m b} (Y : Projected P s)

def center (i : Fin m) := Y.Rᗮ.starProjection (P.U i)
def difference (i : Fin m) := Y.Rᗮ.starProjection (P.W i)
def K := gram ℝ (center Y)
def A := mixed (center Y) (difference Y)
def D := 1 - gram ℝ (difference Y)

lemma K_symm : (K Y).IsHermitian := isHermitian_gram _ _
lemma D_symm : (D Y).IsHermitian := isHermitian_one.sub (isHermitian_gram _ _)
lemma K_psd : (K Y).PosSemidef := posSemidef_gram _ _

lemma realized (hn : 2*d+2*h = n ∨ 2*d+2*h = n+1) :
    Realized (m-h) (K Y) (A Y) (1-D Y) := by
  have hd : Module.finrank ℝ Y.Rᗮ = m-h := by
    have ht := Y.R.finrank_add_finrank_orthogonal
    rw [Y.dim,finrank_euclideanSpace_fin] at ht
    have := P.count
    omega
  rw [← hd, D,sub_sub_cancel]
  let e := (stdOrthonormalBasis ℝ Y.Rᗮ).repr
  let u (i) : Y.Rᗮ := ⟨center Y i, Y.Rᗮ.starProjection_apply_mem _⟩
  let w (i) : Y.Rᗮ := ⟨difference Y i, Y.Rᗮ.starProjection_apply_mem _⟩
  refine ⟨fun i => e (u i),fun i => e (w i),?_,?_,?_⟩
  · ext i j; rw [gram_apply,e.inner_map_map]; rfl
  · intro i j; rw [e.inner_map_map]; rfl
  · ext i j; rw [gram_apply,e.inner_map_map]; rfl

lemma K_diag (i : Fin m) : K Y i i ≤ ‖P.U i‖^2 := by
  rw [K,gram_apply,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Y.Rᗮ.norm_starProjection_apply_le _) _

lemma K_trace : (K Y).trace ≤ ∑ i, ‖P.U i‖^2 := sum_le_sum fun i _ => K_diag Y i

lemma K_sum (hx : Code x s) (hs : 0 ≤ s) (hL : ∑ i, ‖P.U i‖^2 ≤ L) (S : Finset (Fin m)) :
    (∑ i ∈ S, ∑ j ∈ S, K Y i j) ≤ L + S.card^2*s := by
  rw [K,gram_sum]
  unfold center
  rw [← map_sum]
  apply (pow_le_pow_left₀ (norm_nonneg _) (Y.Rᗮ.norm_starProjection_apply_le _) 2).trans
  have he : (∑ i ∈ S, ‖P.U i‖^2) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hL
  have h1 : ∑ i ∈ S, ∑ j ∈ S, ⟪P.U i,P.U j⟫ ≤
      ∑ i ∈ S, ∑ j ∈ S, ((if i=j then ‖P.U i‖^2 else 0) + s) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i=j
    · subst j; simp [hs]
    · rw [if_neg hij,zero_add]
      exact Growth.center_off P hx i j hij
  have h2 : (∑ i ∈ S, ∑ j ∈ S, if i=j then ‖P.U i‖^2 else 0) =
      ∑ i ∈ S, ‖P.U i‖^2 := by
    exact sum_congr rfl fun i hi => by simp [hi]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,h2] at h1
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  linarith only [h1,he]

def error : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
  s*(Y.t i * Y.t j - 1) + if i=j then 204*(‖P.U i‖^2+b*s^2) else 0

lemma error_nn (hs : 0 ≤ s) (i j : Fin m) : 0 ≤ error Y i j := by
  have h1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (Y.tge i) (Y.tge j))
  simp only [error,of_apply]
  split <;> positivity

lemma error_symm (i j : Fin m) : error Y j i = error Y i j := by
  by_cases hij : i=j
  · subst j; rfl
  simp [error,hij,Ne.symm hij,mul_comm]

private lemma project_endpoint (i : Fin m) (a : Bool) :
    P.endpoint i a - Y.R.starProjection (P.endpoint i a) =
      center Y i + Fixed.sign a • difference Y i := by
  rw [← Submodule.starProjection_orthogonal_val,center,difference,← map_smul,← map_add]
  congr 1
  cases a <;> simp [Pairing.endpoint,Fixed.sign,Pairing.U,Pairing.W] <;> module

lemma four_identity (i j : Fin m) (a a' : Bool) :
    let σ := Fixed.sign a
    let τ := Fixed.sign a'
    K Y i j + σ*A Y j i + τ*A Y i j - σ*τ*D Y i j =
      ⟪Y.reduced i a,Y.reduced j a'⟫ - if i=j then σ*τ else 0 := by
  rw [Y.ip,project_endpoint Y,project_endpoint Y]
  simp only [K,A,D,gram_apply,mixed,of_apply,Matrix.sub_apply,one_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (center Y j) (difference Y i)]
  split <;> ring

lemma four_le (hx : Code x s) (hs : 0 ≤ s) (i j : Fin m) {σ τ : ℝ}
    (hσ : |σ| = 1) (hτ : |τ| = 1) :
    K Y i j + σ*A Y j i + τ*A Y i j - σ*τ*D Y i j ≤ s + error Y i j := by
  have sign (r : ℝ) (hr : |r| = 1) : ∃ a, r = Fixed.sign a := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hr with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨a,rfl⟩ := sign σ hσ
  obtain ⟨a',rfl⟩ := sign τ hτ
  rw [four_identity]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    have h1 := (abs_le.mp (Y.diag hx i a a')).2
    simp only [error,of_apply,↓reduceIte]
    linarith only [h1,hs,mul_nonneg hs (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
      (Y.tge i) (Y.tge i)))]
  rw [if_neg hij,sub_zero,Y.ip]
  simp only [error,of_apply,if_neg hij]
  linarith only [Y.offdiag i j hij a a']

end SC.Blocks
