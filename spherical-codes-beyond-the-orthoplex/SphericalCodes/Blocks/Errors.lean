import SphericalCodes.Blocks.Projected

/-! # Frobenius error of the projected and clipped inequalities -/

noncomputable section
namespace SC.Blocks
open EndStatement Matrix Spectral Finset
open scoped RealInnerProductSpace

variable {d n m b : ℕ} {s δ L : ℝ} {x : Fin n → Space d}
variable {P : Pairing x δ m b} (Y : Projected P s)

private lemma sum_error {t e : Fin m → ℝ} (he : ∀ i, 0 ≤ e i) {E : ℝ} (he' : ∀ i, e i ≤ E) :
    let z := s * ∑ i, (t i - 1)^2
    (∑ i, ∑ j, (s * (t i*t j - 1) + if i = j then e i else 0)^2) ≤
      6*(2*(m*s)*z + z^2) + 2*E*∑ i, e i := by
  let a (i) := (t i-1)^2
  have h1 (i j : Fin m) :
      (s * (t i*t j - 1) + if i = j then e i else 0)^2 ≤
        6*s^2*(a i+a j+a i*a j) + if i = j then 2*E*e i else 0 := by
    have h2 : (t i*t j-1)^2 ≤ 3*(a i+a j+a i*a j) := by
      unfold a
      linarith only [sq_nonneg ((t i-1)-(t j-1)),sq_nonneg ((t i-1)-(t i-1)*(t j-1)),
        sq_nonneg ((t j-1)-(t i-1)*(t j-1))]
    split
    · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg s),
        mul_le_mul_of_nonneg_right (he' i) (he i),sq_nonneg (s*(t i*t j-1)-e i)]
    · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg s),sq_nonneg (s*(t i*t j-1))]
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h1 i j
  have h2 : ∑ i, ∑ j, (a i+a j+a i*a j) =
      m*(∑ i,a i)+(m:ℝ)*(∑ i,a i)+(∑ i,a i)^2 := by
    simp only [sq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.sum_mul]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,← Finset.mul_sum _ _ (2*E),
    ← Finset.mul_sum _ _ (6*s^2)] at hsum
  simp only [sum_add_distrib] at h2
  dsimp only
  unfold a at hsum h2
  linarith only [hsum,congrArg (fun y => s^2*y) h2]

lemma error_bound (h : Code x s) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : 0 < δ) (hL : 1 ≤ L) (hl : (∑ i, ‖P.U i‖^2) ≤ L)
    (hm : m*s ≤ L) (hb : b*s ≤ 1) :
    frobSq (error Y) ≤ 10000000*L^2*(δ+b*s) := by
  have hp : 0 < L := by linarith
  let e (i) := 204*(‖P.U i‖^2+b*s^2)
  have he (i) : 0 ≤ e i := by unfold e; positivity
  have he' (i) : e i ≤ 204*(δ+b*s) := by
    unfold e
    linarith only [hd,Growth.center_bound P h i,
      mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ b*s)]
  have he'' : ∑ i, e i ≤ 408*L := by
    unfold e
    rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hl,mul_le_mul hm hb (by positivity) hp.le]
  let z := s * ∑ i, (Y.t i-1)^2
  have hzn : 0 ≤ z := by unfold z; positivity
  have hz : z ≤ 880*L*(b*s) := by
    unfold z
    have hbs : 0 ≤ b*s := by positivity
    have hsq : (b*s)^2 ≤ b*s := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left Y.tbound hs.le,
      mul_le_mul hm hsq (sq_nonneg _) hp.le,mul_le_mul_of_nonneg_left hl hbs]
  have h1 := mul_le_mul hm hz hzn hp.le
  have h2 : z^2 ≤ (880*L)*(880*L*(b*s)) := by
    rw [sq]
    exact mul_le_mul (hz.trans (mul_le_of_le_one_right (by positivity) hb)) hz hzn (by positivity)
  have h3 := mul_le_mul_of_nonneg_left he'' (by positivity : 0 ≤ 2*(204*(δ+b*s)))
  have h4 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hL)
    (by positivity : 0 ≤ δ+b*s)
  have hsum := sum_error (s:=s) (t:=Y.t) he he'
  change frobSq (error Y) ≤ 6*(2*(m*s)*z+z^2)+2*(204*(δ+b*s))*∑ i,e i at hsum
  linarith only [hsum,h1,h2,h3,h4,show 0 ≤ L^2*δ by positivity,show 0 ≤ L^2*b*s by positivity]

/-- Common symmetric error for all changes and all four signs. -/
def common : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => 4 * (error Y i j + |K Y i j - clip s (K Y i j)|)

lemma common_bound :
    frobSq (common Y) ≤ 32*(frobSq (error Y) + frobSq (K Y-clipped s (K Y))) := by
  have h1 (i j : Fin m) : common Y i j ^ 2 ≤ 32*(error Y i j^2 +
      ((K Y - clipped s (K Y)) i j)^2) := by
    simp only [common,of_apply,Matrix.sub_apply,clipped_apply]
    let a := K Y i j - clip s (K Y i j)
    linarith only [sq_nonneg (error Y i j - |a|),sq_abs a]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h1 i j
  unfold frobSq
  simpa only [← Finset.mul_sum,sum_add_distrib] using hs

private lemma ad_clip (h : Code x s) (hs : 0 < s) (i j : Fin m) :
    let r := error Y i j + |K Y i j - clip s (K Y i j)|
    |A Y i j - clip (2*s) (A Y i j)| ≤ r ∧
    |D Y i j - clip (2*s) (D Y i j)| ≤ r := by
  have hpp := four_le Y h hs.le i j (σ:=1) (τ:=1) (by norm_num) (by norm_num)
  have hpn := four_le Y h hs.le i j (σ:=1) (τ:= -1) (by norm_num) (by norm_num)
  have hnp := four_le Y h hs.le i j (σ:= -1) (τ:=1) (by norm_num) (by norm_num)
  have hnn := four_le Y h hs.le i j (σ:= -1) (τ:= -1) (by norm_num) (by norm_num)
  have hk := (abs_le.mp (clip_le hs.le (K Y i j))).1
  have h1 := neg_le_abs (K Y i j - clip s (K Y i j))
  dsimp only
  constructor <;> apply clip_error (by positivity) (add_nonneg (error_nn Y hs.le _ _) (abs_nonneg _))
    <;> rw [abs_le] <;> constructor <;> linarith only [hpp,hpn,hnp,hnn,hk,h1]

lemma common_symm (i j : Fin m) : common Y j i = common Y i j := by
  simp only [common,of_apply,error_symm Y i j,symm_apply (K_symm Y) i j]

lemma common_nn (hs : 0 ≤ s) (i j : Fin m) : 0 ≤ common Y i j :=
  mul_nonneg (by norm_num) (add_nonneg (error_nn Y hs i j) (abs_nonneg _))

lemma changes (h : Code x s) (hs : 0 < s) (i j : Fin m) :
    |K Y i j - clipped s (K Y) i j| ≤ common Y i j ∧
    |A Y i j - clipped (2*s) (A Y) i j| ≤ common Y i j ∧
    |D Y i j - clipped (2*s) (D Y) i j| ≤ common Y i j := by
  obtain ⟨ha,hd⟩ := ad_clip Y h hs i j
  simp only [common,of_apply,clipped_apply]
  have he := error_nn Y hs.le i j
  have hk := abs_nonneg (K Y i j - clip s (K Y i j))
  exact ⟨by linarith,by linarith,by linarith⟩

lemma clipped_four (h : Code x s) (hs : 0 < s) (i j : Fin m) {σ τ : ℝ}
    (hσ : |σ| = 1) (hτ : |τ| = 1) :
    clipped s (K Y) i j + σ*clipped (2*s) (A Y) j i + τ*clipped (2*s) (A Y) i j -
      σ*τ*clipped (2*s) (D Y) i j ≤ s + common Y i j := by
  let r := error Y i j + |K Y i j - clip s (K Y i j)|
  obtain ⟨ha,hd⟩ := ad_clip Y h hs i j
  have ha' := (ad_clip Y h hs j i).1
  rw [error_symm Y i j,symm_apply (K_symm Y) i j] at ha'
  have mult (x z : ℝ) (hx : |x| ≤ r) (hz : |z| = 1) : |z*x| ≤ r := by
    rwa [abs_mul,hz,one_mul]
  have h1 := (abs_le.mp (mult _ σ ha' hσ)).1
  have h2 := (abs_le.mp (mult _ τ ha hτ)).1
  have h3 := (abs_le.mp (mult _ (σ*τ) hd (by rw [abs_mul,hσ,hτ,one_mul]))).2
  simp only [clipped_apply,common,of_apply]
  unfold r at h1 h2 h3
  linarith only [h1,h2,h3,neg_le_abs (K Y i j - clip s (K Y i j)),four_le Y h hs.le i j hσ hτ]

end SC.Blocks
