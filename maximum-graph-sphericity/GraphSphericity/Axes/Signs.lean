import GraphSphericity.Axes.Defs

/-! # The triangle criterion and splitting a displacement -/

noncomputable section
namespace GS.Axes

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sign_cases (x y : V) : sign G x y = 1 ∨ sign G x y = -1 := by
  unfold sign
  split <;> simp

lemma sign_ne (x y : V) : sign G x y ≠ 0 := by
  rcases sign_cases G x y with h|h <;> rw [h] <;> norm_num

lemma sign_sq (x y : V) : sign G x y ^ 2 = 1 := by
  rcases sign_cases G x y with h|h <;> rw [h] <;> norm_num

lemma sign_comm (x y : V) : sign G x y = sign G y x := by
  simp only [sign,G.adj_comm x y]

def k (u : Bool → V) (b : Bool) : ℝ := if b then sign G (u false) (u true) else 1

lemma k_sq (u : Bool → V) (b : Bool) : k G u b ^ 2 = 1 := by
  cases b <;> simp [k,sign_sq]

lemma a_sq (u : Bool → V) (b : Bool) : a G u b ^ 2 = 1 := by
  cases b <;> simp [a,sign_sq]

def weighted (u v : Bool → V) (b c : Bool) :=
  a G u b * a G v c * sign G (u b) (v c)

lemma weighted_comm (u v : Bool → V) (b c : Bool) : weighted G u v b c = weighted G v u c b := by
  rw [weighted,weighted,mul_comm (a G u b),sign_comm G]

lemma weighted_sq (u v : Bool → V) (b c : Bool) : weighted G u v b c ^ 2 = 1 := by
  simp only [weighted,mul_pow,sign_sq,a_sq,mul_one]

private lemma column (u v : Bool → V) (c : Bool) :
    weighted G u v true c = weighted G u v false c ↔
      triangle G (u false) (u true) (v c) = -1 := by
  have ha : a G v c ≠ 0 := by
    have := a_sq G v c
    rintro he
    norm_num [he] at this
  rw [weighted,weighted,mul_comm _ (a G v c),mul_comm (a G u false),mul_assoc,mul_assoc,
    mul_right_inj' ha]
  simp only [a,↓reduceIte,triangle]
  rcases sign_cases G (u false) (u true) with h|h <;>
    rcases sign_cases G (u false) (v c) with h'|h' <;>
    rcases sign_cases G (u true) (v c) with h''|h'' <;> norm_num [h,h',h'']

/-- All four signed contributions agree precisely in the conflicting case. -/
lemma conflict_iff (u v : Bool → V) :
    conflict G u v ↔ ∀ b c, weighted G u v b c = sign G (u false) (v false) := by
  constructor
  · intro h b c
    have hc : weighted G u v b c = weighted G u v false c := by
      cases b
      · rfl
      exact (column G u v c).mpr (h.1 c)
    rw [hc,weighted_comm G u]
    cases c
    · simp [weighted,a,sign_comm G (v false)]
    rw [(column G v u false).mpr (h.2 false)]
    simp [weighted,a,sign_comm G (v false)]
  · intro h
    constructor
    · intro c
      exact (column G u v c).mp ((h true c).trans (h false c).symm)
    intro b
    apply (column G v u b).mp
    rw [weighted_comm G v,weighted_comm G v,h,h]

/-- With a positive triangle, take a first term strictly larger in magnitude
than the prescribed displacement. Otherwise split that displacement evenly. -/
lemma split_row (u : Bool → V) (x : V) (d : ℝ)
    (hd : triangle G (u false) (u true) x ≠ 1 → 0 < sign G (u false) x * d) :
    ∃ y : Bool → ℝ, y false - sign G (u false) (u true) * y true = d ∧
      ∀ b, 0 < sign G (u b) x * y b := by
  let s := sign G (u false) (u true)
  let t := sign G (u false) x
  let q := sign G (u true) x
  have hs : s^2 = 1 := sign_sq G _ _
  have ht : t^2 = 1 := sign_sq G _ _
  have hq : q^2 = 1 := sign_sq G _ _
  change s*t*q ≠ 1 → 0 < t*d at hd
  suffices ∃ z : ℝ, 0 < t*z ∧ 0 < q * (s * (z-d)) by
    obtain ⟨z,hz,hz'⟩ := this
    refine ⟨fun b => if b then s*(z-d) else z,?_,?_⟩
    · change z - s * (s * (z-d)) = d
      rw [← mul_assoc,← sq,hs,one_mul,sub_sub_cancel]
    · rintro (_|_)
      · exact hz
      exact hz'
  by_cases ha : s*t*q = 1
  · refine ⟨t*(|d|+1),?_,?_⟩
    · rw [← mul_assoc,← sq,ht,one_mul]
      positivity
    · have he : q*s = t := by linear_combination t * ha - s*q * ht
      rw [← mul_assoc,he,mul_sub,← mul_assoc,← sq,ht,one_mul]
      have htd : t*d ≤ |d| := by
        rcases sign_cases G (u false) x with h|h <;> simp only [t,h,one_mul,neg_mul]
        · exact le_abs_self _
        exact neg_le_abs _
      linarith
  · have he : q*s = -t := by
      have hn : (s*t*q)^2 = 1 := by rw [mul_pow,mul_pow,hs,ht,hq]; norm_num
      have hn' := (sq_eq_one_iff.mp hn).resolve_left ha
      linear_combination t * hn' - s*q * ht
    refine ⟨d/2,?_,?_⟩
    · linarith only [hd ha]
    rw [← mul_assoc,he]
    linarith only [hd ha]

end GS.Axes
