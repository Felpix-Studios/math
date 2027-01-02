import GraphSphericity.Loss.Scalar

/-! # The six discriminants for the final comparison -/
noncomputable section
namespace GS.Loss

def R (m k p : ℝ) :=
  6*H p/35*(1-m*p) - (k+2/5)*p*(T p-m*D p) - 4*k/5*H p*p^2

def cubic (m k : ℝ) := (k+2/5)*(109+5*m) - 36*k/5

/-- The coefficients after replacing the cubic by its tangent at 1/30. -/
def r₀ (m k : ℝ) := 27/140 - cubic m k/13500
def r₁ (m k : ℝ) := 54/35 - 27*m/140 - (k+2/5)*(6-7*m/15) + cubic m k/300
def r₂ (m k : ℝ) := -54*m/35 + (k+2/5)*(49.5+1.95*m) - 9*k/10

theorem expansion (m k p : ℝ) :
    R m k p = r₀ m k + r₁ m k*p + r₂ m k*p^2 + cubic m k*(p-1/30)^2*(p+1/15) := by
  unfold R T D H r₀ r₁ r₂ cubic
  ring

/-- The integer parts of the leading coefficient and the negative discriminant. -/
def Entry (m k : ℕ) (a b : ℤ) : Prop :=
  0 < cubic m k ∧ 0 < a ∧ 0 < b ∧
    ⌊r₂ m k⌋ = a ∧ ⌊4 * r₀ m k * r₂ m k - r₁ m k ^ 2⌋ = b

theorem table :
    Entry 1 1 69 15 ∧ Entry 3 2 126 3 ∧ Entry 5 3 191 13 ∧
    Entry 7 4 263 59 ∧ Entry 9 5 343 131 ∧ Entry 11 6 431 196 := by
  norm_num [Entry,Int.floor_eq_iff,r₀,r₁,r₂,cubic]

private lemma entry {m k : ℕ} (hm : m ≤ 11) (hk : 2*k = m+1) :
    ∃ a b, Entry m k a b := by
  obtain ⟨h1,h3,h5,h7,h9,h11⟩ := table
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  have he : m = 2*k-1 := by omega
  subst m
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,h1⟩
  · exact ⟨_,_,h3⟩
  · exact ⟨_,_,h5⟩
  · exact ⟨_,_,h7⟩
  · exact ⟨_,_,h9⟩
  · exact ⟨_,_,h11⟩

theorem R_pos {m k : ℕ} {p : ℝ} (hp : 0 < p) (hm : m ≤ 11) (hk : 2*k = m+1) :
    0 < R m k p := by
  obtain ⟨a,b,hc,ha,hb,ha',hb'⟩ := entry hm hk
  have ha0 : 0 < r₂ m k :=
    lt_of_lt_of_le (by exact_mod_cast ha) (Int.floor_eq_iff.mp ha').1
  have hb0 : 0 < 4*r₀ m k*r₂ m k - r₁ m k^2 :=
    lt_of_lt_of_le (by exact_mod_cast hb) (Int.floor_eq_iff.mp hb').1
  rw [expansion]
  have hh : 0 < 4*r₂ m k*r₀ m k - r₁ m k^2 := by linarith only [hb0]
  exact add_pos_of_pos_of_nonneg (quadratic_pos ha0 hh p) (by positivity)

end GS.Loss
