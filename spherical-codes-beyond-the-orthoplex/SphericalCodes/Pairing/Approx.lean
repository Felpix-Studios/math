import SphericalCodes.Pairing.Errors
import SphericalCodes.Pairing.Budget
import SphericalCodes.Pairing.Extract

/-!
# Projected arrays at a fixed excess

For each accuracy first fix the pairing cutoff. The number of unpaired
points is then bounded independently of the dimension, so the total
diagonal error stays bounded when the projection is performed.
-/

noncomputable section
open Filter EndStatement Finset
open scoped Topology RealInnerProductSpace
namespace SC

private lemma eventual_cutoffs {c c' B ε : ℝ} (hcc : c < c')
    (he : 0 < ε) (h : ℕ) :
    ∀ᶠ d : ℕ in atTop, let s := c/d
      s ≤ 0.01 ∧ B*s ≤ 0.01 ∧ 204*(B*s^2) ≤ ε/2 ∧
      800*(B*s)^2 ≤ ε/2 ∧ c' * (B*s) ≤ 1 ∧ h*s ≤ c'-c := by
  have hf : Tendsto (fun d : ℕ => c / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb := hf.const_mul B
  have ht := ((hf.pow 2).const_mul B).const_mul 204
  have hw := (hb.pow 2).const_mul 800
  have hr := hb.const_mul c'
  have hh := hf.const_mul (h:ℝ)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hb ht hw hr hh
  exact (hf.eventually_le_const (by norm_num)).and ((hb.eventually_le_const (by norm_num)).and
    ((ht.eventually_le_const (by positivity)).and ((hw.eventually_le_const (by positivity)).and
      ((hr.eventually_le_const zero_lt_one).and (hh.eventually_le_const (sub_pos.mpr hcc))))))

private lemma pack_approx {h d n m b : ℕ} {s δ c' C ε : ℝ} {x : Fin n → Space d}
    (hx : Code x s) {P : Pairing x δ m b} (A : Projected P s)
    (hn : n+1 = 2*d+2*h) (hm : 0 < m) (hmc : m*s ≤ c')
    (hL : ∑ i, ‖P.U i‖^2 ≤ C) (hsmall : 204*(δ + b*s^2) ≤ ε)
    (htotal : m*(b*s^2) ≤ 1)
    (ht : 800 * m * (b*s)^2 + 80*b*C ≤ ε*m) :
    ∃ a : Fixed.Approx h c' (204*(C+1)) ε, a.m = m := by
  refine ⟨{
    m := m
    mpos := hm
    d := Module.finrank ℝ A.Rᗮ
    dim := ?_
    x := A.reduced
    t := A.t
    tge := A.tge
    tbound := A.tbound.trans (le_trans ?_ ht)
    e := fun i => 204 * (‖P.U i‖^2 + b*s^2)
    enonneg := fun _ => by positivity
    emax := ?_
    etotal := ?_
    diag := A.diag hx
    offdiag := ?_ }, rfl⟩
  · have hdim := A.R.finrank_add_finrank_orthogonal
    rw [A.dim, finrank_euclideanSpace_fin] at hdim
    have := P.count
    omega
  · exact add_le_add_right (mul_le_mul_of_nonneg_left hL (by positivity)) _
  · intro i
    have hc := P.center hx i
    have he := P.xy i
    linarith [sq_nonneg ‖P.U i‖]
  · rw [←mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · intro i j hij a a'
    rw [A.ip]
    apply (A.offdiag i j hij a a').trans
    have hsm : s ≤ c'/m := by rw [le_div_iff₀ (by positivity),mul_comm]; exact hmc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm (zero_le_one.trans (A.tge i)))
      (zero_le_one.trans (A.tge j))

theorem approx_exists (h : ℕ) (hh : 1 ≤ h) (c : ℝ) (hc : 0 < c)
    (hf : ∃ᶠ d : ℕ in atTop, (d:ℝ) * ρ d (2*d+2*h-1) < c) (c' : ℝ) (hcc : c < c') :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ A : Fixed.Approx h c' C ε, M ≤ A.m := by
  let C := allowance c
  have hC : 0 ≤ C := by unfold C allowance; dsimp; positivity
  refine ⟨204*(C+1), fun ε he M => ?_⟩
  let δ := min (1/4:ℝ) (ε/408)
  have hδ : 0 < δ := by unfold δ; positivity
  let B := C / δ
  have hB : 0 ≤ B := div_nonneg hC hδ.le
  have hbnd : ∀ᶠ d : ℕ in atTop, B + M + (160*B*C)/ε ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨d, hopt, hd, hdB, hs',hbs,hbe,hw,hbt,hcs⟩ :=
    (hf.and_eventually ((eventually_ge_atTop (2*h)).and
      (hbnd.and (eventual_cutoffs (B := B) hcc he h)))).exists
  let s := c/(d:ℝ)
  let n := 2*d+2*h-1
  have hn : n = 2*d+(2*h-1) := by unfold n; omega
  have hd0 : 0 < d := by omega
  have hs : 0 < s := by unfold s; positivity
  have hds : d*s = c := mul_div_cancel₀ _ (by positivity)
  obtain ⟨x,hx0⟩ := feasible_rho hd0 (show 2 ≤ n by omega)
  have hx : Code x s := code_mono hx0 ((lt_div_iff₀' (by positivity : 0<(d:ℝ))).mpr hopt).le
  obtain ⟨m,b,⟨P⟩⟩ := extract hx (by linarith : s < 1/8) (min_le_left (1/4:ℝ) (ε/408))
  have hcost : 4 * (∑ i, ‖P.U i‖^2) + b * δ ≤ C :=
    (P.budget hx).trans (defect_budget hx hn (by omega) (by omega) hs (by linarith) hds.le)
  have hcn : 0 ≤ ∑ i, ‖P.U i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hL : ∑ i, ‖P.U i‖^2 ≤ C := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) hδ.le]
  have hb : (b:ℝ) ≤ B := (le_div_iff₀ hδ).mpr (by linarith)
  have hc' := P.count
  have hdm : (d:ℝ) ≤ m+b := by exact_mod_cast (show d ≤ m+b by omega)
  have hmB : (M:ℝ) + (160*B*C)/ε ≤ m := by linarith
  have hM : M ≤ m := by exact_mod_cast (show (M:ℝ) ≤ m by linarith [show 0 ≤ (160*B*C)/ε by positivity])
  have ml : 0 < m := by
    by_contra! h0
    have hmn : m = 0 := by omega
    have hb' : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
    linarith [show 0 ≤ 160*B*C/ε by positivity, Nat.cast_nonneg (α:=ℝ) M]
  have hbs' := mul_le_mul_of_nonneg_right hb hs.le
  obtain ⟨A⟩ := project P hx hs hs' (hbs'.trans hbs)
  have hmc : m*s ≤ c' := by
    have hm : (m:ℝ) ≤ d+h := by exact_mod_cast (show m ≤ d+h by omega)
    linarith only [mul_le_mul_of_nonneg_right hm hs.le, hds, hcs]
  have hSm : 204*(δ + b*s^2) ≤ ε := by
    have he' : δ ≤ ε/408 := min_le_right _ _
    linarith only [he', hbe, mul_le_mul_of_nonneg_right hb (sq_nonneg s)]
  have htotal : m*(b*s^2) ≤ 1 := by
    rw [show (m:ℝ)*(b*s^2) = (m*s)*(b*s) by ring]
    exact (mul_le_mul hmc hbs' (by positivity) (hc.trans hcc).le).trans hbt
  have ht : 800 * m * (b*s)^2 + 80*b*C ≤ ε*m := by
    have hbm : 160*B*C ≤ m*ε := (div_le_iff₀ he).mp
      (by linarith [Nat.cast_nonneg (α:=ℝ) M])
    have hw' : 800 * (b*s)^2 ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbs' 2) (by norm_num)).trans hw
    linarith only [hmB, hbm, mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right hb hC]
  obtain ⟨a,ha⟩ := pack_approx (h := h) hx A (by omega) ml hmc hL hSm htotal ht
  exact ⟨a,ha.symm ▸ hM⟩

end SC
