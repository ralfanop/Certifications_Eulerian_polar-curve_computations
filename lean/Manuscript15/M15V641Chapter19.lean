import Mathlib

/-! M15 (641-page Editorial Revision 8), Chapter 19.
Algebraic and geometric layer. No claim of analyticity, Mellin convergence,
Laurent-coefficient identification or modular-function identification is made
where the exact hypotheses for these bridges are not yet discharged.
-/
namespace M15V641.Chapter19

noncomputable section

def hL (u : ℝ) : ℝ := (1-u)/(1+u)
def cyl (u : ℝ) : ℝ := u * hL u
def eta : ℝ := Real.sqrt 2 - 1
def lam : ℝ := 3-2*Real.sqrt 2
def argument (u : ℝ) : ℝ := u/(1+u)^2
def catalanClosed (x : ℝ) : ℝ := 2/(1+Real.sqrt (1-4*x))
def lehmerOneClosed (x : ℝ) : ℝ := 2 * Real.log (catalanClosed x)
def lehmerTwoClosed (x : ℝ) : ℝ :=
  let s := Real.sqrt (1-4*x)
  2 * Real.log (2/(1+s)) - (1-s)/(1+s)
def legendreJ (x : ℝ) : ℝ := 256*(1-x+x^2)^3/(x^2*(1-x)^2)
def tval (u : ℝ) : ℝ := 16*(1-u^2)^2/u^2
def cubeProduct (v : ℝ) : ℝ := 144+16*(1-v)^4/v^2

theorem eta_pos : 0 < eta := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  unfold eta
  nlinarith

theorem eta_square : eta^2 = lam := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold eta lam
  nlinarith

theorem lam_inverse : lam * (3+2*Real.sqrt 2) = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold lam
  nlinarith

theorem lam_pos : 0 < lam := by
  rw [← eta_square]
  exact pow_pos eta_pos 2

theorem lam_lt_one : lam < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  unfold lam
  nlinarith

theorem inv_lam : lam⁻¹ = 3+2*Real.sqrt 2 := by
  have h := lam_inverse
  have hn : lam ≠ 0 := ne_of_gt lam_pos
  rw [← one_div]
  apply (div_eq_iff hn).2
  rw [mul_comm]
  exact h.symm

theorem thickness_adjacent (u : ℝ) (hu : 0 ≤ u) :
    (1+u)*hL u = 1-u := by
  unfold hL
  field_simp

theorem hL_nonneg (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ hL u := by
  unfold hL
  exact div_nonneg (by linarith) (by linarith)

theorem hL_le_one (u : ℝ) (h0 : 0 ≤ u) : hL u ≤ 1 := by
  unfold hL
  exact (div_le_iff₀ (by linarith : 0 < 1+u)).2 (by linarith)

theorem hL_pos (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) : 0 < hL u := by
  unfold hL
  exact div_pos (by linarith) (by linarith)

theorem hL_lt_one (u : ℝ) (h0 : 0 < u) : hL u < 1 := by
  unfold hL
  exact (div_lt_iff₀ (by linarith : 0 < 1+u)).2 (by linarith)

theorem hL_involution (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    hL (hL u) = u := by
  have ha := hL_nonneg u h0 h1
  apply (div_eq_iff (by linarith : 1+hL u ≠ 0)).2
  have hs := thickness_adjacent u h0
  nlinarith

theorem hL_strictAnti (u w : ℝ) (hu : 0 ≤ u) (huw : u < w) : hL w < hL u := by
  unfold hL
  apply (div_lt_div_iff₀ (by linarith : 0 < 1+w) (by linarith : 0 < 1+u)).2
  nlinarith

theorem fricke_symmetric (u : ℝ) (hu : 0 ≤ u) :
    (1+u)*(1+hL u) = 2 := by
  have := thickness_adjacent u hu
  nlinarith

theorem fricke_sum (u : ℝ) (hu : 0 ≤ u) :
    u+hL u = 1-cyl u := by
  unfold cyl
  have := fricke_symmetric u hu
  nlinarith

theorem fricke_equal_volume (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    cyl (hL u) = cyl u := by
  unfold cyl
  rw [hL_involution u hu h1]
  ring

theorem cylinder_deficit (u : ℝ) (hu : 0 ≤ u) :
    lam-cyl u = (u-eta)^2/(1+u) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold lam cyl hL eta
  field_simp
  nlinarith

theorem cylinder_max (u : ℝ) (hu : 0 ≤ u) :
    cyl u ≤ lam := by
  have hh := cylinder_deficit u hu
  have h : 0 ≤ (u-eta)^2/(1+u) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem cylinder_max_iff (u : ℝ) (hu : 0 ≤ u) :
    cyl u = lam ↔ u = eta := by
  have h := cylinder_deficit u hu
  constructor
  · intro he
    rw [he, sub_self] at h
    have hh : (u-eta)^2 = 0 := by
      have := (div_eq_zero_iff).1 h.symm
      rcases this with q|q
      · exact q
      · exfalso; linarith
    nlinarith
  · rintro rfl
    rw [sub_self] at h
    norm_num at h
    linarith

theorem fricke_discriminant (u : ℝ) (hu : 0 ≤ u) :
    (u-hL u)^2 = (lam-cyl u)*(lam⁻¹-cyl u) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsum := fricke_sum u hu
  have h : (u+hL u)^2 = (1-cyl u)^2 := congrArg (fun x : ℝ => x^2) hsum
  rw [inv_lam]
  unfold lam cyl at *
  nlinarith

theorem fricke_roots (u : ℝ) (hu : 0 ≤ u) :
    u^2-(1-cyl u)*u+cyl u = 0 ∧
    (hL u)^2-(1-cyl u)*hL u+cyl u = 0 := by
  have hsum := fricke_sum u hu
  unfold cyl at *
  constructor <;> nlinarith [congrArg (fun x : ℝ => x*u) hsum,
    congrArg (fun x : ℝ => x*hL u) hsum]

theorem sqrt_argument (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sqrt (1-4*argument u) = hL u := by
  have hsq : 1-4*argument u = (hL u)^2 := by
    unfold argument hL
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (hL_nonneg u hu h1)]

theorem catalan_argument (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    catalanClosed (argument u) = 1+u := by
  unfold catalanClosed
  rw [sqrt_argument u hu h1]
  apply (div_eq_iff (by linarith [hL_nonneg u hu h1] : 1+hL u ≠ 0)).2
  linarith [fricke_symmetric u hu, mul_comm (1+u) (1+hL u)]

theorem lehmer_one (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    lehmerOneClosed (argument u) = 2*Real.log (1+u) := by
  unfold lehmerOneClosed
  rw [catalan_argument u hu h1]

theorem lehmer_two (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    lehmerTwoClosed (argument u) = 2*Real.log (1+u)-u := by
  change 2*Real.log (2/(1+Real.sqrt (1-4*argument u))) -
    (1-Real.sqrt (1-4*argument u))/(1+Real.sqrt (1-4*argument u)) = _
  rw [sqrt_argument u hu h1]
  have hh : 2/(1+hL u) = 1+u := by
    apply (div_eq_iff (by linarith [hL_nonneg u hu h1] : 1+hL u ≠ 0)).2
    linarith [fricke_symmetric u hu, mul_comm (1+u) (1+hL u)]
  rw [hh]
  change 2*Real.log (1+u)-hL (hL u) = _
  rw [hL_involution u hu h1]

theorem fricke_catalan_product (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    catalanClosed (argument u)*catalanClosed (argument (hL u)) = 2 := by
  rw [catalan_argument u hu h1,
    catalan_argument (hL u) (hL_nonneg u hu h1) (hL_le_one u hu)]
  exact fricke_symmetric u hu

theorem fricke_lehmer_one (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    lehmerOneClosed (argument u)+lehmerOneClosed (argument (hL u)) = Real.log 4 := by
  rw [lehmer_one u hu h1,
    lehmer_one (hL u) (hL_nonneg u hu h1) (hL_le_one u hu)]
  have h := Real.log_mul (by linarith : 1+u ≠ 0)
    (by linarith [hL_nonneg u hu h1] : 1+hL u ≠ 0)
  rw [fricke_symmetric u hu] at h
  have h4 := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)
  norm_num at h4
  linarith

theorem fricke_lehmer_two (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    lehmerTwoClosed (argument u)+lehmerTwoClosed (argument (hL u)) =
      Real.log 4-1+cyl u := by
  have h := fricke_lehmer_one u hu h1
  rw [lehmer_one u hu h1, lehmer_one (hL u) (hL_nonneg u hu h1)
      (hL_le_one u hu)] at h
  rw [lehmer_two u hu h1, lehmer_two (hL u) (hL_nonneg u hu h1)
      (hL_le_one u hu)]
  linarith [fricke_sum u hu]

theorem apex_dual : hL (1/4) = 3/5 := by norm_num [hL]
theorem apex_arg : argument (1/4) = 4/25 := by norm_num [argument]
theorem dual_apex_arg : argument (3/5) = 15/64 := by norm_num [argument]
theorem apex_catalan : catalanClosed (4/25) = 5/4 := by
  rw [← apex_arg, catalan_argument]
  all_goals norm_num
theorem dual_apex_catalan : catalanClosed (15/64) = 8/5 := by
  rw [← dual_apex_arg, catalan_argument]
  all_goals norm_num

theorem apex_CM (C : ℝ) (hC : C^2 = 5/2) : catalanClosed (4/25) = C^2/2 := by
  rw [apex_catalan, hC]
  norm_num

theorem dual_apex_CM (C : ℝ) (hC : C^2 = 5/2) :
    catalanClosed (15/64) = 4/C^2 := by
  rw [dual_apex_catalan, hC]
  norm_num

theorem j_T (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    legendreJ (u^2) = (tval u+16)^3/tval u := by
  have h0 : u ≠ 0 := ne_of_gt hu
  have h1 : 1-u^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hu1) (by linarith : 0<1+u)]
  unfold legendreJ tval
  field_simp
  ring

theorem t_product (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    tval u * tval (hL u) = 4096 := by
  have h0 : u ≠ 0 := ne_of_gt hu
  have h1 : 1-u ≠ 0 := by linarith
  have h2 : 1+u ≠ 0 := by linarith
  unfold tval hL
  field_simp
  ring

theorem tval_square (u : ℝ) (hu : u ≠ 0) :
    tval u = (4*(1/u-u))^2 := by
  unfold tval
  field_simp
  ring

theorem t_sqrt_product (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    4*(1/u-u)*(4*(1/hL u-hL u)) = 64 := by
  have h0 : u ≠ 0 := ne_of_gt hu
  have h1 : 1-u ≠ 0 := by linarith
  have h2 : 1+u ≠ 0 := by linarith
  unfold hL
  field_simp
  ring

theorem t_sqrt_sum (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    4*(1/u-u)+4*(1/hL u-hL u) = 4*(1-cyl u)^2/cyl u := by
  have h0 : u ≠ 0 := ne_of_gt hu
  have h1 : hL u ≠ 0 := ne_of_gt (hL_pos u hu.le hu1)
  have hs := fricke_sum u hu.le
  have hs2 : 1-cyl u = u+hL u := by linarith
  rw [hs2]
  unfold cyl at *
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*(u*hL u)) hs]

theorem t_sum (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    tval u+tval (hL u) = cubeProduct (cyl u)-272 := by
  rw [tval_square u (ne_of_gt hu), tval_square (hL u)
    (ne_of_gt (hL_pos u hu.le hu1))]
  have h := t_sqrt_sum u hu hu1
  have hs : (4*(1/u-u)+4*(1/hL u-hL u))^2 =
    (4*(1-cyl u)^2/cyl u)^2 := congrArg (fun x : ℝ => x^2) h
  have hp := t_sqrt_product u hu hu1
  have hh : (4*(1-cyl u)^2/cyl u)^2 = cubeProduct (cyl u)-144 := by
    unfold cubeProduct
    ring
  rw [hh] at hs
  nlinarith

theorem j_product (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    legendreJ (u^2)*legendreJ ((hL u)^2) = (cubeProduct (cyl u))^3 := by
  have hw := hL_pos u hu.le hu1
  have hw1 := hL_lt_one u hu
  rw [j_T u hu hu1, j_T (hL u) hw hw1, div_mul_div_comm,
    ← mul_pow, t_product u hu hu1]
  have hp := t_product u hu hu1
  have hs := t_sum u hu hu1
  have hh : (tval u+16)*(tval (hL u)+16) = 16*cubeProduct (cyl u) := by
    nlinarith
  rw [hh]
  ring

theorem cube_deficit (v : ℝ) (hv : 0 < v) :
    cubeProduct v-400 = 16*(1+v)^2/v^2*(lam-v)*(lam⁻¹-v) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [inv_lam]
  unfold cubeProduct lam
  field_simp
  ring_nf
  rw [hs]
  ring

theorem cube_bound (v : ℝ) (hv : 0 < v) (hvl : v ≤ lam) :
    400 ≤ cubeProduct v := by
  have h := cube_deficit v hv
  have hi : v ≤ lam⁻¹ := by
    rw [inv_lam]
    have := lam_lt_one
    linarith [Real.sqrt_nonneg (2:ℝ)]
  have hnon : 0 ≤ 16*(1+v)^2/v^2*(lam-v)*(lam⁻¹-v) := by
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hvl)) (sub_nonneg.mpr hi)
  linarith

theorem j_bound (u : ℝ) (hu : 0 < u) (h1 : u < 1) :
    (8000:ℝ)^2 ≤ legendreJ (u^2)*legendreJ ((hL u)^2) := by
  rw [j_product u hu h1]
  have hv : 0 < cyl u := mul_pos hu (hL_pos u hu.le h1)
  have hc := cube_bound (cyl u) hv (cylinder_max u hu.le)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) hc 3
  norm_num at h
  norm_num
  exact h

end
end M15V641.Chapter19

/- Kernel axiom report. -/
#print axioms M15V641.Chapter19.hL
#print axioms M15V641.Chapter19.cyl
#print axioms M15V641.Chapter19.eta
#print axioms M15V641.Chapter19.lam
#print axioms M15V641.Chapter19.argument
#print axioms M15V641.Chapter19.catalanClosed
#print axioms M15V641.Chapter19.lehmerOneClosed
#print axioms M15V641.Chapter19.lehmerTwoClosed
#print axioms M15V641.Chapter19.legendreJ
#print axioms M15V641.Chapter19.tval
#print axioms M15V641.Chapter19.cubeProduct
#print axioms M15V641.Chapter19.eta_pos
#print axioms M15V641.Chapter19.eta_square
#print axioms M15V641.Chapter19.lam_inverse
#print axioms M15V641.Chapter19.lam_pos
#print axioms M15V641.Chapter19.lam_lt_one
#print axioms M15V641.Chapter19.inv_lam
#print axioms M15V641.Chapter19.thickness_adjacent
#print axioms M15V641.Chapter19.hL_nonneg
#print axioms M15V641.Chapter19.hL_le_one
#print axioms M15V641.Chapter19.hL_pos
#print axioms M15V641.Chapter19.hL_lt_one
#print axioms M15V641.Chapter19.hL_involution
#print axioms M15V641.Chapter19.hL_strictAnti
#print axioms M15V641.Chapter19.fricke_symmetric
#print axioms M15V641.Chapter19.fricke_sum
#print axioms M15V641.Chapter19.fricke_equal_volume
#print axioms M15V641.Chapter19.cylinder_deficit
#print axioms M15V641.Chapter19.cylinder_max
#print axioms M15V641.Chapter19.cylinder_max_iff
#print axioms M15V641.Chapter19.fricke_discriminant
#print axioms M15V641.Chapter19.fricke_roots
#print axioms M15V641.Chapter19.sqrt_argument
#print axioms M15V641.Chapter19.catalan_argument
#print axioms M15V641.Chapter19.lehmer_one
#print axioms M15V641.Chapter19.lehmer_two
#print axioms M15V641.Chapter19.fricke_catalan_product
#print axioms M15V641.Chapter19.fricke_lehmer_one
#print axioms M15V641.Chapter19.fricke_lehmer_two
#print axioms M15V641.Chapter19.apex_dual
#print axioms M15V641.Chapter19.apex_arg
#print axioms M15V641.Chapter19.dual_apex_arg
#print axioms M15V641.Chapter19.apex_catalan
#print axioms M15V641.Chapter19.dual_apex_catalan
#print axioms M15V641.Chapter19.apex_CM
#print axioms M15V641.Chapter19.dual_apex_CM
#print axioms M15V641.Chapter19.j_T
#print axioms M15V641.Chapter19.t_product
#print axioms M15V641.Chapter19.tval_square
#print axioms M15V641.Chapter19.t_sqrt_product
#print axioms M15V641.Chapter19.t_sqrt_sum
#print axioms M15V641.Chapter19.t_sum
#print axioms M15V641.Chapter19.j_product
#print axioms M15V641.Chapter19.cube_deficit
#print axioms M15V641.Chapter19.cube_bound
#print axioms M15V641.Chapter19.j_bound
