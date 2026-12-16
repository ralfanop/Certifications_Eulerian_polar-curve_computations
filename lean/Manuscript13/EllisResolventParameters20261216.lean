import Manuscript13.EllisWeakSobolev20261127

/-! Resolvent identity and quantitative dependence on the positive
spectral shift for the actual free Ellis resolvent. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Manuscript13.EllisResolventParameters20261216
noncomputable section
open Manuscript13.EllisComplexResolvent20261127
open Manuscript13.EllisSobolevDomain20261127
open Manuscript13.EllisWeakSobolev20261127
open Manuscript13.MellinPlancherelMultiplier20261124 (mulOperator_norm_lower)

theorem symbol_shift (k l x : ℝ) : symbol l x = symbol k x + (l^2-k^2) := by
  unfold symbol
  ring

theorem multiplier_origin (k : ℝ) : multiplier k 0 = ((1/k^2 : ℝ) : ℂ) := by
  simp [multiplier,symbol]

theorem multiplier_even (k x : ℝ) : multiplier k (-x) = multiplier k x := by
  simp [multiplier,symbol,mul_neg]

theorem multiplier_re_positive (k x : ℝ) (hk : 0 < k) :
    0 < (multiplier k x).re := by
  simp only [multiplier,Complex.ofReal_re]
  exact one_div_pos.mpr (symbol_pos k x hk)

theorem multiplier_im_zero (k x : ℝ) : (multiplier k x).im = 0 := by
  simp [multiplier]

theorem multiplier_norm_eq (k x : ℝ) (hk : 0 < k) :
    ‖multiplier k x‖ = 1/symbol k x := by
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (symbol_pos k x hk))]

theorem multiplier_antitone_shift (k l x : ℝ) (hk : 0 < k) (hkl : k ≤ l) :
    ‖multiplier l x‖ ≤ ‖multiplier k x‖ := by
  rw [multiplier_norm_eq l x (hk.trans_le hkl),multiplier_norm_eq k x hk]
  apply one_div_le_one_div_of_le (symbol_pos k x hk)
  unfold symbol
  nlinarith [mul_nonneg (sub_nonneg.mpr hkl) (show 0 ≤ l+k by linarith)]

theorem multiplier_antitone_frequency (k x y : ℝ) (hk : 0 < k) (hxy : |x| ≤ |y|) :
    ‖multiplier k y‖ ≤ ‖multiplier k x‖ := by
  rw [multiplier_norm_eq k y hk,multiplier_norm_eq k x hk]
  apply one_div_le_one_div_of_le (symbol_pos k x hk)
  unfold symbol
  have hs : x^2 ≤ y^2 := by
    nlinarith [sq_abs x,sq_abs y,mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (abs_nonneg x) (abs_nonneg y))]
  nlinarith [mul_nonneg (sq_nonneg (2*Real.pi)) (sub_nonneg.mpr hs)]

theorem multiplier_scaling (k x c : ℝ) (hc : 0 < c) :
    multiplier (c*k) (c*x) = ((1/c^2 : ℝ) : ℂ)*multiplier k x := by
  unfold multiplier symbol
  rw [← Complex.ofReal_mul]
  congr 1
  rw [show (2*Real.pi*(c*x))^2+(c*k)^2 = c^2*((2*Real.pi*x)^2+k^2) by ring]
  rw [one_div,mul_inv_rev]
  ring

theorem multiplier_resolvent_identity (k l x : ℝ) (hk : 0 < k) (hl : 0 < l) :
    multiplier k x - multiplier l x =
      ((l^2-k^2 : ℝ) : ℂ)*multiplier k x*multiplier l x := by
  unfold multiplier
  rw [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  field_simp [(symbol_pos k x hk).ne',(symbol_pos l x hl).ne']
  unfold symbol
  ring

theorem multiplier_difference_bound (k l x : ℝ) (hk : 0 < k) (hl : 0 < l) :
    ‖multiplier k x-multiplier l x‖ ≤ |l^2-k^2|/(k^2*l^2) := by
  rw [multiplier_resolvent_identity k l x hk hl,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |l^2-k^2| *(1/k^2)*(1/l^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (multiplier_bound k hk x) (abs_nonneg _))
        (multiplier_bound l hl x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem resolvent_commutes (k l : ℝ) (hk : 0 < k) (hl : 0 < l) (f : H) :
    freeResolvent k hk (freeResolvent l hl f) =
      freeResolvent l hl (freeResolvent k hk f) := by
  apply fourier.injective
  apply Lp.ext
  filter_upwards [freeResolvent_fourier_ae k hk (freeResolvent l hl f),
    freeResolvent_fourier_ae l hl f,freeResolvent_fourier_ae l hl (freeResolvent k hk f),
    freeResolvent_fourier_ae k hk f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem resolvent_identity_apply (k l : ℝ) (hk : 0 < k) (hl : 0 < l) (f : H) :
    freeResolvent k hk f-freeResolvent l hl f =
      ((l^2-k^2 : ℝ) : ℂ) • freeResolvent k hk (freeResolvent l hl f) := by
  apply fourier.injective
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (fourier (freeResolvent k hk f)) (fourier (freeResolvent l hl f)),
    Lp.coeFn_smul ((l^2-k^2 : ℝ) : ℂ) (fourier (freeResolvent k hk (freeResolvent l hl f))),
    freeResolvent_fourier_ae k hk f,freeResolvent_fourier_ae l hl f,
    freeResolvent_fourier_ae k hk (freeResolvent l hl f)] with x hsub hsm h1 h2 h3
  rw [hsub,hsm]
  change fourier (freeResolvent k hk f) x-fourier (freeResolvent l hl f) x = ((l^2-k^2 : ℝ) : ℂ)*fourier (freeResolvent k hk (freeResolvent l hl f)) x
  rw [h1,h2,h3,h2]
  change multiplier k x*fourier f x-multiplier l x*fourier f x =
    ((l^2-k^2 : ℝ) : ℂ)*(multiplier k x*(multiplier l x*fourier f x))
  rw [← sub_mul,multiplier_resolvent_identity k l x hk hl]
  ring

theorem resolvent_identity_operator (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    freeResolvent k hk-freeResolvent l hl =
      ((l^2-k^2 : ℝ) : ℂ) • (freeResolvent k hk).comp (freeResolvent l hl) := by
  apply ContinuousLinearMap.ext
  intro f
  exact resolvent_identity_apply k l hk hl f

theorem resolvent_difference_norm (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    ‖freeResolvent k hk-freeResolvent l hl‖ ≤ |l^2-k^2|/(k^2*l^2) := by
  rw [resolvent_identity_operator k l hk hl,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |l^2-k^2| *(‖freeResolvent k hk‖*‖freeResolvent l hl‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
    _ ≤ |l^2-k^2| *((1/k^2)*(1/l^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (freeResolvent_norm_le k hk)
        (freeResolvent_norm_le l hl) (norm_nonneg _) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

theorem shiftedGraph_change (k l : ℝ) (u f : H) (h : shiftedGraph k u f) :
    shiftedGraph l u (f+((l^2-k^2 : ℝ) : ℂ) • u) := by
  unfold shiftedGraph at *
  rw [map_add,map_smul]
  filter_upwards [h,Lp.coeFn_add (fourier f) (((l^2-k^2 : ℝ) : ℂ) • fourier u),
    Lp.coeFn_smul ((l^2-k^2 : ℝ) : ℂ) (fourier u)] with x hx ha hs
  rw [ha]
  change (symbol l x : ℂ)*fourier u x = fourier f x + (((l^2-k^2 : ℝ) : ℂ) • fourier u) x
  rw [hs]
  change (symbol l x : ℂ)*fourier u x = fourier f x + ((l^2-k^2 : ℝ) : ℂ)*fourier u x
  rw [← hx,symbol_shift k l x]
  push_cast
  change (↑(symbol k x) + ↑(l^2-k^2) : ℂ)*fourier u x =
    ↑(symbol k x)*fourier u x+↑(l^2-k^2)*fourier u x
  ring

theorem shiftedGraph_change_iff (k l : ℝ) (u f : H) :
    shiftedGraph k u f ↔ shiftedGraph l u (f+((l^2-k^2 : ℝ) : ℂ) • u) := by
  constructor
  · exact shiftedGraph_change k l u f
  · intro h
    have hh := shiftedGraph_change l k u _ h
    have he : f+((l^2-k^2 : ℝ) : ℂ) • u+((k^2-l^2 : ℝ) : ℂ) • u = f := by
      rw [add_assoc,← add_smul,← Complex.ofReal_add,show l^2-k^2+(k^2-l^2)=0 by ring]
      simp
    rw [he] at hh
    exact hh

theorem resolvent_shift_reconstruct (k l : ℝ) (hk : 0 < k) (hl : 0 < l) (f : H) :
    freeResolvent l hl (f+((l^2-k^2 : ℝ) : ℂ) • freeResolvent k hk f) = freeResolvent k hk f := by
  symm
  exact freeResolvent_graph_unique l hl _ _
    (shiftedGraph_change k l _ _ (freeResolvent_graph k hk f))

theorem resolvent_injective (k : ℝ) (hk : 0 < k) :
    Function.Injective (freeResolvent k hk) := by
  intro f g h
  have hf := freeResolvent_graph k hk f
  have hg := freeResolvent_graph k hk g
  rw [h] at hf
  apply fourier.injective
  apply Lp.ext
  filter_upwards [hf,hg] with x hx hy
  exact hx.symm.trans hy

theorem resolvent_zero_iff (k : ℝ) (hk : 0 < k) (f : H) :
    freeResolvent k hk f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply resolvent_injective k hk
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

theorem shiftedGraph_singlevalued (k : ℝ) (u f g : H)
    (hf : shiftedGraph k u f) (hg : shiftedGraph k u g) : f = g := by
  apply fourier.injective
  apply Lp.ext
  filter_upwards [hf,hg] with x hx hy
  exact hx.symm.trans hy

theorem shiftedGraph_closed_set (k : ℝ) (hk : 0 < k) :
    IsClosed {p : H × H | shiftedGraph k p.1 p.2} := by
  have he : {p : H × H | shiftedGraph k p.1 p.2} =
      {p | p.1 = freeResolvent k hk p.2} := by
    ext p
    constructor
    · exact freeResolvent_graph_unique k hk p.1 p.2
    · intro h
      change p.1 = freeResolvent k hk p.2 at h
      change shiftedGraph k p.1 p.2
      rw [h]
      exact freeResolvent_graph k hk p.2
  rw [he]
  exact isClosed_eq continuous_fst ((freeResolvent k hk).continuous.comp continuous_snd)

theorem resolvent_weak_domain (k : ℝ) (hk : 0 < k) (f : H) :
    weakH2 (freeResolvent k hk f) :=
  (graph_iff_weakH2 k _).mp ⟨f,freeResolvent_graph k hk f⟩

theorem resolvent_common_range (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    Set.range (freeResolvent k hk) = Set.range (freeResolvent l hl) := by
  ext u
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,resolvent_shift_reconstruct k l hk hl f⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,resolvent_shift_reconstruct l k hl hk f⟩

theorem shiftedGraph_norm_control (k : ℝ) (hk : 0 < k) (u f : H) (h : shiftedGraph k u f) :
    ‖u‖ ≤ ‖f‖/k^2 := by
  rw [freeResolvent_graph_unique k hk u f h]
  calc
    _ ≤ ‖freeResolvent k hk‖*‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1/k^2)*‖f‖ := mul_le_mul_of_nonneg_right (freeResolvent_norm_le k hk) (norm_nonneg _)
    _ = _ := by ring

end
end Manuscript13.EllisResolventParameters20261216
#print axioms Manuscript13.EllisResolventParameters20261216.symbol_shift
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_origin
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_even
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_re_positive
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_im_zero
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_norm_eq
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_antitone_shift
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_antitone_frequency
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_scaling
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_resolvent_identity
#print axioms Manuscript13.EllisResolventParameters20261216.multiplier_difference_bound
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_commutes
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_identity_apply
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_identity_operator
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_difference_norm
#print axioms Manuscript13.EllisResolventParameters20261216.shiftedGraph_change
#print axioms Manuscript13.EllisResolventParameters20261216.shiftedGraph_change_iff
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_shift_reconstruct
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_injective
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_zero_iff
#print axioms Manuscript13.EllisResolventParameters20261216.shiftedGraph_singlevalued
#print axioms Manuscript13.EllisResolventParameters20261216.shiftedGraph_closed_set
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_weak_domain
#print axioms Manuscript13.EllisResolventParameters20261216.resolvent_common_range
#print axioms Manuscript13.EllisResolventParameters20261216.shiftedGraph_norm_control
