import UniformLanczos.ActualProfileRegularity20261205
import Bridge.Saddle.LogA
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set Filter
open scoped Topology ContDiff
open EulerianBridge.Saddle
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualProfilePhiDerivative20261204
open UniformLanczos.ActualProfileRegularity20261205
namespace UniformLanczos.Theorem516AnalyticProfiles20261205

/-- Local holomorphic extension of the actual saddle inverse at every
real interior point. Use Mathlib's analytic inverse theorem and the
already certified strict positivity of the second cumulant. -/
theorem saddle_local_holomorphic (x : ℝ)
    (hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S (x:ℂ) ∧
      S (x:ℂ) = (UniformLanczos.Ip x:ℂ) ∧
      (∀ᶠ y in 𝓝 (x:ℂ), κc 1 (S y) = y) ∧
      (∀ᶠ y : ℝ in 𝓝 x, S (y:ℂ) = (UniformLanczos.Ip y:ℂ)) := by
  let u : ℂ := (UniformLanczos.Ip x:ℂ)
  have hu : u ∈ Udom := ofReal_mem_Udom _
  have hx' : κc 1 u = (x:ℂ) := by
    dsimp [u]
    rw [κc_ofReal]
    exact congrArg (fun t : ℝ => (t:ℂ)) (Lp_Ip' hx)
  have hn : κc 2 u ≠ 0 := by
    dsimp [u]
    rw [κc_ofReal]
    exact Complex.ofReal_ne_zero.mpr (κ_two_pos _).ne'
  let i := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (κc 2 u) hn)
  have hd := (hasDerivAt_κc 1 hu).hasFDerivAt_equiv hn
  have he : fderiv ℂ (κc 1) u = (i : ℂ →L[ℂ] ℂ) := hd.fderiv
  have ha := analyticOnNhd_κc 1 u hu
  have hs : HasStrictFDerivAt (κc 1) (i : ℂ →L[ℂ] ℂ) u := by
    rw [← he]
    exact ha.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph (κc 1)
  have hm : u ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hval : e u = (x:ℂ) := hx'
  have hana : AnalyticAt ℂ e.symm (x:ℂ) := by
    rw [← hval]
    exact e.analyticAt_symm' hm ha he
  have hleft : e.symm (x:ℂ) = u := by
    rw [← hval]
    exact e.left_inv hm
  have htar : (x:ℂ) ∈ e.target := hval ▸ e.map_source hm
  refine ⟨e.symm,hana,hleft,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds htar] with y hy
    exact e.right_inv hy
  · have hc : ContinuousAt (fun y : ℝ => (UniformLanczos.Ip y:ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp
        (UniformLanczos.Ip_continuousOn.continuousAt (Ioo_mem_nhds hx.1 hx.2))
    have hmem : ∀ᶠ y : ℝ in 𝓝 x, (UniformLanczos.Ip y:ℂ) ∈ e.source :=
      hc.preimage_mem_nhds (e.open_source.mem_nhds hm)
    filter_upwards [hmem,Ioo_mem_nhds hx.1 hx.2] with y hy hiy
    have hev : e (UniformLanczos.Ip y:ℂ) = (y:ℂ) := by
      change κc 1 (UniformLanczos.Ip y:ℂ) = (y:ℂ)
      rw [κc_ofReal]
      exact congrArg (fun t : ℝ => (t:ℂ)) (Lp_Ip' hiy)
    calc
      e.symm (y:ℂ) = e.symm (e (UniformLanczos.Ip y:ℂ)) := congrArg (fun z : ℂ => e.symm z) hev.symm
      _ = (UniformLanczos.Ip y:ℂ) := e.left_inv hy

/-- All saddle cumulants have the corresponding holomorphic germs.
This identifies the actual functions, not arbitrary extensions. -/
theorem saddle_cumulant_holomorphic (x : ℝ)
    (hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)) (n : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x:ℂ) ∧
      (∀ᶠ y : ℝ in 𝓝 x, F (y:ℂ) = (κ n (UniformLanczos.Ip y):ℂ)) := by
  obtain ⟨S,hS,hs,_,hreal⟩ := saddle_local_holomorphic x hx
  refine ⟨fun z => κc n (S z),?_,?_⟩
  · have hm : S (x:ℂ) ∈ Udom := by rw [hs]; exact ofReal_mem_Udom _
    exact (analyticOnNhd_κc n _ hm).comp' hS
  · filter_upwards [hreal] with y hy
    rw [hy,κc_ofReal]

/-- Real analyticity of the actual inverse on the full interval,
including zero. It follows by restriction of the holomorphic germ. -/
theorem actual_saddle_analytic :
    AnalyticOnNhd ℝ UniformLanczos.Ip (Set.Ioo (-(1/2):ℝ) (1/2)) := by
  intro x hx
  obtain ⟨S,hS,_,_,hreal⟩ := saddle_local_holomorphic x hx
  have hc : ContDiffAt ℂ ω S (x:ℂ) := hS.contDiffAt
  apply hc.real_of_complex.analyticAt.congr
  filter_upwards [hreal] with y hy
  rw [hy,Complex.ofReal_re]

theorem actual_saddle_cumulants_analytic (n : ℕ) :
    AnalyticOnNhd ℝ (fun y => κ n (UniformLanczos.Ip y))
      (Set.Ioo (-(1/2):ℝ) (1/2)) := by
  intro x hx
  obtain ⟨F,hF,hreal⟩ := saddle_cumulant_holomorphic x hx n
  have hc : ContDiffAt ℂ ω F (x:ℂ) := hF.contDiffAt
  apply hc.real_of_complex.analyticAt.congr
  filter_upwards [hreal] with y hy
  rw [hy,Complex.ofReal_re]

/-- Apply the existing analytic inverse theorem to the MRS profile,
using the already certified positive derivative. The sole remaining
input here is analyticity of the actual MRS parameter integral. -/
theorem mrs_inverse_analytic
    (hH : AnalyticOnNhd ℝ UniformLanczos.Profile.H
      (Set.Ioo 0 (1/2:ℝ))) :
    AnalyticOnNhd ℝ UniformLanczos.Profile.ξ (Set.Ioi 0) := by
  intro x hx
  let u := UniformLanczos.Profile.ξ x
  have hu : u ∈ Set.Ioo 0 (1/2:ℝ) := (UniformLanczos.Profile.ξ_spec hx).1
  have heq : UniformLanczos.Profile.H u = x := (UniformLanczos.Profile.ξ_spec hx).2
  have hn := (phi_derivative_positive hu.1 hu.2).ne'
  let i := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (deriv UniformLanczos.Profile.H u) hn)
  have ha := hH u hu
  have hd := ha.differentiableAt.hasDerivAt.hasFDerivAt_equiv hn
  have he : fderiv ℝ UniformLanczos.Profile.H u = (i : ℝ →L[ℝ] ℝ) := hd.fderiv
  have hs : HasStrictFDerivAt UniformLanczos.Profile.H (i : ℝ →L[ℝ] ℝ) u := by
    rw [← he]
    exact ha.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph UniformLanczos.Profile.H
  have hm : u ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hval : e u = x := heq
  have hA : AnalyticAt ℝ e.symm x := by
    rw [← hval]
    exact e.analyticAt_symm' hm ha he
  apply hA.congr
  have hc : ContinuousAt UniformLanczos.Profile.ξ x :=
    UniformLanczos.Profile.ξ_continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hmem : ∀ᶠ y : ℝ in 𝓝 x, UniformLanczos.Profile.ξ y ∈ e.source :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hm)
  filter_upwards [hmem,Ioi_mem_nhds hx] with y hy hy'
  have hev : e (UniformLanczos.Profile.ξ y) = y :=
    (UniformLanczos.Profile.ξ_spec hy').2
  calc
    e.symm y = e.symm (e (UniformLanczos.Profile.ξ y)) := congrArg (fun t : ℝ => e.symm t) hev.symm
    _ = UniformLanczos.Profile.ξ y := e.left_inv hy

theorem mrs_leading_and_denominator
    (hH : AnalyticOnNhd ℝ UniformLanczos.Profile.H (Set.Ioo 0 (1/2:ℝ))) :
    AnalyticOnNhd ℝ leading (Set.Ioi 0) ∧
    AnalyticOnNhd ℝ (fun a => 2*deriv UniformLanczos.Profile.H (2*leading a))
      (Set.Ioi 0) := by
  have hξ := mrs_inverse_analytic hH
  have hlead : AnalyticOnNhd ℝ leading (Set.Ioi 0) := by
    intro a ha
    unfold leading
    exact (hξ a ha).div analyticAt_const (by norm_num)
  refine ⟨hlead,?_⟩
  intro a ha
  have he : 2*leading a = UniformLanczos.Profile.ξ a := by unfold leading; ring
  have hm : 2*leading a ∈ Set.Ioo 0 (1/2:ℝ) := by
    rw [he]
    exact (UniformLanczos.Profile.ξ_spec ha).1
  have hg : AnalyticAt ℝ (fun x => 2*leading x) a :=
    analyticAt_const.mul (hlead a ha)
  have hcomp : AnalyticAt ℝ (fun x : ℝ => deriv UniformLanczos.Profile.H (2*leading x)) a :=
    AnalyticAt.comp' (g := deriv UniformLanczos.Profile.H)
      (f := fun x : ℝ => 2*leading x) (hH.deriv _ hm) hg
  exact analyticAt_const.mul hcomp

end UniformLanczos.Theorem516AnalyticProfiles20261205
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.saddle_local_holomorphic
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.saddle_cumulant_holomorphic
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.actual_saddle_analytic
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.actual_saddle_cumulants_analytic
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.mrs_inverse_analytic
#print axioms UniformLanczos.Theorem516AnalyticProfiles20261205.mrs_leading_and_denominator
