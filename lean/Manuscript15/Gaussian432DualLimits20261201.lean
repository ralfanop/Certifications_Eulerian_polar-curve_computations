import Mathlib

noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.Gaussian432DualLimits20261201

theorem odd_radical :
    Real.sqrt (432*(6/Real.pi)) = 36*Real.sqrt (2/Real.pi) := by
  rw [show (432:ℝ)*(6/Real.pi)=36^2*(2/Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 36)]

theorem even_radical :
    Real.sqrt (432*(24/Real.pi)) = 72*Real.sqrt (2/Real.pi) := by
  rw [show (432:ℝ)*(24/Real.pi)=72^2*(2/Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 72^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 72)]

theorem odd_scale (N s : ℝ) (hN : 0 < N) :
    s/(1/Real.sqrt (12*N)) = Real.sqrt 12*(Real.sqrt N*s) := by
  rw [div_div_eq_mul_div, div_one, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  ring

theorem even_scale (N t : ℝ) (hN : 0 < N) :
    t/(1/Real.sqrt (12*N)) = Real.sqrt 12*(Real.sqrt N*t) :=
  odd_scale N t hN

theorem odd_limit {ι : Type*} (l : Filter ι) (N s : ι → ℝ)
    (hN : ∀ i, 0 < N i)
    (h : Tendsto (fun i => Real.sqrt (N i)*s i) l
      (𝓝 (Real.sqrt (432*(2/Real.pi)/4)))) :
    Tendsto (fun i => s i/(1/Real.sqrt (12*N i))) l
      (𝓝 (Real.sqrt (432*(6/Real.pi)))) := by
  have hh := (tendsto_const_nhds (x := Real.sqrt 12)).mul h
  have he : Real.sqrt 12*Real.sqrt (432*(2/Real.pi)/4)=Real.sqrt (432*(6/Real.pi)) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
    congr 1 <;> ring
  rw [he] at hh
  convert hh using 1
  funext i
  exact odd_scale (N i) (s i) (hN i)

theorem even_limit {ι : Type*} (l : Filter ι) (N t : ι → ℝ)
    (hN : ∀ i, 0 < N i)
    (h : Tendsto (fun i => Real.sqrt (N i)*t i) l
      (𝓝 (Real.sqrt (432*(2/Real.pi))))) :
    Tendsto (fun i => t i/(1/Real.sqrt (12*N i))) l
      (𝓝 (Real.sqrt (432*(24/Real.pi)))) := by
  have hh := (tendsto_const_nhds (x := Real.sqrt 12)).mul h
  have he : Real.sqrt 12*Real.sqrt (432*(2/Real.pi))=Real.sqrt (432*(24/Real.pi)) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
    congr 1 <;> ring
  rw [he] at hh
  convert hh using 1
  funext i
  exact even_scale (N i) (t i) (hN i)

end Manuscript15.Gaussian432DualLimits20261201

#print axioms Manuscript15.Gaussian432DualLimits20261201.odd_radical
#print axioms Manuscript15.Gaussian432DualLimits20261201.even_radical
#print axioms Manuscript15.Gaussian432DualLimits20261201.odd_scale
#print axioms Manuscript15.Gaussian432DualLimits20261201.even_scale
#print axioms Manuscript15.Gaussian432DualLimits20261201.odd_limit
#print axioms Manuscript15.Gaussian432DualLimits20261201.even_limit
