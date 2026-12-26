import M15_V590S_CrossTransport

/-! Exact nonlinear variation identity against the free outgoing wave.
It separates the two horizontal-ray contributions from the vertical
contour contribution, including its orientation. -/
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Threshold

def freeCross (r d f p : ℂ) : ℂ := Complex.exp (-r*d)*(p+r*f)

theorem freeCross_deriv {r : ℂ} {D F G J U : ℝ → ℂ} {t : ℝ}
    (hd : HasDerivAt D (J t) t)
    (hf : HasDerivAt F (J t*G t) t)
    (hg : HasDerivAt G (J t*(U t+r^2)*F t) t) :
    HasDerivAt (fun s => freeCross r (D s) (F s) (G s))
      (J t*U t*Complex.exp (-r*D t)*F t) t := by
  convert ((hd.const_mul (-r)).cexp.mul (hg.add (hf.const_mul r))) using 1
  simp only [freeCross,neg_mul]
  ring

theorem freeCross_transport {r : ℂ} {D F G J U : ℝ → ℂ} {a b : ℝ}
    (hd : ∀ t ∈ [[a,b]], HasDerivAt D (J t) t)
    (hf : ∀ t ∈ [[a,b]], HasDerivAt F (J t*G t) t)
    (hg : ∀ t ∈ [[a,b]], HasDerivAt G (J t*(U t+r^2)*F t) t)
    (hi : IntervalIntegrable (fun t => J t*U t*Complex.exp (-r*D t)*F t) volume a b) :
    freeCross r (D b) (F b) (G b)-freeCross r (D a) (F a) (G a) =
      ∫ t in a..b, J t*U t*Complex.exp (-r*D t)*F t := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => freeCross_deriv (hd t ht) (hf t ht) (hg t ht)) hi

theorem cross_free_identity (r d f₀ p₀ f₁ p₁ : ℂ) :
    f₀*p₁-f₁*p₀ =
      (Complex.exp (r*d)*f₀)*freeCross r d f₁ p₁ -
        (Complex.exp (r*d)*f₁)*freeCross r d f₀ p₀ := by
  have he : Complex.exp (r*d)*Complex.exp (-r*d)=1 := by
    rw [← Complex.exp_add,show r*d+-r*d=0 by ring,Complex.exp_zero]
  unfold freeCross
  rw [show Complex.exp (r*d)*f₀*(Complex.exp (-r*d)*(p₁+r*f₁)) =
      (Complex.exp (r*d)*Complex.exp (-r*d))*(f₀*(p₁+r*f₁)) by ring,
    show Complex.exp (r*d)*f₁*(Complex.exp (-r*d)*(p₀+r*f₀)) =
      (Complex.exp (r*d)*Complex.exp (-r*d))*(f₁*(p₀+r*f₀)) by ring,he]
  ring

theorem scaled_cross_free_identity (s r d f₀ p₀ f₁ p₁ : ℂ) :
    s*(f₀*p₁-f₁*p₀) =
      (Complex.exp (r*d)*f₀)*(s*freeCross r d f₁ p₁) -
        (Complex.exp (r*d)*f₁)*(s*freeCross r d f₀ p₀) := by
  rw [cross_free_identity r d f₀ p₀ f₁ p₁]
  ring

/-- Algebraic conversion of two equal outgoing-ray limits and the
oriented connector integral to the nonlinear cross determinant. In
particular the sign is negative for the jump defined as sheet j minus
sheet zero. Each analytic limit is an explicit hypothesis. -/
theorem cross_limit_of_matching {ι : Type*} {l : Filter ι}
    (s r d f₀ p₀ f₁ p₁ end₁ arc : ι → ℂ) (L C : ℂ)
    (h₀ : Tendsto (fun x => Complex.exp (r x*d x)*f₀ x) l (𝓝 1))
    (h₁ : Tendsto (fun x => Complex.exp (r x*d x)*f₁ x) l (𝓝 1))
    (hfree₀ : Tendsto (fun x => s x*freeCross (r x) (d x) (f₀ x) (p₀ x)) l (𝓝 C))
    (hend : Tendsto (fun x => s x*end₁ x) l (𝓝 C))
    (harc : Tendsto (fun x => s x*arc x) l (𝓝 L))
    (hmatch : ∀ᶠ x in l, freeCross (r x) (d x) (f₁ x) (p₁ x) = end₁ x-arc x) :
    Tendsto (fun x => s x*(f₀ x*p₁ x-f₁ x*p₀ x)) l (𝓝 (-L)) := by
  have h := (h₀.mul (hend.sub harc)).sub (h₁.mul hfree₀)
  rw [one_mul,one_mul,show C-L-C = -L by ring] at h
  apply h.congr'
  filter_upwards [hmatch] with x hx
  symm
  rw [scaled_cross_free_identity (s x) (r x) (d x) (f₀ x) (p₀ x) (f₁ x) (p₁ x),hx,mul_sub]

end M15.Threshold
