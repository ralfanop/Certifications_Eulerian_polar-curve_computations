import SpecialImaginaryPoint.M14ClosedMagneticConfinement

/-! Actual localization of the compactness problem for the magnetic
form and resolvent. Use the established exterior tail and the
classical finite-discretization criterion, not a new proof of it.
The remaining local compactness hypothesis is explicitly retained. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.MagneticCompactnessReduction
open Manuscript14.ClosedMagneticConfinement Manuscript14.MagneticConfinementCore
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.ActualFriedrichsOperator Manuscript14.ConcreteFriedrichsForm
open Manuscript14.MagneticUniformTrace MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

def interior (q0 : Plane) (r : ℝ) : Set Plane := (exterior q0 r)ᶜ

theorem interior_measurable (q0 : Plane) (r : ℝ) : MeasurableSet (interior q0 r) :=
  (exterior_measurable q0 r).compl

theorem density_L2_integrable (u : H) : Integrable (fun x=>‖u x‖^2) volume := by
  have h := L2.integrable_inner (𝕜:=ℂ) u u
  have he : (fun x : Plane=>⟪u x,u x⟫_ℂ) = fun x=>(‖u x‖^2:ℂ) := by
    funext x
    apply Complex.ext <;> simp [RCLike.inner_apply,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
  rw [he] at h
  exact Complex.integrable_ofReal.mp h

theorem cut_split (s : Set Plane) (hs : MeasurableSet s) (u : H) :
    ‖cut s u‖^2+‖cut sᶜ u‖^2=‖u‖^2 := by
  rw [norm_rep _ _ (cut_rep s u),norm_rep _ _ (cut_rep sᶜ u),norm_sq_integral]
  exact integral_add_compl hs (density_L2_integrable u)

theorem cut_difference (s : Set Plane) (hs : MeasurableSet s) (u v : H) :
    ‖cut s u-cut s v‖^2+‖cut sᶜ u-cut sᶜ v‖^2=‖u-v‖^2 := by
  change ‖cutCLM s u-cutCLM s v‖^2+‖cutCLM sᶜ u-cutCLM sᶜ v‖^2=_
  rw [← map_sub,← map_sub]
  exact cut_split s hs _

theorem cut_distance (s : Set Plane) (hs : MeasurableSet s) (u v : H) :
    dist u v≤dist (cut s u) (cut s v)+‖cut sᶜ u‖+‖cut sᶜ v‖ := by
  have h := cut_difference s hs u v
  have he := norm_sub_le (cut sᶜ u) (cut sᶜ v)
  have h1 : ‖u-v‖≤‖cut s u-cut s v‖+‖cut sᶜ u-cut sᶜ v‖ := by
    by_contra! hn
    have hpos := mul_pos (sub_pos.mpr hn)
      (show 0<‖u-v‖+(‖cut s u-cut s v‖+‖cut sᶜ u-cut sᶜ v‖) by positivity)
    nlinarith [mul_nonneg (norm_nonneg (cut s u-cut s v)) (norm_nonneg (cut sᶜ u-cut sᶜ v))]
  rw [dist_eq_norm,dist_eq_norm]
  linarith

theorem localized_distance (q0 : Plane) (r : ℝ) (u v : H) :
    dist u v≤dist (cut (interior q0 r) u) (cut (interior q0 r) v)+
      ‖cut (exterior q0 r) u‖+‖cut (exterior q0 r) v‖ := by
  simpa [interior] using cut_distance (interior q0 r) (interior_measurable q0 r) u v

/-- Specific compactness reduction for this manuscript's L² form
embedding: interior finite discretizations plus uniform tails. -/
theorem localized_totalBounded (q0 : Plane) (K : Set H)
    (hloc : ∀ r>0,TotallyBounded (cut (interior q0 r) '' K))
    (htail : ∀ ε>0,∃ r>0,∀ u∈K,‖cut (exterior q0 r) u‖<ε) :
    TotallyBounded K := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨r,hr,ht⟩ := htail (ε/8) (by positivity)
  obtain ⟨t,htfinite,htcover⟩ := Metric.totallyBounded_iff.1 (hloc r hr) (ε/8) (by positivity)
  have hcover (u : K) : ∃ v : t, dist (cut (interior q0 r) u.val) v.val<ε/8 := by
    have h := htcover (show cut (interior q0 r) u.val∈cut (interior q0 r) '' K from ⟨u.val,u.property,rfl⟩)
    rcases mem_iUnion.mp h with ⟨v,hv⟩
    rcases mem_iUnion.mp hv with ⟨hvt,hball⟩
    exact ⟨⟨v,hvt⟩,hball⟩
  choose F hF using hcover
  letI : Fintype t := htfinite.fintype
  refine ⟨t,inferInstance,F,?_⟩
  intro u v huv
  have h1 := hF u
  have h2 := hF v
  rw [huv] at h1
  have hd := dist_triangle (cut (interior q0 r) u.val) (F v).val (cut (interior q0 r) v.val)
  rw [dist_comm (F v).val] at hd
  have he := localized_distance q0 r u.val v.val
  have hu := ht u.val u.property
  have hv := ht v.val v.property
  linarith

def resolventBall (h : ℝ) (a1 a2 : Plane → ℝ) (M : ℝ) : Set H :=
  R h a1 a2 '' Metric.closedBall 0 M

def formBall (h : ℝ) (a1 a2 : Plane → ℝ) (M : ℝ) : Set H :=
  inclusion h a1 a2 '' Metric.closedBall 0 M

theorem resolventBall_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (r : ℝ) (hr : 0<r) (u : H) (hu : u∈resolventBall h a1 a2 M) :
    ‖cut (exterior q0 r) u‖^2≤M^2/(4*h*k*r^2) := by
  obtain ⟨f,hf,rfl⟩ := hu
  have he := resolvent_tail h b k a1 a2 q0 r hh hk hr hb0 ha1 ha2 hb f
  have hnorm : ‖f‖≤M := by simpa [Metric.mem_closedBall,dist_zero_right] using hf
  exact he.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg f) hnorm _) (by positivity))

theorem formBall_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (r : ℝ) (hr : 0<r) (u : H) (hu : u∈formBall h a1 a2 M) :
    ‖cut (exterior q0 r) u‖^2≤M^2/(h*k*r^2) := by
  obtain ⟨v,hv,rfl⟩ := hu
  have he := form_tail_bound h b k a1 a2 q0 r hh hk hr hb0 ha1 ha2 hb v
  have hnorm : ‖v‖≤M := by simpa [Metric.mem_closedBall,dist_zero_right] using hv
  exact he.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) hnorm _) (by positivity))

theorem tail_radius_exists (M D ε : ℝ) (hD : 0<D) (he : 0<ε) :
    ∃ r>0,M^2/(D*r^2)<ε^2 := by
  let r := Real.sqrt (M^2/(D*ε^2))+1
  have hr : 0<r := by dsimp [r]; positivity
  have hs : (Real.sqrt (M^2/(D*ε^2)))^2=M^2/(D*ε^2) := Real.sq_sqrt (by positivity)
  have hh : M^2/(D*ε^2)<r^2 := by
    rw [← hs]
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (M^2/(D*ε^2))]
  refine ⟨r,hr,(div_lt_iff₀ (by positivity)).2 ?_⟩
  have hh' := (div_lt_iff₀ (by positivity : 0<D*ε^2)).mp hh
  nlinarith only [hh']

theorem resolvent_uniform_tails (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x) :
    ∀ ε>0,∃ r>0,∀ u∈resolventBall h a1 a2 M,‖cut (exterior q0 r) u‖<ε := by
  intro ε he
  obtain ⟨r,hr,ht⟩ := tail_radius_exists M (4*h*k) ε (by positivity) he
  refine ⟨r,hr,?_⟩
  intro u hu
  have h := resolventBall_tail h b k a1 a2 q0 M hh hk hb0 hM ha1 ha2 hb r hr u hu
  have hh : ‖cut (exterior q0 r) u‖^2<ε^2 := h.trans_lt ht
  nlinarith [norm_nonneg (cut (exterior q0 r) u)]

theorem form_uniform_tails (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x) :
    ∀ ε>0,∃ r>0,∀ u∈formBall h a1 a2 M,‖cut (exterior q0 r) u‖<ε := by
  intro ε he
  obtain ⟨r,hr,ht⟩ := tail_radius_exists M (h*k) ε (by positivity) he
  refine ⟨r,hr,?_⟩
  intro u hu
  have h := formBall_tail h b k a1 a2 q0 M hh hk hb0 hM ha1 ha2 hb r hr u hu
  have hh : ‖cut (exterior q0 r) u‖^2<ε^2 := h.trans_lt ht
  nlinarith [norm_nonneg (cut (exterior q0 r) u)]

theorem resolvent_local_to_global (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (hloc : ∀ r>0,TotallyBounded (cut (interior q0 r) '' resolventBall h a1 a2 M)) :
    TotallyBounded (resolventBall h a1 a2 M) :=
  localized_totalBounded q0 _ hloc (resolvent_uniform_tails h b k a1 a2 q0 M hh hk hb0 hM ha1 ha2 hb)

theorem form_local_to_global (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (M : ℝ)
    (hh : 0<h) (hk : 0<k) (hb0 : 0≤b) (hM : 0≤M)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (hloc : ∀ r>0,TotallyBounded (cut (interior q0 r) '' formBall h a1 a2 M)) :
    TotallyBounded (formBall h a1 a2 M) :=
  localized_totalBounded q0 _ hloc (form_uniform_tails h b k a1 a2 q0 M hh hk hb0 hM ha1 ha2 hb)

end Manuscript14.MagneticCompactnessReduction

#print axioms Manuscript14.MagneticCompactnessReduction.interior
#print axioms Manuscript14.MagneticCompactnessReduction.interior_measurable
#print axioms Manuscript14.MagneticCompactnessReduction.density_L2_integrable
#print axioms Manuscript14.MagneticCompactnessReduction.cut_split
#print axioms Manuscript14.MagneticCompactnessReduction.cut_difference
#print axioms Manuscript14.MagneticCompactnessReduction.cut_distance
#print axioms Manuscript14.MagneticCompactnessReduction.localized_distance
#print axioms Manuscript14.MagneticCompactnessReduction.localized_totalBounded
#print axioms Manuscript14.MagneticCompactnessReduction.resolventBall
#print axioms Manuscript14.MagneticCompactnessReduction.formBall
#print axioms Manuscript14.MagneticCompactnessReduction.resolventBall_tail
#print axioms Manuscript14.MagneticCompactnessReduction.formBall_tail
#print axioms Manuscript14.MagneticCompactnessReduction.tail_radius_exists
#print axioms Manuscript14.MagneticCompactnessReduction.resolvent_uniform_tails
#print axioms Manuscript14.MagneticCompactnessReduction.form_uniform_tails
#print axioms Manuscript14.MagneticCompactnessReduction.resolvent_local_to_global
#print axioms Manuscript14.MagneticCompactnessReduction.form_local_to_global
