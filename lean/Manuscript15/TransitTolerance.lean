import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, thm:grav-transit-weighted and
thm:grav-transit-global-optima, eq:grav-transit-enclosure-e through
eq:grav-transit-enclosure-partial. Scalar inequalities and interval
comparison logic; the 199-order rigorous quadratures and geometric
identification of peaks are not assumed to have been verified here. -/
noncomputable section
namespace Manuscript15.TransitTolerance

def e (p : ℝ) : ℝ := 1/(Real.sqrt (1+p^2)+p)
def T (a d D K A : ℝ) : ℝ := 2*d/a*Real.sqrt (D*K/A)
def functional (d K : ℝ) : ℝ := d*Real.sqrt K
def speed (w : ℝ) : ℝ := w/Real.sqrt (1+w^2)

theorem residual_den_pos (p : ℝ) (hp : 0≤p) :
    0<Real.sqrt (1+p^2)+p := by
  have h : 0<Real.sqrt (1+p^2) := Real.sqrt_pos.2 (by positivity)
  linarith

theorem residual_rationalisation (p : ℝ) (hp : 0≤p) :
    Real.sqrt (1+p^2)-p=e p := by
  unfold e
  apply (eq_div_iff (ne_of_gt (residual_den_pos p hp))).2
  nlinarith [Real.sq_sqrt (by positivity : 0≤1+p^2)]

theorem residual_positive (p : ℝ) (hp : 0≤p) : 0<e p :=
  div_pos (by norm_num) (residual_den_pos p hp)

theorem residual_at_zero : e 0=1 := by norm_num [e]

theorem residual_strict_decrease (p q : ℝ) (hp : 0≤p) (hpq : p<q) :
    e q<e p := by
  unfold e
  have hq : 0≤q := by linarith
  have hs : p^2≤q^2 := by nlinarith [mul_nonneg (show 0≤q-p by linarith) (show 0≤q+p by linarith)]
  have hr : Real.sqrt (1+p^2)≤Real.sqrt (1+q^2) := Real.sqrt_le_sqrt (by linarith)
  apply (div_lt_div_iff₀ (residual_den_pos q hq) (residual_den_pos p hp)).2
  linarith

theorem residual_tail_bound (p : ℝ) (hp : 0<p) :
    e p≤1/(2*p) := by
  unfold e
  have h : p≤Real.sqrt (1+p^2) := by
    calc
      p=Real.sqrt (p^2) := by rw [Real.sqrt_sq_eq_abs,abs_of_pos hp]
      _≤_ := Real.sqrt_le_sqrt (by linarith)
  apply (div_le_div_iff₀ (residual_den_pos p hp.le) (by positivity : 0<2*p)).2
  linarith

theorem residual_weight_decrease (p q h k : ℝ) (hp : 0≤p) (hpq : p<q)
    (hh : 0<h) (hhk : h≤k) :
    e q/k^2<e p/h^2 := by
  have hk : 0<k := lt_of_lt_of_le hh hhk
  have hsq : h^2≤k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhk) (show 0≤k+h by linarith)]
  have he := residual_strict_decrease p q hp hpq
  have hep := residual_positive p hp
  apply (div_lt_div_iff₀ (by positivity : 0<k^2) (by positivity : 0<h^2)).2
  calc
    e q*h^2<e p*h^2 := mul_lt_mul_of_pos_right he (by positivity)
    _≤e p*k^2 := mul_le_mul_of_nonneg_left hsq hep.le

theorem speed_positive (w : ℝ) (hw : 0 < w) : 0<speed w := by
  unfold speed
  positivity

theorem speed_subluminal (w : ℝ) (hw : 0≤w) : speed w<1 := by
  unfold speed
  have hr : 0<Real.sqrt (1+w^2) := Real.sqrt_pos.2 (by positivity)
  apply (div_lt_iff₀ hr).2
  have hs := Real.sq_sqrt (show 0≤1+w^2 by positivity)
  by_contra! h
  nlinarith [mul_nonneg (show 0≤w-Real.sqrt (1+w^2) by linarith)
    (show 0≤w+Real.sqrt (1+w^2) by linarith)]

theorem speed_square (w : ℝ) :
    speed w ^ 2=w^2/(1+w^2) := by
  unfold speed
  rw [div_pow,Real.sq_sqrt (by positivity)]

theorem speed_strict_monotone (u w : ℝ) (hu : 0 ≤ u) (huw : u < w) :
    speed u < speed w := by
  have hw : 0 < w := lt_of_le_of_lt hu huw
  have hs : u^2 < w^2 := by nlinarith [mul_pos (show 0 < w-u by linarith) (show 0 < w+u by linarith)]
  have hsq : speed u ^ 2 < speed w ^ 2 := by
    rw [speed_square,speed_square]
    apply (div_lt_div_iff₀ (by positivity : 0<1+u^2) (by positivity : 0<1+w^2)).2
    nlinarith
  have hn : 0 ≤ speed u := by unfold speed; positivity
  have hp := speed_positive w hw
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ speed u - speed w by linarith)
    (show 0 ≤ speed u + speed w by linarith)]

theorem velocity_bound_iff (a D K M w : ℝ)
    (ha : 0<a) (hD : 0<D) (hK : 0<K) (hM : 0<M) (hw : 0≤w) :
    w^2*D*K/a^2≤M ↔ w≤a*Real.sqrt (M/(D*K)) := by
  have hden : 0<D*K := mul_pos hD hK
  have hroot : 0≤a*Real.sqrt (M/(D*K)) := by positivity
  have hs : (a*Real.sqrt (M/(D*K)))^2=a^2*(M/(D*K)) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he : w^2*D*K/a^2≤M ↔ w^2≤(a*Real.sqrt (M/(D*K)))^2 := by
    rw [hs]
    constructor
    · intro h
      have hh := (div_le_iff₀ (by positivity : 0<a^2)).1 h
      have h' : w^2*(D*K)≤a^2*M := by nlinarith
      calc
        w^2≤a^2*M/(D*K) := (le_div_iff₀ hden).2 h'
        _=_ := by ring
    · intro h
      apply (div_le_iff₀ (by positivity : 0<a^2)).2
      have hh := mul_le_mul_of_nonneg_right h hden.le
      have heq : a^2*(M/(D*K))*(D*K)=a^2*M := by field_simp [ne_of_gt hden]
      rw [heq] at hh
      nlinarith
  rw [he]
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_pos (show 0 < w-a*Real.sqrt (M/(D*K)) by linarith) (show 0 < w+a*Real.sqrt (M/(D*K)) by linarith)]
  · intro h
    nlinarith [mul_nonneg (show 0≤a*Real.sqrt (M/(D*K))-w by linarith) (show 0≤a*Real.sqrt (M/(D*K))+w by linarith)]

theorem saturated_time (a d D K M w : ℝ)
    (ha : 0<a) (hD : 0<D) (hK : 0<K) (hM : 0<M) (hw : 0 < w)
    (h : w^2*D*K=M*a^2) : 2*d/w=T a d D K M := by
  unfold T
  have hr : 0≤Real.sqrt (D*K/M) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (show 0≤D*K/M by positivity)
  have hsq : (w*Real.sqrt (D*K/M))^2=a^2 := by
    rw [mul_pow,hs]
    field_simp [ne_of_gt hM] <;> nlinarith
  have hpos : 0≤w*Real.sqrt (D*K/M) := by positivity
  have hz : (w*Real.sqrt (D*K/M)-a)*(w*Real.sqrt (D*K/M)+a)=0 := by nlinarith
  have he : w*Real.sqrt (D*K/M)=a := by
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith
  field_simp [ne_of_gt hw,ne_of_gt ha]
  linear_combination -d * he

theorem functional_square (d K : ℝ) (hK : 0≤K) :
    functional d K ^ 2=d^2*K := by
  unfold functional
  rw [mul_pow,Real.sq_sqrt hK]

theorem functional_order_from_squared (d e K L : ℝ)
    (hd : 0≤d) (he : 0≤e) (hK : 0≤K) (hL : 0≤L)
    (h : d^2*K<e^2*L) : functional d K<functional e L := by
  have ha : 0≤functional d K := by unfold functional; positivity
  have hb : 0≤functional e L := by unfold functional; positivity
  rw [← functional_square d K hK,← functional_square e L hL] at h
  by_contra! hn
  nlinarith [mul_nonneg (show 0≤functional d K-functional e L by linarith)
    (show 0≤functional d K+functional e L by linarith)]

theorem lower_tail_numeric :
    (1/(23/100:ℚ)+88*(1/12-(23/100)^2/720))/(4*(1+23/200))>26176/10000 := by norm_num

theorem tail_time_numeric (d K : ℝ) (hd : 4≤d) (hK : (26176/10000:ℝ)<K) :
    (64715/10000:ℝ)<functional d K := by
  have hs := functional_square d K (by linarith)
  have hds : 16≤d^2 := by nlinarith [mul_nonneg (show 0≤d-4 by linarith) (show 0≤d+4 by linarith)]
  have hsq : (64715/10000:ℝ)^2<d^2*K := by
    calc
      _<16*K := by linarith
      _≤_ := mul_le_mul_of_nonneg_right hds (by linarith)
  have hn : 0≤functional d K := by unfold functional; positivity
  by_contra! h
  nlinarith [mul_nonneg (show 0≤64715/10000-functional d K by linarith)
    (show 0≤64715/10000+functional d K by linarith)]

theorem finite_fixed_separation : (4648019/1000000:ℚ)<4648553/1000000 := by norm_num
theorem finite_incoming_separation : (6194665/1000000:ℚ)<6205660/1000000 := by norm_num
theorem finite_station_separation : (6171090/1000000:ℚ)<6172891/1000000 := by norm_num

theorem fixed_unique_from_enclosures (f : ℕ→ℝ)
    (hc : f 6≤4648019/1000000)
    (hfinite : ∀ n, 1≤n → n<200 → n≠6 → 4648553/1000000≤f n)
    (htail : ∀ n, 200≤n → 64715/10000<f n) :
    ∀ n, 1≤n → n≠6 → f 6<f n := by
  intro n hn hne
  by_cases h : n<200
  · linarith [hfinite n hn h hne]
  · linarith [htail n (by omega)]

theorem incoming_unique_from_enclosures (f : ℕ→ℝ)
    (hc : f 3≤6194665/1000000)
    (hfinite : ∀ n, 1≤n → n<200 → n≠3 → 6205660/1000000≤f n)
    (htail : ∀ n, 200≤n → 64715/10000<f n) :
    ∀ n, 1≤n → n≠3 → f 3<f n := by
  intro n hn hne
  by_cases h : n<200
  · linarith [hfinite n hn h hne]
  · linarith [htail n (by omega)]

theorem station_unique_from_enclosures (f : ℕ→ℝ)
    (hc : f 3≤6171090/1000000)
    (hfinite : ∀ n, 1≤n → n<200 → n≠3 → 6172891/1000000≤f n)
    (htail : ∀ n, 200≤n → 64715/10000<f n) :
    ∀ n, 1≤n → n≠3 → f 3<f n := by
  intro n hn hne
  by_cases h : n<200
  · linarith [hfinite n hn h hne]
  · linarith [htail n (by omega)]

theorem coordinate_time_strict (τ d : ℝ) (hτ : 0≤τ) (hd : 0<d) :
    τ<Real.sqrt (τ^2+4*d^2) := by
  calc
    τ=Real.sqrt (τ^2) := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hτ]
    _<_ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [show 0<d^2 by positivity])

theorem amplitude_throat_limits (a J : ℝ) (ha : 0<a) (hJ : 2/a≤J) (hJ' : J≤Real.pi/a) :
    1≤a*J/2 ∧ a*J/2≤Real.pi/2 := by
  have h := (div_le_iff₀ ha).1 hJ
  have h' := (le_div_iff₀ ha).1 hJ'
  constructor <;> nlinarith

end Manuscript15.TransitTolerance

#print axioms Manuscript15.TransitTolerance.residual_den_pos
#print axioms Manuscript15.TransitTolerance.residual_rationalisation
#print axioms Manuscript15.TransitTolerance.residual_positive
#print axioms Manuscript15.TransitTolerance.residual_at_zero
#print axioms Manuscript15.TransitTolerance.residual_strict_decrease
#print axioms Manuscript15.TransitTolerance.residual_tail_bound
#print axioms Manuscript15.TransitTolerance.residual_weight_decrease
#print axioms Manuscript15.TransitTolerance.speed_positive
#print axioms Manuscript15.TransitTolerance.speed_subluminal
#print axioms Manuscript15.TransitTolerance.speed_square
#print axioms Manuscript15.TransitTolerance.speed_strict_monotone
#print axioms Manuscript15.TransitTolerance.velocity_bound_iff
#print axioms Manuscript15.TransitTolerance.saturated_time
#print axioms Manuscript15.TransitTolerance.functional_square
#print axioms Manuscript15.TransitTolerance.functional_order_from_squared
#print axioms Manuscript15.TransitTolerance.lower_tail_numeric
#print axioms Manuscript15.TransitTolerance.tail_time_numeric
#print axioms Manuscript15.TransitTolerance.finite_fixed_separation
#print axioms Manuscript15.TransitTolerance.finite_incoming_separation
#print axioms Manuscript15.TransitTolerance.finite_station_separation
#print axioms Manuscript15.TransitTolerance.fixed_unique_from_enclosures
#print axioms Manuscript15.TransitTolerance.incoming_unique_from_enclosures
#print axioms Manuscript15.TransitTolerance.station_unique_from_enclosures
#print axioms Manuscript15.TransitTolerance.coordinate_time_strict
#print axioms Manuscript15.TransitTolerance.amplitude_throat_limits
