import Mathlib
noncomputable section
namespace Manuscript17.Dec17GlobalConditioning
open Set Filter Real
/-! thm:m17-res-modular. The specific logarithmic comparison used to
exclude bounded residual conditioning, with the angular derivative
and endpoint limits as hypotheses. Uses Mathlib mean value and
intermediate value theorems, not new proofs of them. -/
def C (P g : ℝ → ℝ) (a : ℝ) := 1+a*g a/P a
def D (a P g gg : ℝ) := g/P+a*gg/P-a*(g/P)^2
def logBarrier (P : ℝ → ℝ) (K a : ℝ) := Real.log (P a)-(K-1)*Real.log a

theorem condition_positive (P g : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hp : 0 < P a) (hg : 0 ≤ g a) :
    1 ≤ C P g a := by
  unfold C
  have h : 0 ≤ a*g a/P a := by positivity
  linarith
theorem condition_strict (P g : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hp : 0 < P a) (hg : 0 < g a) :
    1 < C P g a := by
  unfold C
  have h : 0 < a*g a/P a := by positivity
  linarith
theorem condition_log_bound (P g : ℝ → ℝ) (a K : ℝ) (ha : 0 < a) (hp : 0 < P a)
    (h : C P g a ≤ K) : g a/P a ≤ (K-1)/a := by
  unfold C at h
  apply (le_div_iff₀ ha).2
  linarith [show g a/P a*a=a*g a/P a by ring]
theorem condition_log_bound_reverse (P g : ℝ → ℝ) (a K : ℝ) (ha : 0 < a)
    (h : g a/P a ≤ (K-1)/a) : C P g a ≤ K := by
  have hh := (le_div_iff₀ ha).mp h
  unfold C
  linarith [show g a/P a*a=a*g a/P a by ring]
theorem log_barrier_derivative (P g : ℝ → ℝ) (K a : ℝ)
    (ha : 0 < a) (hp : 0 < P a) (hd : HasDerivAt P (g a) a) :
    HasDerivAt (logBarrier P K) (g a/P a-(K-1)/a) a := by
  unfold logBarrier
  convert (hd.log hp.ne').sub ((Real.hasDerivAt_log ha.ne').const_mul (K-1)) using 1
  <;> ring
theorem log_barrier_derivative_nonpos (P g : ℝ → ℝ) (K a : ℝ)
    (ha : 0 < a) (hp : 0 < P a) (hd : HasDerivAt P (g a) a) (h : C P g a ≤ K) :
    deriv (logBarrier P K) a ≤ 0 := by
  rw [(log_barrier_derivative P g K a ha hp hd).deriv]
  exact sub_nonpos.mpr (condition_log_bound P g a K ha hp h)
theorem barrier_antitone (P g : ℝ → ℝ) (a₀ b K : ℝ) (ha : 0 < a₀)
    (hab : a₀ ≤ b) (hp : ∀ a ∈ Icc a₀ b, 0 < P a)
    (hd : ∀ a ∈ Icc a₀ b, HasDerivAt P (g a) a)
    (h : ∀ a ∈ Icc a₀ b, C P g a ≤ K) :
    AntitoneOn (logBarrier P K) (Icc a₀ b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro a ha'
    exact (log_barrier_derivative P g K a (ha.trans_le ha'.1) (hp a ha') (hd a ha')).continuousAt.continuousWithinAt
  · intro a ha'
    have hm : a ∈ Icc a₀ b := interior_subset ha'
    exact (log_barrier_derivative P g K a (ha.trans_le hm.1) (hp a hm) (hd a hm)).differentiableAt.differentiableWithinAt
  · intro a ha'
    have hm : a ∈ Icc a₀ b := interior_subset ha'
    exact log_barrier_derivative_nonpos P g K a (ha.trans_le hm.1) (hp a hm) (hd a hm) (h a hm)
theorem log_comparison (P g : ℝ → ℝ) (a₀ b K : ℝ) (ha : 0 < a₀)
    (hab : a₀ ≤ b) (hp : ∀ a ∈ Icc a₀ b, 0 < P a)
    (hd : ∀ a ∈ Icc a₀ b, HasDerivAt P (g a) a)
    (h : ∀ a ∈ Icc a₀ b, C P g a ≤ K) :
    Real.log (P b) ≤ Real.log (P a₀)+(K-1)*(Real.log b-Real.log a₀) := by
  have hh := barrier_antitone P g a₀ b K ha hab hp hd h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold logBarrier at hh
  linarith
theorem bounded_log_P (P g : ℝ → ℝ) (a₀ b K : ℝ) (ha : 0 < a₀)
    (hab : a₀ ≤ b) (hb : b < 1/2) (hK : 1 ≤ K)
    (hp : ∀ a ∈ Icc a₀ b, 0 < P a)
    (hd : ∀ a ∈ Icc a₀ b, HasDerivAt P (g a) a)
    (h : ∀ a ∈ Icc a₀ b, C P g a ≤ K) :
    Real.log (P b) ≤ Real.log (P a₀)+(K-1)*(Real.log (1/2)-Real.log a₀) := by
  have h1 := log_comparison P g a₀ b K ha hab hp hd h
  have h2 : Real.log b ≤ Real.log (1/2) := Real.strictMonoOn_log.monotoneOn (ha.trans_le hab) (by norm_num) hb.le
  exact h1.trans (by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (Real.log a₀)) (sub_nonneg.mpr hK)])
theorem bounded_P (P g : ℝ → ℝ) (a₀ b K : ℝ) (ha : 0 < a₀)
    (hab : a₀ ≤ b) (hb : b < 1/2) (hK : 1 ≤ K)
    (hp : ∀ a ∈ Icc a₀ b, 0 < P a)
    (hd : ∀ a ∈ Icc a₀ b, HasDerivAt P (g a) a)
    (h : ∀ a ∈ Icc a₀ b, C P g a ≤ K) :
    P b ≤ Real.exp (Real.log (P a₀)+(K-1)*(Real.log (1/2)-Real.log a₀)) := by
  have he := Real.exp_le_exp.mpr (bounded_log_P P g a₀ b K ha hab hb hK hp hd h)
  rwa [Real.exp_log (hp b (right_mem_Icc.mpr hab))] at he
theorem condition_unbounded (P g : ℝ → ℝ) (a₀ : ℝ) (ha : 0 < a₀) (ha' : a₀ < 1/2)
    (hp : ∀ a ∈ Ico a₀ (1/2), 0 < P a)
    (hd : ∀ a ∈ Ico a₀ (1/2), HasDerivAt P (g a) a)
    (hun : ∀ B : ℝ, ∃ a ∈ Ico a₀ (1/2), B < P a) (K : ℝ) (hK : 1 ≤ K) :
    ∃ a ∈ Ico a₀ (1/2), K < C P g a := by
  by_contra! hn
  obtain ⟨b,hb,hB⟩ := hun (Real.exp (Real.log (P a₀)+(K-1)*(Real.log (1/2)-Real.log a₀)))
  have hsub : Icc a₀ b ⊆ Ico a₀ (1/2) := fun x hx => ⟨hx.1,hx.2.trans_lt hb.2⟩
  have hh := bounded_P P g a₀ b K ha hb.1 hb.2 hK
    (fun a ha => hp a (hsub ha)) (fun a ha => hd a (hsub ha)) (fun a ha => hn a (hsub ha))
  exact (not_lt_of_ge hh) hB
theorem phi_unbounded_P (P Phi : ℝ → ℝ) (a₀ : ℝ)
    (ha : 0 < a₀) (hP : ∀ a ∈ Ico a₀ (1/2), 0 ≤ P a)
    (hPhi : ∀ a ∈ Ico a₀ (1/2), Phi a ≤ a^2*P a/Real.pi)
    (hun : ∀ B : ℝ, ∃ a ∈ Ico a₀ (1/2), B < Phi a) :
    ∀ B : ℝ, ∃ a ∈ Ico a₀ (1/2), B < P a := by
  intro B
  obtain ⟨a,ha',hb⟩ := hun (max B 0/(4*Real.pi))
  have hsq : a^2 ≤ 1/4 := by nlinarith [mul_nonneg (show 0 ≤ a by linarith [ha'.1]) (show 0 ≤ 1/2-a by linarith [ha'.2])]
  have h := hPhi a ha'
  have hh := mul_le_mul_of_nonneg_right hsq (hP a ha')
  have he : max B 0 < P a := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 4*Real.pi)).mp hb
    have h2 := (le_div_iff₀ Real.pi_pos).mp h
    nlinarith only [h1,h2,hh]
  exact ⟨a,ha', (le_max_left _ _).trans_lt he⟩
theorem derivative_expression (P g : ℝ → ℝ) (a gg : ℝ) (hp : P a ≠ 0)
    (hd : HasDerivAt P (g a) a) (hg : HasDerivAt g gg a) :
    HasDerivAt (C P g) (D a (P a) (g a) gg) a := by
  unfold C D
  convert (hasDerivAt_const a (1:ℝ)).add (((hasDerivAt_id a).mul hg).div hd hp) using 1
  · rfl
  · simp [id_eq]
    field_simp [hp] <;> ring
theorem positive_derivative_from_angular (P g : ℝ → ℝ) (a E V gg : ℝ)
    (ha : 0 < a) (hP : P a ≠ 0) (hd : HasDerivAt P (g a) a) (hg : HasDerivAt g gg a)
    (he : 0 < E) (hv : 0 ≤ V) (h : a*D a (P a) (g a) gg=E+V) :
    0 < deriv (C P g) a := by
  rw [(derivative_expression P g a gg hP hd hg).deriv]
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hn]
theorem phi_inverse_positive_derivative (A C a d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (h : A*d=e) : 0 < A := by
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hd.le]
theorem modular_unique (G : ℝ→ℝ) (h : StrictMonoOn G (Ioi 0))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : G a=2) (h2 : G b=2) : a=b :=
  h.injOn ha hb (h1.trans h2.symm)
theorem modular_order (G : ℝ→ℝ) (h : StrictMonoOn G (Ioi 0))
    (a b r q : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : G a=r) (h2 : G b=q) (hr : r < q) : a < b := by
  by_contra! hn
  have hh := h.monotoneOn hb ha hn
  linarith
theorem modular_exists (G : ℝ→ℝ) (a b r : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn G (Icc a b)) (ha : G a ≤ r) (hb : r ≤ G b) :
    ∃ x ∈ Icc a b, G x=r :=
  intermediate_value_Icc hab hc ⟨ha,hb⟩
theorem modular_exists_unique (G : ℝ→ℝ) (a b r : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn G (Icc a b)) (hs : StrictMonoOn G (Ioi 0))
    (hl : G a ≤ r) (hu : r ≤ G b) :
    ∃! x : ℝ, 0 < x ∧ G x=r := by
  obtain ⟨x,hx,he⟩ := modular_exists G a b r hab hc hl hu
  refine ⟨x,⟨ha.trans_le hx.1,he⟩,?_⟩
  intro y hy
  exact hs.injOn hy.1 (ha.trans_le hx.1) (hy.2.trans he.symm)
theorem condition_scale (L U k : ℝ) (hL : 0 < L) (hk : 0 < k) :
    k*U/(k*L)=U/L := by field_simp [hL.ne',hk.ne']
theorem reciprocal_imaginary (r : ℝ) (hr : 0 < r) :
    (Complex.I/(Real.sqrt r:ℂ))*(Complex.I*(Real.sqrt r:ℂ))= -1 := by
  have hn : (Real.sqrt r:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  field_simp [hn]
  exact Complex.I_sq
theorem imaginary_lower_height (r : ℝ) (hr : 1 < r) :
    0 < (Complex.I/(Real.sqrt r:ℂ)).im ∧ (Complex.I/(Real.sqrt r:ℂ)).im < 1 := by
  have hp : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
  have hq : 1 < Real.sqrt r := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ r),Real.sqrt_nonneg r]
  rw [show Complex.I/(Real.sqrt r:ℂ)=Complex.ofReal (1/Real.sqrt r)*Complex.I by push_cast; ring]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
  change 0 < 1 / Real.sqrt r ∧ 1 / Real.sqrt r < 1
  exact ⟨div_pos (by norm_num) hp,(div_lt_iff₀ hp).2 (by simpa using hq)⟩
theorem imaginary_upper_height (r : ℝ) (hr : 1 < r) :
    1 < (Complex.I*(Real.sqrt r:ℂ)).im := by
  simp [Complex.mul_im]
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ r),Real.sqrt_nonneg r]
theorem modular_pair_iff (r : ℝ) (hr : 0 < r) :
    Complex.I*(Real.sqrt r:ℂ)=Complex.I*(Real.sqrt 2:ℂ) ↔ r=2 := by
  constructor
  · intro h
    have he := congrArg Complex.im h
    simp [Complex.mul_im] at he
    calc
      r = (Real.sqrt r)^2 := (Real.sq_sqrt hr.le).symm
      _ = (Real.sqrt 2)^2 := congrArg (fun x : ℝ => x^2) he
      _ = 2 := Real.sq_sqrt (by norm_num)
  · rintro rfl; rfl
theorem modular_index_transfer (G : ℝ→ℝ) (h : StrictMonoOn G (Ioi 0))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (d e : ℕ)
    (hd : G a=(d:ℝ)) (he : G b=(e:ℝ)) (hde : d < e) : a < b :=
  modular_order G h a b _ _ ha hb hd he (by exact_mod_cast hde)
#print axioms condition_positive
#print axioms condition_strict
#print axioms condition_log_bound
#print axioms condition_log_bound_reverse
#print axioms log_barrier_derivative
#print axioms log_barrier_derivative_nonpos
#print axioms barrier_antitone
#print axioms log_comparison
#print axioms bounded_log_P
#print axioms bounded_P
#print axioms condition_unbounded
#print axioms phi_unbounded_P
#print axioms derivative_expression
#print axioms positive_derivative_from_angular
#print axioms phi_inverse_positive_derivative
#print axioms modular_unique
#print axioms modular_order
#print axioms modular_exists
#print axioms modular_exists_unique
#print axioms condition_scale
#print axioms reciprocal_imaginary
#print axioms imaginary_lower_height
#print axioms imaginary_upper_height
#print axioms modular_pair_iff
#print axioms modular_index_transfer
end Manuscript17.Dec17GlobalConditioning
