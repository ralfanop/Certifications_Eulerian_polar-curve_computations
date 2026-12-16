import UniformLanczos.M12MetricUniformShiftedTaylor
import UniformLanczos.M12MetricPolynomialRemainder
import UniformLanczos.M12MetricExactWalkTerm
import UniformLanczos.M12MetricWalkFactorialError
import UniformLanczos.M12MetricFiniteLengthError
import UniformLanczos.M12MetricFiniteErrorAssembly
import UniformLanczos.M12MetricContourRateTransport
import UniformLanczos.M12FollowupM1

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualStabilityInputs20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricUniformShiftedTaylor
open UniformLanczos.M12MetricPolynomialRemainder
open UniformLanczos.M12MetricExactWalkTerm
open UniformLanczos.M12MetricWalkTaylorProduct
open UniformLanczos.M12MetricScaledJetBound
open UniformLanczos.M12MetricWalkFactorialError
open UniformLanczos.M12MetricFiniteLengthError
open UniformLanczos.M12MetricFiniteErrorAssembly
open UniformLanczos.M12MetricContourRateTransport
open UniformLanczos.M12FollowupM1
open UniformLanczos.M12MetricFiniteWindow

namespace UniformLanczos.M12MetricUniformWalkComparison

def actualWalk {n : ℕ} (M j : ℕ) (w : Walk n 0) : ℝ :=
  ∏ k : Fin n, actualBond M ((j:ℤ)+walkBondIndex 0 w k)

def lowWalk {n : ℕ} (b : Profiles) (a h : ℝ) (Q : ℕ)
    (w : Walk n 0) : ℝ :=
  ∑ q ∈ range (Q+1), h^q*(truncatedWalk b a 0 Q w).coeff q

def errorScale (Q : ℕ) (A D : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)*D+((n*Q+1:ℕ):ℝ))*A^n*((n:ℝ)+2)^(Q+1)

def lengthMajorant (Q : ℕ) (A D T : ℝ) (l : ℕ) : ℝ :=
  (D+(Q:ℝ)+1)*(2:ℝ)^(Q+2)*
    (((2*T*A)^2*(3:ℝ)^(Q+2))^l/(l.factorial:ℝ))

/-- The weight in the shifted Taylor estimate is controlled by the length
of the actual closed walk, uniformly in the site. -/
theorem walk_weight_scale {n : ℕ} (w : Walk n 0) (k : Fin n) :
    W (walkBondIndex 0 w k) ≤ (n:ℝ)+2 := by
  unfold W
  linarith [metric_walk_bond_bound w k]

/-- Both actual and Taylor factors use one uniform exponential base. -/
theorem proportional_factor_bound {n : ℕ} (w : Walk n 0)
    (M j Q : ℕ) (hM : 4≤M) (b : Profiles) (a h C : ℝ)
    (hC : 1≤C) (hjet : metricJetConstant b a Q≤C)
    (hh : 0≤h) (hsmall : h*((n:ℝ)+1)≤1) (k : Fin n) :
    |actualBond M ((j:ℤ)+walkBondIndex 0 w k)|≤C*((Q:ℝ)+1) ∧
    |∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)|
      ≤C*((Q:ℝ)+1) := by
  have hQ : 0≤(Q:ℝ) := by positivity
  have hA : 1≤C*((Q:ℝ)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hQ]
  have hu := actual_bond_global M hM ((j:ℤ)+walkBondIndex 0 w k)
  constructor
  · rw [abs_of_nonneg hu.1]
    linarith [hu.2]
  · calc
      _ ≤ ((Q:ℝ)+1)*metricJetConstant b a Q :=
        scaled_jet_bound b a h ((n:ℝ)+1) Q _ hh (by linarith [show (0:ℝ) ≤ n by positivity])
          (metric_walk_bond_bound w k) hsmall
      _ ≤ ((Q:ℝ)+1)*C :=
        mul_le_mul_of_nonneg_left hjet (by positivity)
      _ = _ := by ring

theorem walk_taylor_product_uniform {n : ℕ} (w : Walk n 0)
    (M j Q : ℕ) (hM : 4≤M) (b : Profiles) (a h C D : ℝ)
    (hC : 1≤C) (hD : 0≤D) (hjet : metricJetConstant b a Q≤C)
    (hh : 0≤h) (hsmall : h*((n:ℝ)+1)≤1)
    (ht : ∀ k : Fin n,
      |actualBond M ((j:ℤ)+walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)|
      ≤ D*h^(Q+1)*W (walkBondIndex 0 w k)^(Q+1)) :
    |actualWalk M j w-(truncatedWalk b a 0 Q w).eval h|≤
      (n:ℝ)*(D*h^(Q+1)*((n:ℝ)+2)^(Q+1))*(C*((Q:ℝ)+1))^n := by
  have hA : 1≤C*((Q:ℝ)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0≤(Q:ℝ) by positivity)]
  have hf (k : Fin n) := proportional_factor_bound w M j Q hM b a h C hC hjet hh hsmall k
  have hd (k : Fin n) :
      |actualBond M ((j:ℤ)+walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)|
      ≤ D*h^(Q+1)*((n:ℝ)+2)^(Q+1) := by
    apply (ht k).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀
      ((show (0:ℝ)≤1 by norm_num).trans (W_ge_one _))
      (walk_weight_scale w k) _
  exact closed_walk_taylor_product w b a h (C*((Q:ℝ)+1))
    (D*h^(Q+1)*((n:ℝ)+2)^(Q+1)) Q
    (fun m => actualBond M ((j:ℤ)+m)) hA (by positivity)
    (fun k => (hf k).1) (fun k => (hf k).2) hd

theorem walk_polynomial_low_uniform {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a h C : ℝ) (Q : ℕ) (hC : 1≤C)
    (hjet : metricJetConstant b a Q≤C) (hh : 0≤h)
    (hsmall : h*((n:ℝ)+1)≤1) :
    |(truncatedWalk b a 0 Q w).eval h-lowWalk b a h Q w|≤
      ((n*Q+1:ℕ):ℝ)*(C*((Q:ℝ)+1))^n*
        (h^(Q+1)*((n:ℝ)+2)^(Q+1)) := by
  have hC0 : 0≤C := by linarith
  unfold lowWalk
  calc
    _ ≤ ((n*Q+1:ℕ):ℝ)*(C*((Q:ℝ)+1))^n*(h*((n:ℝ)+1))^(Q+1) :=
      walk_polynomial_remainder w b a h C Q (Q+1) hC hjet hh hsmall
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (h*((n:ℝ)+1))^(Q+1) ≤ (h*((n:ℝ)+2))^(Q+1) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1≤(n:ℝ)+2) hh) _
        _ = _ := mul_pow _ _ _

theorem walk_actual_low_uniform {n : ℕ} (w : Walk n 0)
    (M j Q : ℕ) (hM : 4≤M) (b : Profiles) (a h C D : ℝ)
    (hC : 1≤C) (hD : 0≤D) (hjet : metricJetConstant b a Q≤C)
    (hh : 0≤h) (hsmall : h*((n:ℝ)+1)≤1)
    (ht : ∀ k : Fin n,
      |actualBond M ((j:ℤ)+walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)|
      ≤ D*h^(Q+1)*W (walkBondIndex 0 w k)^(Q+1)) :
    |actualWalk M j w-lowWalk b a h Q w|≤
      h^(Q+1)*errorScale Q (C*((Q:ℝ)+1)) D n := by
  have h1 := walk_taylor_product_uniform w M j Q hM b a h C D hC hD hjet hh hsmall ht
  have h2 := walk_polynomial_low_uniform w b a h C Q hC hjet hh hsmall
  let v := (truncatedWalk b a 0 Q w).eval h
  calc
    _ = |(actualWalk M j w-v)+(v-lowWalk b a h Q w)| := by
      congr 1
      ring
    _ ≤ |actualWalk M j w-v|+|v-lowWalk b a h Q w| := abs_add_le _ _
    _ ≤ _ := (add_le_add h1 h2).trans (by unfold errorScale; ring_nf; exact le_rfl)

theorem closed_low_sum_uniform (M j Q l : ℕ) (hM : 4≤M)
    (b : Profiles) (a h C D : ℝ)
    (hC : 1≤C) (hD : 0≤D) (hjet : metricJetConstant b a Q≤C)
    (hh : 0≤h) (hsmall : h*(((2*l:ℕ):ℝ)+1)≤1)
    (ht : ∀ (w : Walk (2*l) 0) (k : Fin (2*l)),
      |actualBond M ((j:ℤ)+walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)|
      ≤ D*h^(Q+1)*W (walkBondIndex 0 w k)^(Q+1)) :
    |(∑ w : Walk (2*l) 0, actualWalk M j w) -
      ∑ w : Walk (2*l) 0, lowWalk b a h Q w| ≤
      (((2*l).choose l:ℕ):ℝ)*(h^(Q+1)*errorScale Q (C*((Q:ℝ)+1)) D (2*l)) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w : Walk (2*l) 0, |actualWalk M j w-lowWalk b a h Q w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Walk (2*l) 0, h^(Q+1)*errorScale Q (C*((Q:ℝ)+1)) D (2*l) :=
      Finset.sum_le_sum (fun w _ =>
        walk_actual_low_uniform w M j Q hM b a h C D hC hD hjet hh hsmall (ht w))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,metric_closed_walk_count]

theorem walk_length_low_identity (b : Profiles) (a t h : ℝ) (Q l : ℕ) :
    (∑ q ∈ range (Q+1), h^q*walkTerm b a t q l) =
      ((2*t)^(2*l)/((2*l).factorial:ℝ))*
        ∑ w : Walk (2*l) 0, lowWalk b a h Q w := by
  let F : ℝ := (2*t)^(2*l)/((2*l).factorial:ℝ)
  calc
    _ = ∑ q ∈ range (Q+1), h^q*(F*∑ w : Walk (2*l) 0,
        (truncatedWalk b a 0 Q w).coeff q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [literal_walk_sum_common_cutoff b a t q Q l (by have := Finset.mem_range.mp hq; omega)]
    _ = ∑ q ∈ range (Q+1), ∑ w : Walk (2*l) 0,
        F*(h^q*(truncatedWalk b a 0 Q w).coeff q) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ w : Walk (2*l) 0, ∑ q ∈ range (Q+1),
        F*(h^q*(truncatedWalk b a 0 Q w).coeff q) := Finset.sum_comm
    _ = _ := by
      change _ = F*∑ w : Walk (2*l) 0, lowWalk b a h Q w
      simp only [lowWalk,Finset.mul_sum]

theorem actual_length_low_error (M j Q l : ℕ) (hM : 4≤M)
    (b : Profiles) (t C D : ℝ)
    (hC : 1≤C) (hD : 0≤D)
    (hjet : metricJetConstant b ((j:ℝ)/(M:ℝ)) Q≤C)
    (hsmall : (1/(M:ℝ))*(((2*l:ℕ):ℝ)+1)≤1)
    (ht : ∀ (w : Walk (2*l) 0) (k : Fin (2*l)),
      |actualBond M ((j:ℤ)+walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), (1/(M:ℝ))^q*
          bondJet b ((j:ℝ)/(M:ℝ)) q (walkBondIndex 0 w k)|
      ≤ D*(1/(M:ℝ))^(Q+1)*W (walkBondIndex 0 w k)^(Q+1)) :
    ‖expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) -
      ∑ q ∈ range (Q+1), (walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℂ)/(M:ℂ)^q‖ ≤
      (1/(M:ℝ))^(Q+1)*
        ((2*t)^(2*l)/((l.factorial:ℝ)^2)*
          errorScale Q (C*((Q:ℝ)+1)) D (2*l)) := by
  let a : ℝ := (j:ℝ)/(M:ℝ)
  let h : ℝ := 1/(M:ℝ)
  have hc : (∑ q ∈ range (Q+1), (walkTerm b a t q l:ℂ)/(M:ℂ)^q) =
      ((∑ q ∈ range (Q+1), h^q*walkTerm b a t q l:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro q _
    dsimp [h]
    push_cast
    simp only [one_div,inv_pow,div_eq_mul_inv,mul_comm,mul_one,one_mul]
  have hsum := closed_low_sum_uniform M j Q l hM b a h C D hC hD hjet
    (by dsimp [h]; positivity) hsmall ht
  have he := closed_walk_factorial_error t
    (∑ w : Walk (2*l) 0, actualWalk M j w)
    (∑ w : Walk (2*l) 0, lowWalk b a h Q w) _ l hsum
  change ‖expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) -
    ∑ q ∈ range (Q+1), (walkTerm b a t q l:ℂ)/(M:ℂ)^q‖ ≤ _
  rw [hc,walk_length_low_identity,actual_exp_literal_closed_walk,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact he.trans (by dsimp [actualWalk,h]; ring_nf; exact le_rfl)

theorem length_error_majorant (Q l : ℕ) (A D T t : ℝ)
    (hA : 1≤A) (hD : 0≤D) (hT : 0≤T) (ht : |t|≤T) :
    (2*t)^(2*l)/((l.factorial:ℝ)^2)*errorScale Q A D (2*l)
      ≤ lengthMajorant Q A D T l := by
  let K : ℝ := D+(Q:ℝ)+1
  let L : ℝ := ((2*l:ℕ):ℝ)+2
  have hA0 : 0≤A := by linarith
  have hK : 0≤K := by dsimp [K]; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hn : (((2*l:ℕ):ℝ)*D+((2*l*Q+1:ℕ):ℝ))≤K*L := by
    dsimp [K,L]
    push_cast
    nlinarith [show 0≤(l:ℝ) by positivity,show 0≤(Q:ℝ) by positivity]
  have hs : errorScale Q A D (2*l)≤K*A^(2*l)*L^(Q+2) := by
    unfold errorScale
    change _*A^(2*l)*L^(Q+1)≤_
    calc
      _ ≤ (K*L)*A^(2*l)*L^(Q+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
      _ = _ := by rw [show Q+2=(Q+1)+1 by omega,pow_succ]; ring
  have hL3 : L≤2*(3:ℝ)^l := by
    dsimp [L]
    have h3 := metric_displacement_exponential l
    have hp : 1≤(3:ℝ)^l := one_le_pow₀ (by norm_num)
    linarith
  have hpL : L^(Q+2)≤(2:ℝ)^(Q+2)*(3:ℝ)^((Q+2)*l) := by
    calc
      _ ≤ (2*(3:ℝ)^l)^(Q+2) := pow_le_pow_left₀ hL hL3 _
      _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm l (Q+2)]
  have ht' : |2*t|≤2*T := by rw [abs_mul,show |(2:ℝ)|=2 by norm_num]; linarith
  have hpt := pow_le_pow_left₀ (abs_nonneg (2*t)) ht' (2*l)
  have hnon : 0≤(2*t)^(2*l) := by rw [pow_mul]; positivity
  rw [← abs_pow,abs_of_nonneg hnon] at hpt
  have hF : 0<(l.factorial:ℝ) := by positivity
  have hF1 : 1≤(l.factorial:ℝ) := by
    exact_mod_cast (show 1≤l.factorial from Nat.factorial_pos l)
  have hprod : (2*T)^(2*l)*A^(2*l)*(3:ℝ)^((Q+2)*l) =
      (((2*T*A)^2)*(3:ℝ)^(Q+2))^l := by
    rw [mul_pow ((2*T*A)^2) ((3:ℝ)^(Q+2)) l,
      ← pow_mul,← pow_mul,mul_pow (2*T) A]
  calc
    _ ≤ (2*T)^(2*l)/((l.factorial:ℝ)^2)*(K*A^(2*l)*L^(Q+2)) :=
      mul_le_mul (div_le_div_of_nonneg_right hpt (by positivity)) hs
        (by unfold errorScale; positivity) (by positivity)
    _ ≤ (2*T)^(2*l)/((l.factorial:ℝ)^2)*
          (K*A^(2*l)*((2:ℝ)^(Q+2)*(3:ℝ)^((Q+2)*l))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpL (by positivity)
    _ = K*(2:ℝ)^(Q+2)*(((2*T*A)^2*(3:ℝ)^(Q+2))^l/((l.factorial:ℝ)^2)) := by
      rw [← hprod]
      ring
    _ ≤ _ := by
      unfold lengthMajorant
      change _ ≤ K*(2:ℝ)^(Q+2)*(_/(l.factorial:ℝ))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) hF
      nlinarith [mul_nonneg (sub_nonneg.mpr hF1) hF.le]

theorem uniform_finite_window (b : Profiles) (Q : ℕ)
    (hb : ∀ k<Q+1,AnalyticOnNhd ℝ (b k) (Set.Ioi (0:ℝ)))
    (hr : FiniteRate b (Q+1)) (lo hi ε T : ℝ)
    (hε : 0<ε) (hε1 : ε≤1) (hlo : ε<lo) (hhi : lo≤hi) (hT : 0≤T) :
    ∃ F : ℝ, 0≤F ∧ ∃ M0 : ℕ, 4≤M0 ∧
      ∀ (M j L : ℕ) (hM : 4≤M) (t : ℝ), M0≤M →
        (j:ℝ)/(M:ℝ)∈Icc lo hi → |t|≤T →
        (∀ l<L, ((2*l:ℕ):ℝ)+1≤ε*(M:ℝ)) →
        ‖(∑ l∈range L, expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l)) -
          ∑ q∈range (Q+1), ((∑ l∈range L, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
        ≤ F/(M:ℝ)^(Q+1) := by
  have hpos : Icc lo hi⊆Ioi (0:ℝ) :=
    fun _ hx => (hε.trans hlo).trans_le hx.1
  obtain ⟨C,hC,hjet⟩ := metric_compact_jet_constant b (Icc lo hi)
    isCompact_Icc hpos Q (fun k hk => hb k (by omega))
  obtain ⟨D,hD,M0,hM0,hTaylor⟩ :=
    uniform_shifted_bond_taylor b (Q+1) hb hr lo hi ε hε hlo hhi
  let A : ℝ := C*((Q:ℝ)+1)
  have hA : 1≤A := by
    dsimp [A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0≤(Q:ℝ) by positivity)]
  have hA0 : 0≤A := by linarith
  let d := lengthMajorant Q A D T
  have hd : ∀ l, 0≤d l := by intro l; dsimp [d,lengthMajorant]; positivity
  have hs : Summable d := by
    simpa only [d,lengthMajorant] using
      (Real.summable_pow_div_factorial ((2*T*A)^2*(3:ℝ)^(Q+2))).mul_left
        ((D+(Q:ℝ)+1)*(2:ℝ)^(Q+2))
  refine ⟨∑' l,d l,tsum_nonneg hd,M0,hM0,?_⟩
  intro M j L hM t hMM hj ht hL
  have hMp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  apply finite_length_error b M j (Q+1) L hM t d hd hs
  intro l hl
  have hsmall : (1/(M:ℝ))*(((2*l:ℕ):ℝ)+1)≤1 := by
    calc
      _ ≤ (1/(M:ℝ))*(ε*(M:ℝ)) :=
        mul_le_mul_of_nonneg_left (hL l hl) (by positivity)
      _ = ε := by field_simp [hMp.ne'] <;> ring
      _ ≤ 1 := hε1
  have hlocal (w : Walk (2*l) 0) (k : Fin (2*l)) :=
    hTaylor M j hMM hj (walkBondIndex 0 w k)
      ((metric_walk_bond_bound w k).trans (hL l hl))
  have he := actual_length_low_error M j Q l hM b t C D hC hD.le
    (hjet _ hj) hsmall hlocal
  have hm := length_error_majorant Q l A D T t hA hD.le hT ht
  have hf := he.trans (mul_le_mul_of_nonneg_left hm
    (by positivity : 0≤(1/(M:ℝ))^(Q+1)))
  simpa only [d,one_div,inv_pow,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hf

theorem proportional_cutoff (ε : ℝ) (hε : 0<ε) (P M : ℕ)
    (hM : 2*(2*(P:ℝ)+1)≤ε*(M:ℝ)) :
    ∃ n : ℕ, (ε/4)*(M:ℝ)≤(n:ℝ)+1 ∧
      ∀ l<n+P, ((2*l:ℕ):ℝ)+1≤ε*(M:ℝ) := by
  let x : ℝ := (ε/4)*(M:ℝ)
  have hx : 0≤x := by dsimp [x]; positivity
  let n := ⌊x⌋₊
  have hn : (n:ℝ)≤x := Nat.floor_le hx
  have hn' : x<(n:ℝ)+1 := Nat.lt_floor_add_one x
  refine ⟨n,hn'.le,?_⟩
  intro l hl
  have hl' : (l:ℝ)≤(n:ℝ)+(P:ℝ) := by
    exact_mod_cast (Nat.le_of_lt hl)
  dsimp [x] at hn
  push_cast
  linarith

/-- The actual uniform remainder, with no finite-window estimate as a
premise. Only the previously stated profile analyticity and finite-rate
conditions remain. -/
theorem uniform_metric_walk_rate_interval (b : Profiles) (Q : ℕ)
    (hb : ∀ k<Q+1,AnalyticOnNhd ℝ (b k) (Set.Ioi (0:ℝ))) (hr : FiniteRate b (Q+1))
    (lo hi ε T : ℝ) (hε : 0<ε) (hε1 : ε≤1) (hlo : ε<lo)
    (hhi : lo≤hi) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∃ M0 : ℕ, 4≤M0 ∧
      ∀ (M j : ℕ) (hM : 4≤M) (t : ℝ), M0≤M →
        (j:ℝ)/(M:ℝ)∈Icc lo hi → |t|≤T →
        ‖metric M hM j t -
          ∑ q∈range (Q+1), ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
        ≤ C/(M:ℝ)^(Q+1) := by
  have hpos : Icc lo hi⊆Ioi (0:ℝ) :=
    fun _ hx => (hε.trans hlo).trans_le hx.1
  obtain ⟨F,hF,M1,hM1,hfinite⟩ :=
    uniform_finite_window b Q hb hr lo hi ε T hε hε1 hlo hhi hT
  obtain ⟨C,hC,hassemble⟩ := metric_error_from_finite_comparison b (Icc lo hi)
    isCompact_Icc hpos (Q+1) (Q+1) hb T hT (ε/4) (by positivity) F hF
  obtain ⟨M2,hM2⟩ := exists_nat_gt (2*(2*((Q+1:ℕ):ℝ)+1)/ε)
  refine ⟨C,hC,max M1 M2,(hM1.trans (le_max_left _ _)),?_⟩
  intro M j hM t hMM hj ht
  have hm1 : M1≤M := (le_max_left _ _).trans hMM
  have hm2 : M2≤M := (le_max_right _ _).trans hMM
  have hx : 2*(2*((Q+1:ℕ):ℝ)+1)/ε≤(M:ℝ) :=
    hM2.le.trans (by exact_mod_cast hm2)
  have hscale : 2*(2*((Q+1:ℕ):ℝ)+1)≤ε*(M:ℝ) := by
    have h := (div_le_iff₀ hε).mp hx
    simpa only [mul_comm] using h
  obtain ⟨n,hn,hwindow⟩ := proportional_cutoff ε hε (Q+1) M hscale
  exact hassemble M hM j n t hj ht hn
    (hfinite M j (n+(Q+1)) hM t hm1 hj ht hwindow)

theorem uniform_metric_walk_rate_compact (b : Profiles) (Q : ℕ)
    (hb : ∀ k<Q+1,AnalyticOnNhd ℝ (b k) (Set.Ioi (0:ℝ))) (hr : FiniteRate b (Q+1))
    (S : Set ℝ) (hS : IsCompact S) (hpos : S⊆Set.Ioi (0:ℝ)) (T : ℝ) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∃ M0 : ℕ, 4≤M0 ∧
      ∀ (M j : ℕ) (hM : 4≤M) (t : ℝ), M0≤M →
        (j:ℝ)/(M:ℝ)∈S → |t|≤T →
        ‖metric M hM j t -
          ∑ q∈range (Q+1), ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
        ≤ C/(M:ℝ)^(Q+1) := by
  by_cases hs : S.Nonempty
  · have hlo := hS.sInf_mem hs
    have hhi := hS.sSup_mem hs
    have hp : 0<sInf S := hpos hlo
    have hsub : S⊆Icc (sInf S) (sSup S) := fun _ hx =>
      ⟨csInf_le hS.bddBelow hx,le_csSup hS.bddAbove hx⟩
    let ε : ℝ := min (sInf S/2) 1
    have hε : 0<ε := by dsimp [ε]; positivity
    have hε1 : ε≤1 := min_le_right _ _
    have hεlo : ε<sInf S := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨C,hC,M0,hM0,h⟩ :=
      uniform_metric_walk_rate_interval b Q hb hr (sInf S) (sSup S) ε T
        hε hε1 hεlo (hsub hlo).2 hT
    exact ⟨C,hC,M0,hM0,fun M j hM t hMM hj ht =>
      h M j hM t hMM (hsub hj) ht⟩
  · refine ⟨1,by norm_num,4,le_rfl,?_⟩
    intro M j hM t hMM hj ht
    exact (hs ⟨_,hj⟩).elim

end UniformLanczos.M12MetricUniformWalkComparison

#print axioms UniformLanczos.M12MetricUniformWalkComparison.walk_weight_scale
#print axioms UniformLanczos.M12MetricUniformWalkComparison.proportional_factor_bound
#print axioms UniformLanczos.M12MetricUniformWalkComparison.walk_taylor_product_uniform
#print axioms UniformLanczos.M12MetricUniformWalkComparison.walk_polynomial_low_uniform
#print axioms UniformLanczos.M12MetricUniformWalkComparison.walk_actual_low_uniform
#print axioms UniformLanczos.M12MetricUniformWalkComparison.closed_low_sum_uniform
#print axioms UniformLanczos.M12MetricUniformWalkComparison.walk_length_low_identity
#print axioms UniformLanczos.M12MetricUniformWalkComparison.actual_length_low_error
#print axioms UniformLanczos.M12MetricUniformWalkComparison.length_error_majorant
#print axioms UniformLanczos.M12MetricUniformWalkComparison.uniform_finite_window
#print axioms UniformLanczos.M12MetricUniformWalkComparison.proportional_cutoff
#print axioms UniformLanczos.M12MetricUniformWalkComparison.uniform_metric_walk_rate_interval
#print axioms UniformLanczos.M12MetricUniformWalkComparison.uniform_metric_walk_rate_compact
