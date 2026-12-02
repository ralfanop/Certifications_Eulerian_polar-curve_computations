import UniformLanczos.ActualFreudAllOrders20261201
import UniformLanczos.Rate516Stability
import UniformLanczos.Rate514FrechetPath
import UniformLanczos.Rate514ConcreteResidual

noncomputable section
open Finset Set MeasureTheory intervalIntegral
open UniformLanczos.Rate514 UniformLanczos.Rate514Assembly
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Rate514ConcreteResidual
open UniformLanczos.Rate514AveragedKernel UniformLanczos.Rate516Stability
open UniformLanczos.ActualFreudAllOrders20261201 UniformLanczos.Theorem59
open EulerianBridge.Saddle
open UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualFreudTransfer20261201

def higherApprox (b : ℕ → ℝ → ℝ) (N M : ℕ) (k : ℤ) : ℝ :=
  ∑ q ∈ range N, b q ((k:ℝ)/(M:ℝ))/(M:ℝ)^q

def higherHybrid (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k ∈ Finset.Icc (j-L) (j+L) then c k else actualBond M k

def higherDifference (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) (k : ℤ) : ℝ :=
  actualBond M k - higherHybrid M j L c k

def higherPath (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) (τ : ℝ) (k : ℤ) : ℝ :=
  higherHybrid M j L c k + τ * higherDifference M j L c k

theorem higherHybrid_on_window (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) (k : ℤ)
    (hk : k ∈ Finset.Icc (j-L) (j+L)) : higherHybrid M j L c k = c k := by
  simp [higherHybrid,hk]

theorem higherDifference_outside (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) (k : ℤ)
    (hk : k ∉ Finset.Icc (j-L) (j+L)) : higherDifference M j L c k = 0 := by
  simp [higherDifference,higherHybrid,hk]

theorem higherPath_zero (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) :
    higherPath M j L c 0 = higherHybrid M j L c := by
  funext k
  simp [higherPath]

theorem higherPath_one (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ) :
    higherPath M j L c 1 = actualBond M := by
  funext k
  unfold higherPath higherDifference
  ring

theorem entry_difference_all_order
    (M : ℕ) (j : ℤ) (L : ℕ) (c : ℤ → ℝ)
    (F : (ℤ → ℝ) → ℤ → ℝ) (K : ℝ → ℤ → ℤ → ℝ)
    (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hDuhamel : ∀ k ∈ Finset.Icc (j - L) (j + L),
      ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => F (higherPath M j L c t) k)
          (∑ m ∈ Finset.Icc (j - L) (j + L),
            K τ k m * higherDifference M j L c m) τ) :
    ∀ k ∈ Finset.Icc (j - L) (j + L),
      F (actualBond M) k - F (higherHybrid M j L c) k =
        ∑ m ∈ Finset.Icc (j - L) (j + L),
          averageKernel K k m * higherDifference M j L c m := by
  intro k hk
  let W : Finset ℤ := Finset.Icc (j - L) (j + L)
  let d : ℤ → ℝ := higherDifference M j L c
  have hTerm (m : ℤ) :
      IntervalIntegrable (fun τ : ℝ => K τ k m * d m) volume (0 : ℝ) 1 := by
    exact ((hCont k m).mul continuous_const).intervalIntegrable 0 1
  have hInt :
      IntervalIntegrable (fun τ : ℝ => ∑ m ∈ W, K τ k m * d m)
        volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum W
    intro m hm
    exact (hCont k m).mul continuous_const
  have hFTC :
      (∫ τ in (0 : ℝ)..1, ∑ m ∈ W, K τ k m * d m) =
        F (actualBond M) k - F (higherHybrid M j L c) k := by
    have hD : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => F (higherPath M j L c t) k)
          (∑ m ∈ W, K τ k m * d m) τ := hDuhamel k hk
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt
    simpa only [higherPath_zero, higherPath_one] using h
  rw [← hFTC]
  change (∫ τ in (0 : ℝ)..1, ∑ m ∈ W, K τ k m * d m) =
    ∑ m ∈ W, averageKernel K k m * d m
  rw [intervalIntegral.integral_finset_sum (fun m _ => hTerm m)]
  apply Finset.sum_congr rfl
  intro m hm
  unfold averageKernel
  rw [intervalIntegral.integral_mul_const]

theorem averageKernel_decay_order (P : ℕ) (K : ℝ → ℤ → ℤ → ℝ) {Cf : ℝ}
    (hDecay : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k m : ℤ,
      |K τ k m| ≤ Cf * ((1 + |(k : ℝ) - (m : ℝ)|) ^ P)⁻¹)
    (k m : ℤ) :
    |averageKernel K k m| ≤ Cf * ((1 + |(k : ℝ) - (m : ℝ)|) ^ P)⁻¹ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun τ => K τ k m)
    (C := Cf * ((1 + |(k : ℝ) - (m : ℝ)|) ^ P)⁻¹)
    (fun τ hτ => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
      exact hDecay τ ⟨hτ.1.le, hτ.2⟩ k m)
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
  exact h

theorem actual_hybrid_residual_bound_order
    (M : ℕ) (hM : 0 < M) (j : ℤ) (L : ℕ) (N : ℕ) (c : ℤ → ℝ)
    (F : (ℤ → ℝ) → ℤ → ℝ)
    {Ca Cb Cf : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf)
    (hActualBound : ∀ m : ℤ, 0 ≤ actualBond M m ∧ actualBond M m ≤ 1 / 2)
    (hProfileBound : ∀ m : ℤ, 0 ≤ c m ∧ c m ≤ 1 / 2)
    (hRa : ∀ k ∈ Finset.Icc (j - L) (j + L),
      |Rate514ConcreteResidual.residual F M (actualBond M) k| ≤ Ca / (M : ℝ)^N)
    (hRb : ∀ k ∈ Finset.Icc (j - L) (j + L),
      |Rate514ConcreteResidual.residual F M (c) k| ≤ Cb / (M : ℝ)^N)
    (hLocality : ∀ k ∈ Finset.Icc (j - L) (j + L),
      |F (c) k - F (higherHybrid M j L c) k| ≤
        ∑' m : ℤ,
          |c m - higherHybrid M j L c m| *
            (Cf * ((1 + |(k : ℝ) - (m : ℝ)|) ^ (3*N+2))⁻¹))
    (hSummable : ∀ k ∈ Finset.Icc (j - L) (j + L),
      Summable fun m : ℤ =>
        |c m - higherHybrid M j L c m| *
          (Cf * ((1 + |(k : ℝ) - (m : ℝ)|) ^ (3*N+2))⁻¹)) :
    ∀ k ∈ Finset.Icc (j - L) (j + L),
      |Rate514ConcreteResidual.residual F M (actualBond M) k -
        Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k| ≤
        (Ca + Cb + Cf * Z2) *
          (1 / (M : ℝ)^N +
            ((1 + Rate514.Dist L j k) ^ (3*N))⁻¹) := by
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hZ : 0 ≤ Z2 :=
    tsum_nonneg fun n => inv_nonneg.mpr (pow_nonneg (by positivity) _)
  have hHybridBound : ∀ m : ℤ,
      0 ≤ higherHybrid M j L c m ∧ higherHybrid M j L c m ≤ 1 / 2 := by
    intro m
    by_cases hm : m ∈ Finset.Icc (j - L) (j + L)
    · simpa only [higherHybrid, if_pos hm] using hProfileBound m
    · simpa only [higherHybrid, if_neg hm] using hActualBound m
  have hCzero : ∀ m ∈ Finset.Icc (j - L) (j + L),
      c m - higherHybrid M j L c m = 0 := by
    intro m hm
    rw [higherHybrid_on_window M j L c m hm]
    ring
  have hCbound : ∀ m : ℤ,
      |c m - higherHybrid M j L c m| ≤ 1 := by
    intro m
    have hp := hProfileBound m
    have hh := hHybridBound m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro k hk
  let A : ℝ := Rate514ConcreteResidual.residual F M (actualBond M) k
  let B : ℝ := Rate514ConcreteResidual.residual F M (c) k
  let G : ℝ := F (c) k - F (higherHybrid M j L c) k
  let T : ℝ := ((1 + Rate514.Dist L j k) ^ (3*N))⁻¹
  have hT : 0 ≤ T := by
    have hD := dist_ge_one j L hk
    dsimp [T]
    positivity
  have hHybrid : |G| ≤ Cf * Z2 * T := by
    have hconv := hybrid_tail_general (3*N) j L hk
      (fun m : ℤ => c m - higherHybrid M j L c m)
      hCf hCzero hCbound
    exact (hLocality k hk).trans hconv
  have hResDecomp :
      Rate514ConcreteResidual.residual F M (actualBond M) k -
          Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k =
        (A - B) + G := by
    have hb := higherHybrid_on_window M j L c k hk
    simp only [A, B, G, Rate514ConcreteResidual.residual]
    rw [hb]
    ring
  have htri : |A - B| ≤ |A| + |B| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le A (-B)
  have hAbs :
      |Rate514ConcreteResidual.residual F M (actualBond M) k -
          Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k| ≤
        |A| + |B| + |G| := by
    rw [hResDecomp]
    exact (abs_add_le (A - B) G).trans ((by linarith only [htri]))
  have hAB : |A| ≤ Ca / (M : ℝ)^N := hRa k hk
  have hBB : |B| ≤ Cb / (M : ℝ)^N := hRb k hk
  have hSimple :
      |Rate514ConcreteResidual.residual F M (actualBond M) k -
        Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k| ≤
        (Ca + Cb) / (M : ℝ)^N + Cf * Z2 * T := by
    calc
      _ ≤ |A| + |B| + |G| := hAbs
      _ ≤ Ca / (M : ℝ)^N + Cb / (M : ℝ)^N + Cf * Z2 * T := by
        linarith [hAB, hBB, hHybrid]
      _ = (Ca + Cb) / (M : ℝ)^N + Cf * Z2 * T := by rw [add_div]
  have hCross1 : 0 ≤ (Ca + Cb) * T :=
    mul_nonneg (add_nonneg hCa hCb) hT
  have hCross2 : 0 ≤ Cf * Z2 / (M : ℝ)^N :=
    div_nonneg (mul_nonneg hCf hZ) (pow_nonneg hMreal.le _)
  calc
    |Rate514ConcreteResidual.residual F M (actualBond M) k -
        Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k|
      ≤ (Ca + Cb) / (M : ℝ)^N + Cf * Z2 * T := hSimple
    _ ≤ (Ca + Cb + Cf * Z2) * (1 / (M : ℝ)^N + T) := by
      calc
        (Ca + Cb) / (M : ℝ)^N + Cf * Z2 * T
          ≤ (Ca + Cb) / (M : ℝ)^N + Cf * Z2 * T +
              ((Ca + Cb) * T + Cf * Z2 / (M : ℝ)^N) := by
            linarith [hCross1, hCross2]
        _ = (Ca + Cb + Cf * Z2) * (1 / (M : ℝ)^N + T) := by ring
    _ = (Ca + Cb + Cf * Z2) *
        (1 / (M : ℝ)^N +
          ((1 + Rate514.Dist L j k) ^ (3*N))⁻¹) := rfl


/-- Exact higher-order residual equation, with the reciprocal coefficient
derived algebraically from the actual and hybrid bonds. -/
theorem higher_residual_equation (M : ℕ) (hM : 0 < M) (j : ℤ) (L : ℕ)
    (c : ℤ → ℝ) (F : (ℤ → ℝ) → ℤ → ℝ) (K : ℝ → ℤ → ℤ → ℝ)
    (ha : ∀ k ∈ Finset.Icc (j-L) (j+L), 0 < actualBond M k)
    (hb : ∀ k ∈ Finset.Icc (j-L) (j+L), 0 < c k)
    (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hD : ∀ k ∈ Finset.Icc (j-L) (j+L), ∀ τ ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => F (higherPath M j L c t) k)
        (∑ m ∈ Finset.Icc (j-L) (j+L), K τ k m * higherDifference M j L c m) τ)
    (k : ℤ) (hk : k ∈ Finset.Icc (j-L) (j+L)) :
    Rate514ConcreteResidual.residual F M (actualBond M) k - Rate514ConcreteResidual.residual F M (higherHybrid M j L c) k =
      (∑ m ∈ Finset.Icc (j-L) (j+L), averageKernel K k m * higherDifference M j L c m) +
      (k:ℝ)/((M:ℝ)*actualBond M k*c k)*higherDifference M j L c k := by
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have he := entry_difference_all_order M j L c F K hCont hD k hk
  have hhy := higherHybrid_on_window M j L c k hk
  unfold Rate514ConcreteResidual.residual
  have h := Rate514Assembly.residual_difference (k := k) hMr (ha k hk).ne'
    (show higherHybrid M j L c k ≠ 0 by rw [hhy]; exact (hb k hk).ne') he
  rw [hhy] at h
  rw [hhy]
  change _ = _ + _ * (actualBond M k - higherHybrid M j L c k)
  rw [hhy]
  exact h

/-- Application of the already certified all-order finite-window theorem
to the literal actual recurrence coefficient and literal profile series.
No assumed central gap, weighted energy, averaged positivity or residual
difference equation. Instantaneous calculus and the two analytic residual
bounds are kept explicit for the remaining analytic instantiation. -/
theorem actual_coefficient_transfer (M j L n : ℕ) (hM : 0 < M) (hj : 0 < j)
    (b : ℕ → ℝ → ℝ) (F : (ℤ → ℝ) → ℤ → ℝ) (K : ℝ → ℤ → ℤ → ℝ)
    (ε c t Ca Cb Cf : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (ht : 0 < t)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hL : 2 ≤ L)
    (hLM : c*(M:ℝ) ≤ L)
    (hIndex : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), t ≤ (k:ℝ)/(M:ℝ))
    (hA : ∀ k : ℤ, 0 ≤ actualBond M k ∧ actualBond M k ≤ 1/2)
    (hB : ∀ k : ℤ, 0 ≤ higherApprox b (n+1) M k ∧ higherApprox b (n+1) M k ≤ 1/2)
    (hAp : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), 0 < actualBond M k)
    (hBp : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), 0 < higherApprox b (n+1) M k)
    (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hSym : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ, K τ k m = K τ m k)
    (hPSD : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ (W : Finset ℤ) (x : ℤ → ℝ),
      0 ≤ ∑ k ∈ W, ∑ m ∈ W, K τ k m*x k*x m)
    (hDecay : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ,
      |K τ k m| ≤ Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹)
    (hD : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), ∀ τ ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => F (higherPath M j L (higherApprox b (n+1) M) s) k)
        (∑ m ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), K τ k m *
          higherDifference M j L (higherApprox b (n+1) M) m) τ)
    (hRa : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |Rate514ConcreteResidual.residual F M (actualBond M) k| ≤ Ca/(M:ℝ)^(n+1))
    (hRb : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |Rate514ConcreteResidual.residual F M (higherApprox b (n+1) M) k| ≤ Cb/(M:ℝ)^(n+1))
    (hLocality : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |F (higherApprox b (n+1) M) k - F (higherHybrid M j L (higherApprox b (n+1) M)) k| ≤
        ∑' m : ℤ, |higherApprox b (n+1) M m -
          higherHybrid M j L (higherApprox b (n+1) M) m| *
            (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹))
    (hSummable : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      Summable fun m : ℤ => |higherApprox b (n+1) M m -
          higherHybrid M j L (higherApprox b (n+1) M) m| *
            (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹))
    (hsmall : ε^2*(((n+2:ℕ):ℝ)^2*Cf*Z2) ≤ 4*t) :
    |Real.sqrt (betaM M j)/(M:ℝ) -
      ∑ q ∈ range (n+1), b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤
      (2*Real.sqrt (2*(Ca+Cb+Cf*Z2)^2*
        (Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹))/(4*t))/(M:ℝ)^(n+1) := by
  let W := Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L)
  let a := higherApprox b (n+1) M
  let d := higherDifference M (j:ℤ) L a
  let r := fun k => Rate514ConcreteResidual.residual F M (actualBond M) k - Rate514ConcreteResidual.residual F M (higherHybrid M j L a) k
  let μ := fun k : ℤ => (k:ℝ)/((M:ℝ)*actualBond M k*a k)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hmu : ∀ k ∈ W, 4*t ≤ μ k := by
    intro k hk
    exact mu_lower hm (hAp k hk) (hA k).2 (hBp k hk) (hB k).2 ht.le (hIndex k hk)
  have heq : ∀ k ∈ W, r k = (∑ m ∈ W, averageKernel K k m*d m)+μ k*d k :=
    fun k hk => higher_residual_equation M hM j L a F K hAp hBp hCont hD k hk
  have hres := actual_hybrid_residual_bound_order M hM j L (n+1) a F
    hCa hCb hCf hA hB hRa hRb hLocality hSummable
  have h := rate_assembly_order n (j:ℤ) L hL hε hε1 hm hc hLM
    (show 0 < 4*t by positivity) hCf (averageKernel K) d r μ
    (fun k _ m _ => averageKernel_symmetric K hSym k m)
    (averageKernel_psd K hCont hPSD W)
    (averageKernel_decay_order _ K hDecay) hmu heq hsmall hres
  let D := 2*(Ca+Cb+Cf*Z2)^2*(Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹)
  have hz : 0 ≤ Z2 := tsum_nonneg (fun k => by positivity)
  have ho : 0 ≤ Ωε ε := tsum_nonneg (fun k => by positivity)
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hpos : (0:ℝ) < 4*t := by positivity
  have hid : ((2*Real.sqrt D/(4*t))/(M:ℝ)^(n+1))^2 =
      4/(4*t)^2*(D/(M:ℝ)^(2*(n+1))) := by
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt hD0,← pow_mul,show (n+1)*2=2*(n+1) by omega]
    ring
  change d (j:ℤ)^2 ≤ 4/(4*t)^2*(D/(M:ℝ)^(2*(n+1))) at h
  rw [← hid,← sq_abs (d (j:ℤ))] at h
  have habs : |d (j:ℤ)| ≤ (2*Real.sqrt D/(4*t))/(M:ℝ)^(n+1) := by
    nlinarith [abs_nonneg (d (j:ℤ)),show 0 ≤ (2*Real.sqrt D/(4*t))/(M:ℝ)^(n+1) by positivity]
  have hjw : (j:ℤ) ∈ W := by
    simp only [W,Finset.mem_Icc]
    constructor <;> omega
  have hjp : (0:ℤ) < (j:ℤ) := by omega
  unfold d higherDifference at habs
  rw [higherHybrid_on_window M j L a j hjw,actualBond,if_pos hjp,Int.toNat_ofNat] at habs
  simpa [a,higherApprox,D] using habs

end UniformLanczos.ActualFreudTransfer20261201
#print axioms UniformLanczos.ActualFreudTransfer20261201.higherHybrid_on_window
#print axioms UniformLanczos.ActualFreudTransfer20261201.higherDifference_outside
#print axioms UniformLanczos.ActualFreudTransfer20261201.higherPath_zero
#print axioms UniformLanczos.ActualFreudTransfer20261201.higherPath_one
#print axioms UniformLanczos.ActualFreudTransfer20261201.entry_difference_all_order
#print axioms UniformLanczos.ActualFreudTransfer20261201.averageKernel_decay_order
#print axioms UniformLanczos.ActualFreudTransfer20261201.actual_hybrid_residual_bound_order
#print axioms UniformLanczos.ActualFreudTransfer20261201.higher_residual_equation
#print axioms UniformLanczos.ActualFreudTransfer20261201.actual_coefficient_transfer
