import M15_V607L_KernelApprox

/-! Recursive integral finite parts of the actual spatial Taylor
coefficients. Approximating the zero-energy conjugated kernel by finite
backward Volterra integrals enables arbitrary prescribed radial accuracy.
The subtraction scheme is integral, with basepoint 1; it does not identify
the coefficients in a canonical monomial/logarithm basis. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

inductive SpatialModel (K : ℕ→ℝ→State→L[ℂ] State) (v : State) :
    ℕ→(ℝ→State)→Prop
  | zero : SpatialModel K v 0 (fun _ => v)
  | succ {m f} : SpatialModel K v m f → (N : ℕ) → (l : State) →
      SpatialModel K v (m+1) (fun t => (∫ s in (1:ℝ)..t,K N s (f s))+l)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem energyCoordinates_zero_frequency (v : State) (t : ℝ) :
    g.energyCoordinates c v 0 t=v := by
  have hd (s : ℝ) : HasDerivAt (fun t => g.energyCoordinates c v 0 t) 0 s := by
    simpa using g.energyCoordinates_deriv c v 0 s
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h]
  simp [energyCoordinates,zeroEven,zeroOdd,evenBasis,evenMom,oddBasis,oddMom,
    g.basis_zero,g.basisMom_zero,frameCoordinates,frameDet]

theorem energyCoordinateCoefficient_zero (v : State) (t : ℝ) :
    g.energyCoordinateCoefficient c v t 0=v := by
  unfold energyCoordinateCoefficient
  rw [mul_zero,fixedTaylor_zero (g.energyCoordinates_entire c v t),g.energyCoordinates_zero_frequency]

theorem energyCoordinateCoefficient_contOn (v : State) (m : ℕ) :
    ContinuousOn (fun t => g.energyCoordinateCoefficient c v t m) (Ici 1) := by
  cases m with
  | zero =>
    simp only [g.energyCoordinateCoefficient_zero]
    exact continuous_const.continuousOn
  | succ m =>
    exact fun t ht => (g.energyCoordinate_coefficient_deriv c v m
      (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt

theorem zeroKernel_coefficient_contOn (v : State) (m : ℕ) :
    ContinuousOn (fun t => g.zeroKernel c t (g.energyCoordinateCoefficient c v t m)) (Ici 1) := by
  have ha : ContinuousOn (fun t => (g.zeroEven c t).1) (Ici 1) :=
    (show Continuous (g.basis c (1,0) 0) from
      continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (1,0) 0 t).continuousAt)).continuousOn
  have hb : ContinuousOn (fun t => (g.zeroOdd c t).1) (Ici 1) :=
    (show Continuous (g.basis c (0,1) 0) from
      continuous_iff_continuousAt.mpr (fun t => (g.basis_deriv c (0,1) 0 t).continuousAt)).continuousOn
  have hf := g.energyCoordinateCoefficient_contOn c v m
  simp_rw [zeroKernel,triangularKernel_apply]
  exact (hb.neg.mul ((ha.mul hf.fst).add (hb.mul hf.snd))).prodMk
    (ha.mul ((ha.mul hf.fst).add (hb.mul hf.snd)))

theorem energyCoordinate_polynomial_growth (v : State) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥1, ‖g.energyCoordinateCoefficient c v t m‖≤C*t^(3*m) := by
  obtain ⟨K,hK,hKern⟩ := g.zeroKernel_polynomial_bound c
  induction m with
  | zero =>
    exact ⟨‖v‖,norm_nonneg _,fun _ _ => by simp [g.energyCoordinateCoefficient_zero]⟩
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih
    let f := fun s => g.energyCoordinateCoefficient c v s (m+1)
    refine ⟨‖f 1‖+4*K*C,by positivity,fun t ht => ?_⟩
    have ht0 : 0<t := zero_lt_one.trans_le ht
    have bound (s : ℝ) (hs : s∈Icc (1:ℝ) t) :
        ‖g.zeroKernel c s (g.energyCoordinateCoefficient c v s m)‖≤4*K*C*t^(3*m+2) := by
      refine (hKern s (by linarith [hs.1]) _).trans ?_
      calc
        _ ≤ K*(2*t)^2*(C*t^(3*m)) := by
          have hs0 : 0≤s := by linarith [hs.1]
          have hs' : 1+s≤2*t := by linarith [hs.2]
          gcongr
          exact (h s hs.1).trans (by gcongr; exact hs.2)
        _ = _ := by rw [pow_add]; ring
    have hh := (convex_Icc (1:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=f) (fun s hs => (g.energyCoordinate_coefficient_deriv c v m
        (zero_lt_one.trans_le hs.1)).hasDerivWithinAt)
      bound (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hh
    have hnorm := norm_sub_le_norm_sub_add_norm_sub (f t) (f 1) 0
    rw [sub_zero,sub_zero] at hnorm
    have hpow : 1≤t^(3*(m+1)) := one_le_pow₀ ht
    change ‖f t‖≤_
    calc
      _ ≤ 4*K*C*t^(3*m+2)*(t-1)+‖f 1‖ := hnorm.trans (add_le_add_right hh _)
      _ ≤ 4*K*C*t^(3*m+2)*t+‖f 1‖*t^(3*(m+1)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (le_mul_of_one_le_right (norm_nonneg _) hpow)
      _ = _ := by rw [Nat.mul_succ,show 3*m+3=(3*m+2)+1 by omega,pow_succ]; ring

/-- A concrete finite-part step, including the integral definition and
convergence, whenever the driver and its counterterm have a prescribed
integrable difference. -/
theorem spatial_finite_part_step (v : State) (m N p : ℕ) (hp : 0<p)
    {F : ℝ→State} (hF : Continuous F) {C : ℝ} (hC : 0≤C)
    (hb : ∀ t≥1, ‖g.zeroKernel c t (g.energyCoordinateCoefficient c v t m)-
      g.zeroKernelApprox c N t (F t)‖≤C/t^(p+1)) :
    ∃ l : State,
      l=g.energyCoordinateCoefficient c v 1 (m+1)+∫ s in Ioi (1:ℝ),
        g.zeroKernel c s (g.energyCoordinateCoefficient c v s m)-g.zeroKernelApprox c N s (F s) ∧
      Tendsto (fun t => g.energyCoordinateCoefficient c v t (m+1)-
        ∫ s in (1:ℝ)..t,g.zeroKernelApprox c N s (F s)) atTop (𝓝 l) ∧
      ∀ t≥1, ‖g.energyCoordinateCoefficient c v t (m+1)-
        ((∫ s in (1:ℝ)..t,g.zeroKernelApprox c N s (F s))+l)‖≤C/((p:ℝ)*t^p) :=
  finitePart_of_derivative (fun _ ht => g.energyCoordinate_coefficient_deriv c v m
    (zero_lt_one.trans_le ht)) (g.zeroKernel_coefficient_contOn c v m)
    (g.zeroKernelApprox_cont c N F hF) hC hp hb

theorem spatial_integral_finite_parts_all_orders (v : State) (m : ℕ) :
    ∀ p : ℕ, 0<p → ∃ F : ℝ→State, SpatialModel (g.zeroKernelApprox c) v m F ∧
      Continuous F ∧ ∃ C : ℝ, 0≤C ∧ ∀ t≥1,
        ‖g.energyCoordinateCoefficient c v t m-F t‖≤C/t^p := by
  obtain ⟨K,hK,hKern⟩ := g.zeroKernel_polynomial_bound c
  induction m with
  | zero =>
    intro p hp
    exact ⟨fun _ => v,SpatialModel.zero,continuous_const,0,le_rfl,
      fun _ _ => by simp [g.energyCoordinateCoefficient_zero]⟩
  | succ m ih =>
    intro p hp
    obtain ⟨F,hModel,hF,C,hC,herr⟩ := ih (p+3) (by omega)
    obtain ⟨A,hA,hgrowth⟩ := g.energyCoordinate_polynomial_growth c v m
    let N := p+3*m+1
    obtain ⟨D,hD,hKapprox⟩ := g.zeroKernelApprox_all_orders c N
    let E := 4*K*C+D*(A+C)
    have hE : 0≤E := by dsimp [E]; positivity
    have hdriver (t : ℝ) (ht : 1≤t) :
        ‖g.zeroKernel c t (g.energyCoordinateCoefficient c v t m)-
           g.zeroKernelApprox c N t (F t)‖≤E/t^(p+1) := by
      have ht0 : 0<t := zero_lt_one.trans_le ht
      let u := g.energyCoordinateCoefficient c v t m
      have hFgrowth : ‖F t‖≤(A+C)*t^(3*m) := by
        have h := norm_sub_le_norm_sub_add_norm_sub (F t) u 0
        rw [sub_zero,sub_zero,norm_sub_rev] at h
        have hcc := (herr t ht).trans (div_le_self hC (one_le_pow₀ ht))
        calc
          _ ≤ C+A*t^(3*m) := h.trans (add_le_add hcc (hgrowth t ht))
          _ ≤ C*t^(3*m)+A*t^(3*m) := add_le_add_right
            (le_mul_of_one_le_right hC (one_le_pow₀ ht)) _
          _ = _ := by ring
      have h1 : ‖g.zeroKernel c t (u-F t)‖≤4*K*C/t^(p+1) := by
        refine (hKern t ht0.le _).trans ?_
        calc
          _ ≤ K*(2*t)^2*(C/t^(p+3)) := by
            have hh : 1+t≤2*t := by linarith
            gcongr
            exact herr t ht
          _ = _ := by rw [show p+3=(p+1)+2 by omega,pow_add]; field_simp [ht0.ne']; ring
      have h2 : ‖g.zeroKernel c t (F t)-g.zeroKernelApprox c N t (F t)‖≤D*(A+C)/t^(p+1) := by
        refine (hKapprox t ht _).trans ?_
        calc
          _ ≤ D/t^N*((A+C)*t^(3*m)) := mul_le_mul_of_nonneg_left hFgrowth (by positivity)
          _ = _ := by
            dsimp [N]
            rw [show p+3*m+1=(p+1)+3*m by omega,pow_add]
            field_simp [ht0.ne'] <;> ring
      change ‖g.zeroKernel c t u-g.zeroKernelApprox c N t (F t)‖≤_
      rw [show g.zeroKernel c t u-g.zeroKernelApprox c N t (F t)=
        g.zeroKernel c t (u-F t)+(g.zeroKernel c t (F t)-g.zeroKernelApprox c N t (F t)) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [E]; ring))
    obtain ⟨l,hl,hlim,hrem⟩ := g.spatial_finite_part_step c v m N p hp hF hE hdriver
    refine ⟨_,SpatialModel.succ hModel N l,?_,E/(p:ℝ),by positivity,fun t ht => ?_⟩
    · exact (intervalIntegral.continuous_primitive
        (fun a b => (g.zeroKernelApprox_cont c N F hF).intervalIntegrable a b) _).add continuous_const
    · exact (hrem t ht).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.LogGeometry
