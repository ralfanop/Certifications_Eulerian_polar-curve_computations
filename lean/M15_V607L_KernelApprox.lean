import M15_V607L_ZeroTailApprox
import M15_V607L_TriangularTransport

/-! The zero-energy conjugated kernel has frequency-independent
approximants with arbitrary radial accuracy, obtained from finite
backward Volterra integrals rather than formal log-flat remainders. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
open M15.CentralODE

theorem triangularKernel_diff_bound (a b a' b' : ℂ) (z : State) :
    ‖triangularKernel a b z-triangularKernel a' b' z‖≤
      (‖a-a'‖+‖b-b'‖)*(‖a‖+‖b‖+(‖a'‖+‖b'‖))*‖z‖ := by
  let f := (a-a')*z.1+(b-b')*z.2
  let f' := a'*z.1+b'*z.2
  have he : triangularKernel a b z-triangularKernel a' b' z=
      f • ((-b,a):State)+f' • ((-(b-b'),a-a'):State) := by
    rw [triangularKernel_apply,triangularKernel_apply]
    apply Prod.ext <;> simp [f,f',Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hf : ‖f‖≤(‖a-a'‖+‖b-b'‖)*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))
  have hf' : ‖f'‖≤(‖a'‖+‖b'‖)*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))
  have h1 : ‖((-b,a):State)‖≤‖a‖+‖b‖ := by rw [Prod.norm_def,norm_neg]; exact max_le (by linarith [norm_nonneg a]) (by linarith [norm_nonneg b])
  have h2 : ‖((-(b-b'),a-a'):State)‖≤‖a-a'‖+‖b-b'‖ := by
    rw [Prod.norm_def,norm_neg]; exact max_le (by linarith [norm_nonneg (a-a')]) (by linarith [norm_nonneg (b-b')])
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul hf h1 (norm_nonneg _) (by positivity))
    (mul_le_mul hf' h2 (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem triangularKernel_joint_cont (a b : ℝ→ℂ) (ha : Continuous a) (hb : Continuous b)
    (f : ℝ→State) (hf : Continuous f) :
    Continuous (fun t => triangularKernel (a t) (b t) (f t)) := by
  simp_rw [triangularKernel_apply]
  exact (hb.neg.mul ((ha.mul hf.fst).add (hb.mul hf.snd))).prodMk
    (ha.mul ((ha.mul hf.fst).add (hb.mul hf.snd)))

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def zeroPositionApprox (v : State) (N : ℕ) (t : ℝ) : ℂ :=
  (g.zeroFrameApprox c v N t).1+(t:ℂ)*(g.zeroFrameApprox c v N t).2

theorem zeroPositionApprox_cont (v : State) (N : ℕ) :
    Continuous (g.zeroPositionApprox c v N) :=
  (g.zeroFrameApprox_cont c v N).fst.add (Complex.continuous_ofReal.mul (g.zeroFrameApprox_cont c v N).snd)

theorem zeroPositionApprox_all_orders :
    ∀ p : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (t : ℝ), 1≤t →
      ‖g.basis c v 0 t-g.zeroPositionApprox c v (p+1) t‖≤C*‖v‖/t^p := by
  intro p
  obtain ⟨K,hK,h⟩ := g.zeroFrameApprox_all_orders c
  refine ⟨4*Real.exp K*K^(p+1),by positivity,fun v t ht => ?_⟩
  let z := g.innerFrame c v 0 t
  let z' := g.zeroFrameApprox c v (p+1) t
  have he : g.basis c v 0 t=z.1+(t:ℂ)*z.2 := by
    unfold z innerFrame
    simp [regularFrame,regularS,regularC]
  have hz := h v (p+1) t ht
  have ht0 : 0<t := zero_lt_one.trans_le ht
  rw [he,zeroPositionApprox]
  change ‖z.1+(t:ℂ)*z.2-(z'.1+(t:ℂ)*z'.2)‖≤_
  rw [show z.1+(t:ℂ)*z.2-(z'.1+(t:ℂ)*z'.2)=(z-z').1+(t:ℂ)*(z-z').2 by simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht0.le]
  have H := add_le_add (norm_fst_le (z-z')) (mul_le_mul_of_nonneg_left (norm_snd_le (z-z')) ht0.le)
  refine H.trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  calc
    _ ≤ (2*t)*(2*(Real.exp K*‖v‖)*K^(p+1)/t^(p+1)) := by gcongr <;> linarith
    _ = _ := by rw [pow_succ]; field_simp [ht0.ne']; ring

def zeroKernelApprox (p : ℕ) (t : ℝ) : State→L[ℂ] State :=
  triangularKernel (g.zeroPositionApprox c (1,0) (p+2) t) (g.zeroPositionApprox c (0,1) (p+2) t)

theorem zeroKernelApprox_cont (p : ℕ) (f : ℝ→State) (hf : Continuous f) :
    Continuous (fun t => g.zeroKernelApprox c p t (f t)) :=
  triangularKernel_joint_cont _ _ (g.zeroPositionApprox_cont c (1,0) _) (g.zeroPositionApprox_cont c (0,1) _) f hf

theorem zeroKernelApprox_all_orders (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥1, ∀ z : State,
      ‖g.zeroKernel c t z-g.zeroKernelApprox c p t z‖≤C/t^p*‖z‖ := by
  obtain ⟨A,hA,h⟩ := g.basis_position_uniform c
  obtain ⟨D,hD,hd⟩ := g.zeroPositionApprox_all_orders c (p+1)
  refine ⟨2*D*(8*A+2*D),by positivity,fun t ht z => ?_⟩
  let a := (g.zeroEven c t).1
  let b := (g.zeroOdd c t).1
  let a' := g.zeroPositionApprox c (1,0) (p+2) t
  let b' := g.zeroPositionApprox c (0,1) (p+2) t
  have ht0 := zero_lt_one.trans_le ht
  have ha : ‖a‖≤A*(1+t) := by
    simpa [a,zeroEven,evenBasis,Prod.norm_def] using h (1,0) 0 t ht0.le (by simp)
  have hb : ‖b‖≤A*(1+t) := by
    simpa [b,zeroOdd,oddBasis,Prod.norm_def] using h (0,1) 0 t ht0.le (by simp)
  have hda : ‖a-a'‖≤D/t^(p+1) := by
    simpa [a,a',zeroEven,evenBasis,Prod.norm_def] using hd (1,0) t ht
  have hdb : ‖b-b'‖≤D/t^(p+1) := by
    simpa [b,b',zeroOdd,oddBasis,Prod.norm_def] using hd (0,1) t ht
  have hdlt : D/t^(p+1)≤D*t := by
    have h1 : 1≤t^(p+1) := one_le_pow₀ ht
    exact (div_le_self hD h1).trans (le_mul_of_one_le_right hD ht)
  have ha' : ‖a'‖≤(2*A+D)*t := by
    have H := norm_sub_le_norm_sub_add_norm_sub a' a 0
    rw [sub_zero,sub_zero,norm_sub_rev] at H
    nlinarith [hda.trans hdlt,ha,mul_le_mul_of_nonneg_left ht hA]
  have hb' : ‖b'‖≤(2*A+D)*t := by
    have H := norm_sub_le_norm_sub_add_norm_sub b' b 0
    rw [sub_zero,sub_zero,norm_sub_rev] at H
    nlinarith [hdb.trans hdlt,hb,mul_le_mul_of_nonneg_left ht hA]
  have h1 : ‖a-a'‖+‖b-b'‖≤2*D/t^(p+1) := by rw [mul_div_assoc,two_mul]; exact add_le_add hda hdb
  have h2 : ‖a‖+‖b‖+(‖a'‖+‖b'‖)≤(8*A+2*D)*t := by
    nlinarith [ha,hb,ha',hb',mul_le_mul_of_nonneg_left ht hA]
  change ‖triangularKernel a b z-triangularKernel a' b' z‖≤_
  refine (triangularKernel_diff_bound _ _ _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [pow_succ]
  field_simp [ht0.ne']
  <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
