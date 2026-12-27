import M15_V607Q_ConnectorTransport

/-! Scalar algebra for the mixed radial/inverse-log remainder. -/
noncomputable section
set_option maxHeartbeats 300000
open Set Filter Topology
namespace M15.Normalized.ComplexGeometry

def mixedFactor (d ell : ℝ) (N L : ℕ) : ℝ :=
  (1/d^2)^(N+1)+1/ell^(L+1)

theorem mixedFactor_nonneg {d ell : ℝ} (hd : 0<d) (he : 0<ell) (N L : ℕ) :
    0≤mixedFactor d ell N L := by
  unfold mixedFactor
  positivity

theorem mixedFactor_le_two {d ell : ℝ} (hd : 1≤d) (he : 1≤ell) (N L : ℕ) :
    mixedFactor d ell N L≤2 := by
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have he0 : 0<ell := zero_lt_one.trans_le he
  have hr : (1/d^2)^(N+1)≤1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (one_le_pow₀ hd))
  have hl : 1/ell^(L+1)≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ he)
  unfold mixedFactor
  linarith

theorem mixed_picard_factor (d K : ℝ) (N : ℕ) :
    (K/d^2)^(N+2)=K^(N+2)/d^2*(1/d^2)^(N+1) := by
  rw [show N+2=N+1+1 by omega,pow_succ (K/d^2),div_pow,div_pow,pow_succ K,one_pow]
  ring

theorem mixed_picard_bound {d ell E F K A M : ℝ}
    (hd : 0<d) (he : 0<ell) (hE : 0≤E) (hF : 0≤F) (hK : 0≤K)
    (hA : 0≤A) (hM : 0≤M) (N L : ℕ) :
    2*(M*(E*(1/d^2)^(N+1)+F/ell^(L+1))/d^2)+2*A*(K/d^2)^(N+2)≤
      (2*M*(E+F)+2*A*K^(N+2))/d^2*mixedFactor d ell N L := by
  rw [mixed_picard_factor, mixedFactor]
  apply sub_nonneg.mp
  rw [show (2*M*(E+F)+2*A*K^(N+2))/d^2*((1/d^2)^(N+1)+1/ell^(L+1))-
    (2*(M*(E*(1/d^2)^(N+1)+F/ell^(L+1))/d^2)+
      2*A*(K^(N+2)/d^2*(1/d^2)^(N+1))) =
    2*M*F/d^2*(1/d^2)^(N+1)+(2*M*E+2*A*K^(N+2))/d^2*(1/ell^(L+1)) by ring]
  positivity

theorem mixed_state_small {d ell H M : ℝ} (hd : 1≤d) (he : 1≤ell)
    (hH : 0≤H) (hM : 0<M) (hD : 2*M*H+1≤d) (N L : ℕ) :
    H/d^2*mixedFactor d ell N L≤1/M := by
  have hd0 : 0<d := zero_lt_one.trans_le hd
  refine (mul_le_mul_of_nonneg_left (mixedFactor_le_two hd he N L)
    (by positivity : 0≤H/d^2)).trans ?_
  rw [show H/d^2*2=2*H/d^2 by ring]
  apply (div_le_div_iff₀ (by positivity) hM).mpr
  nlinarith [sq_nonneg (d-1)]

theorem mixed_momentum_small {d ell H K δ : ℝ} (hd : 1≤d) (he : 1≤ell)
    (hH : 0≤H) (hK : 0<K) (hδ : 0<δ) (hD : 4*K*H/δ+1≤d)
    (N L : ℕ) :
    H/d^3*mixedFactor d ell N L≤δ/(2*K*d^2) := by
  have hd0 : 0<d := zero_lt_one.trans_le hd
  refine (mul_le_mul_of_nonneg_left (mixedFactor_le_two hd he N L)
    (by positivity : 0≤H/d^3)).trans ?_
  rw [show H/d^3*2=2*H/d^3 by ring]
  have hD' : 4*K*H≤δ*d := by
    have h := (div_le_iff₀ hδ).mp (show 4*K*H/δ≤d by linarith)
    linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right hD' (show 0≤d^2 by positivity)
  nlinarith

theorem mixed_transfer_multiplier {d δ H u : ℝ} (hd : 0<d) (hδ : 0<δ) :
    (2*d^2/δ^2)*(H/d^3*u)=(2*H/δ^2)/d*u := by
  field_simp [hd.ne',hδ.ne']; ring

end M15.Normalized.ComplexGeometry
