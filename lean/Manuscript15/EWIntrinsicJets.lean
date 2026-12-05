import Mathlib
noncomputable section
namespace Manuscript15.EWIntrinsicJets
def scalar0 (a : ℝ) := -2/a^2
def box0 (a j : ℝ) := 4*(3-j)/a^4
def radial0 (a : ℝ) := 1/a^2
def radial2 (a j : ℝ) := (j-5)/a^4
theorem scale_recovery (a : ℝ) (ha : 0 < a) : Real.sqrt (-2/scalar0 a)=a := by
  have he : -2/scalar0 a=a^2 := by unfold scalar0; field_simp [ha.ne']
  rw [he,Real.sqrt_sq ha.le]
theorem order_recovery (a j : ℝ) (ha : 0 < a) : 3-box0 a j/(scalar0 a)^2=j := by
  unfold box0 scalar0
  field_simp [ha.ne']
  <;> ring
theorem spectral_order (a j : ℝ) (ha : 0 < a) : 5+radial2 a j/(radial0 a)^2=j := by
  unfold radial2 radial0
  field_simp [ha.ne']
  <;> ring
theorem variance_recovery (a v : ℝ) (ha : 0 < a) :
    (3-box0 a (12*v)/(scalar0 a)^2)/12=v := by
  rw [order_recovery a (12*v) ha]
  ring
theorem moment_four_recovery (v m : ℝ) :
    ((122-612*v+30*m+90*v^2)-122+612*v-90*v^2)/30=m := by ring
theorem convolution_four (j : ℝ) :
    (122-612*(j/12)+30*(j/80+j*(j-1)/48)+90*(j/12)^2)/24 =
    (5*j^2-205*j+488)/96 := by ring
theorem fifth_order_quartic : (5*(5:ℝ)^2-205*5+488)/96 = -103/24 := by norm_num
theorem rank_eigen_separation (V K : ℝ) (hV : 0 < V) (hK : 0 < K) :
    -2*V < K-V ∧ -2*V < 0 := by constructor <;> linarith
theorem angular_sign_jet (j u : ℝ) (hj : 1 < j) (hu : u ≠ 0) :
    -(j-1)/2*u^2-5*j*(j-1)/96*u^4 < 0 := by
  have h1 := mul_pos (sub_pos.mpr hj) (sq_pos_of_ne_zero hu)
  have h2 : 0 ≤ 5*j*(j-1)/96*u^4 := by positivity
  nlinarith
theorem intrinsic_pair_unique (a b j k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h1 : scalar0 a=scalar0 b) (h2 : box0 a j=box0 b k) : a=b ∧ j=k := by
  have hab : a=b := by rw [← scale_recovery a ha,← scale_recovery b hb,h1]
  subst b
  rw [← order_recovery a j ha,← order_recovery a k ha,h2]
  exact ⟨rfl,rfl⟩
end Manuscript15.EWIntrinsicJets
#print axioms Manuscript15.EWIntrinsicJets.scale_recovery
#print axioms Manuscript15.EWIntrinsicJets.order_recovery
#print axioms Manuscript15.EWIntrinsicJets.spectral_order
#print axioms Manuscript15.EWIntrinsicJets.variance_recovery
#print axioms Manuscript15.EWIntrinsicJets.moment_four_recovery
#print axioms Manuscript15.EWIntrinsicJets.convolution_four
#print axioms Manuscript15.EWIntrinsicJets.fifth_order_quartic
#print axioms Manuscript15.EWIntrinsicJets.rank_eigen_separation
#print axioms Manuscript15.EWIntrinsicJets.angular_sign_jet
#print axioms Manuscript15.EWIntrinsicJets.intrinsic_pair_unique
