import UniformLanczos.M12CanonicalAllPoleEvaluation
import UniformLanczos.M12CanonicalDerivativeTransport
import UniformLanczos.M12CanonicalFubiniAllOrders
import UniformLanczos.M12CanonicalScalarAllOrders
import UniformLanczos.M12FirstJetPathIndependence
import UniformLanczos.M12SecondJetPathIndependence

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12CanonicalAllPoleEvaluation UniformLanczos.M12CanonicalDerivativeTransport
open UniformLanczos.M12CanonicalFubiniAllOrders UniformLanczos.M12CanonicalScalarAllOrders
open UniformLanczos.M12FirstJetPathIndependence UniformLanczos.M12SecondJetPathIndependence
namespace UniformLanczos.M12TopRemovedSecondPath

theorem top_removed_second_path (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (a : ℝ) (ha : 0<a)
    (hp : ProfileConditions b f γ 3) (hp' : ProfileConditions b g η 3) :
    contourG f γ (withoutTop b 2) a 2 = contourG g η (withoutTop b 2) a 2 := by
  have hbase : withoutTop b 2 0 a = b 0 a := by simp [withoutTop]
  rw [walks_second_contour_reduction b f γ hp a ha,
    walks_second_contour_reduction b g η hp' a ha,
    second_jet_path_independent b (withoutTop b 2) f g γ η a ha hp hp' hbase 0 (by omega),
    first_jet_path_independent b f g γ η a ha hp hp' 1 (by omega),
    walks_frozen_canonical b f γ hp a ha 2 (by omega),
    walks_frozen_canonical b g η hp' a ha 2 (by omega)]

end UniformLanczos.M12TopRemovedSecondPath
#print axioms UniformLanczos.M12TopRemovedSecondPath.top_removed_second_path
