import Mathlib
import Ellipsoid.Library.tighter.exact_lighttail_conditional
import Ellipsoid.Library.tighter.stretch_discharge

/-! # Uniform-in-`m` light-tail statement for A08's `KSLightTailUniform` (worker A11) -/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

theorem ksLightTailUniform_of_fixedPair {Cu K γ τ : ℝ} (hCu : 0 < Cu) (hγ : 0 < γ) (hτ : 0 < τ)
    (hup : Stretch.KSUpperUniform Cu) (hfp : KSFixedPairUniform Cu K γ τ) {C0 : ℝ}
    (hC0 : 0 < C0) : Stretch.KSLightTailUniform K γ C0 :=
  lightTailUniform_of_fixedPair hCu hγ hτ hup hfp hC0

end EllipsoidFitting.TighterWindow
