import Mathlib
import tighter.exact_lighttail_conditional
import tighter.stretch_discharge

/-!
# Uniform-in-`m` light-tail statement for A08's `KSLightTailUniform` (worker A11)

`ksLightTailUniform_of_fixedPair`: A08's `Stretch.KSLightTailUniform K γ C0` (for every sequence
`m ≤ 3d²/10`, with `K, γ` independent of `m`) follows from `Stretch.KSUpperUniform Cu` and the
uniform fixed-pair hypothesis `KSFixedPairUniform Cu K γ τ` (KS (61)).
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

theorem ksLightTailUniform_of_fixedPair {Cu K γ τ : ℝ} (hCu : 0 < Cu) (hγ : 0 < γ) (hτ : 0 < τ)
    (hup : Stretch.KSUpperUniform Cu) (hfp : KSFixedPairUniform Cu K γ τ) {C0 : ℝ}
    (hC0 : 0 < C0) : Stretch.KSLightTailUniform K γ C0 :=
  lightTailUniform_of_fixedPair hCu hγ hτ hup hfp hC0

end EllipsoidFitting.TighterWindow
