import roadmap.ellipsoid_clt_offset_smoothing

/-!
# Smooth scalar tests of finite measurement vectors

The interpolation argument needs three derivatives evaluated along scalar
paths. Only the sum of the absolute values of the third partial derivatives
enters the quantitative estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace EllipsoidFitting.CriticalCLT.Offset

structure Derivatives {I : Type*} [Fintype I] (F : (I → ℝ) → ℝ) (C : ℝ) (H : Prop) where
  D1 : (I → ℝ) → I → ℝ
  D2 : (I → ℝ) → I → I → ℝ
  D3 : (I → ℝ) → I → I → I → ℝ
  cont : Continuous F
  cont1 : ∀ i, Continuous (fun x => D1 x i)
  cont2 : ∀ i j, Continuous (fun x => D2 x i j)
  cont3 : ∀ i j k, Continuous (fun x => D3 x i j k)
  bounded : H
  bound1 : ∀ x i, |D1 x i| ≤ C
  bound2 : ∀ x i j, |D2 x i j| ≤ C
  bound3 : ∀ x, ∑ i, ∑ j, ∑ k, |D3 x i j k| ≤ C
  nonneg : 0 ≤ C
  chain : ∀ {v : ℝ → I → ℝ} {w : I → ℝ} {t : ℝ},
    (∀ i, HasDerivAt (fun u => v u i) (w i) t) →
    HasDerivAt (fun u => F (v u)) (∑ i, D1 (v t) i * w i) t
  chain1 : ∀ i, ∀ {v : ℝ → I → ℝ} {w : I → ℝ} {t : ℝ},
    (∀ j, HasDerivAt (fun u => v u j) (w j) t) →
    HasDerivAt (fun u => D1 (v u) i) (∑ j, D2 (v t) i j * w j) t
  chain2 : ∀ i j, ∀ {v : ℝ → I → ℝ} {w : I → ℝ} {t : ℝ},
    (∀ k, HasDerivAt (fun u => v u k) (w k) t) →
    HasDerivAt (fun u => D2 (v u) i j) (∑ k, D3 (v t) i j k * w k) t

variable {I : Type*} [Fintype I] {F : (I → ℝ) → ℝ} {C : ℝ} {H : Prop}

/-- Total absolute mass of third partial derivatives. -/
def Derivatives.mass (J : Derivatives F C H) (x : I → ℝ) :=
  ∑ i, ∑ j, ∑ k, |J.D3 x i j k|

abbrev Jets (F : (I → ℝ) → ℝ) (C : ℝ) :=
  Derivatives F C (∃ L : ℝ, ∀ x, |F x| ≤ L)

end EllipsoidFitting.CriticalCLT.Offset
