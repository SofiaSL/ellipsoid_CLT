import Ellipsoid.CLT.offset_smoothing

/-! # Smooth scalar tests of finite measurement vectors -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace EllipsoidFitting.CriticalCLT.Offset

/-- A test together with its first three derivatives and their chain rules. -/
structure SoftTest (J : Type*) [Fintype J] where
  F : (J → ℝ) → ℝ
  d1 : (J → ℝ) → J → ℝ
  d2 : (J → ℝ) → J → J → ℝ
  d3 : (J → ℝ) → J → J → J → ℝ
  cont : Continuous F
  cont1 : ∀ i, Continuous (fun x => d1 x i)
  cont2 : ∀ i j, Continuous (fun x => d2 x i j)
  cont3 : ∀ i j k, Continuous (fun x => d3 x i j k)
  chain : ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ i, HasDerivAt (fun u => v u i) (w i) t) →
    HasDerivAt (fun u => F (v u)) (∑ i, d1 (v t) i * w i) t
  chain1 : ∀ i, ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ j, HasDerivAt (fun u => v u j) (w j) t) →
    HasDerivAt (fun u => d1 (v u) i) (∑ j, d2 (v t) i j * w j) t
  chain2 : ∀ i j, ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ k, HasDerivAt (fun u => v u k) (w k) t) →
    HasDerivAt (fun u => d2 (v u) i j) (∑ k, d3 (v t) i j k * w k) t

variable {J : Type*} [Fintype J]

def SoftTest.m1 (S : SoftTest J) (x : J → ℝ) := ∑ i, |S.d1 x i|
def SoftTest.m2 (S : SoftTest J) (x : J → ℝ) := ∑ i, ∑ j, |S.d2 x i j|
def SoftTest.m3 (S : SoftTest J) (x : J → ℝ) := ∑ i, ∑ j, ∑ k, |S.d3 x i j k|

theorem SoftTest.m1_nonneg (S : SoftTest J) (x : J → ℝ) : 0 ≤ S.m1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem SoftTest.m2_nonneg (S : SoftTest J) (x : J → ℝ) : 0 ≤ S.m2 x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A smooth test with uniform bounds suitable for Gaussian integration by parts. -/
structure Derivatives (I : Type*) [Fintype I] (C : ℝ) extends SoftTest I where
  bound1 : ∀ x i, |d1 x i| ≤ C
  bound2 : ∀ x i j, |d2 x i j| ≤ C
  bound3 : ∀ x, toSoftTest.m3 x ≤ C
  nonneg : 0 ≤ C

def SoftTest.withBounds (U : SoftTest J) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, U.m1 x ≤ C ∧ U.m2 x ≤ C ∧ U.m3 x ≤ C) : Derivatives J C := by
  refine ⟨U,?_,?_,fun x => (h x).2.2,hC⟩
  · intro x i
    exact (Finset.single_le_sum (f := fun j => |U.d1 x j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (h x).1
  · intro x i j
    exact (Finset.single_le_sum (f := fun k => |U.d2 x i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun k => ∑ l, |U.d2 x k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (h x).2.1)

end EllipsoidFitting.CriticalCLT.Offset
