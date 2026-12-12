import graph.offdiag.gram.wick.label_count

/-! # Literal two-port coordinates of each Gram coordinate occurrence

Each physical coordinate has exactly one source-sample and one target-sample
Gaussian factor. Distinct coordinates on a Gram edge retain their original
factor colors; a sample-preserving target-side mate cannot change either.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

def gramFactorSlot {k : ℕ} (x : GramTraceFactor k) : GramWickSlot k := ⟨x,0⟩

def gramCoordinateLeftFactor {k : ℕ} (a : GramCoordinateOccurrence k) : GramTraceFactor k :=
  (a.1,a.2.castLE (by decide : 2≤4))

@[simp] theorem gramCoordinateLeftFactor_coordinate {k : ℕ} (a : GramCoordinateOccurrence k) :
    gramFactorCoordinate (gramCoordinateLeftFactor a)=a := by
  rcases a with ⟨b,u⟩
  fin_cases u <;> rfl

def gramCoordinateFlipFactor {k : ℕ} (x : GramTraceFactor k) : GramTraceFactor k :=
  (x.1,![2,3,0,1] x.2)

@[simp] theorem gramCoordinateFlipFactor_coordinate {k : ℕ} (x : GramTraceFactor k) :
    gramFactorCoordinate (gramCoordinateFlipFactor x)=gramFactorCoordinate x := by
  rcases x with ⟨b,u⟩
  fin_cases u <;> rfl

theorem gramCoordinateFlipFactor_sample_of_source {k : ℕ}
    (x : GramTraceFactor k) (hx : x.2.val<2) :
    gramFactorSample (gramCoordinateFlipFactor x)=nextIndex x.1 := by
  rcases x with ⟨b,u⟩
  fin_cases u <;> norm_num at hx <;> rfl

theorem gramFactorSample_of_source {k : ℕ} (x : GramTraceFactor k) (hx : x.2.val<2) :
    gramFactorSample x=x.1 := by
  simp only [gramFactorSample,ite_eq_left hx]

theorem gramFactorSample_of_target {k : ℕ} (x : GramTraceFactor k) (hx : ¬x.2.val<2) :
    gramFactorSample x=nextIndex x.1 := by
  simp only [gramFactorSample,ite_eq_right hx]

/-- Two target-side factors on the same original edge in one coordinate
class are the SAME original factor, by literal within-edge distinctness. -/
theorem gram_target_factors_eq {k : ℕ} (p : GramWickPattern k)
    (x y : GramTraceFactor k) (hx : ¬x.2.val<2) (hy : ¬y.2.val<2)
    (he : x.1=y.1)
    (hc : Quotient.mk p.coordinate (gramFactorCoordinate x)=
      Quotient.mk p.coordinate (gramFactorCoordinate y)) : x=y := by
  rcases x with ⟨b,u⟩
  rcases y with ⟨c,v⟩
  change b=c at he
  subst c
  fin_cases u <;> fin_cases v
  all_goals norm_num at hx
  all_goals norm_num at hy
  all_goals first
    | rfl
    | exact False.elim (p.coordinate_distinct b (Quotient.exact hc))
    | exact False.elim (p.coordinate_distinct b (p.coordinate.symm (Quotient.exact hc)))

end EllipsoidFitting.Graph.CompressedLiftGram
