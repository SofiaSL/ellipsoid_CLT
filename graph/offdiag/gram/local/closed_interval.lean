import graph.offdiag.gram.attachment.degree_budget
import graph.offdiag.gram.clean.block_restriction

/-! # Literal restriction of a genuinely closed original cyclic interval

The local word keeps its original four factor colors and pulls back the
actual sample and coordinate kernels. Its raw matching is the same original
mate on the literal interval image. Endpoint closure and mate closure are
explicit deterministic interfaces; the actual far-component application
discharges them from whole-block coverage. No local zero deficit or minimum
is supplied to this construction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

/-- A literal cyclic interval, before taking any quotient classes. -/
def gramLocalCyclicEdge {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) : Fin n ↪ Fin k where
  toFun i := gramChronologicalEdgeAt hk a i.val
  inj' := by
    intro i j h
    have hh := gramChronologicalEdgeAt_injective hk a
      (show gramChronologicalEdgeAt hk a (⟨i.val,by omega⟩ : Fin k).val=
        gramChronologicalEdgeAt hk a (⟨j.val,by omega⟩ : Fin k).val from h)
    exact Fin.ext (congrArg (fun q : Fin k => q.val) hh)

def gramLocalCyclicFactor {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramTraceFactor n) : GramTraceFactor k :=
  (gramLocalCyclicEdge hk a hn x.1,x.2)

def gramLocalCyclicSlot {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (x : GramWickSlot n) : GramWickSlot k :=
  ⟨gramLocalCyclicFactor hk a hn x.1,0⟩

theorem gramLocalCyclicFactor_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Injective (gramLocalCyclicFactor hk a hn) := by
  intro x y h
  exact Prod.ext ((gramLocalCyclicEdge hk a hn).injective
    (congrArg (fun z : GramTraceFactor k => z.1) h))
    (congrArg (fun z : GramTraceFactor k => z.2) h)

theorem gramLocalCyclicSlot_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Injective (gramLocalCyclicSlot hk a hn) := by
  intro x y h
  apply Sigma.ext (gramLocalCyclicFactor_injective hk a hn (congrArg Sigma.fst h))
  exact heq_of_eq (Subsingleton.elim _ _)

noncomputable def gramLocalCyclicEdges {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Finset (Fin k) :=
  Finset.univ.image (gramLocalCyclicEdge hk a hn)

theorem gramLocalCyclicSlot_range_iff {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (y : GramWickSlot k) :
    (∃ x : GramWickSlot n,gramLocalCyclicSlot hk a hn x=y) ↔
      y.1.1∈gramLocalCyclicEdges hk a hn := by
  constructor
  · rintro ⟨x,rfl⟩
    exact Finset.mem_image.mpr ⟨x.1.1,Finset.mem_univ _,rfl⟩
  · intro hy
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
    refine ⟨⟨(i,y.1.2),0⟩,?_⟩
    apply Sigma.ext
    · exact Prod.ext hi rfl
    · exact heq_of_eq (Subsingleton.elim _ _)

/-- The closure predicate refers to the actual original matching and its
literal interval image; it does not postulate an independent local pairing. -/
def GramLocalIntervalMateClosed {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : GramRawPairing k) : Prop :=
  ∀ x : GramWickSlot k,x.1.1∈gramLocalCyclicEdges hk a hn →
    (P.val x).1.1∈gramLocalCyclicEdges hk a hn

noncomputable def gramLocalClosedMate {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) (x : GramWickSlot n) :
    GramWickSlot n :=
  Classical.choose ((gramLocalCyclicSlot_range_iff hk a hn
    (P.val (gramLocalCyclicSlot hk a hn x))).mpr
      (hclosed _ ((gramLocalCyclicSlot_range_iff hk a hn _).mp ⟨x,rfl⟩)))

@[simp] theorem gramLocalClosedMate_original {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) (x : GramWickSlot n) :
    gramLocalCyclicSlot hk a hn (gramLocalClosedMate hk a hn P hclosed x)=
      P.val (gramLocalCyclicSlot hk a hn x) :=
  Classical.choose_spec ((gramLocalCyclicSlot_range_iff hk a hn
    (P.val (gramLocalCyclicSlot hk a hn x))).mpr
      (hclosed _ ((gramLocalCyclicSlot_range_iff hk a hn _).mp ⟨x,rfl⟩)))

theorem gramLocalClosedMate_involutive {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) :
    Function.Involutive (gramLocalClosedMate hk a hn P hclosed) := by
  intro x
  apply gramLocalCyclicSlot_injective hk a hn
  rw [gramLocalClosedMate_original,gramLocalClosedMate_original,P.property.1]

/-- Restrict the genuine original colored matching to the literal interval.
The coloring remains the ORIGINAL local factor, not just a quotient class. -/
noncomputable def gramLocalClosedRawPairing {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) : GramRawPairing n := by
  let f := gramLocalClosedMate hk a hn P hclosed
  have hf : Function.Involutive f := gramLocalClosedMate_involutive hk a hn P hclosed
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro x hcolor
  have h := congrArg (gramLocalCyclicFactor hk a hn) hcolor
  change (gramLocalCyclicSlot hk a hn (f x)).1=(gramLocalCyclicSlot hk a hn x).1 at h
  rw [gramLocalClosedMate_original] at h
  exact P.property.2 _ h

@[simp] theorem gramLocalClosedRawPairing_original {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) (x : GramWickSlot n) :
    gramLocalCyclicSlot hk a hn ((gramLocalClosedRawPairing hk a hn P hclosed).val x)=
      P.val (gramLocalCyclicSlot hk a hn x) :=
  gramLocalClosedMate_original hk a hn P hclosed x

/-- Pull back both actual kernels along the literal cyclic edge interval. -/
def gramLocalClosedPattern {k n : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : GramWickPattern n where
  sample := Setoid.comap (gramLocalCyclicEdge hk a hn) p.sample
  coordinate := Setoid.comap (fun x : GramCoordinateOccurrence n =>
    (gramLocalCyclicEdge hk a hn x.1,x.2)) p.coordinate
  coordinate_distinct e := p.coordinate_distinct (gramLocalCyclicEdge hk a hn e)

/-- Local cyclic successor agrees with the original next sample, using
only the genuine closing endpoint relation at the last local edge. -/
theorem gramLocalCyclicEdge_next_sample {k n : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a) (i : Fin n) :
    p.sample.r (nextIndex (gramLocalCyclicEdge hk a hn i))
      (gramLocalCyclicEdge hk a hn (nextIndex i)) := by
  change p.sample.r (nextIndex (gramChronologicalEdgeAt hk a i.val))
    (gramChronologicalEdgeAt hk a ((i.val+1)%n))
  rw [gramChronologicalEdgeAt_next]
  by_cases hi : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hi]
  · have hilast : i.val+1=n := by omega
    rw [hilast,Nat.mod_self,gramChronologicalEdgeAt_zero]
    exact hclose

theorem gramLocalCyclicFactor_sample {k n : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a) (x : GramTraceFactor n) :
    Quotient.mk p.sample (gramFactorSample (gramLocalCyclicFactor hk a hn x))=
      Quotient.mk p.sample (gramLocalCyclicEdge hk a hn (gramFactorSample x)) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · rfl
  · rfl
  · exact Quotient.sound (gramLocalCyclicEdge_next_sample p hk a hn hclose i)
  · exact Quotient.sound (gramLocalCyclicEdge_next_sample p hk a hn hclose i)

/-- The literal restricted raw mate preserves precisely the pulled-back
local kernels, including the closing sample at the end of the interval. -/
noncomputable def gramLocalClosedPairing {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    GramPatternPairing (gramLocalClosedPattern p hk a hn) := by
  let V := gramLocalClosedRawPairing hk a hn W.val hclosed
  refine ⟨V,?_⟩
  intro x
  have hmate := gramLocalClosedRawPairing_original hk a hn W.val hclosed x
  have hs := congrArg Prod.fst (W.property (gramLocalCyclicSlot hk a hn x))
  have hc := congrArg Prod.snd (W.property (gramLocalCyclicSlot hk a hn x))
  rw [←hmate] at hs hc
  apply Prod.ext
  · apply Quotient.sound
    change p.sample.r (gramLocalCyclicEdge hk a hn (gramFactorSample (V.val x).1))
      (gramLocalCyclicEdge hk a hn (gramFactorSample x.1))
    have hs' : Quotient.mk p.sample
        (gramFactorSample (gramLocalCyclicFactor hk a hn (V.val x).1))=
      Quotient.mk p.sample (gramFactorSample (gramLocalCyclicFactor hk a hn x.1)) := hs
    rw [gramLocalCyclicFactor_sample p hk a hn hclose,
      gramLocalCyclicFactor_sample p hk a hn hclose] at hs'
    exact Quotient.exact hs'
  · apply Quotient.sound
    change p.coordinate.r
      (gramLocalCyclicEdge hk a hn (gramFactorCoordinate (V.val x).1).1,
        (gramFactorCoordinate (V.val x).1).2)
      (gramLocalCyclicEdge hk a hn (gramFactorCoordinate x.1).1,
        (gramFactorCoordinate x.1).2)
    exact Quotient.exact hc

end EllipsoidFitting.Graph.CompressedLiftGram
