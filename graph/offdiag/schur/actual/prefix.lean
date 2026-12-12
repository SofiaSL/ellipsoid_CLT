import graph.offdiag.schur.nonroot_sample_response_opening
import Mathlib.Algebra.BigOperators.Intervals
import graph.horizontal.mp_whole_terminal_bound

/-!
# Prefix

This module collects the following parts, each in its own section:

- `prefix_insertion_chart`
- `prefix_adjacent_inverse`
-/

/-! ## `prefix_insertion_chart` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening.PrefixInsertion
open GramRankOne ProperRecursion WrapTelescope VerticalRepeatedRowSplit
  SeedFirstWrapContractions FreshBoundaryPairContractions VerticalMPCollision
  HorizontalMPEvolution MPForcedRecurrence VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

/-- A literal original stem position s inside the actual prefix r < N. -/
abbrev InsertionIndex (N : ℕ) := Σr : Fin N,Fin r.val

/-- Original stem s and remaining raw response mode j, with their joint cap. -/
abbrev StemResponseIndex (N : ℕ) := Σs : Fin (N-1),Fin (N-(s.val+1))

/-- The actual prefix position is r=N-j-1. No independent rectangular
response cutoff is introduced, including at N=0 and N=1. -/
def insertionPositionEquiv (N : ℕ) : InsertionIndex N ≃ StemResponseIndex N where
  toFun X:=⟨⟨X.2.val,by have hr:=X.1.isLt;have hs:=X.2.isLt;omega⟩,
    ⟨N-(X.1.val+1),by
      change N-(X.1.val+1) < N-(X.2.val+1)
      have hr:=X.1.isLt
      have hs:=X.2.isLt
      omega⟩⟩
  invFun X:=⟨⟨N-(X.2.val+1),by
      have hs:=X.1.isLt
      have hj:=X.2.isLt
      omega⟩,
    ⟨X.1.val,by
      change X.1.val < N-(X.2.val+1)
      have hs:=X.1.isLt
      have hj:=X.2.isLt
      omega⟩⟩
  left_inv X:=by
    rcases X with ⟨r,s⟩
    apply Sigma.ext
    · apply Fin.ext
      dsimp only
      have hr:=r.isLt
      omega
    · apply (Fin.heq_ext_iff (by dsimp only;have hr:=r.isLt;omega)).mpr
      rfl
  right_inv X:=by
    rcases X with ⟨s,j⟩
    apply Sigma.ext
    · rfl
    · apply (Fin.heq_ext_iff rfl).mpr
      dsimp only
      have hs:=s.isLt
      have hj:=j.isLt
      omega

@[simp] theorem insertionPositionEquiv_stem (N : ℕ) (X : InsertionIndex N) :
    (insertionPositionEquiv N X).1.val=X.2.val := rfl

@[simp] theorem insertionPositionEquiv_response (N : ℕ) (X : InsertionIndex N) :
    (insertionPositionEquiv N X).2.val=N-(X.1.val+1) := rfl

theorem insertionPositionEquiv_joint_cap (N : ℕ) (X : InsertionIndex N) :
    (insertionPositionEquiv N X).1.val+(insertionPositionEquiv N X).2.val < N-1 := by
  have hr:=X.1.isLt
  have hs:=X.2.isLt
  change X.2.val+(N-(X.1.val+1)) < N-1
  omega

/-- The half-symmetrized ORIGINAL source is the initial matrix. The
alternation removes the prefix-dependent sign from every earlier stem. -/
theorem signed_actual_prefix_eq_initial_add_stems (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (r : ℕ) :
    (-1 : ℝ)^(r+1) • singleSourceAlternatingSourcePrefix τ v r=
      -symmetrizedFramedSource τ v+
        ∑s∈Finset.range r,(-1 : ℝ)^s • actualStemMatrix τ v s := by
  induction r with
  | zero=>
    simp only [singleSourceAlternatingSourcePrefix,alternatingSourcePrefix_zero,
      Nat.zero_add,pow_one,neg_one_smul,Finset.sum_range_zero,add_zero]
  | succ r ih=>
    have hrec : singleSourceAlternatingSourcePrefix τ v (r+1)=
        actualStemMatrix τ v r-singleSourceAlternatingSourcePrefix τ v r := rfl
    calc
      _=(-1 : ℝ)^(r+1) • singleSourceAlternatingSourcePrefix τ v r+
          (-1 : ℝ)^r • actualStemMatrix τ v r := by
        rw [hrec]
        simp only [pow_succ]
        module
      _=_ := by rw [ih,Finset.sum_range_succ];abel

/-- Constraint evaluation is applied to the SAME original matrices.
Neither an independent source nor a properness premise is substituted. -/
theorem signed_constraint_prefix_eq_initial_add_stems (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (r : ℕ) :
    (-1 : ℝ)^(r+1) • constraintMap v (singleSourceAlternatingSourcePrefix τ v r)=
      -constraintMap v (symmetrizedFramedSource τ v)+
        ∑s∈Finset.range r,(-1 : ℝ)^s • constraintMap v (actualStemMatrix τ v s) := by
  have h:=congrArg (constraintMap v) (signed_actual_prefix_eq_initial_add_stems τ v r)
  simpa only [map_smul,map_neg,map_add,map_sum] using h

private theorem actual_stem_response_triangle (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (N : ℕ) :
    (∑r∈Finset.range N,∑s∈Finset.range r,(-1 : ℝ)^s •
      ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
        constraintMap v (actualStemMatrix τ v s)))=
      ∑s∈Finset.range (N-1),∑j∈Finset.range (N-(s+1)),(-1 : ℝ)^s •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
          constraintMap v (actualStemMatrix τ v s)) := by
  let K : StemResponseIndex N  →  (Fin m  →  ℝ):=fun X=>
    (-1 : ℝ)^X.1.val •
      ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ X.2.val))*ᵥ
        constraintMap v (actualStemMatrix τ v X.1.val))
  have h :
      (∑r : Fin N,∑s : Fin r.val,(-1 : ℝ)^s.val •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r.val+1))))*ᵥ
          constraintMap v (actualStemMatrix τ v s.val)))=
        ∑s : Fin (N-1),∑j : Fin (N-(s.val+1)),(-1 : ℝ)^s.val •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j.val))*ᵥ
            constraintMap v (actualStemMatrix τ v s.val)) := by
    calc
      _=∑X : InsertionIndex N,K (insertionPositionEquiv N X) := by
        exact (Fintype.sum_sigma (fun X : InsertionIndex N=>
          K (insertionPositionEquiv N X))).symm
      _=∑X : StemResponseIndex N,K X := (insertionPositionEquiv N).sum_comp K
      _=_ := Fintype.sum_sigma K
  have hleft :
      (∑r : Fin N,∑s : Fin r.val,(-1 : ℝ)^s.val •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r.val+1))))*ᵥ
          constraintMap v (actualStemMatrix τ v s.val)))=
      ∑r∈Finset.range N,∑s∈Finset.range r,(-1 : ℝ)^s •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (actualStemMatrix τ v s)) := by
    calc
      _=∑r : Fin N,∑s∈Finset.range r.val,(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r.val+1))))*ᵥ
            constraintMap v (actualStemMatrix τ v s)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact Fin.sum_univ_eq_sum_range (fun s : ℕ=>(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r.val+1))))*ᵥ
            constraintMap v (actualStemMatrix τ v s))) r.val
      _=_ := Fin.sum_univ_eq_sum_range (fun r : ℕ=>
        ∑s∈Finset.range r,(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
            constraintMap v (actualStemMatrix τ v s))) N
  have hright :
      (∑s : Fin (N-1),∑j : Fin (N-(s.val+1)),(-1 : ℝ)^s.val •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j.val))*ᵥ
          constraintMap v (actualStemMatrix τ v s.val)))=
      ∑s∈Finset.range (N-1),∑j∈Finset.range (N-(s+1)),(-1 : ℝ)^s •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
          constraintMap v (actualStemMatrix τ v s)) := by
    calc
      _=∑s : Fin (N-1),∑j∈Finset.range (N-(s.val+1)),(-1 : ℝ)^s.val •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
            constraintMap v (actualStemMatrix τ v s.val)) := by
        apply Finset.sum_congr rfl
        intro s hs
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ=>(-1 : ℝ)^s.val •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
            constraintMap v (actualStemMatrix τ v s.val))) (N-(s.val+1))
      _=_ := Fin.sum_univ_eq_sum_range (fun s : ℕ=>
        ∑j∈Finset.range (N-(s+1)),(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
            constraintMap v (actualStemMatrix τ v s))) (N-1)
  exact hleft.symm.trans (h.trans hright)

/-- The complete actual prefix sample response after the position chart.
For each stem s the horizon is N-s-1, and its zero raw mode is retained. -/
noncomputable def jointPrefixSampleResponse (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (N : ℕ) : Fin m  →  ℝ :=
  -((∑j∈Finset.range N,aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
      constraintMap v (symmetrizedFramedSource τ v))+
    ∑s∈Finset.range (N-1),(-1 : ℝ)^s •
      ((∑j∈Finset.range (N-(s+1)),aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
        constraintMap v (actualStemMatrix τ v s))

/-- This is the literal finite prefix sum occurring in rawNonrootSampleResponse,
not an abstract forcing sequence or a proposed normal-family restriction. -/
theorem actual_prefix_sample_sum_eq_joint_response (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (N : ℕ) :
    (∑r∈Finset.range N,(-1 : ℝ)^(r+1) •
      ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
        constraintMap v (singleSourceAlternatingSourcePrefix τ v r)))=
      jointPrefixSampleResponse τ v γ N := by
  have hterm (r : ℕ) :
      (-1 : ℝ)^(r+1) •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (singleSourceAlternatingSourcePrefix τ v r))=
        -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (symmetrizedFramedSource τ v))+
        ∑s∈Finset.range r,(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
            constraintMap v (actualStemMatrix τ v s)) := by
    rw [←Matrix.mulVec_smul,signed_constraint_prefix_eq_initial_add_stems,
      Matrix.mulVec_add,Matrix.mulVec_neg,Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hreflect :
      (∑r∈Finset.range N,(aeval (offdiagGram v)
        (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (symmetrizedFramedSource τ v))=
      (∑j∈Finset.range N,aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
        constraintMap v (symmetrizedFramedSource τ v) := by
    rw [Matrix.sum_mulVec]
    calc
      _=∑r∈Finset.range N,(aeval (offdiagGram v)
          (rawMPPrimitivePolynomial γ (N-1-r)))*ᵥ
            constraintMap v (symmetrizedFramedSource τ v) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [show N-(r+1)=N-1-r by omega]
      _=_ := Finset.sum_range_reflect (fun j=>
        (aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
          constraintMap v (symmetrizedFramedSource τ v)) N
  have hsum :
      (∑r∈Finset.range N,(-1 : ℝ)^(r+1) •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (singleSourceAlternatingSourcePrefix τ v r)))=
      ∑r∈Finset.range N,(
        -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
          constraintMap v (symmetrizedFramedSource τ v))+
        ∑s∈Finset.range r,(-1 : ℝ)^s •
          ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (N-(r+1))))*ᵥ
            constraintMap v (actualStemMatrix τ v s))) := by
    exact Finset.sum_congr rfl (fun r _=>hterm r)
  rw [hsum]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hreflect,
    actual_stem_response_triangle]
  unfold jointPrefixSampleResponse
  apply congrArg (fun w : Fin m  →  ℝ=>
    -((∑j∈Finset.range N,aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))*ᵥ
      constraintMap v (symmetrizedFramedSource τ v))+w)
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.sum_mulVec,Finset.smul_sum]

/-- The actual output roots survive the sample chart through the genuine lift. -/
theorem singleSourceLiftedPrefixRawResponse_eq_joint_response (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (N : ℕ) :
    singleSourceLiftedPrefixRawResponse τ v γ N=
      offdiagLift v (jointPrefixSampleResponse τ v γ N) := by
  rw [singleSourceLiftedPrefixRawResponse_eq_sample,
    actual_prefix_sample_sum_eq_joint_response]

/-- The precise new R-ledger clause: only its original prefix is reindexed.
Occupied source rows, wrap, every deeper remainder and PI/boundary terms
remain those of the strict source opening. -/
theorem rawNonrootSampleResponse_eq_joint_prefix (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (L : ℕ) :
    rawNonrootSampleResponse τ v γ L=
      -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+2)))*ᵥ
          sourceOccupiedSampleWeight τ v)+jointPrefixSampleResponse τ v γ (L+2)+
        (aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+1)))*ᵥ
          sourceOccupiedSampleWeight τ.wrap v-
        ∑r∈Finset.range (L+1),(-1 : ℝ)^r •
          (rootPairCoefficient (FramedShape.stem r τ.wrap) d •
            ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L-r)))*ᵥ
              (constraintMap v ((FramedShape.stem r τ.wrap).toShape.matrix v)-
                sourceOccupiedSampleWeight (FramedShape.stem r τ.wrap) v))) := by
  unfold rawNonrootSampleResponse
  rw [actual_prefix_sample_sum_eq_joint_response]

theorem jointPrefixSampleResponse_zero (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) :
    jointPrefixSampleResponse τ v γ 0=0 := by
  simp only [jointPrefixSampleResponse,Finset.sum_range_zero,Nat.zero_sub,
    Matrix.zero_mulVec,neg_zero,add_zero]

/-- At horizon one the ONLY mode is the genuine Q0 acting on the initial
half-symmetrized source. It is not a negative-index inverse polynomial. -/
theorem jointPrefixSampleResponse_one (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) :
    jointPrefixSampleResponse τ v γ 1=
      -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ 0))*ᵥ
        constraintMap v (symmetrizedFramedSource τ v)) := by
  simp only [jointPrefixSampleResponse,Finset.sum_range_one,Nat.sub_self,
    Finset.sum_range_zero,add_zero]

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening.PrefixInsertion

end

/-! ## `prefix_adjacent_inverse` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening.PrefixInsertion
open GramRankOne ProperRecursion WrapTelescope VerticalRepeatedRowSplit
  SeedFirstWrapContractions FreshBoundaryPairContractions VerticalMPCollision
  HorizontalMPEvolution MPInverse VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening NonrootSourceSurrogate

variable {d m : ℕ}

/-- The complete cumulative response at its literal horizon. The empty,
Q0-only and two-mode prefixes are kept separately from the three-term case. -/
noncomputable def adjacentInversePrefix (γ : ℝ) : ℕ  →  ℝ[X]
  | 0=>0
  | 1=>(1/(1-γ)^2) • mpInversePolynomial γ 0
  | 2=>(1/(1-γ)^2) •
      (mpInversePolynomial γ 1-(2*γ) • mpInversePolynomial γ 0)
  | n+3=>(1/(1-γ)^2) •
      (mpInversePolynomial γ (n+2)-(2*γ) • mpInversePolynomial γ (n+1)+
        γ^2 • mpInversePolynomial γ n)

/-- This only packages strict81 cumulative identities; it never turns a
single raw primitive into an inverse polynomial. -/
theorem sum_rawPrimitive_eq_adjacentInversePrefix (γ : ℝ) (hγ : γ  ≠  1) (N : ℕ) :
    (∑j∈Finset.range N,rawMPPrimitivePolynomial γ j)=adjacentInversePrefix γ N := by
  rcases N with _|N
  · simp only [Finset.sum_range_zero,adjacentInversePrefix]
  rcases N with _|N
  · exact sum_rawMPPrimitivePolynomial_range_one γ
  rcases N with _|N
  · exact sum_rawMPPrimitivePolynomial_range_two γ
  exact sum_rawMPPrimitivePolynomial_padded_eq_adjacent_inverse γ hγ N

/-- The actual source/stem response after the insertion chart, with a
DIFFERENT true cumulative horizon at each original stem. -/
noncomputable def adjacentPrefixSampleResponse (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (N : ℕ) : Fin m  →  ℝ :=
  -((aeval (offdiagGram v) (adjacentInversePrefix γ N))*ᵥ
      constraintMap v (symmetrizedFramedSource τ v))+
    ∑s∈Finset.range (N-1),(-1 : ℝ)^s •
      ((aeval (offdiagGram v) (adjacentInversePrefix γ (N-(s+1))))*ᵥ
        constraintMap v (actualStemMatrix τ v s))

theorem jointPrefixSampleResponse_eq_adjacent (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) (N : ℕ) :
    jointPrefixSampleResponse τ v γ N=adjacentPrefixSampleResponse τ v γ N := by
  have heval (n : ℕ) :
      (∑j∈Finset.range n,aeval (offdiagGram v) (rawMPPrimitivePolynomial γ j))=
        aeval (offdiagGram v) (adjacentInversePrefix γ n) := by
    rw [←map_sum,sum_rawPrimitive_eq_adjacentInversePrefix γ hγ n]
  unfold jointPrefixSampleResponse adjacentPrefixSampleResponse
  simp_rw [heval]

theorem singleSourceLiftedPrefixRawResponse_eq_adjacent (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) (N : ℕ) :
    singleSourceLiftedPrefixRawResponse τ v γ N=
      offdiagLift v (adjacentPrefixSampleResponse τ v γ N) := by
  rw [singleSourceLiftedPrefixRawResponse_eq_joint_response,
    jointPrefixSampleResponse_eq_adjacent τ v γ hγ N]

/-- The cap-one term is the original Q0 boundary factor on the actual
half-symmetrized source. No negative-index convention is used. -/
theorem adjacentPrefixSampleResponse_one (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) :
    adjacentPrefixSampleResponse τ v γ 1=
      -((aeval (offdiagGram v) ((1/(1-γ)^2) • mpInversePolynomial γ 0))*ᵥ
        constraintMap v (symmetrizedFramedSource τ v)) := by
  simp only [adjacentPrefixSampleResponse,adjacentInversePrefix,Nat.sub_self,
    Finset.sum_range_zero,add_zero]

/-- The complete actual sample ledger. Only the strict prefix clause has
been rewritten; occupied original source rows, wrap and all remainder
orientations stay literal. In particular the last stem has horizon one. -/
noncomputable def adjacentNonrootSampleResponse (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (L : ℕ) : Fin m  →  ℝ :=
  -((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+2)))*ᵥ
      sourceOccupiedSampleWeight τ v)+adjacentPrefixSampleResponse τ v γ (L+2)+
    (aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+1)))*ᵥ
      sourceOccupiedSampleWeight τ.wrap v-
    ∑r∈Finset.range (L+1),(-1 : ℝ)^r •
      (rootPairCoefficient (FramedShape.stem r τ.wrap) d •
        ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L-r)))*ᵥ
          (constraintMap v ((FramedShape.stem r τ.wrap).toShape.matrix v)-
            sourceOccupiedSampleWeight (FramedShape.stem r τ.wrap) v)))

theorem rawNonrootSampleResponse_eq_adjacent (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) (L : ℕ) :
    rawNonrootSampleResponse τ v γ L=adjacentNonrootSampleResponse τ v γ L := by
  unfold adjacentNonrootSampleResponse
  rw [rawNonrootSampleResponse_eq_joint_prefix,
    jointPrefixSampleResponse_eq_adjacent τ v γ hγ (L+2)]

/-- This consumes the actual R ledger, with the true L+2 prefix cap.
The full boundary response is retained on the original output matrix. -/
theorem singleSourceNonrootPrimitiveResponse_eq_adjacent_opening (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) (L : ℕ) :
    singleSourceNonrootPrimitiveResponse τ v γ L=
      offdiagLift v (adjacentNonrootSampleResponse τ v γ L)+
        rawNonrootBoundaryResponse τ v γ L := by
  rw [singleSourceNonrootPrimitiveResponse_eq_source_opening,
    rawNonrootSampleResponse_eq_adjacent τ v γ hγ L]

/-- The actual comparison still has its diagonal and all PI scalars. This
is an exact rewritten ledger, not a normal cancellation or a rate estimate. -/
theorem nonroot_sub_polynomial_surrogate_eq_adjacent_opening (τ : FramedShape)
    (v : Fin m  →  Fin d  →  ℝ) (γ a : ℝ) (hγ : γ  ≠  1) (L : ℕ) (p : ℝ[X]) :
    let P:=aeval (offdiagGram v) p
    let u:=sourceCoordinates v P (τ.toShape.matrix v)
    let w:=P*ᵥ(traceFreeDiagonalCoordinates v*ᵥu)
    singleSourceNonrootPrimitiveResponse τ v γ L-
      sourceSurrogate v a P (τ.toShape.matrix v)=
      rawNonrootBoundaryResponse τ v γ L-Matrix.diagonal u+
        offdiagLift v (adjacentNonrootSampleResponse τ v γ L+w)-
      ((a*diagonalSchurSourcePolynomial v p none τ-
        sampleNormVector v ⬝ᵥ w)/(d : ℝ)) • projPerp v (1 : Mat d) := by
  dsimp only
  rw [nonroot_sub_polynomial_surrogate_eq_opening,
    rawNonrootSampleResponse_eq_adjacent τ v γ hγ L]

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSampleOpening.PrefixInsertion

end
