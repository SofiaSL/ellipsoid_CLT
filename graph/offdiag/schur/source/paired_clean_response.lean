import graph.offdiag.schur.source.paired_root
import graph.offdiag.schur.source.clean_response_boxes
import graph.offdiag.schur.source.exceptional_rows_bound
import graph.offdiag.schur.source.clean

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {J : Type} [Fintype J] {N d m : ℕ}

noncomputable local instance pairedCleanCopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
variable (τ : Copy J  →  FramedShape)
local notation "s0" => (fun _ : Copy J=>(0 : Fin 2))

/-- This is the already computed ORIGINAL source record surplus, at the
number of ENERGY BLOCKS. No new horizon or cutoff is invented. -/
theorem pairedRootOwnSurplus_eq_recordSurplus (l : Copy J  →  ℕ)
    (P : RawPairing τ l s0) :
    DimensionMass.pairedRootOwnSurplus τ l P=
      SourceRecord.recordSurplus τ l P (Fintype.card J) := rfl

noncomputable def pairedRetainedValue (v : SourceClean.RetainedValue τ d m) : ℝ :=
  ∏b : J,traceFreeDiagonalWeight (v.2.2 (b,0)) (v.2.2 (b,1))

/-- Pointwise, on the SAME actual upper/lower numerical labels. -/
theorem unit_pairedRootCoefficient (hshape : ∀i,ProperHorizontalShape (τ i))
    (X : SourceClean.State τ s0 N) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (Y : SourceClean.Numeric τ s0 (unitWritten X i π) d m) :
    pairedRootCoefficient τ X.length (SourceClean.actualRaw τ s0 X)
      (SourceClean.unit_numericProductEquiv τ s0 hshape X i π Y).1=
      pairedRootCoefficient τ (unitWritten X i π).length
        (SourceClean.actualRaw τ s0 (unitWritten X i π)) Y := by
  change pairedRetainedValue τ (SourceClean.value τ s0 X
    (SourceClean.unit_numericProductEquiv τ s0 hshape X i π Y).1)=
      pairedRetainedValue τ (SourceClean.value τ s0 (unitWritten X i π) Y)
  exact congrArg (pairedRetainedValue τ) (SourceClean.unit_retained_values τ s0 hshape X i π Y)

theorem cleanStream_pairedRootCoefficient (hshape : ∀i,ProperHorizontalShape (τ i))
    (X : SourceClean.State τ s0 N) (Y : SourceClean.Numeric τ s0 X d m) :
    pairedRootCoefficient τ (cleanStreamEquiv X).1.val.length
      (SourceClean.actualRaw τ s0 (cleanStreamEquiv X).1.val)
      (SourceClean.cleanStream_numericProductEquiv τ s0 hshape X Y).1=
      pairedRootCoefficient τ X.length (SourceClean.actualRaw τ s0 X) Y := by
  change pairedRetainedValue τ (SourceClean.value τ s0 (cleanStreamEquiv X).1.val
    (SourceClean.cleanStream_numericProductEquiv τ s0 hshape X Y).1)=
      pairedRetainedValue τ (SourceClean.value τ s0 X Y)
  exact congrArg (pairedRetainedValue τ) (SourceClean.cleanStream_retained_values τ s0 hshape X Y)

/-- Actual reduced source palette, with all root queries contracted into
one projector per energy block BEFORE any expectation or absolute value. -/
noncomputable def pairedSignedMass (X : SourceClean.State τ s0 N) : ℝ :=
  if SourceClean.Reduced τ s0 X then
    pairedRootMass τ X.length (SourceClean.actualRaw τ s0 X) d m else 0

def blockQueryKind (a : J  →  Fin d) : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d :=
  fun i=>some (a i.1)

/-- Exact finite query contraction inside the true reduced numerical
palette. Queries differ across energy blocks and are shared only within
their own pair of original source copies. -/
theorem pairedSignedMass_eq_sum_queries (hd : d  ≠  0)
    (X : SourceClean.State τ s0 N) :
    pairedSignedMass (d:=d) (m:=m) τ X=
      ∑a : J  →  Fin d,SourceClean.signedMass (m:=m) τ s0 X (blockQueryKind a) := by
  by_cases hr : SourceClean.Reduced τ s0 X
  · unfold pairedSignedMass pairedRootMass SourceClean.signedMass
      SourceClean.reducedLabelSum SourceClean.rootWeight
    simp only [hr,ite_true,blockQueryKind,schurSourceProjectedRootWeight,ite_true]
    rw [←Finset.sum_mul,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro Y hY
    exact (sum_output_queries hd
      (fun i=>Y.circle (Quotient.mk _ (.inr (.inr i))))).symm
  · simp only [pairedSignedMass,hr,ite_false,SourceClean.signedMass,
      SourceClean.reducedLabelSum,Finset.sum_const_zero,zero_mul]

theorem unit_pairedSignedMass (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (X : SourceClean.State τ s0 N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    pairedSignedMass (d:=d) (m:=m) τ (unitWritten X i π)=
      pairedSignedMass (d:=d) (m:=m) τ X*SourceClean.orientedUnitMass d m := by
  rw [pairedSignedMass_eq_sum_queries τ hd,pairedSignedMass_eq_sum_queries τ hd]
  simp_rw [SourceClean.unit_signedMass τ s0 hshape]
  exact (Finset.sum_mul ..).symm

theorem cleanStream_pairedSignedMass (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (X : SourceClean.State τ s0 N) :
    pairedSignedMass (d:=d) (m:=m) τ X=
      (SourceClean.orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length)*
        pairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv X).1.val := by
  rw [pairedSignedMass_eq_sum_queries τ hd,pairedSignedMass_eq_sum_queries τ hd]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact SourceClean.cleanStream_signedMass (m:=m) τ s0 hshape X (blockQueryKind a)

noncomputable local instance pairedClean80ProfileFintype (l : Copy J  →  ℕ) :
    Fintype {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance pairedClean80TerminalFintype (N M : ℕ) :
    Fintype (SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M) := Fintype.ofFinite _

noncomputable local instance pairedClean80SkeletonFintype (l : Copy J  →  ℕ) :
    Fintype {z : MarkedGapSkeleton (MultiWalkChart.sourceDegree τ s0)
      (MultiWalkChart.sourceAttachment τ) N //markedGapSkeletonProfile z=l} := Fintype.ofFinite _

theorem source_stream_pairedSignedMass_eq_oriented_skeleton (l : Copy J  →  ℕ) :
    (∑c : {c : SourceClean.StreamCode τ s0 N // cleanStreamProfile c=l},
      (SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
        pairedSignedMass (d:=d) (m:=m) τ c.val.1.val)=
      ∑T : UnmarkedOrientation.ProfileZeroSkeleton (MultiWalkChart.sourceDegree τ s0)
        (MultiWalkChart.sourceAttachment τ) N l,
        pairedSignedMass (d:=d) (m:=m) τ T.val.val.1.val*
          (2*SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount T.val.val := by
  have h := UnmarkedOrientation.sum_profile_terminal_weight
    (r:=MultiWalkChart.sourceDegree τ s0) (α:=MultiWalkChart.sourceAttachment τ) (N:=N) l
    (fun T=>pairedSignedMass (d:=d) (m:=m) τ T.val) (SourceClean.orientedUnitMass d m)
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro c hc
  ring

/-- Fixed-N COMPLETE ordinary source response family. The whole signed
paired palette is multiplied by the same genuine ordinary terminal box.
There is no held ROOT shift, per-label abs, extra query factor, or N factor. -/
theorem sum_sourceProfiles_pairedResponses_eq_terminal_boxes (hd : d  ≠  0)
    (M : ℕ) (p : Copy J  →  Polynomial ℝ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∑l : Copy J  →  Fin (M+1),
      SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)*
        ∑c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=fun i=>(l i).val},
          (SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
            pairedSignedMass (d:=d) (m:=m) τ c.val.1.val)=
      ∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M,
        pairedSignedMass (d:=d) (m:=m) τ T.val.val*
          SourceClean.ResponseBoxes.terminalSourceResponseBox
            (d:=d) (m:=m) τ s0 T.val p M (2*SourceClean.orientedUnitMass d m) := by
  have hEach (a : J  →  Fin d) :=
    SourceClean.ResponseBoxes.sum_sourceProfiles_responses_eq_terminal_boxes
      (d:=d) (m:=m) (N:=N) τ s0 M p hp (blockQueryKind a)
  calc
    _=∑a : J  →  Fin d,∑l : Copy J  →  Fin (M+1),
        SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)*
          ∑c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=fun i=>(l i).val},
            (SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
              SourceClean.signedMass (m:=m) τ s0 c.val.1.val (blockQueryKind a) := by
      simp_rw [pairedSignedMass_eq_sum_queries τ hd,Finset.mul_sum]
      calc
        _=∑l : Copy J  →  Fin (M+1),∑a : J  →  Fin d,
            ∑c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=fun i=>(l i).val},
              SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)*
                ((SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
                  SourceClean.signedMass (m:=m) τ s0 c.val.1.val (blockQueryKind a)) := by
          apply Finset.sum_congr rfl
          intro l hl
          exact Finset.sum_comm
        _=_ := Finset.sum_comm
    _=∑a : J  →  Fin d,∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M,
        SourceClean.signedMass (m:=m) τ s0 T.val.val (blockQueryKind a)*
          SourceClean.ResponseBoxes.terminalSourceResponseBox
            (d:=d) (m:=m) τ s0 T.val p M (2*SourceClean.orientedUnitMass d m) :=
      Finset.sum_congr rfl (fun a ha=>hEach a)
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [pairedSignedMass_eq_sum_queries τ hd,Finset.sum_mul]

/-- The physical W is the exact all-orientation weight, not a response
oracle or a change to the original source/kernel polynomial. -/
theorem sum_sourceProfiles_pairedResponses_eq_physical_terminal_boxes (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (M : ℕ) (p : Copy J  →  Polynomial ℝ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∑l : Copy J  →  Fin (M+1),
      SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)*
        ∑c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=fun i=>(l i).val},
          (SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
            pairedSignedMass (d:=d) (m:=m) τ c.val.1.val)=
      ∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M,
        pairedSignedMass (d:=d) (m:=m) τ T.val.val*
          SourceClean.ResponseBoxes.terminalSourceResponseBox
            (d:=d) (m:=m) τ s0 T.val p M (gramFiniteFeatureScale d*γ) := by
  have h := sum_sourceProfiles_pairedResponses_eq_terminal_boxes (m:=m) (N:=N) τ hd.ne' M p hp
  simpa only [SourceClean.source_two_orientedUnitMass_eq_physical hd hcal] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse

namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse.TerminalAlgebra
open InitialWrapHermite HorizontalSpaceSupport MPInverse MultiWalkSource SchurSourcePhysical
open MultiWalkSource.RawCleanUnitState SchurSourcePhysical.SourceClean
open SchurSourcePhysical.SourceClean.ResponseBoxes
variable {I : Type} [Fintype I] {N d m : ℕ}
variable (τ : I  →  FramedShape) (s : I  →  Fin 2)
local notation "r" => MultiWalkChart.sourceDegree τ s
local notation "a" => MultiWalkChart.sourceAttachment τ
noncomputable local instance pairedAlgebra80ProfileFintype (l : I  →  ℕ) :
    Fintype {c : StreamCode τ s N //cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance pairedAlgebra80SkeletonFintype (l : I  →  ℕ) :
    Fintype {z : MarkedGapSkeleton r a N //markedGapSkeletonProfile z=l} := Fintype.ofFinite _
noncomputable local instance pairedAlgebra80BoundedSkeletonFintype (N M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r a N M) := Fintype.ofFinite _
noncomputable local instance pairedAlgebra80BoundedFintype (N M : ℕ) :
    Fintype (BoundedSourceTerminal τ s N M) := Fintype.ofFinite _

private def zeroProfileSigmaRegroup (M : ℕ) :
    (Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) ≃
      {z : (Σl : I  →  Fin (M+1),
        {z : MarkedGapSkeleton r a N //markedGapSkeletonProfile z=fun b=>(l b).val}) //
          markedSkeletonHitProfile z.2.val=0} where
  toFun z := ⟨⟨z.1,z.2.val⟩,z.2.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def zeroProfileBoxEquiv (M : ℕ) :
    (Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) ≃
      BoundedSourceZeroSkeleton τ s N M :=
  (zeroProfileSigmaRegroup τ s M).trans
    ((markedGapSkeletonProfileBoxEquiv («r»:=r) (α:=a) (N:=N) M).subtypeEquiv
      (fun z=>by rcases z with ⟨l,z⟩;rw [markedGapSkeletonProfileBoxEquiv_val]))

private theorem zeroProfileBoxEquiv_val (M : ℕ)
    (z : Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) :
    (zeroProfileBoxEquiv τ s M z).val.val=z.2.val.val := rfl

private theorem sum_sourceProfiles_eq_boundedZeroSkeleton (M : ℕ) (F : (I  →  ℕ)  →  ℝ)
    (B : MarkedGapTerminal r a N  →  ℝ) :
    (∑l : I  →  Fin (M+1),F (fun b=>(l b).val)*
      (∑c : {c : StreamCode τ s N //cleanStreamProfile c=fun b=>(l b).val},
        (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
          B c.val.1))=
      ∑z : BoundedSourceZeroSkeleton τ s N M,
        B z.val.val.1*
          (2*orientedUnitMass d m)^markedSkeletonFreshCount z.val.val*
            F (markedGapSkeletonProfile z.val.val) := by
  have hOriented (l : I  →  Fin (M+1)) :
      (∑c : {c : StreamCode τ s N //cleanStreamProfile c=fun b=>(l b).val},
        (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*B c.val.1)=
        ∑T : UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val),
          B T.val.val.1*(2*orientedUnitMass d m)^markedSkeletonFreshCount T.val.val := by
    have h := UnmarkedOrientation.sum_profile_terminal_weight («r»:=r) (α:=a) (N:=N)
      (fun b=>(l b).val) B (orientedUnitMass d m)
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro c hc
    ring
  simp_rw [hOriented,Finset.mul_sum]
  calc
    _=∑z : (Σl : I  →  Fin (M+1),
        UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)),
      B z.2.val.val.1*
        (2*orientedUnitMass d m)^markedSkeletonFreshCount z.2.val.val*
          F (markedGapSkeletonProfile z.2.val.val) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      rw [z.val.property]
      ring
    _=_ := by
      have he := (zeroProfileBoxEquiv τ s (N:=N) M).sum_comp
        (fun z=>B z.val.val.1*
          (2*orientedUnitMass d m)^markedSkeletonFreshCount z.val.val*
            F (markedGapSkeletonProfile z.val.val))
      simpa only [zeroProfileBoxEquiv_val] using he

private noncomputable def boundedZeroTerminalEquiv (M : ℕ) :
    BoundedSourceZeroSkeleton τ s N M ≃
      ΣT : BoundedSourceTerminal τ s N M,BoundedTerminalHitSkeleton T.val 0 M where
  toFun z := ⟨⟨z.val.val.1,fun b=>
    (markedSkeleton_terminal_length_le_profile z.val.val b).trans (z.val.property b)⟩,
      ⟨z.val,⟨rfl,z.property⟩⟩⟩
  invFun z := ⟨z.2.val,z.2.property.2⟩
  left_inv z := by apply Subtype.ext;rfl
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,⟨⟨⟨U,g⟩,hM⟩,hterm,hhit⟩⟩
    change U=T at hterm
    subst U
    rfl

private noncomputable def terminalSourceGapBox (T : MarkedGapTerminal r a N)
    (p : I  →  Polynomial ℝ) (M : ℕ) (W : ℝ) : ℝ :=
  ∑f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1),
    W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z=>(f z).val))

private def zeroGapFunctionsEquiv (Y : Type) :
    (Fin N  →  Y) ≃ (MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Y) where
  toFun f z := f z.1
  invFun f i := f ⟨i,0⟩
  left_inv _ := rfl
  right_inv f := by
    funext z
    rcases z with ⟨i,k⟩
    have hk : k=0 := by
      apply Fin.ext
      change k.val=0
      have hi := k.isLt
      change k.val < 1 at hi
      omega
    subst k
    rfl

private theorem sum_zeroGap_fst (f : Fin N  →  ℕ) :
    (∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),f z.1)=∑i : Fin N,f i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _k : Fin 1, f i)=f i
  exact Fin.sum_univ_one _

private theorem sum_eq_instance_transport {X : Type} {FX GX : Fintype X}
    (f : X → ℕ) (C : ℕ) (h : (∑ x ∈ @Finset.univ X FX, f x)=C) :
    (∑ x ∈ @Finset.univ X GX, f x)=C := by
  have hx : FX=GX := Subsingleton.elim _ _
  cases hx
  exact h

private theorem zeroGap_sourceFullLengthProfile (T : MarkedGapTerminal r a N)
    (f : Fin N  →  ℕ) :
    gapLengthProfile T 0 (fun z=>f z.1)=sourceFullLengthProfile τ s T f := by
  have hb : markedHitCopyBase T (0 : Fin N  →  ℕ)=T.val.length := by
    funext b
    rw [markedHitCopyBase_eq_full_sum]
    simp
  funext b
  unfold gapLengthProfile
  rw [hb,FiniteUniformAverage.incidentMode_eq_full_sum (markedGapSource T 0) (markedGapTarget T 0)
    T.val.length b (fun z : MarkedGapCoordinate (0 : Fin N → ℕ) => f z.1)]
  unfold sourceFullLengthProfile
  congr 1
  simp only [FiniteUniformAverage.incidentMultiplicity,markedGapSource,markedGapTarget]
  apply sum_eq_instance_transport
  exact sum_zeroGap_fst
    (fun i=>((if T.val.source i=b then 1 else 0)+(if T.val.target i=b then 1 else 0))*f i)

private theorem terminalSourceGapBox_eq_responseBox (T : MarkedGapTerminal r a N)
    (p : I  →  Polynomial ℝ) (M : ℕ) (W : ℝ) :
    terminalSourceGapBox (d:=d) (m:=m) τ s T p M W=terminalSourceResponseBox (d:=d) (m:=m) τ s T p M W := by
  let E := zeroGapFunctionsEquiv (N:=N) (Fin (M+1))
  have he := E.sum_comp (fun f=>
    W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z=>(f z).val)))
  unfold terminalSourceGapBox terminalSourceResponseBox
  apply he.symm.trans
  apply Finset.sum_congr rfl
  intro f _
  change W^(∑ z : MarkedGapCoordinate (0 : Fin N → ℕ), (f z.1).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z => (f z.1).val))=
    W^(∑ i : Fin N, (f i).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (sourceFullLengthProfile τ s T (fun i => (f i).val))
  rw [sum_zeroGap_fst (fun i : Fin N => (f i).val),
    zeroGap_sourceFullLengthProfile τ s T (fun i => (f i).val)]

private theorem sum_terminalZeroSkeleton_sourceResponses_eq_fullBox
    (T : MarkedGapTerminal r a N) (p : I  →  Polynomial ℝ)
    (M : ℕ) (hp : ∀b,(p b).natDegree   ≤   M) (W : ℝ)
    (B : MarkedGapTerminal r a N  →  ℝ) :
    (∑z : BoundedTerminalHitSkeleton T 0 M,
      B z.val.val.1*
        W^markedSkeletonFreshCount z.val.val*
          ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.val.val))=
      B T*terminalSourceResponseBox (d:=d) (m:=m) τ s T p M W := by
  have hb :
      (∑z : BoundedTerminalHitSkeleton T 0 M,
        B z.val.val.1*
          W^markedSkeletonFreshCount z.val.val*
            ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.val.val))=
      B T*
        ∑f : ProfileBoundedFinGapTuple T 0 M,
          W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f.val z).val)*
            ordinarySourceResponseProduct (d:=d) (m:=m) p
              (gapLengthProfile T 0 (fun z=>(f.val z).val)) := by
    rw [Finset.mul_sum]
    calc
      _=∑f : ProfileBoundedFinGapTuple T 0 M,
        B ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val.1*
          W^markedSkeletonFreshCount ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val*
            ordinarySourceResponseProduct (d:=d) (m:=m) p
              (markedGapSkeletonProfile ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val) :=
        ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm.sum_comp _).symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton,
          gapLengthSkeleton_freshCount,gapLengthSkeleton_profile_fun,gapLengthSkeleton_terminal]
        ring
  rw [hb,←terminalSourceGapBox_eq_responseBox]
  congr 1
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1)=>
      ∀b,gapLengthProfile T 0 (fun z=>(f z).val) b   ≤   M)
    (fun f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1)=>
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
        ordinarySourceResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z=>(f z).val)))
  have hz : (∑f : {f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1) //
      ¬∀b,gapLengthProfile T 0 (fun z=>(f z).val) b   ≤   M},
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f.val z).val)*
        ordinarySourceResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z=>(f.val z).val)))=0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [ordinarySourceResponseProduct_zero p M hp _ f.property,mul_zero]
  rw [hz,add_zero] at hs
  exact hs

private theorem sum_sourceProfiles_responses_eq_terminal_boxes
    (M : ℕ) (p : I  →  Polynomial ℝ) (hp : ∀b,(p b).natDegree   ≤   M)
    (B : MarkedGapTerminal r a N  →  ℝ) :
    (∑l : I  →  Fin (M+1),ordinarySourceResponseProduct (d:=d) (m:=m) p (fun b=>(l b).val)*
      (∑c : {c : StreamCode τ s N //cleanStreamProfile c=fun b=>(l b).val},
        (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
          B c.val.1))=
      ∑T : BoundedSourceTerminal τ s N M,B T.val*
        terminalSourceResponseBox (d:=d) (m:=m) τ s T.val p M (2*orientedUnitMass d m) := by
  rw [sum_sourceProfiles_eq_boundedZeroSkeleton]
  calc
    _=∑z : (ΣT : BoundedSourceTerminal τ s N M,BoundedTerminalHitSkeleton T.val 0 M),
      B z.2.val.val.1*
        (2*orientedUnitMass d m)^markedSkeletonFreshCount z.2.val.val*
          ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.2.val.val) :=
      ((boundedZeroTerminalEquiv τ s (N:=N) M).symm.sum_comp _).symm
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro T _
      exact sum_terminalZeroSkeleton_sourceResponses_eq_fullBox (d:=d) (m:=m) τ s T.val p M hp _ B

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse.TerminalAlgebra

namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {J : Type} [Fintype J] {N d m : ℕ}

noncomputable local instance pairedBlockCopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
variable (τ : Copy J  →  FramedShape)
local notation "s0" => (fun _ : Copy J=>(0 : Fin 2))

/-- The SAME original BLOCK survivor, kept inside the signed palette. -/
noncomputable def blockPairedSignedMass (X : SourceClean.State τ s0 N) : ℝ :=
  if Wick.isolatedCopies (Components.slotBlock τ X.length) (SourceClean.actualRaw τ s0 X)=∅
  then pairedSignedMass (d:=d) (m:=m) τ X else 0

theorem unit_blockPairedSignedMass (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (X : SourceClean.State τ s0 N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    blockPairedSignedMass (d:=d) (m:=m) τ (unitWritten X i π)=
      blockPairedSignedMass (d:=d) (m:=m) τ X*SourceClean.orientedUnitMass d m := by
  unfold blockPairedSignedMass
  rw [SourceClean.BlockSupport.unit_isolatedBlocks_eq τ X i π,
    unit_pairedSignedMass τ hd hshape X i π]
  split_ifs <;> simp only [zero_mul]

theorem cleanStream_blockPairedSignedMass (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (X : SourceClean.State τ s0 N) :
    blockPairedSignedMass (d:=d) (m:=m) τ X=
      (SourceClean.orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length)*
        blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv X).1.val := by
  unfold blockPairedSignedMass
  rw [SourceClean.BlockSupport.cleanStream_isolatedBlocks_eq τ X,
    cleanStream_pairedSignedMass τ hd hshape X]
  split_ifs <;> simp only [mul_zero]

theorem decoded_blockPairedSignedMass (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (c : SourceClean.StreamCode τ s0 N) :
    blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c)=
      (SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.2 i).length)*
        blockPairedSignedMass (d:=d) (m:=m) τ c.1.val := by
  have h := cleanStream_blockPairedSignedMass (m:=m) τ hd hshape (cleanStreamEquiv.symm c)
  simpa only [Equiv.apply_symm_apply] using h

noncomputable local instance pairedBlock80CodeFintype (N : ℕ) (l : Copy J  →  ℕ) :
    Fintype {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance pairedBlock80TerminalFintype (N M : ℕ) :
    Fintype (SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M) := Fintype.ofFinite _

/-- Literal complete original-profile/decoded-State family. -/
noncomputable def pairedDecodedResponseFamily (p : Copy J  →  Polynomial ℝ) (M N : ℕ) : ℝ :=
  ∑l : Copy J  →  Fin (M+1),
    SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)*
      ∑c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=fun i=>(l i).val},
        blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c.val)

/-- The SAME whole signed paired palette times the SAME ordinary response
box. Each clean coordinate contributes at both actual strand endpoints. -/
noncomputable def pairedTerminalResponseFamily (p : Copy J  →  Polynomial ℝ) (M N : ℕ)
    (W : ℝ) : ℝ :=
  ∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M,
    blockPairedSignedMass (d:=d) (m:=m) τ T.val.val*
      SourceClean.ResponseBoxes.terminalSourceResponseBox
        (d:=d) (m:=m) τ s0 T.val p M W

/-- Every terminal in the actual final carrier already has the genuine
DIRTY profile cap. This is stronger than a nonzero-term support assertion
and follows from the computed bounded-terminal subtype, not surplus
invariance under any stripping operation. -/
theorem pairedTerminal_dirty_length_le {M N : ℕ}
    (T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M) (i : Copy J) :
    T.val.val.length i  ≤  M := T.property i

/-- Exact actual CLEAN family; no preservation/family/response callback is
a premise. Pointwise label/root and whole-BLOCK transports are the actual
computed parents. Signed functionals are evaluated before any abs. -/
theorem pairedDecodedResponseFamily_eq_terminal_boxes (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (p : Copy J  →  Polynomial ℝ) (M N : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    pairedDecodedResponseFamily (d:=d) (m:=m) τ p M N=
      pairedTerminalResponseFamily (d:=d) (m:=m) τ p M N (2*SourceClean.orientedUnitMass d m) := by
  unfold pairedDecodedResponseFamily pairedTerminalResponseFamily
  simp_rw [decoded_blockPairedSignedMass τ hd hshape]
  exact TerminalAlgebra.sum_sourceProfiles_responses_eq_terminal_boxes
    (d:=d) (m:=m) (N:=N) τ s0 M p hp
      (fun T=>blockPairedSignedMass (d:=d) (m:=m) τ T.val)

/-- All N are actual run indices and the original ALL-label divisor
appears ONCE. No horizon multiplicity is introduced by this equality. -/
theorem sum_normalized_pairedDecodedResponseFamily_eq_terminal_boxes
    (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (p : Copy J  →  Polynomial ℝ) (M D : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∑n : Fin D,pairedDecodedResponseFamily (d:=d) (m:=m) τ p M n.val/
      ((2^n.val*n.val.factorial : ℕ) : ℝ))=
      ∑n : Fin D,pairedTerminalResponseFamily (d:=d) (m:=m) τ p M n.val
        (2*SourceClean.orientedUnitMass d m)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  apply Finset.sum_congr rfl
  intro n hn
  exact congrArg (fun x : ℝ=>x/((2^n.val*n.val.factorial : ℕ) : ℝ))
    (pairedDecodedResponseFamily_eq_terminal_boxes τ hd hshape p M n.val hp)

/-- The actual physical all-orientation mass W=2mu=a*gamma. No ROOT shift:
the local response is ORDINARY Lambda_p[G*(XG)^length], base SUM(length). -/
theorem pairedDecodedResponseFamily_eq_physical_terminal_boxes (hd : 0 < d)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : Copy J  →  Polynomial ℝ) (M N : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    pairedDecodedResponseFamily (d:=d) (m:=m) τ p M N=
      pairedTerminalResponseFamily (d:=d) (m:=m) τ p M N (gramFiniteFeatureScale d*γ) := by
  have h := pairedDecodedResponseFamily_eq_terminal_boxes (m:=m) τ hd.ne' hshape p M N hp
  simpa only [SourceClean.source_two_orientedUnitMass_eq_physical hd hcal] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.CleanResponse
