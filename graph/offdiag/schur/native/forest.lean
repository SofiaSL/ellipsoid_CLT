import graph.stationary.source_native_forest_family
import graph.offdiag.schur.native.gap

/-!
# Forest

This module collects the following parts, each in its own section:

- `forest_signed_sum`: The complete actual stationary Schur leading forest is summed with all source/output signs retained. The real raw-family Equiv and complete independent local numerical products precede the all-M coeff
- `forest_weighted_sum`: Weighted whole signed leading-forest sums. The weight is allowed to record other actual copies; its invariance is required on the concrete native family, before either signed numerical sum is estimate
-/

/-! ## `forest_signed_sum` -/

section

/-! The complete actual stationary Schur leading forest is summed with
all source/output signs retained. The real raw-family Equiv and complete
independent local numerical products precede the all-M coefficient sum. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance nativeSchurRawFintype (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

 omit [Fintype I] in
 theorem GeneratedLabels.stationaryGramProper (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P:=by
  let Y:=GeneratedLabels.toChart τ l s b n P X
  intro e he
  exact Y.property.selectedGram_distinct e (congrArg Y.val.2 (Quotient.sound he))

 theorem nativeSignedRootMass_eq_zero_of_notGramProper (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hp : ¬StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b N n P kind=0:=by
  let : IsEmpty (GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m):=
    ⟨fun X=>hp (GeneratedLabels.stationaryGramProper τ l s b n P X)⟩
  simp [nativeSignedRootMass]

 theorem sum_raw_nativeSignedRootMass_eq_proper (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N n : ℕ) (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      nativeSignedRootMass (m:=m) τ l s b N n P kind)=
    ∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      nativeSignedRootMass (m:=m) τ l s b N n P.val kind:=by
  have h:=Fintype.sum_subtype_add_sum_subtype
    (StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥)
    (fun P=>nativeSignedRootMass (m:=m) τ l s b N n P kind)
  have hz : (∑P : {P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n //
      ¬StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P},
      nativeSignedRootMass (m:=m) τ l s b N n P.val kind)=0:=by
    apply Finset.sum_eq_zero
    intro P _
    exact nativeSignedRootMass_eq_zero_of_notGramProper τ l s b N n P.val P.property kind
  rw [hz,add_zero] at h
  exact h.symm

 theorem sum_proper_nativeSignedRootMass_eq_native_forest (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N n : ℕ) (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      nativeSignedRootMass (m:=m) τ l s b N n P.val kind)=
    ∑q : Fin (n+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind)*
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  let E:=nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n
  have he:=E.sum_comp (fun P=>nativeSignedRootMass (m:=m) τ l s b N n P.val kind)
  have hp (Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n) :
      nativeSignedRootMass (m:=m) τ l s b N n (E Z).val kind=
      nativeSignedRootMass (m:=m) τ l s b N (Z.1.val+(n-Z.1.val))
        (leadingRawGapArrayInsert (retainedDegree τ l s b) (Z.1.val+1) (n-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val) kind:=by
    change nativeSignedRootMass (m:=m) τ l s b N n
      (rawLengthCast (retainedDegree τ l s b) (nativeRawForestLengthEq n Z.1)
        (leadingRawGapArrayInsert (retainedDegree τ l s b) (Z.1.val+1) (n-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val)) kind=_
    exact nativeSignedRootMass_lengthCast τ l s b N (nativeRawForestLengthEq n Z.1) _ kind
  rw [←he]
  simp_rw [hp]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  calc
    _=∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind:=by
      apply Finset.sum_congr rfl
      intro P _
      exact sum_native_gap_signed_mass_eq_coeff τ l s b N (q.val+1) (n-q.val) q.val le_rfl P.val.val kind
    _=_:=by
      rw [←Finset.mul_sum]
      ring

 theorem sum_raw_nativeSignedRootMass_eq_native_forest (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N n : ℕ) (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      nativeSignedRootMass (m:=m) τ l s b N n P kind)=
    ∑q : Fin (n+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind)*
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  rw [sum_raw_nativeSignedRootMass_eq_proper,sum_proper_nativeSignedRootMass_eq_native_forest]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_weighted_sum` -/

section

/-! Weighted whole signed leading-forest sums. The weight is allowed to
record other actual copies; its invariance is required on the concrete
native family, before either signed numerical sum is estimated. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance weightedNativeRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

 theorem sum_proper_weighted_nativeSignedRootMass_eq_native_forest
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (N n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (w : (j : ℕ) → StationaryGramSource.RawPairing (retainedDegree τ l s b) j → ℝ)
    (hw : ∀Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      w n (nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n Z).val=
        w Z.1.val Z.2.2.val.val) :
    (∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      w n P.val*nativeSignedRootMass (m:=m) τ l s b N n P.val kind)=
    ∑q : Fin (n+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          w q.val P.val.val*nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind)*
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  let E:=nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n
  have he:=E.sum_comp (fun P=>w n P.val*nativeSignedRootMass (m:=m) τ l s b N n P.val kind)
  have hp (Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n) :
      w n (E Z).val*nativeSignedRootMass (m:=m) τ l s b N n (E Z).val kind=
      w Z.1.val Z.2.2.val.val*nativeSignedRootMass (m:=m) τ l s b N (Z.1.val+(n-Z.1.val))
        (leadingRawGapArrayInsert (retainedDegree τ l s b) (Z.1.val+1) (n-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val) kind:=by
    rw [hw]
    congr 1
    change nativeSignedRootMass (m:=m) τ l s b N n
      (rawLengthCast (retainedDegree τ l s b) (nativeRawForestLengthEq n Z.1)
        (leadingRawGapArrayInsert (retainedDegree τ l s b) (Z.1.val+1) (n-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val)) kind=_
    exact nativeSignedRootMass_lengthCast τ l s b N (nativeRawForestLengthEq n Z.1) _ kind
  rw [←he]
  simp_rw [hp]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  calc
    _=∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
      w q.val P.val.val*(PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind):=by
      apply Finset.sum_congr rfl
      intro P _
      have hsum:=sum_native_gap_signed_mass_eq_coeff (m:=m) τ l s b N (q.val+1) (n-q.val) q.val le_rfl P.val.val kind
      calc
        _=w q.val P.val.val*(∑Q : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray (q.val+1) (n-q.val),
            nativeSignedRootMass (m:=m) τ l s b N (q.val+(n-q.val))
              (leadingRawGapArrayInsert (retainedDegree τ l s b) (q.val+1) (n-q.val)
                q.val le_rfl Q P.val.val) kind):=by
          exact (Finset.mul_sum Finset.univ
            (fun Q : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray (q.val+1) (n-q.val)=>
              nativeSignedRootMass (m:=m) τ l s b N (q.val+(n-q.val))
                (leadingRawGapArrayInsert (retainedDegree τ l s b) (q.val+1) (n-q.val) q.val le_rfl Q P.val.val) kind)
            (w q.val P.val.val)).symm
        _=_:=congrArg (fun z : ℝ=>w q.val P.val.val*z) hsum
    _=_:=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro P _
      ring

 theorem sum_raw_weighted_nativeSignedRootMass_eq_proper
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (N n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (w : StationaryGramSource.RawPairing (retainedDegree τ l s b) n → ℝ) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      w P*nativeSignedRootMass (m:=m) τ l s b N n P kind)=
    ∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      w P.val*nativeSignedRootMass (m:=m) τ l s b N n P.val kind:=by
  have h:=Fintype.sum_subtype_add_sum_subtype
    (GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥)
    (fun P=>w P*nativeSignedRootMass (m:=m) τ l s b N n P kind)
  have hz : (∑P : {P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n //
      ¬GramProper (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P},
      w P.val*nativeSignedRootMass (m:=m) τ l s b N n P.val kind)=0:=by
    apply Finset.sum_eq_zero
    intro P _
    rw [nativeSignedRootMass_eq_zero_of_notGramProper τ l s b N n P.val P.property kind,mul_zero]
  rw [hz,add_zero] at h
  exact h.symm

 theorem sum_raw_weighted_nativeSignedRootMass_eq_native_forest
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (N n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (w : (j : ℕ) → StationaryGramSource.RawPairing (retainedDegree τ l s b) j → ℝ)
    (hw : ∀Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      w n (nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n Z).val=
        w Z.1.val Z.2.2.val.val) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      w n P*nativeSignedRootMass (m:=m) τ l s b N n P kind)=
    ∑q : Fin (n+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          w q.val P.val.val*nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind)*
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  rw [sum_raw_weighted_nativeSignedRootMass_eq_proper]
  exact sum_proper_weighted_nativeSignedRootMass_eq_native_forest τ l s b N n kind w hw

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
