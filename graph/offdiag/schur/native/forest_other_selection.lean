import graph.offdiag.schur.leading
import graph.offdiag.schur.native.forest
import graph.offdiag.schur.actual.root_mass

/-! Already processed actual copies are preserved by the selected
native forest. The selector below is a literal no-leading predicate on
the original raw matching, including all improper zero-label cases. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance selectionActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s):=Fintype.ofFinite _

noncomputable local instance otherSelectionRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

 def ActualNoLeadingOn (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (S : Finset I) (P : RawPairing τ l s) : Prop:=
  ∀c ∈ S,ActualCopyNoLeadingRaw τ l s P c

noncomputable def actualNoLeadingIndicator (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (S : Finset I) (P : RawPairing τ l s) : ℝ:=if ActualNoLeadingOn τ l s S P then 1 else 0

 omit [Fintype I] in
 theorem actualNoLeadingOn_lengthCast (τ : I → FramedShape) (s : I → Fin 2)
    {l L : I → ℕ} (h : l=L) (S : Finset I) (P : RawPairing τ l s) :
    ActualNoLeadingOn τ L s S (actualRawLengthEquiv τ s h P) ↔ ActualNoLeadingOn τ l s S P:=by cases h;rfl

 omit [Fintype I] in
 theorem actualNoLeadingIndicator_lengthCast (τ : I → FramedShape) (s : I → Fin 2)
    {l L : I → ℕ} (h : l=L) (S : Finset I) (P : RawPairing τ l s) :
    actualNoLeadingIndicator τ L s S (actualRawLengthEquiv τ s h P)=actualNoLeadingIndicator τ l s S P:=by cases h;rfl

 omit [Fintype I] in
 theorem actualNoLeadingIndicator_rawLengthCast (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) {n N : ℕ} (h : n=N)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    actualNoLeadingIndicator τ (setLength l b N) s S
      (rawPairingEquiv τ l s b N (rawLengthCast (retainedDegree τ l s b) h P))=
      actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P):=by cases h;rfl

 omit [Fintype I] in
 theorem actualNoLeadingOn_nativeArray_iff (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    ActualNoLeadingOn τ (setLength l b (n+total)) s S
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P)) ↔
      ActualNoLeadingOn τ (setLength l b n) s S (rawPairingEquiv τ l s b n P):=by
  constructor
  · intro h c hc
    have hcb : c≠b:=by intro he;subst c;exact hb hc
    exact (nativeArrayRaw_other_noLeadingRaw_iff τ l s b c hcb g total n hg A P).mp (h c hc)
  · intro h c hc
    have hcb : c≠b:=by intro he;subst c;exact hb hc
    exact (nativeArrayRaw_other_noLeadingRaw_iff τ l s b c hcb g total n hg A P).mpr (h c hc)

 omit [Fintype I] in
 theorem actualNoLeadingIndicator_nativeArray (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    actualNoLeadingIndicator τ (setLength l b (n+total)) s S
      (rawPairingEquiv τ l s b (n+total) (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P))=
      actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P):=by
  unfold actualNoLeadingIndicator
  rw [actualNoLeadingOn_nativeArray_iff τ l s b S hb]

 omit [Fintype I] in
 theorem actualNoLeadingIndicator_nativeForest (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S) (n : ℕ)
    (Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n) :
    actualNoLeadingIndicator τ (setLength l b n) s S
      (rawPairingEquiv τ l s b n
        (nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n Z).val)=
      actualNoLeadingIndicator τ (setLength l b Z.1.val) s S (rawPairingEquiv τ l s b Z.1.val Z.2.2.val.val):=by
  change actualNoLeadingIndicator τ (setLength l b n) s S
    (rawPairingEquiv τ l s b n (rawLengthCast (retainedDegree τ l s b) (nativeRawForestLengthEq n Z.1)
      (leadingRawGapArrayInsert (retainedDegree τ l s b) (Z.1.val+1) (n-Z.1.val)
        Z.1.val le_rfl Z.2.1 Z.2.2.val.val)))=_
  rw [actualNoLeadingIndicator_rawLengthCast]
  exact actualNoLeadingIndicator_nativeArray τ l s b S hb (Z.1.val+1) (n-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val

 theorem sum_actual_other_selected_native_forest (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S) (N n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P)*
        nativeSignedRootMass (m:=m) τ l s b N n P kind)=
    ∑q : Fin (n+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          actualNoLeadingIndicator τ (setLength l b q.val) s S (rawPairingEquiv τ l s b q.val P.val.val)*
            nativeSignedRootMass (m:=m) τ l s b N q.val P.val.val kind)*
      PowerSeries.coeff (n-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  exact sum_raw_weighted_nativeSignedRootMass_eq_native_forest τ l s b N n kind
    (fun j P=>actualNoLeadingIndicator τ (setLength l b j) s S (rawPairingEquiv τ l s b j P))
    (actualNoLeadingIndicator_nativeForest τ l s b S hb n)

noncomputable def actualNoLeadingSignedMass (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (S : Finset I) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) : ℝ:=
  ∑P : RawPairing τ l s,actualNoLeadingIndicator τ l s S P*actualSignedRootMass (m:=m) τ l s P kind

 theorem actualNoLeadingSignedMass_empty (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingSignedMass (m:=m) τ l s ∅ kind=∑P : RawPairing τ l s,actualSignedRootMass (m:=m) τ l s P kind:=by
  simp [actualNoLeadingSignedMass,actualNoLeadingIndicator,ActualNoLeadingOn]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
