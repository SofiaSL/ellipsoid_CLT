import graph.offdiag.schur.native.forest_other_selection
import graph.finite.native

/-!
# Forest iterate

This module collects the following parts, each in its own section:

- `no_leading_filter`
- `forest_step`: One complete native leading-forest elimination on the actual coupled Schur signed mass. Its physical normalization and already reduced copies are retained, and the new reduced domain is computed exact
- `forest_iterate`: All actual copies may be reduced successively, on their common original signed family. The final domain has no leading interval in any copy; every native coefficient is summed before an absolute value
-/

/-! ## `no_leading_filter` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

 theorem sum_ite_eq_subtype_real {A : Type} [Fintype A] (p : A → Prop)
    [DecidablePred p] (f : A → ℝ) :
    (∑x : A,if p x then f x else 0)=∑x : {x : A // p x},f x.val:=by
  calc
    _=∑x ∈ Finset.univ.filter p,f x:=(Finset.sum_filter (s:=Finset.univ) p f).symm
    _=_:=Finset.sum_subtype _ (fun x=>by simp) f

 omit [Fintype I] in
 theorem actualNoLeadingOn_insert (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (P : RawPairing τ l s) :
    ActualNoLeadingOn τ l s (insert b S) P ↔
      ActualCopyNoLeadingRaw τ l s P b ∧ ActualNoLeadingOn τ l s S P:=by
  constructor
  · intro h
    exact ⟨h b (Finset.mem_insert_self b S),fun c hc=>h c (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨hb,hS⟩ c hc
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c;exact hb
    · exact hS c hc

 omit [Fintype I] in
 theorem actualNoLeadingIndicator_insert (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (P : RawPairing τ l s) :
    actualNoLeadingIndicator τ l s (insert b S) P=
      if ActualCopyNoLeadingRaw τ l s P b then actualNoLeadingIndicator τ l s S P else 0:=by
  unfold actualNoLeadingIndicator
  rw [actualNoLeadingOn_insert]
  split_ifs <;> simp_all

 theorem proper_noLeading_forall_iff {F C : Type} (dgr : F → ℕ) (fc : F → C)
    (V : Setoid C) {n : ℕ} (P : ProperRaw dgr fc V n) :
    (∀hp : GramProper dgr fc V P.val,NoLeading dgr fc V P.val hp) ↔ NoLeading dgr fc V P.val P.property:=by
  constructor
  · exact fun h=>h P.property
  · exact fun h _=>h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_step` -/

section

/-! One complete native leading-forest elimination on the actual coupled
Schur signed mass. Its physical normalization and already reduced copies
are retained, and the new reduced domain is computed exactly. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance stepActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s):=Fintype.ofFinite _
noncomputable local instance stepNativeRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

 theorem selected_noLeading_sum_eq_actual_insert (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
      actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P.val.val)*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind)=
      actualNoLeadingSignedMass (m:=m) τ (setLength l b n) s (insert b S) kind:=by
  let f : StationaryGramSource.RawPairing (retainedDegree τ l s b) n → ℝ:=fun P=>
    actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P)*
      nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind
  calc
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
        if NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property then f P.val else 0:=by
      exact (sum_ite_eq_subtype_real
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property)
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>f P.val)).symm
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
        actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P.val)*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val kind:=by
      apply Finset.sum_congr rfl
      intro P _
      rw [actualNoLeadingIndicator_insert]
      have hi : ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val) b ↔
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property:=
        (actualCopyNoLeadingRaw_selected_iff τ l s b n P.val).trans (proper_noLeading_forall_iff _ _ _ P)
      by_cases h : NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property
      · simp only [ite_eq_left h,ite_eq_left (hi.mpr h),f]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mp hh)),zero_mul]
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
        actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P)*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind:=by
      exact (sum_raw_weighted_nativeSignedRootMass_eq_proper (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n kind
        (fun P=>actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P))).symm
    _=_:=by
      unfold actualNoLeadingSignedMass
      exact (sum_actualSignedRootMass_stationaryChart τ l s b n kind _).symm

 theorem actualNoLeadingSignedMass_native_forest_step (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingSignedMass (m:=m) τ l s S kind=
      ∑q : Fin (l b+1),
        actualNoLeadingSignedMass (m:=m) τ (setLength l b q.val) s (insert b S) kind*
          PowerSeries.coeff (l b-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  calc
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) (l b),
        actualNoLeadingIndicator τ (setLength l b (l b)) s S (rawPairingEquiv τ l s b (l b) P)*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) (l b) P kind:=by
      unfold actualNoLeadingSignedMass
      rw [sum_actualSignedRootMass_canonicalChart τ l s b kind]
      apply Finset.sum_congr rfl
      intro P _
      congr 1
      exact actualNoLeadingIndicator_lengthCast τ s (setLength_restore l b) S _
    _=∑q : Fin (l b+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          actualNoLeadingIndicator τ (setLength l b q.val) s S (rawPairingEquiv τ l s b q.val P.val.val)*
            nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) q.val P.val.val kind)*
      PowerSeries.coeff (l b-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=
        sum_actual_other_selected_native_forest τ l s b S hb (Nat.card (RetainedRow τ l b)+1) (l b) kind
    _=_:=by
      apply Finset.sum_congr rfl
      intro q _
      rw [selected_noLeading_sum_eq_actual_insert]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_iterate` -/

section

/-! All actual copies may be reduced successively, on their common
original signed family. The final domain has no leading interval in any
copy; every native coefficient is summed before an absolute value. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
noncomputable local instance iterateActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s):=Fintype.ofFinite _

 theorem actualNoLeadingSignedMass_native_forest_transform (τ : I → FramedShape)
    (l : I → ℕ) (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingSignedMass (m:=m) τ l s S kind=
      nativeForestTransform (gramLocalTreeWeightSeries d m) b
        (fun L=>actualNoLeadingSignedMass (m:=m) τ L s (insert b S) kind) l:=by
  rw [actualNoLeadingSignedMass_native_forest_step τ l s b S hb kind]
  unfold nativeForestTransform
  exact Fin.sum_univ_eq_sum_range
    (fun q : ℕ=>actualNoLeadingSignedMass (m:=m) τ (setLength l b q) s (insert b S) kind*
      PowerSeries.coeff (l b-q) ((gramLocalTreeWeightSeries d m)^(q+1))) (l b+1)

 theorem actualNoLeadingSignedMass_native_forest_iterate (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List I) (hn : bs.Nodup) (S : Finset I) (hs : ∀b ∈ bs,b ∉ S) (l : I → ℕ) :
    actualNoLeadingSignedMass (m:=m) τ l s S kind=
      nativeForestIterate (gramLocalTreeWeightSeries d m) bs
        (fun L=>actualNoLeadingSignedMass (m:=m) τ L s (S ∪ bs.toFinset) kind) l:=by
  induction bs generalizing S l with
  | nil=>simp only [List.toFinset_nil,Finset.union_empty,nativeForestIterate]
  | cons b bs ih=>
    have hnod:=List.nodup_cons.mp hn
    have hb : b ∉ S:=hs b (by simp)
    have htail : ∀c ∈ bs,c ∉ insert b S:=by
      intro c hc hci
      rcases Finset.mem_insert.mp hci with hcb|hcS
      · subst c;exact hnod.1 hc
      · exact hs c (by simp [hc]) hcS
    have hset : insert b S ∪ bs.toFinset=S ∪ (b::bs).toFinset:=by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [actualNoLeadingSignedMass_native_forest_transform τ l s b S hb kind]
    change nativeForestTransform _ b _ l=nativeForestTransform _ b _ l
    unfold nativeForestTransform
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simpa only [hset] using ih hnod.2 (insert b S) htail (setLength l b q)

 theorem sum_actualSignedRootMass_eq_all_native_forests (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List I) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (l : I → ℕ) :
    (∑P : RawPairing τ l s,actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramLocalTreeWeightSeries d m) bs
        (fun L=>actualNoLeadingSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  rw [←actualNoLeadingSignedMass_empty τ l s kind]
  have h:=actualNoLeadingSignedMass_native_forest_iterate (m:=m) τ s kind bs hn ∅
    (fun b _=>Finset.notMem_empty b) l
  simpa only [hall,Finset.empty_union] using h

 theorem sum_actualSignedRootMass_eq_canonical_native_forests (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) (l : I → ℕ) :
    (∑P : RawPairing τ l s,actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramLocalTreeWeightSeries d m) (Finset.univ : Finset I).toList
        (fun L=>actualNoLeadingSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  apply sum_actualSignedRootMass_eq_all_native_forests τ s kind
  · exact Finset.nodup_toList _
  · exact Finset.toList_toFinset _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
