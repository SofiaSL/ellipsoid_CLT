import graph.offdiag.schur.source.primitive_block_support
import graph.offdiag.schur.source.paired_root_component_cancellation

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.BlockNative
open InitialWrapHermite SchurSourcePhysical SchurSourcePhysical.Stationary
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance blockNativeCopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _

noncomputable local instance actualRawFintype (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2) : Fintype (RawPairing τ l s) := Fintype.ofFinite _
noncomputable local instance nativeRawFintype (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2) (b : Copy J) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

noncomputable local instance blockNativeUpperFintype (τ : Copy J → FramedShape)
    (l : Copy J → ℕ) (s : Copy J → Fin 2) (b : Copy J) (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance blockNativeReducedFintype (τ : Copy J → FramedShape)
    (l : Copy J → ℕ) (s : Copy J → Fin 2) (b : Copy J) (n : ℕ) :
    Fintype (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n → NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n => Z.val) h
  letI : Finite (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

noncomputable def blockIndicator (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (P : RawPairing τ l s) : ℝ :=
  if Wick.isolatedCopies (Stationary.BlockSupport.actualSlotBlock τ l s Prod.fst) P=∅
    then 1 else 0

private theorem blockIndicator_lengthCast (τ : Copy J  →  FramedShape) (s : Copy J  →  Fin 2)
    {l L : Copy J  →  ℕ} (h : l=L) (P : RawPairing τ l s) :
    blockIndicator τ L s (actualRawLengthEquiv τ s h P)=blockIndicator τ l s P := by
  cases h;rfl

private theorem blockIndicator_rawLengthCast (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) {n N : ℕ} (h : n=N)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    blockIndicator τ (setLength l b N) s
      (rawPairingEquiv τ l s b N (rawLengthCast (retainedDegree τ l s b) h P))=
      blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P) := by
  cases h;rfl

private theorem blockIndicator_nativeArray (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    blockIndicator τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total)
        (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg A P))=
      blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P) := by
  unfold blockIndicator
  rw [Stationary.BlockSupport.leadingArray_isolatedCopies τ l s b Prod.fst]

private theorem blockIndicator_nativeForest (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (n : ℕ)
    (Z : NativeRawForestFamily (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n) :
    blockIndicator τ (setLength l b n) s
      (rawPairingEquiv τ l s b n
        (nativeRawForestEquiv (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n Z).val)=
      blockIndicator τ (setLength l b Z.1.val) s
        (rawPairingEquiv τ l s b Z.1.val Z.2.2.val.val) := by
  change blockIndicator τ (setLength l b n) s
    (rawPairingEquiv τ l s b n (rawLengthCast (retainedDegree τ l s b)
      (nativeRawForestLengthEq n Z.1) (leadingRawGapArrayInsert (retainedDegree τ l s b)
        (Z.1.val+1) (n-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val)))=_
  rw [blockIndicator_rawLengthCast]
  exact blockIndicator_nativeArray τ l s b (Z.1.val+1) (n-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val

private noncomputable def blockNoLeadingSignedMass (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (R : Finset (Copy J))
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  ∑P : RawPairing τ l s,actualNoLeadingIndicator τ l s R P*
    (blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)

private theorem blockNoLeadingSignedMass_empty (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingSignedMass (m:=m) τ l s ∅ kind=
      ∑P : RawPairing τ l s,blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind := by
  simp [blockNoLeadingSignedMass,actualNoLeadingIndicator,ActualNoLeadingOn]

private theorem selected_noLeading_sum_eq_actual_insert (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (S : Finset (Copy J)) (n : ℕ)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
      (actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P.val.val)*
        blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val))*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind)=
      blockNoLeadingSignedMass (m:=m) τ (setLength l b n) s (insert b S) kind:=by
  let f : StationaryGramSource.RawPairing (retainedDegree τ l s b) n  →  ℝ:=fun P=>
    (actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P)*
      blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P))*
      nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind
  calc
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
        if NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property then f P.val else 0:=by
      exact (sum_ite_eq_subtype_real
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property)
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>f P.val)).symm
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
        (actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P.val)*
          blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val kind:=by
      apply Finset.sum_congr rfl
      intro P _
      rw [actualNoLeadingIndicator_insert]
      have hi : ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val) b  ↔ 
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property:=
        (actualCopyNoLeadingRaw_selected_iff τ l s b n P.val).trans (proper_noLeading_forall_iff _ _ _ P)
      by_cases h : NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property
      · simp only [ite_eq_left h,ite_eq_left (hi.mpr h),f]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mp hh)),zero_mul]
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
        (actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P)*
          blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind:=by
      exact (sum_raw_weighted_nativeSignedRootMass_eq_proper (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n kind
        (fun P=>actualNoLeadingIndicator τ (setLength l b n) s (insert b S) (rawPairingEquiv τ l s b n P)*
          blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P))).symm
    _=_:=by
      unfold blockNoLeadingSignedMass
      simp_rw [←mul_assoc]
      exact (sum_actualSignedRootMass_stationaryChart (m:=m) τ l s b n kind
        (fun P : RawPairing τ (setLength l b n) s =>
          actualNoLeadingIndicator τ (setLength l b n) s (insert b S) P *
            blockIndicator τ (setLength l b n) s P)).symm

private theorem blockNoLeadingSignedMass_native_forest_step (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (S : Finset (Copy J)) (hb : b ∉ S)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingSignedMass (m:=m) τ l s S kind=
      ∑q : Fin (l b+1),
        blockNoLeadingSignedMass (m:=m) τ (setLength l b q.val) s (insert b S) kind*
          PowerSeries.coeff (l b-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
  calc
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) (l b),
        (actualNoLeadingIndicator τ (setLength l b (l b)) s S (rawPairingEquiv τ l s b (l b) P)*
          blockIndicator τ (setLength l b (l b)) s (rawPairingEquiv τ l s b (l b) P))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) (l b) P kind:=by
      unfold blockNoLeadingSignedMass
      simp_rw [←mul_assoc]
      rw [sum_actualSignedRootMass_canonicalChart τ l s b kind]
      apply Finset.sum_congr rfl
      intro P _
      congr 1
      exact congrArg₂ (fun x y : ℝ => x * y)
        (actualNoLeadingIndicator_lengthCast τ s (setLength_restore l b) S
          (rawPairingEquiv τ l s b (l b) P))
        (blockIndicator_lengthCast τ s (setLength_restore l b)
          (rawPairingEquiv τ l s b (l b) P))
    _=∑q : Fin (l b+1),
      (∑P : {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ q.val //
        NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property},
          (actualNoLeadingIndicator τ (setLength l b q.val) s S (rawPairingEquiv τ l s b q.val P.val.val)*
            blockIndicator τ (setLength l b q.val) s (rawPairingEquiv τ l s b q.val P.val.val))*
            nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) q.val P.val.val kind)*
      PowerSeries.coeff (l b-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):= by
      apply sum_raw_weighted_nativeSignedRootMass_eq_native_forest τ l s b
        (Nat.card (RetainedRow τ l b)+1) (l b) kind
        (fun n P=>actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P)*
          blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P))
      intro Z
      rw [actualNoLeadingIndicator_nativeForest τ l s b S hb,
        blockIndicator_nativeForest τ l s b]
    _=_:=by
      apply Finset.sum_congr rfl
      intro q _
      rw [selected_noLeading_sum_eq_actual_insert]

private theorem blockNoLeadingSignedMass_native_forest_transform (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2) (b : Copy J) (S : Finset (Copy J)) (hb : b ∉ S)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingSignedMass (m:=m) τ l s S kind=
      nativeForestTransform (gramLocalTreeWeightSeries d m) b
        (fun L=>blockNoLeadingSignedMass (m:=m) τ L s (insert b S) kind) l:=by
  rw [blockNoLeadingSignedMass_native_forest_step τ l s b S hb kind]
  unfold nativeForestTransform
  exact Fin.sum_univ_eq_sum_range
    (fun q : ℕ=>blockNoLeadingSignedMass (m:=m) τ (setLength l b q) s (insert b S) kind*
      PowerSeries.coeff (l b-q) ((gramLocalTreeWeightSeries d m)^(q+1))) (l b+1)

private theorem blockNoLeadingSignedMass_native_forest_iterate (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List (Copy J)) (hn : bs.Nodup) (S : Finset (Copy J)) (hs : ∀b ∈ bs,b ∉ S) (l : Copy J  →  ℕ) :
    blockNoLeadingSignedMass (m:=m) τ l s S kind=
      nativeForestIterate (gramLocalTreeWeightSeries d m) bs
        (fun L=>blockNoLeadingSignedMass (m:=m) τ L s (S ∪ bs.toFinset) kind) l:=by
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
    rw [blockNoLeadingSignedMass_native_forest_transform τ l s b S hb kind]
    change nativeForestTransform _ b _ l=nativeForestTransform _ b _ l
    unfold nativeForestTransform
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simpa only [hset] using ih hnod.2 (insert b S) htail (setLength l b q)

private theorem sum_actualSignedRootMass_eq_all_native_forests (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List (Copy J)) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (l : Copy J  →  ℕ) :
    (∑P : RawPairing τ l s,blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramLocalTreeWeightSeries d m) bs
        (fun L=>blockNoLeadingSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  rw [←blockNoLeadingSignedMass_empty τ l s kind]
  have h:=blockNoLeadingSignedMass_native_forest_iterate (m:=m) τ s kind bs hn ∅
    (fun b _=>Finset.notMem_empty b) l
  simpa only [hall,Finset.empty_union] using h

private theorem sum_actualSignedRootMass_eq_canonical_native_forests (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) (l : Copy J  →  ℕ) :
    (∑P : RawPairing τ l s,blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramLocalTreeWeightSeries d m) (Finset.univ : Finset (Copy J)).toList
        (fun L=>blockNoLeadingSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  apply sum_actualSignedRootMass_eq_all_native_forests τ s kind
  · exact Finset.nodup_toList _
  · exact Finset.toList_toFinset _

private theorem singletonJointWordWeight_const (z : ℝ) {N : ℕ} (f : Fin N  →  SingletonProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>z) f=z^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero => simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih =>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
        FiniteOptionWord.noneCount (fun j=>f j.succ) := by
      exact Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : SingletonToken m=>z) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>z) (fun j=>f j.succ)=_
    rw [ih,hc]
    have hn:=singletonProfileNoneCount_le (fun j=>f j.succ)
    cases hf : f 0 with
    | none => simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t =>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun j=>f j.succ)=
        (N-FiniteOptionWord.noneCount (fun j=>f j.succ))+1 by omega,pow_succ]
      ring

private theorem singletonJointWeightedWord_group (w : SingletonToken m  →  ℝ) (N : ℕ) (h : ℕ  →  ℝ) :
    (∑f : Fin N  →  SingletonProfileToken m,FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f))=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(∑a : SingletonToken m,w a)^(N-n.val)*h n.val := by
  have hsplit (f : Fin N  →  SingletonProfileToken m) :
      FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f)=
        ∑n : Fin (N+1),if FiniteOptionWord.noneCount f=n.val then FiniteOptionWord.wordWeight w f*h n.val else 0 := by
    let j : Fin (N+1) := ⟨FiniteOptionWord.noneCount f,by have hn:=singletonProfileNoneCount_le f;omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro n _ hnj
      rw [ite_eq_right (by intro he;exact hnj (Fin.ext he.symm))]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have hs := FiniteOptionWord.signed_word_coefficient w N n.val
  rw [←hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all

noncomputable def blockNoLeadingRowsSignedMass (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2) (R : Finset (Copy J))
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  ∑P : RawPairing τ l s,(actualNoLeadingIndicator τ l s Finset.univ P*
    actualNoLaterSingletonIndicator τ l s R P)*
      (blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)

private theorem blockNoLeadingRowsSignedMass_empty (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingRowsSignedMass (m:=m) τ l s ∅ kind=
      blockNoLeadingSignedMass (m:=m) τ l s Finset.univ kind := by
  simp [blockNoLeadingRowsSignedMass,actualNoLaterSingletonIndicator,
    ActualNoLaterSingletonOn,blockNoLeadingSignedMass]

section Joint
variable (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2)
  (b : Copy J) (R : Finset (Copy J)) (hb : b ∉ R)

private noncomputable def blockJointSelection {n : ℕ} (X : ProperChartWord τ l s b n d m) : ℝ :=
  blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1)*
    singletonJointSelection τ l s b R X

include hb in
private theorem blockProfileWriter_jointSelection (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    blockJointSelection τ l s b R (singletonProfileWriter τ l s b i xs X)=
      blockJointSelection τ l s b R X.val := by
  unfold blockJointSelection
  rw [singletonProfileWriter_jointSelection τ l s b R hb]
  congr 1
  unfold blockIndicator
  rw [Stationary.BlockSupport.singletonProfileWriter_actual_isolatedCopies τ l s b Prod.fst]

include hb in
private theorem blockNoLeadingAtEquiv_jointSelection (N : ℕ)
    (X : NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N) :
    blockJointSelection τ l s b R (singletonNoLeadingAtEquiv τ l s b N X).val=
      blockJointSelection τ l s b R X.val.val.2.val := by
  have hf:=singletonSigmaFiberValue (NoLeadingProperChartWord τ l s b (d:=d) (m:=m))
    (fun n X=>blockJointSelection τ l s b R X.val) N (singletonNoLeadingIndexEquiv τ l s b N X)
  change blockJointSelection τ l s b R (singletonNoLeadingAtEquiv τ l s b N X).val=
    blockJointSelection τ l s b R (singletonProfileWriter τ l s b 0 X.val.val.1 X.val.val.2) at hf
  exact hf.trans (blockProfileWriter_jointSelection τ l s b R hb 0 X.val.val.1 X.val.val.2)

include hb in
private theorem blockIndependentVectorEquiv_jointSelection (N : ℕ)
    (X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N) :
    blockJointSelection τ l s b R (singletonIndependentVectorEquiv τ l s b N X).val=
      blockJointSelection τ l s b R X.2.val.val :=
  blockNoLeadingAtEquiv_jointSelection τ l s b R hb N (singletonVectorProfileAtEquiv τ l s b N X)

noncomputable local instance singletonJointRawFintype (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

variable (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d)
private noncomputable def blockJointNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,
    blockJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val
private noncomputable def blockJointReducedSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n,
    blockJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val

include hb in
private theorem blockJointSigned_vector_reindex (N : ℕ) :
    blockJointNoLeadingSignedMass (m:=m) τ l s b R kind N=
      ∑f : Fin N  →  SingletonProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        blockJointReducedSignedMass (m:=m) τ l s b R kind (FiniteOptionWord.noneCount f) := by
  let E:=singletonIndependentVectorEquiv τ l s b (d:=d) (m:=m) N
  have he:=E.sum_comp (fun X=>blockJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N,
    blockJointSelection τ l s b R (E X).val*properChartSignedWeight τ l s b kind (E X).val)=
      blockJointNoLeadingSignedMass (m:=m) τ l s b R kind N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f hf
  have hp (X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 (List.ofFn f))) :
      blockJointSelection τ l s b R (E ⟨f,X⟩).val*properChartSignedWeight τ l s b kind (E ⟨f,X⟩).val=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
          (blockJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val) := by
    rw [blockIndependentVectorEquiv_jointSelection τ l s b R hb,
      singletonIndependentVectorEquiv_signed_weight]
    ring
  simp_rw [hp]
  rw [←Finset.mul_sum]
  change _*blockJointReducedSignedMass (m:=m) τ l s b R kind (singletonProfileBase 0 (List.ofFn f))=_
  rw [singletonProfileBase_ofFn]

include hb in
private theorem blockJointNoLeadingSignedMass_binomial (N : ℕ) :
    blockJointNoLeadingSignedMass (m:=m) τ l s b R kind N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        blockJointReducedSignedMass (m:=m) τ l s b R kind n.val := by
  rw [blockJointSigned_vector_reindex τ l s b R hb kind N]
  have hs:=singletonJointWeightedWord_group (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) N
    (blockJointReducedSignedMass (m:=m) τ l s b R kind)
  have hweight (f : Fin N  →  SingletonProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) := by
    rw [singletonJointWordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n hn
  have hc : (∑a : SingletonToken m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,singletonToken_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

end Joint
private theorem jointIndicator_univ (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2)
    (b : Copy J) (P : RawPairing τ l s) :
    actualNoLeadingIndicator τ l s Finset.univ P=
      if ActualCopyNoLeadingRaw τ l s P b then actualNoLeadingIndicator τ l s (Finset.univ.erase b) P else 0 := by
  have h:=actualNoLeadingIndicator_insert τ l s b (Finset.univ.erase b) P
  simpa only [Finset.insert_erase (Finset.mem_univ b)] using h

private theorem blockJointNoLeadingSignedMass_eq_native (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (n : ℕ)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockJointNoLeadingSignedMass (m:=m) τ l s b R kind n=
      ∑P : SingletonNativeNoLeadingRaw τ l s b n,
        (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val)*(actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
          actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val)))*
            nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind := by
  let E:=singletonNativeNoLeadingWordEquiv τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>blockJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑Z,blockJointSelection τ l s b R (E Z).val*properChartSignedWeight τ l s b kind (E Z).val)=
    blockJointNoLeadingSignedMass (m:=m) τ l s b R kind n at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P hP
  rw [nativeSignedRootMass_physical_normalization]
  change (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m,
    (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val)*(actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
      actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val)))*
        ((∏c : Copy J,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))))=_
  rw [←Finset.mul_sum,←Finset.sum_mul]

private theorem selected_joint_noLeading_sum_eq_actual (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (n : ℕ)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : SingletonNativeNoLeadingRaw τ l s b n,
      (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val)*(actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val)))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind)=
      blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s R kind := by
  let f : StationaryGramSource.RawPairing (retainedDegree τ l s b) n  →  ℝ:=fun P=>
    (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P)*(actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P)*
      actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P)))*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind
  calc
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      if NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property then f P.val else 0 :=
      (sum_ite_eq_subtype_real
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property)
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>f P.val)).symm
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val)*(actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P.val)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val)))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val kind := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [jointIndicator_univ τ (setLength l b n) s b (rawPairingEquiv τ l s b n P.val)]
      have hi : ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val) b  ↔ 
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property :=
        (actualCopyNoLeadingRaw_selected_iff τ l s b n P.val).trans (proper_noLeading_forall_iff _ _ _ P)
      by_cases h : NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property
      · simp only [ite_eq_left h,ite_eq_left (hi.mpr h),f]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mp hh)),zero_mul,mul_zero]
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      (blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P)*(actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P)))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind :=
      (sum_raw_weighted_nativeSignedRootMass_eq_proper (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n kind
        (fun P=>blockIndicator τ (setLength l b n) s (rawPairingEquiv τ l s b n P)*
          (actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P)*
            actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P)))).symm
    _=_ := by
      have he := (sum_actualSignedRootMass_stationaryChart (m:=m) τ l s b n kind
        (fun P : RawPairing τ (setLength l b n) s=>blockIndicator τ (setLength l b n) s P*
          (actualNoLeadingIndicator τ (setLength l b n) s Finset.univ P*
            actualNoLaterSingletonIndicator τ (setLength l b n) s R P))).symm
      calc
        _=∑P : RawPairing τ (setLength l b n) s,
          (blockIndicator τ (setLength l b n) s P*
            (actualNoLeadingIndicator τ (setLength l b n) s Finset.univ P*
              actualNoLaterSingletonIndicator τ (setLength l b n) s R P))*
                actualSignedRootMass (m:=m) τ (setLength l b n) s P kind := he
        _=blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s R kind := by
          unfold blockNoLeadingRowsSignedMass
          apply Finset.sum_congr rfl
          intro P hP
          ring

private theorem blockJointNoLeadingSignedMass_eq_actual (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (n : ℕ)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockJointNoLeadingSignedMass (m:=m) τ l s b R kind n=
      blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s R kind :=
  (blockJointNoLeadingSignedMass_eq_native τ l s b R n kind).trans
    (selected_joint_noLeading_sum_eq_actual τ l s b R n kind)

private noncomputable def singletonJointReducedPresentation (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (n : ℕ) :
    NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n ≃
      {X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n // NoLaterSingleton τ l s b X.val} where
  toFun X:=⟨⟨X.val.val,X.property⟩,X.val.property⟩
  invFun X:=⟨⟨X.val.val,X.property⟩,X.val.property⟩
  left_inv X:=by rcases X with ⟨⟨X,hr⟩,hn⟩;rfl
  right_inv X:=by rcases X with ⟨⟨X,hn⟩,hr⟩;rfl

private theorem blockJointReducedSignedMass_eq_actual_insert (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (n : ℕ)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockJointReducedSignedMass (m:=m) τ l s b R kind n=
      blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s (insert b R) kind := by
  let E:=singletonJointReducedPresentation τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>blockJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val)
  change blockJointReducedSignedMass (m:=m) τ l s b R kind n=
    ∑X : {X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n // NoLaterSingleton τ l s b X.val},
      blockJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val at he
  rw [he]
  calc
    _=∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,
      if NoLaterSingleton τ l s b X.val then blockJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val else 0 :=
      (sum_ite_eq_subtype_real (fun X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n=>NoLaterSingleton τ l s b X.val)
        (fun X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n=>blockJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)).symm
    _=blockJointNoLeadingSignedMass (m:=m) τ l s b (insert b R) kind n := by
      unfold blockJointNoLeadingSignedMass
      apply Finset.sum_congr rfl
      intro X hX
      unfold blockJointSelection singletonJointSelection
      rw [actualNoLaterSingletonIndicator_insert τ (setLength l b n) s b R (rawPairingEquiv τ l s b n X.val.1)]
      have hi:=noLaterSingleton_selected_chart_iff τ l s b X.val
      by_cases h : NoLaterSingleton τ l s b X.val
      · simp only [ite_eq_left h,ite_eq_left (hi.mp h)]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mpr hh)),mul_zero,zero_mul]
    _=_ := blockJointNoLeadingSignedMass_eq_actual τ l s b (insert b R) n kind

private theorem blockNoLeadingRowsSignedMass_singleton_step (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (hb : b ∉ R)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      ∑q : Fin (l b+1),(Nat.choose (l b) q.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(l b-q.val)*
        blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b q.val) s (insert b R) kind := by
  calc
    _=blockNoLeadingRowsSignedMass (m:=m) τ (setLength l b (l b)) s R kind := by rw [setLength_restore]
    _=blockJointNoLeadingSignedMass (m:=m) τ l s b R kind (l b) :=
      (blockJointNoLeadingSignedMass_eq_actual τ l s b R (l b) kind).symm
    _=∑q : Fin (l b+1),(Nat.choose (l b) q.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(l b-q.val)*
      blockJointReducedSignedMass (m:=m) τ l s b R kind q.val :=
      blockJointNoLeadingSignedMass_binomial τ l s b R hb kind (l b)
    _=_ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [blockJointReducedSignedMass_eq_actual_insert]

private theorem blockNoLeadingRowsSignedMass_singleton_transform (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (b : Copy J) (R : Finset (Copy J)) (hb : b ∉ R)
    (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) :
    blockNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      nativeForestTransform (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) b
        (fun L=>blockNoLeadingRowsSignedMass (m:=m) τ L s (insert b R) kind) l:=by
  rw [nativeForestTransform_geometric_eq_binomial]
  exact blockNoLeadingRowsSignedMass_singleton_step τ l s b R hb kind

private theorem blockNoLeadingRowsSignedMass_singleton_iterate (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List (Copy J)) (hn : bs.Nodup) (R : Finset (Copy J)) (hr : ∀b ∈ bs,b ∉ R) (l : Copy J  →  ℕ) :
    blockNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>blockNoLeadingRowsSignedMass (m:=m) τ L s (R ∪ bs.toFinset) kind) l:=by
  induction bs generalizing R l with
  | nil=>simp only [List.toFinset_nil,Finset.union_empty,nativeForestIterate]
  | cons b bs ih=>
    have hnod:=List.nodup_cons.mp hn
    have hb : b ∉ R:=hr b (by simp)
    have htail : ∀c ∈ bs,c ∉ insert b R:=by
      intro c hc hci
      rcases Finset.mem_insert.mp hci with hcb|hcR
      · subst c;exact hnod.1 hc
      · exact hr c (by simp [hc]) hcR
    have hset : insert b R ∪ bs.toFinset=R ∪ (b::bs).toFinset:=by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [blockNoLeadingRowsSignedMass_singleton_transform τ l s b R hb kind]
    change nativeForestTransform _ b _ l=nativeForestTransform _ b _ l
    unfold nativeForestTransform
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simpa only [hset] using ih hnod.2 (insert b R) htail (setLength l b q)

private theorem sum_actualSignedRootMass_eq_all_independent_gaps (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List (Copy J)) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (l : Copy J  →  ℕ) :
    (∑P : RawPairing τ l s,blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) bs
        (fun L=>blockNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  have hfun : (fun L=>blockNoLeadingSignedMass (m:=m) τ L s Finset.univ kind)=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>blockNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind):=by
    funext L
    have h:=blockNoLeadingRowsSignedMass_singleton_iterate (m:=m) τ s kind bs hn ∅
      (fun b _=>Finset.notMem_empty b) L
    simpa only [hall,Finset.empty_union,blockNoLeadingRowsSignedMass_empty] using h
  rw [sum_actualSignedRootMass_eq_all_native_forests τ s kind bs hn hall l,hfun]
  exact congrFun (nativeForestIterate_leading_singleton_comp d m bs hn _) l

theorem sum_block_actualSignedRootMass_eq_canonical_independent_gaps (τ : Copy J  →  FramedShape)
    (s : Copy J  →  Fin 2) (kind : Copy J  →  VerticalDiagonalMixedRootWick.RootKind d) (l : Copy J  →  ℕ) :
    (∑P : RawPairing τ l s,blockIndicator τ l s P*actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) (Finset.univ : Finset (Copy J)).toList
        (fun L=>blockNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  apply sum_actualSignedRootMass_eq_all_independent_gaps τ s kind
  · exact Finset.nodup_toList _
  · exact Finset.toList_toFinset _

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.BlockNative
