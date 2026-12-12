import graph.offdiag.schur.singleton.forest_signed_sum
import graph.offdiag.schur.singleton.joint_selection
import graph.offdiag.schur.actual.forest_iterate
import graph.finite.singleton_forest_transform
import graph.offdiag.schur.singleton.row_exclusion

/-!
# Reduced domain

This module collects the following parts, each in its own section:

- `forest_singleton_step`: One physical actual coupled Schur copy is resummed with every processed-copy predicate and every signed output root retained. The remaining word is genuinely NoLeading and has no later singleton in th
- `singleton_reduction_step`: A genuine one-copy scalar reduction on the SAME all-NoLeading raw word, retaining every already reduced row domain, every numerical label and every signed output coordinate. No independent decoder is 
- `gap_reduction`: Complete all-copy leading forests and singleton strips reduce the same original signed Schur family to its true common reduced domain. The whole independent MP gap coefficient is formed before any abs
- `reduced_domain`: The exact joint scalar residual domain really has BOTH structural properties required by the original continuation ledger. A literal one-edge loop is a genuine leading interval; all other singleton ro
-/

/-! ## `forest_singleton_step` -/

section

/-! One physical actual coupled Schur copy is resummed with every
processed-copy predicate and every signed output root retained. The
remaining word is genuinely NoLeading and has no later singleton in the
selected copy; its kernel is the complete MP gap, before absolute values. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

 theorem actualNoLeadingSignedMass_forest_singleton_step (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (S : Finset I) (hb : b ∉ S)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingSignedMass (m:=m) τ l s S kind=
      ∑n : Fin (l b+1),singletonSelectedReducedSignedMass (m:=m) τ l s b S kind n.val*
        PowerSeries.coeff (l b-n.val) ((gramIndependentGapWeightSeries d m)^(n.val+1)) := by
  rw [actualNoLeadingSignedMass_native_forest_step τ l s b S hb kind]
  have hq (q : Fin (l b+1)) :
      actualNoLeadingSignedMass (m:=m) τ (setLength l b q.val) s (insert b S) kind=
        singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind q.val := by
    rw [singletonSelectedNoLeadingSignedMass_eq_native]
    exact (selected_noLeading_sum_eq_actual_insert τ l s b S q.val kind).symm
  simp_rw [hq,singletonSelectedNoLeadingSignedMass_binomial τ l s b S hb kind]
  exact singletonForest_binomial_convolution d m (l b) (singletonSelectedReducedSignedMass (m:=m) τ l s b S kind)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `singleton_reduction_step` -/

section

/-! A genuine one-copy scalar reduction on the SAME all-NoLeading raw
word, retaining every already reduced row domain, every numerical label
and every signed output coordinate. No independent decoder is supplied. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance jointActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s) := Fintype.ofFinite _
noncomputable local instance jointNativeRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _
noncomputable local instance jointUpperWordFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance jointReducedWordFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n → NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n=>Z.val) h
  letI : Finite (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

noncomputable def actualNoLeadingRowsSignedMass (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (R : Finset I) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  ∑P : RawPairing τ l s,(actualNoLeadingIndicator τ l s Finset.univ P*
    actualNoLaterSingletonIndicator τ l s R P)*actualSignedRootMass (m:=m) τ l s P kind

 theorem actualNoLeadingRowsSignedMass_empty (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingRowsSignedMass (m:=m) τ l s ∅ kind=
      actualNoLeadingSignedMass (m:=m) τ l s Finset.univ kind := by
  simp [actualNoLeadingRowsSignedMass,actualNoLaterSingletonIndicator,ActualNoLaterSingletonOn,actualNoLeadingSignedMass]

private theorem jointIndicator_univ (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (P : RawPairing τ l s) :
    actualNoLeadingIndicator τ l s Finset.univ P=
      if ActualCopyNoLeadingRaw τ l s P b then actualNoLeadingIndicator τ l s (Finset.univ.erase b) P else 0 := by
  have h:=actualNoLeadingIndicator_insert τ l s b (Finset.univ.erase b) P
  simpa only [Finset.insert_erase (Finset.mem_univ b)] using h

 theorem singletonJointNoLeadingSignedMass_eq_native (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind n=
      ∑P : SingletonNativeNoLeadingRaw τ l s b n,
        (actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
          actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val))*
            nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind := by
  let E:=singletonNativeNoLeadingWordEquiv τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>singletonJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑Z,singletonJointSelection τ l s b R (E Z).val*properChartSignedWeight τ l s b kind (E Z).val)=
    singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind n at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P hP
  rw [nativeSignedRootMass_physical_normalization]
  change (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m,
    (actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
      actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val))*
        ((∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))))=_
  rw [←Finset.mul_sum,←Finset.sum_mul]

 theorem selected_joint_noLeading_sum_eq_actual (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : SingletonNativeNoLeadingRaw τ l s b n,
      (actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P.val.val)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val.val))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind)=
      actualNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s R kind := by
  let f : StationaryGramSource.RawPairing (retainedDegree τ l s b) n → ℝ:=fun P=>
    (actualNoLeadingIndicator τ (setLength l b n) s (Finset.univ.erase b) (rawPairingEquiv τ l s b n P)*
      actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P))*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind
  calc
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      if NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property then f P.val else 0 :=
      (sum_ite_eq_subtype_real
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property)
        (fun P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n=>f P.val)).symm
    _=∑P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n,
      (actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P.val)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P.val))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val kind := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [jointIndicator_univ τ (setLength l b n) s b (rawPairingEquiv τ l s b n P.val)]
      have hi : ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val) b ↔
          NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property :=
        (actualCopyNoLeadingRaw_selected_iff τ l s b n P.val).trans (proper_noLeading_forall_iff _ _ _ P)
      by_cases h : NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property
      · simp only [ite_eq_left h,ite_eq_left (hi.mpr h),f]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mp hh)),zero_mul]
    _=∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      (actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P)*
        actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P))*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind :=
      (sum_raw_weighted_nativeSignedRootMass_eq_proper (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n kind
        (fun P=>actualNoLeadingIndicator τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P)*
          actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n P))).symm
    _=_ := by
      unfold actualNoLeadingRowsSignedMass
      exact (sum_actualSignedRootMass_stationaryChart τ l s b n kind
        (fun P : RawPairing τ (setLength l b n) s=>actualNoLeadingIndicator τ (setLength l b n) s Finset.univ P*
          actualNoLaterSingletonIndicator τ (setLength l b n) s R P)).symm

 theorem singletonJointNoLeadingSignedMass_eq_actual (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind n=
      actualNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s R kind :=
  (singletonJointNoLeadingSignedMass_eq_native τ l s b R n kind).trans
    (selected_joint_noLeading_sum_eq_actual τ l s b R n kind)

noncomputable def singletonJointReducedPresentation (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n ≃
      {X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n // NoLaterSingleton τ l s b X.val} where
  toFun X:=⟨⟨X.val.val,X.property⟩,X.val.property⟩
  invFun X:=⟨⟨X.val.val,X.property⟩,X.val.property⟩
  left_inv X:=by rcases X with ⟨⟨X,hr⟩,hn⟩;rfl
  right_inv X:=by rcases X with ⟨⟨X,hn⟩,hr⟩;rfl

 theorem singletonJointReducedSignedMass_eq_actual_insert (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    singletonJointReducedSignedMass (m:=m) τ l s b R kind n=
      actualNoLeadingRowsSignedMass (m:=m) τ (setLength l b n) s (insert b R) kind := by
  let E:=singletonJointReducedPresentation τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>singletonJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val)
  change singletonJointReducedSignedMass (m:=m) τ l s b R kind n=
    ∑X : {X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n // NoLaterSingleton τ l s b X.val},
      singletonJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val at he
  rw [he]
  calc
    _=∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,
      if NoLaterSingleton τ l s b X.val then singletonJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val else 0 :=
      (sum_ite_eq_subtype_real (fun X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n=>NoLaterSingleton τ l s b X.val)
        (fun X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n=>singletonJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)).symm
    _=singletonJointNoLeadingSignedMass (m:=m) τ l s b (insert b R) kind n := by
      unfold singletonJointNoLeadingSignedMass
      apply Finset.sum_congr rfl
      intro X hX
      unfold singletonJointSelection
      rw [actualNoLaterSingletonIndicator_insert τ (setLength l b n) s b R (rawPairingEquiv τ l s b n X.val.1)]
      have hi:=noLaterSingleton_selected_chart_iff τ l s b X.val
      by_cases h : NoLaterSingleton τ l s b X.val
      · simp only [ite_eq_left h,ite_eq_left (hi.mp h)]
      · simp only [ite_eq_right h,ite_eq_right (fun hh=>h (hi.mpr hh)),mul_zero,zero_mul]
    _=_ := singletonJointNoLeadingSignedMass_eq_actual τ l s b (insert b R) n kind

 theorem actualNoLeadingRowsSignedMass_singleton_step (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (hb : b ∉ R)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      ∑q : Fin (l b+1),(Nat.choose (l b) q.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(l b-q.val)*
        actualNoLeadingRowsSignedMass (m:=m) τ (setLength l b q.val) s (insert b R) kind := by
  calc
    _=actualNoLeadingRowsSignedMass (m:=m) τ (setLength l b (l b)) s R kind := by rw [setLength_restore]
    _=singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind (l b) :=
      (singletonJointNoLeadingSignedMass_eq_actual τ l s b R (l b) kind).symm
    _=∑q : Fin (l b+1),(Nat.choose (l b) q.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(l b-q.val)*
      singletonJointReducedSignedMass (m:=m) τ l s b R kind q.val :=
      singletonJointNoLeadingSignedMass_binomial τ l s b R hb kind (l b)
    _=_ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [singletonJointReducedSignedMass_eq_actual_insert]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `gap_reduction` -/

section

/-! Complete all-copy leading forests and singleton strips reduce the
same original signed Schur family to its true common reduced domain.
The whole independent MP gap coefficient is formed before any abs. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
noncomputable local instance gapReductionActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s):=Fintype.ofFinite _

 theorem actualNoLeadingRowsSignedMass_singleton_transform (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (R : Finset I) (hb : b ∉ R)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      nativeForestTransform (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) b
        (fun L=>actualNoLeadingRowsSignedMass (m:=m) τ L s (insert b R) kind) l:=by
  rw [nativeForestTransform_geometric_eq_binomial]
  exact actualNoLeadingRowsSignedMass_singleton_step τ l s b R hb kind

 theorem actualNoLeadingRowsSignedMass_singleton_iterate (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List I) (hn : bs.Nodup) (R : Finset I) (hr : ∀b ∈ bs,b ∉ R) (l : I → ℕ) :
    actualNoLeadingRowsSignedMass (m:=m) τ l s R kind=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>actualNoLeadingRowsSignedMass (m:=m) τ L s (R ∪ bs.toFinset) kind) l:=by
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
    rw [actualNoLeadingRowsSignedMass_singleton_transform τ l s b R hb kind]
    change nativeForestTransform _ b _ l=nativeForestTransform _ b _ l
    unfold nativeForestTransform
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simpa only [hset] using ih hnod.2 (insert b R) htail (setLength l b q)

 theorem sum_actualSignedRootMass_eq_all_independent_gaps (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (bs : List I) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (l : I → ℕ) :
    (∑P : RawPairing τ l s,actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) bs
        (fun L=>actualNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  have hfun : (fun L=>actualNoLeadingSignedMass (m:=m) τ L s Finset.univ kind)=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>actualNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind):=by
    funext L
    have h:=actualNoLeadingRowsSignedMass_singleton_iterate (m:=m) τ s kind bs hn ∅
      (fun b _=>Finset.notMem_empty b) L
    simpa only [hall,Finset.empty_union,actualNoLeadingRowsSignedMass_empty] using h
  rw [sum_actualSignedRootMass_eq_all_native_forests τ s kind bs hn hall l,hfun]
  exact congrFun (nativeForestIterate_leading_singleton_comp d m bs hn _) l

 theorem sum_actualSignedRootMass_eq_canonical_independent_gaps (τ : I → FramedShape)
    (s : I → Fin 2) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) (l : I → ℕ) :
    (∑P : RawPairing τ l s,actualSignedRootMass (m:=m) τ l s P kind)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) (Finset.univ : Finset I).toList
        (fun L=>actualNoLeadingRowsSignedMass (m:=m) τ L s Finset.univ kind) l:=by
  apply sum_actualSignedRootMass_eq_all_independent_gaps τ s kind
  · exact Finset.nodup_toList _
  · exact Finset.toList_toFinset _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `reduced_domain` -/

section

/-! The exact joint scalar residual domain really has BOTH structural
properties required by the original continuation ledger. A literal
one-edge loop is a genuine leading interval; all other singleton rows
are excluded by the true source/output factors or the actual row selector. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite HorizontalSpaceSupport StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

 omit [Fintype I] in
 theorem actual_singleEdge_closed_of_loop (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (b : I) (e : Fin (l b)) (hloop : GramInternalLoop τ l s P b e) :
    Closed (retainedDegree τ l s b) (singleEdgeSite e) ((actualCopyRawEquiv τ l s b).symm P) := by
  let Q:=(actualCopyRawEquiv τ l s b).symm P
  have hP : actualCopyRawEquiv τ l s b Q=P := (actualCopyRawEquiv τ l s b).apply_symm_apply P
  have he (j : Fin (singleEdgeSite e).length) : edge (singleEdgeSite e) j=e := by
    apply Fin.ext
    change e.val+j.val=e.val
    have hj:=j.isLt
    have hL:=singleEdgeSite_length e
    omega
  have hc (u : Fin 4) : ∃v : Fin 4,P.val (actualGramSlot τ l s b e u)=actualGramSlot τ l s b e v := by
    fin_cases u
    · exact ⟨2,hloop 0 0⟩
    · exact ⟨3,hloop 1 0⟩
    · exact ⟨0,hloop 0 1⟩
    · exact ⟨1,hloop 1 1⟩
  intro z
  obtain ⟨v,hv⟩:=hc z.1.2
  refine ⟨⟨(z.1.1,v),0⟩,?_⟩
  apply (actualCopySlots τ l s b).injective
  have hm:=actualCopyRawEquiv_mate τ l s b Q (slot (retainedDegree τ l s b) (singleEdgeSite e) z)
  rw [hP] at hm
  rw [←hm,actualCopySlots_interval,actualCopySlots_interval]
  change actualGramSlot τ l s b (edge (singleEdgeSite e) z.1.1) v=
    P.val (actualGramSlot τ l s b (edge (singleEdgeSite e) z.1.1) z.1.2)
  rw [he]
  exact hv.symm

 theorem GeneratedLabels.no_gramInternalLoop_of_noLeading (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m)
    (hNL : ActualNoLeadingOn τ l s Finset.univ P) :
    ∀b (e : Fin (l b)),¬GramInternalLoop τ l s P b e := by
  intro b e hl
  let hp:=GeneratedLabels.actualCopyProper τ l s P X b
  exact hNL b (Finset.mem_univ b) hp (singleEdgeSite e)
    (singleEdge_leading_of_closed (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ e
      ((actualCopyRawEquiv τ l s b).symm P) hp (actual_singleEdge_closed_of_loop τ l s P b e hl))

 theorem GeneratedLabels.noSingletonPhysicalRows_of_rows_domain (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hR : ActualNoLaterSingletonOn τ l s Finset.univ P) :
    NoSingletonPhysicalRows τ l s P := by
  let Z:=X.toNumeric
  exact noSingletonPhysicalRows_of_no_later_singletons τ l Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles
    (fun b=>(s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct (fun b q=>hR b (Finset.mem_univ b) q)

 theorem GeneratedLabels.common_reduced_domain (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hNL : ActualNoLeadingOn τ l s Finset.univ P)
    (hR : ActualNoLaterSingletonOn τ l s Finset.univ P) :
    NoSingletonPhysicalRows τ l s P ∧ ∀b (e : Fin (l b)),¬GramInternalLoop τ l s P b e :=
  ⟨GeneratedLabels.noSingletonPhysicalRows_of_rows_domain τ l s P X hshape hR,
    GeneratedLabels.no_gramInternalLoop_of_noLeading τ l s P X hNL⟩

 theorem GeneratedLabels.common_reduced_continuation_le (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hNL : ActualNoLeadingOn τ l s Finset.univ P)
    (hR : ActualNoLaterSingletonOn τ l s Finset.univ P) (q : ℕ) (hcopies : Fintype.card I=2*q) :
    2*(quotientContinuationCost (rowSetoid τ l s P) : ℤ)+(quotientContinuationCost (circleSetoid τ l s P) : ℤ) ≤
      62*(mixedRawDimensionDeficit τ l s P+(q : ℤ)) := by
  let Z:=X.toNumeric
  obtain ⟨hr,hl⟩:=GeneratedLabels.common_reduced_domain τ l s P X hshape hNL hR
  exact mixed_reduced_continuation_le_sixty_two_excess τ l s Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles
    Z.rootCircle Z.pairing hshape Z.gram_distinct hr hl q hcopies

 theorem GeneratedLabels.common_tracefree_reduced_continuation_le (τ : I → FramedShape) (l : I → ℕ)
    (P : RawPairing τ l (fun _=>0)) (X : GeneratedLabels τ l (fun _=>0) P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hNL : ActualNoLeadingOn τ l (fun _=>0) Finset.univ P)
    (hR : ActualNoLaterSingletonOn τ l (fun _=>0) Finset.univ P) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) P) :
    2*(quotientContinuationCost (rowSetoid τ l (fun _=>0) P) : ℤ)+
      (quotientContinuationCost (circleSetoid τ l (fun _=>0) P) : ℤ) ≤
        22*(generatedComponentDeficit τ l (fun _=>0) P-(q : ℤ)-1) := by
  let Z:=X.toNumeric
  obtain ⟨hr,hl⟩:=GeneratedLabels.common_reduced_domain τ l (fun _=>0) P X hshape hNL hR
  exact tracefree_reduced_continuation_le_twenty_two_excess τ l Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles
    Z.rootCircle Z.pairing hshape Z.gram_distinct hr hl q hcopies hP

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
