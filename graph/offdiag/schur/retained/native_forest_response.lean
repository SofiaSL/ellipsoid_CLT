import graph.offdiag.schur.retained.native_arm_transport
import graph.multi.walk.gap_no_leading
import graph.offdiag.schur.retained.lift_dimension_mass

/-! Exact signed finite-feature leading responses of the original retained
family. Previously parsed arms and the COMPUTED component selector survive
all subsequent parses. The local series is the true finite-label series;
its one-edge loop is 1-1/d. Original polynomial caps remain independent. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
open InitialWrapHermite OriginalEstimatesProof GramRankOne Polynomial
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels LeadingWordLabels)
variable {K d m : ℕ}

noncomputable local instance response94FlatRawFintype
    (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) : Fintype (FlatRaw τ l) := Fintype.ofFinite _
noncomputable local instance response94NativeRawFintype
    (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) (n : ℕ) :
    Fintype (NativeRaw τ l a n) := Fintype.ofFinite _

abbrev FlatWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (d m : ℕ) :=
  ΣP : FlatRaw τ l,ComponentPalette.SameRawLabels τ (LeftLength l) (RightLength l)
    (flatRawEquiv τ l P) d m

noncomputable def nativeFlatWordEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) : ActualWord τ l a n d m ≃ FlatWord τ (setLength l a n) d m :=
  Equiv.sigmaCongr (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n)
    (fun _=>Equiv.refl _)

def NoLeadingOn (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (S : Finset (ArmIndex K)) (P : FlatRaw τ l) : Prop :=
  ∀a∈S,MultiWalkSource.NoLeadingWalk (sourceDegree τ) l P a

noncomputable def componentCount (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (P : FlatRaw τ l) : ℕ :=
  Nat.card (ComponentPalette.Component τ (LeftLength l) (RightLength l) (flatRawEquiv τ l P))

def ResponseGate (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (S : Finset (ArmIndex K)) (G : ℕ) (P : FlatRaw τ l) : Prop :=
  NoLeadingOn τ l S P ∧ componentCount τ l P=G

abbrev ResponseWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (S : Finset (ArmIndex K)) (G d m : ℕ) :=
  {X : FlatWord τ l d m //ResponseGate τ l S G X.1}

/-- Each original copy has its two retained endpoint rows. No protected
extra Gram edge is added to the degree of the selected path. -/
def retainedEnergy (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) : ℕ :=
  (∑b : Fin K,((τ b).squares+2))+∑a,l a

noncomputable def retainedNormalizer (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (d : ℕ) : ℝ := (d : ℝ)⁻¹^(2*retainedEnergy τ l)

theorem retainedEnergy_eq_physicalRowCount (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :
    retainedEnergy τ l=Physical.physicalRowCount τ (LeftLength l) (RightLength l) := by
  unfold retainedEnergy Physical.physicalRowCount
  rw [Fintype.sum_sum_type]
  simp only [LeftLength,RightLength,Finset.sum_add_distrib]
  omega

/-- Under the actual original source grammar, this is precisely the
Gaussian slot normalizer of the unchanged original retained family. -/
theorem retainedNormalizer_eq_original_slots (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (hshape : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (τ b)) :
    retainedNormalizer τ l d=(d : ℝ)⁻¹^
      (Nat.card (ComponentPalette.Slot τ (LeftLength l) (RightLength l))/2) := by
  rw [Physical.slot_card τ (LeftLength l) (RightLength l) hshape]
  rw [show 4*Physical.physicalRowCount τ (LeftLength l) (RightLength l)/2=
    2*Physical.physicalRowCount τ (LeftLength l) (RightLength l) by omega]
  exact congrArg (fun n=>(d : ℝ)⁻¹^(2*n)) (retainedEnergy_eq_physicalRowCount τ l)

private theorem sum_setLength_add (l : ArmIndex K → ℕ) (a : ArmIndex K) (n t : ℕ) :
    (∑b,setLength l a (n+t) b)=(∑b,setLength l a n b)+t := by
  have hx : (∑b,setLength l a (n+t) b)=
      (∑b ∈ Finset.univ.erase a,l b)+(n+t) := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    rw [setLength_same]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    exact setLength_other l a b (n+t) (Finset.ne_of_mem_erase hb)
  have hy : (∑b,setLength l a n b)=(∑b ∈ Finset.univ.erase a,l b)+n := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    rw [setLength_same]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    exact setLength_other l a b n (Finset.ne_of_mem_erase hb)
  rw [hx,hy]
  omega

theorem retainedNormalizer_add (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n t : ℕ) :
    retainedNormalizer τ (setLength l a (n+t)) d=
      retainedNormalizer τ (setLength l a n) d*(d : ℝ)⁻¹^(2*t) := by
  unfold retainedNormalizer retainedEnergy
  rw [sum_setLength_add]
  rw [show 2*((∑b : Fin K,((τ b).squares+2))+((∑b,setLength l a n b)+t))=
    2*((∑b : Fin K,((τ b).squares+2))+(∑b,setLength l a n b))+2*t by omega,pow_add]

/-- The complete actual signed palette is summed before any absolute value. -/
noncomputable def retainedResponseMass (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (S : Finset (ArmIndex K)) (G d m : ℕ) : ℝ :=
  retainedNormalizer τ l d*∑X : ResponseWord τ l S G d m,
    ComponentPalette.projectorCoefficient Finset.univ X.val.2

private theorem sum_subtype_indicator {A : Type} [Fintype A] (p : A→ Prop)
    [DecidablePred p] (f : A→ℝ) :
    (∑x : {x //p x},f x.val)=∑x : A,if p x then f x else 0 := by
  have h:=Fintype.sum_subtype_add_sum_subtype p (fun x=>if p x then f x else 0)
  have hp (x : {x //p x}) : (if p x.val then f x.val else 0)=f x.val := ite_eq_left x.property
  have hn (x : {x //¬p x}) : (if p x.val then f x.val else 0)=0 := ite_eq_right x.property
  simp_rw [hp,hn] at h
  simpa only [Finset.sum_const_zero,add_zero] using h

/-- Identification with the actual fixed-raw signed palette used by the
computed physical/Euler bound. The filter is on that SAME original raw. -/
theorem retainedResponseMass_eq_actual_palette (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (S : Finset (ArmIndex K)) (G d m : ℕ) :
    retainedResponseMass τ l S G d m=
      ∑P : FlatRaw τ l,if ResponseGate τ l S G P then
        Physical.signedPaletteMass τ (LeftLength l) (RightLength l) (flatRawEquiv τ l P) d m else 0 := by
  have hs : (∑X : ResponseWord τ l S G d m,
      ComponentPalette.projectorCoefficient Finset.univ X.val.2)=
      ∑X : FlatWord τ l d m,if ResponseGate τ l S G X.1 then
        ComponentPalette.projectorCoefficient Finset.univ X.2 else 0 :=
    sum_subtype_indicator (fun X : FlatWord τ l d m=>ResponseGate τ l S G X.1)
      (fun X=>ComponentPalette.projectorCoefficient Finset.univ X.2)
  unfold retainedResponseMass
  rw [hs,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  by_cases h : ResponseGate τ l S G P
  · simp only [h,ite_true,Physical.signedPaletteMass,retainedNormalizer,
      retainedEnergy_eq_physicalRowCount]
  · simp only [h,ite_false,Finset.sum_const_zero,mul_zero]

private theorem rawCastLabelsEquiv_projector (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) {n n' : ℕ} (h:n=n')
    (P : NativeRaw τ l a n) (B : Finset (Fin K))
    (X : ActualLabels τ l a n' (rawLengthCast (retainedDegree τ l a) h P) d m) :
    ComponentPalette.projectorCoefficient B (rawCastLabelsEquiv τ l a h P X)=
      ComponentPalette.projectorCoefficient B X := by cases h;rfl

private theorem leadingWordActualLabelsEquiv_projector (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (n : ℕ) (p : Fin (n+1))
    (t : ℕ) (Q : GramRootedLeadingWord t) (P : NativeRaw τ l a n)
    (B : Finset (Fin K))
    (X : ActualLabels τ l a (n+t) (leadingRawGraft (retainedDegree τ l a) n p t Q P) d m) :
    ComponentPalette.projectorCoefficient B (leadingWordActualLabelsEquiv τ l a n p t Q P X).1=
      ComponentPalette.projectorCoefficient B X := by
  cases t with
  | zero=>exact rawCastLabelsEquiv_projector τ l a (Nat.add_zero n).symm P B X
  | succ t=>
      exact leadingActualNumericLabelsEquiv_projector τ l a p Q.val.1 Q.val.2.val
        (by omega) Q.property P B X

theorem gapActualLabelsEquiv_projector (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (g total n : ℕ) (hg:g ≤ n+1)
    (A : IndependentLeadingGapArray g total) (P : NativeRaw τ l a n)
    (B : Finset (Fin K)) (X : ActualLabels τ l a (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg A P) d m) :
    ComponentPalette.projectorCoefficient B (gapActualLabelsEquiv τ l a g total n hg A P X).1=
      ComponentPalette.projectorCoefficient B X := by
  induction g generalizing total n with
  | zero=>cases total with
    | zero=>exact rawCastLabelsEquiv_projector τ l a (Nat.add_zero n).symm P B X
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree τ l a) n p A.1.val A.2.1 P
    let hg' : g ≤ n+A.1.val+1:=by omega
    let R':=leadingRawGapArrayInsert (retainedDegree τ l a) g (total-A.1.val)
      (n+A.1.val) hg' A.2.2 R
    let Y:=rawCastLabelsEquiv τ l a
      (length_comp n total A.1.val (by have h:=A.1.isLt;omega)) R' X
    change ComponentPalette.projectorCoefficient B
      (leadingWordActualLabelsEquiv τ l a n p A.1.val A.2.1 P
        (gapActualLabelsEquiv τ l a g (total-A.1.val) (n+A.1.val) hg' A.2.2 R Y).1).1=_
    exact (leadingWordActualLabelsEquiv_projector τ l a n p A.1.val A.2.1 P B _).trans
      ((ih (total-A.1.val) (n+A.1.val) hg' A.2.2 R Y).trans
        (rawCastLabelsEquiv_projector τ l a _ R' B X))

theorem forestFiberEquiv_projector (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (Z : NativeForest τ l a N)
    (B : Finset (Fin K)) (X : ActualLabels τ l a N
      (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Z).val d m) :
    ComponentPalette.projectorCoefficient B (forestFiberEquiv τ l a N Z X).1=
      ComponentPalette.projectorCoefficient B X := by
  exact (gapActualLabelsEquiv_projector τ l a _ _ _ _ Z.2.1 Z.2.2.val.val B _).trans
    (rawCastLabelsEquiv_projector τ l a (nativeRawForestLengthEq N Z.1) _ B X)

private theorem selected_noLeading_iff (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (n : ℕ) (P : NativeRaw τ l a n)
    (hp : GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P) :
    MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P) a  ↔ 
      NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P hp :=
  (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff (sourceDegree τ) l a n P).trans
    (StationaryGramSource.IntrinsicLeading.noLeading_iff
      (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P hp)

abbrev ForestResponseWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (G d m : ℕ) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    ResponseWord τ (setLength l a q.val) (insert a S) G d m ×
      IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A

private abbrev FilteredForestWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (G d m : ℕ) :=
  {X : FactoredForestWord τ l a N d m //ResponseGate τ (setLength l a N) S G
    (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a N
      (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ X.1).val)}

private theorem raw_noLeading_transport (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (n : ℕ)
    (Q P : NativeRaw τ l a n) (hQP : Q=P)
    (hQ : GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Q)
    (hP : GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P)
    (hn : NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P hP) :
    NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Q hQ := by
  cases hQP
  exact hn

private theorem response_payload_congr (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (G : ℕ)
    (q : Fin (N+1)) (A : IndependentLeadingGapArray (q.val+1) (N-q.val))
    (F : IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A)
    (U V : FlatWord τ (setLength l a q.val) d m)
    (hU : ResponseGate τ (setLength l a q.val) (insert a S) G U.1)
    (hV : ResponseGate τ (setLength l a q.val) (insert a S) G V.1)
    (hUV : U=V) :
    (⟨q,A,⟨U,hU⟩,F⟩ : ForestResponseWord τ l a N S G d m)=⟨q,A,⟨V,hV⟩,F⟩ := by
  cases hUV
  rfl

private theorem forest_payload_congr (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (q : Fin (N+1))
    (A : IndependentLeadingGapArray (q.val+1) (N-q.val))
    (F : IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A)
    (U V : ActualWord τ l a q.val d m)
    (hU : GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ U.1)
    (hV : GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ V.1)
    (nU : NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ U.1 hU)
    (nV : NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ V.1 hV)
    (hUV : U=V) :
    (⟨⟨q,A,⟨⟨U.1,hU⟩,nU⟩⟩,U.2,F⟩ : FactoredForestWord τ l a N d m)=
      ⟨⟨q,A,⟨⟨V.1,hV⟩,nV⟩⟩,V.2,F⟩ := by
  cases hUV
  rfl

private noncomputable def forestResponseMetadataEquiv (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (ha:a∉S) (G : ℕ) :
    FilteredForestWord τ l a N S G d m ≃ ForestResponseWord τ l a N S G d m where
  toFun X:=
    let Z:=X.val.1
    let Y:=nativeFlatWordEquiv τ l a Z.1.val ⟨Z.2.2.val.val,X.val.2.1⟩
    ⟨Z.1,Z.2.1,⟨Y,⟨(by
      intro b hb
      rcases Finset.mem_insert.mp hb with hb|hb
      · subst b
        exact (selected_noLeading_iff τ l a Z.1.val Z.2.2.val.val Z.2.2.val.property).mpr Z.2.2.property
      · exact (nativeForest_noLeadingOn_iff τ l a S ha N Z).mp X.property.1 b hb),
        (by exact (nativeForest_component_card τ l a N Z).symm.trans X.property.2)⟩⟩,X.val.2.2⟩
  invFun X:=
    let Y:=(nativeFlatWordEquiv τ l a X.1.val).symm X.2.2.1.val
    let hp:=gramProper_of_actualLabels τ l a X.1.val Y.1 Y.2
    let hY : nativeFlatWordEquiv τ l a X.1.val Y=X.2.2.1.val :=
      (nativeFlatWordEquiv τ l a X.1.val).apply_symm_apply X.2.2.1.val
    let hraw : MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a X.1.val Y.1=
        X.2.2.1.val.1 := congrArg Sigma.fst hY
    let hn:= (selected_noLeading_iff τ l a X.1.val Y.1 hp).mp
      (Eq.mpr (congrArg (fun P : FlatRaw τ (setLength l a X.1.val)=>
        MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a X.1.val) P a) hraw)
          (X.2.2.1.property.1 a (Finset.mem_insert_self a S)))
    let Z : NativeForest τ l a N:=⟨X.1,X.2.1,⟨⟨Y.1,hp⟩,hn⟩⟩
    ⟨⟨Z,Y.2,X.2.2.2⟩,⟨(by
      apply (nativeForest_noLeadingOn_iff τ l a S ha N Z).mpr
      intro b hb
      exact Eq.mpr (congrArg (fun P : FlatRaw τ (setLength l a X.1.val)=>
        MultiWalkSource.NoLeadingWalk (sourceDegree τ) (setLength l a X.1.val) P b) hraw)
          (X.2.2.1.property.1 b (Finset.mem_insert_of_mem hb))),
        (by
          have hlo : componentCount τ (setLength l a X.1.val)
              (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a X.1.val Y.1)=G :=
            (congrArg (componentCount τ (setLength l a X.1.val)) hraw).trans X.2.2.1.property.2
          exact (nativeForest_component_card τ l a N Z).trans hlo)⟩⟩
  left_inv X:=by
    rcases X with ⟨⟨⟨q,A,⟨⟨P,hp⟩,hn⟩⟩,L,F⟩,h⟩
    let E:=nativeFlatWordEquiv τ l a q.val (d:=d) (m:=m)
    let T : ActualWord τ l a q.val d m:=E.symm (E ⟨P,L⟩)
    have hT : T=(⟨P,L⟩ : ActualWord τ l a q.val d m):=E.symm_apply_apply _
    let hpT:=gramProper_of_actualLabels τ l a q.val T.1 T.2
    have hnT : NoLeading (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ T.1 hpT :=
      raw_noLeading_transport τ l a q.val T.1 P (congrArg Sigma.fst hT) hpT hp hn
    have hpayload:=forest_payload_congr τ l a N q A F T ⟨P,L⟩ hpT hp hnT hn hT
    exact Subtype.ext hpayload
  right_inv X:=by
    rcases X with ⟨q,A,⟨Y,h⟩,F⟩
    let E:=nativeFlatWordEquiv τ l a q.val (d:=d) (m:=m)
    let T : ActualWord τ l a q.val d m:=E.symm Y
    have hround : E T=Y:=E.apply_symm_apply Y
    have hg : ResponseGate τ (setLength l a q.val) (insert a S) G (E T).1 :=
      Eq.mpr (congrArg (fun U : FlatWord τ (setLength l a q.val) d m=>
        ResponseGate τ (setLength l a q.val) (insert a S) G U.1) hround) h
    exact response_payload_congr τ l a N S G q A F (E T) Y hg h hround

/-- Complete numerical forest with the SAME actual component selector,
previous-arm gates, signed palette and selected residual NoLeading gate. -/
noncomputable def forestResponseWordEquiv (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (ha:a∉S) (G : ℕ) :
    ForestResponseWord τ l a N S G d m ≃ ResponseWord τ (setLength l a N) S G d m :=
  (forestResponseMetadataEquiv τ l a N S ha G).symm.trans
    (((factoredForestWordEquiv τ l a N).trans (nativeFlatWordEquiv τ l a N)).subtypeEquiv
      (fun _=>Iff.rfl))

theorem forestResponseWordEquiv_projector (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (ha:a∉S) (G : ℕ)
    (X : ForestResponseWord τ l a N S G d m) :
    ComponentPalette.projectorCoefficient Finset.univ
      (forestResponseWordEquiv τ l a N S ha G X).val.2=
      ComponentPalette.projectorCoefficient Finset.univ X.2.2.1.val.2 := by
  let Y:=(forestResponseMetadataEquiv τ l a N S ha G).symm X
  let Z:=Y.val.1
  let W:=(forestFiberEquiv τ l a N Z).symm Y.val.2
  have h:=forestFiberEquiv_projector τ l a N Z Finset.univ W
  have he : forestFiberEquiv τ l a N Z W=Y.val.2:=(forestFiberEquiv τ l a N Z).apply_symm_apply _
  rw [he] at h
  have hm : forestResponseMetadataEquiv τ l a N S ha G Y=X :=
    (forestResponseMetadataEquiv τ l a N S ha G).apply_symm_apply X
  have hm' := congrArg (fun T : ForestResponseWord τ l a N S G d m=>
    ComponentPalette.projectorCoefficient Finset.univ T.2.2.1.val.2) hm
  change ComponentPalette.projectorCoefficient Finset.univ W=_
  exact h.symm.trans hm' 

/-- Exact selected-arm response. There are q+1 rooted gaps, total N-q;
all Gaussian powers and the full signed exterior palette are retained. -/
theorem retainedResponseMass_eq_selected_forest (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) (S : Finset (ArmIndex K)) (ha:a∉S) (G : ℕ) :
    retainedResponseMass τ (setLength l a N) S G d m=
      ∑q : Fin (N+1),PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        retainedResponseMass τ (setLength l a q.val) (insert a S) G d m := by
  let E:=forestResponseWordEquiv τ l a N S ha G (d:=d) (m:=m)
  have hs:=E.sum_comp (fun X=>ComponentPalette.projectorCoefficient Finset.univ X.val.2)
  change (∑X : ForestResponseWord τ l a N S G d m,
      ComponentPalette.projectorCoefficient Finset.univ
        (forestResponseWordEquiv τ l a N S ha G X).val.2)=
      ∑X : ResponseWord τ (setLength l a N) S G d m,
        ComponentPalette.projectorCoefficient Finset.univ X.val.2 at hs
  simp_rw [forestResponseWordEquiv_projector] at hs
  unfold retainedResponseMass
  rw [←hs,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  have hN : retainedNormalizer τ (setLength l a N) d=
      retainedNormalizer τ (setLength l a q.val) d*(d : ℝ)⁻¹^(2*(N-q.val)) :=
    (congrArg (fun n=>retainedNormalizer τ (setLength l a n) d)
      (nativeRawForestLengthEq N q)).symm.trans (retainedNormalizer_add τ l a q.val (N-q.val))
  calc
    _=(∑A : IndependentLeadingGapArray (q.val+1) (N-q.val),
      (Nat.card (IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A) : ℝ)*
        (d : ℝ)⁻¹^(2*(N-q.val)))*
        (retainedNormalizer τ (setLength l a q.val) d*
          ∑X : ResponseWord τ (setLength l a q.val) (insert a S) G d m,
            ComponentPalette.projectorCoefficient Finset.univ X.val.2) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      have hconst (X : ResponseWord τ (setLength l a q.val) (insert a S) G d m) :
          (∑F : IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A,
            ComponentPalette.projectorCoefficient Finset.univ X.val.2)=
          (Nat.card (IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A) : ℝ)*
            ComponentPalette.projectorCoefficient Finset.univ X.val.2 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      rw [Fintype.sum_prod_type]
      simp_rw [hconst]
      rw [hN]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      ring
    _=_ := by rw [EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabels_normalized_sum]

/-- A concrete finite response, defined by successively parsing literal
arms. Its terminal mass has NoLeading on every arm actually parsed. -/
noncomputable def retainedForestResponse (τ : Fin K → FramedShape)
    (S : Finset (ArmIndex K)) (G d m : ℕ) :
    List (ArmIndex K) → (ArmIndex K → ℕ) → ℝ
  | [],l=>retainedResponseMass τ l S G d m
  | a::L,l=>∑q : Fin (l a+1),
      PowerSeries.coeff (l a-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        retainedForestResponse τ (insert a S) G d m L (setLength l a q.val)

private theorem setLength_self (l : ArmIndex K → ℕ) (a : ArmIndex K) :
    setLength l a (l a)=l := by funext b;simp only [setLength];split_ifs with h <;> simp_all

/-- Full finite all-arm family identity, proved from the actual selected
forest bijection and the exact other-arm gates; no preservation callback. -/
theorem retainedResponseMass_eq_forestResponse (τ : Fin K → FramedShape)
    (S : Finset (ArmIndex K)) (G d m : ℕ) (L : List (ArmIndex K))
    (hL:L.Nodup) (hS:∀a∈L,a∉S) (l : ArmIndex K → ℕ) :
    retainedResponseMass τ l S G d m=retainedForestResponse τ S G d m L l := by
  induction L generalizing S l with
  | nil=>rfl
  | cons a L ih=>
    rw [List.nodup_cons] at hL
    have ha:a∉S:=hS a (by simp)
    have hstep:=retainedResponseMass_eq_selected_forest τ l a (l a) S ha G (d:=d) (m:=m)
    rw [setLength_self] at hstep
    refine hstep.trans ?_
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun x=>PowerSeries.coeff (l a-q.val)
      ((gramLocalTreeWeightSeries d m)^(q.val+1))*x)
    apply ih (S:=insert a S) (l:=setLength l a q.val) hL.2
    intro b hb hbad
    rcases Finset.mem_insert.mp hbad with hba|hbs
    · exact hL.1 (hba ▸ hb)
    · exact hS b (by simp only [List.mem_cons];exact Or.inr hb) hbs

noncomputable def allArmOrder (K : ℕ) : List (ArmIndex K) :=
  (Finset.univ : Finset (ArmIndex K)).toList

theorem retainedResponseMass_eq_all_arm_forest (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (G d m : ℕ) :
    retainedResponseMass τ l ∅ G d m=
      retainedForestResponse τ ∅ G d m (allArmOrder K) l := by
  apply retainedResponseMass_eq_forestResponse
  · exact Finset.nodup_toList _
  · intro a _;simp

/-- Literal independent original polynomial caps and coefficients. -/
noncomputable def retainedRectangleMass (τ : Fin K → FramedShape)
    (p : Fin K → ℝ[X]) (R S : Fin K → ℕ) (G d m : ℕ) : ℝ :=
  ∑r : ∀b,Fin (R b),∑s : ∀b,Fin (S b),
    (∏b,(p b).coeff (r b).val*(p b).coeff (s b).val)*
      retainedResponseMass τ (Sum.elim (fun b=>(r b).val) (fun b=>(s b).val)) ∅ G d m

theorem retainedRectangleMass_eq_all_arm_forest (τ : Fin K → FramedShape)
    (p : Fin K → ℝ[X]) (R S : Fin K → ℕ) (G d m : ℕ) :
    retainedRectangleMass τ p R S G d m=
      ∑r : ∀b,Fin (R b),∑s : ∀b,Fin (S b),
        (∏b,(p b).coeff (r b).val*(p b).coeff (s b).val)*
          retainedForestResponse τ ∅ G d m (allArmOrder K)
            (Sum.elim (fun b=>(r b).val) (fun b=>(s b).val)) := by
  unfold retainedRectangleMass
  simp_rw [retainedResponseMass_eq_all_arm_forest]

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
