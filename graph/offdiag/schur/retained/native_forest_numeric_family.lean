import graph.offdiag.schur.retained.native_path_chart
import graph.vertical.root.pair.native.leading_label_weights
import graph.offdiag.gram.one_edge_loop_weight
import graph.offdiag.schur.retained.lift_dimension_mass

/-! Full numerical native-forest fibers for one selected arm of the ACTUAL
retained rectangle. Only the selected length changes. Original source
embeddings, cyclic output queries and both signed middle labels remain in
the old factor. The true rooted loop weight is 1-1/d. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
open InitialWrapHermite OriginalEstimatesProof GramRankOne Polynomial
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (RootedIntervalLabels IndependentLeadingGapArray IndependentLeadingGapLabels
    LeadingWordLabels rootedIntervalLabels_card oldEdge newEdge edgeEquiv)
variable {K n t d m : ℕ}

noncomputable def circleForward (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle τ l a) n → FlatCircle τ (setLength l a n)
  | .inl (.inl c)=>.inl c
  | .inl (.inr ⟨b,(e,u)⟩)=>.inr ⟨b.val,(⟨e.val,by
      simpa only [setLength_other l a b.val n b.property] using e.isLt⟩,u)⟩
  | .inr (e,u)=>.inr ⟨a,(⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u)⟩
noncomputable def circleBackward (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) :
    FlatCircle τ (setLength l a n) → StationaryGramSource.PhysicalCircle (RetainedCircle τ l a) n
  | .inl c=>.inl (.inl c)
  | .inr ⟨b,(e,u)⟩=>if hb : b=a then .inr (⟨e.val,by simpa [setLength,hb] using e.isLt⟩,u)
      else .inl (.inr ⟨⟨b,hb⟩,(⟨e.val,by simpa [setLength,hb] using e.isLt⟩,u)⟩)
noncomputable def circleChart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle τ l a) n ≃ FlatCircle τ (setLength l a n) where
  toFun:=circleForward τ l a n
  invFun:=circleBackward τ l a n
  left_inv q:=by
    cases q with
    | inl q=>cases q with
      | inl c=>rfl
      | inr q=>
        rcases q with ⟨b,e,u⟩
        simp only [circleForward,circleBackward,dite_eq_right b.property]
    | inr q=>
      rcases q with ⟨e,u⟩
      simp [circleForward,circleBackward]
  right_inv q:=by
    rcases q with c|⟨b,e,u⟩
    · rfl
    · by_cases hb : b=a
      · subst b;simp [circleForward,circleBackward]
      · simp only [circleForward,circleBackward,dite_eq_right hb]

theorem factorCircle_chart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (f : StationaryGramSource.Factor (RetainedFactor τ l a) n) :
    circleChart τ l a n (StationaryGramSource.factorCircle (retainedFactorCircle τ l a) n f)=
      factorCircle τ (setLength l a n) (MultiWalkSource.OpenClean.factorEquiv l a n f) := by
  cases f with
  | inr f=>rcases f with ⟨e,u⟩;fin_cases u <;> rfl
  | inl f=>cases f with
    | inl f=>rfl
    | inr f=>
      rcases f with ⟨b,e,u⟩
      by_cases hb : b=a
      · exact False.elim (by simpa [setLength,hb] using e.isLt)
      · simp only [StationaryGramSource.factorCircle,retainedFactorCircle,dite_eq_right hb,circleChart,
          Equiv.coe_fn_mk,circleForward,MultiWalkSource.OpenClean.factorEquiv,MultiWalkSource.OpenClean.factorForward,factorCircle]
        fin_cases u <;> rfl

abbrev ChartLabels (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) (P : NativeRaw τ l a n) (d m : ℕ) :=
  StationaryGramSource.NumericalLabels (retainedDegree τ l a) (retainedAttachment τ l a)
    (retainedFactorCircle τ l a) ⊥ n P d m

/-- All original injection and inequality gates, in the computed chart. -/
structure ChartAdmissible (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) (P : NativeRaw τ l a n) (X : ChartLabels τ l a n P d m) : Prop where
  sourceRow_injective : ∀b,Function.Injective (fun q : Fin (τ b).squares=>
    X.1 (Quotient.mk _ (.inl (.inl ⟨b,q⟩))))
  sourceCircle_injective : ∀b,Function.Injective (fun c : Fin ((τ b).interior+2)=>
    X.2 (Quotient.mk _ (.inl (.inl (.inr (.inr ⟨b,c⟩))))))
  query_distinct : ∀b,
    X.2 (Quotient.mk _ (.inl (.inl (.inl b)))) ≠ 
      X.2 (Quotient.mk _ (.inl (.inl (.inl (nextIndex b)))))
  otherGram_distinct : ∀b : {b : ArmIndex K // b ≠ a},∀e : Fin (l b.val),
    X.2 (Quotient.mk _ (.inl (.inr ⟨b,(e,0)⟩))) ≠ 
      X.2 (Quotient.mk _ (.inl (.inr ⟨b,(e,1)⟩)))
  selectedGram_distinct : ∀e : Fin n,
    X.2 (Quotient.mk _ (.inr (e,0))) ≠ X.2 (Quotient.mk _ (.inr (e,1)))

abbrev AdmissibleLabels (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) (P : NativeRaw τ l a n) (d m : ℕ) :=
  {X : ChartLabels τ l a n P d m //ChartAdmissible τ l a n P X}

section NumericChart
variable (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
  (n : ℕ) (P : NativeRaw τ l a n)
local notation "PL" => MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P
local notation "RE" => MultiWalkSource.OpenClean.rowEquiv (R:=SourceRow τ) l a n
local notation "CE" => circleChart τ l a n

private theorem physical_row_kernel (X : PhysicalLabels τ (setLength l a n) PL d m) :
    StationaryGramSource.rowSetoid (retainedDegree τ l a) (retainedAttachment τ l a) n P  ≤ 
      Setoid.ker (X.row ∘ RE) := by
  apply Setoid.eqvGen_le
  intro q r h
  cases h with
  | mate z=>
    let P' : StationaryGramSource.RawPairing
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n:=P
    let z' : GlobalSlots (StationaryGramSource.degree
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n):=z
    have hm:=MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a n P' z'
    have hp:=congrArg Prod.fst
      (X.preserving (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n z'))
    have ht:=(congrArg (fun w=>X.row (MultiWalkSource.factorRow (sourceAttachment τ)
      (setLength l a n) w.1)) hm).symm.trans hp
    exact (congrArg X.row (MultiWalkSource.OpenClean.factorRow_chart
      (sourceAttachment τ) l a n (P'.val z').1)).trans
        (ht.trans (congrArg X.row (MultiWalkSource.OpenClean.factorRow_chart
          (sourceAttachment τ) l a n z'.1)).symm)

private theorem physical_circle_kernel (X : PhysicalLabels τ (setLength l a n) PL d m) :
    StationaryGramSource.circleSetoid (retainedDegree τ l a) (retainedFactorCircle τ l a) n ⊥ P  ≤ 
      Setoid.ker (X.circle ∘ CE) := by
  apply Setoid.eqvGen_le
  intro q r h
  cases h with
  | mate z=>
    let P' : StationaryGramSource.RawPairing
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n:=P
    let z' : GlobalSlots (StationaryGramSource.degree
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n):=z
    have hm:=MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a n P' z'
    have hp:=congrArg Prod.snd
      (X.preserving (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n z'))
    have ht:=(congrArg (fun w=>X.circle (factorCircle τ (setLength l a n) w.1)) hm).symm.trans hp
    exact (congrArg X.circle (factorCircle_chart τ l a n (P'.val z').1)).trans
      (ht.trans (congrArg X.circle (factorCircle_chart τ l a n z'.1)).symm)
  | retained c c' h=>
    change c=c' at h
    subst c'
    rfl

noncomputable def physicalToChart (X : PhysicalLabels τ (setLength l a n) PL d m) :
    AdmissibleLabels τ l a n P d m := by
  let Y : ChartLabels τ l a n P d m := (
    Quotient.lift (X.row ∘ RE) (fun _ _ h=>physical_row_kernel τ l a n P X h),
    Quotient.lift (X.circle ∘ CE) (fun _ _ h=>physical_circle_kernel τ l a n P X h))
  refine ⟨Y,?_⟩
  constructor
  · exact X.admissible.sourceRow_injective
  · exact X.admissible.sourceCircle_injective
  · exact X.admissible.query_distinct
  · intro b e
    exact X.admissible.gram_distinct b.val ⟨e.val,by
      simpa only [setLength_other l a b.val n b.property] using e.isLt⟩
  · intro e
    exact X.admissible.gram_distinct a ⟨e.val,by simpa only [setLength_same] using e.isLt⟩

noncomputable def chartToPhysical (X : AdmissibleLabels τ l a n P d m) :
    PhysicalLabels τ (setLength l a n) PL d m where
  row q:=X.val.1 (Quotient.mk _ ((RE).symm q))
  circle c:=X.val.2 (Quotient.mk _ ((CE).symm c))
  admissible:=by
    constructor
    · exact X.property.sourceRow_injective
    · exact X.property.sourceCircle_injective
    · exact X.property.query_distinct
    · intro b e
      by_cases hb : b=a
      · subst b
        simpa [circleChart,circleBackward] using
          X.property.selectedGram_distinct ⟨e.val,by simpa only [setLength_same] using e.isLt⟩
      · simpa [circleChart,circleBackward,hb] using
          X.property.otherGram_distinct ⟨b,hb⟩ ⟨e.val,by
            simpa only [setLength_other l a b n hb] using e.isLt⟩
  preserving:=by
    intro z
    obtain ⟨z,rfl⟩:=(MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n).surjective z
    let P' : StationaryGramSource.RawPairing
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n:=P
    let ev : GlobalSlots (MultiWalkSource.degree (sourceDegree τ) (setLength l a n)) → Fin m×Fin d:=
      fun w=>(X.val.1 (Quotient.mk _ ((RE).symm
        (MultiWalkSource.factorRow (sourceAttachment τ) (setLength l a n) w.1))),
        X.val.2 (Quotient.mk _ ((CE).symm (factorCircle τ (setLength l a n) w.1))))
    have hv (w : GlobalSlots (StationaryGramSource.degree
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n)) :
        ev (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n w)=
          (X.val.1 (Quotient.mk _ (StationaryGramSource.factorRow (retainedAttachment τ l a) n w.1)),
            X.val.2 (Quotient.mk _ (StationaryGramSource.factorCircle (retainedFactorCircle τ l a) n w.1))) := by
      apply Prod.ext
      · have h:=congrArg (RE).symm (MultiWalkSource.OpenClean.factorRow_chart
          (sourceAttachment τ) l a n w.1)
        have hh:=h.symm.trans ((RE).symm_apply_apply _)
        exact congrArg (fun q=>X.val.1 (Quotient.mk _ q)) hh
      · have h:=congrArg (CE).symm (factorCircle_chart τ l a n w.1)
        have hh:=h.symm.trans ((CE).symm_apply_apply _)
        exact congrArg (fun c=>X.val.2 (Quotient.mk _ c)) hh
    have hm:=MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a n P' z
    have hn : ev (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n (P'.val z))=
        ev (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n z) :=
      (hv (P'.val z)).trans ((Prod.ext
        (congrArg X.val.1 (Quotient.sound (StationaryGramSource.rowSetoid_mate _ _ _ P z)))
        (congrArg X.val.2 (Quotient.sound (StationaryGramSource.circleSetoid_mate _ _ _ _ P z)))).trans
          (hv z).symm)
    exact (congrArg ev hm).trans hn

noncomputable def chartPhysicalEquiv :
    AdmissibleLabels τ l a n P d m ≃ PhysicalLabels τ (setLength l a n) PL d m where
  toFun:=chartToPhysical τ l a n P
  invFun:=physicalToChart τ l a n P
  left_inv X:=by
    apply Subtype.ext
    apply Prod.ext
    · funext q
      induction q using Quotient.inductionOn with
      | h q=>
        change X.val.1 (Quotient.mk _ ((RE).symm (RE q)))=X.val.1 (Quotient.mk _ q)
        rw [Equiv.symm_apply_apply]
    · funext c
      induction c using Quotient.inductionOn with
      | h c=>
        change X.val.2 (Quotient.mk _ ((CE).symm (CE c)))=X.val.2 (Quotient.mk _ c)
        rw [Equiv.symm_apply_apply]
  right_inv X:=by
    apply PhysicalLabels.ext
    · funext q
      change X.row (RE ((RE).symm q))=X.row q
      rw [Equiv.apply_symm_apply]
    · funext c
      change X.circle (CE ((CE).symm c))=X.circle c
      rw [Equiv.apply_symm_apply]

/-- Full actual original-data fiber, not a selected image or injection. -/
noncomputable def actualNumericLabelsEquiv :
    ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
      (rawChart τ l a n P) d m ≃ AdmissibleLabels τ l a n P d m :=
  (physicalLabelsEquiv τ (setLength l a n) PL).trans (chartPhysicalEquiv τ l a n P).symm

/-- Actual numerical properness itself supplies the native raw gate. -/
theorem gramProper_of_actualLabels
    (X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
      (rawChart τ l a n P) d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ P :=
  StationaryGramSource.LeadingInterval.gramProper_of_label_distinct _ _ _ P (actualNumericLabelsEquiv τ l a n P X).val.2
    (actualNumericLabelsEquiv τ l a n P X).property.selectedGram_distinct

theorem actualNumericLabelsEquiv_circle
    (X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n))
      (RightLength (setLength l a n)) (rawChart τ l a n P) d m)
    (c : StationaryGramSource.PhysicalCircle (RetainedCircle τ l a) n) :
    (actualNumericLabelsEquiv τ l a n P X).val.2 (Quotient.mk _ c)=
      dataCircle τ (setLength l a n) X.data X.query (circleChart τ l a n c) := rfl

theorem actualNumericLabelsEquiv_symm_circle
    (X : AdmissibleLabels τ l a n P d m) (c : FlatCircle τ (setLength l a n)) :
    dataCircle τ (setLength l a n) ((actualNumericLabelsEquiv τ l a n P).symm X).data
      ((actualNumericLabelsEquiv τ l a n P).symm X).query c=
      X.val.2 (Quotient.mk _ ((circleChart τ l a n).symm c)) := by
  change dataCircle τ (setLength l a n) (physicalData (chartToPhysical τ l a n P X))
    (physicalQuery (chartToPhysical τ l a n P X)) c=(chartToPhysical τ l a n P X).circle c
  exact physicalData_circle (chartToPhysical τ l a n P X) c

end NumericChart

section LeadingProduct
variable (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (hδ : gramDimensionDeficit g=0) (P : NativeRaw τ l a n)
local notation "D" => retainedDegree τ l a
local notation "A" => retainedAttachment τ l a
local notation "C" => retainedFactorCircle τ l a

theorem splitChartAdmissible_iff
    (X : ChartLabels τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P) d m) :
    ChartAdmissible τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P) X  ↔ 
      ChartAdmissible τ l a n P (StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P X).old ∧
      ∀e : Fin t,(StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P X).circle
        (Quotient.mk _ (e,0)) ≠ (StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P X).circle
          (Quotient.mk _ (e,1)) := by
  let Y:=StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P X
  have hr (q : RetainedRow τ l a) : Y.old.1 (Quotient.mk _ (.inl q))=
      X.1 (Quotient.mk _ (.inl q)):=StationaryGramSource.splitNumericalLabels_old_row _ _ _ _ p g W ht hδ P X (.inl q)
  have hc (q : RetainedCircle τ l a) : Y.old.2 (Quotient.mk _ (.inl q))=
      X.2 (Quotient.mk _ (.inl q)):=StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hδ P X (.inl q)
  have ho (e : Fin n) (u : Fin 2) : Y.old.2 (Quotient.mk _ (.inr (e,u)))=
      X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,u))):=
    StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hδ P X (.inr (e,u))
  have hn (e : Fin t) (u : Fin 2) : Y.circle (Quotient.mk _ (e,u))=
      X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,u))):=
    StationaryGramSource.splitNumericalLabels_interval_circle _ _ _ _ p g W ht hδ P X (e,u)
  change ChartAdmissible τ l a (n+t) _ X  ↔  ChartAdmissible τ l a n P Y.old ∧
    ∀e : Fin t,Y.circle (Quotient.mk _ (e,0)) ≠ Y.circle (Quotient.mk _ (e,1))
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro b q r he;apply h.sourceRow_injective b;simpa only [hr] using he
    · intro b q r he;apply h.sourceCircle_injective b;simpa only [hc] using he
    · intro b;simpa only [hc] using h.query_distinct b
    · intro b e;simpa only [hc] using h.otherGram_distinct b e
    · intro e;rw [ho,ho];exact h.selectedGram_distinct _
    · intro e;rw [hn,hn];exact h.selectedGram_distinct _
  · rintro ⟨h,hnew⟩
    constructor
    · intro b q r he;apply h.sourceRow_injective b;simpa only [hr] using he
    · intro b q r he;apply h.sourceCircle_injective b;simpa only [hc] using he
    · intro b;have hb:=h.query_distinct b;simpa only [hc] using hb
    · intro b e;have hb:=h.otherGram_distinct b e;simpa only [hc] using hb
    · intro e
      obtain ⟨e,rfl⟩:=(edgeEquiv (t:=t) p).surjective e
      cases e with
      | inl e=>simpa [ho,edgeEquiv,VerticalRootPairGramWick.FreeInterval.edgeMap] using h.selectedGram_distinct e
      | inr e=>simpa [hn,edgeEquiv,VerticalRootPairGramWick.FreeInterval.edgeMap] using hnew e

abbrev LeadingAdmissibleLabels :=
  {Y : StationaryGramSource.LeadingNumericalLabels D A C ⊥ p g W ht P (d:=d) (m:=m) //
    ChartAdmissible τ l a n P Y.old ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0)) ≠ Y.circle (Quotient.mk _ (e,1))}

noncomputable def leadingRootedLabelsEquiv :
    LeadingAdmissibleLabels τ l a p g W ht P (d:=d) (m:=m) ≃
      AdmissibleLabels τ l a n P d m × RootedIntervalLabels g W ht d m where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(fun q=>Y.val.row q.val,⟨Y.val.circle,Y.property.2⟩))
  invFun Y:=⟨{
    old:=Y.1.val
    row:=fun q=>if h:q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
      Y.1.val.1 (StationaryGramSource.oldRowRoot D A p P) else Y.2.1 ⟨q,h⟩
    circle:=Y.2.2.val
    root:=by simp },Y.1.property,Y.2.2.property⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryGramSource.LeadingNumericalLabels.ext
    · rfl
    · funext q
      change (if h:q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then Y.val.old.1 (StationaryGramSource.oldRowRoot D A p P)
        else Y.val.row q)=Y.val.row q
      by_cases hq:q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht
      · subst q;simp only [dite_eq_ite,ite_true];exact Y.val.root
      · simp only [dite_eq_right hq]
    · rfl
  right_inv Y:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext q
        change (if h:q.val=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then Y.1.val.1 (StationaryGramSource.oldRowRoot D A p P)
          else Y.2.1 ⟨q.val,h⟩)=Y.2.1 q
        have hq : q.val≠EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht := by
          simpa only [EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot,
            VerticalRootPairGramWick.FreeInterval.localRowRoot] using q.property
        simp only [dite_eq_right hq]
      · rfl

noncomputable def leadingActualNumericLabelsEquiv :
    ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t))) (RightLength (setLength l a (n+t)))
      (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m ≃
      ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
        (rawChart τ l a n P) d m × RootedIntervalLabels g W ht d m :=
  (actualNumericLabelsEquiv τ l a (n+t) _).trans
    (((StationaryGramSource.leadingNumericalLabelsEquiv D A C ⊥ p g W ht hδ P).subtypeEquiv
      (fun X=>splitChartAdmissible_iff τ l a p g W ht hδ P X)).trans
        ((leadingRootedLabelsEquiv τ l a p g W ht P).trans
          (Equiv.prodCongr (actualNumericLabelsEquiv τ l a n P).symm (Equiv.refl _))))

/-- Retained coordinate labels are EXACT point evaluations of the old word.
This includes every cyclic query and both middle labels. -/
theorem leadingActualNumericLabelsEquiv_retained_circle
    (X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t))) (RightLength (setLength l a (n+t)))
      (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m)
    (c : FixedCircle τ) :
    dataCircle τ (setLength l a n) (leadingActualNumericLabelsEquiv τ l a p g W ht hδ P X).1.data
      (leadingActualNumericLabelsEquiv τ l a p g W ht hδ P X).1.query (.inl c)=
    dataCircle τ (setLength l a (n+t)) X.data X.query (.inl c) := by
  let Y:=StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P
    (actualNumericLabelsEquiv τ l a (n+t) _ X).val
  let O : AdmissibleLabels τ l a n P d m:=⟨Y.old,
    ((splitChartAdmissible_iff τ l a p g W ht hδ P _).mp
      (actualNumericLabelsEquiv τ l a (n+t) _ X).property).1⟩
  have hw : (leadingActualNumericLabelsEquiv τ l a p g W ht hδ P X).1=
      (actualNumericLabelsEquiv τ l a n P).symm O := rfl
  rw [hw,actualNumericLabelsEquiv_symm_circle]
  change (StationaryGramSource.splitNumericalLabels D A C ⊥ p g W ht hδ P
    (actualNumericLabelsEquiv τ l a (n+t) _ X).val).old.2
      (Quotient.mk _ (.inl (.inl c)))=_
  rw [StationaryGramSource.splitNumericalLabels_old_circle,actualNumericLabelsEquiv_circle]
  rfl

/-- The complete signed middle projector stays in the actual old palette. -/
theorem leadingActualNumericLabelsEquiv_projector (B : Finset (Fin K))
    (X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t)))
      (RightLength (setLength l a (n+t)))
      (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m) :
    ComponentPalette.projectorCoefficient B
      (leadingActualNumericLabelsEquiv τ l a p g W ht hδ P X).1=
        ComponentPalette.projectorCoefficient B X := by
  apply Finset.prod_congr rfl
  intro b _
  have h0:=leadingActualNumericLabelsEquiv_retained_circle τ l a p g W ht hδ P X
    (.inr (.inl (b,0)))
  have h1:=leadingActualNumericLabelsEquiv_retained_circle τ l a p g W ht hδ P X
    (.inr (.inl (b,1)))
  simp only [dataCircle,ite_true] at h0
  simp only [dataCircle,show (1 : Fin 2) ≠ 0 by decide,ite_false] at h1
  exact congrArg₂ traceFreeDiagonalWeight h0 h1

include hδ in
/-- Reindex the full signed palette BEFORE taking an absolute value. -/
theorem leading_normalized_projector_sum (B : Finset (Fin K)) (N : ℕ) :
    (∑X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t)))
      (RightLength (setLength l a (n+t)))
      (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m,
        ComponentPalette.projectorCoefficient B X)*(d : ℝ)⁻¹^(2*(N+t))=
      gramRootedGeneratedColorWeight W.val ht d m*
        ((∑X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n))
          (RightLength (setLength l a n)) (rawChart τ l a n P) d m,
            ComponentPalette.projectorCoefficient B X)*(d : ℝ)⁻¹^(2*N)) := by
  let E:=leadingActualNumericLabelsEquiv τ l a p g W ht hδ P (d:=d) (m:=m)
  let f : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n))
      (RightLength (setLength l a n)) (rawChart τ l a n P) d m ×
        RootedIntervalLabels g W ht d m → ℝ :=
    fun X=>ComponentPalette.projectorCoefficient B X.1
  have he:=E.sum_comp f
  have hp (X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t)))
      (RightLength (setLength l a (n+t)))
      (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m) :
      f (E X)=ComponentPalette.projectorCoefficient B X :=
    leadingActualNumericLabelsEquiv_projector τ l a p g W ht hδ P B X
  simp_rw [hp] at he
  have hsum :
      (∑X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a (n+t)))
        (RightLength (setLength l a (n+t)))
        (rawChart τ l a (n+t) (StationaryGramSource.rawInsert D p W.val P)) d m,
          ComponentPalette.projectorCoefficient B X)=
      (Nat.card (RootedIntervalLabels g W ht d m) : ℝ)*
        (∑X : ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n))
          (RightLength (setLength l a n)) (rawChart τ l a n P) d m,
            ComponentPalette.projectorCoefficient B X) := by
    rw [he,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  rw [hsum,rootedIntervalLabels_card g W ht hδ]
  unfold gramRootedGeneratedColorWeight
  rw [Nat.mul_add,pow_add]
  ring
end LeadingProduct

abbrev ActualLabels (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (n : ℕ) (P : NativeRaw τ l a n) (d m : ℕ) :=
  ComponentPalette.SameRawLabels τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
    (rawChart τ l a n P) d m

noncomputable def rawCastLabelsEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) {n n' : ℕ} (h : n=n') (P : NativeRaw τ l a n) :
    ActualLabels τ l a n' (StationaryGramSource.LeadingInterval.rawLengthCast (retainedDegree τ l a) h P) d m ≃
      ActualLabels τ l a n P d m := by cases h;exact Equiv.refl _

noncomputable def leadingWordActualLabelsEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ) → (Q : GramRootedLeadingWord t) → (P : NativeRaw τ l a n) →
    ActualLabels τ l a (n+t) (leadingRawGraft (retainedDegree τ l a) n p t Q P) d m ≃
      ActualLabels τ l a n P d m × LeadingWordLabels d m t Q
  | 0,Q,P=>(rawCastLabelsEquiv τ l a (Nat.add_zero n).symm P).trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | t+1,Q,P=>leadingActualNumericLabelsEquiv τ l a p Q.val.1 Q.val.2.val (by omega) Q.property P

noncomputable def gapActualLabelsEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) :
    (g total n : ℕ) → (hg : g ≤ n+1) → (B : IndependentLeadingGapArray g total) →
    (P : NativeRaw τ l a n) →
    ActualLabels τ l a (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l a) g total n hg B P) d m ≃
      ActualLabels τ l a n P d m × IndependentLeadingGapLabels d m g total B
  | 0,0,n,_,B,P=>(rawCastLabelsEquiv τ l a (Nat.add_zero n).symm P).trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | 0,total+1,_,_,B,_=>nomatch B
  | g+1,total,n,hg,B,P=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree τ l a) n p B.1.val B.2.1 P
    let hg' : g ≤ n+B.1.val+1:=by omega
    let R':=leadingRawGapArrayInsert (retainedDegree τ l a) g (total-B.1.val)
      (n+B.1.val) hg' B.2.2 R
    (rawCastLabelsEquiv τ l a (length_comp n total B.1.val (by have h:=B.1.isLt;omega)) R').trans
      ((gapActualLabelsEquiv τ l a g (total-B.1.val) (n+B.1.val) hg' B.2.2 R).trans
        ((Equiv.prodCongr (leadingWordActualLabelsEquiv τ l a n p B.1.val B.2.1 P)
          (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

abbrev NativeForest (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) (N : ℕ) :=
  NativeRawForestFamily (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ N
abbrev FactoredForestWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N d m : ℕ) :=
  ΣZ : NativeForest τ l a N,
    ActualLabels τ l a Z.1.val Z.2.2.val.val d m ×
      IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1
abbrev ActualWord (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K)
    (N d m : ℕ) := ΣP : NativeRaw τ l a N,ActualLabels τ l a N P d m

noncomputable def forestFiberEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (Z : NativeForest τ l a N) :
    ActualLabels τ l a N
      (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ Z).val d m ≃
      ActualLabels τ l a Z.1.val Z.2.2.val.val d m ×
        IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1 :=
  (rawCastLabelsEquiv τ l a (nativeRawForestLengthEq N Z.1)
    (leadingRawGapArrayInsert (retainedDegree τ l a) (Z.1.val+1) (N-Z.1.val)
      Z.1.val le_rfl Z.2.1 Z.2.2.val.val)).trans
        (gapActualLabelsEquiv τ l a (Z.1.val+1) (N-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val)

private noncomputable def properWordEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) :
    (ΣP : ProperRaw (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ N,
      ActualLabels τ l a N P.val d m) ≃ ActualWord τ l a N d m where
  toFun X:=⟨X.1.val,X.2⟩
  invFun X:=⟨⟨X.1,gramProper_of_actualLabels τ l a N X.1 X.2⟩,X.2⟩
  left_inv X:=by rcases X with ⟨⟨P,hP⟩,L⟩;rfl
  right_inv X:=by rcases X with ⟨P,L⟩;rfl

/-- COMPLETE raw plus original numerical family, including N=0. No raw
properness, source injection or no-leading premise is supplied. -/
noncomputable def factoredForestWordEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) : FactoredForestWord τ l a N d m ≃ ActualWord τ l a N d m :=
  (Equiv.sigmaCongrRight (fun Z=>(forestFiberEquiv τ l a N Z).symm)).trans
    ((Equiv.sigmaCongr (nativeRawForestEquiv (retainedDegree τ l a)
      (retainedFactorCircle τ l a) ⊥ N) (fun _=>Equiv.refl _)).trans
        (properWordEquiv τ l a N))

theorem factoredForestWordEquiv_raw (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (N : ℕ) (X : FactoredForestWord τ l a N d m) :
    (factoredForestWordEquiv τ l a N X).1=
      (nativeRawForestDecode (retainedDegree τ l a) (retainedFactorCircle τ l a) ⊥ X.1).val := rfl


private theorem finite_sum_dictionary {A : Type} {FA GA : Fintype A} (f : A → ℝ) :
    (∑x∈@Finset.univ A FA,f x)=∑x∈@Finset.univ A GA,f x := by
  have h : FA=GA:=Subsingleton.elim _ _
  cases h
  rfl

/-- Literal one-edge native loop insertion on either arm, with its true
finite-feature factor and the SAME signed exterior projector palette. -/
theorem one_loop_normalized_projector_sum (τ : Fin K → FramedShape)
    (l : ArmIndex K → ℕ) (a : ArmIndex K) (p : Fin (n+1))
    (P : NativeRaw τ l a n) (B : Finset (Fin K)) (N : ℕ) (hd : 1 < d) :
    (∑X : ActualLabels τ l a (n+1)
      (StationaryGramSource.rawInsert (retainedDegree τ l a) p gramOneLoopRawPairing P) d m,
      ComponentPalette.projectorCoefficient B X)*(d : ℝ)⁻¹^(2*(N+1))=
      (1-(d : ℝ)⁻¹)*((∑X : ActualLabels τ l a n P d m,
        ComponentPalette.projectorCoefficient B X)*(d : ℝ)⁻¹^(2*N)) := by
  have h:=leading_normalized_projector_sum τ l a p gramOneLoopPattern gramOneLoopPairing
    (by decide) gramOneLoop_deficit P B N (d:=d) (m:=m)
  simp only [gramOneLoopPairing_raw,gramOneLoopRootedWeight d m hd] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · exact congrArg (fun s : ℝ=>s*(d : ℝ)⁻¹^(2*(N+1)))
      (finite_sum_dictionary (fun X : ActualLabels τ l a (n+1)
        (StationaryGramSource.rawInsert (retainedDegree τ l a) p gramOneLoopRawPairing P) d m=>
          ComponentPalette.projectorCoefficient B X))
  · exact congrArg (fun s : ℝ=>(1-(d : ℝ)⁻¹)*(s*(d : ℝ)⁻¹^(2*N)))
      (finite_sum_dictionary (fun X : ActualLabels τ l a n P d m=>
        ComponentPalette.projectorCoefficient B X))

/-- Original mode coefficients stay independent. The exact fiber maps do
not replace the retained p[r]p[s] rectangle by an insertion triangle. -/
theorem rectangle_coefficients_reindex (p : ℝ[X]) (R S : ℕ)
    (f : Fin R → Fin S → ℝ) :
    (∑r : Fin R,∑s : Fin S,p.coeff r.val*p.coeff s.val*f r s)=
      ∑rs : Fin R × Fin S,p.coeff rs.1.val*p.coeff rs.2.val*f rs.1 rs.2 := by
  rw [Fintype.sum_prod_type]


end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
