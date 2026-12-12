import graph.offdiag.schur.actual.paired_cover_data
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.offdiag.schur.source.label_equiv

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I] {d m : ℕ}
abbrev RootPorts := Fin 2 × Fin 2
abbrev OriginalSlots (τ : I  →  FramedShape) (l : I  →  ℕ) :=
  GlobalSlots (sectorDegree τ l (fun _ => 0))

noncomputable def NormalOutputRow (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _ => 0)) (b : I) : Prop :=
  generatedRowFiberCard τ l P (.inr ⟨b,0⟩)=2 ∧
    (∀z : OriginalSlots τ l,factorRow τ l z.1=.inr ⟨b,0⟩  → 
      factorRow τ l (P.val z).1 ≠ .inr ⟨b,0⟩) ∧
    outputRowEndpointSlot τ l b 0 0∉
      largePairSlots (rawSlotMatching τ l (fun _ => 0) P) (sourceAngularMatching τ l hshape)

noncomputable def outputRootRecord (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _ => 0)) (b : I) : RootPorts  →  OriginalSlots τ l :=
  fun u => P.val (angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩) u).val

abbrev NormalRootRecordCode (τ : I  →  FramedShape) :=
  OriginalRootReceiverAddress τ × (RootPorts  →  RootPorts)
noncomputable def decodeNormalRootRecord (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (c : NormalRootRecordCode τ) : RootPorts  →  OriginalSlots τ l :=
  fun u => (angularRowSlotsEquiv τ l hshape
    (factorRow τ l (originalRootReceiverSlot τ l hshape c.1).1) (c.2 u)).val

omit [Fintype I] in
/-- The R2 argument is independent of how the row entered the bad set. -/
private theorem normal_row_whole (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _ => 0)) (r : Row τ l)
    (hR : generatedRowFiberCard τ l P r=2)
    (hreturn : ∀z : OriginalSlots τ l,factorRow τ l z.1=r  →  factorRow τ l (P.val z).1 ≠ r)
    (z w : OriginalSlots τ l) (hz : factorRow τ l z.1=r) (hw : factorRow τ l w.1=r) :
    factorRow τ l (P.val z).1=factorRow τ l (P.val w).1 := by
  let K := rowSetoid τ l (fun _ => 0) P
  let V := {a : Row τ l // Quotient.mk K a=Quotient.mk K r}
  let a0 : V := ⟨r,rfl⟩
  let a1 : V := ⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _ => 0) P z)).trans
      (congrArg (Quotient.mk K) hz)⟩
  let a2 : V := ⟨factorRow τ l (P.val w).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _ => 0) P w)).trans
      (congrArg (Quotient.mk K) hw)⟩
  have h1 : a1 ≠ a0 := fun h => hreturn z hz (congrArg Subtype.val h)
  have h2 : a2 ≠ a0 := fun h => hreturn w hw (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩ := (Nat.card_eq_two_iff' a0).mp hR
  exact congrArg Subtype.val ((hu a1 h1).trans (hu a2 h2).symm)

/-- Every one of the four original mates is recovered, including the
source H1 slots. There is no free Gram-address coordinate in the code. -/
theorem outputRootRecord_covered (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _ => 0))
    (Y : GeneratedLabels τ l (fun _ => 0) P d m) (b : I)
    (hn : NormalOutputRow τ l hshape P b) :
    ∃c : NormalRootRecordCode τ,decodeNormalRootRecord τ l hshape c=
      outputRootRecord τ l hshape P b := by
  let Z := Y.toNumeric
  obtain ⟨a,ha⟩ := outputRoot_mate_has_original_address τ l Z.sourceRows Z.sourceCircles
    Z.walkRows Z.gramCircles Z.rootCircle Z.pairing hshape Z.gram_distinct b hn.2.2
  change originalRootReceiverSlot τ l hshape a=P.val (outputRowEndpointSlot τ l b 0 0) at ha
  let r := factorRow τ l (originalRootReceiverSlot τ l hshape a).1
  have hrow (u : RootPorts) :
      factorRow τ l (outputRootRecord τ l hshape P b u).1=r := by
    exact (normal_row_whole τ l P (.inr ⟨b,0⟩) hn.1 hn.2.1
      (angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩) u).val
      (outputRowEndpointSlot τ l b 0 0)
      (angularRowSlotsEquiv τ l hshape (.inr ⟨b,0⟩) u).property
      (outputRowEndpointSlot_row τ l b 0 0)).trans
        (congrArg (fun z : OriginalSlots τ l => factorRow τ l z.1) ha).symm
  let f : RootPorts  →  RootPorts := fun u =>
    (angularRowSlotsEquiv τ l hshape r).symm ⟨outputRootRecord τ l hshape P b u,hrow u⟩
  refine ⟨(a,f),?_⟩
  funext u
  exact congrArg Subtype.val ((angularRowSlotsEquiv τ l hshape r).apply_symm_apply
    ⟨outputRootRecord τ l hshape P b u,hrow u⟩)

abbrev RealizedNormalOutputRecord (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (d m : ℕ) :=
  {f : RootPorts  →  OriginalSlots τ l //
    ∃P : RawPairing τ l (fun _ => 0),
      Nonempty (GeneratedLabels τ l (fun _ => 0) P d m) ∧
      NormalOutputRow τ l hshape P b ∧ outputRootRecord τ l hshape P b=f}

private theorem realized_record_covered (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedNormalOutputRecord τ l hshape b d m) :
    ∃c : NormalRootRecordCode τ,decodeNormalRootRecord τ l hshape c=f.val := by
  obtain ⟨P,⟨Y⟩,hn,hf⟩ := f.property
  obtain ⟨c,hc⟩ := outputRootRecord_covered τ l hshape P Y b hn
  exact ⟨c,hc.trans hf⟩

noncomputable def normalOutputRecordCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedNormalOutputRecord τ l hshape b d m) : NormalRootRecordCode τ :=
  Classical.choose (realized_record_covered τ l hshape b f)

theorem decode_normalOutputRecordCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedNormalOutputRecord τ l hshape b d m) :
    decodeNormalRootRecord τ l hshape (normalOutputRecordCode τ l hshape b f)=f.val :=
  Classical.choose_spec (realized_record_covered τ l hshape b f)

theorem normalOutputRecordCode_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Function.Injective (normalOutputRecordCode τ l hshape b (d:=d) (m:=m)) := by
  intro f g h
  apply Subtype.ext
  exact (decode_normalOutputRecordCode τ l hshape b f).symm.trans
    ((congrArg (decodeNormalRootRecord τ l hshape) h).trans
      (decode_normalOutputRecordCode τ l hshape b g))

theorem normalRootRecordCode_card (τ : I  →  FramedShape) :
    Nat.card (NormalRootRecordCode τ)=
      (4*(∑b : I,(τ b).squares)+2*Nat.card I)*256 := by
  rw [Nat.card_prod,originalRootReceiverAddress_card]
  have hp : Nat.card (RootPorts  →  RootPorts)=256 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    norm_num
  rw [hp]

theorem realizedNormalOutputRecord_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Nat.card (RealizedNormalOutputRecord τ l hshape b d m)  ≤ 
      (4*(∑b : I,(τ b).squares)+2*Nat.card I)*256 := by
  exact (Nat.card_le_card_of_injective
    (normalOutputRecordCode τ l hshape b (d:=d) (m:=m))
    (normalOutputRecordCode_injective τ l hshape b)).trans_eq (normalRootRecordCode_card τ)

/-- All normal output records therefore use the original pool only to
power j, rather than one free address per mate or per walked position. -/
theorem realizedNormalOutputRecord_family_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (∀b : I,RealizedNormalOutputRecord τ l hshape b d m)  ≤ 
      ((4*(∑b : I,(τ b).squares)+2*Nat.card I)*256)^(Nat.card I) := by
  have hi : Function.Injective (fun f : (∀b : I,RealizedNormalOutputRecord τ l hshape b d m) =>
      fun b => normalOutputRecordCode τ l hshape b (f b)) := by
    intro f g h
    funext b
    exact normalOutputRecordCode_injective τ l hshape b (congrFun h b)
  have hcard := Nat.card_le_card_of_injective _ hi
  calc
    _ ≤ Nat.card (I  →  NormalRootRecordCode τ) := hcard
    _=Nat.card (NormalRootRecordCode τ)^(Nat.card I) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_fun]
    _=_ := by rw [normalRootRecordCode_card]

theorem realizedNormalOutputRecord_family_card_le_original_pool
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (∀b : I,RealizedNormalOutputRecord τ l hshape b d m)  ≤ 
      (1024*((∑b : I,(τ b).squares)+Nat.card I))^(Nat.card I) := by
  apply (realizedNormalOutputRecord_family_card_le τ l hshape (d:=d) (m:=m)).trans
  apply Nat.pow_le_pow_left
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
