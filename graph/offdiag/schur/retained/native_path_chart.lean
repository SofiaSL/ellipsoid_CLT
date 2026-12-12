import graph.offdiag.schur.retained.lift
import graph.multi.walk.selected.one_walk
import graph.stationary.source_gram
import graph.stationary.source_native_forest_family

/-! The actual retained rectangle as two open H1 walks per original copy.
All output, middle and source colors, including degree-zero source colors,
are retained. Selecting one path changes neither the other path lengths
nor the original source/query palette. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
open InitialWrapHermite OriginalEstimatesProof
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {K d m : ℕ}

abbrev ArmIndex (K : ℕ) := Fin K ⊕ Fin K
abbrev SourceRow (τ : Fin K → FramedShape) := Σb,Fin (τ b).squares
abbrev SourceCircle (τ : Fin K → FramedShape) := Σb,Fin ((τ b).interior+2)
abbrev SourceColor (τ : Fin K → FramedShape) :=
  Σb,Fin 2 ⊕ (Fin 2 ⊕ ((Fin (τ b).squares × Fin ((τ b).interior+2)) ⊕ Fin 2))
abbrev FixedCircle (τ : Fin K → FramedShape) :=
  Fin K ⊕ ((Fin K × Fin 2) ⊕ SourceCircle τ)
abbrev LeftLength (l : ArmIndex K → ℕ) (b : Fin K) := l (.inl b)
abbrev RightLength (l : ArmIndex K → ℕ) (b : Fin K) := l (.inr b)

/-- Only source degrees vary; the two H2 colors are still distinct. -/
def sourceDegree (τ : Fin K → FramedShape) : SourceColor τ → ℕ
  | ⟨_,.inl _⟩ => 1
  | ⟨_,.inr (.inl _)⟩ => 2
  | ⟨b,.inr (.inr (.inl (q,c)))⟩ => (τ b).edge q c
  | ⟨_,.inr (.inr (.inr _))⟩ => 1

def sourceAttachment (τ : Fin K → FramedShape) :
    SourceColor τ → MultiWalkSource.Attachment (SourceRow τ) (ArmIndex K)
  | ⟨b,.inl _⟩ => .inr (.inl b,0)
  | ⟨b,.inr (.inl u)⟩ => if u=0 then .inr (.inl b,1) else .inr (.inr b,0)
  | ⟨b,.inr (.inr (.inl (q,_)))⟩ => .inl ⟨b,q⟩
  | ⟨b,.inr (.inr (.inr _))⟩ => .inr (.inr b,1)

def sourceCircle (τ : Fin K → FramedShape) : SourceColor τ → FixedCircle τ
  | ⟨b,.inl u⟩ => .inl (if u=0 then b else nextIndex b)
  | ⟨b,.inr (.inl u)⟩ => .inr (.inl (b,u))
  | ⟨b,.inr (.inr (.inl (_,c)))⟩ => .inr (.inr ⟨b,c⟩)
  | ⟨b,.inr (.inr (.inr u))⟩ => .inr (.inr ⟨b,⟨u.val,by have hu:=u.isLt;omega⟩⟩)

abbrev FlatFactor (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :=
  MultiWalkSource.Factor (SourceColor τ) (ArmIndex K) l
abbrev FlatRow (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :=
  MultiWalkSource.Row (SourceRow τ) (ArmIndex K) l
abbrev FlatCircle (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :=
  FixedCircle τ ⊕ (Σa : ArmIndex K,GramCoordinateOccurrence (l a))
abbrev FlatRaw (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :=
  MultiWalkSource.RawPairing (sourceDegree τ) l

def factorCircle (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :
    FlatFactor τ l → FlatCircle τ l
  | .inl f => .inl (sourceCircle τ f)
  | .inr ⟨a,f⟩ => .inr ⟨a,gramFactorCoordinate f⟩

/-- A re-association of ORIGINAL colors, not an identification of them. -/
def flatFactorEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :
    FlatFactor τ l ≃ ComponentPalette.Factor τ (LeftLength l) (RightLength l) where
  toFun
    | .inl ⟨b,.inl u⟩ => ⟨b,.inl u⟩
    | .inl ⟨b,.inr (.inl u)⟩ => ⟨b,.inr (.inr (.inl u))⟩
    | .inl ⟨b,.inr (.inr f)⟩ => ⟨b,.inr (.inr (.inr (.inl f)))⟩
    | .inr ⟨.inl b,f⟩ => ⟨b,.inr (.inl f)⟩
    | .inr ⟨.inr b,f⟩ => ⟨b,.inr (.inr (.inr (.inr f)))⟩
  invFun
    | ⟨b,.inl u⟩ => .inl ⟨b,.inl u⟩
    | ⟨b,.inr (.inl f)⟩ => .inr ⟨.inl b,f⟩
    | ⟨b,.inr (.inr (.inl u))⟩ => .inl ⟨b,.inr (.inl u)⟩
    | ⟨b,.inr (.inr (.inr (.inl f)))⟩ => .inl ⟨b,.inr (.inr f)⟩
    | ⟨b,.inr (.inr (.inr (.inr f)))⟩ => .inr ⟨.inr b,f⟩
  left_inv f := by
    rcases f with ⟨b,u|u|f⟩|⟨b|b,f⟩ <;> rfl
  right_inv f := by
    rcases f with ⟨b,u|f|u|f|f⟩ <;> rfl

theorem flatFactorEquiv_degree (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (f : FlatFactor τ l) :
    ComponentPalette.degree τ (LeftLength l) (RightLength l) (flatFactorEquiv τ l f)=
      MultiWalkSource.degree (sourceDegree τ) l f := by
  rcases f with ⟨b,u|u|f|u⟩|⟨b|b,f⟩ <;> rfl

noncomputable def flatSlotEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :=
  OriginalColorChart.slotEquiv (MultiWalkSource.degree (sourceDegree τ) l)
    (ComponentPalette.degree τ (LeftLength l) (RightLength l)) (flatFactorEquiv τ l)
    (flatFactorEquiv_degree τ l)
noncomputable def flatRawEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) :
    FlatRaw τ l ≃ ComponentPalette.RawPairing τ (LeftLength l) (RightLength l) :=
  OriginalColorChart.rawPairingEquiv _ _ (flatFactorEquiv τ l) (flatFactorEquiv_degree τ l)

theorem flatRawEquiv_mate (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (P : FlatRaw τ l) (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ) l)) :
    (flatRawEquiv τ l P).val (flatSlotEquiv τ l z)=flatSlotEquiv τ l (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (flatFactorEquiv τ l)
    (flatFactorEquiv_degree τ l) P z

/-- Physical label functions of the complete retained rectangle. -/
def dataRow (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (y : ComponentPalette.Data τ (LeftLength l) (RightLength l) d m) : FlatRow τ l → Fin m
  | .inl ⟨b,q⟩ => (y b).2.2.2.2.2.2.1 q
  | .inr ⟨.inl b,q⟩ => (y b).1 q
  | .inr ⟨.inr b,q⟩ => (y b).2.1 q

def dataCircle (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (y : ComponentPalette.Data τ (LeftLength l) (RightLength l) d m) (i : Fin K → Fin d) :
    FlatCircle τ l → Fin d
  | .inl (.inl b) => i b
  | .inl (.inr (.inl (b,u))) => if u=0 then (y b).2.2.2.1 else (y b).2.2.2.2.1
  | .inl (.inr (.inr ⟨b,c⟩)) => (y b).2.2.2.2.2.2.2 c
  | .inr ⟨.inl b,(e,u)⟩ => if u=0 then ((y b).2.2.1 e).1 else ((y b).2.2.1 e).2
  | .inr ⟨.inr b,(e,u)⟩ => if u=0 then ((y b).2.2.2.2.2.1 e).1 else ((y b).2.2.2.2.2.1 e).2

theorem flatFactorEquiv_coordinate (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (y : ComponentPalette.Data τ (LeftLength l) (RightLength l) d m) (i : Fin K → Fin d)
    (f : FlatFactor τ l) :
    ComponentPalette.coordinate τ (LeftLength l) (RightLength l) y i (flatFactorEquiv τ l f)=
      (dataRow τ l y (MultiWalkSource.factorRow (sourceAttachment τ) l f),
        dataCircle τ l y i (factorCircle τ l f)) := by
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    rcases hy : y b with ⟨A,B,D,c,c',E,S,C⟩
    rcases f with u|(u|(⟨q,t⟩|u))
    · fin_cases u <;> rfl
    · fin_cases u <;> rfl
    · rfl
    · fin_cases u <;> rfl
  | inr f=>
    rcases f with ⟨a,e,u⟩
    cases a with
    | inl b=>
      rcases hy : y b with ⟨A,B,D,c,c',E,S,C⟩
      fin_cases u <;> rfl
    | inr b=>
      rcases hy : y b with ⟨A,B,D,c,c',E,S,C⟩
      fin_cases u <;> rfl

structure PhysicalAdmissible (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (S : FlatRow τ l → Fin m) (C : FlatCircle τ l → Fin d) : Prop where
  sourceRow_injective : ∀b,Function.Injective (fun q : Fin (τ b).squares=>S (.inl ⟨b,q⟩))
  sourceCircle_injective : ∀b,Function.Injective (fun c : Fin ((τ b).interior+2)=>C (.inl (.inr (.inr ⟨b,c⟩))))
  query_distinct : ∀b,C (.inl (.inl b)) ≠ C (.inl (.inl (nextIndex b)))
  gram_distinct : ∀a (e : Fin (l a)),C (.inr ⟨a,(e,0)⟩) ≠ C (.inr ⟨a,(e,1)⟩)

structure PhysicalLabels (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (P : FlatRaw τ l) (d m : ℕ) where
  row : FlatRow τ l → Fin m
  circle : FlatCircle τ l → Fin d
  admissible : PhysicalAdmissible τ l row circle
  preserving : ∀z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ) l),
    (row (MultiWalkSource.factorRow (sourceAttachment τ) l (P.val z).1),circle (factorCircle τ l (P.val z).1))=
      (row (MultiWalkSource.factorRow (sourceAttachment τ) l z.1),circle (factorCircle τ l z.1))

@[ext] theorem PhysicalLabels.ext {τ : Fin K → FramedShape} {l : ArmIndex K → ℕ}
    {P : FlatRaw τ l} {X Y : PhysicalLabels τ l P d m}
    (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y := by
  cases X;cases Y;cases hr;cases hc;rfl

noncomputable def physicalData {τ : Fin K → FramedShape} {l : ArmIndex K → ℕ}
    {P : FlatRaw τ l} (X : PhysicalLabels τ l P d m) : ComponentPalette.Data τ (LeftLength l) (RightLength l) d m :=
  fun b=>(
    (fun q=>X.row (.inr ⟨.inl b,q⟩)),
    (fun q=>X.row (.inr ⟨.inr b,q⟩)),
    (fun e=>(X.circle (.inr ⟨.inl b,(e,0)⟩),X.circle (.inr ⟨.inl b,(e,1)⟩))),
    X.circle (.inl (.inr (.inl (b,0)))),
    X.circle (.inl (.inr (.inl (b,1)))),
    (fun e=>(X.circle (.inr ⟨.inr b,(e,0)⟩),X.circle (.inr ⟨.inr b,(e,1)⟩))),
    ⟨fun q=>X.row (.inl ⟨b,q⟩),X.admissible.sourceRow_injective b⟩,
    ⟨fun c=>X.circle (.inl (.inr (.inr ⟨b,c⟩))),X.admissible.sourceCircle_injective b⟩)

def physicalQuery {τ : Fin K → FramedShape} {l : ArmIndex K → ℕ}
    {P : FlatRaw τ l} (X : PhysicalLabels τ l P d m) : Fin K → Fin d := fun b=>X.circle (.inl (.inl b))

@[simp] theorem physicalData_row {τ : Fin K → FramedShape} {l : ArmIndex K → ℕ}
    {P : FlatRaw τ l} (X : PhysicalLabels τ l P d m) (q : FlatRow τ l) :
    dataRow τ l (physicalData X) q=X.row q := by
  rcases q with ⟨b,q⟩|⟨b|b,q⟩ <;> rfl
@[simp] theorem physicalData_circle {τ : Fin K → FramedShape} {l : ArmIndex K → ℕ}
    {P : FlatRaw τ l} (X : PhysicalLabels τ l P d m) (c : FlatCircle τ l) :
    dataCircle τ l (physicalData X) (physicalQuery X) c=X.circle c := by
  cases c with
  | inl c=>cases c with
    | inl b=>rfl
    | inr c=>cases c with
      | inl bu=>rcases bu with ⟨b,u⟩;fin_cases u <;> rfl
      | inr bc=>rfl
  | inr c=>
    rcases c with ⟨a,e,u⟩
    cases a <;> fin_cases u <;> rfl

noncomputable def physicalToActual (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (P : FlatRaw τ l) (X : PhysicalLabels τ l P d m) :
    ComponentPalette.SameRawLabels τ (LeftLength l) (RightLength l) (flatRawEquiv τ l P) d m where
  data:=physicalData X
  query:=physicalQuery X
  valid:=by
    intro b
    exact ⟨X.admissible.query_distinct b,X.admissible.gram_distinct (.inl b),
      X.admissible.gram_distinct (.inr b)⟩
  preserving:=by
    intro z
    obtain ⟨z,rfl⟩:=(flatSlotEquiv τ l).surjective z
    rw [flatRawEquiv_mate]
    change ComponentPalette.coordinate _ _ _ _ _ (flatFactorEquiv τ l (P.val z).1)=
      ComponentPalette.coordinate _ _ _ _ _ (flatFactorEquiv τ l z.1)
    rw [flatFactorEquiv_coordinate,flatFactorEquiv_coordinate,
      physicalData_row,physicalData_circle,physicalData_row,physicalData_circle]
    exact X.preserving z

noncomputable def actualToPhysical (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (P : FlatRaw τ l)
    (X : ComponentPalette.SameRawLabels τ (LeftLength l) (RightLength l) (flatRawEquiv τ l P) d m) :
    PhysicalLabels τ l P d m where
  row:=dataRow τ l X.data
  circle:=dataCircle τ l X.data X.query
  admissible:={
    sourceRow_injective:=fun b=>(X.data b).2.2.2.2.2.2.1.injective
    sourceCircle_injective:=fun b=>(X.data b).2.2.2.2.2.2.2.injective
    query_distinct:=fun b=>(X.valid b).1
    gram_distinct:=by intro a;cases a with
      | inl b=>exact (X.valid b).2.1
      | inr b=>exact (X.valid b).2.2 }
  preserving:=by
    intro z
    have h:=X.preserving (flatSlotEquiv τ l z)
    rw [flatRawEquiv_mate] at h
    change ComponentPalette.coordinate _ _ _ _ _ (flatFactorEquiv τ l (P.val z).1)=
      ComponentPalette.coordinate _ _ _ _ _ (flatFactorEquiv τ l z.1) at h
    simpa only [flatFactorEquiv_coordinate] using h

/-- COMPLETE original numerical labels, with all unrelated coincidences. -/
noncomputable def physicalLabelsEquiv (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (P : FlatRaw τ l) :
    ComponentPalette.SameRawLabels τ (LeftLength l) (RightLength l) (flatRawEquiv τ l P) d m ≃
      PhysicalLabels τ l P d m where
  toFun:=actualToPhysical τ l P
  invFun:=physicalToActual τ l P
  left_inv X:=by
    apply ComponentPalette.SameRawLabels.ext
    · funext b
      rcases hy : X.data b with ⟨A,B,D,c,c',E,S,C⟩
      simp only [physicalToActual,physicalData,actualToPhysical,dataRow,dataCircle,hy]
      congr 1
    · rfl
  right_inv X:=by
    apply PhysicalLabels.ext
    · funext q;exact physicalData_row X q
    · funext c;exact physicalData_circle X c

/- The selected stationary factor/row chart is the already checked generic
OPEN chart, instantiated at the actual retained source and both paths. -/
abbrev RetainedFactor (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) :=
  MultiWalkSource.OpenClean.RetainedFactor (F:=SourceColor τ) l a
abbrev RetainedRow (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) :=
  MultiWalkSource.OpenClean.RetainedRow (R:=SourceRow τ) l a
abbrev RetainedCircle (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) :=
  FixedCircle τ ⊕ (Σb : {b : ArmIndex K // b ≠ a},GramCoordinateOccurrence (l b.val))
noncomputable def retainedDegree (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) :=
  MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a
noncomputable def retainedAttachment (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) :=
  MultiWalkSource.OpenClean.retainedAttachment (sourceAttachment τ) l a
noncomputable def retainedFactorCircle (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) : RetainedFactor τ l a → RetainedCircle τ l a
  | .inl f=>.inl (sourceCircle τ f)
  | .inr ⟨b,(e,u)⟩=>if hb : b=a then False.elim (by simpa [setLength,hb] using e.isLt)
      else .inr ⟨⟨b,hb⟩,(⟨e.val,by simpa [setLength,hb] using e.isLt⟩,
        ⟨u.val%2,Nat.mod_lt _ (by omega)⟩)⟩

abbrev NativeRaw (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ) (a : ArmIndex K) (n : ℕ) :=
  StationaryGramSource.RawPairing (retainedDegree τ l a) n
noncomputable def factorChart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) :=
  (MultiWalkSource.OpenClean.factorEquiv (F:=SourceColor τ) l a n).trans (flatFactorEquiv τ (setLength l a n))
noncomputable def slotChart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) :=
  (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n).trans (flatSlotEquiv τ (setLength l a n))
noncomputable def rawChart (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) : NativeRaw τ l a n ≃
    ComponentPalette.RawPairing τ (LeftLength (setLength l a n)) (RightLength (setLength l a n)) :=
  (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n).trans (flatRawEquiv τ (setLength l a n))

theorem slotChart_factor (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l a) n)) :
    (slotChart τ l a n z).1=factorChart τ l a n z.1 := rfl

theorem rawChart_mate (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (P : NativeRaw τ l a n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l a) n)) :
    (rawChart τ l a n P).val (slotChart τ l a n z)=slotChart τ l a n (P.val z) := by
  let P' : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n:=P
  let z' : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ) l a) n):=z
  exact (flatRawEquiv_mate τ (setLength l a n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ) l a n P')
    (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ) l a n z')).trans
      (congrArg (flatSlotEquiv τ (setLength l a n))
        (MultiWalkSource.OpenClean.rawPairingEquiv_mate (sourceDegree τ) l a n P' z'))

/-- Every original source/output color survives with its original degree,
including the two distinct output colors and both H2 colors. -/
theorem factorChart_degree (τ : Fin K → FramedShape) (l : ArmIndex K → ℕ)
    (a : ArmIndex K) (n : ℕ) (f : StationaryGramSource.Factor (RetainedFactor τ l a) n) :
    ComponentPalette.degree τ (LeftLength (setLength l a n)) (RightLength (setLength l a n))
      (factorChart τ l a n f)=StationaryGramSource.degree (retainedDegree τ l a) n f := by
  rw [factorChart,Equiv.trans_apply,flatFactorEquiv_degree,MultiWalkSource.OpenClean.factorEquiv_degree]
  rfl


end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.NativePath
