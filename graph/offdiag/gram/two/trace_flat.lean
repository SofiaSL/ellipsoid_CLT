import graph.offdiag.gram.two.trace_one_held_root_kernel
import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.offdiag.schur.two.walk

/-!
# Trace flat

This module collects the following parts, each in its own section:

- `trace_flat_two_path_numeric_chart`
- `trace_flat_distinct_clean_chart`
-/

/-! ## `trace_flat_two_path_numeric_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
variable {d m : ℕ}

private def sigmaTwoEquivSum (A : Fin 2 → Type) : (Σb,A b)≃A 0⊕A 1 where
  toFun X:=(show (∀b : Fin 2,A b → A 0 ⊕ A 1) from
    Fin.cons Sum.inl (Fin.cons Sum.inr finZeroElim)) X.1 X.2
  invFun X:=match X with | .inl a=>⟨0,a⟩ | .inr a=>⟨1,a⟩
  left_inv X:=by rcases X with ⟨b,a⟩;fin_cases b <;> rfl
  right_inv X:=by cases X <;> rfl

private def piTwoEquivProd (A : Fin 2 → Type) : (∀b,A b)≃A 0×A 1 where
  toFun L:=(L 0,L 1)
  invFun L:=Fin.cons L.1 (Fin.cons L.2 finZeroElim)
  left_inv L:=by funext b;fin_cases b <;> rfl
  right_inv L:=by apply Prod.ext <;> rfl

def sumFactorChart (l : Fin 2 → ℕ) : ActualFactor l≃Factors (l 0+1) (l 1+1) :=
  sigmaTwoEquivSum (fun b=>GramTraceFactor (l b+1))

noncomputable def sumSlotChart (l : Fin 2 → ℕ) : ActualSlots l≃Slots (l 0+1) (l 1+1) :=
  (OriginalColorChart.slotEquiv (fun _ : ActualFactor l=>1)
    (fun _ : Factors (l 0+1) (l 1+1)=>1) (sumFactorChart l) (fun _=>rfl)).trans
      (Equiv.sumSigmaDistrib (fun _ : Factors (l 0+1) (l 1+1)=>Fin 1))

theorem sumSlotChart_color (l : Fin 2 → ℕ) (z : ActualSlots l) :
    color (sumSlotChart l z)=sumFactorChart l z.1 := by
  rcases z with ⟨⟨b,f⟩,v⟩
  fin_cases b <;> rfl

private noncomputable def actualRawSumColorEquiv (l : Fin 2 → ℕ) :
    ActualRaw l≃Wick.Pairing (fun z : ActualSlots l=>color (sumSlotChart l z)) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    change color (sumSlotChart l (P z))=color (sumSlotChart l z) at hz
    rw [sumSlotChart_color,sumSlotChart_color] at hz
    exact hn z ((sumFactorChart l).injective hz)
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    change color (sumSlotChart l (P z))=color (sumSlotChart l z)
    rw [sumSlotChart_color,sumSlotChart_color]
    exact congrArg (sumFactorChart l) hz

noncomputable def actualRawSumEquiv (l : Fin 2 → ℕ) : ActualRaw l≃Raw (l 0+1) (l 1+1) :=
  (actualRawSumColorEquiv l).trans (Wick.slotPairingEquiv (sumSlotChart l) color)

noncomputable def rawSumChart (l : Fin 2 → ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRaw l≃Raw (l 0+1) (l 1+1) :=
  (rawChart l e0).trans (actualRawSumEquiv l)

theorem actualRawSumEquiv_mate (l : Fin 2 → ℕ) (P : ActualRaw l) (z : ActualSlots l) :
    (actualRawSumEquiv l P).val (sumSlotChart l z)=sumSlotChart l (P.val z) :=
  Wick.slotPairingEquiv_apply (sumSlotChart l) color (actualRawSumColorEquiv l P) z

/-- The full native C quotient, including retained protected H1 circles. -/
inductive FullCircleStep (l : Fin 2 → ℕ) (P : NativeRaw l) :
    NativeCircle l → NativeCircle l → Prop
  | mate (z : NativeSlots l) : FullCircleStep l P
      (nativeFactorCircle l (P.val z).1) (nativeFactorCircle l z.1)

def fullCircleSetoid (l : Fin 2 → ℕ) (P : NativeRaw l) : Setoid (NativeCircle l) :=
  Relation.EqvGen.setoid (FullCircleStep l P)

theorem fullCircleSetoid_mate (l : Fin 2 → ℕ) (P : NativeRaw l) (z : NativeSlots l) :
    (fullCircleSetoid l P).r (nativeFactorCircle l (P.val z).1) (nativeFactorCircle l z.1) :=
  Relation.EqvGen.rel _ _ (FullCircleStep.mate z)

abbrev NumericLabels (l : Fin 2 → ℕ) (P : NativeRaw l) (d m : ℕ) :=
  (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) → Fin m) ×
    (Quotient (fullCircleSetoid l P) → Fin d)

def FullProper (l : Fin 2 → ℕ) (P : NativeRaw l)
    (g : Quotient (fullCircleSetoid l P) → Fin d) : Prop :=
  (∀b : Fin 2,g (Quotient.mk _ (.inl (b,0))) ≠ g (Quotient.mk _ (.inl (b,1)))) ∧
    ∀b : Fin 2,∀e : Fin (l b),g (Quotient.mk _ (.inr ⟨b,(e,0)⟩)) ≠ 
      g (Quotient.mk _ (.inr ⟨b,(e,1)⟩))

abbrev ProperNumericLabels (l : Fin 2 → ℕ) (P : NativeRaw l) (d m : ℕ) :=
  {L : NumericLabels l P d m //FullProper l P L.2}

abbrev ActualLabels (l : Fin 2 → ℕ) (d m : ℕ) :=∀b : Fin 2,GramWickLabeling (l b+1) d m

def actualNumericCoordinate (l : Fin 2 → ℕ) (L : ActualLabels l d m) (z : ActualSlots l) : Fin m×Fin d :=
  (L z.1.1).numericCoordinate z.1.2

abbrev ActualNumericLabels (l : Fin 2 → ℕ) (P : ActualRaw l) (d m : ℕ) :=
  {L : ActualLabels l d m //Wick.PreservesPartition (actualNumericCoordinate l L) P}

def actualRowLabel (l : Fin 2 → ℕ) (L : ActualLabels l d m) (a : ActualRow l) : Fin m :=
  (L a.1).sample a.2

def actualCircleLabel (l : Fin 2 → ℕ) (L : ActualLabels l d m) (a : ActualCircle l) : Fin d :=
  (L a.1).coordinate a.2

theorem actualNumericCoordinate_eq (l : Fin 2 → ℕ) (L : ActualLabels l d m) (z : ActualSlots l) :
    actualNumericCoordinate l L z=
      (actualRowLabel l L (actualFactorRow l z.1),actualCircleLabel l L (actualFactorCircle l z.1)) := rfl

section NativeNumerical
variable (l : Fin 2 → ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l)

def nativeRowLabel (L : ActualLabels l d m) (a : NativeRow l) : Fin m :=
  actualRowLabel l L (rowChart l e0 a)
def nativeCircleLabel (L : ActualLabels l d m) (a : NativeCircle l) : Fin d :=
  actualCircleLabel l L (circleChart l e0 a)

private theorem rowKernel_le (L : ActualNumericLabels l (rawChart l e0 P) d m) :
    MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P ≤ Setoid.ker (nativeRowLabel l e0 L.val) := by
  apply MultiWalkSource.rowSetoid_le_label
  intro z
  have h:=L.property (slotChart l e0 z)
  rw [rawChart_mate,actualNumericCoordinate_eq,actualNumericCoordinate_eq,
    ←slotChart_row,←slotChart_row,←slotChart_circle,←slotChart_circle] at h
  exact congrArg Prod.fst h

private theorem circleKernel_le (L : ActualNumericLabels l (rawChart l e0 P) d m) :
    fullCircleSetoid l P ≤ Setoid.ker (nativeCircleLabel l e0 L.val) := by
  apply Setoid.eqvGen_le
  intro x y hxy
  cases hxy with
  | mate z=>
    have h:=L.property (slotChart l e0 z)
    rw [rawChart_mate,actualNumericCoordinate_eq,actualNumericCoordinate_eq,
      ←slotChart_row,←slotChart_row,←slotChart_circle,←slotChart_circle] at h
    exact congrArg Prod.snd h

noncomputable def labelsFromActual
    (L : ActualNumericLabels l (rawChart l e0 P) d m) : NumericLabels l P d m :=
  (Quotient.lift (nativeRowLabel l e0 L.val) (fun _ _ h=>rowKernel_le l e0 P L h),
    Quotient.lift (nativeCircleLabel l e0 L.val) (fun _ _ h=>circleKernel_le l e0 P L h))

theorem labelsFromActual_proper (L : ActualNumericLabels l (rawChart l e0 P) d m) :
    FullProper l P (labelsFromActual l e0 P L).2 := by
  constructor
  · intro b
    change actualCircleLabel l L.val (circleChart l e0 (.inl (b,0))) ≠
      actualCircleLabel l L.val (circleChart l e0 (.inl (b,1)))
    rw [circleChart,portChart_protected l e0 (Fin 2) b 0,
      portChart_protected l e0 (Fin 2) b 1]
    exact (L.val b).coordinate_distinct (e0 b)
  · intro b e
    change (L.val b).coordinate ((circleChart l e0 (.inr ⟨b,(e,0)⟩)).2) ≠ 
      (L.val b).coordinate ((circleChart l e0 (.inr ⟨b,(e,1)⟩)).2)
    change (L.val b).coordinate ((portChart l e0 (Fin 2) (.inr ⟨b,(e,0)⟩)).2) ≠
      (L.val b).coordinate ((portChart l e0 (Fin 2) (.inr ⟨b,(e,1)⟩)).2)
    simpa only [portChart_path] using
      (L.val b).coordinate_distinct (ProtectedPath.rotation (e0 b) e.castSucc)

noncomputable def rowFromNative (L : NumericLabels l P d m) (a : ActualRow l) : Fin m :=
  L.1 (Quotient.mk _ ((rowChart l e0).symm a))
noncomputable def circleFromNative (L : NumericLabels l P d m) (a : ActualCircle l) : Fin d :=
  L.2 (Quotient.mk _ ((circleChart l e0).symm a))

@[simp] theorem rowFromNative_apply (L : NumericLabels l P d m) (a : NativeRow l) :
    rowFromNative l e0 P L (rowChart l e0 a)=L.1 (Quotient.mk _ a) := by
  simp only [rowFromNative,Equiv.symm_apply_apply]
@[simp] theorem circleFromNative_apply (L : NumericLabels l P d m) (a : NativeCircle l) :
    circleFromNative l e0 P L (circleChart l e0 a)=L.2 (Quotient.mk _ a) := by
  simp only [circleFromNative,Equiv.symm_apply_apply]

noncomputable def actualFromNative (L : ProperNumericLabels l P d m) : ActualLabels l d m :=
  fun b=>{
    sample:=fun a=>rowFromNative l e0 P L.val ⟨b,a⟩
    coordinate:=fun c=>circleFromNative l e0 P L.val ⟨b,c⟩
    coordinate_distinct:=by
      intro e
      obtain ⟨x,hx⟩:=(portChart l e0 (Fin 2)).surjective ⟨b,(e,0)⟩
      -- The circle port chart does not depend on its port argument.
      have hcases : e=e0 b ∨∃q : Fin (l b),e=ProtectedPath.rotation (e0 b) q.castSucc := by
        cases x with
        | inl x=>
          rcases x with ⟨a,u⟩
          rw [portChart_protected] at hx
          have ha : a=b:=congrArg Sigma.fst hx
          subst a
          have he:=congrArg (fun z : ActualCircle l=>z.2.1.val) hx
          exact Or.inl (Fin.ext he.symm)
        | inr x=>
          rcases x with ⟨a,q,u⟩
          rw [portChart_path] at hx
          have ha : a=b:=congrArg Sigma.fst hx
          subst a
          have he:=congrArg (fun z : ActualCircle l=>z.2.1.val) hx
          exact Or.inr ⟨q,Fin.ext he.symm⟩
      rcases hcases with he | ⟨q,he⟩
      · subst e
        have h0:=circleFromNative_apply l e0 P L.val (.inl (b,0))
        have h1:=circleFromNative_apply l e0 P L.val (.inl (b,1))
        rw [circleChart,portChart_protected] at h0 h1
        intro h
        exact L.property.1 b (h0.symm.trans (h.trans h1))
      · subst e
        have h0:=circleFromNative_apply l e0 P L.val (.inr ⟨b,(q,0)⟩)
        have h1:=circleFromNative_apply l e0 P L.val (.inr ⟨b,(q,1)⟩)
        rw [circleChart,portChart_path] at h0 h1
        intro h
        exact L.property.2 b q (h0.symm.trans (h.trans h1)) }

private theorem actualFromNative_row (L : ProperNumericLabels l P d m) (a : ActualRow l) :
    actualRowLabel l (actualFromNative l e0 P L) a=rowFromNative l e0 P L.val a := rfl
private theorem actualFromNative_circle (L : ProperNumericLabels l P d m) (a : ActualCircle l) :
    actualCircleLabel l (actualFromNative l e0 P L) a=circleFromNative l e0 P L.val a := rfl

noncomputable def actualNumericFromNative (L : ProperNumericLabels l P d m) :
    ActualNumericLabels l (rawChart l e0 P) d m := by
  refine ⟨actualFromNative l e0 P L,?_⟩
  intro z
  obtain ⟨w,rfl⟩:=(slotChart l e0).surjective z
  rw [rawChart_mate,actualNumericCoordinate_eq,actualNumericCoordinate_eq,
    actualFromNative_row,actualFromNative_row,actualFromNative_circle,actualFromNative_circle,
    ←slotChart_row,←slotChart_row,←slotChart_circle,←slotChart_circle,
    rowFromNative_apply,rowFromNative_apply,circleFromNative_apply,circleFromNative_apply]
  apply Prod.ext
  · exact congrArg L.val.1 (Quotient.sound (MultiWalkSource.rowSetoid_mate _ _ _ P w))
  · exact congrArg L.val.2 (Quotient.sound (fullCircleSetoid_mate l P w))

private theorem actualLabels_ext (L M : ActualLabels l d m)
    (hR : actualRowLabel l L=actualRowLabel l M) (hC : actualCircleLabel l L=actualCircleLabel l M) : L=M := by
  funext b
  apply GramWickLabeling.ext
  · funext a
    exact congrFun hR ⟨b,a⟩
  · funext c
    exact congrFun hC ⟨b,c⟩

noncomputable def actualSigmaNumericLabelsEquiv :
    ActualNumericLabels l (rawChart l e0 P) d m≃ProperNumericLabels l P d m where
  toFun L:=⟨labelsFromActual l e0 P L,labelsFromActual_proper l e0 P L⟩
  invFun:=actualNumericFromNative l e0 P
  left_inv L:=by
    apply Subtype.ext
    apply actualLabels_ext
    · funext a
      change actualRowLabel l (actualFromNative l e0 P
        ⟨labelsFromActual l e0 P L,labelsFromActual_proper l e0 P L⟩) a=actualRowLabel l L.val a
      rw [actualFromNative_row]
      change actualRowLabel l L.val (rowChart l e0 ((rowChart l e0).symm a))=actualRowLabel l L.val a
      rw [Equiv.apply_symm_apply]
    · funext c
      change actualCircleLabel l (actualFromNative l e0 P
        ⟨labelsFromActual l e0 P L,labelsFromActual_proper l e0 P L⟩) c=actualCircleLabel l L.val c
      rw [actualFromNative_circle]
      change actualCircleLabel l L.val (circleChart l e0 ((circleChart l e0).symm c))=actualCircleLabel l L.val c
      rw [Equiv.apply_symm_apply]
  right_inv L:=by
    apply Subtype.ext
    apply Prod.ext
    · funext q
      induction q using Quotient.inductionOn with
      | h a=>
        change actualRowLabel l (actualFromNative l e0 P L) (rowChart l e0 a)=L.val.1 (Quotient.mk _ a)
        rw [actualFromNative_row,rowFromNative_apply]
    · funext q
      induction q using Quotient.inductionOn with
      | h c=>
        change actualCircleLabel l (actualFromNative l e0 P L) (circleChart l e0 c)=L.val.2 (Quotient.mk _ c)
        rw [actualFromNative_circle,circleFromNative_apply]
end NativeNumerical

/-- True SigmaFin2 -> Sum numerical transport, with BOTH cyclic words and
all original proper pairs. No rotations are discarded. -/
private theorem sumSlot_numericCoordinate (l : Fin 2 → ℕ) (L : ActualLabels l d m) (z : ActualSlots l) :
    TwoTraceLeading.numericCoordinate (L 0) (L 1) (sumSlotChart l z)=actualNumericCoordinate l L z := by
  rcases z with ⟨⟨b,f⟩,v⟩
  fin_cases b <;> rfl

noncomputable def actualNumericSumEquiv (l : Fin 2 → ℕ) (P : ActualRaw l) :
    ActualNumericLabels l P d m≃TwoTraceLeading.NumericLabels (actualRawSumEquiv l P) d m :=
  (piTwoEquivProd (fun b=>GramWickLabeling (l b+1) d m)).subtypeEquiv (fun L=>by
    constructor
    · intro h z
      obtain ⟨w,rfl⟩:=(sumSlotChart l).surjective z
      change numericCoordinate (L 0) (L 1)
        ((actualRawSumEquiv l P).val (sumSlotChart l w))=
          numericCoordinate (L 0) (L 1) (sumSlotChart l w)
      rw [actualRawSumEquiv_mate,sumSlot_numericCoordinate,sumSlot_numericCoordinate]
      exact h w
    · intro h z
      have hh:=h (sumSlotChart l z)
      change numericCoordinate (L 0) (L 1)
        ((actualRawSumEquiv l P).val (sumSlotChart l z))=
          numericCoordinate (L 0) (L 1) (sumSlotChart l z) at hh
      rw [actualRawSumEquiv_mate,sumSlot_numericCoordinate,sumSlot_numericCoordinate] at hh
      exact hh)

noncomputable def properNumericLabelsEquiv (l : Fin 2 → ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) :
    TwoTraceLeading.NumericLabels (rawSumChart l e0 P) d m≃ProperNumericLabels l P d m :=
  (actualNumericSumEquiv l (rawChart l e0 P)).symm.trans (actualSigmaNumericLabelsEquiv l e0 P)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_distinct_clean_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean
open InitialWrapHermite
variable {n k d m : ℕ}

def lengths (n k : ℕ) : Fin 2  →  ℕ := ![n,k]
abbrev StationRaw (n k : ℕ) := StationaryTwoWalkSource.RawPairing sourceDegree n k

private def twoSigmaSum (A : Fin 2  →  Type) : (Σb,A b) ≃ A 0 ⊕ A 1 where
  toFun z := Fin.cases (motive:=fun b : Fin 2 => A b  →  A 0 ⊕ A 1)
    (fun x => .inl x)
    (fun b => Fin.cases (motive:=fun c : Fin 1 => A c.succ  →  A 0 ⊕ A 1)
      (fun x => .inr x) (fun e => Fin.elim0 e) b) z.1 z.2
  invFun := Sum.elim (fun x => ⟨0,x⟩) (fun x => ⟨1,x⟩)
  left_inv z := by rcases z with ⟨b,x⟩;fin_cases b <;> rfl
  right_inv z := by cases z <;> rfl

/-- Both endpoints retain their ORIGINAL copy; no source color is merged. -/
def edgeChart (n k : ℕ) : StationaryTwoWalkSource.Edge n k ≃ MultiWalkSource.Edge (lengths n k) :=
  (twoSigmaSum (fun b => Fin (lengths n k b))).symm

def factorChart (n k : ℕ) :
    StationaryTwoWalkSource.Factor SourceFactor n k ≃ NativeFactor (lengths n k) where
  toFun
    | .inl f => .inl f
    | .inr (e,u) => .inr ⟨(edgeChart n k e).1,((edgeChart n k e).2,u)⟩
  invFun
    | .inl f => .inl f
    | .inr ⟨b,(e,u)⟩ => .inr ((edgeChart n k).symm ⟨b,e⟩,u)
  left_inv z := by
    cases z with
    | inl f => rfl
    | inr z =>
      rcases z with ⟨e,u⟩
      have heta : (⟨((edgeChart n k) e).1,((edgeChart n k) e).2⟩ :
          MultiWalkSource.Edge (lengths n k))=(edgeChart n k) e := by
        cases (edgeChart n k) e
        rfl
      change Sum.inr ((edgeChart n k).symm _,u)=Sum.inr (e,u)
      rw [heta,Equiv.symm_apply_apply]
  right_inv z := by
    cases z with
    | inl f => rfl
    | inr z =>
      rcases z with ⟨b,e,u⟩
      exact congrArg (fun w : MultiWalkSource.Edge (lengths n k) =>
        (Sum.inr ⟨w.1,(w.2,u)⟩ : NativeFactor (lengths n k)))
        ((edgeChart n k).apply_symm_apply ⟨b,e⟩)

def rowChart (n k : ℕ) : StationaryTwoWalkSource.PhysicalRow Empty n k ≃ NativeRow (lengths n k) where
  toFun
    | .inl v => Empty.elim v
    | .inr (.inl p) => .inr ⟨0,p⟩
    | .inr (.inr p) => .inr ⟨1,p⟩
  invFun
    | .inl v => Empty.elim v
    | .inr p => .inr (twoSigmaSum (fun b => Fin (lengths n k b+1)) p)
  left_inv z := by cases z with | inl v => exact Empty.elim v | inr z => cases z <;> rfl
  right_inv z := by cases z with | inl v => exact Empty.elim v | inr z => rcases z with ⟨b,p⟩;fin_cases b <;> rfl

def circleChart (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle SourceCircle n k ≃ NativeCircle (lengths n k) where
  toFun
    | .inl c => .inl c
    | .inr (e,u) => .inr ⟨(edgeChart n k e).1,((edgeChart n k e).2,u)⟩
  invFun
    | .inl c => .inl c
    | .inr ⟨b,(e,u)⟩ => .inr ((edgeChart n k).symm ⟨b,e⟩,u)
  left_inv z := by
    cases z with
    | inl c => rfl
    | inr z =>
      rcases z with ⟨e,u⟩
      have heta : (⟨((edgeChart n k) e).1,((edgeChart n k) e).2⟩ :
          MultiWalkSource.Edge (lengths n k))=(edgeChart n k) e := by
        cases (edgeChart n k) e
        rfl
      change Sum.inr ((edgeChart n k).symm _,u)=Sum.inr (e,u)
      rw [heta,Equiv.symm_apply_apply]
  right_inv z := by
    cases z with
    | inl c => rfl
    | inr z =>
      rcases z with ⟨b,e,u⟩
      exact congrArg (fun w : MultiWalkSource.Edge (lengths n k) =>
        (Sum.inr ⟨w.1,(w.2,u)⟩ : NativeCircle (lengths n k)))
        ((edgeChart n k).apply_symm_apply ⟨b,e⟩)

theorem factorChart_degree (f : StationaryTwoWalkSource.Factor SourceFactor n k) :
    MultiWalkSource.degree sourceDegree (lengths n k) (factorChart n k f)=
      StationaryTwoWalkSource.degree sourceDegree n k f := by cases f <;> rfl

theorem factorChart_row (f : StationaryTwoWalkSource.Factor SourceFactor n k) :
    rowChart n k (StationaryTwoWalkSource.factorRow sourceAttachment n k f)=
      MultiWalkSource.factorRow sourceAttachment (lengths n k) (factorChart n k f) := by
  cases f with
  | inl f => rcases f with ⟨b,u⟩;fin_cases b <;> fin_cases u <;> rfl
  | inr f => rcases f with ⟨e,u⟩;cases e <;> rfl

theorem factorChart_circle (f : StationaryTwoWalkSource.Factor SourceFactor n k) :
    circleChart n k (StationaryTwoWalkSource.factorCircle sourceFactorCircle n k f)=
      nativeFactorCircle (lengths n k) (factorChart n k f) := by
  cases f with
  | inl f => rfl
  | inr f => rcases f with ⟨e,u⟩;cases e <;> fin_cases u <;> rfl

noncomputable def slotChart (n k : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) ≃ NativeSlots (lengths n k) :=
  OriginalColorChart.slotEquiv _ _ (factorChart n k) factorChart_degree
noncomputable def rawChart (n k : ℕ) : StationRaw n k ≃ NativeRaw (lengths n k) :=
  OriginalColorChart.rawPairingEquiv _ _ (factorChart n k) factorChart_degree

theorem rawChart_mate (P : StationRaw n k)
    (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k)) :
    (rawChart n k P).val (slotChart n k z)=slotChart n k (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorChart n k) factorChart_degree P z

@[simp] theorem slotChart_factor (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k)) :
    (slotChart n k z).1=factorChart n k z.1 := rfl

@[simp] theorem slotChart_source (f : SourceFactor) (v : Fin (sourceDegree f)) :
    slotChart n k ⟨.inl f,v⟩=⟨.inl f,v⟩ := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl

/-- The two full physical row quotients have precisely the same generators. -/
theorem rowSetoid_forward (P : StationRaw n k) :
    StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P  ≤ 
      Setoid.comap (rowChart n k)
        (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    change (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)).r
      (rowChart n k (StationaryTwoWalkSource.factorRow sourceAttachment n k (P.val z).1))
      (rowChart n k (StationaryTwoWalkSource.factorRow sourceAttachment n k z.1))
    rw [factorChart_row,factorChart_row]
    simpa only [rawChart_mate,slotChart_factor] using
      MultiWalkSource.rowSetoid_mate sourceDegree sourceAttachment (lengths n k) (rawChart n k P) (slotChart n k z)

theorem rowSetoid_backward (P : StationRaw n k) :
    MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)  ≤ 
      Setoid.comap (rowChart n k).symm
        (StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate w =>
    obtain ⟨z,rfl⟩ := (slotChart n k).surjective w
    change (StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P).r
      ((rowChart n k).symm (MultiWalkSource.factorRow sourceAttachment (lengths n k)
        ((rawChart n k P).val (slotChart n k z)).1))
      ((rowChart n k).symm (MultiWalkSource.factorRow sourceAttachment (lengths n k) (slotChart n k z).1))
    rw [rawChart_mate,slotChart_factor,slotChart_factor,←factorChart_row,←factorChart_row,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.rowSetoid_mate sourceDegree sourceAttachment n k P z

theorem rowSetoid_chart_iff (P : StationRaw n k)
    (x y : StationaryTwoWalkSource.PhysicalRow Empty n k) :
    (StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P).r x y  ↔ 
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)).r
        (rowChart n k x) (rowChart n k y) := by
  constructor
  · intro h
    have hh := rowSetoid_forward P h
    change (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)).r
      (rowChart n k x) (rowChart n k y) at hh
    exact hh
  · intro h
    have hh := rowSetoid_backward P h
    change (StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P).r
      ((rowChart n k).symm (rowChart n k x)) ((rowChart n k).symm (rowChart n k y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

/-- U is bottom, so the retained generator is ONLY equality. -/
theorem circleSetoid_forward (P : StationRaw n k) :
    StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P  ≤ 
      Setoid.comap (circleChart n k) (fullCircleSetoid (lengths n k) (rawChart n k P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    change (fullCircleSetoid (lengths n k) (rawChart n k P)).r
      (circleChart n k (StationaryTwoWalkSource.factorCircle sourceFactorCircle n k (P.val z).1))
      (circleChart n k (StationaryTwoWalkSource.factorCircle sourceFactorCircle n k z.1))
    rw [factorChart_circle,factorChart_circle]
    simpa only [rawChart_mate,slotChart_factor] using fullCircleSetoid_mate (lengths n k) (rawChart n k P) (slotChart n k z)
  | retained x y h =>
    change x=y at h
    subst y
    exact (fullCircleSetoid _ _).refl _

theorem circleSetoid_backward (P : StationRaw n k) :
    fullCircleSetoid (lengths n k) (rawChart n k P)  ≤ 
      Setoid.comap (circleChart n k).symm
        (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate w =>
    obtain ⟨z,rfl⟩ := (slotChart n k).surjective w
    change (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P).r
      ((circleChart n k).symm (nativeFactorCircle (lengths n k) ((rawChart n k P).val (slotChart n k z)).1))
      ((circleChart n k).symm (nativeFactorCircle (lengths n k) (slotChart n k z).1))
    rw [rawChart_mate,slotChart_factor,slotChart_factor,←factorChart_circle,←factorChart_circle,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.circleSetoid_mate sourceDegree sourceFactorCircle n k ⊥ P z

theorem circleSetoid_chart_iff (P : StationRaw n k)
    (x y : StationaryTwoWalkSource.PhysicalCircle SourceCircle n k) :
    (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P).r x y  ↔ 
      (fullCircleSetoid (lengths n k) (rawChart n k P)).r (circleChart n k x) (circleChart n k y) := by
  constructor
  · intro h
    have hh := circleSetoid_forward P h
    change (fullCircleSetoid (lengths n k) (rawChart n k P)).r
      (circleChart n k x) (circleChart n k y) at hh
    exact hh
  · intro h
    have hh := circleSetoid_backward P h
    change (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P).r
      ((circleChart n k).symm (circleChart n k x)) ((circleChart n k).symm (circleChart n k y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def rowQuotientChart (P : StationRaw n k) :
    Quotient (StationaryTwoWalkSource.rowSetoid sourceDegree sourceAttachment n k P) ≃
      Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (lengths n k) (rawChart n k P)) :=
  Quotient.congr (rowChart n k) (rowSetoid_chart_iff P)
noncomputable def circleQuotientChart (P : StationRaw n k) :
    Quotient (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P) ≃
      Quotient (fullCircleSetoid (lengths n k) (rawChart n k P)) :=
  Quotient.congr (circleChart n k) (circleSetoid_chart_iff P)

@[simp] theorem rowQuotientChart_mk (P : StationRaw n k)
    (x : StationaryTwoWalkSource.PhysicalRow Empty n k) :
    rowQuotientChart P (Quotient.mk _ x)=Quotient.mk _ (rowChart n k x) := rfl
@[simp] theorem circleQuotientChart_mk (P : StationRaw n k)
    (x : StationaryTwoWalkSource.PhysicalCircle SourceCircle n k) :
    circleQuotientChart P (Quotient.mk _ x)=Quotient.mk _ (circleChart n k x) := rfl

abbrev ChartLabels (P : StationRaw n k) (d m : ℕ) :=
  StationaryTwoWalkSource.NumericalLabels sourceDegree sourceAttachment sourceFactorCircle ⊥ n k P d m

def ChartProper (P : StationRaw n k)
    (g : Quotient (StationaryTwoWalkSource.circleSetoid sourceDegree sourceFactorCircle n k ⊥ P)  →  Fin d) : Prop :=
  (∀b : Fin 2,g (Quotient.mk _ (.inl (b,0))) ≠ g (Quotient.mk _ (.inl (b,1)))) ∧
    ∀e : StationaryTwoWalkSource.Edge n k,g (Quotient.mk _ (.inr (e,0))) ≠ g (Quotient.mk _ (.inr (e,1)))

noncomputable def numericalLabelsChart (P : StationRaw n k) :
    NumericLabels (lengths n k) (rawChart n k P) d m ≃ ChartLabels P d m where
  toFun X := (fun q => X.1 (rowQuotientChart P q),fun q => X.2 (circleQuotientChart P q))
  invFun X := (fun q => X.1 ((rowQuotientChart P).symm q),fun q => X.2 ((circleQuotientChart P).symm q))
  left_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

theorem fullProper_chart_iff (P : StationRaw n k)
    (g : Quotient (fullCircleSetoid (lengths n k) (rawChart n k P))  →  Fin d) :
    FullProper (lengths n k) (rawChart n k P) g  ↔ 
      ChartProper P (fun q => g (circleQuotientChart P q)) := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨hs,?_⟩
    intro e
    cases e with
    | inl e => exact hg 0 e
    | inr e => exact hg 1 e
  · rintro ⟨hs,hg⟩
    refine ⟨hs,?_⟩
    intro b e
    fin_cases b
    · exact hg (.inl e)
    · exact hg (.inr e)

noncomputable def properNumericalLabelsChart (P : StationRaw n k) :
    ProperNumericLabels (lengths n k) (rawChart n k P) d m ≃
      {X : ChartLabels P d m // ChartProper P X.2} :=
  Equiv.subtypeEquiv (numericalLabelsChart P) (fun X => fullProper_chart_iff P X.2)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean

end
