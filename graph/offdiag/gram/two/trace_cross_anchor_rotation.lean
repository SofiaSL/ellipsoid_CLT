import graph.offdiag.gram.two.trace
import graph.offdiag.gram.actual.tag_last_normalization
import graph.stationary.source_native_forest_family
import graph.stationary.source_gram
import graph.multi.walk.source_model
import graph.offdiag.gram.cyclic.permutation_uniqueness

/-!
# Trace cross anchor rotation

This module collects the following parts, each in its own section:

- `trace_protected_path_chart`
- `trace_cross_anchor_rotation`
-/

/-! ## `trace_protected_path_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}

abbrev RetainedFactor (ell : ℕ) := Fin 4 ⊕ GramTraceFactor ell
abbrev RetainedRow (ell : ℕ) := Fin ell
abbrev RetainedCircle (ell : ℕ) := Fin 2 ⊕ GramCoordinateOccurrence ell

def retainedDegree (ell : ℕ) : RetainedFactor ell  →  ℕ := fun _ => 1

def retainedAttachment (ell : ℕ) : RetainedFactor ell  →  RetainedRow ell ⊕ Fin 2
  | .inl u => .inr (if u.val < 2 then 1 else 0)
  | .inr f => .inl (gramFactorSample f)

def retainedFactorCircle (ell : ℕ) : RetainedFactor ell  →  RetainedCircle ell
  | .inl u => .inl (if u.val = 0 ∨ u.val = 2 then 0 else 1)
  | .inr f => .inr (gramFactorCoordinate f)

abbrev NativeFactor (n ell : ℕ) := StationaryGramSource.Factor (RetainedFactor ell) n
abbrev NativeRow (n ell : ℕ) := StationaryGramSource.PhysicalRow (RetainedRow ell) n
abbrev NativeCircle (n ell : ℕ) := StationaryGramSource.PhysicalCircle (RetainedCircle ell) n
abbrev NativeSlots (n ell : ℕ) := GlobalSlots (StationaryGramSource.degree (retainedDegree ell) n)
abbrev NativeRaw (n ell : ℕ) := StationaryGramSource.RawPairing (retainedDegree ell) n
abbrev ActualRow (n ell : ℕ) := Fin (n+1) ⊕ Fin ell
abbrev ActualCircle (n ell : ℕ) := GramCoordinateOccurrence (n+1) ⊕ GramCoordinateOccurrence ell

def rotation (e0 : Fin (n+1)) : Equiv.Perm (Fin (n+1)) := gramActualLastRotation e0

@[simp] theorem rotation_last (e0 : Fin (n+1)) : rotation e0 (Fin.last n) = e0 :=
  gramActualLastRotation_last e0

theorem rotation_next (e0 i : Fin (n+1)) :
    rotation e0 (nextIndex i) = nextIndex (rotation e0 i) :=
  gramActualLastRotation_next e0 i

@[simp] theorem rotation_zero (e0 : Fin (n+1)) : rotation e0 0 = nextIndex e0 := by
  have h := rotation_next e0 (Fin.last n)
  simpa only [nextIndex_last, rotation_last] using h

theorem rotation_apply (e0 i : Fin (n+1)) :
    rotation e0 i = gramChronologicalEdgeAt (by omega : 0 < n+1) (nextIndex e0) i.val := by
  have he : rotation e0 = finCycle (nextIndex e0) := by
    simpa only [rotation_zero] using
      gramNextCommutingPerm_eq_finCycle (rotation e0) (rotation_next e0)
  rw [he]
  apply Fin.ext
  simp only [finCycle_apply, Fin.val_add, gramChronologicalEdgeAt, Fin.val_mk]
  congr 1
  omega

private def switchMiddle (A B C : Type) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B where
  toFun := fun x => match x with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr b
    | .inr c => .inl (.inr c)
  invFun := fun x => match x with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr c) => .inr c
    | .inr b => .inl (.inr b)
  left_inv x := by cases x with | inl x => cases x <;> rfl | inr x => rfl
  right_inv x := by cases x with | inl x => cases x <;> rfl | inr x => rfl

/-- The one protected edge and the n other edges, with every port retained. -/
def protectedPortEquiv (V : Type) (n : ℕ) : V ⊕ (Fin n × V) ≃ Fin (n+1) × V where
  toFun := Sum.elim (fun v => (Fin.last n,v)) (fun x => (x.1.castSucc,x.2))
  invFun x := Fin.lastCases (.inl x.2) (fun e => .inr (e,x.2)) x.1
  left_inv x := by cases x <;> simp only [Sum.elim_inl, Sum.elim_inr,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv x := by
    rcases x with ⟨e,v⟩
    refine Fin.lastCases ?_ (fun e => ?_) e <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Sum.elim_inl, Sum.elim_inr]

def factorChart (e0 : Fin (n+1)) : NativeFactor n ell ≃ Factors (n+1) ell :=
  (switchMiddle (Fin 4) (GramTraceFactor ell) (GramTraceFactor n)).trans
    (Equiv.sumCongr ((protectedPortEquiv (Fin 4) n).trans
      (Equiv.prodCongr (rotation e0) (Equiv.refl _))) (Equiv.refl _))

@[simp] theorem factorChart_protected (e0 : Fin (n+1)) (u : Fin 4) :
    factorChart (ell := ell) e0 (.inl (.inl u)) = .inl (e0,u) := by
  change Sum.inl (rotation e0 (Fin.last n),u) = _
  rw [rotation_last]

@[simp] theorem factorChart_copy1 (e0 : Fin (n+1)) (f : GramTraceFactor ell) :
    factorChart e0 (.inl (.inr f)) = .inr f := rfl

@[simp] theorem factorChart_gram (e0 : Fin (n+1)) (e : Fin n) (u : Fin 4) :
    factorChart (ell := ell) e0 (.inr (e,u)) = .inl (rotation e0 e.castSucc,u) := rfl

theorem factorChart_degree (e0 : Fin (n+1)) (f : NativeFactor n ell) :
    (fun _ : Factors (n+1) ell => 1) (factorChart e0 f) =
      StationaryGramSource.degree (retainedDegree ell) n f := by cases f <;> rfl

noncomputable def slotChart (e0 : Fin (n+1)) : NativeSlots n ell ≃ Slots (n+1) ell :=
  (OriginalColorChart.slotEquiv (StationaryGramSource.degree (retainedDegree ell) n)
    (fun _ : Factors (n+1) ell => 1) (factorChart e0) (factorChart_degree e0)).trans
      (Equiv.sumSigmaDistrib (fun _ : Factors (n+1) ell => Fin 1))

@[simp] theorem slotChart_color (e0 : Fin (n+1)) (z : NativeSlots n ell) :
    color (slotChart e0 z) = factorChart e0 z.1 := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f => cases f <;> rfl
  | inr f => rfl

private theorem actualColor_injective : Function.Injective (color (k := n+1) (ell := ell)) := by
  intro z w h
  cases z with
  | inl z => cases w with
    | inl w =>
      apply congrArg Sum.inl
      apply Sigma.ext (Sum.inl.inj h)
      exact heq_of_eq (Subsingleton.elim _ _)
    | inr w => exact False.elim (Sum.inl_ne_inr h)
  | inr z => cases w with
    | inl w => exact False.elim (Sum.inr_ne_inl h)
    | inr w =>
      apply congrArg Sum.inr
      apply Sigma.ext (Sum.inr.inj h)
      exact heq_of_eq (Subsingleton.elim _ _)

@[simp] theorem slotChart_protected (e0 : Fin (n+1)) (u : Fin 4) (v : Fin 1) :
    slotChart (ell := ell) e0 ⟨.inl (.inl u),v⟩ = .inl ⟨(e0,u),v⟩ := by
  apply actualColor_injective
  rw [slotChart_color, factorChart_protected]
  rfl

@[simp] theorem slotChart_copy1 (e0 : Fin (n+1)) (f : GramTraceFactor ell) (v : Fin 1) :
    slotChart e0 ⟨.inl (.inr f),v⟩ = .inr ⟨f,v⟩ := by
  apply actualColor_injective
  rw [slotChart_color, factorChart_copy1]
  rfl

@[simp] theorem slotChart_gram (e0 : Fin (n+1)) (e : Fin n) (u : Fin 4) (v : Fin 1) :
    slotChart (ell := ell) e0 ⟨.inr (e,u),v⟩ =
      .inl ⟨(rotation e0 e.castSucc,u),v⟩ := by
  apply actualColor_injective
  rw [slotChart_color, factorChart_gram]
  rfl

private noncomputable def rawColorEquiv (e0 : Fin (n+1)) :
    NativeRaw n ell ≃ Wick.Pairing (fun z : NativeSlots n ell => color (slotChart e0 z)) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    change color (slotChart e0 (P z))=color (slotChart e0 z) at hz
    rw [slotChart_color, slotChart_color] at hz
    exact hn z ((factorChart e0).injective hz)
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    change (P z).1=z.1 at hz
    apply hn z
    change color (slotChart e0 (P z))=color (slotChart e0 z)
    rw [slotChart_color, slotChart_color, hz]

noncomputable def rawEquiv (e0 : Fin (n+1)) : NativeRaw n ell ≃ Raw (n+1) ell :=
  (rawColorEquiv e0).trans (Wick.slotPairingEquiv (slotChart e0) color)

theorem rawEquiv_mate (e0 : Fin (n+1)) (P : NativeRaw n ell) (z : NativeSlots n ell) :
    (rawEquiv e0 P).val (slotChart e0 z) = slotChart e0 (P.val z) :=
  Wick.slotPairingEquiv_apply (slotChart e0) color (rawColorEquiv e0 P) z

def rowChart (e0 : Fin (n+1)) : NativeRow n ell ≃ ActualRow n ell :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (rotation e0) (Equiv.refl _))

@[simp] theorem rowChart_copy1 (e0 : Fin (n+1)) (a : Fin ell) :
    rowChart e0 (.inl a) = .inr a := rfl
@[simp] theorem rowChart_path (e0 p : Fin (n+1)) :
    rowChart (ell := ell) e0 (.inr p) = .inl (rotation e0 p) := rfl

def circleChart (e0 : Fin (n+1)) : NativeCircle n ell ≃ ActualCircle n ell :=
  (switchMiddle (Fin 2) (GramCoordinateOccurrence ell) (Fin n × Fin 2)).trans
    (Equiv.sumCongr ((protectedPortEquiv (Fin 2) n).trans
      (Equiv.prodCongr (rotation e0) (Equiv.refl _))) (Equiv.refl _))

@[simp] theorem circleChart_protected (e0 : Fin (n+1)) (u : Fin 2) :
    circleChart (ell := ell) e0 (.inl (.inl u)) = .inl (e0,u) := by
  change Sum.inl (rotation e0 (Fin.last n),u) = _
  rw [rotation_last]
@[simp] theorem circleChart_copy1 (e0 : Fin (n+1)) (c : GramCoordinateOccurrence ell) :
    circleChart e0 (.inl (.inr c)) = .inr c := rfl
@[simp] theorem circleChart_gram (e0 : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    circleChart (ell := ell) e0 (.inr (e,u)) = .inl (rotation e0 e.castSucc,u) := rfl

def actualFactorRow : Factors (n+1) ell  →  ActualRow n ell :=
  Sum.elim (Sum.inl ∘ gramFactorSample) (Sum.inr ∘ gramFactorSample)
def actualFactorCircle : Factors (n+1) ell  →  ActualCircle n ell :=
  Sum.elim (Sum.inl ∘ gramFactorCoordinate) (Sum.inr ∘ gramFactorCoordinate)

theorem factorChart_row (e0 : Fin (n+1)) (f : NativeFactor n ell) :
    rowChart e0 (StationaryGramSource.factorRow (retainedAttachment ell) n f) =
      actualFactorRow (factorChart e0 f) := by
  cases f with
  | inl f => cases f with
    | inl u =>
      fin_cases u <;>
        simp only [StationaryGramSource.factorRow, retainedAttachment,
          StationaryGramSource.endpoint, Sum.map_inr, rowChart_path,
          factorChart_protected, actualFactorRow, Sum.elim_inl, Function.comp_apply,
          gramFactorSample  ] <;> norm_num
    | inr f => rfl
  | inr f =>
    rcases f with ⟨e,u⟩
    fin_cases u <;>
      simp only [StationaryGramSource.factorRow, rowChart_path,
        factorChart_gram, actualFactorRow, Sum.elim_inl, Function.comp_apply,
        gramFactorSample] <;> norm_num <;>
      rw [←rotation_next, nextIndex_castSucc]

theorem factorChart_circle (e0 : Fin (n+1)) (f : NativeFactor n ell) :
    circleChart e0 (StationaryGramSource.factorCircle (retainedFactorCircle ell) n f) =
      actualFactorCircle (factorChart e0 f) := by
  cases f with
  | inl f => cases f with
    | inl u => rw [StationaryGramSource.factorCircle, retainedFactorCircle,
        circleChart_protected, factorChart_protected]; rfl
    | inr f => rfl
  | inr f =>
    rcases f with ⟨e,u⟩
    fin_cases u <;> rfl

theorem slotChart_row (e0 : Fin (n+1)) (z : NativeSlots n ell) :
    rowChart e0 (StationaryGramSource.factorRow (retainedAttachment ell) n z.1) =
      actualFactorRow (color (slotChart e0 z)) := by
  rw [slotChart_color]
  exact factorChart_row e0 z.1

theorem slotChart_circle (e0 : Fin (n+1)) (z : NativeSlots n ell) :
    circleChart e0 (StationaryGramSource.factorCircle (retainedFactorCircle ell) n z.1) =
      actualFactorCircle (color (slotChart e0 z)) := by
  rw [slotChart_color]
  exact factorChart_circle e0 z.1

/-- The native chart retains all original numerical coincidences. -/
def actualRowLabel (L : PairLabels (n+1) ell d m) : ActualRow n ell  →  Fin m :=
  Sum.elim L.1.sample L.2.sample

def actualCircleLabel (L : PairLabels (n+1) ell d m) : ActualCircle n ell  →  Fin d :=
  Sum.elim L.1.coordinate L.2.coordinate

theorem actual_numericCoordinate (L : PairLabels (n+1) ell d m) (z : Slots (n+1) ell) :
    numericCoordinate L.1 L.2 z =
      (actualRowLabel L (actualFactorRow (color z)),
        actualCircleLabel L (actualFactorCircle (color z))) := by cases z <;> rfl

def nativeRowLabel (e0 : Fin (n+1)) (L : PairLabels (n+1) ell d m) : NativeRow n ell  →  Fin m :=
  actualRowLabel L ∘ rowChart e0

def nativeCircleLabel (e0 : Fin (n+1)) (L : PairLabels (n+1) ell d m) : NativeCircle n ell  →  Fin d :=
  actualCircleLabel L ∘ circleChart e0

theorem slotChart_numericCoordinate (e0 : Fin (n+1)) (L : PairLabels (n+1) ell d m)
    (z : NativeSlots n ell) :
    numericCoordinate L.1 L.2 (slotChart e0 z) =
      (nativeRowLabel e0 L (StationaryGramSource.factorRow (retainedAttachment ell) n z.1),
        nativeCircleLabel e0 L (StationaryGramSource.factorCircle (retainedFactorCircle ell) n z.1)) := by
  rw [actual_numericCoordinate, ←slotChart_row, ←slotChart_circle]
  rfl

abbrev ChartLabels (P : NativeRaw n ell) (d m : ℕ) :=
  StationaryGramSource.NumericalLabels (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ n P d m

/-- Protected pair, all other-copy pairs, and ALL selected-path pairs. -/
def ChartCircleProper (P : NativeRaw n ell)
    (g : Quotient (StationaryGramSource.circleSetoid (retainedDegree ell)
      (retainedFactorCircle ell) n ⊥ P)  →  Fin d) : Prop :=
  g (Quotient.mk _ (.inl (.inl 0)))  ≠  g (Quotient.mk _ (.inl (.inl 1))) ∧
    (∀e : Fin ell, g (Quotient.mk _ (.inl (.inr (e,0))))  ≠ 
      g (Quotient.mk _ (.inl (.inr (e,1))))) ∧
    ∀e : Fin n, g (Quotient.mk _ (.inr (e,0)))  ≠  g (Quotient.mk _ (.inr (e,1)))

private theorem row_kernel_le (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : NumericLabels (rawEquiv e0 P) d m) :
    StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P  ≤ 
      Setoid.ker (nativeRowLabel e0 L.val) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    have hh := L.property (slotChart e0 z)
    rw [rawEquiv_mate, slotChart_numericCoordinate, slotChart_numericCoordinate] at hh
    exact congrArg Prod.fst hh

private theorem circle_kernel_le (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : NumericLabels (rawEquiv e0 P) d m) :
    StationaryGramSource.circleSetoid (retainedDegree ell) (retainedFactorCircle ell) n ⊥ P  ≤ 
      Setoid.ker (nativeCircleLabel e0 L.val) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    have hh := L.property (slotChart e0 z)
    rw [rawEquiv_mate, slotChart_numericCoordinate, slotChart_numericCoordinate] at hh
    exact congrArg Prod.snd hh
  | retained a b h =>
    change a = b at h
    subst b
    rfl

noncomputable def labelsFromActual (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : NumericLabels (rawEquiv e0 P) d m) : ChartLabels P d m :=
  (Quotient.lift (nativeRowLabel e0 L.val) (fun _ _ h => row_kernel_le e0 P L h),
    Quotient.lift (nativeCircleLabel e0 L.val) (fun _ _ h => circle_kernel_le e0 P L h))

theorem labelsFromActual_proper (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : NumericLabels (rawEquiv e0 P) d m) : ChartCircleProper P (labelsFromActual e0 P L).2 := by
  refine ⟨?_,?_,?_⟩
  · change actualCircleLabel L.val (circleChart e0 (.inl (.inl 0)))  ≠ 
      actualCircleLabel L.val (circleChart e0 (.inl (.inl 1)))
    rw [circleChart_protected, circleChart_protected]
    exact L.val.1.coordinate_distinct e0
  · intro e
    exact L.val.2.coordinate_distinct e
  · intro e
    exact L.val.1.coordinate_distinct (rotation e0 e.castSucc)

noncomputable def rowFromChart (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) : ActualRow n ell  →  Fin m :=
  fun a => L.1 (Quotient.mk _ ((rowChart e0).symm a))

noncomputable def circleFromChart (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) : ActualCircle n ell  →  Fin d :=
  fun c => L.2 (Quotient.mk _ ((circleChart e0).symm c))

@[simp] theorem rowFromChart_apply (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (a : NativeRow n ell) :
    rowFromChart e0 P L (rowChart e0 a) = L.1 (Quotient.mk _ a) := by
  simp only [rowFromChart, Equiv.symm_apply_apply]

@[simp] theorem circleFromChart_apply (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (c : NativeCircle n ell) :
    circleFromChart e0 P L (circleChart e0 c) = L.2 (Quotient.mk _ c) := by
  simp only [circleFromChart, Equiv.symm_apply_apply]

noncomputable def pairFromChart (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (hL : ChartCircleProper P L.2) : PairLabels (n+1) ell d m := by
  refine ({ sample := fun i => rowFromChart e0 P L (.inl i)
            coordinate := fun c => circleFromChart e0 P L (.inl c)
            coordinate_distinct := ?_ },
          { sample := fun i => rowFromChart e0 P L (.inr i)
            coordinate := fun c => circleFromChart e0 P L (.inr c)
            coordinate_distinct := ?_ })
  · intro i
    obtain ⟨a,rfl⟩ := (rotation e0).surjective i
    refine Fin.lastCases ?_ (fun e => ?_) a
    · rw [rotation_last]
      rw [←circleChart_protected e0 0, ←circleChart_protected e0 1,
        circleFromChart_apply, circleFromChart_apply]
      exact hL.1
    · rw [←circleChart_gram e0 e 0, ←circleChart_gram e0 e 1,
        circleFromChart_apply, circleFromChart_apply]
      exact hL.2.2 e
  · intro e
    rw [←circleChart_copy1 e0 (e,0), ←circleChart_copy1 e0 (e,1),
      circleFromChart_apply, circleFromChart_apply]
    exact hL.2.1 e

@[simp] theorem pairFromChart_row (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (hL : ChartCircleProper P L.2) (a : ActualRow n ell) :
    actualRowLabel (pairFromChart e0 P L hL) a = rowFromChart e0 P L a := by cases a <;> rfl

@[simp] theorem pairFromChart_circle (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (hL : ChartCircleProper P L.2) (c : ActualCircle n ell) :
    actualCircleLabel (pairFromChart e0 P L hL) c = circleFromChart e0 P L c := by cases c <;> rfl

theorem pairFromChart_coordinate (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (hL : ChartCircleProper P L.2) (z : NativeSlots n ell) :
    numericCoordinate (pairFromChart e0 P L hL).1 (pairFromChart e0 P L hL).2 (slotChart e0 z) =
      (L.1 (Quotient.mk _ (StationaryGramSource.factorRow (retainedAttachment ell) n z.1)),
        L.2 (Quotient.mk _ (StationaryGramSource.factorCircle (retainedFactorCircle ell) n z.1))) := by
  rw [actual_numericCoordinate, pairFromChart_row, pairFromChart_circle,
    ←slotChart_row, ←slotChart_circle, rowFromChart_apply, circleFromChart_apply]

noncomputable def actualFromLabels (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : ChartLabels P d m) (hL : ChartCircleProper P L.2) :
    NumericLabels (rawEquiv e0 P) d m := by
  refine ⟨pairFromChart e0 P L hL,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := (slotChart e0).surjective z
  rw [rawEquiv_mate, pairFromChart_coordinate, pairFromChart_coordinate]
  apply Prod.ext
  · exact congrArg L.1 (Quotient.sound (StationaryGramSource.rowSetoid_mate
      (retainedDegree ell) (retainedAttachment ell) n P w))
  · exact congrArg L.2 (Quotient.sound (StationaryGramSource.circleSetoid_mate
      (retainedDegree ell) (retainedFactorCircle ell) n ⊥ P w))

private theorem pairLabels_ext (L M : PairLabels (n+1) ell d m)
    (hR : actualRowLabel L = actualRowLabel M) (hC : actualCircleLabel L = actualCircleLabel M) : L = M := by
  apply Prod.ext
  · apply GramWickLabeling.ext
    · funext i; exact congrFun hR (.inl i)
    · funext c; exact congrFun hC (.inl c)
  · apply GramWickLabeling.ext
    · funext i; exact congrFun hR (.inr i)
    · funext c; exact congrFun hC (.inr c)

/-- Complete proper original labels and the actual native quotient-label
fiber are mutually inverse. No sample injection or selected image occurs. -/
noncomputable def numericLabelsEquiv (e0 : Fin (n+1)) (P : NativeRaw n ell) :
    NumericLabels (rawEquiv e0 P) d m ≃ {L : ChartLabels P d m // ChartCircleProper P L.2} where
  toFun L := ⟨labelsFromActual e0 P L,labelsFromActual_proper e0 P L⟩
  invFun L := actualFromLabels e0 P L.val L.property
  left_inv L := by
    apply Subtype.ext
    apply pairLabels_ext
    · funext a
      change actualRowLabel (pairFromChart e0 P (labelsFromActual e0 P L)
        (labelsFromActual_proper e0 P L)) a=actualRowLabel L.val a
      rw [pairFromChart_row]
      change actualRowLabel L.val (rowChart e0 ((rowChart e0).symm a)) = actualRowLabel L.val a
      rw [Equiv.apply_symm_apply]
    · funext c
      change actualCircleLabel (pairFromChart e0 P (labelsFromActual e0 P L)
        (labelsFromActual_proper e0 P L)) c=actualCircleLabel L.val c
      rw [pairFromChart_circle]
      change actualCircleLabel L.val (circleChart e0 ((circleChart e0).symm c)) = actualCircleLabel L.val c
      rw [Equiv.apply_symm_apply]
  right_inv L := by
    apply Subtype.ext
    apply Prod.ext
    · funext q
      induction q using Quotient.inductionOn with
      | h a =>
        change actualRowLabel (pairFromChart e0 P L.val L.property) (rowChart e0 a) = L.val.1 (Quotient.mk _ a)
        rw [pairFromChart_row, rowFromChart_apply]
    · funext q
      induction q using Quotient.inductionOn with
      | h c =>
        change actualCircleLabel (pairFromChart e0 P L.val L.property) (circleChart e0 c) = L.val.2 (Quotient.mk _ c)
        rw [pairFromChart_circle, circleFromChart_apply]

abbrev ProperNativeWord (n ell d m : ℕ) :=
  ΣP : StationaryGramSource.LeadingInterval.ProperRaw (retainedDegree ell) (retainedFactorCircle ell) ⊥ n,
    NumericLabels (rawEquiv (Fin.last n) P.val) d m

/-- Numerical properness proves the actual parser domain. This is not a
universal GramProper assumption on arbitrary original raw pairings. -/
theorem native_gramProper_of_numeric (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (L : NumericLabels (rawEquiv e0 P) d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree ell) (retainedFactorCircle ell) ⊥ P :=
  StationaryGramSource.LeadingInterval.gramProper_of_label_distinct (retainedDegree ell)
    (retainedFactorCircle ell) ⊥ P (labelsFromActual e0 P L).2
      (labelsFromActual_proper e0 P L).2.2

/-- The complete original two-copy proper numerical family. Zero-length
second copies are included as carriers; an actual crossing gate later
forces positivity instead of assigning a false empty-trace component. -/
abbrev ActualNumericWord (k ell d m : ℕ) := ΣP : Raw k ell, NumericLabels P d m

abbrev NativeNumericWordAt (e0 : Fin (n+1)) (d m : ℕ) :=
  ΣP : NativeRaw n ell, NumericLabels (rawEquiv e0 P) d m

abbrev ProperNativeWordAt (e0 : Fin (n+1)) (d m : ℕ) :=
  ΣP : StationaryGramSource.LeadingInterval.ProperRaw (retainedDegree ell)
    (retainedFactorCircle ell) ⊥ n, NumericLabels (rawEquiv e0 P.val) d m

private noncomputable def addActualProperProofEquiv (e0 : Fin (n+1)) :
    NativeNumericWordAt (ell := ell) e0 d m ≃ ProperNativeWordAt (ell := ell) e0 d m where
  toFun X := ⟨⟨X.1,native_gramProper_of_numeric e0 X.1 X.2⟩,X.2⟩
  invFun X := ⟨X.1.val,X.2⟩
  left_inv X := by cases X; rfl
  right_inv X := by rcases X with ⟨⟨P,hp⟩,L⟩; rfl

/-- A real native word source for the checked maximal-forest parser:
ALL original raw matchings and ALL proper numerical labels, with actual
GramProper proved from those labels once. It adds no row/center gate. -/
noncomputable def actualNativeWordEquiv (e0 : Fin (n+1)) :
    ActualNumericWord (n+1) ell d m ≃ ProperNativeWordAt (ell := ell) e0 d m :=
  (Equiv.sigmaCongr (rawEquiv (ell := ell) e0) (fun _ => Equiv.refl _)).symm.trans
    (addActualProperProofEquiv e0)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_cross_anchor_rotation` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k ell d m : ℕ}

noncomputable def leftCrossingSlots (P : Raw k ell) : Finset (GramWickSlot k) :=
  Finset.univ.filter (fun z => copy (P.val (.inl z)) = (1 : Fin 2))

noncomputable def leftCrossingCount (P : Raw k ell) : ℕ := (leftCrossingSlots P).card
abbrev LeftCrossAnchor (P : Raw k ell) := {z : GramWickSlot k // z ∈ leftCrossingSlots P}

@[simp] theorem mem_leftCrossingSlots (P : Raw k ell) (z : GramWickSlot k) :
    z ∈ leftCrossingSlots P  ↔  copy (P.val (.inl z)) = (1 : Fin 2) := by
  simp only [leftCrossingSlots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem leftCrossingCount_eq_card_anchor (P : Raw k ell) :
    leftCrossingCount P = Nat.card (LeftCrossAnchor P) := by
  simp only [leftCrossingCount, LeftCrossAnchor, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem leftCrossingCount_pos_iff (P : Raw k ell) :
    0 < leftCrossingCount P  ↔  Nonempty (LeftCrossAnchor P) := by
  rw [leftCrossingCount_eq_card_anchor]
  constructor
  · intro h; exact (Nat.card_pos_iff.mp h).1
  · intro h; exact Nat.card_pos_iff.mpr ⟨h,inferInstance⟩

/-- For these TWO literal original trace copies, positive left-crossing
multiplicity is exactly the centered whole-copy survivor predicate. -/
theorem leftCrossingCount_pos_iff_no_isolated (P : Raw k ell) :
    0 < leftCrossingCount P  ↔  Wick.isolatedCopies copy P = ∅ := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Finset.card_pos.mp h
    have hz1 := (mem_leftCrossingSlots P z).mp hz
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hi := (Finset.mem_filter.mp hb).2
    fin_cases b
    · have hh := hi (.inl z) rfl
      rw [hz1] at hh
      exact (by decide : (1 : Fin 2)  ≠  0) hh
    · have hh := hi (P.val (.inl z)) hz1
      rw [P.property.1] at hh
      exact (by decide : (0 : Fin 2)  ≠  1) hh
  · intro h
    obtain ⟨z,hz,hcross⟩ := Wick.crossing_of_no_isolated copy P h (0 : Fin 2)
    cases z with
    | inr z => exact False.elim ((by decide : (1 : Fin 2)  ≠  0) hz)
    | inl z =>
      apply Finset.card_pos.mpr
      refine ⟨z,(mem_leftCrossingSlots P z).mpr ?_⟩
      cases hp : P.val (.inl z) with
      | inl w => exact False.elim (hcross (by rw [hp]; rfl))
      | inr w => rfl

noncomputable def slotRotation (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    Equiv.Perm (Slots k ell) := Equiv.sumCongr (gramSlotReindex e) (gramSlotReindex f)

def factorRotation (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    Equiv.Perm (Factors k ell) := Equiv.sumCongr (gramFactorReindex e) (gramFactorReindex f)

@[simp] theorem slotRotation_color (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (z : Slots k ell) : color (slotRotation e f z) = factorRotation e f (color z) := by cases z <;> rfl

@[simp] theorem slotRotation_copy (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (z : Slots k ell) : copy (slotRotation e f z) = copy z := by cases z <;> rfl

@[simp] theorem slotRotation_symm (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    slotRotation e.symm f.symm = (slotRotation e f).symm := by
  apply Equiv.ext
  intro z
  cases z <;> simp only [slotRotation, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    gramSlotReindex_symm] <;> rfl

noncomputable def rawReindex (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) : Raw k ell := by
  let E := slotRotation e f
  refine ⟨E.trans (P.val.trans E.symm),?_,?_⟩
  · intro z
    change E.symm (P.val (E (E.symm (P.val (E z))))) = z
    rw [Equiv.apply_symm_apply, P.property.1, Equiv.symm_apply_apply]
  · intro z hz
    have hh := congrArg (factorRotation e f) hz
    have hE (w : Slots k ell) : factorRotation e f (color (E.symm w)) = color w := by
      rw [←slotRotation_color, Equiv.apply_symm_apply]
    change factorRotation e f (color (E.symm (P.val (E z)))) = factorRotation e f (color z) at hh
    rw [hE, ←slotRotation_color] at hh
    exact P.property.2 (E z) hh

@[simp] theorem rawReindex_apply (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) (z : Slots k ell) :
    (rawReindex P e f).val z = (slotRotation e f).symm (P.val (slotRotation e f z)) := rfl

theorem rawReindex_mate (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) (z : Slots k ell) :
    slotRotation e f ((rawReindex P e f).val z) = P.val (slotRotation e f z) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem rawReindex_symm (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    rawReindex (rawReindex P e f) e.symm f.symm = P := by
  apply Wick.Pairing.ext
  intro z
  simp only [rawReindex_apply, slotRotation_symm, Equiv.symm_symm,
    Equiv.apply_symm_apply ]

theorem leftCrossingSlots_reindex_iff (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) (z : GramWickSlot k) :
    z ∈ leftCrossingSlots (rawReindex P e f)  ↔  gramSlotReindex e z ∈ leftCrossingSlots P := by
  have h := congrArg copy (rawReindex_mate P e f (.inl z))
  rw [slotRotation_copy] at h
  change copy ((rawReindex P e f).val (.inl z)) = copy (P.val (.inl (gramSlotReindex e z))) at h
  simp only [mem_leftCrossingSlots, h]

noncomputable def leftCrossAnchorRotationEquiv (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    LeftCrossAnchor (rawReindex P e f) ≃ LeftCrossAnchor P where
  toFun z := ⟨gramSlotReindex e z.val,(leftCrossingSlots_reindex_iff P e f z.val).mp z.property⟩
  invFun z := ⟨(gramSlotReindex e).symm z.val,by
    apply (leftCrossingSlots_reindex_iff P e f _).mpr
    simpa only [Equiv.apply_symm_apply] using z.property⟩
  left_inv z := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv z := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _

@[simp] theorem leftCrossingCount_reindex (P : Raw k ell)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell)) :
    leftCrossingCount (rawReindex P e f) = leftCrossingCount P := by
  rw [leftCrossingCount_eq_card_anchor, leftCrossingCount_eq_card_anchor]
  exact Nat.card_congr (leftCrossAnchorRotationEquiv P e f)

def labelReindex (X : GramWickLabeling k d m) (e : Equiv.Perm (Fin k)) : GramWickLabeling k d m where
  sample i := X.sample (e i)
  coordinate c := X.coordinate (e c.1,c.2)
  coordinate_distinct i := X.coordinate_distinct (e i)

@[simp] theorem labelReindex_symm (X : GramWickLabeling k d m) (e : Equiv.Perm (Fin k)) :
    labelReindex (labelReindex X e) e.symm = X := by
  apply GramWickLabeling.ext
  · funext i; exact congrArg X.sample (Equiv.apply_symm_apply e i)
  · funext c; exact congrArg (fun i => X.coordinate (i,c.2)) (Equiv.apply_symm_apply e c.1)

theorem labelReindex_numericCoordinate (X : GramWickLabeling k d m)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i) = nextIndex (e i)) (z : GramWickSlot k) :
    (labelReindex X e).numericCoordinate z.1 = X.numericCoordinate (gramSlotReindex e z).1 := by
  apply Prod.ext
  · exact congrArg X.sample (gramFactorReindex_sample e he z.1).symm
  · rfl

theorem numericCoordinate_reindex (L : PairLabels k ell d m)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) (z : Slots k ell) :
    numericCoordinate (labelReindex L.1 e) (labelReindex L.2 f) z =
      numericCoordinate L.1 L.2 (slotRotation e f z) := by
  cases z with
  | inl z => exact labelReindex_numericCoordinate L.1 e he z
  | inr z => exact labelReindex_numericCoordinate L.2 f hf z

abbrev NumericWord (k ell d m : ℕ) := ProtectedPath.ActualNumericWord k ell d m

def numericWordData (W : NumericWord k ell d m) : Raw k ell × PairLabels k ell d m := (W.1,W.2.val)

theorem numericWordData_injective : Function.Injective (numericWordData (k := k) (ell := ell) (d := d) (m := m)) := by
  rintro ⟨P,⟨L,hL⟩⟩ ⟨Q,⟨M,hM⟩⟩ h
  have hP : P = Q := congrArg (fun D : Raw k ell × PairLabels k ell d m => D.1) h
  subst Q
  have hL : L = M := congrArg (fun D : Raw k ell × PairLabels k ell d m => D.2) h
  subst M
  rfl

noncomputable def wordReindex (W : NumericWord k ell d m)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) : NumericWord k ell d m := by
  refine ⟨rawReindex W.1 e f,⟨(labelReindex W.2.val.1 e,labelReindex W.2.val.2 f),?_⟩⟩
  intro z
  rw [numericCoordinate_reindex _ e f he hf, numericCoordinate_reindex _ e f he hf,
    rawReindex_mate]
  exact W.2.property (slotRotation e f z)

@[simp] theorem wordReindex_raw (W : NumericWord k ell d m)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) :
    (wordReindex W e f he hf).1 = rawReindex W.1 e f := rfl

@[simp] theorem wordReindex_symm (W : NumericWord k ell d m)
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) :
    wordReindex (wordReindex W e f he hf) e.symm f.symm
      (gramReindex_symm_next e he) (gramReindex_symm_next f hf) = W := by
  apply numericWordData_injective
  apply Prod.ext
  · exact rawReindex_symm W.1 e f
  · apply Prod.ext
    · exact labelReindex_symm W.2.val.1 e
    · exact labelReindex_symm W.2.val.2 f

noncomputable def numericWordRotationEquiv
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) : NumericWord k ell d m ≃ NumericWord k ell d m where
  toFun W := wordReindex W e f he hf
  invFun W := wordReindex W e.symm f.symm (gramReindex_symm_next e he) (gramReindex_symm_next f hf)
  left_inv W := wordReindex_symm W e f he hf
  right_inv W := by
    simpa only [Equiv.symm_symm] using
      wordReindex_symm W e.symm f.symm (gramReindex_symm_next e he) (gramReindex_symm_next f hf)

abbrev CrossingNumericWord (k ell d m : ℕ) :=
  {W : NumericWord k ell d m // 0 < leftCrossingCount W.1}

noncomputable def crossingWordRotationEquiv
    (e : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin ell))
    (he : ∀i,e (nextIndex i) = nextIndex (e i))
    (hf : ∀i,f (nextIndex i) = nextIndex (f i)) :
    CrossingNumericWord k ell d m ≃ CrossingNumericWord k ell d m :=
  (numericWordRotationEquiv e f he hf).subtypeEquiv (fun W => by
    change (0 < leftCrossingCount W.1)  ↔  0 < leftCrossingCount (rawReindex W.1 e f)
    rw [leftCrossingCount_reindex])

/-- Both original mate legs are retained. This is computed pointing, not
an assertion that any cyclic action on untagged words is free. -/
theorem rawReindex_pointed_mate {n r : ℕ} (P : Raw (n+1) (r+1))
    (a : Fin (n+1)) (b : Fin (r+1)) (u v : Fin 4)
    (h : P.val (.inl ⟨(a,u),0⟩) = .inr ⟨(b,v),0⟩) :
    (rawReindex P (finCycle a) (finCycle b)).val (.inl ⟨(0,u),0⟩) = .inr ⟨(0,v),0⟩ := by
  apply (slotRotation (finCycle a) (finCycle b)).injective
  rw [rawReindex_mate]
  change P.val (.inl ⟨(finCycle a 0,u),0⟩) = .inr ⟨(finCycle b 0,v),0⟩
  simpa only [finCycle_apply, zero_add] using h

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
