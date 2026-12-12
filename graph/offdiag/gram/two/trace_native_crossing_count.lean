import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.matching.fiber_uncut_row_label
import graph.three
import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.stationary.source_native_forest_family
import graph.stationary.source_native
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel

/-!
# Trace native crossing count

This module collects the following parts, each in its own section:

- `trace_flat_euler_slack`
- `trace_native_anchor_family`: INERT75, UNCOMPILED. Genuine original cross-anchor gate on the complete native leading forest. Both original H1 anchor factors are retained source factors, so no endpoint-H2 exclusion is needed.
- `trace_native_crossing_count`: INERT75, UNCOMPILED. Actual crossing COUNT under one-copy native leading arrays. Count from the unchanged opposite-copy slots, using the same original mate involution; no freshness/cardinality oracle.
-/

/-! ## `trace_flat_euler_slack` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof MatchingEdges MatchingFiber

abbrev NativeFace (l : Fin 2  →  ℕ) := Fin 2 ⊕ MultiWalkSource.Edge l

def nativeFaceCircleEquiv (l : Fin 2  →  ℕ) : NativeFace l × Fin 2 ≃ NativeCircle l where
  toFun x := match x.1 with
    | .inl b => .inl (b,x.2)
    | .inr a => .inr ⟨a.1,(a.2,x.2)⟩
  invFun c := match c with
    | .inl (b,u) => (.inl b,u)
    | .inr ⟨b,(e,u)⟩ => (.inr ⟨b,e⟩,u)
  left_inv x := by rcases x with ⟨a,u⟩; cases a <;> rfl
  right_inv c := by cases c with | inl c => rfl | inr c => rfl

def nativeFaceSlot (l : Fin 2  →  ℕ) (a : NativeFace l) (u t : Fin 2) : NativeSlots l :=
  nativeCircleSlotEquiv l (nativeFaceCircleEquiv l (a,u),t)

def nativeFaceSlotEquiv (l : Fin 2  →  ℕ) : (NativeFace l × Fin 2) × Fin 2 ≃ NativeSlots l :=
  (Equiv.prodCongr (nativeFaceCircleEquiv l) (Equiv.refl _)).trans (nativeCircleSlotEquiv l)

@[simp] theorem nativeFaceSlot_source (l : Fin 2  →  ℕ) (b : Fin 2) (u t : Fin 2) :
    nativeFaceSlot l (.inl b) u t=nativeSourceSlot l b u t := rfl
@[simp] theorem nativeFaceSlot_gram (l : Fin 2  →  ℕ) (a : MultiWalkSource.Edge l) (u t : Fin 2) :
    nativeFaceSlot l (.inr a) u t=MultiWalkSource.gramSlot sourceDegree l a u t := rfl

theorem nativeCircleMatching_faceSlot (l : Fin 2  →  ℕ) (a : NativeFace l) (u t : Fin 2) :
    (nativeCircleMatching l).val (nativeFaceSlot l a u t)=nativeFaceSlot l a u t.rev :=
  nativeCircleMatching_chart l (nativeFaceCircleEquiv l (a,u)) t

theorem nativeAngularMatching_faceSlot (l : Fin 2  →  ℕ) (a : NativeFace l) (u t : Fin 2) :
    (nativeAngularMatching l).val (nativeFaceSlot l a u t)=nativeFaceSlot l a u.rev t := by
  cases a with
  | inl b => exact nativeAngularMatching_sourceSlot l b u t
  | inr a => exact nativeAngularMatching_gramSlot l a u t

def nativeSlotFace (l : Fin 2  →  ℕ) (z : NativeSlots l) : NativeFace l :=
  ((nativeFaceSlotEquiv l).symm z).1.1

@[simp] theorem nativeSlotFace_faceSlot (l : Fin 2  →  ℕ) (a : NativeFace l) (u t : Fin 2) :
    nativeSlotFace l (nativeFaceSlot l a u t)=a := by
  change (((nativeFaceSlotEquiv l).symm ((nativeFaceSlotEquiv l) ((a,u),t))).1.1)=a
  rw [Equiv.symm_apply_apply]

private theorem nativeQT_le_face (l : Fin 2  →  ℕ) :
    pairSetoid (nativeCircleMatching l) (nativeAngularMatching l)  ≤  Setoid.ker (nativeSlotFace l) := by
  apply sup_le
  · intro x y h
    rcases h with h|h
    · exact congrArg (nativeSlotFace l) h
    · rw [h]
      obtain ⟨⟨⟨a,u⟩,t⟩,rfl⟩ := (nativeFaceSlotEquiv l).surjective y
      change nativeSlotFace l ((nativeCircleMatching l).val (nativeFaceSlot l a u t))=
        nativeSlotFace l (nativeFaceSlot l a u t)
      rw [nativeCircleMatching_faceSlot,nativeSlotFace_faceSlot,nativeSlotFace_faceSlot]
  · intro x y h
    rcases h with h|h
    · exact congrArg (nativeSlotFace l) h
    · rw [h]
      obtain ⟨⟨⟨a,u⟩,t⟩,rfl⟩ := (nativeFaceSlotEquiv l).surjective y
      change nativeSlotFace l ((nativeAngularMatching l).val (nativeFaceSlot l a u t))=
        nativeSlotFace l (nativeFaceSlot l a u t)
      rw [nativeAngularMatching_faceSlot,nativeSlotFace_faceSlot,nativeSlotFace_faceSlot]

private theorem nativeQT_section_related (l : Fin 2  →  ℕ) (z : NativeSlots l) :
    (pairSetoid (nativeCircleMatching l) (nativeAngularMatching l)).r
      (nativeFaceSlot l (nativeSlotFace l z) 0 0) z := by
  let S := pairSetoid (nativeCircleMatching l) (nativeAngularMatching l)
  have hQ (w : NativeSlots l) : S.r ((nativeCircleMatching l).val w) w :=
    (le_sup_left : matchingSetoid (nativeCircleMatching l)  ≤  S) (Or.inr rfl)
  have hT (w : NativeSlots l) : S.r ((nativeAngularMatching l).val w) w :=
    (le_sup_right : matchingSetoid (nativeAngularMatching l)  ≤  S) (Or.inr rfl)
  obtain ⟨⟨⟨a,u⟩,t⟩,rfl⟩ := (nativeFaceSlotEquiv l).surjective z
  change S.r (nativeFaceSlot l (nativeSlotFace l (nativeFaceSlot l a u t)) 0 0) (nativeFaceSlot l a u t)
  rw [nativeSlotFace_faceSlot]
  fin_cases u <;> fin_cases t
  · exact S.refl _
  · change S.r (nativeFaceSlot l a 0 0) (nativeFaceSlot l a 0 1)
    have h0 : S.r (nativeFaceSlot l a 0 0) (nativeFaceSlot l a 0 1) := by
      simpa only [nativeCircleMatching_faceSlot,show (0 : Fin 2).rev=1 by decide] using
        S.symm (hQ (nativeFaceSlot l a 0 0))
    exact h0
  · change S.r (nativeFaceSlot l a 0 0) (nativeFaceSlot l a 1 0)
    have h0 : S.r (nativeFaceSlot l a 0 0) (nativeFaceSlot l a 1 0) := by
      simpa only [nativeAngularMatching_faceSlot,show (0 : Fin 2).rev=1 by decide] using
        S.symm (hT (nativeFaceSlot l a 0 0))
    exact h0
  · have h0 : S.r (nativeFaceSlot l a 0 0) (nativeFaceSlot l a 1 0) := by
      simpa only [nativeAngularMatching_faceSlot,show (0 : Fin 2).rev=1 by decide] using
        S.symm (hT (nativeFaceSlot l a 0 0))
    have h1 : S.r (nativeFaceSlot l a 1 0) (nativeFaceSlot l a 1 1) := by
      simpa only [nativeCircleMatching_faceSlot,show (0 : Fin 2).rev=1 by decide] using
        S.symm (hQ (nativeFaceSlot l a 1 0))
    exact S.trans h0 h1

noncomputable def nativeQTFaceQuotientEquiv (l : Fin 2  →  ℕ) :
    Quotient (pairSetoid (nativeCircleMatching l) (nativeAngularMatching l)) ≃ NativeFace l where
  toFun := Quotient.lift (nativeSlotFace l) (fun _ _ h => nativeQT_le_face l h)
  invFun a := Quotient.mk _ (nativeFaceSlot l a 0 0)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h z => exact Quotient.sound (nativeQT_section_related l z)
  right_inv a := nativeSlotFace_faceSlot l a 0 0

theorem nativeQTClasses_card (l : Fin 2  →  ℕ) :
    Nat.card (Quotient (pairSetoid (nativeCircleMatching l) (nativeAngularMatching l)))=
      (l 0+1)+(l 1+1) := by
  rw [Nat.card_congr (nativeQTFaceQuotientEquiv l)]
  simp only [NativeFace,MultiWalkSource.Edge,Nat.card_sum,Nat.card_sigma,Nat.card_fin,Fin.sum_univ_two]
  omega

theorem nativeRowSetoid_eq_image (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P=
      imageSetoid (nativeRawSlotMatching l P) (nativeSlotRow l) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z => exact Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | edge z => exact MultiWalkSource.rowSetoid_mate _ _ _ P z

theorem nativeCircleSetoid_eq_image (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    fullCircleSetoid l P=imageSetoid (nativeRawSlotMatching l P) (nativeSlotCircle l) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z => exact Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | edge z => exact fullCircleSetoid_mate l P z

theorem nativeCircleMatchingSetoid_eq_kernel (l : Fin 2  →  ℕ) :
    matchingSetoid (nativeCircleMatching l)=Setoid.ker (nativeSlotCircle l) := by
  apply le_antisymm
  · intro x y h
    rcases h with h|h
    · exact congrArg (nativeSlotCircle l) h
    · rw [h]
      exact nativeCircleMatching_circle l y
  · intro x y h
    obtain ⟨⟨a,u⟩,rfl⟩ := (nativeCircleSlotEquiv l).surjective x
    obtain ⟨⟨b,v⟩,rfl⟩ := (nativeCircleSlotEquiv l).surjective y
    change nativeSlotCircle l (nativeCircleSlotEquiv l (a,u))=
      nativeSlotCircle l (nativeCircleSlotEquiv l (b,v)) at h
    have hab : a=b := by simpa only [nativeCircleSlotEquiv_circle] using h
    subst b
    by_cases huv : u=v
    · exact Or.inl (congrArg (fun t => nativeCircleSlotEquiv l (a,t)) huv)
    · have hr : v.rev=u := by fin_cases u <;> fin_cases v <;> first | exact False.elim (huv rfl) | decide
      exact Or.inr ((nativeCircleMatching_chart l a v).trans
        (congrArg (fun t => nativeCircleSlotEquiv l (a,t)) hr)).symm

theorem nativeSlotRow_surjective (l : Fin 2  →  ℕ) : Function.Surjective (nativeSlotRow l) := by
  intro a
  cases a with
  | inl a => exact Empty.elim a
  | inr a =>
    rcases a with ⟨b,p⟩
    by_cases h : p.val < l b
    · let e : Fin (l b) := ⟨p.val,h⟩
      refine ⟨MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ 0 0,?_⟩
      change (.inr ⟨b,e.castSucc⟩ : NativeRow l)=.inr ⟨b,p⟩
      exact congrArg (fun q : Fin (l b+1) => (.inr ⟨b,q⟩ : NativeRow l)) (Fin.ext rfl)
    · refine ⟨nativeSourceSlot l b 0 0,?_⟩
      change (.inr ⟨b,Fin.last (l b)⟩ : NativeRow l)=.inr ⟨b,p⟩
      apply congrArg (fun q : Fin (l b+1) => (.inr ⟨b,q⟩ : NativeRow l))
      apply Fin.ext
      have hp := p.isLt
      change l b=p.val
      omega

theorem nativeRowJoinClasses_card (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    Nat.card (Quotient (pairSetoid (nativeRawSlotMatching l P) (nativeAngularMatching l) ⊔
      Setoid.ker (nativeSlotRow l)))=
      Nat.card (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)) := by
  have h := rowFiberQuotient_card (nativeRawSlotMatching l P) (nativeAngularMatching l)
    (nativeSlotRow l) (nativeSlotRow_surjective l) (nativeAngularMatching_row l)
  exact h.trans (congrArg (fun s : Setoid (NativeRow l) => Nat.card (Quotient s))
    (nativeRowSetoid_eq_image l P).symm)

theorem nativeCirclePairClasses_card (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    Nat.card (Quotient (pairSetoid (nativeRawSlotMatching l P) (nativeCircleMatching l)))=
      Nat.card (Quotient (fullCircleSetoid l P)) := by
  have hj : rowFiberJoin (nativeRawSlotMatching l P) (nativeCircleMatching l) (nativeSlotCircle l)=
      pairSetoid (nativeRawSlotMatching l P) (nativeCircleMatching l) := by
    unfold rowFiberJoin
    rw [←nativeCircleMatchingSetoid_eq_kernel]
    exact sup_eq_left.mpr le_sup_right
  have hf : Function.Surjective (nativeSlotCircle l) :=
    fun c => ⟨nativeCircleSlotEquiv l (c,0),nativeCircleSlotEquiv_circle l c 0⟩
  have h := rowFiberQuotient_card (nativeRawSlotMatching l P) (nativeCircleMatching l)
    (nativeSlotCircle l) hf (nativeCircleMatching_circle l)
  exact (congrArg (fun s : Setoid (NativeSlots l) => Nat.card (Quotient s)) hj.symm).trans
    (h.trans (congrArg (fun s : Setoid (NativeCircle l) => Nat.card (Quotient s))
      (nativeCircleSetoid_eq_image l P).symm))

private noncomputable def nativeRowSection (l : Fin 2  →  ℕ) (b : Fin 2) (p : Fin (l b+1)) : NativeSlots l :=
  Classical.choose (nativeSlotRow_surjective l (.inr ⟨b,p⟩))
private theorem nativeRowSection_spec (l : Fin 2  →  ℕ) (b : Fin 2) (p : Fin (l b+1)) :
    nativeSlotRow l (nativeRowSection l b p)=.inr ⟨b,p⟩ :=
  Classical.choose_spec (nativeSlotRow_surjective l (.inr ⟨b,p⟩))

private theorem nativeCopy_section_related (l : Fin 2  →  ℕ) (H : Setoid (NativeSlots l))
    (hQ : matchingSetoid (nativeCircleMatching l)  ≤  H) (hR : Setoid.ker (nativeSlotRow l)  ≤  H)
    (b : Fin 2) (p : Fin (l b+1)) : H.r (nativeSourceSlot l b 0 0) (nativeRowSection l b p) := by
  refine Fin.induction ?_ (fun i hi => ?_) p
  · have h0 : H.r (nativeSourceSlot l b 0 0) (nativeSourceSlot l b 0 1) := by
      have h := H.symm (hQ (Or.inr (rfl :
        (nativeCircleMatching l).val (nativeSourceSlot l b 0 0)=
        (nativeCircleMatching l).val (nativeSourceSlot l b 0 0))))
      simpa only [nativeCircleMatching_sourceSlot,show (0 : Fin 2).rev=1 by decide] using h
    exact H.trans h0 (hR (by
      change nativeSlotRow l (nativeSourceSlot l b 0 1)=nativeSlotRow l (nativeRowSection l b 0)
      rw [nativeRowSection_spec]
      rfl))
  · have hl : H.r (nativeRowSection l b i.castSucc)
        (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 0) := hR (by
      change nativeSlotRow l (nativeRowSection l b i.castSucc)=
        nativeSlotRow l (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 0)
      rw [nativeRowSection_spec]
      rfl)
    have hq : H.r (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 0)
        (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 1) := by
      have h := H.symm (hQ (Or.inr (rfl :
        (nativeCircleMatching l).val (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 0)=
        (nativeCircleMatching l).val (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 0))))
      simpa only [nativeCircleMatching_gramSlot,show (0 : Fin 2).rev=1 by decide] using h
    have hr : H.r (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 1)
        (nativeRowSection l b i.succ) := hR (by
      change nativeSlotRow l (MultiWalkSource.gramSlot sourceDegree l ⟨b,i⟩ 0 1)=
        nativeSlotRow l (nativeRowSection l b i.succ)
      rw [nativeRowSection_spec]
      rfl)
    exact H.trans hi (H.trans hl (H.trans hq hr))

noncomputable def nativeWholeSetoid (l : Fin 2  →  ℕ) (P : NativeRaw l) :=
  (pairSetoid (nativeRawSlotMatching l P) (nativeAngularMatching l) ⊔
    matchingSetoid (nativeCircleMatching l)) ⊔ Setoid.ker (nativeSlotRow l)

theorem nativeWholeClasses_card_le_two (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    Nat.card (Quotient (nativeWholeSetoid l P))  ≤  2 := by
  let H := nativeWholeSetoid l P
  have hQ : matchingSetoid (nativeCircleMatching l)  ≤  H := le_trans le_sup_right le_sup_left
  have hR : Setoid.ker (nativeSlotRow l)  ≤  H := le_sup_right
  let enc : Fin 2  →  Quotient H := fun b => Quotient.mk H (nativeSourceSlot l b 0 0)
  have hs : Function.Surjective enc := by
    intro q
    obtain ⟨z,rfl⟩ := Quotient.exists_rep q
    cases hz : nativeSlotRow l z with
    | inl a => exact Empty.elim a
    | inr a =>
      rcases a with ⟨b,p⟩
      refine ⟨b,Quotient.sound (H.trans (nativeCopy_section_related l H hQ hR b p) (hR ?_))⟩
      exact (nativeRowSection_spec l b p).trans hz.symm
  have h := Nat.card_le_card_of_surjective enc hs
  simpa only [Nat.card_fin] using h

/-- Genuine original-slot Euler with exactly two possible whole copies.
No proper fiber, source injection, or terminal cardinal bound is assumed. -/
theorem nativePairSlack_le_deficit_add_two (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    nativePairSlack l P  ≤  nativeDimensionDeficit l P+2 := by
  have h := ThreeMatching.row_join_euler (nativeRawSlotMatching l P) (nativeCircleMatching l)
    (nativeAngularMatching l) (Setoid.ker (nativeSlotRow l))
  rw [nativeRowJoinClasses_card,nativeCirclePairClasses_card,nativeQTClasses_card,nativeSlot_card] at h
  have hw := nativeWholeClasses_card_le_two l P
  have hh : 4*((l 0+1)+(l 1+1))/2=2*((l 0+1)+(l 1+1)) := by omega
  rw [hh] at h
  unfold nativePairSlack nativeDimensionDeficit
  change Nat.card (Quotient ((pairSetoid (nativeRawSlotMatching l P) (nativeAngularMatching l) ⊔
    matchingSetoid (nativeCircleMatching l)) ⊔ Setoid.ker (nativeSlotRow l)))  ≤  2 at hw
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_native_anchor_family` -/

section

/-! INERT75, UNCOMPILED. Genuine original cross-anchor gate on the
complete native leading forest. Both original H1 anchor factors are
retained source factors, so no endpoint-H2 exclusion is needed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval
variable {n N total ell : ℕ}

def protectedSourceSlot (ell n : ℕ) (u : Fin 4) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree ell) n) :=
  ⟨.inl (.inl u),⟨0,by change 0 < 1;omega⟩⟩

def copy1SourceSlot (ell n : ℕ) (f : GramTraceFactor ell) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree ell) n) :=
  ⟨.inl (.inr f),⟨0,by change 0 < 1;omega⟩⟩

def SourceAnchor (P : StationaryGramSource.RawPairing (retainedDegree ell) n)
    (u : Fin 4) (f : GramTraceFactor ell) : Prop :=
  P.val (protectedSourceSlot ell n u)=copy1SourceSlot ell n f

/-- This gate is exactly the actual ORIGINAL cross-copy mate, retaining
both factor colors and their unique original Hermite ordinal. -/
theorem sourceAnchor_iff_original (e : Fin (n+1))
    (P : StationaryGramSource.RawPairing (retainedDegree ell) n)
    (u : Fin 4) (f : GramTraceFactor ell) :
    SourceAnchor P u f ↔ 
      (rawEquiv e P).val (.inl ⟨(e,u),0⟩)=.inr ⟨f,0⟩ := by
  have hp:=rawEquiv_mate e P (protectedSourceSlot ell n u)
  have hs : slotChart (ell:=ell) e (protectedSourceSlot ell n u)=.inl ⟨(e,u),0⟩ :=
    slotChart_protected e u 0
  have ht : slotChart (ell:=ell) e (copy1SourceSlot ell n f)=.inr ⟨f,0⟩ :=
    slotChart_copy1 e f 0
  constructor
  · intro h
    rw [hs] at hp
    exact hp.trans ((congrArg (slotChart (ell:=ell) e) h).trans ht)
  · intro h
    apply (slotChart (ell:=ell) e).injective
    exact hp.symm.trans ((congrArg (rawEquiv e P).val hs).trans (h.trans ht.symm))

theorem rawLengthCast_sourceAnchor_iff (h : n=N)
    (P : StationaryGramSource.RawPairing (retainedDegree ell) n)
    (u : Fin 4) (f : GramTraceFactor ell) :
    SourceAnchor (rawLengthCast (retainedDegree ell) h P) u f ↔ SourceAnchor P u f := by
  cases h
  rfl

/-- COMPLETE arbitrary independent leading arrays preserve exactly the
actual retained anchor mate, in both directions. -/
theorem leadingArray_sourceAnchor_iff (g total n : ℕ) (hg : g ≤ n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree ell) n)
    (u : Fin 4) (f : GramTraceFactor ell) :
    SourceAnchor (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P) u f ↔ 
      SourceAnchor P u f := by
  let E:=leadingArrayOldSlots (retainedDegree ell) g total n hg A
  have hs : E (protectedSourceSlot ell n u)=protectedSourceSlot ell (n+total) u :=
    leadingArrayOldSlots_source (retainedDegree ell) g total n hg A (.inl u) (0 : Fin 1)
  have ht : E (copy1SourceSlot ell n f)=copy1SourceSlot ell (n+total) f :=
    leadingArrayOldSlots_source (retainedDegree ell) g total n hg A (.inr f) (0 : Fin 1)
  have hm:=leadingRawGapArrayInsert_old_mate (retainedDegree ell) g total n hg A P
    (protectedSourceSlot ell n u)
  change (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P).val
    (E (protectedSourceSlot ell n u))=E (P.val (protectedSourceSlot ell n u)) at hm
  rw [hs] at hm
  constructor
  · intro h
    apply E.injective
    exact hm.symm.trans (h.trans ht.symm)
  · intro h
    exact hm.trans ((congrArg E h).trans ht)

/-- The complete native decoder has the SAME original retained anchor
iff its TRUE shorter no-leading residual has that anchor. -/
theorem nativeRawForestDecode_sourceAnchor_iff (N : ℕ)
    (Z : NativeRawForestFamily (retainedDegree ell) (retainedFactorCircle ell) ⊥ N)
    (u : Fin 4) (f : GramTraceFactor ell) :
    SourceAnchor (nativeRawForestDecode (retainedDegree ell) (retainedFactorCircle ell) ⊥ Z).val u f ↔ 
      SourceAnchor Z.2.2.val.val u f := by
  change SourceAnchor (rawLengthCast (retainedDegree ell) (nativeRawForestLengthEq N Z.1)
    (leadingRawGapArrayInsert (retainedDegree ell) (Z.1.val+1) (N-Z.1.val) Z.1.val le_rfl
      Z.2.1 Z.2.2.val.val)) u f ↔ SourceAnchor Z.2.2.val.val u f
  rw [rawLengthCast_sourceAnchor_iff]
  exact leadingArray_sourceAnchor_iff _ _ _ _ _ _ u f

/-- Exact whole native raw-family restriction, not a selected-image
inequality. Numerical labels and original canonical rank are additional
actual fibers to transport, never discarded by this equivalence. -/
noncomputable def nativeAnchoredForestEquiv (N : ℕ) (u : Fin 4) (f : GramTraceFactor ell) :
    {Z : NativeRawForestFamily (retainedDegree ell) (retainedFactorCircle ell) ⊥ N //
      SourceAnchor Z.2.2.val.val u f}≃
      {P : ProperRaw (retainedDegree ell) (retainedFactorCircle ell) ⊥ N //SourceAnchor P.val u f} :=
  (nativeRawForestEquiv (retainedDegree ell) (retainedFactorCircle ell) ⊥ N).subtypeEquiv
    (fun Z=>(nativeRawForestDecode_sourceAnchor_iff N Z u f).symm)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_native_crossing_count` -/

section

/-! INERT75, UNCOMPILED. Actual crossing COUNT under one-copy native
leading arrays. Count from the unchanged opposite-copy slots, using the
same original mate involution; no freshness/cardinality oracle. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval
variable {k ell n total : ℕ}

abbrev RightCrossAnchor (P : Raw k ell) :=
  {z : GramWickSlot ell // copy (P.val (.inr z))=(0 : Fin 2)}

private theorem leftCross_has_right_mate (P : Raw k ell) (z : LeftCrossAnchor P) :
    ∃w : GramWickSlot ell,P.val (.inl z.val)=.inr w := by
  have hz : copy (P.val (.inl z.val))=(1 : Fin 2) := (Finset.mem_filter.mp z.property).2
  cases h : P.val (.inl z.val) with
  | inl w=>
    rw [h] at hz
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hz)
  | inr w=>exact ⟨w,rfl⟩

private theorem rightCross_has_left_mate (P : Raw k ell) (z : RightCrossAnchor P) :
    ∃w : GramWickSlot k,P.val (.inr z.val)=.inl w := by
  cases h : P.val (.inr z.val) with
  | inl w=>exact ⟨w,rfl⟩
  | inr w=>
    have hz:=z.property
    rw [h] at hz
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hz)

noncomputable def leftAnchorRight (P : Raw k ell) (z : LeftCrossAnchor P) : RightCrossAnchor P := by
  let w:=Classical.choose (leftCross_has_right_mate P z)
  have hw : P.val (.inl z.val)=.inr w := Classical.choose_spec (leftCross_has_right_mate P z)
  refine ⟨w,?_⟩
  have hi : P.val (.inr w)=.inl z.val := by rw [←hw,P.property.1]
  rw [hi]
  rfl

noncomputable def rightAnchorLeft (P : Raw k ell) (z : RightCrossAnchor P) : LeftCrossAnchor P := by
  let w:=Classical.choose (rightCross_has_left_mate P z)
  have hw : P.val (.inr z.val)=.inl w := Classical.choose_spec (rightCross_has_left_mate P z)
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  have hi : P.val (.inl w)=.inr z.val := by rw [←hw,P.property.1]
  rw [hi]
  rfl

@[simp] theorem leftAnchorRight_mate (P : Raw k ell) (z : LeftCrossAnchor P) :
    P.val (.inl z.val)=.inr (leftAnchorRight P z).val :=
  Classical.choose_spec (leftCross_has_right_mate P z)
@[simp] theorem rightAnchorLeft_mate (P : Raw k ell) (z : RightCrossAnchor P) :
    P.val (.inr z.val)=.inl (rightAnchorLeft P z).val :=
  Classical.choose_spec (rightCross_has_left_mate P z)

/-- Each cross-copy Wick PAIR is counted once, from either side. -/
noncomputable def leftRightAnchorEquiv (P : Raw k ell) : LeftCrossAnchor P≃RightCrossAnchor P where
  toFun:=leftAnchorRight P
  invFun:=rightAnchorLeft P
  left_inv z:=by
    apply Subtype.ext
    have h:=rightAnchorLeft_mate P (leftAnchorRight P z)
    rw [←leftAnchorRight_mate,P.property.1] at h
    exact (Sum.inl.inj h).symm
  right_inv z:=by
    apply Subtype.ext
    have h:=leftAnchorRight_mate P (rightAnchorLeft P z)
    rw [←rightAnchorLeft_mate,P.property.1] at h
    exact (Sum.inr.inj h).symm

theorem leftCrossingCount_eq_right (P : Raw k ell) :
    leftCrossingCount P=Nat.card (RightCrossAnchor P) := by
  simpa only [LeftCrossAnchor,leftCrossingCount,Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_congr (leftRightAnchorEquiv P)

namespace ProtectedPath

private def retainedSourceCopy (ell : ℕ) : RetainedFactor ell→ Fin 2 :=
  Sum.elim (fun _=>0) (fun _=>1)

private def nativeFactorCopy (ell : ℕ) {n : ℕ} : NativeFactor n ell→ Fin 2 :=
  Sum.elim (retainedSourceCopy ell) (fun _=>0)

def nativeSlotCopy (z : NativeSlots n ell) : Fin 2 :=
  nativeFactorCopy ell z.1

def nativeRightSlot (ell n : ℕ) (z : GramWickSlot ell) : NativeSlots n ell :=
  ⟨.inl (.inr z.1),z.2⟩

abbrev NativeRightCross (P : NativeRaw n ell) :=
  {z : GramWickSlot ell // nativeSlotCopy (P.val (nativeRightSlot ell n z))=(0 : Fin 2)}

theorem slotChart_copy (e : Fin (n+1)) (z : NativeSlots n ell) :
    copy (slotChart e z)=nativeSlotCopy z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>cases f with
    | inl u=>change Fin 1 at v;rw [slotChart_protected];rfl
    | inr f=>change Fin 1 at v;rw [slotChart_copy1];rfl
  | inr f=>rcases f with ⟨a,u⟩;change Fin 1 at v;rw [slotChart_gram];rfl

theorem rawEquiv_right_copy (e : Fin (n+1)) (P : NativeRaw n ell) (z : GramWickSlot ell) :
    copy ((rawEquiv e P).val (.inr z))=nativeSlotCopy (P.val (nativeRightSlot ell n z)) := by
  rcases z with ⟨f,v⟩
  rw [←slotChart_copy1 e f v,rawEquiv_mate,slotChart_copy]
  rfl

/-- An actual whole original crossing count can be measured on the
opposite copy, which this selected native parser retains LITERALLY. -/
theorem leftCrossingCount_eq_nativeRight (e : Fin (n+1)) (P : NativeRaw n ell) :
    leftCrossingCount (rawEquiv e P)=Nat.card (NativeRightCross P) := by
  rw [leftCrossingCount_eq_right]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z=>by rw [rawEquiv_right_copy]))

theorem leadingArrayOldSlots_copy (g total n : ℕ) (hg : g ≤ n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total)
    (z : NativeSlots n ell) :
    nativeSlotCopy (leadingArrayOldSlots (retainedDegree ell) g total n hg A z)=nativeSlotCopy z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    change Fin (retainedDegree ell f) at v
    simpa only [nativeSlotCopy,nativeFactorCopy,Sum.elim_inl] using congrArg (nativeSlotCopy (n:=n+total) (ell:=ell))
      (leadingArrayOldSlots_source (retainedDegree ell) g total n hg A f v)
  | inr f=>
    rcases f with ⟨a,u⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
    subst v
    obtain ⟨b,hb,_⟩ := leadingArrayOldSlots_gram (retainedDegree ell) g total n hg A a u
    change nativeSlotCopy (leadingArrayOldSlots (retainedDegree ell) g total n hg A
      (StationaryGramSource.LeadingInterval.gramSlot (retainedDegree ell) a u))=(0 : Fin 2)
    exact (congrArg (nativeSlotCopy (n:=n+total) (ell:=ell)) hb).trans rfl

theorem leadingArrayOldSlots_right (g total n : ℕ) (hg : g ≤ n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total) (z : GramWickSlot ell) :
    leadingArrayOldSlots (retainedDegree ell) g total n hg A (nativeRightSlot ell n z)=
      nativeRightSlot ell (n+total) z := by
  rcases z with ⟨f,v⟩
  exact leadingArrayOldSlots_source (retainedDegree ell) g total n hg A (.inr f) v

theorem leadingArray_right_mate_copy (g total n : ℕ) (hg : g ≤ n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total)
    (P : NativeRaw n ell) (z : GramWickSlot ell) :
    nativeSlotCopy ((leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P).val
      (nativeRightSlot ell (n+total) z))=nativeSlotCopy (P.val (nativeRightSlot ell n z)) := by
  have hm:=leadingRawGapArrayInsert_old_mate (retainedDegree ell) g total n hg A P (nativeRightSlot ell n z)
  rw [leadingArrayOldSlots_right] at hm
  rw [hm,leadingArrayOldSlots_copy]

/-- EXACT A invariance for the COMPLETE native array, for arbitrary actual
lower/upper protected-edge rotations. No raw image is dropped. -/
theorem leadingArray_leftCrossingCount (g total n : ℕ) (hg : g ≤ n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total)
    (P : NativeRaw n ell) (e0 : Fin (n+1)) (e1 : Fin (n+total+1)) :
    leftCrossingCount (rawEquiv e1 (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P))=
      leftCrossingCount (rawEquiv e0 P) := by
  rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z=>by rw [leadingArray_right_mate_copy]))

/-- Equality casts and a changed actual protected-edge position do not
alter A: it is measured by the same literal opposite-copy factors. -/
theorem rawLengthCast_leftCrossingCount {N : ℕ} (h : n=N) (P : NativeRaw n ell)
    (e0 : Fin (n+1)) (e1 : Fin (N+1)) :
    leftCrossingCount (rawEquiv e1 (rawLengthCast (retainedDegree ell) h P))=
      leftCrossingCount (rawEquiv e0 P) := by
  cases h
  rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]
  rfl

theorem nativeRawForestDecode_leftCrossingCount (N : ℕ) (e : Fin (N+1))
    (Z : NativeRawForestFamily (retainedDegree ell) (retainedFactorCircle ell) ⊥ N) :
    leftCrossingCount (rawEquiv e (nativeRawForestDecode (retainedDegree ell) (retainedFactorCircle ell) ⊥ Z).val)=
      leftCrossingCount (rawEquiv (Fin.last Z.1.val) Z.2.2.val.val) := by
  let A:=leadingRawGapArrayInsert (retainedDegree ell) (Z.1.val+1) (N-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val
  change leftCrossingCount (rawEquiv e (rawLengthCast (retainedDegree ell) (nativeRawForestLengthEq N Z.1) A))=_
  rw [rawLengthCast_leftCrossingCount (nativeRawForestLengthEq N Z.1) A
    (Fin.last (Z.1.val+(N-Z.1.val))) e]
  exact leadingArray_leftCrossingCount _ _ _ _ _ _ (Fin.last Z.1.val) _

/-- The true singleton chart never changes an old factor's copy. This
uses its original source/Gram factor formula, not an endpoint exclusion. -/
theorem singletonOldSlots_copy (e : Fin n) (π : Equiv.Perm (Fin 2)) (z : NativeSlots n ell) :
    nativeSlotCopy (StationaryGramSource.singletonSlotEquiv (retainedDegree ell) e π (.inl z))=
      nativeSlotCopy z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    change Fin (retainedDegree ell f) at v
    simpa only [nativeSlotCopy,nativeFactorCopy,Sum.elim_inl] using congrArg (nativeSlotCopy (n:=n+1) (ell:=ell))
      (StationaryGramSource.singletonSlotEquiv_source (retainedDegree ell) e π f v)
  | inr f=>
    change nativeFactorCopy ell (StationaryGramSource.singletonSlotEquiv (retainedDegree ell) e π
      (.inl ⟨.inr f,v⟩)).1=0
    rw [StationaryGramSource.singletonSlotEquiv_factor]
    rfl

theorem singleton_right_mate_copy (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : NativeRaw n ell) (z : GramWickSlot ell) :
    nativeSlotCopy ((StationaryGramSource.singletonRawInsert (retainedDegree ell) e π P).val
      (nativeRightSlot ell (n+1) z))=nativeSlotCopy (P.val (nativeRightSlot ell n z)) := by
  have hm:=StationaryGramSource.singletonRawInsert_old (retainedDegree ell) e π P (nativeRightSlot ell n z)
  have hs : StationaryGramSource.singletonSlotEquiv (retainedDegree ell) e π
      (.inl (nativeRightSlot ell n z))=nativeRightSlot ell (n+1) z :=
    StationaryGramSource.singletonSlotEquiv_source (retainedDegree ell) e π (.inr z.1) z.2
  rw [hs] at hm
  rw [hm,singletonOldSlots_copy]

/-- Exact A invariance for every genuine strict-interior singleton
insertion, including arbitrary lower dirty words and actual rotations. -/
theorem singleton_leftCrossingCount (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : NativeRaw n ell) (e0 : Fin (n+1)) (e1 : Fin (n+2)) :
    leftCrossingCount (rawEquiv e1 (StationaryGramSource.singletonRawInsert (retainedDegree ell) e π P))=
      leftCrossingCount (rawEquiv e0 P) := by
  rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z=>by rw [singleton_right_mate_copy]))

/-- Literal outgoing H1 pair of the protected copy-0 edge, attached at
its last path row. The held cross root is at the OTHER endpoint. -/
def terminalBoundary (ell : ℕ) : Fin 2↪RetainedFactor ell where
  toFun u:=.inl ⟨u.val,by have hu:=u.isLt;omega⟩
  inj' u v h:=Fin.ext (congrArg (fun f : RetainedFactor ell =>
    match f with | .inl w=>w.val | .inr _=>0) h)

private theorem terminalBoundary_degree (u : Fin 2) :
    retainedDegree ell (terminalBoundary ell u)=1 := rfl

theorem terminalSlot_ext {q : ℕ} (z w : NativeSlots q ell)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have h : u=v := Fin.ext hv
  subst v
  rfl

private theorem terminal_right_slot (π : Equiv.Perm (Fin 2)) (z : GramWickSlot ell) :
    StationaryGramSource.terminalSlotEquiv (n:=n) (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π (.inl (nativeRightSlot ell n z))=
      nativeRightSlot ell (n+1) z := by
  apply terminalSlot_ext
  · rw [StationaryGramSource.terminalSlotEquiv_factor]
    change StationaryGramSource.terminalFactorEquiv (n:=n) (terminalBoundary ell) π
      (.inl (.inl (.inr z.1)))=.inl (.inr z.1)
    apply StationaryGramSource.terminalFactorEquiv_source_other
    rintro ⟨u,h⟩
    cases h
  · rfl

/-- Swapping the selected copy's boundary pair with a selected Gram
pair preserves every old slot's ORIGINAL copy address. -/
theorem terminalOldSlots_copy (π : Equiv.Perm (Fin 2)) (z : NativeSlots n ell) :
    nativeSlotCopy (StationaryGramSource.terminalSlotEquiv (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π (.inl z))=nativeSlotCopy z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    cases f with
    | inr f=>
      have h : (⟨.inl (.inr f),v⟩ : NativeSlots n ell)=nativeRightSlot ell n ⟨f,v⟩ := rfl
      rw [h,terminal_right_slot]
      rfl
    | inl w=>
      change nativeFactorCopy ell (StationaryGramSource.terminalSlotEquiv (retainedDegree ell)
        (terminalBoundary ell) terminalBoundary_degree π
          (.inl ⟨.inl (.inl w),v⟩)).1=0
      rw [StationaryGramSource.terminalSlotEquiv_factor]
      change nativeFactorCopy ell (StationaryGramSource.terminalFactorEquiv (n:=n)
        (terminalBoundary ell) π (.inl (.inl (.inl w))))=0
      by_cases hw : w.val < 2
      · let u : Fin 2:=⟨w.val,hw⟩
        have hu : terminalBoundary ell u=.inl w := congrArg Sum.inl (Fin.ext rfl)
        rw [←hu,StationaryGramSource.terminalFactorEquiv_boundary]
        rfl
      · rw [StationaryGramSource.terminalFactorEquiv_source_other]
        · rfl
        · rintro ⟨u,hu⟩
          have hv:=congrArg (fun f : RetainedFactor ell =>
            match f with | .inl a=>a.val | .inr _=>0) hu
          change u.val=w.val at hv
          exact hw (hv ▸ u.isLt)
  | inr f=>
    rcases f with ⟨a,u⟩
    change nativeFactorCopy ell (StationaryGramSource.terminalSlotEquiv (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π (.inl ⟨.inr (a,u),v⟩)).1=0
    rw [StationaryGramSource.terminalSlotEquiv_factor]
    change nativeFactorCopy ell (StationaryGramSource.terminalFactorEquiv (n:=n)
      (terminalBoundary ell) π (.inl (.inr (a,u))))=0
    rw [StationaryGramSource.terminalFactorEquiv_old_gram]
    rfl

theorem terminal_right_mate_copy (π : Equiv.Perm (Fin 2))
    (P : NativeRaw n ell) (z : GramWickSlot ell) :
    nativeSlotCopy ((StationaryGramSource.terminalRawInsert (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π P).val
        (nativeRightSlot ell (n+1) z))=nativeSlotCopy (P.val (nativeRightSlot ell n z)) := by
  have hm:=StationaryGramSource.terminalRawInsert_old (retainedDegree ell)
    (terminalBoundary ell) terminalBoundary_degree π P (nativeRightSlot ell n z)
  rw [terminal_right_slot] at hm
  rw [hm,terminalOldSlots_copy]

/-- A is unchanged even by the genuine TERMINAL singleton surgery at
the unheld protected-edge endpoint, including an empty shorter path.
This raw identity does not assume or supply the later numerical reader. -/
theorem terminal_leftCrossingCount (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell)
    (e0 : Fin (n+1)) (e1 : Fin (n+2)) :
    leftCrossingCount (rawEquiv e1 (StationaryGramSource.terminalRawInsert
      (retainedDegree ell) (terminalBoundary ell) terminalBoundary_degree π P))=
      leftCrossingCount (rawEquiv e0 P) := by
  rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z=>by rw [terminal_right_mate_copy]))

private def heldCrossSlot (n ell : ℕ) (u : Fin 4) : NativeSlots n ell :=
  ⟨.inl (.inl u),(0 : Fin 1)⟩

private theorem terminal_held_slot (π : Equiv.Perm (Fin 2)) (u : Fin 4)
    (hu : 2  ≤  u.val) :
    StationaryGramSource.terminalSlotEquiv (n:=n) (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π (.inl (heldCrossSlot n ell u))=
        heldCrossSlot (n+1) ell u := by
  apply terminalSlot_ext
  · rw [StationaryGramSource.terminalSlotEquiv_factor]
    change StationaryGramSource.terminalFactorEquiv (n:=n) (terminalBoundary ell) π
      (.inl (.inl (.inl u)))=.inl (.inl u)
    apply StationaryGramSource.terminalFactorEquiv_source_other
    rintro ⟨v,hv⟩
    have h:=congrArg (fun f : RetainedFactor ell =>
      match f with | .inl a=>a.val | .inr _=>0) hv
    change v.val=u.val at h
    have hv':=v.isLt
    omega
  · rfl

/-- The ORIGINAL held cross mate itself is retained by terminal surgery,
not just its aggregate cardinality. The unheld u0/u1 source pair moves;
held u2/u3 and EVERY opposite-copy source slot remain literal. -/
theorem terminal_held_cross_anchor_iff (π : Equiv.Perm (Fin 2))
    (P : NativeRaw n ell) (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    (StationaryGramSource.terminalRawInsert (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π P).val (heldCrossSlot (n+1) ell u)=
        nativeRightSlot ell (n+1) z  ↔ 
      P.val (heldCrossSlot n ell u)=nativeRightSlot ell n z := by
  rw [←terminal_held_slot π u hu,StationaryGramSource.terminalRawInsert_old,
    ←terminal_right_slot π z]
  constructor
  · intro h
    exact Sum.inl.inj ((StationaryGramSource.terminalSlotEquiv (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π).injective h)
  · intro h
    exact congrArg (StationaryGramSource.terminalSlotEquiv (retainedDegree ell)
      (terminalBoundary ell) terminalBoundary_degree π) (congrArg Sum.inl h)

end ProtectedPath
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
