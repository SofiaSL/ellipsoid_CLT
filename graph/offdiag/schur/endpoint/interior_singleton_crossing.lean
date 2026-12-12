import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.multi.walk.source_model
import graph.multi.walk.clean.length_profile
import graph.offdiag.schur.endpoint.whole_copy_quotient
import graph.multi.walk.selected.one_walk
import graph.stationary.source_singleton

/-!
# Interior singleton crossing

This module collects the following parts, each in its own section:

- `multi_walk_chart`: Literal fixed-source MultiWalk chart for the original centered Schur endpoint family. The two H2 colors of each block remain distinct at length zero, and all numerical labels are transported without r
- `interior_singleton_crossing`: Actual strict-interior subdivision of a selected centered-Schur path. All original endpoint colors and groups stay fixed. Every original endpoint GROUP crosses before insertion iff it crosses afterwar
-/

/-! ## `multi_walk_chart` -/

section

/-! Literal fixed-source MultiWalk chart for the original centered Schur
endpoint family. The two H2 colors of each block remain distinct at
length zero, and all numerical labels are transported without relaxation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
variable {j : ℕ}

def endpointSourceDegree (j : ℕ) : SchurCyclicRoot j→ℕ:=fun _=>2

def endpointSourceAttachment (j : ℕ) :
    SchurCyclicRoot j→ MultiWalkSource.Attachment Empty (Fin j):=Sum.inr

def multiWalkFactorEquiv (l : Fin j→ℕ) :
    SchurEndpointFactor l ≃ MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) l:=
  Equiv.sumComm _ _

theorem multiWalkFactorEquiv_degree (l : Fin j→ℕ) (f : SchurEndpointFactor l) :
    MultiWalkSource.degree (endpointSourceDegree j) l (multiWalkFactorEquiv l f)=
      schurEndpointDegree l f := by cases f <;> rfl

noncomputable def multiWalkSlotEquiv (l : Fin j→ℕ) :
    Slot l ≃ GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) l):=
  OriginalColorChart.slotEquiv (schurEndpointDegree l)
    (MultiWalkSource.degree (endpointSourceDegree j) l)
    (multiWalkFactorEquiv l) (multiWalkFactorEquiv_degree l)

noncomputable def multiWalkRawEquiv (l : Fin j→ℕ) :
    SchurEndpointRawPairing l ≃ MultiWalkSource.RawPairing (endpointSourceDegree j) l:=
  OriginalColorChart.rawPairingEquiv (schurEndpointDegree l)
    (MultiWalkSource.degree (endpointSourceDegree j) l)
    (multiWalkFactorEquiv l) (multiWalkFactorEquiv_degree l)

@[simp] theorem multiWalkSlotEquiv_factor (l : Fin j→ℕ) (z : Slot l) :
    (multiWalkSlotEquiv l z).1=multiWalkFactorEquiv l z.1:=rfl

@[simp] theorem multiWalkSlotEquiv_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    multiWalkSlotEquiv l (endpointSlot l b t v)=⟨Sum.inl (b,t),v⟩:=rfl

@[simp] theorem multiWalkSlotEquiv_gramSlot (l : Fin j→ℕ) (b : Fin j)
    (e : Fin (l b)) (u t : Fin 2) :
    multiWalkSlotEquiv l (gramSlot l b e u t)=
      MultiWalkSource.gramSlot (endpointSourceDegree j) l ⟨b,e⟩ u t := by
  fin_cases u <;> fin_cases t <;> rfl

@[simp] theorem multiWalkRawEquiv_mate (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) (z : Slot l) :
    (multiWalkRawEquiv l P).val (multiWalkSlotEquiv l z)=multiWalkSlotEquiv l (P.val z):=
  OriginalColorChart.rawPairingEquiv_mate (schurEndpointDegree l)
    (MultiWalkSource.degree (endpointSourceDegree j) l)
    (multiWalkFactorEquiv l) (multiWalkFactorEquiv_degree l) P z

/-- Only an empty sum is added; no physical row is deleted. -/
def multiWalkRowEquiv (l : Fin j→ℕ) : Row l ≃ MultiWalkSource.Row Empty (Fin j) l where
  toFun:=Sum.inr
  invFun:=Sum.elim Empty.elim id
  left_inv _:=rfl
  right_inv a:=by cases a with | inl a=>exact a.elim | inr a=>rfl

@[simp] theorem multiWalkRowEquiv_apply (l : Fin j→ℕ) (a : Row l) :
    multiWalkRowEquiv l a=Sum.inr a:=rfl

@[simp] theorem multiWalkSlotEquiv_row (l : Fin j→ℕ) (z : Slot l) :
    MultiWalkSource.factorRow (endpointSourceAttachment j) l (multiWalkSlotEquiv l z).1=
      multiWalkRowEquiv l (slotRow l z) := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>rcases f with ⟨b,e,a⟩;fin_cases a <;> rfl
  | inr f=>rcases f with ⟨b,t⟩;rfl

private theorem row_le_multiWalk (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    rowSetoid P ≤ Setoid.comap (multiWalkRowEquiv l)
      (MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j) l
        (multiWalkRawEquiv l P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) (multiWalkRowEquiv l (slotRow l (P.val z)))
        (multiWalkRowEquiv l (slotRow l z))
    have hg:=MultiWalkSource.rowSetoid_mate (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) (multiWalkSlotEquiv l z)
    simpa only [multiWalkRawEquiv_mate,multiWalkSlotEquiv_row] using hg

private theorem multiWalk_le_row (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) ≤ Setoid.comap (multiWalkRowEquiv l).symm (rowSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate w=>
    obtain ⟨z,rfl⟩:=(multiWalkSlotEquiv l).surjective w
    change rowSetoid P
      ((multiWalkRowEquiv l).symm (MultiWalkSource.factorRow (endpointSourceAttachment j) l
        ((multiWalkRawEquiv l P).val (multiWalkSlotEquiv l z)).1))
      ((multiWalkRowEquiv l).symm (MultiWalkSource.factorRow (endpointSourceAttachment j) l
        (multiWalkSlotEquiv l z).1))
    rw [multiWalkRawEquiv_mate,multiWalkSlotEquiv_row,multiWalkSlotEquiv_row,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact rowSetoid_mate P z

/-- Exact physical-row relation, including true isolated row classes. -/
theorem multiWalkRow_rel_iff (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) (a b : Row l) :
    MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) (multiWalkRowEquiv l a) (multiWalkRowEquiv l b) ↔
        rowSetoid P a b := by
  constructor
  · intro h
    have hh:=multiWalk_le_row l P h
    change rowSetoid P ((multiWalkRowEquiv l).symm (multiWalkRowEquiv l a))
      ((multiWalkRowEquiv l).symm (multiWalkRowEquiv l b)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    change (Setoid.comap (multiWalkRowEquiv l)
      (MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j) l
        (multiWalkRawEquiv l P))).r a b
    exact row_le_multiWalk l P h

noncomputable def physicalNoSingletonRows (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) : Prop:=
  ∀a : Row l,∃b : Row l,b≠a ∧rowSetoid P b a

/-- This transports the actual parser domain; it does not assert that
all surviving centered pairings satisfy that domain. -/
theorem multiWalk_noSingletonRows_iff (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) ↔ physicalNoSingletonRows l P := by
  constructor
  · intro h a
    obtain ⟨b,hba,hrel⟩:=h (multiWalkRowEquiv l a)
    refine ⟨(multiWalkRowEquiv l).symm b,?_,?_⟩
    · intro he
      apply hba
      exact ((multiWalkRowEquiv l).apply_symm_apply b).symm.trans
        (congrArg (multiWalkRowEquiv l) he)
    · apply (multiWalkRow_rel_iff l P _ _).mp
      simpa only [Equiv.apply_symm_apply] using hrel
  · intro h a
    obtain ⟨b,rfl⟩:=(multiWalkRowEquiv l).surjective a
    obtain ⟨c,hcb,hrel⟩:=h b
    exact ⟨multiWalkRowEquiv l c,fun he=>hcb ((multiWalkRowEquiv l).injective he),
      (multiWalkRow_rel_iff l P c b).mpr hrel⟩

abbrev EndpointWalkCircle (l : Fin j→ℕ) :=
  SchurCyclicRoot j ⊕ (Σb : Fin j,Fin (l b)×Fin 2)

def multiWalkCircleEquiv (l : Fin j→ℕ) : Circle l ≃ EndpointWalkCircle l:=Equiv.sumComm _ _

def multiWalkFactorCircle (l : Fin j→ℕ) :
    MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) l → EndpointWalkCircle l
  | Sum.inl a=>Sum.inl a
  | Sum.inr ⟨b,e,a⟩=>Sum.inr ⟨b,e,((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).2⟩

@[simp] theorem multiWalkSlotEquiv_circle (l : Fin j→ℕ) (z : Slot l) :
    multiWalkFactorCircle l (multiWalkSlotEquiv l z).1=multiWalkCircleEquiv l (slotCircle l z) := by
  rcases z with ⟨f,v⟩
  cases f <;> rfl

/-- The coordinate map is transported on the SAME A,D,c. -/
def multiWalkCoordinate {d m : ℕ} (l : Fin j→ℕ) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j→ Fin d) :
    MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) l → Fin m×Fin d :=
  fun f=>schurEndpointCoordinate A D c ((multiWalkFactorEquiv l).symm f)

@[simp] theorem multiWalkSlotEquiv_coordinate {d m : ℕ} (l : Fin j→ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j→ Fin d) (z : Slot l) :
    multiWalkCoordinate l A D c (multiWalkSlotEquiv l z).1=schurEndpointCoordinate A D c z.1 := by
  change schurEndpointCoordinate A D c ((multiWalkFactorEquiv l).symm (multiWalkFactorEquiv l z.1))=_
  rw [Equiv.symm_apply_apply]

theorem multiWalk_preserving_iff {d m : ℕ} (l : Fin j→ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j→ Fin d) (P : SchurEndpointRawPairing l) :
    Wick.PreservesPartition
      (fun w=>multiWalkCoordinate l A D c w.1) (multiWalkRawEquiv l P) ↔
      Wick.PreservesPartition (fun z=>schurEndpointCoordinate A D c z.1) P := by
  constructor
  · intro h z
    have hh:=h (multiWalkSlotEquiv l z)
    simpa only [multiWalkRawEquiv_mate,multiWalkSlotEquiv_coordinate] using hh
  · intro h w
    obtain ⟨z,rfl⟩:=(multiWalkSlotEquiv l).surjective w
    rw [multiWalkRawEquiv_mate]
    change multiWalkCoordinate l A D c (multiWalkSlotEquiv l (P.val z)).1=
      multiWalkCoordinate l A D c (multiWalkSlotEquiv l z).1
    rw [multiWalkSlotEquiv_coordinate,multiWalkSlotEquiv_coordinate]
    exact h z

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `interior_singleton_crossing` -/

section

/-! Actual strict-interior subdivision of a selected centered-Schur path.
All original endpoint colors and groups stay fixed. Every original endpoint
GROUP crosses before insertion iff it crosses afterward; no terminal site,
copy-injection or numerical-independence premise is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j n : ℕ}

namespace EndpointInterior
abbrev Retained (l : Fin j → ℕ) (b : Fin j) :=
  MultiWalkSource.OpenClean.RetainedFactor (F:=SchurCyclicRoot j) l b

noncomputable def retainedDegree (l : Fin j → ℕ) (b : Fin j) : Retained l b → ℕ :=
  MultiWalkSource.OpenClean.retainedDegree (endpointSourceDegree j) l b

def retainedGroup (l : Fin j → ℕ) (b : Fin j) : Retained l b → Option (Fin j) :=
  Sum.elim (fun a => some a.1) (fun _ => none)

def stationaryGroup (l : Fin j → ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.Factor (Retained l b) n → Option (Fin j) :=
  Sum.elim (retainedGroup l b) (fun _ => none)

noncomputable def factorChart (l : Fin j → ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.Factor (Retained l b) n ≃ SchurEndpointFactor (setLength l b n) :=
  (MultiWalkSource.OpenClean.factorEquiv l b n).trans (Equiv.sumComm _ _)

private theorem sumComm_degree (L : Fin j → ℕ)
    (f : MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) L) :
    schurEndpointDegree L ((Equiv.sumComm _ _) f) =
      MultiWalkSource.degree (endpointSourceDegree j) L f := by
  cases f <;> rfl

theorem factorChart_degree (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (f : StationaryGramSource.Factor (Retained l b) n) :
    schurEndpointDegree (setLength l b n) (factorChart l b n f) =
      StationaryGramSource.degree (retainedDegree l b) n f :=
  (sumComm_degree (setLength l b n) _).trans
    (MultiWalkSource.OpenClean.factorEquiv_degree (endpointSourceDegree j) l b n f)

noncomputable def slotChart (l : Fin j → ℕ) (b : Fin j) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) ≃ Slot (setLength l b n) :=
  OriginalColorChart.slotEquiv _ _ (factorChart l b n) (factorChart_degree l b n)

noncomputable def rawChart (l : Fin j → ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.RawPairing (retainedDegree l b) n ≃
      SchurEndpointRawPairing (setLength l b n) :=
  OriginalColorChart.rawPairingEquiv _ _ (factorChart l b n) (factorChart_degree l b n)

theorem rawChart_mate (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    (rawChart l b n P).val (slotChart l b n z) = slotChart l b n (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorChart l b n) (factorChart_degree l b n) P z

@[simp] theorem slotChart_endpoint (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (a : Fin j) (t v : Fin 2) :
    slotChart l b n ⟨.inl (.inl (a,t)),v⟩ = endpointSlot (setLength l b n) a t v := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl

theorem slotChart_group (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    schurEndpointGroup (setLength l b n) (slotChart l b n z).1 =
      stationaryGroup l b n z.1 := by
  change schurEndpointGroup (setLength l b n) (factorChart l b n z.1) =
    stationaryGroup l b n z.1
  rcases z with ⟨f,v⟩
  cases f with
  | inr f => rfl
  | inl f =>
    cases f with
    | inl f => rfl
    | inr f =>
      rcases f with ⟨a,e,u⟩
      by_cases ha : a=b
      · have he := e.isLt
        simp [setLength,ha] at he
      · change schurEndpointGroup _ ((Equiv.sumComm _ _)
          (MultiWalkSource.OpenClean.factorForward l b n (.inl (.inr ⟨a,e,u⟩)))) = none
        rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right ha]
        rfl

private theorem singleton_group_old (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    stationaryGroup l b (n+1)
      (StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π (.inl z)).1 =
        stationaryGroup l b n z.1 := by
  rw [StationaryGramSource.singletonSlotEquiv_factor]
  rcases z with ⟨f,v⟩
  cases f <;> rfl

/-- The group of the mate of EVERY original endpoint slot is unchanged.
This is stronger than a supplied preservation of an aggregate predicate. -/
theorem singleton_endpoint_mate_group (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (a : Fin j) (t v : Fin 2) :
    schurEndpointGroup (setLength l b (n+1))
      ((rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)).val
        (endpointSlot (setLength l b (n+1)) a t v)).1 =
    schurEndpointGroup (setLength l b n)
      ((rawChart l b n P).val (endpointSlot (setLength l b n) a t v)).1 := by
  let z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) :=
    ⟨.inl (.inl (a,t)),v⟩
  have he : StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π (.inl z) =
      (⟨.inl (.inl (a,t)),v⟩ : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) (n+1))) :=
    StationaryGramSource.singletonSlotEquiv_source (retainedDegree l b) e π
      (Sum.inl (a,t) : Retained l b) v
  rw [←slotChart_endpoint l b (n+1) a t v,rawChart_mate]
  rw [←he,StationaryGramSource.singletonRawInsert_old,slotChart_group,singleton_group_old]
  rw [←slotChart_endpoint l b n a t v,rawChart_mate,slotChart_group]

private theorem crosses_iff_endpoint_mates (L : Fin j → ℕ) (P : SchurEndpointRawPairing L) :
    EverySchurEndpointGroupCrosses P ↔
      ∀a : Fin j,∃t v : Fin 2,
        schurEndpointGroup L (P.val (endpointSlot L a t v)).1 ≠ some a := by
  constructor
  · intro h a
    obtain ⟨⟨f,v⟩,hf,hout⟩ := h a
    cases f with
    | inl f => change (none : Option (Fin j)) = some a at hf;cases hf
    | inr f =>
      rcases f with ⟨c,t⟩
      change some c=some a at hf
      have hc : c=a := Option.some.inj hf
      subst c
      exact ⟨t,v,hout⟩
  · intro h a
    obtain ⟨t,v,hout⟩ := h a
    exact ⟨endpointSlot L a t v,rfl,hout⟩

theorem singleton_rawChart_crosses_iff (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n) :
    EverySchurEndpointGroupCrosses
      (rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)) ↔
      EverySchurEndpointGroupCrosses (rawChart l b n P) := by
  rw [crosses_iff_endpoint_mates,crosses_iff_endpoint_mates]
  simp_rw [singleton_endpoint_mate_group]

/-- Actual original raw insertion. The site e:Fin n is a genuine lower
edge; its new physical row is STRICTLY between the two H2 endpoints. -/
noncomputable def rawInsert (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : SchurEndpointRawPairing (setLength l b n)) :
    SchurEndpointRawPairing (setLength l b (n+1)) :=
  rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π
    ((rawChart l b n).symm P))

theorem rawInsert_crosses_iff (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : SchurEndpointRawPairing (setLength l b n)) :
    EverySchurEndpointGroupCrosses (rawInsert l b e π P) ↔ EverySchurEndpointGroupCrosses P := by
  simpa only [rawInsert,Equiv.apply_symm_apply] using
    singleton_rawChart_crosses_iff l b e π ((rawChart l b n).symm P)

end EndpointInterior
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
