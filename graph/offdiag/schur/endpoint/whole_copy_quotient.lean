import graph.offdiag.schur.endpoint.singleton_slack
import graph.offdiag.schur.endpoint.quartic_row_chart
import graph.offdiag.schur.endpoint.physical

/-!
# Whole copy quotient

This module collects the following parts, each in its own section:

- `row_exclusion`: Both genuine H2 endpoint rows are protected from generated singletons. At positive length their literal row fiber consists of one H2 factor and TWO unequal Gram ports. At length zero a closed physical
- `whole_copy_quotient`: All original slots of ONE block are connected by its true Q edges and literal physical-row joins. Adding original P mates therefore gives exactly the actual P-generated block quotient, without a cross
-/

/-! ## `row_exclusion` -/

section

/-! Both genuine H2 endpoint rows are protected from generated singletons.
At positive length their literal row fiber consists of one H2 factor and
TWO unequal Gram ports. At length zero a closed physical row isolates the
entire original endpoint group, which the actual centered family removes.
No injectivity of numerical sample labels or copy-crossing is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
variable {j d m : ℕ}

def endpointRow (l : Fin j → ℕ) (b : Fin j) (t : Fin 2) : Row l :=
  ⟨b,if t=0 then 0 else Fin.last (l b)⟩

theorem endpointRow_val (l : Fin j → ℕ) (b : Fin j) (t : Fin 2) :
    (endpointRow l b t).2.val = if t=0 then 0 else l b := by
  change (if t=0 then (0 : Fin (l b+1)) else Fin.last (l b)).val =
    if t=0 then 0 else l b
  by_cases h : t=0
  · simp only [h,ite_true,Fin.val_zero]
  · simp only [h,ite_false,Fin.val_last]

def endpointEdge (l : Fin j → ℕ) (b : Fin j) (hp : 0 < l b) (t : Fin 2) : Fin (l b) :=
  ⟨if t=0 then 0 else l b-1,by split_ifs <;> omega⟩

/-- Exact four-slot endpoint row fiber, valid only at positive length. -/
theorem endpointRow_slot_cases (l : Fin j → ℕ) (b : Fin j) (hp : 0 < l b)
    (t : Fin 2) (z : Slot l) (hz : slotRow l z = endpointRow l b t) :
    (∃v : Fin 2,z = endpointSlot l b t v) ∨
      ∃u : Fin 2,z = gramSlot l b (endpointEdge l b hp t) u t := by
  obtain ⟨⟨w,v⟩,rfl⟩ := (circleSlotEquiv l).surjective z
  cases w with
  | inl w =>
    rcases w with ⟨a,e,u⟩
    have hab : a=b := congrArg Sigma.fst hz
    subst a
    change slotRow l (gramSlot l b e u v) = endpointRow l b t at hz
    rw [slotRow_gramSlot] at hz
    have hv : (if v=0 then e.val else e.val+1) = (if t=0 then 0 else l b) := by
      have h := congrArg (fun x : Row l => x.2.val) hz
      change (if v=0 then e.castSucc else e.succ).val = (endpointRow l b t).2.val at h
      rw [endpointRow_val] at h
      by_cases hv : v=0
      · simpa only [hv,ite_true,Fin.val_castSucc] using h
      · simpa only [hv,ite_false,Fin.val_succ] using h
    fin_cases t <;> fin_cases v
    · change e.val=0 at hv
      right
      refine ⟨u,?_⟩
      have he : e=endpointEdge l b hp 0 := Fin.ext (by simpa [endpointEdge] using hv)
      rw [he]
      rfl
    · change e.val+1=0 at hv
      omega
    · change e.val=l b at hv
      have he := e.isLt
      omega
    · change e.val+1=l b at hv
      right
      refine ⟨u,?_⟩
      have he : e=endpointEdge l b hp 1 := Fin.ext (by dsimp [endpointEdge];omega)
      rw [he]
      rfl
  | inr w =>
    rcases w with ⟨a,s⟩
    have hab : a=b := congrArg Sigma.fst hz
    subst a
    change slotRow l (endpointSlot l b s v) = endpointRow l b t at hz
    rw [slotRow_endpointSlot] at hz
    have hv := congrArg (fun x : Row l => x.2.val) hz
    change (endpointRow l b s).2.val = (endpointRow l b t).2.val at hv
    rw [endpointRow_val,endpointRow_val] at hv
    have hs : s=t := by
      fin_cases s <;> fin_cases t <;> norm_num at hv ⊢ <;> omega
    subst s
    exact Or.inl ⟨v,rfl⟩

private theorem positive_endpoint_row_not_mate_closed (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (b : Fin j) (hp : 0 < l b) (t : Fin 2) :
    ¬(∀z : Slot l,slotRow l z = endpointRow l b t →
      slotRow l (P.val z) = endpointRow l b t) := by
  intro hclosed
  have hmate (v : Fin 2) : ∃u : Fin 2,
      P.val (endpointSlot l b t v) = gramSlot l b (endpointEdge l b hp t) u t := by
    have hz : slotRow l (endpointSlot l b t v) = endpointRow l b t := rfl
    rcases endpointRow_slot_cases l b hp t _ (hclosed _ hz) with h | h
    · obtain ⟨w,hw⟩ := h
      exact False.elim (P.property.2 (endpointSlot l b t v) (by rw [hw];rfl))
    · exact h
  obtain ⟨u0,hp0⟩ := hmate 0
  obtain ⟨u1,hp1⟩ := hmate 1
  have hu : u0≠u1 := by
    intro he
    have hh : endpointSlot l b t 0 = endpointSlot l b t 1 :=
      P.val.injective (hp0.trans ((congrArg (fun u => gramSlot l b (endpointEdge l b hp t) u t) he).trans hp1.symm))
    have hv := congrArg (fun z : Slot l => z.2.val) hh
    change (0 : ℕ)=1 at hv
    omega
  have hc0 := congrArg Prod.snd (hnum (endpointSlot l b t 0))
  rw [hp0] at hc0
  change (schurEndpointCoordinate A D c (gramSlot l b (endpointEdge l b hp t) u0 t).1).2 =
    (schurEndpointCoordinate A D c (endpointSlot l b t 0).1).2 at hc0
  rw [gramSlot_coordinate,endpointSlot_coordinate] at hc0
  have hc1 := congrArg Prod.snd (hnum (endpointSlot l b t 1))
  rw [hp1] at hc1
  change (schurEndpointCoordinate A D c (gramSlot l b (endpointEdge l b hp t) u1 t).1).2 =
    (schurEndpointCoordinate A D c (endpointSlot l b t 1).1).2 at hc1
  rw [gramSlot_coordinate,endpointSlot_coordinate] at hc1
  have he : ![(D b (endpointEdge l b hp t)).1,(D b (endpointEdge l b hp t)).2] u0 =
      ![(D b (endpointEdge l b hp t)).1,(D b (endpointEdge l b hp t)).2] u1 := hc0.trans hc1.symm
  fin_cases u0 <;> fin_cases u1
  · exact hu rfl
  · exact hD b (endpointEdge l b hp t) he
  · exact hD b (endpointEdge l b hp t) he.symm
  · exact hu rfl

/-- At positive length no endpoint physical row is a generated singleton. -/
theorem endpoint_row_has_other_generated_of_pos (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (b : Fin j) (hp : 0 < l b) (t : Fin 2) :
    ∃r : Row l,r ≠ endpointRow l b t ∧ rowSetoid P r (endpointRow l b t) := by
  by_contra hn
  apply positive_endpoint_row_not_mate_closed l A D c P hnum hD b hp t
  intro z hz
  by_contra hne
  exact hn ⟨slotRow l (P.val z),hne,by simpa only [hz] using rowSetoid_mate P z⟩

/-- The true centered family also excludes the zero-length endpoint
singleton. Both endpoint factors stay present on that same physical row. -/
theorem endpoint_row_has_other_generated (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (hc : EverySchurEndpointGroupCrosses P)
    (b : Fin j) (t : Fin 2) :
    ∃r : Row l,r ≠ endpointRow l b t ∧ rowSetoid P r (endpointRow l b t) := by
  by_cases hp : 0 < l b
  · exact endpoint_row_has_other_generated_of_pos l A D c P hnum hD b hp t
  · have hb : l b=0 := by omega
    by_contra hn
    have hclosed (z : Slot l) (hz : slotRow l z = endpointRow l b t) :
        slotRow l (P.val z) = endpointRow l b t := by
      by_contra hne
      exact hn ⟨slotRow l (P.val z),hne,by simpa only [hz] using rowSetoid_mate P z⟩
    obtain ⟨⟨f,v⟩,hf,hout⟩ := hc b
    cases f with
    | inl f => change (none : Option (Fin j)) = some b at hf;cases hf
    | inr f =>
      rcases f with ⟨a,s⟩
      change some a=some b at hf
      have ha : a=b := Option.some.inj hf
      subst a
      have hz : slotRow l (endpointSlot l b s v) = endpointRow l b t := by
        apply congrArg (fun q : Fin (l b+1) => (⟨b,q⟩ : Row l))
        apply Fin.ext
        fin_cases s <;> fin_cases t <;> simp [hb]
      have hy := hclosed (endpointSlot l b s v) hz
      have hcopy : slotCopy l (P.val (endpointSlot l b s v))=b :=
        (slotRow_copy l _).symm.trans (congrArg Sigma.fst hy)
      obtain ⟨⟨w,k⟩,hw⟩ := (circleSlotEquiv l).surjective (P.val (endpointSlot l b s v))
      cases w with
      | inl w =>
        rcases w with ⟨a,e,u⟩
        have he : P.val (endpointSlot l b s v)=gramSlot l a e u k := hw.symm
        rw [he,slotCopy_gramSlot] at hcopy
        subst a
        have hh := e.isLt
        omega
      | inr w =>
        rcases w with ⟨a,r⟩
        have he : P.val (endpointSlot l b s v)=endpointSlot l a r k := hw.symm
        rw [he,slotCopy_endpointSlot] at hcopy
        subst a
        apply hout
        change schurEndpointGroup l (P.val (endpointSlot l b s v)).1 = some b
        rw [he]
        rfl

/-- After the protected endpoints have been discharged, the remaining
NoSingletonRows obligation is precisely the strict interior rows. -/
theorem all_rows_have_other_iff_strict_interior (l : Fin j → ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l => schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (hc : EverySchurEndpointGroupCrosses P) :
    (∀a : Row l,∃r : Row l,r≠a ∧ rowSetoid P r a) ↔
      ∀(b : Fin j)(q : Fin (l b+1)),0 < q.val → q.val < l b →
        ∃r : Row l,r≠⟨b,q⟩ ∧ rowSetoid P r ⟨b,q⟩ := by
  constructor
  · intro h b q _ _
    exact h ⟨b,q⟩
  · intro h a
    rcases a with ⟨b,q⟩
    by_cases h0 : q.val=0
    · have hq : q=0 := Fin.ext h0
      subst q
      exact endpoint_row_has_other_generated l A D c P hnum hD hc b 0
    · by_cases hl : q.val=l b
      · have hq : q=Fin.last (l b) := Fin.ext hl
        subst q
        exact endpoint_row_has_other_generated l A D c P hnum hD hc b 1
      · exact h b q (by omega) (by have hq:=q.isLt;omega)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `whole_copy_quotient` -/

section

/-! All original slots of ONE block are connected by its true Q edges
and literal physical-row joins. Adding original P mates therefore gives
exactly the actual P-generated block quotient, without a cross-block
centering assumption or numerical injectivity. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges
variable {j : ℕ}

def copyAnchor (l : Fin j→ℕ) (b : Fin j) : Slot l:=endpointSlot l b 0 0

noncomputable def rowCircleSlotSetoid (l : Fin j→ℕ) : Setoid (Slot l) :=
  matchingSetoid (circleMatching l) ⊔ Setoid.ker (slotRow l)

private theorem anchor_row_related (l : Fin j→ℕ) (b : Fin j) (q : Fin (l b+1)) :
    ∀z : Slot l,slotRow l z=⟨b,q⟩→(rowCircleSlotSetoid l).r (copyAnchor l b) z := by
  let S:=rowCircleSlotSetoid l
  have hrev0 : (0 : Fin 2).rev=1 := by decide
  have hrow : Setoid.ker (slotRow l) ≤ S:=le_sup_right
  have hQ (z : Slot l) : S.r ((circleMatching l).val z) z:=
    (le_sup_left : matchingSetoid (circleMatching l) ≤ S) (Or.inr rfl)
  refine Fin.induction ?_ ?_ q
  · intro z hz
    apply hrow
    change slotRow l (endpointSlot l b 0 0)=slotRow l z
    rw [slotRow_endpointSlot]
    exact hz.symm
  · intro e ih z hz
    have hx : S.r (copyAnchor l b) (gramSlot l b e 0 0):=ih _ (by
      rw [slotRow_gramSlot]
      rfl)
    have hxy : S.r (gramSlot l b e 0 0) (gramSlot l b e 0 1):=by
      simpa only [circleMatching_gramSlot,hrev0] using S.symm (hQ (gramSlot l b e 0 0))
    have hyz : S.r (gramSlot l b e 0 1) z:=by
      apply hrow
      change slotRow l (gramSlot l b e 0 1)=slotRow l z
      rw [slotRow_gramSlot]
      exact hz.symm
    exact S.trans hx (S.trans hxy hyz)

theorem copyAnchor_rowCircle_related (l : Fin j→ℕ) (z : Slot l) :
    (rowCircleSlotSetoid l).r (copyAnchor l (slotCopy l z)) z := by
  rcases hr : slotRow l z with ⟨b,q⟩
  have hc:=slotRow_copy l z
  rw [hr] at hc
  change b=slotCopy l z at hc
  rw [←hc]
  exact anchor_row_related l b q z hr

theorem rowCircleSlotSetoid_eq_copy_kernel (l : Fin j→ℕ) :
    rowCircleSlotSetoid l=Setoid.ker (slotCopy l) := by
  apply le_antisymm
  · apply sup_le
    · intro x y h
      rcases h with h|h
      · exact congrArg (slotCopy l) h
      · rw [h]
        exact circleMatching_copy l y
    · intro x y h
      exact (slotRow_copy l x).symm.trans ((congrArg Sigma.fst h).trans (slotRow_copy l y))
  · intro x y h
    have hx:=copyAnchor_rowCircle_related l x
    have hy:=copyAnchor_rowCircle_related l y
    change slotCopy l x=slotCopy l y at h
    rw [←h] at hy
    exact (rowCircleSlotSetoid l).trans ((rowCircleSlotSetoid l).symm hx) hy

/-- This is the exact whole relation in the three-matching row Euler
formula. Physical-row joins are present literally, not as an oracle. -/
noncomputable def wholeSlotSetoid (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) : Setoid (Slot l) :=
  ((matchingSetoid (rawSlotMatching l P) ⊔ matchingSetoid (angularMatching l)) ⊔
    matchingSetoid (circleMatching l)) ⊔ Setoid.ker (slotRow l)

private theorem rowCircle_le_whole (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    rowCircleSlotSetoid l ≤ wholeSlotSetoid l P :=
  sup_le (le_trans le_sup_right le_sup_left) le_sup_right

private theorem anchor_whole_related (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) (z : Slot l) :
    (wholeSlotSetoid l P).r (copyAnchor l (slotCopy l z)) z :=
  rowCircle_le_whole l P (copyAnchor_rowCircle_related l z)

private theorem copy_le_anchor_whole (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    endpointCopySetoid l P ≤ Setoid.comap (copyAnchor l) (wholeSlotSetoid l P) := by
  have hP : matchingSetoid (rawSlotMatching l P) ≤ wholeSlotSetoid l P:=
    le_trans le_sup_left (le_trans le_sup_left le_sup_left)
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hp : (wholeSlotSetoid l P).r (P.val z) z:=hP (Or.inr rfl)
    exact (wholeSlotSetoid l P).trans (anchor_whole_related l P (P.val z))
      ((wholeSlotSetoid l P).trans hp ((wholeSlotSetoid l P).symm (anchor_whole_related l P z)))

private theorem whole_le_copy (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    wholeSlotSetoid l P ≤ Setoid.comap (slotCopy l) (endpointCopySetoid l P) := by
  unfold wholeSlotSetoid
  apply sup_le
  · apply sup_le
    · apply sup_le
      · intro x y h
        rcases h with h|h
        · rw [h]
        · rw [h]
          exact endpointCopySetoid_mate l P y
      · intro x y h
        rcases h with h|h
        · rw [h]
        · rw [h]
          change (endpointCopySetoid l P).r (slotCopy l ((angularMatching l).val y)) (slotCopy l y)
          rw [angularMatching_copy]
    · intro x y h
      rcases h with h|h
      · rw [h]
      · rw [h]
        change (endpointCopySetoid l P).r (slotCopy l ((circleMatching l).val y)) (slotCopy l y)
        rw [circleMatching_copy]
  · intro x y h
    have hc : slotCopy l x=slotCopy l y:=
      (slotRow_copy l x).symm.trans ((congrArg Sigma.fst h).trans (slotRow_copy l y))
    change (endpointCopySetoid l P).r (slotCopy l x) (slotCopy l y)
    rw [hc]

theorem wholeSlotSetoid_eq_copy_comap (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    wholeSlotSetoid l P=Setoid.comap (slotCopy l) (endpointCopySetoid l P) := by
  apply le_antisymm (whole_le_copy l P)
  intro x y h
  exact (wholeSlotSetoid l P).trans ((wholeSlotSetoid l P).symm (anchor_whole_related l P x))
    ((wholeSlotSetoid l P).trans (copy_le_anchor_whole l P h) (anchor_whole_related l P y))

noncomputable def wholeCopyQuotientEquiv (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Quotient (wholeSlotSetoid l P) ≃ Quotient (endpointCopySetoid l P) where
  toFun:=Quotient.map (slotCopy l) (fun _ _ h=>whole_le_copy l P h)
  invFun:=Quotient.map (copyAnchor l) (fun _ _ h=>copy_le_anchor_whole l P h)
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h z=>exact Quotient.sound (anchor_whole_related l P z)
  right_inv q:=by
    induction q using Quotient.inductionOn with
    | h b=>rfl

theorem wholeCopyQuotientEquiv_apply (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) (z : Slot l) :
    wholeCopyQuotientEquiv l P (Quotient.mk _ z)=Quotient.mk _ (slotCopy l z):=rfl

theorem wholeCopyQuotient_card (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Nat.card (Quotient (wholeSlotSetoid l P))=Nat.card (Quotient (endpointCopySetoid l P)) :=
  Nat.card_congr (wholeCopyQuotientEquiv l P)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
