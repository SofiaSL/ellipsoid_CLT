import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean

/-!
# Two selected

This module collects the following parts, each in its own section:

- `two_selected_chart`: Literal two-selected-path chart of the original H2 endpoint family. The retained circles are exactly the actual diagram with BOTH selected lengths zero; the original cyclic S-projector generators stay
- `two_selected_numeric_labels`: Complete native numerical fiber in the actual TWO-selected chart. All original row labels and active cyclic-projector equalities are kept; only genuine original Gram-port inequalities occur in the sub
-/

/-! ## `two_selected_chart` -/

section

/-! Literal two-selected-path chart of the original H2 endpoint family.
The retained circles are exactly the actual diagram with BOTH selected
lengths zero; the original cyclic S-projector generators stay in U_S. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointTwoSelected
open InitialWrapHermite
open SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {j n k : ℕ}

abbrev RetainedFactor (l : Fin j → ℕ) (b c : Fin j) :=
  MultiWalkSource.TwoWalk.RetainedFactor (F:=SchurCyclicRoot j) l b c
noncomputable def retainedDegree (l : Fin j → ℕ) (b c : Fin j) : RetainedFactor l b c → ℕ :=
  MultiWalkSource.TwoWalk.retainedDegree (endpointSourceDegree j) l b c
abbrev RetainedRow (l : Fin j → ℕ) (b c : Fin j) :=
  MultiWalkSource.TwoWalk.RetainedRow (R:=Empty) l b c
abbrev RetainedCircle (l : Fin j → ℕ) (b c : Fin j) := Circle (setLengths l b c 0 0)
noncomputable def retainedAttachment (l : Fin j → ℕ) (b c : Fin j) :
    RetainedFactor l b c → RetainedRow l b c ⊕ (Fin 2 × Fin 2) :=
  MultiWalkSource.TwoWalk.retainedAttachment (endpointSourceAttachment j) l b c
noncomputable def retainedFactorCircle (l : Fin j → ℕ) (b c : Fin j) :
    RetainedFactor l b c → RetainedCircle l b c :=
  fun f => factorCircle (setLengths l b c 0 0) ((Equiv.sumComm _ _) f)
noncomputable abbrev retainedProjector (l : Fin j → ℕ) (b c : Fin j) (S : Finset (Fin j)) :
    Setoid (RetainedCircle l b c) := projectorSetoid (l:=setLengths l b c 0 0) S

noncomputable def factorChart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k ≃
      SchurEndpointFactor (setLengths l b c n k) :=
  (MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k).trans (Equiv.sumComm _ _)

private theorem sumComm_degree (L : Fin j → ℕ)
    (f : MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) L) :
    schurEndpointDegree L ((Equiv.sumComm _ _) f)=
      MultiWalkSource.degree (endpointSourceDegree j) L f := by cases f <;> rfl

theorem factorChart_degree (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k) :
    schurEndpointDegree (setLengths l b c n k) (factorChart l b c hbc n k f)=
      StationaryTwoWalkSource.degree (retainedDegree l b c) n k f :=
  (sumComm_degree (setLengths l b c n k) _).trans
    (MultiWalkSource.TwoWalk.factorEquiv_degree (endpointSourceDegree j) l b c hbc n k f)

noncomputable def slotChart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k) ≃
      Slot (setLengths l b c n k) :=
  OriginalColorChart.slotEquiv _ _ (factorChart l b c hbc n k) (factorChart_degree l b c hbc n k)
noncomputable def rawChart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k ≃
      SchurEndpointRawPairing (setLengths l b c n k) :=
  OriginalColorChart.rawPairingEquiv _ _ (factorChart l b c hbc n k)
    (factorChart_degree l b c hbc n k)
theorem rawChart_mate (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    (rawChart l b c hbc n k P).val (slotChart l b c hbc n k z)=
      slotChart l b c hbc n k (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorChart l b c hbc n k)
    (factorChart_degree l b c hbc n k) P z

@[simp] theorem slotChart_endpoint (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (a : Fin j) (t v : Fin 2) :
    slotChart l b c hbc n k ⟨.inl (.inl (a,t)),v⟩=
      endpointSlot (setLengths l b c n k) a t v := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl

private theorem slot_ext {F : Type} {r : F → ℕ} (z w : GlobalSlots r)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  dsimp only at hf
  subst g
  have hu : u=v := Fin.ext hv
  subst v
  rfl

theorem multiWalk_slotChart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    multiWalkSlotEquiv (setLengths l b c n k) (slotChart l b c hbc n k z)=
      MultiWalkSource.TwoWalk.slotEquiv (endpointSourceDegree j) l b c hbc n k z := by
  apply slot_ext
  · change (Equiv.sumComm _ _) ((Equiv.sumComm _ _)
      (MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k z.1))=
        MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k z.1
    cases MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k z.1 <;> rfl
  · rfl

theorem multiWalk_rawChart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k) :
    multiWalkRawEquiv (setLengths l b c n k) (rawChart l b c hbc n k P)=
      MultiWalkSource.TwoWalk.rawPairingEquiv (endpointSourceDegree j) l b c hbc n k P := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ :=
    (MultiWalkSource.TwoWalk.slotEquiv (endpointSourceDegree j) l b c hbc n k).surjective w
  exact (congrArg (multiWalkRawEquiv (setLengths l b c n k) (rawChart l b c hbc n k P)).val
    (multiWalk_slotChart l b c hbc n k z).symm).trans
      ((multiWalkRawEquiv_mate _ (rawChart l b c hbc n k P) (slotChart l b c hbc n k z)).trans
        ((congrArg (multiWalkSlotEquiv _) (rawChart_mate l b c hbc n k P z)).trans
          ((multiWalk_slotChart l b c hbc n k (P.val z)).trans
            (MultiWalkSource.TwoWalk.rawPairingEquiv_mate
              (endpointSourceDegree j) l b c hbc n k P z).symm)))

private theorem baseEdge_ne_left (l : Fin j → ℕ) (b c a : Fin j) (hbc : b≠c)
    (e : Fin (setLengths l b c 0 0 a)) : a≠b := by
  intro h
  subst a
  have he : e.val < 0 := by
    simpa only [setLengths_left l b c hbc 0 0] using e.isLt
  omega
private theorem baseEdge_ne_right (l : Fin j → ℕ) (b c a : Fin j)
    (e : Fin (setLengths l b c 0 0 a)) : a≠c := by
  intro h
  subst a
  have he : e.val < 0 := by
    simpa only [setLengths_right] using e.isLt
  omega

noncomputable def circleForward (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k → Circle (setLengths l b c n k)
  | .inl (.inr a) => .inr a
  | .inl (.inl ⟨a,e,u⟩) => .inl ⟨a,⟨e.val,by
      simpa only [setLengths_other l b c a 0 0 (baseEdge_ne_left l b c a hbc e)
        (baseEdge_ne_right l b c a e),setLengths_other l b c a n k
        (baseEdge_ne_left l b c a hbc e) (baseEdge_ne_right l b c a e)] using e.isLt⟩,u⟩
  | .inr (.inl e,u) => .inl ⟨b,⟨e.val,by
      simpa only [setLengths_left l b c hbc n k] using e.isLt⟩,u⟩
  | .inr (.inr e,u) => .inl ⟨c,⟨e.val,by simpa only [setLengths_right] using e.isLt⟩,u⟩

noncomputable def circleBackward (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    Circle (setLengths l b c n k) → StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k
  | .inr a => .inl (.inr a)
  | .inl ⟨a,e,u⟩ => if hab : a=b then
      .inr (.inl ⟨e.val,by simpa [setLengths,SchurSourcePhysical.Stationary.setLength,hab,hbc] using e.isLt⟩,u)
    else if hac : a=c then
      .inr (.inr ⟨e.val,by simpa [setLengths,SchurSourcePhysical.Stationary.setLength,hac] using e.isLt⟩,u)
    else .inl (.inl ⟨a,⟨e.val,by
      simpa only [setLengths_other l b c a n k hab hac,
        setLengths_other l b c a 0 0 hab hac] using e.isLt⟩,u⟩)

theorem circleBackward_forward (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (x : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k) :
    circleBackward l b c hbc n k (circleForward l b c hbc n k x)=x := by
  cases x with
  | inl x => cases x with
    | inr a => rfl
    | inl x =>
      rcases x with ⟨a,e,u⟩
      simp only [circleForward,circleBackward,dite_eq_right (baseEdge_ne_left l b c a hbc e),
        dite_eq_right (baseEdge_ne_right l b c a e)]
  | inr x => rcases x with ⟨e,u⟩;cases e <;>
      simp [circleForward,circleBackward,Ne.symm hbc]

theorem circleForward_backward (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (x : Circle (setLengths l b c n k)) :
    circleForward l b c hbc n k (circleBackward l b c hbc n k x)=x := by
  cases x with
  | inr a => rfl
  | inl x =>
    rcases x with ⟨a,e,u⟩
    by_cases hab : a=b
    · subst a;simp [circleBackward,circleForward]
    · by_cases hac : a=c
      · subst a;simp [circleBackward,circleForward,Ne.symm hbc]
      · simp only [circleBackward,dite_eq_right hab,dite_eq_right hac,circleForward]

noncomputable def circleEquiv (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k ≃ Circle (setLengths l b c n k) where
  toFun := circleForward l b c hbc n k
  invFun := circleBackward l b c hbc n k
  left_inv := circleBackward_forward l b c hbc n k
  right_inv := circleForward_backward l b c hbc n k

@[simp] theorem circleEquiv_root (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (a : SchurCyclicRoot j) : circleEquiv l b c hbc n k (.inl (.inr a))=.inr a := rfl

theorem factorCircle_chart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k) :
    circleEquiv l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k f)=
      factorCircle (setLengths l b c n k) (factorChart l b c hbc n k f) := by
  cases f with
  | inr f => rcases f with ⟨e,u⟩;cases e <;> fin_cases u <;> rfl
  | inl f => cases f with
    | inl a => rfl
    | inr f =>
      rcases f with ⟨a,e,u⟩
      have hab := baseEdge_ne_left l b c a hbc e
      have hac := baseEdge_ne_right l b c a e
      change circleForward l b c hbc n k (.inl
          (factorCircle (setLengths l b c 0 0) (.inl ⟨a,e,u⟩)))=
        factorCircle (setLengths l b c n k) ((Equiv.sumComm _ _)
          (MultiWalkSource.TwoWalk.factorForward l b c hbc n k (.inl (.inr ⟨a,e,u⟩))))
      rw [MultiWalkSource.TwoWalk.factorForward,dite_eq_right hab,dite_eq_right hac]
      rfl

theorem slotCircle_chart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    circleEquiv l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k z.1)=
      slotCircle (setLengths l b c n k) (slotChart l b c hbc n k z) :=
  factorCircle_chart l b c hbc n k z.1

noncomputable def rowEquiv (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow l b c) n k ≃ Row (setLengths l b c n k) :=
  (MultiWalkSource.TwoWalk.rowEquiv (R:=Empty) l b c hbc n k).trans
    (multiWalkRowEquiv (setLengths l b c n k)).symm

private theorem factorRow_sumComm (L : Fin j → ℕ)
    (f : MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) L) :
    multiWalkRowEquiv L (factorRow L ((Equiv.sumComm _ _) f))=
      MultiWalkSource.factorRow (endpointSourceAttachment j) L f := by
  cases f with
  | inl a => rcases a with ⟨c,t⟩;rfl
  | inr f => rcases f with ⟨c,e,u⟩;fin_cases u <;> rfl

theorem factorRow_chart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k) :
    rowEquiv l b c hbc n k (StationaryTwoWalkSource.factorRow (retainedAttachment l b c) n k f)=
      factorRow (setLengths l b c n k) (factorChart l b c hbc n k f) := by
  apply (multiWalkRowEquiv (setLengths l b c n k)).injective
  change multiWalkRowEquiv _ ((multiWalkRowEquiv _).symm
      (MultiWalkSource.TwoWalk.rowEquiv (R:=Empty) l b c hbc n k
        (StationaryTwoWalkSource.factorRow (retainedAttachment l b c) n k f)))=
    multiWalkRowEquiv _ (factorRow _ ((Equiv.sumComm _ _)
      (MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k f)))
  rw [Equiv.apply_symm_apply,factorRow_sumComm]
  exact MultiWalkSource.TwoWalk.factorRow_chart (endpointSourceAttachment j) l b c hbc n k f

theorem slotRow_chart (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    rowEquiv l b c hbc n k (StationaryTwoWalkSource.factorRow (retainedAttachment l b c) n k z.1)=
      slotRow (setLengths l b c n k) (slotChart l b c hbc n k z) :=
  factorRow_chart l b c hbc n k z.1

section Kernels
variable (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (n k : ℕ) (S : Finset (Fin j))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)

private theorem row_forward_le :
    StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P ≤
      Setoid.comap (rowEquiv l b c hbc n k) (rowSetoid (rawChart l b c hbc n k P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    change rowSetoid (rawChart l b c hbc n k P)
      (rowEquiv l b c hbc n k (StationaryTwoWalkSource.factorRow (retainedAttachment l b c) n k (P.val z).1))
      (rowEquiv l b c hbc n k (StationaryTwoWalkSource.factorRow (retainedAttachment l b c) n k z.1))
    have hh := rowSetoid_mate (rawChart l b c hbc n k P) (slotChart l b c hbc n k z)
    simpa only [rawChart_mate,←slotRow_chart] using hh

private theorem row_backward_le : rowSetoid (rawChart l b c hbc n k P) ≤
    Setoid.comap (rowEquiv l b c hbc n k).symm
      (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩ := (slotChart l b c hbc n k).surjective z
    change (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P).r
      ((rowEquiv l b c hbc n k).symm (slotRow (setLengths l b c n k)
        ((rawChart l b c hbc n k P).val (slotChart l b c hbc n k z))))
      ((rowEquiv l b c hbc n k).symm (slotRow (setLengths l b c n k) (slotChart l b c hbc n k z)))
    rw [rawChart_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.rowSetoid_mate _ _ _ _ P z

theorem rowSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalRow (RetainedRow l b c) n k) :
    (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P).r x y ↔
      rowSetoid (rawChart l b c hbc n k P) (rowEquiv l b c hbc n k x) (rowEquiv l b c hbc n k y) := by
  constructor
  · intro h;exact row_forward_le l b c hbc n k P h
  · intro h
    have hh := row_backward_le l b c hbc n k P h
    change (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P).r
      ((rowEquiv l b c hbc n k).symm (rowEquiv l b c hbc n k x))
      ((rowEquiv l b c hbc n k).symm (rowEquiv l b c hbc n k y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P) ≃
      Quotient (rowSetoid (rawChart l b c hbc n k P)) :=
  Quotient.congr (rowEquiv l b c hbc n k) (rowSetoid_chart_iff l b c hbc n k P)
@[simp] theorem rowQuotientChartEquiv_mk
    (x : StationaryTwoWalkSource.PhysicalRow (RetainedRow l b c) n k) :
    rowQuotientChartEquiv l b c hbc n k P (Quotient.mk _ x)=Quotient.mk _ (rowEquiv l b c hbc n k x) := rfl

private theorem retainedProjector_le_sector : retainedProjector l b c S ≤
    Setoid.comap (fun q => circleEquiv l b c hbc n k (.inl q))
      (sectorCircleSetoid (rawChart l b c hbc n k P) S) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | active a ha =>
    change sectorCircleSetoid (rawChart l b c hbc n k P) S
      (.inr (a,1)) (.inr (OriginalEstimatesProof.nextIndex a,0))
    exact sectorCircleSetoid_projector _ S a ha

private theorem circle_forward_le :
    StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
      n k (retainedProjector l b c S) P ≤ Setoid.comap (circleEquiv l b c hbc n k)
        (sectorCircleSetoid (rawChart l b c hbc n k P) S) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    change (circleSetoid (rawChart l b c hbc n k P) ⊔ projectorSetoid (l:=setLengths l b c n k) S).r
      (circleEquiv l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k (P.val z).1))
      (circleEquiv l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k z.1))
    have hh := (le_sup_left : circleSetoid (rawChart l b c hbc n k P) ≤
      sectorCircleSetoid (rawChart l b c hbc n k P) S)
        (circleSetoid_mate (rawChart l b c hbc n k P) (slotChart l b c hbc n k z))
    simpa only [rawChart_mate,←slotCircle_chart] using hh
  | retained x y h => exact retainedProjector_le_sector l b c hbc n k S P h

private theorem circle_backward_le : sectorCircleSetoid (rawChart l b c hbc n k P) S ≤
    Setoid.comap (circleEquiv l b c hbc n k).symm
      (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
        n k (retainedProjector l b c S) P) := by
  unfold sectorCircleSetoid
  apply sup_le
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z =>
      obtain ⟨z,rfl⟩ := (slotChart l b c hbc n k).surjective z
      change (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
        n k (retainedProjector l b c S) P).r
        ((circleEquiv l b c hbc n k).symm (slotCircle (setLengths l b c n k)
          ((rawChart l b c hbc n k P).val (slotChart l b c hbc n k z))))
        ((circleEquiv l b c hbc n k).symm (slotCircle (setLengths l b c n k) (slotChart l b c hbc n k z)))
      rw [rawChart_mate,←slotCircle_chart,←slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact StationaryTwoWalkSource.circleSetoid_mate _ _ _ _ _ P z
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | active a ha =>
      change (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
        n k (retainedProjector l b c S) P).r
        (.inl (.inr (a,1))) (.inl (.inr (OriginalEstimatesProof.nextIndex a,0)))
      exact StationaryTwoWalkSource.circleSetoid_retained _ _ _ _ _ P _ _
        (Relation.EqvGen.rel _ _ (ProjectorStep.active a ha))

theorem circleSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k) :
    (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
      n k (retainedProjector l b c S) P).r x y ↔
      sectorCircleSetoid (rawChart l b c hbc n k P) S
        (circleEquiv l b c hbc n k x) (circleEquiv l b c hbc n k y) := by
  constructor
  · intro h;exact circle_forward_le l b c hbc n k S P h
  · intro h
    have hh := circle_backward_le l b c hbc n k S P h
    change (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
      n k (retainedProjector l b c S) P).r
      ((circleEquiv l b c hbc n k).symm (circleEquiv l b c hbc n k x))
      ((circleEquiv l b c hbc n k).symm (circleEquiv l b c hbc n k y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c)
      n k (retainedProjector l b c S) P) ≃
      Quotient (sectorCircleSetoid (rawChart l b c hbc n k P) S) :=
  Quotient.congr (circleEquiv l b c hbc n k) (circleSetoid_chart_iff l b c hbc n k S P)
@[simp] theorem circleQuotientChartEquiv_mk
    (x : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k) :
    circleQuotientChartEquiv l b c hbc n k S P (Quotient.mk _ x)=
      Quotient.mk _ (circleEquiv l b c hbc n k x) := rfl
end Kernels
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointTwoSelected

end

/-! ## `two_selected_numeric_labels` -/

section

/-! Complete native numerical fiber in the actual TWO-selected chart.
All original row labels and active cyclic-projector equalities are kept;
only genuine original Gram-port inequalities occur in the subtype. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointTwoSelected
open InitialWrapHermite
open SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {j d m : ℕ}

abbrev ChartLabels (l : Fin j → ℕ) (b c : Fin j) (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k) (d m : ℕ) :=
  (Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c)
    (retainedAttachment l b c) n k P) → Fin m) ×
  (Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c)
    (retainedFactorCircle l b c) n k (retainedProjector l b c S) P) → Fin d)

def ChartCircleProper (l : Fin j → ℕ) (b c : Fin j) (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (g : Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c)
      (retainedFactorCircle l b c) n k (retainedProjector l b c S) P) → Fin d) : Prop :=
  (∀a : Fin j,∀e : Fin (setLengths l b c 0 0 a),
    g (Quotient.mk _ (.inl (.inl ⟨a,e,(0 : Fin 2)⟩))) ≠
      g (Quotient.mk _ (.inl (.inl ⟨a,e,(1 : Fin 2)⟩)))) ∧
  ∀e : StationaryTwoWalkSource.Edge n k,
    g (Quotient.mk _ (.inr (e,(0 : Fin 2)))) ≠
      g (Quotient.mk _ (.inr (e,(1 : Fin 2))))

noncomputable def numericalLabelsEquiv (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k) :
    ((Quotient (rowSetoid (rawChart l b c hbc n k P)) → Fin m) ×
      (Quotient (sectorCircleSetoid (rawChart l b c hbc n k P) S) → Fin d)) ≃
        ChartLabels l b c n k S P d m where
  toFun X := (fun q => X.1 (rowQuotientChartEquiv l b c hbc n k P q),
    fun q => X.2 (circleQuotientChartEquiv l b c hbc n k S P q))
  invFun X := (fun q => X.1 ((rowQuotientChartEquiv l b c hbc n k P).symm q),
    fun q => X.2 ((circleQuotientChartEquiv l b c hbc n k S P).symm q))
  left_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

/-- Each original proper Gram pair appears exactly once: in the true
base diagram, the left selected path, or the right selected path. -/
theorem circleProper_chart_iff (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (g : Quotient (sectorCircleSetoid (rawChart l b c hbc n k P) S) → Fin d) :
    JoinedCircleProper (rawChart l b c hbc n k P) S g ↔
      ChartCircleProper l b c n k S P
        (fun q => g (circleQuotientChartEquiv l b c hbc n k S P q)) := by
  constructor
  · intro h
    constructor
    · intro a e
      have hab : a≠b := by
        intro he
        subst a
        have hi : e.val < 0 := by
          simpa only [setLengths_left l b c hbc 0 0] using e.isLt
        omega
      have hac : a≠c := by
        intro he
        subst a
        have hi : e.val < 0 := by
          simpa only [setLengths_right] using e.isLt
        omega
      let e' : Fin (setLengths l b c n k a) := ⟨e.val,by
        simpa only [setLengths_other l b c a 0 0 hab hac,
          setLengths_other l b c a n k hab hac] using e.isLt⟩
      change g (circleQuotientChartEquiv l b c hbc n k S P
          (Quotient.mk _ (.inl (.inl ⟨a,e,0⟩)))) ≠
        g (circleQuotientChartEquiv l b c hbc n k S P
          (Quotient.mk _ (.inl (.inl ⟨a,e,1⟩))))
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk]
      exact h a e'
    · intro e
      cases e with
      | inl e =>
        let e' : Fin (setLengths l b c n k b) := ⟨e.val,by
          simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
        change g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inl e,0)))) ≠
          g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inl e,1))))
        rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk]
        exact h b e'
      | inr e =>
        let e' : Fin (setLengths l b c n k c) := ⟨e.val,by
          simpa only [setLengths_right] using e.isLt⟩
        change g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inr e,0)))) ≠
          g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inr e,1))))
        rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk]
        exact h c e'
  · rintro ⟨ho,hs⟩ a e
    by_cases hab : a=b
    · subst a
      let e' : Fin n := ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
      have hh := hs (.inl e')
      change g (circleQuotientChartEquiv l b c hbc n k S P
          (Quotient.mk _ (.inr (.inl e',0)))) ≠
        g (circleQuotientChartEquiv l b c hbc n k S P
          (Quotient.mk _ (.inr (.inl e',1)))) at hh
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk] at hh
      exact hh
    · by_cases hac : a=c
      · subst a
        let e' : Fin k := ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
        have hh := hs (.inr e')
        change g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inr e',0)))) ≠
          g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inr (.inr e',1)))) at hh
        rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk] at hh
        exact hh
      · let e' : Fin (setLengths l b c 0 0 a) := ⟨e.val,by
          simpa only [setLengths_other l b c a n k hab hac,
            setLengths_other l b c a 0 0 hab hac] using e.isLt⟩
        have hh := ho a e'
        change g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inl (.inl ⟨a,e',0⟩)))) ≠
          g (circleQuotientChartEquiv l b c hbc n k S P
            (Quotient.mk _ (.inl (.inl ⟨a,e',1⟩)))) at hh
        rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk] at hh
        exact hh

private def paletteProductSubtypeEquiv {A B : Type*} (p : B → Prop) :
    (A × {b : B // p b}) ≃ {x : A × B // p x.2} where
  toFun x := ⟨(x.1,x.2.val),x.2.property⟩
  invFun x := (x.val.1,⟨x.val.2,x.property⟩)
  left_inv x := by cases x;rfl
  right_inv x := by apply Subtype.ext;rfl

/-- The complete ORIGINAL numerical palette and all its equalities and
inequalities are transported by a computed physical quotient chart. -/
noncomputable def numericSectorLabelsChartEquiv (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k) (d m : ℕ) :
    NumericSectorLabels (rawChart l b c hbc n k P) S d m ≃
      {X : ChartLabels l b c n k S P d m // ChartCircleProper l b c n k S P X.2} :=
  (numericSectorProperPaletteEquiv (setLengths l b c n k) (rawChart l b c hbc n k P) S d m).trans
    ((paletteProductSubtypeEquiv (JoinedCircleProper (rawChart l b c hbc n k P) S)).trans
      (Equiv.subtypeEquiv (numericalLabelsEquiv l b c hbc n k S P)
        (fun X => circleProper_chart_iff l b c hbc n k S P X.2)))

theorem numericSectorLabelsChartEquiv_row (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (X : NumericSectorLabels (rawChart l b c hbc n k P) S d m)
    (a : StationaryTwoWalkSource.PhysicalRow (RetainedRow l b c) n k) :
    (numericSectorLabelsChartEquiv l b c hbc n k S P d m X).val.1 (Quotient.mk _ a)=
      X.row (Quotient.mk _ (rowEquiv l b c hbc n k a)) := by
  change X.row (rowQuotientChartEquiv l b c hbc n k P (Quotient.mk _ a))=_
  rw [rowQuotientChartEquiv_mk]

theorem numericSectorLabelsChartEquiv_circle (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (S : Finset (Fin j))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (X : NumericSectorLabels (rawChart l b c hbc n k P) S d m)
    (a : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k) :
    (numericSectorLabelsChartEquiv l b c hbc n k S P d m X).val.2 (Quotient.mk _ a)=
      X.circle (Quotient.mk _ (circleEquiv l b c hbc n k a)) := by
  change X.circle (circleQuotientChartEquiv l b c hbc n k S P (Quotient.mk _ a))=_
  rw [circleQuotientChartEquiv_mk]
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointTwoSelected

end
