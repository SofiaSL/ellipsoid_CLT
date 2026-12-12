import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.multi.walk.selected.one_walk
import graph.stationary.source
import graph.stationary.source_gram

/-!
# Selected

This module collects the following parts, each in its own section:

- `selected_circle_chart`: The actual selected-path row and circle diagrams for H2 endpoints. The retained circle carrier is the true zero-selected-length circle type; its original active projector relation is retained literall
- `selected_numeric_labels`: Complete actual H2 numerical labels in the selected stationary chart. Only the original Gram-port inequalities remain in the subtype. Samples and endpoint circles are arbitrary colors of their true ge
-/

/-! ## `selected_circle_chart` -/

section

/-! The actual selected-path row and circle diagrams for H2 endpoints.
The retained circle carrier is the true zero-selected-length circle type;
its original active projector relation is retained literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {j : ℕ}

abbrev RetainedCircle (l : Fin j→ℕ) (b : Fin j):=Circle (setLength l b 0)
abbrev RetainedRow (l : Fin j→ℕ) (b : Fin j):=
  MultiWalkSource.OpenClean.RetainedRow (R:=Empty) l b

noncomputable def retainedAttachment (l : Fin j→ℕ) (b : Fin j) :
    EndpointInterior.Retained l b→ RetainedRow l b⊕Fin 2:=
  MultiWalkSource.OpenClean.retainedAttachment (endpointSourceAttachment j) l b

noncomputable def retainedFactorCircle (l : Fin j→ℕ) (b : Fin j) :
    EndpointInterior.Retained l b→ RetainedCircle l b:=
  fun f=>factorCircle (setLength l b 0) ((Equiv.sumComm _ _) f)

noncomputable abbrev retainedProjector (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) :
    Setoid (RetainedCircle l b):=projectorSetoid (l:=setLength l b 0) S

private theorem baseEdge_ne (l : Fin j→ℕ) (b c : Fin j)
    (e : Fin (setLength l b 0 c)) : c≠b := by
  intro h
  subst c
  have he:=e.isLt
  simp [setLength] at he

noncomputable def circleForward (l : Fin j→ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle l b) n→ Circle (setLength l b n)
  | Sum.inl (Sum.inr a)=>Sum.inr a
  | Sum.inl (Sum.inl ⟨c,e,u⟩)=>Sum.inl ⟨c,⟨e.val,by
      simpa only [setLength_other l b c 0 (baseEdge_ne l b c e),
        setLength_other l b c n (baseEdge_ne l b c e)] using e.isLt⟩,u⟩
  | Sum.inr (e,u)=>Sum.inl ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u⟩

noncomputable def circleBackward (l : Fin j→ℕ) (b : Fin j) (n : ℕ) :
    Circle (setLength l b n)→ StationaryGramSource.PhysicalCircle (RetainedCircle l b) n
  | Sum.inr a=>Sum.inl (Sum.inr a)
  | Sum.inl ⟨c,e,u⟩=>if hc : c=b then Sum.inr (⟨e.val,by simpa [setLength,hc] using e.isLt⟩,u)
      else Sum.inl (Sum.inl ⟨c,⟨e.val,by
        simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using e.isLt⟩,u⟩)

theorem circleBackward_forward (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (x : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    circleBackward l b n (circleForward l b n x)=x := by
  cases x with
  | inl x=>cases x with
    | inr a=>rfl
    | inl x=>
      rcases x with ⟨c,e,u⟩
      simp only [circleForward,circleBackward,dite_eq_right (baseEdge_ne l b c e)]
  | inr x=>rcases x with ⟨e,u⟩;simp [circleForward,circleBackward]

theorem circleForward_backward (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (x : Circle (setLength l b n)) : circleForward l b n (circleBackward l b n x)=x := by
  cases x with
  | inr a=>rfl
  | inl x=>
    rcases x with ⟨c,e,u⟩
    by_cases hc : c=b
    · subst c;simp [circleBackward,circleForward]
    · simp only [circleBackward,dite_eq_right hc,circleForward]

noncomputable def circleEquiv (l : Fin j→ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle l b) n≃Circle (setLength l b n) where
  toFun:=circleForward l b n
  invFun:=circleBackward l b n
  left_inv:=circleBackward_forward l b n
  right_inv:=circleForward_backward l b n

@[simp] theorem circleEquiv_root (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (a : SchurCyclicRoot j) :
    circleEquiv l b n (Sum.inl (Sum.inr a))=Sum.inr a:=rfl

theorem factorCircle_chart (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (f : StationaryGramSource.Factor (EndpointInterior.Retained l b) n) :
    circleEquiv l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n f)=
      factorCircle (setLength l b n) (EndpointInterior.factorChart l b n f) := by
  cases f with
  | inr f=>rcases f with ⟨e,u⟩;fin_cases u <;> rfl
  | inl f=>cases f with
    | inl a=>rfl
    | inr f=>
      rcases f with ⟨c,e,u⟩
      have hc:=baseEdge_ne l b c e
      change circleForward l b n (Sum.inl
          (factorCircle (setLength l b 0) (Sum.inl ⟨c,e,u⟩)))=
        factorCircle (setLength l b n) ((Equiv.sumComm _ _)
          (MultiWalkSource.OpenClean.factorForward l b n (Sum.inl (Sum.inr ⟨c,e,u⟩))))
      rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right hc]
      rfl

theorem slotCircle_chart (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    circleEquiv l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n z.1)=
      slotCircle (setLength l b n) (EndpointInterior.slotChart l b n z) := by
  change circleEquiv l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n z.1)=
    factorCircle (setLength l b n) (EndpointInterior.factorChart l b n z.1)
  exact factorCircle_chart l b n z.1

noncomputable def rowEquiv (l : Fin j→ℕ) (b : Fin j) (n : ℕ) :
    StationaryGramSource.PhysicalRow (RetainedRow l b) n≃Row (setLength l b n):=
  (MultiWalkSource.OpenClean.rowEquiv (R:=Empty) l b n).trans
    (multiWalkRowEquiv (setLength l b n)).symm

private theorem factorRow_sumComm (L : Fin j→ℕ)
    (f : MultiWalkSource.Factor (SchurCyclicRoot j) (Fin j) L) :
    multiWalkRowEquiv L (factorRow L ((Equiv.sumComm _ _) f))=
      MultiWalkSource.factorRow (endpointSourceAttachment j) L f := by
  cases f with
  | inl a=>rcases a with ⟨c,t⟩;rfl
  | inr f=>rcases f with ⟨c,e,u⟩;fin_cases u <;> rfl

theorem factorRow_chart (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (f : StationaryGramSource.Factor (EndpointInterior.Retained l b) n) :
    rowEquiv l b n (StationaryGramSource.factorRow (retainedAttachment l b) n f)=
      factorRow (setLength l b n) (EndpointInterior.factorChart l b n f) := by
  apply (multiWalkRowEquiv (setLength l b n)).injective
  change multiWalkRowEquiv (setLength l b n)
      ((multiWalkRowEquiv (setLength l b n)).symm
        (MultiWalkSource.OpenClean.rowEquiv (R:=Empty) l b n
          (StationaryGramSource.factorRow (retainedAttachment l b) n f)))=
    multiWalkRowEquiv (setLength l b n) (factorRow (setLength l b n)
      ((Equiv.sumComm _ _) (MultiWalkSource.OpenClean.factorEquiv l b n f)))
  rw [Equiv.apply_symm_apply,factorRow_sumComm]
  exact MultiWalkSource.OpenClean.factorRow_chart (endpointSourceAttachment j) l b n f

theorem slotRow_chart (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    rowEquiv l b n (StationaryGramSource.factorRow (retainedAttachment l b) n z.1)=
      slotRow (setLength l b n) (EndpointInterior.slotChart l b n z) := by
  change rowEquiv l b n (StationaryGramSource.factorRow (retainedAttachment l b) n z.1)=
    factorRow (setLength l b n) (EndpointInterior.factorChart l b n z.1)
  exact factorRow_chart l b n z.1

section Kernels
variable (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (S : Finset (Fin j))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

private theorem row_forward_le :
    StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b) (retainedAttachment l b) n P ≤
      Setoid.comap (rowEquiv l b n) (rowSetoid (EndpointInterior.rawChart l b n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    change rowSetoid (EndpointInterior.rawChart l b n P)
      (rowEquiv l b n (StationaryGramSource.factorRow (retainedAttachment l b) n (P.val z).1))
      (rowEquiv l b n (StationaryGramSource.factorRow (retainedAttachment l b) n z.1))
    have hh:=rowSetoid_mate (EndpointInterior.rawChart l b n P) (EndpointInterior.slotChart l b n z)
    simpa only [EndpointInterior.rawChart_mate,←slotRow_chart] using hh

private theorem row_backward_le : rowSetoid (EndpointInterior.rawChart l b n P) ≤
    Setoid.comap (rowEquiv l b n).symm
      (StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b) (retainedAttachment l b) n P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(EndpointInterior.slotChart l b n).surjective z
    change (StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b)
      (retainedAttachment l b) n P).r
      ((rowEquiv l b n).symm (slotRow (setLength l b n)
        ((EndpointInterior.rawChart l b n P).val (EndpointInterior.slotChart l b n z))))
      ((rowEquiv l b n).symm (slotRow (setLength l b n) (EndpointInterior.slotChart l b n z)))
    rw [EndpointInterior.rawChart_mate,←slotRow_chart,←slotRow_chart,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.rowSetoid_mate _ _ _ P z

theorem rowSetoid_chart_iff (x y : StationaryGramSource.PhysicalRow (RetainedRow l b) n) :
    (StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b) (retainedAttachment l b) n P).r x y ↔
      rowSetoid (EndpointInterior.rawChart l b n P) (rowEquiv l b n x) (rowEquiv l b n y) := by
  constructor
  · intro h;exact row_forward_le l b n P h
  · intro h
    have hh:=row_backward_le l b n P h
    change (StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b)
      (retainedAttachment l b) n P).r
      ((rowEquiv l b n).symm (rowEquiv l b n x)) ((rowEquiv l b n).symm (rowEquiv l b n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b)
      (retainedAttachment l b) n P)≃Quotient (rowSetoid (EndpointInterior.rawChart l b n P)):=
  Quotient.congr (rowEquiv l b n) (rowSetoid_chart_iff l b n P)

@[simp] theorem rowQuotientChartEquiv_mk
    (x : StationaryGramSource.PhysicalRow (RetainedRow l b) n) :
    rowQuotientChartEquiv l b n P (Quotient.mk _ x)=Quotient.mk _ (rowEquiv l b n x):=rfl

private theorem retainedProjector_le_sector : retainedProjector l b S ≤
    Setoid.comap (fun c=>circleEquiv l b n (Sum.inl c))
      (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | active a ha=>
    change sectorCircleSetoid (EndpointInterior.rawChart l b n P) S
      (Sum.inr (a,1)) (Sum.inr (OriginalEstimatesProof.nextIndex a,0))
    exact sectorCircleSetoid_projector _ S a ha

private theorem circle_forward_le :
    StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
      n (retainedProjector l b S) P ≤ Setoid.comap (circleEquiv l b n)
        (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    change (circleSetoid (EndpointInterior.rawChart l b n P) ⊔
      projectorSetoid (l:=setLength l b n) S).r
      (circleEquiv l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n (P.val z).1))
      (circleEquiv l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n z.1))
    have hh:=((le_sup_left : circleSetoid (EndpointInterior.rawChart l b n P) ≤
      sectorCircleSetoid (EndpointInterior.rawChart l b n P) S)
        (circleSetoid_mate (EndpointInterior.rawChart l b n P) (EndpointInterior.slotChart l b n z)))
    simpa only [EndpointInterior.rawChart_mate,←slotCircle_chart] using hh
  | retained x y h=>exact retainedProjector_le_sector l b n S P h

private theorem circle_backward_le : sectorCircleSetoid (EndpointInterior.rawChart l b n P) S ≤
    Setoid.comap (circleEquiv l b n).symm
      (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        n (retainedProjector l b S) P) := by
  unfold sectorCircleSetoid
  apply sup_le
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z=>
      obtain ⟨z,rfl⟩:=(EndpointInterior.slotChart l b n).surjective z
      change (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b)
        (retainedFactorCircle l b) n (retainedProjector l b S) P).r
        ((circleEquiv l b n).symm (slotCircle (setLength l b n)
          ((EndpointInterior.rawChart l b n P).val (EndpointInterior.slotChart l b n z))))
        ((circleEquiv l b n).symm (slotCircle (setLength l b n) (EndpointInterior.slotChart l b n z)))
      rw [EndpointInterior.rawChart_mate,←slotCircle_chart,←slotCircle_chart,
        Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact StationaryGramSource.circleSetoid_mate _ _ _ _ P z
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | active a ha=>
      change (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b)
        (retainedFactorCircle l b) n (retainedProjector l b S) P).r
        (Sum.inl (Sum.inr (a,1))) (Sum.inl (Sum.inr (OriginalEstimatesProof.nextIndex a,0)))
      exact StationaryGramSource.circleSetoid_retained _ _ _ _ P _ _
        (Relation.EqvGen.rel _ _ (ProjectorStep.active a ha))

theorem circleSetoid_chart_iff (x y : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
      n (retainedProjector l b S) P).r x y ↔
      sectorCircleSetoid (EndpointInterior.rawChart l b n P) S (circleEquiv l b n x) (circleEquiv l b n y) := by
  constructor
  · intro h;exact circle_forward_le l b n S P h
  · intro h
    have hh:=circle_backward_le l b n S P h
    change (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) n (retainedProjector l b S) P).r
      ((circleEquiv l b n).symm (circleEquiv l b n x)) ((circleEquiv l b n).symm (circleEquiv l b n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
      n (retainedProjector l b S) P)≃
      Quotient (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S):=
  Quotient.congr (circleEquiv l b n) (circleSetoid_chart_iff l b n S P)

@[simp] theorem circleQuotientChartEquiv_mk
    (x : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    circleQuotientChartEquiv l b n S P (Quotient.mk _ x)=Quotient.mk _ (circleEquiv l b n x):=rfl

end Kernels
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `selected_numeric_labels` -/

section

/-! Complete actual H2 numerical labels in the selected stationary chart.
Only the original Gram-port inequalities remain in the subtype. Samples
and endpoint circles are arbitrary colors of their true generated classes. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {j d m : ℕ}

abbrev ChartLabels (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) (d m : ℕ):=
  StationaryGramSource.NumericalLabels (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
    (retainedFactorCircle l b) (retainedProjector l b S) n P d m

def ChartCircleProper (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (g : Quotient (StationaryGramSource.circleSetoid (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) n (retainedProjector l b S) P)→ Fin d) : Prop:=
  (∀c : Fin j,∀e : Fin (setLength l b 0 c),
    g (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e,(0 : Fin 2)⟩)))≠
      g (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e,(1 : Fin 2)⟩))))∧
  ∀e : Fin n,g (Quotient.mk _ (Sum.inr (e,(0 : Fin 2))))≠
    g (Quotient.mk _ (Sum.inr (e,(1 : Fin 2))))

noncomputable def numericalLabelsEquiv (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    ((Quotient (rowSetoid (EndpointInterior.rawChart l b n P))→ Fin m)×
      (Quotient (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S)→ Fin d))≃
        ChartLabels l b n S P d m where
  toFun X:=(fun q=>X.1 (rowQuotientChartEquiv l b n P q),
    fun q=>X.2 (circleQuotientChartEquiv l b n S P q))
  invFun X:=(fun q=>X.1 ((rowQuotientChartEquiv l b n P).symm q),
    fun q=>X.2 ((circleQuotientChartEquiv l b n S P).symm q))
  left_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

/-- Every original proper pair is retained exactly once: unselected base
pairs and selected path pairs. The H2 endpoint circles have no inequality. -/
theorem circleProper_chart_iff (l : Fin j→ℕ) (b : Fin j) (n : ℕ) (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (g : Quotient (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S)→ Fin d) :
    JoinedCircleProper (EndpointInterior.rawChart l b n P) S g ↔
      ChartCircleProper l b n S P (fun q=>g (circleQuotientChartEquiv l b n S P q)) := by
  constructor
  · intro h
    constructor
    · intro c e
      have hc : c≠b:=by
        intro he
        subst c
        have hi:=e.isLt
        simp [setLength] at hi
      let e' : Fin (setLength l b n c):=⟨e.val,by
        simpa only [setLength_other l b c 0 hc,setLength_other l b c n hc] using e.isLt⟩
      change g (circleQuotientChartEquiv l b n S P
          (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e,0⟩))))≠
        g (circleQuotientChartEquiv l b n S P (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e,1⟩))))
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk]
      exact h c e'
    · intro e
      let e' : Fin (setLength l b n b):=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
      change g (circleQuotientChartEquiv l b n S P (Quotient.mk _ (Sum.inr (e,0))))≠
        g (circleQuotientChartEquiv l b n S P (Quotient.mk _ (Sum.inr (e,1))))
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk]
      exact h b e'
  · rintro ⟨ho,hs⟩ c e
    by_cases hc : c=b
    · subst c
      let e' : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
      have hh:=hs e'
      change g (circleQuotientChartEquiv l b n S P (Quotient.mk _ (Sum.inr (e',0))))≠
        g (circleQuotientChartEquiv l b n S P (Quotient.mk _ (Sum.inr (e',1)))) at hh
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk] at hh
      exact hh
    · let e' : Fin (setLength l b 0 c):=⟨e.val,by
        simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using e.isLt⟩
      have hh:=ho c e'
      change g (circleQuotientChartEquiv l b n S P
          (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e',0⟩))))≠
        g (circleQuotientChartEquiv l b n S P
          (Quotient.mk _ (Sum.inl (Sum.inl ⟨c,e',1⟩)))) at hh
      rw [circleQuotientChartEquiv_mk,circleQuotientChartEquiv_mk] at hh
      exact hh

private def paletteProductSubtypeEquiv {A B : Type*} (p : B→ Prop) :
    (A×{b : B //p b})≃{x : A×B //p x.2} where
  toFun x:=⟨(x.1,x.2.val),x.2.property⟩
  invFun x:=(x.val.1,⟨x.val.2,x.property⟩)
  left_inv x:=by cases x;rfl
  right_inv x:=by apply Subtype.ext;rfl

/-- A genuine equivalence of the complete original numerical fiber,
with no additional source injectivity or nonempty-domain hypothesis. -/
noncomputable def numericSectorLabelsChartEquiv (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) (d m : ℕ) :
    NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m≃
      {X : ChartLabels l b n S P d m //ChartCircleProper l b n S P X.2}:=
  (numericSectorProperPaletteEquiv (setLength l b n) (EndpointInterior.rawChart l b n P) S d m).trans
    ((paletteProductSubtypeEquiv (JoinedCircleProper (EndpointInterior.rawChart l b n P) S)).trans
      (Equiv.subtypeEquiv (numericalLabelsEquiv l b n S P)
        (fun X=>circleProper_chart_iff l b n S P X.2)))

theorem numericSectorLabelsChartEquiv_row (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (S : Finset (Fin j)) (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (X : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m)
    (a : StationaryGramSource.PhysicalRow (RetainedRow l b) n) :
    (numericSectorLabelsChartEquiv l b n S P d m X).val.1 (Quotient.mk _ a)=
      X.row (Quotient.mk _ (rowEquiv l b n a)) := by
  change X.row (rowQuotientChartEquiv l b n P (Quotient.mk _ a))=_
  rw [rowQuotientChartEquiv_mk]

theorem numericSectorLabelsChartEquiv_circle (l : Fin j→ℕ) (b : Fin j) (n : ℕ)
    (S : Finset (Fin j)) (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (X : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m)
    (a : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    (numericSectorLabelsChartEquiv l b n S P d m X).val.2 (Quotient.mk _ a)=
      X.circle (Quotient.mk _ (circleEquiv l b n a)) := by
  change X.circle (circleQuotientChartEquiv l b n S P (Quotient.mk _ a))=_
  rw [circleQuotientChartEquiv_mk]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
