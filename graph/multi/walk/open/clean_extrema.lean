import graph.multi.walk.open.clean_retained_erasure
import graph.multi.walk.clean.open_writer_boundary
import graph.offdiag.schur.clean.reverse_stops
import graph.finite.row_slot_substitution_no_return
import graph.finite.singleton_forest_transform
import graph.finite.open.adjacent_boundary
import graph.multi.walk.clean.stopped_last

/-!
# Clean extrema

This module collects the following parts, each in its own section:

- `clean_selected_ends`: Literal selected-end and genuine stop recovery for same-copy clean insertion with arbitrary retained sources. The original nonsingleton row domain excludes the coincident-gap cap through the actual cl
- `clean_pendant_steps`: The literal selected endpoint replacement adds one pendant cell at an actual stopped end of each of the two original strands. The stopped condition refers to genuine chronological neighbors, not a com
- `clean_components`: The actual old/fresh carrier identifies the real component relation with the literal pendant extension. All component equivalences and cardinality changes therefore follow from the original generators
- `clean_extrema`: Actual computed writer addresses. The fresh primary cell is the true maximum original edge of its whole component, and the retained selected cell is the true penultimate. No address is stored.
-/

/-! ## `clean_selected_ends` -/

section

/-! Literal selected-end and genuine stop recovery for same-copy clean
insertion with arbitrary retained sources. The original nonsingleton row
domain excludes the coincident-gap cap through the actual clean cell. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same openCleanOldEdge
  openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

omit [Fintype I] in
theorem clean_endpointSlot_actual (r : F→ℕ) (l : I→ℕ)
    (b : I) (e : Fin n) (t u : Fin 2) :
    slotEquiv r l b n (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (e,t) u)=
      gramSlot r (setLength l b n)
        ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩ u t:=by
  fin_cases t <;> fin_cases u <;> rfl

omit [Fintype I] in
theorem clean_selectedSlot_actual (r : F→ℕ) (l : I→ℕ)
    (b : I) (B : FiniteOpenDoubleGap.Boundary n) (j u : Fin 2) :
    slotEquiv r l b n
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) u)=
      gramSlot r (setLength l b n) (openCleanSelectedOriginalEdge l b B j) u (B.side j):=by
  exact clean_endpointSlot_actual r l b (B.endpoint j).1 (B.endpoint j).2 u

omit [Fintype I] in
theorem clean_selected_end_iff (r : F→ℕ) (l : I→ℕ)
    (b : I) (B : FiniteOpenDoubleGap.Boundary n)
    (a : Edge (setLength l b n)) (t : Fin 2) :
    StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B
      ((slotEquiv r l b n).symm (gramSlot r (setLength l b n) a 0 t))↔
      ∃j : Fin 2,a=openCleanSelectedOriginalEdge l b B j ∧t=B.side j:=by
  constructor
  · rintro ⟨j,u,he⟩
    have hh:=congrArg (slotEquiv r l b n) he
    rw [clean_selectedSlot_actual,Equiv.apply_symm_apply] at hh
    have hd:=gramSlot_injective r (setLength l b n) hh
    exact ⟨j,hd.1,hd.2.2⟩
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j,0,?_⟩
    apply (slotEquiv r l b n).injective
    rw [Equiv.apply_symm_apply,clean_selectedSlot_actual]
omit [Fintype I] in
/-- The actual old clean cell determines both selected crossing directions.
Only its true endpoint permutation selects the opposite endpoint. -/
theorem crossMates_of_cleanCell_outward (r : F→ℕ) (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (P : MultiWalkSource.RawPairing r (setLength l b n))
    (a : CleanEdge r (setLength l b n) P)
    (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
    (hb : (cleanMate r (setLength l b n) P a).val=openCleanSelectedOriginalEdge l b B 1)
    (hside : (cleanCellData r (setLength l b n) P a).2 (B.side 0)=B.side 1) :
    StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B
      ((rawPairingEquiv r l b n).symm P):=by
  let Q:=(rawPairingEquiv r l b n).symm P
  let π:=(cleanCellData r (setLength l b n) P a).1
  have hm (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
      P.val (slotEquiv r l b n z)=slotEquiv r l b n (Q.val z):=by
    simpa only [Q,Equiv.apply_symm_apply] using rawPairingEquiv_mate r l b n Q z
  have hleft (u : Fin 2) :
      Q.val (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint 0) u)=
        StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint 1) (π u):=by
    apply (slotEquiv r l b n).injective
    rw [←hm,clean_selectedSlot_actual,clean_selectedSlot_actual,←ha,←hb,←hside]
    exact cleanCellData_mates r (setLength l b n) P a u (B.side 0)
  have hright (u : Fin 2) :
      Q.val (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint 1) u)=
        StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint 0) (π.symm u):=by
    have h:=congrArg Q.val (hleft (π.symm u))
    rw [Q.property.1,Equiv.apply_symm_apply] at h
    exact h.symm
  intro j u
  by_cases hj : j=0
  · subst j
    exact ⟨π u,hleft u⟩
  · have hj1 : j=1:=by
      apply Fin.ext
      have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hb:=j.isLt
      change j.val=1
      omega
    subst j
    exact ⟨π.symm u,hright u⟩

section SelectedGuards
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀

omit [Fintype R] [Fintype I] in
theorem clean_selectedRow_port (j u : Fin 2) :
    cleanSelectedRow r α l b B j=
      factorRow α low (slotEquiv r l b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) u)).1 := by
  rw [cleanSelectedRow,←slotRow_chart,←slotRow_chart]
  apply congrArg (rowEquiv (R:=R) l b n)
  rw [StationaryGramSource.OpenClean.factorRow_endpoint,StationaryGramSource.OpenClean.factorRow_endpoint]

omit [Fintype R] [Fintype I] in
theorem clean_selectedRow_eq_physical (j : Fin 2) :
    cleanSelectedRow r α l b B j=rowEquiv (R:=R) l b n
      (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint j))):=by
  rw [cleanSelectedRow,←slotRow_chart,StationaryGramSource.OpenClean.factorRow_endpoint]

include hP

omit [Fintype R] in
omit [Fintype I] in
theorem clean_selected_end_row_charts (a : CleanEdge r low P₀) (j : Fin 2)
    (ha : a.val=openCleanSelectedOriginalEdge l b B j) :
    cleanCellEndRow (R:=R) r low P₀ (a,B.side j)=cleanSelectedRow r α l b B j ∧
    cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,B.side j))=
      cleanSelectedRow r α l b B j.rev ∧
    cleanCellEndRow (R:=R) r up Q (E (.inl a),B.side j)=freshRow (R:=R) l b B j ∧
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),B.side j))=
      freshRow (R:=R) l b B j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hz : slotEquiv r l b n
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) 0)=
        gramSlot r low a.val 0 (B.side j):=by
    rw [clean_selectedSlot_actual,←ha]
  have hm : (P₀).val (gramSlot r low a.val 0 (B.side j))=
      slotEquiv r l b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j.rev) v) := by
    have h:=rawPairingEquiv_mate r l b n P
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) 0)
    rw [hz,hv] at h
    exact h
  have hl : cleanCellEndRow (R:=R) r low P₀ (a,B.side j)=cleanSelectedRow r α l b B j := by
    have h:=congrArg (fun z : GlobalSlots (degree r low)=>factorRow α low z.1) hz
    rw [gramSlot_row] at h
    exact h.symm
  have hlm : cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,B.side j))=
      cleanSelectedRow r α l b B j.rev := by
    rw [cleanCellEndMateRow_eq_slotMate r α low P₀ a (B.side j) 0,hm]
    exact (clean_selectedRow_port r α l b B j.rev v).symm
  have hu : cleanCellEndRow (R:=R) r up Q (E (.inl a),B.side j)=freshRow (R:=R) l b B j := by
    have h:=clean_old_slot_row_selected r α l b B j 0
    rw [hz,oldSlots_gramSlot,gramSlot_row] at h
    exact h
  refine ⟨hl,hlm,hu,?_⟩
  calc
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),B.side j))=
        factorRow α up ((Q).val (gramSlot r up (E (.inl a)).val 0 (B.side j))).1:=
      cleanCellEndMateRow_eq_slotMate r α up Q (E (.inl a)) (B.side j) 0
    _=factorRow α up (oldSlots r l b B.layout ((P₀).val (gramSlot r low a.val 0 (B.side j)))).1:=by
      change factorRow α up ((Q).val (gramSlot r up (openCleanOldEdge l b B.layout a.val) 0 (B.side j))).1=_
      rw [←oldSlots_gramSlot,oldSlots_mate]
    _=factorRow α up (oldSlots r l b B.layout (slotEquiv r l b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j.rev) v))).1:=by rw [hm]
    _=freshRow (R:=R) l b B j.rev:=by
      exact clean_old_slot_row_selected r α l b B j.rev v

theorem clean_goodEnd_old_selected (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B
      ((slotEquiv r l b n).symm (gramSlot r low a.val 0 t))) :
    CleanGoodEnd r α up Q (E (.inl a),t) := by
  obtain ⟨j,ha,ht⟩:=(clean_selected_end_iff r l b B a.val t).mp hs
  rw [ht,cleanGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts r α l b B π P hP a j ha
  rw [h.2.2.1,h.2.2.2]
  exact clean_rowPairGood_fresh r α l b B π P hP j

theorem clean_goodEnd_fresh_outer_selected_iff (a : CleanEdge r low P₀) (j : Fin 2)
    (ha : a.val=openCleanSelectedOriginalEdge l b B j) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (B.side j) 0)↔
      CleanGoodEnd r α low P₀ (a,B.side j) := by
  rw [clean_goodEnd_fresh_outer_iff r α l b B π P hP j,cleanGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts r α l b B π P hP a j ha
  rw [h.1,h.2.1]
omit [Fintype I] in
/-- Literal selected endpoint cross-mates identify the actual clean
mate and its endpoint direction. -/
theorem clean_selected_anchor_mate
    (anchor : Fin 2→ CleanEdge r low P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j) (j : Fin 2) :
    cleanMate r low P₀ (anchor j)=anchor j.rev ∧
      (cleanCellData r low P₀ (anchor j)).2 (B.side j)=B.side j.rev:=by
  obtain ⟨v,hv⟩:=hP j 0
  have hh:=rawPairingEquiv_mate r l b n P
    (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) 0)
  rw [clean_selectedSlot_actual,hv,clean_selectedSlot_actual,←ha j,←ha j.rev] at hh
  have hs:=cleanCellData_mates r low P₀ (anchor j) 0 (B.side j)
  have he:=gramSlot_injective r low (hs.symm.trans hh)
  exact ⟨Subtype.ext he.1,he.2.2⟩

/-- Even in one copy the two selected actual components are distinct:
they are genuine mates, and a guarded strand cannot be self-paired. -/
theorem clean_selected_anchor_classes_injective
    (anchor : Fin 2→ CleanEdge r low P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j) :
    ∀i j,(cleanStrandSetoid r α low P₀).r (anchor i) (anchor j)→ i=j:=by
  intro i j h
  by_cases hij : i=j
  · exact hij
  have hj : j=i.rev:=by
    fin_cases i <;> fin_cases j <;> simp_all
  subst j
  apply False.elim
  apply cleanStrand_not_related_mate r α low P₀ (anchor i)
  rw [(clean_selected_anchor_mate r l b B P hP anchor ha i).1]
  exact h

omit [Fintype R] in
omit [Fintype I] in
/-- The actual nonsingleton-row domain excludes the equal-gap cap.
The excluded branch is detected by the true selected clean cell, not
by an externally supplied gap mask. -/
theorem clean_distinct_gaps_of_noSingleton
    (hrows : NoSingletonRows r α low P₀)
    (a : CleanEdge r low P₀) (ha : a.val=openCleanSelectedOriginalEdge l b B 0) :
    B.layout.leftGap≠B.layout.rightGap:=by
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)
  intro he
  have hr:=clean_selected_end_row_charts r α l b B (Equiv.refl _) P hP a 0 ha
  simp only [show (0 : Fin 2).rev=1 by decide] at hr
  have hn:=cleanCellEndRow_mate_ne_of_noSingleton r α low P₀ hrows (a,B.side 0)
  apply hn
  rw [hr.1,hr.2.1,clean_selectedRow_eq_physical,clean_selectedRow_eq_physical]
  change rowEquiv (R:=R) l b n (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)))=
    rowEquiv (R:=R) l b n (Sum.inr (FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)))
  rw [he]


theorem clean_lower_stopped_of_fresh_stopped
    (anchor : Fin 2→ CleanEdge r low P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
    (hrows : NoSingletonRows r α low P₀)
    (hstop : ∀j (d : CleanEdge r up Q),
      ¬(CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (B.side j) 0) ∧
        gramChronologicalNeighbor up (E (.inr j)).val (B.side j)=some d.val)) :
    ∀j (d : CleanEdge r low P₀),
      ¬(CleanGoodEnd r α low P₀ (anchor j,B.side j) ∧
        gramChronologicalNeighbor low (anchor j).val (B.side j)=some d.val):=by
  have hg:=clean_distinct_gaps_of_noSingleton r α l b B P hP hrows (anchor 0) (ha 0)
  intro j d h
  apply hstop j (E (.inl d))
  refine ⟨(clean_goodEnd_fresh_outer_selected_iff r α l b B π P hP
    (anchor j) j (ha j)).mpr h.1,?_⟩
  exact CompressedLiftGram.SchurSourcePhysical.Stationary.openClean_selected_neighbor_fresh_old
    l b B j hg d.val (by simpa only [ha j] using h.2)

end SelectedGuards
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_pendant_steps` -/

section

/-! The literal selected endpoint replacement adds one pendant cell at
an actual stopped end of each of the two original strands. The stopped
condition refers to genuine chronological neighbors, not a component
or quotient decoder. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

private theorem finTwo_zero_or_one (u : Fin 2) : u=0 ∨u=1:=by
  fin_cases u <;> simp
section Pendant
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree ρ l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree ρ l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv ρ l b n P
local notation "Q" => rawInsert ρ l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b B.layout B.side π P₀
local notation "SelectedEnd" => fun (a : CleanEdge ρ low P₀) (t : Fin 2)=>
  StationaryGramSource.OpenClean.SelectedSlot (retainedDegree ρ l b) B
    (Equiv.symm (slotEquiv ρ l b n) (gramSlot ρ low (Subtype.val a) 0 t))

variable (anchor : Fin 2→ CleanEdge ρ (setLength l b n)
    (rawPairingEquiv ρ l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge ρ (setLength l b n)
      (rawPairingEquiv ρ l b n P)),
    ¬(CleanGoodEnd ρ α (setLength l b n)
        (rawPairingEquiv ρ l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))

include hP ha hstop
private theorem stopped_selected_shared_false (a d : CleanEdge ρ low P₀) (t r : Fin 2)
    (hs : SelectedEnd a t) (hG : CleanGoodEnd ρ α low P₀ (a,t))
    (hr : cleanCellEndRow (R:=R) ρ low P₀ (a,t)=cleanCellEndRow (R:=R) ρ low P₀ (d,r))
    (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff ρ l b B a.val t).mp hs
  have he : a=anchor j:=Subtype.ext (haj.trans (ha j).symm)
  have hn:=endpointRow_eq_other_edge low a.val d.val t r hr
    (fun h=>hne (Subtype.ext h))
  exact hstop j d ⟨by simpa only [he,ht] using hG,by simpa only [he,ht] using hn.1⟩

omit hstop in
omit [Fintype R] in
omit [Fintype I] in
private theorem selectedRow_injective
    (hrows : NoSingletonRows ρ α low P₀) :
    Function.Injective (cleanSelectedRow ρ α l b B):=by
  have hg:=clean_distinct_gaps_of_noSingleton ρ α l b B P hP hrows (anchor 0) (ha 0)
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1) at hg
  intro i j h
  rw [clean_selectedRow_eq_physical,clean_selectedRow_eq_physical] at h
  have he:=Sum.inr.inj ((rowEquiv (R:=R) l b n).injective h)
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hg he).elim
  · exact (hg he.symm).elim
  · rfl

omit hstop in
include α in
private theorem upper_old_selected_shared_false (a d : CleanEdge ρ low P₀) (t r : Fin 2)
    (hs : SelectedEnd a t)
    (hr : cleanCellEndRow (R:=R) ρ up Q (E (.inl a),t)=
      cleanCellEndRow (R:=R) ρ up Q (E (.inl d),r)) (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff ρ l b B a.val t).mp hs
  have hu:=(clean_selected_end_row_charts ρ α l b B π P hP a j haj).2.2.1
  rw [ht,hu] at hr
  by_cases hd : SelectedEnd d r
  · obtain ⟨i,hdi,hi⟩:=(clean_selected_end_iff ρ l b B d.val r).mp hd
    have hv:=(clean_selected_end_row_charts ρ α l b B π P hP d i hdi).2.2.1
    rw [hi,hv] at hr
    have hji:=freshRow_injective (R:=R) l b B hr
    exact hne (Subtype.ext (haj.trans (by rw [hji];exact hdi.symm)))
  · have hv:=(clean_old_end_rows_not_selected ρ α l b B π P hP d r hd).1
    rw [hv] at hr
    exact oldRowMap_ne_fresh (R:=R) l b B _ j hr.symm

/-- Every old chronological generator is retained, and no old generator
is introduced when the selected ends are actual stops. -/
theorem clean_pendant_old_step_iff (a d : CleanEdge ρ low P₀) :
    CleanStrandStep ρ α up Q (E (.inl a)) (E (.inl d))↔
      CleanStrandStep ρ α low P₀ a d := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
    have had : a≠d:=fun he=>hne (congrArg (fun z=>E (.inl z)) he)
    have hs : ¬SelectedEnd a t:=fun hs=>upper_old_selected_shared_false ρ α l b B π P hP anchor ha a d t r hs hr had
    have hd : ¬SelectedEnd d r:=fun hd=>upper_old_selected_shared_false ρ α l b B π P hP anchor ha d a r t hd hr.symm had.symm
    have haR:=(clean_old_end_rows_not_selected ρ α l b B π P hP a t hs).1
    have hdR:=(clean_old_end_rows_not_selected ρ α l b B π P hP d r hd).1
    rw [haR,hdR] at hr
    exact (cleanStrandStep_iff_endpoint_row ρ α low P₀ a d).mpr
      ⟨t,r,(clean_goodEnd_old_not_selected_iff ρ α l b B π P hP a t hs).mp hG,
        oldRowMap_injective (R:=R) l b B hr,had⟩
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α low P₀ a d).mp h
    have hn:=endpointRow_eq_other_edge low a.val d.val t r hr (fun he=>hne (Subtype.ext he))
    have hD : CleanGoodEnd ρ α low P₀ (d,r):=by
      rw [hn.2]
      exact cleanGoodEnd_neighbor ρ α low P₀ t hn.1 hG
    have hs : ¬SelectedEnd a t:=fun hs=>stopped_selected_shared_false ρ α l b B P hP anchor ha hstop a d t r hs hG hr hne
    have hd : ¬SelectedEnd d r:=fun hd=>stopped_selected_shared_false ρ α l b B P hP anchor ha hstop d a r t hd hD hr.symm hne.symm
    refine (cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mpr ⟨t,r,?_,?_,?_⟩
    · exact (clean_goodEnd_old_not_selected_iff ρ α l b B π P hP a t hs).mpr hG
    · rw [(clean_old_end_rows_not_selected ρ α l b B π P hP a t hs).1,
        (clean_old_end_rows_not_selected ρ α l b B π P hP d r hd).1,hr]
    · intro he
      exact hne (Sum.inl.inj ((E).injective he))

/-- A fresh internal endpoint attaches to its genuine selected old cell;
the outer endpoint has no continuation because the lower end stopped. -/
theorem clean_pendant_fresh_old_step_iff (j : Fin 2) (a : CleanEdge ρ low P₀) :
    CleanStrandStep ρ α up Q (E (.inr j)) (E (.inl a))↔a=anchor j := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
    let u : Fin 2:=(gramCorePathSidePerm (B.side j)).symm t
    have ht : t=gramCorePathSidePerm (B.side j) u:=(Equiv.apply_symm_apply _ _).symm
    rw [ht] at hr hG
    rcases finTwo_zero_or_one u with hu|hu
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state ρ α l b B π P j _] at hr
      simp only [ite_true] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff ρ l b B a.val r).mp hs
        have hv:=(clean_selected_end_row_charts ρ α l b B π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        exact (oldRowMap_ne_fresh (R:=R) l b B _ _ hr).elim
      · have hv:=(clean_old_end_rows_not_selected ρ α l b B π P hP a r hs).1
        rw [hv] at hr
        have hrow:=oldRowMap_injective (R:=R) l b B hr
        by_cases he : a=anchor j
        · exact he
        · have hg:=(clean_goodEnd_fresh_outer_selected_iff ρ α l b B π P hP (anchor j) j (ha j)).mp hG
          have hstart:=(clean_selected_end_row_charts ρ α l b B π P hP (anchor j) j (ha j)).1
          have hshared : cleanCellEndRow (R:=R) ρ low P₀ (anchor j,B.side j)=cleanCellEndRow (R:=R) ρ low P₀ (a,r):=
            hstart.trans hrow
          have hn:=endpointRow_eq_other_edge low (anchor j).val a.val (B.side j) r hshared
            (fun hh=>he (Subtype.ext hh).symm)
          exact (hstop j a ⟨hg,hn.1⟩).elim
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state ρ α l b B π P j _] at hr
      simp only [show (1 : Fin 2)≠0 by decide,ite_false] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff ρ l b B a.val r).mp hs
        have hv:=(clean_selected_end_row_charts ρ α l b B π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        have hji:=freshRow_injective (R:=R) l b B hr
        apply Subtype.ext
        exact hai.trans (by rw [←hji];exact (ha j).symm)
      · have hv:=(clean_old_end_rows_not_selected ρ α l b B π P hP a r hs).1
        rw [hv] at hr
        exact (oldRowMap_ne_fresh (R:=R) l b B _ _ hr.symm).elim
  · rintro rfl
    refine (cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mpr
      ⟨gramCorePathSidePerm (B.side j) 1,B.side j,clean_goodEnd_fresh_internal ρ α l b B π P hP j,?_,?_⟩
    · rw [clean_fresh_end_row_state ρ α l b B π P j 1]
      simp only [show (1 : Fin 2)≠0 by decide,ite_false]
      exact ((clean_selected_end_row_charts ρ α l b B π P hP (anchor j) j (ha j)).2.2.1).symm
    · intro he
      have hh:=(E).injective he
      cases hh

/-- The two new cells are paired by the original Wick involution, but
are never chronological neighbors of one another. -/
theorem clean_pendant_fresh_step_false
    (hrows : NoSingletonRows ρ α low P₀) (i j : Fin 2) :
    ¬CleanStrandStep ρ α up Q (E (.inr i)) (E (.inr j)) := by
  intro h
  obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
  let u : Fin 2:=(gramCorePathSidePerm (B.side i)).symm t
  let v : Fin 2:=(gramCorePathSidePerm (B.side j)).symm r
  have ht : t=gramCorePathSidePerm (B.side i) u:=(Equiv.apply_symm_apply _ _).symm
  have hv : r=gramCorePathSidePerm (B.side j) v:=(Equiv.apply_symm_apply _ _).symm
  rw [ht,hv,clean_fresh_end_row_state ρ α l b B π P i u,
    clean_fresh_end_row_state ρ α l b B π P j v] at hr
  have hij : i≠j:=fun he=>hne (congrArg (fun z=>E (.inr z)) he)
  rcases finTwo_zero_or_one u with hu|hu <;> rcases finTwo_zero_or_one v with hw|hw
    <;> simp only [hu,hw,ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at hr
  · exact hij (selectedRow_injective ρ α l b B P hP anchor ha hrows
      (oldRowMap_injective (R:=R) l b B hr))
  · exact oldRowMap_ne_fresh (R:=R) l b B _ _ hr
  · exact oldRowMap_ne_fresh (R:=R) l b B _ _ hr.symm
  · exact hij (freshRow_injective (R:=R) l b B hr)
end Pendant
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_components` -/

section

/-! The actual old/fresh carrier identifies the real component relation
with the literal pendant extension. All component equivalences and
cardinality changes therefore follow from the original generators. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Components
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
local notation "rel" => CleanStrandStep r α low P₀
variable (anchor : Fin 2→ CleanEdge r (setLength l b n)
    (rawPairingEquiv r l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge r (setLength l b n)
      (rawPairingEquiv r l b n P)),
    ¬(CleanGoodEnd r α (setLength l b n)
        (rawPairingEquiv r l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonRows r α (setLength l b n)
    (rawPairingEquiv r l b n P))
include hP ha hstop hrows

private theorem clean_pendant_generator_related (x y : CleanEdge r low P₀⊕Fin 2)
    (h : CleanStrandStep r α up Q (E x) (E y)) :
    (PendantComponent.upperSetoid rel anchor).r x y := by
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact Relation.EqvGen.rel _ _ (PendantComponent.Step.old
        ((clean_pendant_old_step_iff r α l b B π P hP anchor ha hstop a d).mp h))
    | inr j=>
      have he:=(clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j a).mp h.symm
      subst a
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j))
  | inr j=>
    cases y with
    | inl a=>
      have he:=(clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j a).mp h
      subst a
      exact Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j)
    | inr i=>exact (clean_pendant_fresh_step_false r α l b B π P hP anchor ha hstop hrows j i h).elim

private theorem clean_pendant_upper_le : cleanStrandSetoid r α up Q≤
    Setoid.comap (E).symm (PendantComponent.upperSetoid rel anchor) := by
  apply Setoid.eqvGen_le
  intro x y h
  exact clean_pendant_generator_related r α l b B π P hP anchor ha hstop hrows
    ((E).symm x) ((E).symm y) (by simpa only [Equiv.apply_symm_apply] using h)

private theorem clean_pendant_lower_le : PendantComponent.upperSetoid rel anchor≤
    Setoid.comap E (cleanStrandSetoid r α up Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | old h=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_old_step_iff r α l b B π P hP anchor ha hstop _ _).mpr h)
  | attach j=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j (anchor j)).mpr rfl)

/-- The real generated strand relation agrees exactly with the pendant
relation on the literal old/fresh carrier. -/
theorem clean_pendant_related_iff (x y : CleanEdge r low P₀⊕Fin 2) :
    (cleanStrandSetoid r α up Q).r (E x) (E y)↔
      (PendantComponent.upperSetoid rel anchor).r x y := by
  constructor
  · intro h
    have hh:=clean_pendant_upper_le r α l b B π P hP anchor ha hstop hrows h
    change (PendantComponent.upperSetoid rel anchor).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact clean_pendant_lower_le r α l b B π P hP anchor ha hstop hrows h


noncomputable def cleanPendantStrandEquiv :
    CleanStrandClass r α up Q≃CleanStrandClass r α low P₀:=
  PendantComponent.carrierClassEquiv rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows)

local notation "C" => cleanPendantStrandEquiv r α l b B π P hP anchor ha hstop hrows

@[simp] theorem cleanPendantStrandEquiv_old (a : CleanEdge r low P₀) :
    C (Quotient.mk _ (E (.inl a)))=Quotient.mk _ a:=
  PendantComponent.carrierClassEquiv_old rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows) a

@[simp] theorem cleanPendantStrandEquiv_fresh (j : Fin 2) :
    C (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (anchor j):=
  PendantComponent.carrierClassEquiv_fresh rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows) j

noncomputable def cleanPendantComponentEquiv (a : CleanEdge r low P₀) :
    CleanStrandComponent r α up Q (E (.inl a))≃
      CleanStrandComponent r α low P₀ a⊕
        {j : Fin 2 // (cleanStrandSetoid r α low P₀).r a (anchor j)}:=
  PendantComponent.carrierComponentEquiv rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows) a

theorem clean_pendant_component_card (a : CleanEdge r low P₀) :
    cleanStrandLength r α up Q (E (.inl a))=
      cleanStrandLength r α low P₀ a+
        Nat.card {j : Fin 2 // (cleanStrandSetoid r α low P₀).r a (anchor j)}:=by
  have hc:=PendantComponent.carrierComponent_card rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows) a
  change Nat.card (CleanStrandComponent r α up Q (E (.inl a)))=
    Nat.card (CleanStrandComponent r α low P₀ a)+
      Nat.card {j : Fin 2 // (cleanStrandSetoid r α low P₀).r a (anchor j)} at hc
  simpa only [cleanStrandComponent_card] using hc

theorem clean_pendant_selected_component_card (i : Fin 2) :
    cleanStrandLength r α up Q (E (.inl (anchor i)))=
      cleanStrandLength r α low P₀ (anchor i)+1:=by
  have hc:=PendantComponent.carrierComponent_card_at_anchor rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows)
    (clean_selected_anchor_classes_injective r α l b B P hP anchor ha) i
  change Nat.card (CleanStrandComponent r α up Q (E (.inl (anchor i))))=
    Nat.card (CleanStrandComponent r α low P₀ (anchor i))+1 at hc
  simpa only [cleanStrandComponent_card] using hc

theorem clean_pendant_other_component_card (a : CleanEdge r low P₀)
    (hother : ∀j,¬(cleanStrandSetoid r α low P₀).r a (anchor j)) :
    cleanStrandLength r α up Q (E (.inl a))=cleanStrandLength r α low P₀ a:=by
  have hc:=PendantComponent.carrierComponent_card_other rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows) a hother
  change Nat.card (CleanStrandComponent r α up Q (E (.inl a)))=
    Nat.card (CleanStrandComponent r α low P₀ a) at hc
  simpa only [cleanStrandComponent_card] using hc

theorem cleanPendantStrandEquiv_mate (z : CleanStrandClass r α up Q) :
    C (cleanStrandMate r α up Q z)=cleanStrandMate r α low P₀ (C z):=by
  apply PendantComponent.carrierClassEquiv_mate rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows)
    (cleanMate r low P₀) Fin.rev (cleanStrandMate r α low P₀) (cleanStrandMate r α up Q)
    (fun _=>rfl) ?_ ?_ ?_ z
  · intro a
    change Quotient.mk _ (cleanMate r up Q (E (.inl a)))=_
    rw [cleanEdgeCarrier_mate_old]
  · intro j
    change Quotient.mk _ (cleanMate r up Q (E (.inr j)))=_
    rw [cleanEdgeCarrier_mate_fresh]
  · intro j
    change Quotient.mk _ (cleanMate r low P₀ (anchor j))=_
    rw [(clean_selected_anchor_mate r l b B P hP anchor ha j).1]
    rfl

noncomputable def cleanPendantRunLabelsEquiv (N : ℕ) :
    CleanRunLabels r α low P₀ N≃CleanRunLabels r α up Q N:=
  PendantComponent.carrierAllLabelsEquiv rel anchor (cleanStrandSetoid r α up Q) E
    (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows)
    (cleanStrandMate r α low P₀) (cleanStrandMate r α up Q)
    (cleanPendantStrandEquiv_mate r α l b B π P hP anchor ha hstop hrows)

@[simp] theorem cleanPendantRunLabelsEquiv_apply {N : ℕ} (A : CleanRunLabels r α low P₀ N)
    (z : CleanStrandClass r α up Q) :
    (cleanPendantRunLabelsEquiv r α l b B π P hP anchor ha hstop hrows N A).val z=A.val (C z):=rfl
end Components
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_extrema` -/

section

/-! Actual computed writer addresses. The fresh primary cell is the
true maximum original edge of its whole component, and the retained
selected cell is the true penultimate. No address is stored. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same openCleanOldEdge
  openCleanFreshEdge openCleanOldEdge_selected openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Extrema
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
variable (anchor : Fin 2→ CleanEdge r (setLength l b n)
    (rawPairingEquiv r l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge r (setLength l b n)
      (rawPairingEquiv r l b n P)),
    ¬(CleanGoodEnd r α (setLength l b n)
        (rawPairingEquiv r l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonRows r α (setLength l b n)
    (rawPairingEquiv r l b n P))
variable (i : Fin 2) (a : CleanEdge r (setLength l b n)
    (rawPairingEquiv r l b n P))
  (hprimary : anchor i=(cleanStrandLast r α (setLength l b n)
    (rawPairingEquiv r l b n P) a).val)
  (hside : B.side i=1)
include π hP ha hstop hrows hprimary hside

private theorem primary_old_succ_fresh :
    (E (.inl (anchor i))).val.2.val+1=(E (.inr i)).val.2.val:=by
  change (openCleanOldEdge l b B.layout (anchor i).val).2.val+1=
    (openCleanFreshEdge l b B.layout i).2.val
  rw [ha i,openCleanSelectedOriginalEdge,openCleanOldEdge_selected]
  exact B.selected_old_succ_eq_fresh i hside

private theorem old_primary_component_image_lt (d : CleanEdge r low P₀)
    (hd : (cleanStrandSetoid r α low P₀).r (anchor i) d) :
    (E (.inl d)).val.2.val<(E (.inr i)).val.2.val:=by
  have hc:=cleanStrand_related_copy r α low P₀ hd
  rw [ha i] at hc
  have hda : (cleanStrandSetoid r α low P₀).r a d:=
    (cleanStrandSetoid r α low P₀).trans
      (by rw [hprimary];exact (cleanStrandLast r α low P₀ a).property) hd
  have hp:=cleanStrand_position_le_last r α low P₀ a ⟨d,hda⟩
  rw [←hprimary,ha i] at hp
  rcases d with ⟨⟨c,d⟩,hdc⟩
  change b=c at hc
  subst c
  let d0 : Fin n:=⟨d.val,by simpa only [setLength_same] using d.isLt⟩
  change (openCleanOldEdge l b B.layout (⟨b,d⟩ : Edge low)).2.val<_
  have he : (⟨b,d⟩ : Edge low)=
      ⟨b,⟨d0.val,by simpa only [setLength_same] using d0.isLt⟩⟩:=rfl
  rw [he,openCleanOldEdge_selected]
  exact B.old_le_selected_lt_fresh i hside d0 hp

/-- The genuine upper last cell is exactly the fresh primary original
edge. This is the canonical writer address recovered by the reader. -/
theorem clean_pendant_actual_last :
    (cleanStrandLast r α up Q (E (.inl (anchor i)))).val=E (.inr i) := by
  have hnew : (cleanStrandSetoid r α up Q).r (E (.inl (anchor i))) (E (.inr i)):=
    Relation.EqvGen.rel _ _
      ((clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop i (anchor i)).mpr rfl).symm
  let z : CleanStrandComponent r α up Q (E (.inl (anchor i))):=⟨E (.inr i),hnew⟩
  have hmax (y : CleanStrandComponent r α up Q (E (.inl (anchor i)))) :
      y.val.val.2.val≤(E (.inr i)).val.2.val := by
    obtain ⟨x,hx⟩:=(E).surjective y.val
    have hr : (PendantComponent.upperSetoid (CleanStrandStep r α low P₀) anchor).r (.inl (anchor i)) x:=
      (clean_pendant_related_iff r α l b B π P hP anchor ha hstop hrows _ _).mp
        (by
          change Relation.EqvGen (CleanStrandStep r α up Q) (E (.inl (anchor i))) (E x)
          rw [hx]
          exact y.property)
    have hl:=PendantComponent.upper_le_collapse (CleanStrandStep r α low P₀) anchor hr
    change (cleanStrandSetoid r α low P₀).r (anchor i) (PendantComponent.collapse anchor x) at hl
    rw [←hx]
    cases x with
    | inl d=>exact (old_primary_component_image_lt r α l b B π P hP anchor ha hstop hrows i a hprimary hside d hl).le
    | inr j=>
      have hij:=clean_selected_anchor_classes_injective r α l b B P hP anchor ha i j hl
      rw [←hij]
  have hpos : cleanStrandPosition r up Q (cleanStrandLast r α up Q (E (.inl (anchor i)))).val=
      cleanStrandPosition r up Q z.val:=
    Nat.le_antisymm (hmax _) (cleanStrand_position_le_last r α up Q (E (.inl (anchor i))) z)
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α up Q (E (.inl (anchor i))) hpos)

theorem clean_pendant_primary_length_gt_one :
    1< cleanStrandLength r α up Q (E (.inl (anchor i))) := by
  rw [clean_pendant_selected_component_card r α l b B π P hP anchor ha hstop hrows i]
  have h:=cleanStrandLength_pos r α low P₀ (anchor i)
  omega

/-- The reader's computed upper penultimate is the original selected
cell. Together with the last-cell formula this recovers the actual
local insertion chart from the output component. -/
theorem clean_pendant_actual_penultimate :
    (cleanStrandPenultimate r α up Q (E (.inl (anchor i)))
      (clean_pendant_primary_length_gt_one r α l b B π P hP anchor ha hstop hrows i a hprimary hside)).val=
        E (.inl (anchor i)) := by
  let hlen : 1< cleanStrandLength r α up Q (E (.inl (anchor i))):=
    clean_pendant_primary_length_gt_one r α l b B π P hP anchor ha hstop hrows i a hprimary hside
  change (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val=E (.inl (anchor i))
  let z : CleanStrandComponent r α up Q (E (.inl (anchor i))):=
    ⟨E (.inl (anchor i)),(cleanStrandSetoid r α up Q).refl _⟩
  have hn:=(cleanStrandPenultimate_last_step r α up Q (E (.inl (anchor i))) hlen).2
  have hi:=(gramChronologicalNeighbor_spec up
    (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val
    (cleanStrandLast r α up Q (E (.inl (anchor i)))).val.val 1 hn).2
  rw [clean_pendant_actual_last r α l b B π P hP anchor ha hstop hrows i a hprimary hside] at hi
  have hi' : (E (.inr i)).val.2.val=
      (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val.2.val+1:=by
    simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hi
  have hnext:=primary_old_succ_fresh r α l b B π P hP anchor ha hstop hrows i a hprimary hside
  have hpos : cleanStrandPosition r up Q
      (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val=
        cleanStrandPosition r up Q z.val := by
    change (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val.2.val=
      (E (.inl (anchor i))).val.2.val
    omega
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α up Q (E (.inl (anchor i))) hpos)
end Extrema
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
