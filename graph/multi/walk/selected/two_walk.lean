import graph.multi.walk.source_model
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers

/-!
# Two walk

This module collects the following parts, each in its own section:

- `two_walk_chart`: A literal selected two-copy chart for an arbitrary original source. Every source factor and every Gram factor in an unselected copy remains retained with its original color. No circle or label kernel 
- `two_walk_rows`: Full original-row chart for the generic selected-two-copy model. Every original source attachment and every unselected walk position is retained. The generated relation is transported through all actu
-/

/-! ## `two_walk_chart` -/

section

/-! A literal selected two-copy chart for an arbitrary original source.
Every source factor and every Gram factor in an unselected copy remains
retained with its original color. No circle or label kernel is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other setLengths_restore)
variable {F I : Type}

abbrev RetainedFactor (l : I→ℕ) (b c : I):=MultiWalkSource.Factor F I (setLengths l b c 0 0)
noncomputable def retainedDegree (r : F→ℕ) (l : I→ℕ) (b c : I) :
    RetainedFactor (F:=F) l b c→ℕ:=MultiWalkSource.degree r (setLengths l b c 0 0)

noncomputable def factorForward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m→
      MultiWalkSource.Factor F I (setLengths l b c n m)
  | .inl (.inl f)=>.inl f
  | .inl (.inr ⟨j,(e,u)⟩)=>
      if hjb : j=b then False.elim (by
        have he:=e.isLt
        simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] at he)
      else if hjc : j=c then False.elim (by
        have he:=e.isLt
        simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] at he)
      else .inr ⟨j,(⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩
  | .inr (.inl e,u)=>.inr ⟨b,(⟨e.val,by simpa only [setLengths_left l b c hbc n m] using e.isLt⟩,u)⟩
  | .inr (.inr e,u)=>.inr ⟨c,(⟨e.val,by simpa only [setLengths_right l b c n m] using e.isLt⟩,u)⟩

noncomputable def factorBackward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    MultiWalkSource.Factor F I (setLengths l b c n m)→
      StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m
  | .inl f=>.inl (.inl f)
  | .inr ⟨j,(e,u)⟩=>
      if hjb : j=b then .inr (.inl ⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt⟩,u)
      else if hjc : j=c then .inr (.inr ⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt⟩,u)
      else .inl (.inr ⟨j,(⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩)

theorem factorBackward_forward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (x : StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m) :
    factorBackward l b c hbc n m (factorForward l b c hbc n m x)=x:=by
  cases x with
  | inr x=>rcases x with ⟨e,u⟩;cases e <;> simp [factorForward,factorBackward,Ne.symm hbc]
  | inl x=>
    cases x with
    | inl f=>rfl
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hjb : j=b
      · have he : False:=by
          simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt
        exact he.elim
      · by_cases hjc : j=c
        · have he : False:=by
            simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt
          exact he.elim
        · simp only [factorForward,factorBackward,dite_eq_right hjb,dite_eq_right hjc]

theorem factorForward_backward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (x : MultiWalkSource.Factor F I (setLengths l b c n m)) :
    factorForward l b c hbc n m (factorBackward l b c hbc n m x)=x:=by
  cases x with
  | inl f=>rfl
  | inr x=>
    rcases x with ⟨j,e,u⟩
    by_cases hjb : j=b
    · subst j
      simp [factorBackward,factorForward]
    · by_cases hjc : j=c
      · subst j
        simp [factorBackward,factorForward,Ne.symm hbc]
      · simp only [factorBackward,factorForward,dite_eq_right hjb,dite_eq_right hjc]

noncomputable def factorEquiv (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m≃
      MultiWalkSource.Factor F I (setLengths l b c n m) where
  toFun:=factorForward l b c hbc n m
  invFun:=factorBackward l b c hbc n m
  left_inv:=factorBackward_forward l b c hbc n m
  right_inv:=factorForward_backward l b c hbc n m

theorem factorEquiv_degree (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (x : StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m) :
    MultiWalkSource.degree r (setLengths l b c n m) (factorEquiv l b c hbc n m x)=
      StationaryTwoWalkSource.degree (retainedDegree r l b c) n m x:=by
  cases x with
  | inr x=>rcases x with ⟨e,u⟩;cases e <;> rfl
  | inl x=>
    cases x with
    | inl f=>rfl
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hjb : j=b
      · have he : False:=by
          simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt
        exact he.elim
      · by_cases hjc : j=c
        · have he : False:=by
            simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt
          exact he.elim
        · change MultiWalkSource.degree r _ (factorForward l b c hbc n m (.inl (.inr ⟨j,(e,u)⟩)))=_
          rw [factorForward,dite_eq_right hjb,dite_eq_right hjc]
          rfl

noncomputable def slotEquiv (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)≃
      GlobalSlots (MultiWalkSource.degree r (setLengths l b c n m)):=
  OriginalColorChart.slotEquiv _ _ (factorEquiv l b c hbc n m) (factorEquiv_degree r l b c hbc n m)

theorem slotEquiv_factor (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    (slotEquiv r l b c hbc n m z).1=factorEquiv l b c hbc n m z.1:=rfl

@[simp] theorem slotEquiv_source (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (f : F) (u : Fin (r f)) :
    slotEquiv r l b c hbc n m ⟨.inl (.inl f),u⟩=⟨.inl f,u⟩:=rfl

noncomputable def rawPairingEquiv (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m≃
      MultiWalkSource.RawPairing r (setLengths l b c n m):=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv l b c hbc n m) (factorEquiv_degree r l b c hbc n m)

theorem rawPairingEquiv_mate (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    (rawPairingEquiv r l b c hbc n m P).val (slotEquiv r l b c hbc n m z)=
      slotEquiv r l b c hbc n m (P.val z):=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv l b c hbc n m)
    (factorEquiv_degree r l b c hbc n m) P z
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `two_walk_rows` -/

section

/-! Full original-row chart for the generic selected-two-copy model.
Every original source attachment and every unselected walk position is
retained. The generated relation is transported through all actual mates,
with no row-kernel or quotient supplied as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {F R I : Type}

abbrev RetainedRow (l : I→ℕ) (b c : I) := R ⊕ EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk.OtherWalkRows l b c

noncomputable def rowForward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m→ MultiWalkSource.Row R I (setLengths l b c n m)
  | .inl (.inl v)=>.inl v
  | .inl (.inr ⟨j,v⟩)=>.inr ⟨j.val,⟨v.val,by
      simpa only [setLengths_other l b c j.val n m j.property.1 j.property.2] using v.isLt⟩⟩
  | .inr (.inl v)=>.inr ⟨b,⟨v.val,by simpa only [setLengths_left l b c hbc n m] using v.isLt⟩⟩
  | .inr (.inr v)=>.inr ⟨c,⟨v.val,by simpa only [setLengths_right] using v.isLt⟩⟩

noncomputable def rowBackward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    MultiWalkSource.Row R I (setLengths l b c n m)→ StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m
  | .inl v=>.inl (.inl v)
  | .inr ⟨j,v⟩=>if hjb : j=b then .inr (.inl ⟨v.val,by
      simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using v.isLt⟩)
      else if hjc : j=c then .inr (.inr ⟨v.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using v.isLt⟩)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,⟨v.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using v.isLt⟩⟩)

 theorem rowBackward_forward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m) :
    rowBackward (R:=R) l b c hbc n m (rowForward (R:=R) l b c hbc n m v)=v := by
  cases v with
  | inl v=>cases v with
    | inl v=>rfl
    | inr v=>
      rcases v with ⟨j,v⟩
      simp only [rowForward,rowBackward,dite_eq_right j.property.1,dite_eq_right j.property.2]
  | inr v=>cases v <;> simp [rowForward,rowBackward,Ne.symm hbc]

 theorem rowForward_backward (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (v : MultiWalkSource.Row R I (setLengths l b c n m)) : rowForward (R:=R) l b c hbc n m (rowBackward (R:=R) l b c hbc n m v)=v := by
  cases v with
  | inl v=>rfl
  | inr v=>
    rcases v with ⟨j,v⟩
    by_cases hjb : j=b
    · subst j;simp [rowForward,rowBackward]
    · by_cases hjc : j=c
      · subst j;simp [rowForward,rowBackward,Ne.symm hbc]
      · simp only [rowBackward,dite_eq_right hjb,dite_eq_right hjc,rowForward]

noncomputable def rowEquiv (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m≃MultiWalkSource.Row R I (setLengths l b c n m) where
  toFun:=rowForward (R:=R) l b c hbc n m
  invFun:=rowBackward (R:=R) l b c hbc n m
  left_inv:=rowBackward_forward (R:=R) l b c hbc n m
  right_inv:=rowForward_backward (R:=R) l b c hbc n m

noncomputable def retainedAttachment (α : F→ Attachment R I) (l : I→ℕ) (b c : I) :
    RetainedFactor (F:=F) l b c→ RetainedRow (R:=R) l b c⊕(Fin 2×Fin 2)
  | .inl f=>match α f with
    | .inl v=>.inl (.inl v)
    | .inr (j,t)=>if hjb : j=b then .inr (0,t)
        else if hjc : j=c then .inr (1,t)
        else .inl (.inr ⟨⟨j,hjb,hjc⟩,if t=0 then 0 else Fin.last (l j)⟩)
  | .inr ⟨j,(e,u)⟩=>if hjb : j=b then False.elim (by
      have he:=e.isLt
      simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb] at he)
      else if hjc : j=c then False.elim (by
        have he:=e.isLt
        simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] at he)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,⟨if u.val<2 then e.val else e.val+1,by
        have he : e.val< l j:=by
          simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using e.isLt
        change (if u.val<2 then e.val else e.val+1)< l j+1
        split_ifs <;> omega⟩⟩)

 theorem factorRow_chart (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : StationaryTwoWalkSource.Factor (RetainedFactor (F:=F) l b c) n m) :
    rowEquiv (R:=R) l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z)=
      MultiWalkSource.factorRow α (setLengths l b c n m) (factorEquiv l b c hbc n m z):=by
  cases z with
  | inr z=>
    rcases z with ⟨ed,u⟩
    cases ed <;>
      simp only [StationaryTwoWalkSource.factorRow,rowEquiv,Equiv.coe_fn_mk,rowForward,
        factorEquiv,factorForward,MultiWalkSource.factorRow]
    all_goals split_ifs <;> rfl
  | inl z=>
    cases z with
    | inl f=>
      cases hα : α f with
      | inl v=>simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hα,rowEquiv,rowForward,
          factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
      | inr x=>
        rcases x with ⟨j,t⟩
        by_cases hjb : j=b
        · subst j
          simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hα,StationaryTwoWalkSource.walkEndpoint,
            rowEquiv,rowForward,factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
          split_ifs <;> apply Fin.ext <;>
            simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hbc]
        · by_cases hjc : j=c
          · subst j
            simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hα,StationaryTwoWalkSource.walkEndpoint,
              rowEquiv,rowForward,factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow,Ne.symm hbc]
            split_ifs <;> apply Fin.ext <;>
              simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength]
          · simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hα,hjb,hjc,rowEquiv,rowForward,
              factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
            split_ifs <;> apply Fin.ext <;>
              simp [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc]
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hjb : j=b
      · have he : False:=by
          simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt
        exact he.elim
      · by_cases hjc : j=c
        · have he : False:=by
            simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt
          exact he.elim
        · simp only [StationaryTwoWalkSource.factorRow,retainedAttachment,dite_eq_right hjb,dite_eq_right hjc,
            Sum.map_inl,id_eq]
          dsimp only [rowEquiv,factorEquiv]
          simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hjb,dite_eq_right hjc,rowForward,MultiWalkSource.factorRow]
          split_ifs <;> rfl

 theorem slotRow_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    rowEquiv (R:=R) l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z.1)=
      MultiWalkSource.factorRow α (setLengths l b c n m) (slotEquiv r l b c hbc n m z).1:=by
  rw [slotEquiv_factor,factorRow_chart]

section Chart
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)

 theorem rowSetoid_forward_le :
    StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P≤
      Setoid.comap (rowEquiv (R:=R) l b c hbc n m)
        (MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have he:=MultiWalkSource.rowSetoid_mate r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)
      (slotEquiv r l b c hbc n m z)
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart] at he
    exact he

 theorem rowSetoid_backward_le :
    MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)≤
      Setoid.comap (rowEquiv (R:=R) l b c hbc n m).symm
        (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv r l b c hbc n m).surjective z
    change (StationaryTwoWalkSource.rowSetoid _ _ _ _ P).r
      ((rowEquiv (R:=R) l b c hbc n m).symm (MultiWalkSource.factorRow α _
        ((rawPairingEquiv r l b c hbc n m P).val (slotEquiv r l b c hbc n m z)).1))
      ((rowEquiv (R:=R) l b c hbc n m).symm (MultiWalkSource.factorRow α _ (slotEquiv r l b c hbc n m z).1))
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.rowSetoid_mate _ _ _ _ P z

 theorem rowSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m) :
    (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P).r x y↔
      (MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)).r
        (rowEquiv (R:=R) l b c hbc n m x) (rowEquiv (R:=R) l b c hbc n m y):=by
  constructor
  · intro h;exact rowSetoid_forward_le r α l b c hbc n m P h
  · intro h
    have he:=rowSetoid_backward_le r α l b c hbc n m P h
    change (StationaryTwoWalkSource.rowSetoid _ _ _ _ P).r
      ((rowEquiv (R:=R) l b c hbc n m).symm (rowEquiv (R:=R) l b c hbc n m x))
      ((rowEquiv (R:=R) l b c hbc n m).symm (rowEquiv (R:=R) l b c hbc n m y)) at he
    simpa only [Equiv.symm_apply_apply] using he

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c) (retainedAttachment α l b c) n m P)≃
      Quotient (MultiWalkSource.rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)):=
  Quotient.congr (rowEquiv (R:=R) l b c hbc n m) (rowSetoid_chart_iff r α l b c hbc n m P)
end Chart
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
