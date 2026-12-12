import graph.multi.walk.source_model
import graph.offdiag.schur.stationary.source
import graph.stationary.open_clean_row_fibers

/-!
# One walk

This module collects the following parts, each in its own section:

- `one_walk_chart`: The actual selected open-copy chart retains every original source factor and every unselected-copy Gram factor with its full degree.
- `one_walk_rows`: The selected open walk preserves all actual source attachments and all other open rows. Both generated-relation directions follow from the original mates, without a row-kernel or quotient supplied as 
-/

/-! ## `one_walk_chart` -/

section

/-! The actual selected open-copy chart retains every original source
factor and every unselected-copy Gram factor with its full degree. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F I : Type}

abbrev RetainedFactor (l : I→ℕ) (b : I):=MultiWalkSource.Factor F I (setLength l b 0)
noncomputable def retainedDegree (r : F→ℕ) (l : I→ℕ) (b : I) :
    RetainedFactor (F:=F) l b→ℕ:=MultiWalkSource.degree r (setLength l b 0)

noncomputable def factorForward (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n→
      MultiWalkSource.Factor F I (setLength l b n)
  | .inl (.inl f)=>.inl f
  | .inl (.inr ⟨j,(e,u)⟩)=>
      if hj : j=b then False.elim (by
        have he:=e.isLt
        simp [setLength,hj] at he)
      else .inr ⟨j,(⟨e.val,by simpa [setLength,hj] using e.isLt⟩,u)⟩
  | .inr (e,u)=>.inr ⟨b,(⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u)⟩

noncomputable def factorBackward (l : I→ℕ) (b : I) (n : ℕ) :
    MultiWalkSource.Factor F I (setLength l b n)→
      StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n
  | .inl f=>.inl (.inl f)
  | .inr ⟨j,(e,u)⟩=>
      if hj : j=b then .inr (⟨e.val,by simpa [setLength,hj] using e.isLt⟩,u)
      else .inl (.inr ⟨j,(⟨e.val,by simpa [setLength,hj] using e.isLt⟩,u)⟩)

theorem factorBackward_forward (l : I→ℕ) (b : I) (n : ℕ)
    (x : StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n) :
    factorBackward l b n (factorForward l b n x)=x:=by
  cases x with
  | inr x=>rcases x with ⟨e,u⟩;simp [factorForward,factorBackward]
  | inl x=>
    cases x with
    | inl f=>rfl
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa [setLength,hj] using e.isLt
        exact he.elim
      · simp only [factorForward,factorBackward,dite_eq_right hj]

theorem factorForward_backward (l : I→ℕ) (b : I) (n : ℕ)
    (x : MultiWalkSource.Factor F I (setLength l b n)) :
    factorForward l b n (factorBackward l b n x)=x:=by
  cases x with
  | inl f=>rfl
  | inr x=>
    rcases x with ⟨j,e,u⟩
    by_cases hj : j=b
    · subst j
      simp [factorBackward,factorForward]
    · simp only [factorBackward,factorForward,dite_eq_right hj]

noncomputable def factorEquiv (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n≃
      MultiWalkSource.Factor F I (setLength l b n) where
  toFun:=factorForward l b n
  invFun:=factorBackward l b n
  left_inv:=factorBackward_forward l b n
  right_inv:=factorForward_backward l b n

theorem factorEquiv_degree (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (x : StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n) :
    MultiWalkSource.degree r (setLength l b n) (factorEquiv l b n x)=
      StationaryGramSource.degree (retainedDegree r l b) n x:=by
  cases x with
  | inr x=>rcases x with ⟨e,u⟩;rfl
  | inl x=>
    cases x with
    | inl f=>rfl
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa [setLength,hj] using e.isLt
        exact he.elim
      · change MultiWalkSource.degree r _ (factorForward l b n (.inl (.inr ⟨j,(e,u)⟩)))=_
        rw [factorForward,dite_eq_right hj]
        rfl

noncomputable def slotEquiv (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)≃
      GlobalSlots (MultiWalkSource.degree r (setLength l b n)):=
  OriginalColorChart.slotEquiv _ _ (factorEquiv l b n) (factorEquiv_degree r l b n)

theorem slotEquiv_factor (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    (slotEquiv r l b n z).1=factorEquiv l b n z.1:=rfl

@[simp] theorem slotEquiv_source (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (f : F) (u : Fin (r f)) : slotEquiv r l b n ⟨.inl (.inl f),u⟩=⟨.inl f,u⟩:=rfl

noncomputable def rawPairingEquiv (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.RawPairing (retainedDegree r l b) n≃
      MultiWalkSource.RawPairing r (setLength l b n):=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv l b n) (factorEquiv_degree r l b n)

theorem rawPairingEquiv_mate (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    (rawPairingEquiv r l b n P).val (slotEquiv r l b n z)=slotEquiv r l b n (P.val z):=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv l b n) (factorEquiv_degree r l b n) P z
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `one_walk_rows` -/

section

/-! The selected open walk preserves all actual source attachments and
all other open rows. Both generated-relation directions follow from the
original mates, without a row-kernel or quotient supplied as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I : Type}

abbrev RetainedRow (l : I→ℕ) (b : I) := R ⊕ EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.OtherWalkRows l b

noncomputable def rowForward (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n→ MultiWalkSource.Row R I (setLength l b n)
  | .inl (.inl q)=>.inl q
  | .inl (.inr ⟨c,q⟩)=>.inr ⟨c.val,⟨q.val,by simpa only [setLength_other l b c.val n c.property] using q.isLt⟩⟩
  | .inr q=>.inr ⟨b,⟨q.val,by simpa only [setLength_same] using q.isLt⟩⟩

noncomputable def rowBackward (l : I→ℕ) (b : I) (n : ℕ) :
    MultiWalkSource.Row R I (setLength l b n)→ StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n
  | .inl q=>.inl (.inl q)
  | .inr ⟨c,q⟩=>if hc : c=b then .inr ⟨q.val,by simpa only [setLength,hc,ite_true] using q.isLt⟩
      else .inl (.inr ⟨⟨c,hc⟩,⟨q.val,by simpa only [setLength,hc,ite_false] using q.isLt⟩⟩)

 theorem rowBackward_forward (l : I→ℕ) (b : I) (n : ℕ)
    (q : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n) :
    rowBackward (R:=R) l b n (rowForward (R:=R) l b n q)=q:=by
  cases q with
  | inr q=>simp [rowForward,rowBackward]
  | inl q=>
    cases q with
    | inl q=>rfl
    | inr q=>
      rcases q with ⟨c,q⟩
      simp only [rowForward,rowBackward,dite_eq_right c.property]

 theorem rowForward_backward (l : I→ℕ) (b : I) (n : ℕ)
    (q : MultiWalkSource.Row R I (setLength l b n)) : rowForward (R:=R) l b n (rowBackward (R:=R) l b n q)=q:=by
  cases q with
  | inl q=>rfl
  | inr q=>
    rcases q with ⟨c,q⟩
    by_cases hc : c=b
    · subst c
      simp [rowBackward,rowForward]
    · simp only [rowBackward,dite_eq_right hc,rowForward]

noncomputable def rowEquiv (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n≃MultiWalkSource.Row R I (setLength l b n) where
  toFun:=rowForward (R:=R) l b n
  invFun:=rowBackward (R:=R) l b n
  left_inv:=rowBackward_forward (R:=R) l b n
  right_inv:=rowForward_backward (R:=R) l b n

noncomputable def retainedAttachment (α : F→ Attachment R I) (l : I→ℕ) (b : I) :
    RetainedFactor (F:=F) l b→ RetainedRow (R:=R) l b⊕Fin 2
  | .inl f=>match α f with
    | .inl v=>.inl (.inl v)
    | .inr (j,t)=>if hj : j=b then .inr t
        else .inl (.inr ⟨⟨j,hj⟩,if t=0 then 0 else Fin.last (l j)⟩)
  | .inr ⟨j,(e,u)⟩=>if hj : j=b then False.elim (by
      have he:=e.isLt
      simp [setLength,hj] at he)
      else .inl (.inr ⟨⟨j,hj⟩,⟨if u.val<2 then e.val else e.val+1,by
        have he : e.val< l j:=by simpa [setLength,hj] using e.isLt
        change (if u.val<2 then e.val else e.val+1)< l j+1
        split_ifs <;> omega⟩⟩)

theorem factorRow_chart (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
    (z : StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n) :
    rowEquiv (R:=R) l b n (StationaryGramSource.factorRow (retainedAttachment α l b) n z)=
      MultiWalkSource.factorRow α (setLength l b n) (factorEquiv l b n z):=by
  cases z with
  | inr z=>
    rcases z with ⟨e,u⟩
    simp only [StationaryGramSource.factorRow,rowEquiv,Equiv.coe_fn_mk,rowForward,
      factorEquiv,factorForward,MultiWalkSource.factorRow]
    split_ifs <;> rfl
  | inl z=>
    cases z with
    | inl f=>
      cases hα : α f with
      | inl v=>simp [StationaryGramSource.factorRow,retainedAttachment,hα,rowEquiv,rowForward,
          factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
      | inr x=>
        rcases x with ⟨j,t⟩
        by_cases hj : j=b
        · subst j
          simp [StationaryGramSource.factorRow,retainedAttachment,hα,StationaryGramSource.endpoint,
            rowEquiv,rowForward,factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
          split_ifs <;> apply Fin.ext <;> simp [setLength]
        · simp [StationaryGramSource.factorRow,retainedAttachment,hα,hj,rowEquiv,rowForward,
            factorEquiv,factorForward,MultiWalkSource.factorRow,attachRow]
          split_ifs <;> apply Fin.ext <;> simp [setLength,hj]
    | inr x=>
      rcases x with ⟨j,e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa [setLength,hj] using e.isLt
        exact he.elim
      · simp only [StationaryGramSource.factorRow,retainedAttachment,dite_eq_right hj,Sum.map_inl,id_eq]
        dsimp only [rowEquiv,factorEquiv]
        simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hj,rowForward,MultiWalkSource.factorRow]
        split_ifs <;> rfl

 theorem slotRow_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    rowEquiv (R:=R) l b n (StationaryGramSource.factorRow (retainedAttachment α l b) n z.1)=
      MultiWalkSource.factorRow α (setLength l b n) (slotEquiv r l b n z).1:=by
  rw [slotEquiv_factor,factorRow_chart]

section Chart
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)

 theorem rowSetoid_forward_le :
    StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P≤
      Setoid.comap (rowEquiv (R:=R) l b n)
        (MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have he:=MultiWalkSource.rowSetoid_mate r α (setLength l b n) (rawPairingEquiv r l b n P)
      (slotEquiv r l b n z)
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart] at he
    exact he

 theorem rowSetoid_backward_le :
    MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)≤
      Setoid.comap (rowEquiv (R:=R) l b n).symm
        (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv r l b n).surjective z
    change (StationaryGramSource.rowSetoid _ _ _ P).r
      ((rowEquiv (R:=R) l b n).symm (MultiWalkSource.factorRow α _
        ((rawPairingEquiv r l b n P).val (slotEquiv r l b n z)).1))
      ((rowEquiv (R:=R) l b n).symm (MultiWalkSource.factorRow α _ (slotEquiv r l b n z).1))
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.rowSetoid_mate _ _ _ P z

 theorem rowSetoid_chart_iff
    (x y : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n) :
    (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P).r x y↔
      (MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)).r
        (rowEquiv (R:=R) l b n x) (rowEquiv (R:=R) l b n y):=by
  constructor
  · intro h;exact rowSetoid_forward_le r α l b n P h
  · intro h
    have he:=rowSetoid_backward_le r α l b n P h
    change (StationaryGramSource.rowSetoid _ _ _ P).r
      ((rowEquiv (R:=R) l b n).symm (rowEquiv (R:=R) l b n x))
      ((rowEquiv (R:=R) l b n).symm (rowEquiv (R:=R) l b n y)) at he
    simpa only [Equiv.symm_apply_apply] using he

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P)≃
      Quotient (MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)):=
  Quotient.congr (rowEquiv (R:=R) l b n) (rowSetoid_chart_iff r α l b n P)
end Chart
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
