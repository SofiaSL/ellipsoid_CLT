import graph.finite.open.layout_length_cast
import graph.offdiag.gram.core.path_sample_relations

/-!
# Adjacent boundary

This module collects the following parts, each in its own section:

- `clean_boundary_rows`: Literal open-row chart for a chronologically sorted pair of genuine old edge endpoints. No generated relation or sample equivalence is supplied.
- `clean_sorted_endpoints`: Canonical chronological ordering of two actual old endpoint addresses. Sorting adds no independent bit to a same-copy unit: its permutation is computed from the original endpoint keys.
- `clean_sorted_reindex`: Sorting an actual ordered boundary after a two-port reindex recovers both its original boundary and the inverse reindex. No orientation is added.
- `clean_terminal_addresses`: Exact chronological addresses of a sorted same-copy clean insertion. The primary fresh cell follows its retained selected cell when the chosen endpoint is its right endpoint. This holds for either sor
- `adjacent_boundary`: The actual retained neighbors determine the sorted OPEN boundary. Its order and insertion gaps are consequences of literal original edge adjacency, including coincident gaps and terminal positions.
-/

/-! ## `clean_boundary_rows` -/

section

/-! Literal open-row chart for a chronologically sorted pair of genuine
old edge endpoints. No generated relation or sample equivalence is supplied. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
namespace Boundary
variable {n : ℕ}

theorem endpointKey_eq {n : ℕ} (a : Fin n×Fin 2) :
    endpointKey a=2*a.1.val+1+a.2.val := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> simp [endpointKey,endpointIndex,sideCode]
  omega

theorem edge_ordered (B : Boundary n) : (B.endpoint 0).1≤(B.endpoint 1).1 := by
  have h:=B.ordered
  rw [endpointKey_eq,endpointKey_eq] at h
  have h0:=(B.endpoint 0).2.isLt
  have h1:=(B.endpoint 1).2.isLt
  change (B.endpoint 0).1.val≤(B.endpoint 1).1.val
  omega

def rowLayout (B : Boundary n) : FiniteDoubleGap.Layout (n+1) where
  leftGap:=(B.endpoint 0).1.succ
  rightGap:=(B.endpoint 1).1.succ
  ordered:=by
    have h:=B.edge_ordered
    change (B.endpoint 0).1.val+1≤(B.endpoint 1).1.val+1
    omega

def oldPosition (B : Boundary n) (i : Fin (n+1)) : Fin (n+3) := FiniteDoubleGap.old B.rowLayout i

def fresh (B : Boundary n) (j : Fin 2) : Fin (n+3) :=
  FiniteDoubleGap.edge B.rowLayout (.inr j)

noncomputable def rowEquiv (B : Boundary n) : Fin (n+1)⊕Fin 2≃Fin (n+3) :=
  FiniteDoubleGap.edgeEquiv B.rowLayout

@[simp] theorem rowEquiv_old (B : Boundary n) (i : Fin (n+1)) :
    B.rowEquiv (.inl i)=B.oldPosition i := rfl
@[simp] theorem rowEquiv_fresh (B : Boundary n) (j : Fin 2) :
    B.rowEquiv (.inr j)=B.fresh j := rfl

theorem section_injective (B : Boundary n) : Function.Injective B.oldPosition :=
  (FiniteDoubleGap.old_strictMono B.rowLayout).injective

theorem section_ne_fresh (B : Boundary n) (i : Fin (n+1)) (j : Fin 2) :
    B.oldPosition i≠B.fresh j := by
  intro h
  have hh:=B.rowEquiv.injective
    (show B.rowEquiv (.inl i)=B.rowEquiv (.inr j) from h)
  cases hh

theorem fresh_injective (B : Boundary n) : Function.Injective B.fresh := by
  intro i j h
  exact Sum.inr.inj (B.rowEquiv.injective
    (show B.rowEquiv (.inr i)=B.rowEquiv (.inr j) from h))

@[simp] theorem fresh_zero_val (B : Boundary n) : (B.fresh 0).val=(B.endpoint 0).1.val+1 := rfl
@[simp] theorem fresh_one_val (B : Boundary n) : (B.fresh 1).val=(B.endpoint 1).1.val+2 := rfl

@[simp] theorem section_zero (B : Boundary n) : B.oldPosition 0=0 := by
  apply Fin.ext
  change FiniteDoubleGap.oldValue B.rowLayout 0=0
  simp [FiniteDoubleGap.oldValue,rowLayout]

@[simp] theorem section_last (B : Boundary n) : B.oldPosition (Fin.last n)=Fin.last (n+2) := by
  apply Fin.ext
  have h0:=(B.endpoint 0).1.isLt
  have h1:=(B.endpoint 1).1.isLt
  change FiniteDoubleGap.oldValue B.rowLayout n=n+2
  change (if n<(B.endpoint 0).1.val+1 then n else
    if n<(B.endpoint 1).1.val+1 then n+1 else n+2)=n+2
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem fresh_ne_zero (B : Boundary n) (j : Fin 2) : B.fresh j≠0 := by
  rw [←B.section_zero]
  exact (B.section_ne_fresh 0 j).symm

theorem fresh_ne_last (B : Boundary n) (j : Fin 2) : B.fresh j≠Fin.last (n+2) := by
  rw [←B.section_last]
  exact (B.section_ne_fresh (Fin.last n) j).symm

@[simp] theorem endpointIndex_val {k : ℕ} (a : Fin k×Fin 2) :
    (endpointIndex a).val=a.1.val+a.2.val := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> rfl

@[simp] theorem oldPosition_val (B : Boundary n) (i : Fin (n+1)) :
    (B.oldPosition i).val=FiniteDoubleGap.oldValue B.rowLayout i.val := rfl

@[simp] theorem sidePerm_val (s t : Fin 2) :
    (CompressedLiftGram.gramCorePathSidePerm s t).val=
      if t=0 then s.val else 1-s.val := by
  fin_cases s <;> fin_cases t <;> simp [CompressedLiftGram.gramCorePathSidePerm]

/-- Both selected old endpoint port-pairs move to the two genuinely fresh
interior physical rows, including an endpoint adjacent to either terminal. -/
theorem old_endpoint_selected (B : Boundary n) (j : Fin 2) :
    endpointIndex (old B.layout (B.endpoint j).1,(B.endpoint j).2)=B.fresh j := by
  have ho:=B.ordered
  rw [endpointKey_eq,endpointKey_eq] at ho
  have he:=B.edge_ordered
  have h0:=(B.endpoint 0).1.isLt
  have h1:=(B.endpoint 1).1.isLt
  have hs0 : (B.endpoint 0).2=0 ↔ (B.endpoint 0).2.val=0 := Fin.ext_iff
  have hs1 : (B.endpoint 1).2=0 ↔ (B.endpoint 1).2.val=0 := Fin.ext_iff
  have hss0:=(B.endpoint 0).2.isLt
  have hss1:=(B.endpoint 1).2.isLt
  fin_cases j
  · change endpointIndex (old B.layout (B.endpoint 0).1,(B.endpoint 0).2)=B.fresh 0
    apply Fin.ext
    rw [endpointIndex_val,old_val,fresh_zero_val]
    simp only [oldValue,layout,endpointIndex_val]
    change (if (B.endpoint 0).1.val<(B.endpoint 0).1.val+(B.endpoint 0).2.val then (B.endpoint 0).1.val
      else if (B.endpoint 0).1.val<(B.endpoint 1).1.val+(B.endpoint 1).2.val
        then (B.endpoint 0).1.val+1 else (B.endpoint 0).1.val+2)+(B.endpoint 0).2.val=
          (B.endpoint 0).1.val+1
    split_ifs <;> omega
  · change endpointIndex (old B.layout (B.endpoint 1).1,(B.endpoint 1).2)=B.fresh 1
    apply Fin.ext
    rw [endpointIndex_val,old_val,fresh_one_val]
    simp only [oldValue,layout,endpointIndex_val]
    change (if (B.endpoint 1).1.val<(B.endpoint 0).1.val+(B.endpoint 0).2.val then (B.endpoint 1).1.val
      else if (B.endpoint 1).1.val<(B.endpoint 1).1.val+(B.endpoint 1).2.val
        then (B.endpoint 1).1.val+1 else (B.endpoint 1).1.val+2)+(B.endpoint 1).2.val=
          (B.endpoint 1).1.val+2
    split_ifs <;> omega

/-- An unselected original endpoint retains the actual old physical-row
oldPosition. The two selected endpoints are excluded by literal addresses. -/
theorem old_endpoint_unselected (B : Boundary n) (a : Fin n×Fin 2)
    (ha : ∀j,a≠B.endpoint j) :
    endpointIndex (old B.layout a.1,a.2)=B.oldPosition (endpointIndex a) := by
  have ho:=B.ordered
  rw [endpointKey_eq,endpointKey_eq] at ho
  have he : (B.endpoint 0).1.val≤(B.endpoint 1).1.val := B.edge_ordered
  have hne0 : a.1.val≠(B.endpoint 0).1.val ∨ a.2≠(B.endpoint 0).2 := by
    by_contra h
    push Not at h
    exact ha 0 (Prod.ext (Fin.ext h.1) h.2)
  have hne1 : a.1.val≠(B.endpoint 1).1.val ∨ a.2≠(B.endpoint 1).2 := by
    by_contra h
    push Not at h
    exact ha 1 (Prod.ext (Fin.ext h.1) h.2)
  have hs:=a.2.isLt
  have hs0:=(B.endpoint 0).2.isLt
  have hs1:=(B.endpoint 1).2.isLt
  apply Fin.ext
  have hne0' : a.1.val≠(B.endpoint 0).1.val ∨ a.2.val≠(B.endpoint 0).2.val :=
    hne0.imp id (fun h hh=>h (Fin.ext hh))
  have hne1' : a.1.val≠(B.endpoint 1).1.val ∨ a.2.val≠(B.endpoint 1).2.val :=
    hne1.imp id (fun h hh=>h (Fin.ext hh))
  have ha0 : a.2=0 ↔ a.2.val=0 := Fin.ext_iff
  have h00 : (B.endpoint 0).2=0 ↔ (B.endpoint 0).2.val=0 := Fin.ext_iff
  have h10 : (B.endpoint 1).2=0 ↔ (B.endpoint 1).2.val=0 := Fin.ext_iff
  rw [endpointIndex_val,old_val,oldPosition_val,endpointIndex_val]
  simp only [oldValue,layout,endpointIndex_val,FiniteDoubleGap.oldValue,rowLayout,Fin.val_succ]
  change (if a.1.val<(B.endpoint 0).1.val+(B.endpoint 0).2.val then a.1.val
    else if a.1.val<(B.endpoint 1).1.val+(B.endpoint 1).2.val then a.1.val+1 else a.1.val+2)+a.2.val=
      (if a.1.val+a.2.val<(B.endpoint 0).1.val+1 then a.1.val+a.2.val
      else if a.1.val+a.2.val<(B.endpoint 1).1.val+1 then a.1.val+a.2.val+1 else a.1.val+a.2.val+2)
  split_ifs <;> omega

/-- State zero is the retained old sample; state one is the fresh
interior sample. The same convention holds at both actual new edges. -/
theorem new_endpoint_state (B : Boundary n) (j t : Fin 2) :
    endpointIndex (edgeEquiv B.layout (.inr j),
      CompressedLiftGram.gramCorePathSidePerm (B.side j) t)=
      if t=0 then B.oldPosition (endpointIndex (B.endpoint j)) else B.fresh j := by
  have ho:=B.ordered
  rw [endpointKey_eq,endpointKey_eq] at ho
  have he : (B.endpoint 0).1.val≤(B.endpoint 1).1.val := B.edge_ordered
  have hs0:=(B.endpoint 0).2.isLt
  have hs1:=(B.endpoint 1).2.isLt
  have h00 : (B.endpoint 0).2=0 ↔ (B.endpoint 0).2.val=0 := Fin.ext_iff
  have h10 : (B.endpoint 1).2=0 ↔ (B.endpoint 1).2.val=0 := Fin.ext_iff
  fin_cases j <;> fin_cases t
  · change endpointIndex (left B.layout,CompressedLiftGram.gramCorePathSidePerm (B.side 0) 0)=
      B.oldPosition (endpointIndex (B.endpoint 0))
    rw [CompressedLiftGram.gramCorePathSidePerm_zero]
    apply Fin.ext
    rw [endpointIndex_val,left_val,oldPosition_val,endpointIndex_val]
    simp only [layout,endpointIndex_val,side,FiniteDoubleGap.oldValue,rowLayout,Fin.val_succ]
    change (B.endpoint 0).1.val+(B.endpoint 0).2.val+(B.endpoint 0).2.val=
      (if (B.endpoint 0).1.val+(B.endpoint 0).2.val<(B.endpoint 0).1.val+1
        then (B.endpoint 0).1.val+(B.endpoint 0).2.val
      else if (B.endpoint 0).1.val+(B.endpoint 0).2.val<(B.endpoint 1).1.val+1
        then (B.endpoint 0).1.val+(B.endpoint 0).2.val+1 else (B.endpoint 0).1.val+(B.endpoint 0).2.val+2)
    split_ifs <;> omega
  · change endpointIndex (left B.layout,CompressedLiftGram.gramCorePathSidePerm (B.side 0) 1)=B.fresh 0
    apply Fin.ext
    rw [endpointIndex_val,left_val,sidePerm_val,ite_eq_right (by decide : (1 : Fin 2)≠0),fresh_zero_val]
    simp only [layout,endpointIndex_val,side]
    change (B.endpoint 0).1.val+(B.endpoint 0).2.val+(1-(B.endpoint 0).2.val)=(B.endpoint 0).1.val+1
    omega
  · change endpointIndex (right B.layout,CompressedLiftGram.gramCorePathSidePerm (B.side 1) 0)=
      B.oldPosition (endpointIndex (B.endpoint 1))
    rw [CompressedLiftGram.gramCorePathSidePerm_zero]
    apply Fin.ext
    rw [endpointIndex_val,right_val,oldPosition_val,endpointIndex_val]
    simp only [layout,endpointIndex_val,side,FiniteDoubleGap.oldValue,rowLayout,Fin.val_succ]
    change (B.endpoint 1).1.val+(B.endpoint 1).2.val+1+(B.endpoint 1).2.val=
      (if (B.endpoint 1).1.val+(B.endpoint 1).2.val<(B.endpoint 0).1.val+1
        then (B.endpoint 1).1.val+(B.endpoint 1).2.val
      else if (B.endpoint 1).1.val+(B.endpoint 1).2.val<(B.endpoint 1).1.val+1
        then (B.endpoint 1).1.val+(B.endpoint 1).2.val+1 else (B.endpoint 1).1.val+(B.endpoint 1).2.val+2)
    split_ifs <;> omega
  · change endpointIndex (right B.layout,CompressedLiftGram.gramCorePathSidePerm (B.side 1) 1)=B.fresh 1
    apply Fin.ext
    rw [endpointIndex_val,right_val,sidePerm_val,ite_eq_right (by decide : (1 : Fin 2)≠0),fresh_one_val]
    simp only [layout,endpointIndex_val,side]
    change (B.endpoint 1).1.val+(B.endpoint 1).2.val+1+(1-(B.endpoint 1).2.val)=(B.endpoint 1).1.val+2
    omega

end Boundary
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `clean_sorted_endpoints` -/

section

/-! Canonical chronological ordering of two actual old endpoint
addresses. Sorting adds no independent bit to a same-copy unit: its
permutation is computed from the original endpoint keys. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n : ℕ}

theorem endpointKey_injective : Function.Injective (endpointKey (n:=n)):=by
  intro a b h
  have ha:=a.2.isLt
  have hb:=b.2.isLt
  rw [Boundary.endpointKey_eq,Boundary.endpointKey_eq] at h
  have he : a.1.val=b.1.val:=by omega
  have hs : a.2.val=b.2.val:=by omega
  exact Prod.ext (Fin.ext he) (Fin.ext hs)

noncomputable def endpointSortOrder (E : Fin 2↪(Fin n×Fin 2)) : Equiv.Perm (Fin 2):=
  if endpointKey (E 0)< endpointKey (E 1) then Equiv.refl _ else Equiv.swap 0 1

noncomputable def sortedBoundary (E : Fin 2↪(Fin n×Fin 2)) : Boundary n where
  endpoint:=(endpointSortOrder E).toEmbedding.trans E
  ordered:=by
    have hne : endpointKey (E 0)≠endpointKey (E 1):=by
      intro h
      exact (show (0 : Fin 2)≠1 by decide) (E.injective (endpointKey_injective h))
    by_cases h : endpointKey (E 0)< endpointKey (E 1)
    · simpa only [endpointSortOrder,ite_eq_left h,Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply,Equiv.refl_apply] using h
    · have hh : endpointKey (E 1)< endpointKey (E 0):=by omega
      simpa only [endpointSortOrder,ite_eq_right h,Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using hh

theorem endpointSortOrder_involutive (E : Fin 2↪(Fin n×Fin 2)) :
    Function.Involutive (endpointSortOrder E):=by
  unfold endpointSortOrder
  split_ifs
  · intro j;rfl
  · exact Equiv.swap_apply_self 0 1

@[simp] theorem sortedBoundary_endpoint (E : Fin 2↪(Fin n×Fin 2)) (j : Fin 2) :
    (sortedBoundary E).endpoint j=E (endpointSortOrder E j):=rfl

theorem sortedBoundary_recovers_endpoint (E : Fin 2↪(Fin n×Fin 2)) (j : Fin 2) :
    (sortedBoundary E).endpoint (endpointSortOrder E j)=E j:=by
  rw [sortedBoundary_endpoint,endpointSortOrder_involutive E j]

theorem sortedBoundary_distinct_gaps (E : Fin 2↪(Fin n×Fin 2))
    (hrow : endpointIndex (E 0)≠endpointIndex (E 1)) :
    (sortedBoundary E).layout.leftGap≠(sortedBoundary E).layout.rightGap:=by
  change endpointIndex (E (endpointSortOrder E 0))≠endpointIndex (E (endpointSortOrder E 1))
  unfold endpointSortOrder
  split_ifs with h
  · exact hrow
  · simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using hrow.symm
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `clean_sorted_reindex` -/

section

/-! Sorting an actual ordered boundary after a two-port reindex recovers
both its original boundary and the inverse reindex. No orientation is added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n : ℕ}

private theorem perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ=Equiv.refl _ ∨σ=Equiv.swap 0 1:=by
  have hne : σ 0≠σ 1:=fun h=>(by decide : (0 : Fin 2)≠1) (σ.injective h)
  have hc : (σ 0=0 ∧σ 1=1) ∨(σ 0=1 ∧σ 1=0):=by
    generalize h0 : σ 0=a at *
    generalize h1 : σ 1=b at *
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩
  · left
    apply Equiv.ext
    intro j
    fin_cases j
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro j
    fin_cases j
    · change σ (0 : Fin 2)=(Equiv.swap (0 : Fin 2) 1) 0
      simpa only [Equiv.swap_apply_left] using h0
    · change σ (1 : Fin 2)=(Equiv.swap (0 : Fin 2) 1) 1
      simpa only [Equiv.swap_apply_right] using h1

/-- The sort permutation removes exactly the original two-port reindex. -/
theorem endpointSortOrder_reindex (B : Boundary n) (σ : Equiv.Perm (Fin 2)) :
    endpointSortOrder (σ.toEmbedding.trans B.endpoint)=σ.symm:=by
  rcases perm_fin_two_cases σ with rfl|rfl
  · change (if endpointKey (B.endpoint 0)< endpointKey (B.endpoint 1)
      then Equiv.refl _ else Equiv.swap 0 1)=Equiv.refl _
    rw [ite_eq_left B.ordered]
  · have h : ¬endpointKey (B.endpoint 1)< endpointKey (B.endpoint 0):=by
      have ho:=B.ordered
      omega
    change (if endpointKey (B.endpoint 1)< endpointKey (B.endpoint 0)
      then Equiv.refl _ else Equiv.swap 0 1)=(Equiv.swap 0 1).symm
    rw [ite_eq_right h]
    rfl

private theorem boundary_ext {A B : Boundary n} (h : A.endpoint=B.endpoint) : A=B:=by
  cases A
  cases B
  cases h
  rfl

/-- The full actual ordered boundary is recovered after any port reindex. -/
theorem sortedBoundary_reindex (B : Boundary n) (σ : Equiv.Perm (Fin 2)) :
    sortedBoundary (σ.toEmbedding.trans B.endpoint)=B:=by
  apply boundary_ext
  apply Function.Embedding.ext
  intro j
  rw [sortedBoundary_endpoint,endpointSortOrder_reindex]
  change B.endpoint (σ (σ.symm j))=B.endpoint j
  rw [Equiv.apply_symm_apply]

end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `clean_terminal_addresses` -/

section

/-! Exact chronological addresses of a sorted same-copy clean insertion.
The primary fresh cell follows its retained selected cell when the chosen
endpoint is its right endpoint. This holds for either sorted label. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
namespace Boundary
variable {n : ℕ}

theorem selected_old_succ_eq_fresh (B : Boundary n) (j : Fin 2) (hs : B.side j=1) :
    (old B.layout (B.endpoint j).1).val+1=(edgeEquiv B.layout (.inr j)).val:=by
  have ho:=congrArg (fun z : Fin (n+3)=>z.val) (B.old_endpoint_selected j)
  have hn:=congrArg (fun z : Fin (n+3)=>z.val) (B.new_endpoint_state j 1)
  have hv : (B.endpoint j).2.val=1:=by
    change (B.side j).val=1
    exact congrArg (fun z : Fin 2=>z.val) hs
  simp only [endpointIndex_val,hv] at ho
  simp only [ite_false,endpointIndex_val,
    CompressedLiftGram.gramCorePathSidePerm_one,hs,show (1 : Fin 2)≠0 by decide,
    ite_false] at hn
  change (edgeEquiv B.layout (.inr j)).val+0=(B.fresh j).val at hn
  omega

theorem old_le_selected_lt_fresh (B : Boundary n) (j : Fin 2) (hs : B.side j=1)
    (e : Fin n) (he : e≤(B.endpoint j).1) :
    (old B.layout e).val<(edgeEquiv B.layout (.inr j)).val:=by
  have hle : (old B.layout e).val≤(old B.layout (B.endpoint j).1).val:=
    (old_strictMono B.layout).monotone he
  have hnext:=B.selected_old_succ_eq_fresh j hs
  omega
end Boundary
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `adjacent_boundary` -/

section

/-! The actual retained neighbors determine the sorted OPEN boundary.
Its order and insertion gaps are consequences of literal original edge
adjacency, including coincident gaps and terminal positions. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n : ℕ}

theorem endpointIndex_eq_of_adjacent_old_fresh (L : Layout n) (j : Fin 2) (e : Fin n) (t : Fin 2)
    (h : if t=0 then (edgeEquiv L (.inr j)).val+1=(old L e).val
      else (edgeEquiv L (.inr j)).val=(old L e).val+1) :
    endpointIndex (e,t)=if j=0 then L.leftGap else L.rightGap:=by
  have hL : L.leftGap.val≤ L.rightGap.val:=L.ordered
  apply Fin.ext
  by_cases hj : j=0
  · rw [hj,edgeEquiv_left] at h
    rw [ite_eq_left hj]
    by_cases ht : t=0
    · simp only [endpointIndex,ite_eq_left ht,Fin.val_castSucc]
      rw [ite_eq_left ht,left_val,old_val] at h
      unfold oldValue at h
      split_ifs at h <;> omega
    · simp only [endpointIndex,ite_eq_right ht,Fin.val_succ]
      rw [ite_eq_right ht,left_val,old_val] at h
      unfold oldValue at h
      split_ifs at h <;> omega
  · have hj1 : j=1:=by
      apply Fin.ext
      have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hb:=j.isLt
      change j.val=1
      omega
    rw [hj1,edgeEquiv_right] at h
    rw [ite_eq_right hj]
    by_cases ht : t=0
    · simp only [endpointIndex,ite_eq_left ht,Fin.val_castSucc]
      rw [ite_eq_left ht,right_val,old_val] at h
      unfold oldValue at h
      split_ifs at h <;> omega
    · simp only [endpointIndex,ite_eq_right ht,Fin.val_succ]
      rw [ite_eq_right ht,right_val,old_val] at h
      unfold oldValue at h
      split_ifs at h <;> omega

namespace Boundary

def AdjacentEndpoints (L : Layout n) (E : Fin 2↪(Fin n×Fin 2)) : Prop:=
  ∀j : Fin 2,if (E j).2=0 then (edgeEquiv L (.inr j)).val+1=(old L (E j).1).val
    else (edgeEquiv L (.inr j)).val=(old L (E j).1).val+1

theorem adjacentEndpoints_ordered (L : Layout n) (E : Fin 2↪(Fin n×Fin 2))
    (h : AdjacentEndpoints L E) : endpointKey (E 0)< endpointKey (E 1):=by
  have h0:=endpointIndex_eq_of_adjacent_old_fresh L 0 (E 0).1 (E 0).2 (h 0)
  have h1:=endpointIndex_eq_of_adjacent_old_fresh L 1 (E 1).1 (E 1).2 (h 1)
  simp only [ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at h0 h1
  have hL : L.leftGap.val≤ L.rightGap.val:=L.ordered
  have hs0:=sideCode_le_one (E 0).2
  have hs1:=sideCode_le_one (E 1).2
  unfold endpointKey
  rw [h0,h1]
  by_cases he : L.leftGap.val=L.rightGap.val
  · have hs0' : (E 0).2≠0:=by
      intro ht
      have ha:=h 0
      rw [ite_eq_left ht,edgeEquiv_left,left_val,old_val] at ha
      unfold oldValue at ha
      split_ifs at ha <;> omega
    have hs0eq : (E 0).2=1:=by
      apply Fin.ext
      have hn : (E 0).2.val≠0:=fun hv=>hs0' (Fin.ext hv)
      have hb:=(E 0).2.isLt
      change (E 0).2.val=1
      omega
    have hs1eq : (E 1).2=0:=by
      by_contra ht
      have ha:=h 1
      rw [ite_eq_right ht,edgeEquiv_right,right_val,old_val] at ha
      unfold oldValue at ha
      split_ifs at ha <;> omega
    rw [hs0eq,hs1eq]
    simp only [sideCode,ite_true,show (0 : Fin 2)≠1 by decide,ite_false]
    omega
  · have hlt : L.leftGap.val< L.rightGap.val:=by omega
    omega

noncomputable def ofAdjacent (L : Layout n) (E : Fin 2↪(Fin n×Fin 2))
    (h : AdjacentEndpoints L E) : Boundary n where
  endpoint:=E
  ordered:=adjacentEndpoints_ordered L E h

@[simp] theorem ofAdjacent_endpoint (L : Layout n) (E : Fin 2↪(Fin n×Fin 2))
    (h : AdjacentEndpoints L E) (j : Fin 2) : (ofAdjacent L E h).endpoint j=E j:=rfl

@[simp] theorem ofAdjacent_side (L : Layout n) (E : Fin 2↪(Fin n×Fin 2))
    (h : AdjacentEndpoints L E) (j : Fin 2) : (ofAdjacent L E h).side j=(E j).2:=rfl

theorem ofAdjacent_layout (L : Layout n) (E : Fin 2↪(Fin n×Fin 2))
    (h : AdjacentEndpoints L E) : (ofAdjacent L E h).layout=L:=by
  have h0:=endpointIndex_eq_of_adjacent_old_fresh L 0 (E 0).1 (E 0).2 (h 0)
  have h1:=endpointIndex_eq_of_adjacent_old_fresh L 1 (E 1).1 (E 1).2 (h 1)
  simp only [ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at h0 h1
  cases L with
  | mk p q hpq=>
    change ({leftGap:=endpointIndex (E 0),rightGap:=endpointIndex (E 1),ordered:=_} : Layout n)=
      {leftGap:=p,rightGap:=q,ordered:=hpq}
    change endpointIndex (E 0)=p at h0
    change endpointIndex (E 1)=q at h1
    cases h0
    cases h1
    rfl
end Boundary
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end
