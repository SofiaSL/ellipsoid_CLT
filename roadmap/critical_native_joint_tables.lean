import roadmap.critical_joint_table_count
import graph.polynomial.horizontal.chain_factorials

/-! # Shared cells in the native fourth-trace diagrams

The Wick mate of a native slot belongs to a different source or tail,
and the two slots have the same quotient row and column. Consequently
the original exceptional tables satisfy the joint support inventory. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

private theorem shared_degree_pos {q : OverlapCoordinate p} {u : Fin 4 × Bool} :
    0< chainTableDegree flip q u ↔ Nonempty (ChainCoordinateSlots flip u q.1 q.2) := by
  have he := Nat.card_congr (chainTableSlotEquiv flip q u)
  change chainTableDegree flip q u=Nat.card (ChainCoordinateSlots flip u q.1 q.2) at he
  rw [he,Nat.card_pos_iff]
  exact ⟨And.left,fun hn => ⟨hn,inferInstance⟩⟩

/-- Every occupied native Fourier cell occurs in at least two of the eight
groups, including a cell with both row and column exceptional. -/
theorem shared_native_cell (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (q : OverlapCoordinate p) (u : Fin 4 × Bool) (hu : 0< chainTableDegree flip q u) :
    ∃v,v≠u ∧ 0< chainTableDegree flip q v := by
  obtain ⟨a⟩ := shared_degree_pos.mp hu
  let v := chainSlotGroup flip (W.mate a.val)
  refine ⟨v,fun he => recoveredPatternSector_mate_group_ne h W a.val (he.trans a.property.1.symm),?_⟩
  apply shared_degree_pos.mpr
  exact ⟨W.mate a.val,rfl,(W.mate_square_class a.val).trans a.property.2.1,
    (W.mate_circle_class a.val).trans a.property.2.2⟩

theorem shared_native_cell_members {q : OverlapCoordinate p} {u : Fin 4 × Bool}
    (hu : 0< chainTableDegree flip q u) :
    u∈chainVertexGroups flip (.inl q.1 : ChainVertex p) ∧ u∈chainVertexGroups flip (.inr q.2 : ChainVertex p) := by
  obtain ⟨a⟩ := shared_degree_pos.mp hu
  exact ⟨(mem_vertexGroups ..).mpr ⟨⟨a.val.1.1,a.val.1.2.1⟩,a.property.2.1,a.property.1⟩,
    (mem_vertexGroups ..).mpr ⟨⟨a.val.1.1,a.val.1.2.2⟩,a.property.2.2,a.property.1⟩⟩

private theorem restricted_row_degree {L : Type} [Fintype L] (h : recoveredPatternSector ts centered flip p)
    (u : Fin 4 × Bool) (s : Quotient p.square) (e : L ↪ Quotient p.circle) :
    (∑j,chainTableDegree flip (s,e j) u)≤4 := by
  let F := fun j : L => ChainCoordinateSlots flip u s (e j)
  have he (j) : chainTableDegree flip (s,e j) u = Nat.card (F j) := Nat.card_congr (chainTableSlotEquiv ..)
  simp_rw [he]
  rw [←Nat.card_sigma]
  let A := {a : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip a=u ∧ chainRow (p:=p) a=s}
  let f (x : Σj,F j) : A := ⟨x.2.val,x.2.property.1,x.2.property.2.1⟩
  have hf : Function.Injective f := by
    rintro ⟨j,⟨a,ha⟩⟩ ⟨k,⟨b,hb⟩⟩ hh
    have hab : a=b := congrArg (fun a : A => a.val) hh
    subst b
    have hj : j=k := e.injective (ha.2.2.symm.trans hb.2.2)
    subst k
    rfl
  exact (Nat.card_le_card_of_injective f hf).trans (recoveredPatternSector_group_row_slots_le_four h u s)

private theorem restricted_column_degree {L : Type} [Fintype L] (h : recoveredPatternSector ts centered flip p)
    (u : Fin 4 × Bool) (t : Quotient p.circle) (e : L ↪ Quotient p.square) :
    (∑i,chainTableDegree flip (e i,t) u)≤2 := by
  let F := fun i : L => ChainCoordinateSlots flip u (e i) t
  have he (i) : chainTableDegree flip (e i,t) u = Nat.card (F i) := Nat.card_congr (chainTableSlotEquiv ..)
  simp_rw [he]
  rw [←Nat.card_sigma]
  let A := {a : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=t}
  let f (x : Σi,F i) : A := ⟨x.2.val,x.2.property.1,x.2.property.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨i,⟨a,ha⟩⟩ ⟨k,⟨b,hb⟩⟩ hh
    have hab : a=b := congrArg (fun a : A => a.val) hh
    subst b
    have hi : i=k := e.injective (ha.2.1.symm.trans hb.2.1)
    subst k
    rfl
  exact (Nat.card_le_card_of_injective f hf).trans (recoveredPatternSector_group_column_slots_le_two h u t)

/-- The jointly enumerated tables contain the actual native exceptional
array on any injectively numbered rows and columns. -/
theorem native_exceptional_table_live {R C : Type} [Fintype R] [Fintype C]
    (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rows : R ↪ Quotient p.square) (cols : C ↪ Quotient p.circle) :
    LiveTable (fun i => chainVertexGroups flip (.inl (rows i) : ChainVertex p))
      (fun j => chainVertexGroups flip (.inr (cols j) : ChainVertex p)) (fun j i u =>
        ⟨chainTableDegree flip (rows i,cols j) u,Nat.lt_succ_of_le (chainTableDegree_le_two h _ _)⟩) := by
  refine ⟨fun i j u => shared_native_cell h W _ u,?_,?_⟩
  · intro i u
    split_ifs with hu
    · exact restricted_row_degree h u _ cols
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro j _
      exact Nat.eq_zero_of_not_pos (fun hp => hu (shared_native_cell_members hp).1)
  · intro j u
    split_ifs with hu
    · exact restricted_column_degree h u _ rows
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      exact Nat.eq_zero_of_not_pos (fun hp => hu (shared_native_cell_members hp).2)

end EllipsoidFitting.Graph.OriginalEstimatesProof
