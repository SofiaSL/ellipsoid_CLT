import roadmap.critical_quarter_cyclic_geometry

/-! # Two shared columns forced by a nonfresh head with a fixed partner

When every row of a head is paired with a group outside its own copy, its
nonfresh contact with its tail must be a column distinct from their inner
join. Both of those columns contain the head, its partner, and its tail. -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainGeometry HorizontalChainLabelsExact
open private mapRow mapRow_block mapRow_group circleMap_block from graph.polynomial.horizontal.chain
open private head_group tree_column_pins_le from roadmap.critical_quarter_cyclic_geometry
open private slot_groups from graph.polynomial.horizontal.chain_pairs

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private theorem head_row_block (i : Fin 4) (r : Fin (horizontalSourceShape ts flip i).toShape.squares) :
    (mapRow ts flip i ⟨0,r⟩).1 = nativeHeadBlock flip i := by
  rw [mapRow_block]
  cases he : flip i <;> simp [nativeHeadBlock,he]

private theorem head_circle_block (i : Fin 4) (a : Fin (horizontalSourceShape ts flip i).toShape.circles) :
    (horizontalCopyCircleEquiv ts flip ⟨i,⟨0,a⟩⟩).1 = nativeHeadBlock flip i := by
  rw [circleMap_block]
  cases he : flip i <;> simp [nativeHeadBlock,he]

/-- The native nonfresh contact gives a second, distinct head column in its
own tail. The fixed partner occupies all the head rows and excludes a row contact. -/
theorem fixed_head_nonfresh_contact (h : recoveredPatternSector ts C flip p)
    (i : Fin 4) (hC : C i = false) (v : ProfileGroup) (ht : v ≠ (i,false))
    (hp : ∀ r : Fin (Shapes ts (nativeHeadBlock flip i)).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨nativeHeadBlock flip i,r⟩) = {(i,true),v}) :
    ∃ a : Fin (horizontalSourceShape ts flip i).toShape.circles,
      a ≠ (horizontalSourceShape ts flip i).toShape.right ∧
        (i,false) ∈ nativeColGroups flip (horizontalSourceCircleClasses h i a) := by
  let σ := horizontalSourceShape ts flip i
  let τ := horizontalTailShapes ts flip i
  have H := (h i).2
  rw [hC] at H
  rcases H.1 with ⟨j,a,b,hs⟩ | ⟨j,a,b,hc,hbad⟩
  · let x := mapRow ts flip i ⟨0,a⟩
    let y := mapRow ts flip i ⟨j.succ,b⟩
    have hy : (i,false) ∈ nativeRowGroups flip (Quotient.mk p.square x) :=
      (mem_vertexGroups ..).mpr ⟨y,(Quotient.sound hs).symm,by simp [y,mapRow_group]⟩
    have hpair (x : SquareOccurrence (Shapes ts)) (he : x.1 = nativeHeadBlock flip i) :
        nativeRowGroups flip (Quotient.mk p.square x) = {(i,true),v} := by
      rcases x with ⟨k,r⟩
      cases he
      exact hp r
    rw [hpair x (head_row_block i a),Finset.mem_insert,Finset.mem_singleton] at hy
    exact (hy.elim (by simp) (Ne.symm ht)).elim
  · let x := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,a⟩⟩
    let y := horizontalCopyCircleEquiv ts flip ⟨i,⟨j.succ,b⟩⟩
    have he : Quotient.mk p.circle x = Quotient.mk p.circle y := Quotient.sound hc
    refine ⟨a,?_,(mem_vertexGroups ..).mpr ⟨y,he.symm,by simp [y,horizontalCopyCircle_group]⟩⟩
    intro ha
    subst a
    have hleft : horizontalTailCircleClasses h i (circlePlacement n τ ⟨j,b⟩) =
        horizontalTailCircleClasses h i (circlePlacement n τ ⟨0,(τ 0).toShape.left⟩) := by
      rw [horizontalTailCircleClasses_place,horizontalTailCircleClasses_place]
      exact he.symm.trans (Quotient.sound (h i).1.2)
    have hl := (actual_circle_left_iff n τ j b).mp ((horizontalTailCircleClasses h i).injective hleft |>.trans (actual_zero_left n τ))
    exact hbad.elim (fun h => h rfl) (fun hb => hb.elim (fun x => x hl.1) (fun x => x hl.2))

/-- Every column seen by the head is also seen by the group that partners
all its rows, including its two degree-one endpoints. -/
theorem fixed_head_column_partner (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (i : Fin 4) (v : ProfileGroup)
    (hp : ∀ r : Fin (Shapes ts (nativeHeadBlock flip i)).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨nativeHeadBlock flip i,r⟩) = {(i,true),v})
    (a : Fin (horizontalSourceShape ts flip i).toShape.circles) :
    (i,true) ∈ nativeColGroups flip (horizontalSourceCircleClasses h i a) ∧
    v ∈ nativeColGroups flip (horizontalSourceCircleClasses h i a) := by
  let x := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,a⟩⟩
  have gen (x : CircleOccurrence (Shapes ts)) (he : x.1 = nativeHeadBlock flip i) :
      (i,true) ∈ nativeColGroups flip (Quotient.mk p.circle x) ∧
        v ∈ nativeColGroups flip (Quotient.mk p.circle x) := by
    rcases x with ⟨k,c⟩
    cases he
    let k := nativeHeadBlock (n:=n) flip i
    obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated (ts k) c
    let slot : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,c⟩,⟨0,Nat.pos_of_ne_zero hr⟩⟩
    have hg : chainSlotGroup flip slot = (i,true) := head_group ..
    have row := (slot_groups (p:=p) (flip:=flip) (W.mate slot)).1
    rw [show chainRow (W.mate slot) = chainRow slot from W.mate_square_class slot] at row
    change chainSlotGroup flip (W.mate slot) ∈ nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩) at row
    rw [hp r,Finset.mem_insert,Finset.mem_singleton] at row
    have hv := row.resolve_left (hg ▸ recoveredPatternSector_mate_group_ne h W slot)
    have col := (slot_groups (p:=p) (flip:=flip) (W.mate slot)).2
    rw [show chainColumn (W.mate slot) = chainColumn slot from W.mate_circle_class slot,hv] at col
    exact ⟨hg ▸ (slot_groups (p:=p) (flip:=flip) slot).2,col⟩
  exact gen x (head_circle_block i a)

/-- A fixed foreign partner makes both the glue column and the extra nonfresh
column numbered pins. In particular the head receives two cubic-moment credits. -/
theorem fixed_head_two_column_pins (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (i : Fin 4) (hC : C i = false) (v : ProfileGroup) (hh : v ≠ (i,true)) (ht : v ≠ (i,false))
    (hp : ∀ r : Fin (Shapes ts (nativeHeadBlock flip i)).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨nativeHeadBlock flip i,r⟩) = {(i,true),v}) :
    2 ≤ colCount (nativePinMembership (p:=p) flip) (i,true) := by
  let σ := horizontalSourceShape ts flip i
  let τ := horizontalTailShapes ts flip i
  let G := nativeColGroups (p:=p) flip
  let cl := horizontalSourceCircleClasses h i
  let M := nativePinMembership (p:=p) flip
  have hj : (i,false) ∈ G (cl σ.toShape.right) :=
    (mem_vertexGroups ..).mpr ⟨horizontalCopyCircleEquiv ts flip ⟨i,⟨1,(τ 0).toShape.left⟩⟩,
      (Quotient.sound (h i).1.2).symm,by rw [horizontalCopyCircle_group]; simp⟩
  have pin (a : Fin σ.toShape.circles) (ha : (i,false) ∈ G (cl a)) :
      ∃ j : M.Cols (i,true), numberedClasses G j.val = cl a := by
    obtain ⟨h₁,h₂⟩ := fixed_head_column_partner h W i v hp a
    have hsub : ({v,(i,true),(i,false)} : Finset ProfileGroup) ⊆ G (cl a) :=
      Finset.insert_subset h₂ (Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr ha))
    have he := Finset.card_le_card hsub
    have h3 : 3 ≤ (G (cl a)).card := by simpa [hh,ht] using he
    obtain ⟨j,hj⟩ := (numberedClasses_range G (cl a)).mpr h3
    exact ⟨⟨j,by change (i,true) ∈ G (numberedClasses G j); rwa [hj]⟩,hj⟩
  obtain ⟨a,ha,htail⟩ := fixed_head_nonfresh_contact h i hC v ht hp
  obtain ⟨u,hu⟩ := pin a htail
  obtain ⟨w,hw⟩ := pin _ hj
  have hne : u ≠ w := by
    rintro rfl
    exact ha (cl.injective (hu.symm.trans hw))
  have hcard := Finset.card_le_card (Finset.subset_univ ({u,w} : Finset (M.Cols (i,true))))
  simpa [hne,colCount] using hcard

end EllipsoidFitting.Graph.OriginalEstimatesProof
