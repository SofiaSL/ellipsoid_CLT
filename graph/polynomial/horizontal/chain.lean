import graph.recovered
import graph.core.square
import graph.core.circle

/-!
# Chain

This module collects the following parts, each in its own section:

- `chain_rows`: Row injectivity for the source and full tail of every horizontal copy
- `chain_columns`: Original Fourier degrees of horizontal source and tail group vertices
-/

/-! ## `chain_rows` -/

section

/-! # Row injectivity for the source and full tail of every horizontal copy

The mixed-sector filter identifies tail rows exactly when their placements
in the injective horizontal chain agree. The construction transports that
fact to chronological tree positions in either orientation. -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative BipartiteShape FramedShape _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainGeometry
  HorizontalChainLabelsExact ActualMixedCollision

/-- The first coordinate is the copy. The second is true on its source and
false on its entire tail, accounting for reversal of the copy. -/
def horizontalChainGroup {c n : ℕ} (flip : Fin c → Bool) (a : Fin (c*(n+2))) : Fin c × Bool :=
  let ij := finProdFinEquiv.symm a
  (ij.1, decide ((if flip ij.1 then ij.2.rev else ij.2) = 0))

theorem horizontalChainSquarePlacement_injective {n : ℕ} (τ : Fin (n+1) → FramedShape) :
    Function.Injective (squarePlacement n τ) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  by_cases h : i = j
  · subst j
    exact congrArg (Sigma.mk i) ((actualEmbedding _ τ i).square.injective he)
  · exact (actual_square_disjoint _ τ i j h a b he).elim

section Copy
variable {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool)

abbrev horizontalSourceShape (i : Fin c) := Cactus.encode (recoveredSource ts flip i)
abbrev horizontalTailShapes (i : Fin c) (j : Fin (n+1)) := Cactus.encode (recoveredTail ts flip i j)
private abbrev localRow (i : Fin c) := SquareOccurrence (headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i))
private noncomputable abbrev mapRow (i : Fin c) (a : localRow ts flip i) :=
  squareMap ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip) flip (recoveredFactorIso ts flip) i a

private theorem mapRow_covers (a : SquareOccurrence (CorePhysical.Shapes ts)) :
    ∃ i, ∃ u : localRow ts flip i, mapRow ts flip i u = a := by
  obtain ⟨k,x⟩ := a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  let e := recoveredFactorIso ts flip i j
  let z : SquareOccurrence (orientedShapes (headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)) (flip i)) :=
    ⟨j,e.square.symm x⟩
  let E := orientedSquareEquiv (headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)) (flip i)
  refine ⟨i,E.symm z,?_⟩
  change (⟨finProdFinEquiv (i,(E (E.symm z)).1),
    (recoveredFactorIso ts flip i (E (E.symm z)).1).square (E (E.symm z)).2⟩ :
      SquareOccurrence (CorePhysical.Shapes ts)) = ⟨finProdFinEquiv (i,j),x⟩
  rw [E.apply_symm_apply]
  exact congrArg (Sigma.mk _) (e.square.apply_symm_apply x)

private theorem mapRow_block (i : Fin c) (a : localRow ts flip i) :
    (mapRow ts flip i a).1 = finProdFinEquiv (i,if flip i then a.1.rev else a.1) := by
  have he (τ : Fin (n+2) → BipartiteShape) (b : Bool) (z : SquareOccurrence τ) :
      ((orientedSquareEquiv τ b) z).1 = if b then z.1.rev else z.1 := by
    cases b <;> cases z <;> rfl
  exact congrArg (fun j => finProdFinEquiv (i,j)) (he _ (flip i) a)

private theorem mapRow_group (i : Fin c) (a : localRow ts flip i) :
    horizontalChainGroup flip (mapRow ts flip i a).1 = (i, decide (a.1 = 0)) := by
  rw [mapRow_block]
  simp only [horizontalChainGroup,Equiv.symm_apply_apply]
  cases flip i <;> simp

end Copy

/-- In a recovered sector the square quotient is injective within each of
the two chronological groups per copy. -/
theorem recoveredPatternSector_chain_row {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {centered flip : Fin c → Bool} {p : TraceOverlapPattern (CorePhysical.Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (a b : SquareOccurrence (CorePhysical.Shapes ts))
    (hg : horizontalChainGroup flip a.1 = horizontalChainGroup flip b.1)
    (he : Quotient.mk p.square a = Quotient.mk p.square b) : a = b := by
  obtain ⟨i,x,rfl⟩ := mapRow_covers ts flip a
  obtain ⟨j,y,rfl⟩ := mapRow_covers ts flip b
  rw [mapRow_group,mapRow_group] at hg
  obtain ⟨rfl,hxy⟩ := Prod.mk.inj hg
  have hr := Quotient.exact he
  by_cases hx : x.1 = 0
  · have hy : y.1 = 0 := by simpa [hx] using hxy.symm
    have sameBlock (u v : SquareOccurrence (CorePhysical.Shapes ts)) (hk : u.1 = v.1)
        (hrel : p.square.r u v) : u=v := by
      obtain ⟨k,x⟩ := u
      obtain ⟨l,y⟩ := v
      change k=l at hk
      subst l
      exact congrArg (Sigma.mk k) (p.square_injective k x y hrel)
    apply sameBlock _ _ _ hr
    rw [mapRow_block,mapRow_block,hx,hy]
  · have hy : y.1 ≠ 0 := by simpa [hx] using hxy.symm
    obtain ⟨k,x⟩ := x
    obtain ⟨l,y⟩ := y
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hy
    let τ := horizontalTailShapes ts flip i
    let u : SquareOccurrence (fun j => (τ j).toShape) := ⟨k,x⟩
    let v : SquareOccurrence (fun j => (τ j).toShape) := ⟨l,y⟩
    have hplace := ((h i).1.1.1 u v).mp hr
    have huv := horizontalChainSquarePlacement_injective τ hplace
    let lift := fun z : SquareOccurrence (fun j => (τ j).toShape) =>
      mapRow ts flip i (⟨z.1.succ,z.2⟩ : localRow ts flip i)
    exact congrArg lift huv

/-- Every matched Fourier slot crosses a source or complete-tail group. -/
theorem recoveredPatternSector_mate_group_ne {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {centered flip : Fin c → Bool} {p : TraceOverlapPattern (CorePhysical.Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :
    horizontalChainGroup flip (W.mate a).1.1 ≠ horizontalChainGroup flip a.1.1 := by
  intro hg
  have he := recoveredPatternSector_chain_row h
    ⟨(W.mate a).1.1,(W.mate a).1.2.1⟩ ⟨a.1.1,a.1.2.1⟩ hg (W.mate_square_class a)
  exact W.mate_block_ne a (congrArg (fun v : SquareOccurrence (CorePhysical.Shapes ts) => v.1) he)

section Circles
variable {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool)

abbrev HorizontalCopyCircle (i : Fin c) :=
  CircleOccurrence (headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i))

/-- Read a native circle occurrence at its actual chronological position,
including the factor isomorphism for a reversed copy. -/
noncomputable def horizontalCopyCircleEquiv : (Σ i, HorizontalCopyCircle ts flip i) ≃
    CircleOccurrence (CorePhysical.Shapes ts) :=
  let A := fun k => Fin (CorePhysical.Shapes ts k).circles
  let blocks := (Equiv.sigmaEquivProd (Fin c) (Fin (n+2))).trans finProdFinEquiv
  (Equiv.sigmaCongrRight (fun i => (orientedCircleEquiv _ (flip i)).trans
    (Equiv.sigmaCongrRight (fun j => (recoveredFactorIso ts flip i j).circle)))).trans
      ((Equiv.sigmaAssoc (fun i j => A (finProdFinEquiv (i,j)))).symm.trans
        (Equiv.sigmaCongrLeft (β:=A) blocks))

theorem horizontalCopyCircleEquiv_apply (i : Fin c) (x : HorizontalCopyCircle ts flip i) :
    horizontalCopyCircleEquiv ts flip ⟨i,x⟩ =
      circleMap ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip) flip
        (recoveredFactorIso ts flip) i x := rfl

private theorem circleMap_block (i : Fin c) (a : HorizontalCopyCircle ts flip i) :
    (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).1 = finProdFinEquiv (i,if flip i then a.1.rev else a.1) := by
  have he (τ : Fin (n+2) → BipartiteShape) (b : Bool) (z : CircleOccurrence τ) :
      ((orientedCircleEquiv τ b) z).1 = if b then z.1.rev else z.1 := by
    cases b <;> cases z <;> rfl
  exact congrArg (fun j => finProdFinEquiv (i,j)) (he _ (flip i) a)

theorem horizontalCopyCircle_group (i : Fin c) (a : HorizontalCopyCircle ts flip i) :
    horizontalChainGroup flip (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).1 = (i, decide (a.1 = 0)) := by
  rw [circleMap_block]
  simp only [horizontalChainGroup,Equiv.symm_apply_apply]
  cases flip i <;> simp

private def nativeCircleCoordinate (i : Fin c) (a : HorizontalCopyCircle ts flip i) : ℕ :=
  Fin.cases (motive:=fun j => Fin (headOriginalShapes (horizontalSourceShape ts flip i)
    (horizontalTailShapes ts flip i) j).circles → ℕ)
    (fun x => x.val) (fun j x => (circlePlacement n (horizontalTailShapes ts flip i) ⟨j,x⟩).val) a.1 a.2

/-- The numerical circle in its native source shape or in its assembled tail chain. -/
noncomputable def horizontalChainCircleCoordinate (a : CircleOccurrence (CorePhysical.Shapes ts)) : ℕ :=
  let u := (horizontalCopyCircleEquiv ts flip).symm a
  nativeCircleCoordinate ts flip u.1 u.2

theorem horizontalChainCircleCoordinate_source (i : Fin c) (x : Fin (horizontalSourceShape ts flip i).toShape.circles) :
    horizontalChainCircleCoordinate ts flip (horizontalCopyCircleEquiv ts flip ⟨i,⟨0,x⟩⟩) = x.val := by
  unfold horizontalChainCircleCoordinate
  rw [Equiv.symm_apply_apply]
  rfl

theorem horizontalChainCircleCoordinate_tail (i : Fin c)
    (x : CircleOccurrence (fun j => (horizontalTailShapes ts flip i j).toShape)) :
    horizontalChainCircleCoordinate ts flip (horizontalCopyCircleEquiv ts flip ⟨i,⟨x.1.succ,x.2⟩⟩) =
      (circlePlacement n (horizontalTailShapes ts flip i) x).val := by
  unfold horizontalChainCircleCoordinate
  rw [Equiv.symm_apply_apply]
  rfl

variable {ts flip} {centered : Fin c → Bool} {p : TraceOverlapPattern (CorePhysical.Shapes ts)}

/-- Every tail-chain circle embeds in the original column quotient; adjacent
factor boundary copies represent their single common chain vertex. -/
noncomputable def horizontalTailCircleClasses (h : recoveredPatternSector ts centered flip p) (i : Fin c) :
    Fin (chain (List.ofFn (horizontalTailShapes ts flip i))).toShape.circles ↪ Quotient p.circle :=
  KernelDescent.descendEmbedding (circlePlacement n (horizontalTailShapes ts flip i))
    (circlePlacement_surjective n (horizontalTailShapes ts flip i))
    (fun z => Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i,⟨z.1.succ,z.2⟩⟩))
    (fun a b => Quotient.eq.trans ((h i).1.1.2 a b))

@[simp] theorem horizontalTailCircleClasses_place (h : recoveredPatternSector ts centered flip p) (i : Fin c)
    (x : CircleOccurrence (fun j => (horizontalTailShapes ts flip i j).toShape)) :
    horizontalTailCircleClasses h i (circlePlacement n (horizontalTailShapes ts flip i) x) =
      Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i,⟨x.1.succ,x.2⟩⟩) :=
  KernelDescent.descendEmbedding_place _ _ _ _ _

/-- The original column quotient identifies two circles of one group exactly
when their native source or glued tail-chain circle coordinates agree. -/
theorem recoveredPatternSector_chain_circle_iff (h : recoveredPatternSector ts centered flip p)
    (a b : CircleOccurrence (CorePhysical.Shapes ts))
    (hg : horizontalChainGroup flip a.1 = horizontalChainGroup flip b.1) :
    Quotient.mk p.circle a = Quotient.mk p.circle b ↔
      horizontalChainCircleCoordinate ts flip a = horizontalChainCircleCoordinate ts flip b := by
  obtain ⟨⟨i,⟨k,x⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective a
  obtain ⟨⟨j,⟨l,y⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective b
  rw [horizontalCopyCircle_group,horizontalCopyCircle_group] at hg
  obtain ⟨rfl,hxy⟩ := Prod.mk.inj hg
  change decide (k=0) = decide (l=0) at hxy
  by_cases hk : k=0
  · have hl : l=0 := by simpa [hk] using hxy.symm
    subst k
    subst l
    rw [horizontalChainCircleCoordinate_source ts flip i x,horizontalChainCircleCoordinate_source ts flip i y]
    constructor
    · intro he
      let s := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,x⟩⟩
      let t := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,y⟩⟩
      have hpos : s.1 = t.1 := (circleMap_block ts flip i ⟨0,x⟩).trans (circleMap_block ts flip i ⟨0,y⟩).symm
      have sameBlock (u v : CircleOccurrence (CorePhysical.Shapes ts)) (hb : u.1 = v.1)
          (hrel : p.circle.r u v) : u=v := by
        obtain ⟨k,x⟩ := u
        obtain ⟨l,y⟩ := v
        change k=l at hb
        subst l
        exact congrArg (Sigma.mk k) (p.circle_injective k x y hrel)
      have hsame := (horizontalCopyCircleEquiv ts flip).injective (sameBlock s t hpos (Quotient.exact he))
      exact congrArg (fun u : Σ i, HorizontalCopyCircle ts flip i => u.2.2.val) hsame
    · intro hval
      have he := Fin.ext hval
      subst y
      rfl
  · have hl : l ≠ 0 := by simpa [hk] using hxy.symm
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl
    let u : CircleOccurrence (fun j => (horizontalTailShapes ts flip i j).toShape) := ⟨k,x⟩
    let v : CircleOccurrence (fun j => (horizontalTailShapes ts flip i j).toShape) := ⟨l,y⟩
    rw [horizontalChainCircleCoordinate_tail ts flip i u,horizontalChainCircleCoordinate_tail ts flip i v,
      ← horizontalTailCircleClasses_place h i u, ← horizontalTailCircleClasses_place h i v]
    exact (horizontalTailCircleClasses h i).injective.eq_iff.trans Fin.ext_iff

end Circles

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_columns` -/

section

/-! # Original Fourier degrees of horizontal source and tail group vertices -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainLabelsExact
  _root_.EllipsoidFitting.Graph.HorizontalJoin ActualMixedCollision CorePhysical

private abbrev Col (τ : BipartiteShape) (c : Fin τ.circles) :=
  Σ a : Fin τ.squares, Fin (τ.index a c)

private theorem col_card (σ : FramedShape) (hσ : σ.RegularColumns) (c : Fin σ.toShape.circles) :
    Nat.card (Col σ.toShape c) = if c.val < 2 then 1 else 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  have hc : c.val < σ.interior+2 := c.isLt
  have hcol : (∑ a : Fin σ.squares, σ.toShape.index a c) = σ.column c.val := by
    apply Finset.sum_congr rfl
    intro a _
    change σ.edge a c = σ.value a.val c.val
    simp only [value,a.isLt,hc,and_self,ite_true]
  change (∑ a : Fin σ.squares, σ.toShape.index a c) = _
  rw [hcol,hσ]
  simp only [hc,ite_true]

private theorem sum_filtered_cards {A : Type} [Fintype A] (B : A → Type) [∀ a,Finite (B a)]
    (P : A → Prop) [DecidablePred P] :
    (∑ a, if P a then Nat.card (B a) else 0) = Nat.card (Σ a : {a // P a}, B a.val) := by
  rw [Nat.card_sigma,← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

private theorem filtered_column_card {k : ℕ} (ts : Fin k → DerivationTree)
    (P : CircleOccurrence (CorePhysical.Shapes ts) → Prop) [DecidablePred P] :
    Nat.card {a : FourierSlotOccurrence (CorePhysical.Shapes ts) // P (slotCircle ts a)} =
      ∑ z, if P z then Nat.card (ColumnSlot ts z) else 0 := by
  rw [sum_filtered_cards]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨⟨⟨a.1.1.1,a.1.1.2.2⟩,a.2⟩,⟨a.1.1.2.1,a.1.2⟩⟩
    invFun := fun z => ⟨⟨⟨z.1.1.1,z.2.1,z.1.1.2⟩,z.2.2⟩,z.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem tail_column_degree_le {n : ℕ} (τ : Fin (n+1) → FramedShape)
    (hr : ∀ j, (τ j).RegularColumns) (u : Fin (chain (List.ofFn τ)).toShape.circles) :
    (∑ z : CircleOccurrence (fun j => (τ j).toShape), if circlePlacement n τ z = u then
      Nat.card (Col (τ z.1).toShape z.2) else 0) ≤ 2 := by
  let σ := chain (List.ofFn τ)
  let F := {z : CircleOccurrence (fun j => (τ j).toShape) // circlePlacement n τ z = u}
  let B := fun z : F => Col (τ z.1.1).toShape z.1.2
  let r (z : Σ z : F, B z) : SquareOccurrence (fun j => (τ j).toShape) := ⟨z.1.1.1,z.2.1⟩
  let g (z : Σ z : F, B z) : Col σ.toShape u :=
    ⟨squarePlacement n τ (r z),⟨z.2.2.val,by
      apply lt_of_lt_of_eq z.2.2.isLt
      apply Eq.trans (b:=σ.toShape.index (squarePlacement n τ (r z)) (circlePlacement n τ z.1.val))
      · symm
        exact (actualEmbedding _ τ z.1.1.1).edge z.2.1 z.1.1.2
      exact congrArg (σ.toShape.index (squarePlacement n τ (r z))) z.1.2⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨i,x⟩,hx⟩,a,s⟩ ⟨⟨⟨j,y⟩,hy⟩,b,t⟩ he
    have hrow := horizontalChainSquarePlacement_injective τ (congrArg Sigma.fst he)
    change (⟨i,a⟩ : SquareOccurrence (fun j => (τ j).toShape))=⟨j,b⟩ at hrow
    cases hrow
    have hxy : x=y := (actualEmbedding _ τ i).circle.injective (hx.trans hy.symm)
    subst y
    have hval := congrArg (fun v : Col σ.toShape u => v.2.val) he
    have hst : s=t := Fin.ext hval
    subst t
    rfl
  have hσ : σ.RegularColumns := chain_regularColumns (by
    intro hn
    have := congrArg List.length hn
    simp only [List.length_ofFn,List.length_nil] at this
    omega) (fun v h => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact hr j)
  rw [sum_filtered_cards (fun z : CircleOccurrence (fun j => (τ j).toShape) => Col (τ z.1).toShape z.2)
    (fun z => circlePlacement n τ z=u)]
  apply (Nat.card_le_card_of_injective g hg).trans
  rw [col_card σ hσ]
  split_ifs <;> decide

private theorem native_col_card {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree) (flip : Fin c → Bool)
    (i : Fin c) (a : HorizontalCopyCircle ts flip i) :
    Nat.card (ColumnSlot ts (horizontalCopyCircleEquiv ts flip ⟨i,a⟩)) =
      if a.2.val < 2 then 1 else 2 := by
  let z := horizontalCopyCircleEquiv ts flip ⟨i,a⟩
  have hreg := Cactus.encode_regularColumns (ts z.1)
  change Nat.card (Col (Cactus.encode (ts z.1)).toShape z.2) = _
  rw [col_card _ hreg]
  have hval (τ : Fin (n+2) → BipartiteShape) (b : Bool) (y : CircleOccurrence τ) :
      ((orientedCircleEquiv τ b) y).2.val=y.2.val := by
    cases b
    · rfl
    · exact congrArg (fun z : CircleOccurrence τ => z.2.val)
        ((reindexCircleOccurrence τ Fin.revPerm).apply_symm_apply y)
  have hz : z.2.val = if flip i then boundarySwapIndex a.2.val else a.2.val := by
    change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) a).2).val=_
    rw [recoveredFactorIso_circle_val,hval]
  rw [hz]
  cases flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  unfold boundarySwapIndex
  split_ifs <;> omega

/-- At most four original Fourier slots meet a fixed quotient row in one
source or complete-tail group. -/
theorem recoveredPatternSector_group_row_slots_le_four {c n : ℕ}
    {ts : Fin (c*(n+2)) → DerivationTree} {centered flip : Fin c → Bool}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (g : Fin c × Bool) (S : Quotient p.square) :
    Nat.card {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
      horizontalChainGroup flip a.1.1 = g ∧ Quotient.mk p.square (⟨a.1.1,a.1.2.1⟩ : SquareOccurrence _) = S} ≤ 4 := by
  let P := fun z : SquareOccurrence (CorePhysical.Shapes ts) => horizontalChainGroup flip z.1=g ∧ Quotient.mk p.square z=S
  let R := fun z : SquareOccurrence (CorePhysical.Shapes ts) =>
    Σ b : Fin (CorePhysical.Shapes ts z.1).circles, Fin ((CorePhysical.Shapes ts z.1).index z.2 b)
  let e : {a : FourierSlotOccurrence (CorePhysical.Shapes ts) // P ⟨a.1.1,a.1.2.1⟩} ≃
      Σ z : {z // P z}, R z.val := {
    toFun := fun a => ⟨⟨⟨a.1.1.1,a.1.1.2.1⟩,a.2⟩,⟨a.1.1.2.2,a.1.2⟩⟩
    invFun := fun z => ⟨⟨⟨z.1.1.1,z.1.1.2,z.2.1⟩,z.2.2⟩,z.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    _ = ∑ z, if P z then Nat.card (R z) else 0 := (Nat.card_congr e).trans (sum_filtered_cards R P).symm
    _ ≤ 4 := by
      by_cases hu : ∃ z, P z
      · obtain ⟨z,hz⟩ := hu
        rw [Finset.sum_eq_single z,ite_eq_left hz]
        · dsimp only [R]
          rw [Nat.card_sigma]
          simp only [Nat.card_fin]
          exact (Cactus.encode_row_sum (ts z.1) z.2).le
        · intro v _ hv
          apply ite_eq_right
          intro hP
          exact hv (recoveredPatternSector_chain_row h v z (hP.1.trans hz.1.symm) (hP.2.trans hz.2.symm))
        · simp
      · simp only [not_exists] at hu
        simp [hu]

/-- At most two original Fourier slots meet a fixed quotient circle in a
single group, across all original tail factors and both orientations. -/
theorem recoveredPatternSector_group_column_slots_le_two {c n : ℕ}
    {ts : Fin (c*(n+2)) → DerivationTree} {centered flip : Fin c → Bool}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (g : Fin c × Bool) (C : Quotient p.circle) :
    Nat.card {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
      horizontalChainGroup flip a.1.1 = g ∧ Quotient.mk p.circle (slotCircle ts a) = C} ≤ 2 := by
  classical
  obtain ⟨i,b⟩ := g
  let E := horizontalCopyCircleEquiv ts flip
  let P := fun z : CircleOccurrence (CorePhysical.Shapes ts) => horizontalChainGroup flip z.1=(i,b) ∧
    Quotient.mk p.circle z=C
  let w := fun (j : Fin c) (z : HorizontalCopyCircle ts flip j) =>
    if decide (z.1=0) = b ∧ Quotient.mk p.circle (E ⟨j,z⟩) = C then (if z.2.val < 2 then 1 else 2) else 0
  have hsum : (∑ z, if P z then Nat.card (ColumnSlot ts z) else 0) = ∑ z, w i z := by
    calc
      _ = ∑ z : Σ j, HorizontalCopyCircle ts flip j,
          if P (E z) then Nat.card (ColumnSlot ts (E z)) else 0 :=
        (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · apply Finset.sum_congr rfl
          intro z _
          simp only [P,w,E,horizontalCopyCircle_group,Prod.mk.injEq,true_and,native_col_card]
        · intro j _ hj
          apply Finset.sum_eq_zero
          intro z _
          simp only [P,E,horizontalCopyCircle_group,Prod.mk.injEq,hj,false_and,ite_false]
        · simp
  change Nat.card {a : FourierSlotOccurrence (CorePhysical.Shapes ts) // P (slotCircle ts a)} ≤ 2
  rw [filtered_column_card ts P,hsum]
  let τ := horizontalTailShapes ts flip i
  let σ := horizontalSourceShape ts flip i
  let sourceQ := fun x : Fin σ.toShape.circles => Quotient.mk p.circle (E ⟨i,⟨0,x⟩⟩)
  let tailQ := horizontalTailCircleClasses h i
  have hinj : Function.Injective sourceQ := by
    intro x y he
    apply Fin.ext
    have hz := (recoveredPatternSector_chain_circle_iff h (E ⟨i,⟨0,x⟩⟩) (E ⟨i,⟨0,y⟩⟩)
      (by simp only [E,horizontalCopyCircle_group])).mp he
    simpa only [E,horizontalChainCircleCoordinate_source ts flip i x,
      horizontalChainCircleCoordinate_source ts flip i y] using hz
  have convertTail (z : CircleOccurrence (fun j => (τ j).toShape)) :
      Quotient.mk p.circle (E ⟨i,⟨z.1.succ,z.2⟩⟩) = tailQ (circlePlacement n τ z) :=
    (horizontalTailCircleClasses_place h i z).symm
  cases b with
  | true =>
    rw [Fintype.sum_sigma,Fin.sum_univ_succ]
    change (∑ x : Fin σ.toShape.circles,w i ⟨0,x⟩) +
      (∑ j : Fin (n+1), ∑ y : Fin (τ j).toShape.circles,w i ⟨j.succ,y⟩) ≤ 2
    have hz (j : Fin (n+1)) (y : Fin (τ j).toShape.circles) : w i ⟨j.succ,y⟩ = 0 := by
      simp [w]
    simp_rw [hz]
    simp only [Finset.sum_const_zero,add_zero]
    change (∑ x : Fin σ.toShape.circles, if decide ((0:Fin (n+2))=0)=true ∧ sourceQ x=C then
      (if x.val < 2 then 1 else 2) else 0) ≤ 2
    simp only [decide_true,true_and]
    by_cases hu : ∃ x,sourceQ x=C
    · obtain ⟨x,rfl⟩ := hu
      simp only [hinj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      split_ifs <;> decide
    · simp only [not_exists] at hu
      rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hu x))]
      decide
  | false =>
    rw [Fintype.sum_sigma,Fin.sum_univ_succ]
    change (∑ x : Fin σ.toShape.circles,w i ⟨0,x⟩) +
      (∑ j : Fin (n+1), ∑ y : Fin (τ j).toShape.circles,w i ⟨j.succ,y⟩) ≤ 2
    have hz (x : Fin σ.toShape.circles) : w i ⟨0,x⟩ = 0 := by simp [w]
    simp_rw [hz]
    simp only [Finset.sum_const_zero,zero_add]
    have hlocal (j : Fin (n+1)) (x : Fin (τ j).toShape.circles) :
        w i ⟨j.succ,x⟩ = if tailQ (circlePlacement n τ ⟨j,x⟩)=C then Nat.card (Col (τ j).toShape x) else 0 := by
      have hcol := col_card (τ j) (Cactus.encode_regularColumns _) x
      simp only [w,Fin.succ_ne_zero,decide_false,true_and,convertTail ⟨j,x⟩,hcol]
    simp_rw [hlocal]
    rw [← Fintype.sum_sigma (fun z : CircleOccurrence (fun j => (τ j).toShape) =>
      if tailQ (circlePlacement n τ z)=C then Nat.card (Col (τ z.1).toShape z.2) else 0)]
    by_cases hu : ∃ x,tailQ x=C
    · obtain ⟨x,rfl⟩ := hu
      simp only [tailQ.injective.eq_iff]
      exact tail_column_degree_le τ (fun j => Cactus.encode_regularColumns _) x
    · simp only [not_exists] at hu
      rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hu _))]
      decide

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
