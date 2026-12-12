import roadmap.critical_quarter_cyclic_geometry
import roadmap.critical_confined_block_reversal

/-! # An uncentered head cannot have its own tail as a fixed partner

The unique native tail seam confines the Wick mates of such a head to the
first tail factor. Its rows recur only in that factor, so the confined-block
reversal reconstructs a forbidden backtracking in the recovered sector.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative CorePhysical ActualMixedCollision EllipsoidFitting.Graph.HorizontalJoin BipartiteShape HorizontalPins
open EllipsoidFitting.Roadmap.ShortCollision
open private sigma_fin_eq orientedSquareEquiv_block orientedCircleEquiv_block orientedSquareEquiv_val
  orientedCircleEquiv_val from graph.recovered
open private isoTranspose from roadmap.critical_confined_block_reversal
open private slot_groups from graph.polynomial.horizontal.chain_pairs
open private circleMap_block from graph.polynomial.horizontal.chain
open private head_group seedSlot from roadmap.critical_quarter_cyclic_geometry

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private abbrev nativeShape (ts : Fin (4*(n+2)) → DerivationTree) (flip : Fin 4 → Bool) (i : Fin 4) :=
  headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)

private def position (b : Bool) (j : Fin (n+2)) := if b then j.rev else j

private abbrev orientedBoundary (τ : BipartiteShape) (b : Bool) : BipartiteShape :=
  {τ with left := if b then τ.right else τ.left, right := if b then τ.left else τ.right}

private def castShape {τ σ : BipartiteShape} (h : τ=σ) : Iso τ σ := h ▸ Iso.refl _
private theorem castShape_square {τ σ : BipartiteShape} (h : τ=σ) (a) :
    ((castShape h).square a).val = a.val := by subst σ; rfl
private theorem castShape_circle {τ σ : BipartiteShape} (h : τ=σ) (x) :
    ((castShape h).circle x).val = x.val := by subst σ; rfl

private theorem oriented_eq (τ : Fin (n+2) → BipartiteShape) (b : Bool) (j : Fin (n+2)) :
    orientedBoundary (τ j) b = orientedShapes τ b (position b j) := by
  cases b
  · rfl
  · change (τ j).transpose = (τ j.rev.rev).transpose
    rw [Fin.rev_rev]

private noncomputable def viewIso (ts : Fin (4*(n+2)) → DerivationTree) (flip : Fin 4 → Bool)
    (i : Fin 4) (j : Fin (n+2)) :
    Iso (orientedBoundary (nativeShape ts flip i j) (flip i))
      (Shapes ts (finProdFinEquiv (i,position (flip i) j))) :=
  (castShape (oriented_eq (nativeShape ts flip i) (flip i) j)).trans (recoveredFactorIso ts flip i _)

private theorem square_occ (i : Fin 4) (j : Fin (n+2)) (a : Fin (nativeShape ts flip i j).squares) :
    squareMap ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip) flip (recoveredFactorIso ts flip)
      i ⟨j,a⟩ = ⟨finProdFinEquiv (i,position (flip i) j),(viewIso ts flip i j).square a⟩ := by
  apply sigma_fin_eq
  · exact congrArg (fun z => finProdFinEquiv (i,z)) (orientedSquareEquiv_block _ (flip i) ⟨j,a⟩)
  · change ((recoveredFactorIso ts flip i _).square ((orientedSquareEquiv _ (flip i)) ⟨j,a⟩).2).val =
      ((recoveredFactorIso ts flip i (position (flip i) j)).square
        ((castShape (oriented_eq (nativeShape ts flip i) (flip i) j)).square a)).val
    rw [recoveredFactorIso_square_val,recoveredFactorIso_square_val,castShape_square,orientedSquareEquiv_val]

private theorem circle_occ (i : Fin 4) (j : Fin (n+2)) (a : Fin (nativeShape ts flip i j).circles) :
    ActualMixedCollision.circleMap ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip)
      flip (recoveredFactorIso ts flip) i ⟨j,a⟩ =
      ⟨finProdFinEquiv (i,position (flip i) j),(viewIso ts flip i j).circle a⟩ := by
  apply sigma_fin_eq
  · exact congrArg (fun z => finProdFinEquiv (i,z)) (orientedCircleEquiv_block _ (flip i) ⟨j,a⟩)
  · change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) ⟨j,a⟩).2).val =
      ((recoveredFactorIso ts flip i (position (flip i) j)).circle
        ((castShape (oriented_eq (nativeShape ts flip i) (flip i) j)).circle a)).val
    rw [recoveredFactorIso_circle_val,recoveredFactorIso_circle_val,castShape_circle,orientedCircleEquiv_val]

private def undoOrientation {τ σ : BipartiteShape} (b : Bool)
    (E : Iso (orientedBoundary τ b).transpose (orientedBoundary σ b)) : Iso τ.transpose σ where
  square := E.square
  circle := E.circle
  left := by cases b <;> first | exact E.left | exact E.right
  right := by cases b <;> first | exact E.right | exact E.left
  edge := E.edge

private theorem backtracks_of_position_reversal (h : recoveredPatternSector ts C flip p) (i : Fin 4)
    (E : Iso (Shapes ts (finProdFinEquiv (i,position (flip i) 0))).transpose
      (Shapes ts (finProdFinEquiv (i,position (flip i) 1))))
    (hs : ∀ b, p.square.r ⟨finProdFinEquiv (i,position (flip i) 0),b⟩
      ⟨finProdFinEquiv (i,position (flip i) 1),E.square b⟩)
    (hc : ∀ v, p.circle.r ⟨finProdFinEquiv (i,position (flip i) 0),v⟩
      ⟨finProdFinEquiv (i,position (flip i) 1),E.circle v⟩) : C i = true := by
  let S := viewIso ts flip i 0
  let T := viewIso ts flip i 1
  let e := undoOrientation (flip i) ((isoTranspose S).trans (E.trans T.symm))
  have hb : headRelationBacktracks (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)
      (fun a b => p.square.r (squareMap ts _ _ flip (recoveredFactorIso ts flip) i a)
        (squareMap ts _ _ flip (recoveredFactorIso ts flip) i b))
      (fun a b => p.circle.r (ActualMixedCollision.circleMap ts _ _ flip (recoveredFactorIso ts flip) i a)
        (ActualMixedCollision.circleMap ts _ _ flip (recoveredFactorIso ts flip) i b)) := by
    refine ⟨e,?_,?_⟩
    · intro a
      erw [square_occ (ts:=ts) (flip:=flip) i 0 a,square_occ (ts:=ts) (flip:=flip) i 1 (e.square a)]
      change p.square.r ⟨_,S.square a⟩ ⟨_,T.square (T.square.symm (E.square (S.square a)))⟩
      simpa only [Equiv.apply_symm_apply] using hs (S.square a)
    · intro a
      erw [circle_occ (ts:=ts) (flip:=flip) i 0 a,circle_occ (ts:=ts) (flip:=flip) i 1 (e.circle a)]
      change p.circle.r ⟨_,S.circle a⟩ ⟨_,T.circle (T.circle.symm (E.circle (S.circle a)))⟩
      simpa only [Equiv.apply_symm_apply] using hc (S.circle a)
  cases hc : C i
  · have H := (h i).2
    rw [hc] at H
    exact (H.2 hb).elim
  · rfl

/-- A fixed regular head in an uncentered copy has to send its mates
outside its own tail. This is independent of the deficit. -/
theorem fixed_head_partner_ne_own_tail (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (i : Fin 4) (hC : C i = false) {v : ProfileGroup}
    (hpair : ∀ r : Fin (Shapes ts (nativeHeadBlock (n:=n) flip i)).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨nativeHeadBlock flip i,r⟩) = {(i,true),v}) :
    v ≠ (i,false) := by
  rintro rfl
  let k := finProdFinEquiv (i,position (n:=n) (flip i) 0)
  let l := finProdFinEquiv (i,position (n:=n) (flip i) 1)
  have hhead : nativeHeadBlock (n:=n) flip i = k := by cases H : flip i <;> simp [k,nativeHeadBlock,position,H]
  rw [hhead] at hpair
  have hk : horizontalChainGroup flip k = (i,true) := hhead ▸ head_group ..
  have reg (r : Fin (Shapes ts k).squares) :
      (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2 := by rw [hpair]; simp
  have partner (r : Fin (Shapes ts k).squares) : treeRowPartner flip W k r = (i,false) := by
    let a := seedSlot (ts:=ts) k r
    have hm := (slot_groups (p:=p) (flip:=flip) (W.mate a)).1
    change chainSlotGroup flip (W.mate a) ∈ nativeRowGroups flip (chainRow (W.mate a)) at hm
    rw [show chainRow (W.mate a) = Quotient.mk p.square ⟨k,r⟩ from W.mate_square_class a, hpair,
      Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (by rw [←hk]; exact recoveredPatternSector_mate_group_ne h W a)
  let x := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,(horizontalSourceShape ts flip i).toShape.right⟩⟩
  have hx : x.1 = k := circleMap_block ts flip i _
  have mats := head_mates_in_first_factor_of_own_tail h W i
  dsimp only at mats
  rw [hx] at mats
  have confined := mats reg partner
  have hconf (r c t u e) (_ : 0 < (Shapes ts k).index r c) (_ : 0 < (Shapes ts t).index u e)
      (hr : Quotient.mk p.square ⟨t,u⟩ = Quotient.mk p.square ⟨k,r⟩)
      (_ : Quotient.mk p.circle ⟨t,e⟩ = Quotient.mk p.circle ⟨k,c⟩) : t = k ∨ t = l := by
    let a := seedSlot (ts:=ts) k r
    let mate := W.mate a
    have ht : horizontalChainGroup flip t ∈ nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩) :=
      (mem_vertexGroups ..).mpr ⟨⟨t,u⟩,hr,rfl⟩
    rw [hpair,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with hi | hi
    · exact Or.inl (congrArg Sigma.fst (recoveredPatternSector_chain_row h ⟨t,u⟩ ⟨k,r⟩ (hi.trans hk.symm) hr))
    · have he := recoveredPatternSector_chain_row h ⟨t,u⟩ (slotSquare ts mate)
        (hi.trans (partner r).symm) (hr.trans (W.mate_square_class a).symm)
      exact Or.inr ((congrArg Sigma.fst he).trans (confined r a.1.2.2 a.2))
  let S := viewIso ts flip i 0
  let T := viewIso ts flip i 1
  let σ := horizontalSourceShape ts flip i
  let τ := horizontalTailShapes ts flip i 0
  have glue := (h i).1.2
  change p.circle.r (ActualMixedCollision.circleMap ts _ _ flip (recoveredFactorIso ts flip) i ⟨0,σ.toShape.right⟩)
      (ActualMixedCollision.circleMap ts _ _ flip (recoveredFactorIso ts flip) i ⟨1,τ.toShape.left⟩) at glue
  erw [circle_occ (ts:=ts) (flip:=flip) i 0 σ.toShape.right,circle_occ (ts:=ts) (flip:=flip) i 1 τ.toShape.left] at glue
  change p.circle.r ⟨k,S.circle σ.toShape.right⟩ ⟨l,T.circle τ.toShape.left⟩ at glue
  have hglue : p.circle.r ⟨k,(Shapes ts k).right⟩ ⟨l,(Shapes ts l).left⟩ ∨
      p.circle.r ⟨k,(Shapes ts k).left⟩ ⟨l,(Shapes ts l).right⟩ := by
    cases hf : flip i with
    | false =>
      have hs : S.circle σ.toShape.right = (Shapes ts k).right := by
        have hh := S.right
        change S.circle (if flip i then σ.toShape.left else σ.toShape.right) = _ at hh
        exact (congrArg S.circle (ite_eq_right (by simp [hf] : ¬ flip i = true))).symm.trans hh
      have ht : T.circle τ.toShape.left = (Shapes ts l).left := by
        have hh := T.left
        change T.circle (if flip i then τ.toShape.right else τ.toShape.left) = _ at hh
        exact (congrArg T.circle (ite_eq_right (by simp [hf] : ¬ flip i = true))).symm.trans hh
      exact Or.inl (hs ▸ ht ▸ glue)
    | true =>
      have hs : S.circle σ.toShape.right = (Shapes ts k).left := by
        have hh := S.left
        change S.circle (if flip i then σ.toShape.right else σ.toShape.left) = _ at hh
        exact (congrArg S.circle (ite_eq_left hf)).symm.trans hh
      have ht : T.circle τ.toShape.left = (Shapes ts l).right := by
        have hh := T.right
        change T.circle (if flip i then τ.toShape.left else τ.toShape.right) = _ at hh
        exact (congrArg T.circle (ite_eq_left hf)).symm.trans hh
      exact Or.inr (hs ▸ ht ▸ glue)
  have hkl : k ≠ l := by
    intro he
    have hh := congrArg Prod.snd (finProdFinEquiv.injective he)
    change position (flip i) (0 : Fin (n+2)) = position (flip i) 1 at hh
    have hinj (b : Bool) : Function.Injective (position (n:=n) b) := by
      cases b
      · exact fun _ _ h => h
      · exact Fin.rev_injective
    have hv := congrArg Fin.val (hinj (flip i) hh)
    change 0 = 1 at hv
    omega
  obtain ⟨E,hs,hc⟩ := confined_block_reversed ts 1 p (overlapMoment_ne_zero_of_witness ts (by decide) p W)
    k l hkl hconf hglue
  exact Bool.noConfusion (hC.symm.trans (backtracks_of_position_reversal h i E hs hc))

end EllipsoidFitting.Graph.OriginalEstimatesProof
