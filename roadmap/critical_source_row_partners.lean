import roadmap.critical_source_contacts
import graph.cactus_separator
/-! # Matching groups at native source rows

Regular row classes determine the Wick partner group of each slot. A change
of partner across two source rows gives two distinct interior column
contacts, and a centered backtrack with only regular rows is isolated.
-/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins HorizontalChainMoments
open private boundary_occurrence_neighbor from roadmap.critical_source_contacts
/-- At an original tree whose predecessor and successor have two different
groups, one of its two boundary columns or the unique row carrying both
of those columns is exceptional. -/
theorem distinguished_source_contact {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k l r : Fin (c*(n+2))) (hl : nextIndex l=k) (hr : nextIndex k=r)
    (hL : horizontalChainGroup flip l≠horizontalChainGroup flip k)
    (hR : horizontalChainGroup flip r≠horizontalChainGroup flip k)
    (hLR : horizontalChainGroup flip l≠horizontalChainGroup flip r) :
    ∃a : Fin (Shapes ts k).squares, 0<(Shapes ts k).index a (Shapes ts k).left ∧
      0<(Shapes ts k).index a (Shapes ts k).right ∧
      (3≤(chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,a⟩))).card ∨
       3≤(chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,(Shapes ts k).left⟩))).card ∨
       3≤(chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,(Shapes ts k).right⟩))).card) := by
  have hs := encoded_circle_column_sum ts k (Shapes ts k).left
  rw [ite_eq_left (Or.inl rfl)] at hs
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑a,(Shapes ts k).index a (Shapes ts k).left)≠0)
  have hb : 0<(Shapes ts k).index a (Shapes ts k).right := by
    have he : (Shapes ts k).index a (Shapes ts k).left=(Shapes ts k).index a (Shapes ts k).right := Cactus.encode_boundarySymmetric (ts k) a.val
    omega
  refine ⟨a,Nat.pos_of_ne_zero ha,hb,?_⟩
  by_contra! small
  obtain ⟨hrow0,hleft0,hright0⟩ := small
  let A : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,a,(Shapes ts k).left⟩,⟨0,Nat.pos_of_ne_zero ha⟩⟩
  let B : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,a,(Shapes ts k).right⟩,⟨0,hb⟩⟩
  let R := chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,a⟩))
  have left : chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,(Shapes ts k).left⟩))=R :=
    (chainSlot_regular_groups h W A _ (Or.inr rfl) (Nat.le_of_lt_succ hleft0)).trans
      (chainSlot_regular_groups h W A _ (Or.inl rfl) (Nat.le_of_lt_succ hrow0)).symm
  have right : chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,(Shapes ts k).right⟩))=R :=
    (chainSlot_regular_groups h W B _ (Or.inr rfl) (Nat.le_of_lt_succ hright0)).trans
      (chainSlot_regular_groups h W B _ (Or.inl rfl) (Nat.le_of_lt_succ hrow0)).symm
  let g := horizontalChainGroup (n:=n) flip
  have hrow : g k∈R := (mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩
  have hleft : g l∈R := by
    rw [←left]
    apply (mem_vertexGroups ..).mpr
    refine ⟨⟨l,(Shapes ts l).right⟩,?_,rfl⟩
    cases hl
    exact Quotient.sound (p.trace_boundary l)
  have hright : g r∈R := by
    rw [←right]
    exact hr ▸ (boundary_occurrence_neighbor p flip k).2
  have hc : ({g k,g l,g r}:Finset (Fin c × Bool))⊆R :=
    Finset.insert_subset hrow (Finset.insert_subset hleft (Finset.singleton_subset_iff.mpr hright))
  have HH := Finset.card_le_card hc
  have hsize : R.card≤2 := by dsimp only [R];omega
  simp [g,hL.symm,hR.symm,hLR] at HH
  omega

/-- If the only possible exceptional vertex of a group is a leaf with
a specified unique neighbor, the two-group label set is constant on
all other vertices. -/
theorem regular_part_of_single_leaf {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (u : Fin c × Bool) (e q : ChainGroupVertex (p:=p) flip u) (hne : e≠q)
    (small : ∀x : ChainGroupVertex (p:=p) flip u,x≠e → (chainVertexGroups flip x.val).card≤2)
    (leaf : ∀x,ChainGroupAdjacent flip u e x → x=q)
    (x : ChainGroupVertex (p:=p) flip u) (hx : x≠e) :
    chainVertexGroups flip x.val=chainVertexGroups flip q.val := by
  let color (a : ChainGroupVertex (p:=p) flip u) := if a=e then chainVertexGroups flip q.val else chainVertexGroups flip a.val
  have same {a b} (ab : ChainGroupAdjacent flip u a b) : color a=color b := by
    by_cases ha : a=e
    · subst a
      obtain rfl := leaf b ab
      simp only [color,ite_true,ite_eq_right hne.symm]
    by_cases hb : b=e
    · subst b
      obtain rfl := leaf a (chainGroupAdjacent_symm flip u ab)
      simp only [color,ite_true,ite_eq_right hne.symm]
    obtain ⟨slot,_,edge⟩ := ab
    simp only [color,ite_eq_right ha,ite_eq_right hb]
    exact chain_component_same_groups h W (Relation.ReflTransGen.single ⟨small _ ha,small _ hb,slot,edge⟩)
  obtain ⟨r,hr⟩ := chainGroup_connected (p:=p) flip u
  have constant (a) : color r=color a := by
    have path := hr a
    induction path with
    | refl => rfl
    | tail _ adj ih => exact ih.trans (same adj)
  have H := (constant x).symm.trans (constant q)
  simpa only [color,ite_eq_right hx,ite_eq_right hne.symm] using H

private theorem source_position_unique {c n : ℕ} (flip : Fin c → Bool) {a b : Fin (c*(n+2))} {i : Fin c}
    (ha : horizontalChainGroup flip a=(i,true)) (hb : horizontalChainGroup flip b=(i,true)) : a=b := by
  obtain ⟨⟨j,x⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨l,y⟩,rfl⟩ := finProdFinEquiv.surjective b
  simp only [horizontalChainGroup,Equiv.symm_apply_apply] at ha hb
  obtain ⟨hj,hx⟩ := Prod.mk.inj ha
  obtain ⟨hl,hy⟩ := Prod.mk.inj hb
  subst j
  subst l
  have hx' := of_decide_eq_true hx
  have hy' := of_decide_eq_true hy
  have eq : x=y := by
    cases hf : flip i
    · simp only [hf,Bool.false_eq_true,ite_false] at hx' hy'
      exact hx'.trans hy'.symm
    · simp only [hf,ite_true] at hx' hy'
      exact Fin.rev_injective (hx'.trans hy'.symm)
  rw [eq]

/-- An encoded source boundary remains a degree-one vertex within its
own group after all physical Wick identifications. -/
theorem source_boundary_unique_neighbor {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (flip : Fin c → Bool) {k : Fin (c*(n+2))} {i : Fin c}
    (hk : horizontalChainGroup flip k=(i,true)) (b : Fin (Shapes ts k).circles) (hb : b=(Shapes ts k).left ∨ b=(Shapes ts k).right) :
    let e : ChainGroupVertex (p:=p) flip (i,true) := ⟨.inr (Quotient.mk p.circle ⟨k,b⟩),(mem_vertexGroups ..).mpr ⟨_,rfl,hk⟩⟩
    ∃q : ChainGroupVertex (p:=p) flip (i,true), e≠q ∧ ∀x,ChainGroupAdjacent flip (i,true) e x → x=q := by
  intro e
  have hs := encoded_circle_column_sum ts k b
  rw [ite_eq_left hb] at hs
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑a,(Shapes ts k).index a b)≠0)
  let q : ChainGroupVertex (p:=p) flip (i,true) := ⟨.inl (Quotient.mk p.square ⟨k,a⟩),(mem_vertexGroups ..).mpr ⟨_,rfl,hk⟩⟩
  refine ⟨q,(by intro he;have := congrArg Subtype.val he;cases this),?_⟩
  rintro x ⟨⟨⟨j,r,t⟩,s⟩,hg,hedge⟩
  have eqj : j=k := source_position_unique flip hg hk
  subst j
  rcases hedge with ⟨bad,_⟩ | ⟨hr,ht⟩
  · cases bad
  have bt := p.circle_injective _ _ _ (Quotient.exact (Sum.inr.inj ht))
  change b=t at bt
  subst t
  have ra : r=a := by
    by_contra hne
    have both := Finset.sum_le_sum_of_subset_of_nonneg (s:=({r,a}:Finset _)) (t:=Finset.univ)
      (f:=fun j => (Shapes ts k).index j b) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne,hs] at both
    have hr : 0<(Shapes ts k).index r b := s.val.zero_le.trans_lt s.isLt
    exact (Nat.not_lt_of_ge both) (show 1<(Shapes ts k).index r b+(Shapes ts k).index a b by omega)
  subst r
  exact Subtype.ext hr

open private mapRow mapRow_group from graph.polynomial.horizontal.chain

/-- On either native centering choice the source and full tail share
a second physical row or column besides their obligatory common boundary. -/
theorem source_tail_extra_vertex {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (i : Fin c) :
    ∃v : ChainGroupVertex (p:=p) flip (i,true),(i,false)∈chainVertexGroups flip v.val ∧
      v.val≠.inr (horizontalSourceCircleClasses h i (horizontalSourceShape ts flip i).toShape.right) := by
  let σ := horizontalSourceShape ts flip i
  let τ := horizontalTailShapes ts flip i
  let R := mapRow ts flip i
  let B := fun x : HorizontalCopyCircle ts flip i => horizontalCopyCircleEquiv ts flip ⟨i,x⟩
  let sq := fun x y => p.square.r (R x) (R y)
  let ci := fun x y => p.circle.r (B x) (B y)
  have ker : HorizontalJoin.headRelationKernel σ τ sq ci := (h i).1
  have nonfresh : HorizontalJoin.headRelationNonfresh σ τ sq ci := by
    have sec := (h i).2
    cases he : C i
    · simp only [he,Bool.false_eq_true,ite_false] at sec
      exact sec.1
    · simp only [he,ite_true] at sec
      obtain ⟨e,er,_⟩ := sec
      let a : Fin σ.toShape.squares := ⟨0,(by
        change 0<(Cactus.encode _).squares
        rw [Cactus.encode_squares];exact DerivationTree.cost_pos _)⟩
      exact Or.inl ⟨0,a,e.square a,er a⟩
  rcases nonfresh with ⟨j,a,b,he⟩ | ⟨j,a,b,he,hbad⟩
  · let v : ChainVertex p := .inl (Quotient.mk p.square (R ⟨0,a⟩))
    have hsource : (i,true)∈chainVertexGroups flip v := (mem_vertexGroups ..).mpr
      ⟨R ⟨0,a⟩,rfl,mapRow_group ..⟩
    refine ⟨⟨v,hsource⟩,(mem_vertexGroups ..).mpr ⟨R ⟨j.succ,b⟩,(Quotient.sound he).symm,?_⟩,by simp [v]⟩
    simpa only [Fin.succ_ne_zero,decide_false] using mapRow_group ts flip i ⟨j.succ,b⟩
  · let v : ChainVertex p := .inr (horizontalSourceCircleClasses h i a)
    have hsource : (i,true)∈chainVertexGroups flip v := (mem_vertexGroups ..).mpr
      ⟨B ⟨0,a⟩,rfl,horizontalCopyCircle_group ..⟩
    refine ⟨⟨v,hsource⟩,(mem_vertexGroups ..).mpr ⟨B ⟨j.succ,b⟩,(Quotient.sound he).symm,?_⟩,?_⟩
    · simpa only [Fin.succ_ne_zero,decide_false] using horizontalCopyCircle_group ts flip i ⟨j.succ,b⟩
    · intro neq
      have har : a=σ.toShape.right := (horizontalSourceCircleClasses h i).injective (Sum.inr.inj neq)
      subst a
      have eq₁ := Quotient.sound he
      have eq₂ := Quotient.sound ker.2
      have ee := (ker.1.2 ⟨j,b⟩ ⟨0,(τ 0).toShape.left⟩).mp (Quotient.exact (eq₁.symm.trans eq₂))
      change (HorizontalChainGeometry.actualEmbedding (n+1) τ j).circle b=
        (HorizontalChainGeometry.actualEmbedding (n+1) τ 0).circle (τ 0).toShape.left at ee
      rw [HorizontalChainGeometry.actual_zero_left] at ee
      have H := (HorizontalJoin.actual_circle_left_iff n τ j b).mp ee
      exact hbad.elim (fun hh => hh rfl) (fun hh => hh.elim (fun hj => hj H.1) (fun hb => hb H.2))

/-- If a source has only one possible exceptional vertex, at one of its
boundary columns, every one of its physical Wick slots has its mate in
the same copy's full tail. -/
theorem source_single_boundary_partner {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    {k : Fin (c*(n+2))} {i : Fin c} (hk : horizontalChainGroup flip k=(i,true))
    (b : Fin (Shapes ts k).circles) (hb : b=(Shapes ts k).left ∨ b=(Shapes ts k).right)
    (small : ∀ x : ChainGroupVertex (p:=p) flip (i,true),x.val≠.inr (Quotient.mk p.circle ⟨k,b⟩) →
      (chainVertexGroups flip x.val).card≤2) :
    ∀s : FourierSlotOccurrence (Shapes ts),chainSlotGroup flip s=(i,true) → chainSlotGroup flip (W.mate s)=(i,false) := by
  let e : ChainGroupVertex (p:=p) flip (i,true) := ⟨.inr (Quotient.mk p.circle ⟨k,b⟩),(mem_vertexGroups ..).mpr ⟨_,rfl,hk⟩⟩
  obtain ⟨q,heq,leaf⟩ := source_boundary_unique_neighbor (p:=p) flip hk b hb
  have regular (x) (hx : x≠e) := regular_part_of_single_leaf h W (i,true) e q heq
    (fun a ha => small a (fun he => ha (Subtype.ext he))) leaf x hx
  let Z := horizontalSourceCircleClasses h i (horizontalSourceShape ts flip i).toShape.right
  have hm0 : (i,true)∈chainVertexGroups (p:=p) flip (.inr Z) :=
    (mem_vertexGroups ..).mpr ⟨_,rfl,horizontalCopyCircle_group ..⟩
  have hm1 : (i,false)∈chainVertexGroups (p:=p) flip (.inr Z) := by
    let τ := horizontalTailShapes ts flip i
    apply (mem_vertexGroups ..).mpr
    refine ⟨horizontalCopyCircleEquiv ts flip ⟨i,⟨(0 : Fin (n+1)).succ,(τ 0).toShape.left⟩⟩,?_,?_⟩
    · exact (Quotient.sound (h i).1.2).symm
    · simpa only [Fin.succ_ne_zero,decide_false] using
        horizontalCopyCircle_group ts flip i ⟨(0 : Fin (n+1)).succ,(τ 0).toShape.left⟩
  let first : ChainGroupVertex (p:=p) flip (i,true) := ⟨.inr Z,hm0⟩
  obtain ⟨extra,hm2,hdist⟩ := source_tail_extra_vertex h i
  have hq : (i,false)∈chainVertexGroups flip q.val := by
    by_cases he : first=e
    · have hne : extra≠e := fun hh => hdist (congrArg Subtype.val (hh.trans he.symm))
      rw [←regular extra hne]
      exact hm2
    · rw [←regular first he]
      exact hm1
  intro s hs
  let row : ChainGroupVertex (p:=p) flip (i,true) := ⟨.inl (chainRow s),(mem_vertexGroups ..).mpr ⟨_,rfl,hs⟩⟩
  have hr : row.val≠e.val := by simp [row,e]
  have hmem : (i,false)∈chainVertexGroups flip row.val := by rw [regular row (fun hh => hr (congrArg Subtype.val hh))];exact hq
  rw [chainSlot_regular_groups h W s row.val (Or.inl rfl) (small row hr),hs] at hmem
  exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left (by simp))).symm

/-- If every source row is ordinary and paired to the own tail, its entire
physical Hermite table is the restriction of that tail's table to the
source row labels. This holds for row multiplicities one and two. -/
theorem source_table_row_restriction_to {n d m : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4) (g : Fin 4 × Bool)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (small : ∀s,(i,true)∈chainVertexGroups flip (.inl s : ChainVertex p) →
      (chainVertexGroups flip (.inl s : ChainVertex p)).card≤2)
    (partner : ∀s : FourierSlotOccurrence (Shapes ts),chainSlotGroup flip s=(i,true) → chainSlotGroup flip (W.mate s)=g) :
    ∀ r c,physicalTable h (i,true) rs cs r c =
      if (i,true)∈physicalRowGroups flip rs r then physicalTable h g rs cs r c else 0 := by
  intro r c
  by_cases hm : (i,true)∈physicalRowGroups flip rs r
  · rw [ite_eq_left hm]
    by_cases hR : r∈Set.range rs
    · obtain ⟨s,rfl⟩ := hR
      by_cases hC : c∈Set.range cs
      · obtain ⟨t,rfl⟩ := hC
        rw [physicalRowGroups_on] at hm
        obtain ⟨⟨k,a⟩,hs,hg⟩ := (mem_vertexGroups ..).mp hm
        obtain ⟨b,hb⟩ := Cactus.encode_square_not_isolated (ts k) a
        let x : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,a,b⟩,⟨0,Nat.pos_of_ne_zero hb⟩⟩
        have hpair := chainSlot_regular_groups h W x (.inl s : ChainVertex p)
          (Or.inl (congrArg Sum.inl hs.symm)) (small s hm)
        rw [partner x hg,show chainSlotGroup flip x=(i,true) from hg] at hpair
        have H := Nat.card_congr (chain_coordinate_slot_equiv h W (i,true) g s t hpair)
        apply Fin.ext
        rw [physicalTable_on,physicalTable_on]
        have h₁ := Nat.card_congr (chainTableSlotEquiv flip (s,t) (i,true))
        have h₂ := Nat.card_congr (chainTableSlotEquiv flip (s,t) g)
        exact h₁.trans (H.trans h₂.symm)
      · rw [physicalTable_off h _ _ _ (Or.inr hC),physicalTable_off h _ _ _ (Or.inr hC)]
    · rw [physicalTable_off h _ _ _ (Or.inl hR),physicalTable_off h _ _ _ (Or.inl hR)]
  · rw [ite_eq_right hm]
    by_contra hn
    exact hm (physicalTable_active h _ rs cs hn).1

theorem source_table_row_restriction {n d m : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (small : ∀s,(i,true)∈chainVertexGroups flip (.inl s : ChainVertex p) →
      (chainVertexGroups flip (.inl s : ChainVertex p)).card≤2)
    (partner : ∀s : FourierSlotOccurrence (Shapes ts),chainSlotGroup flip s=(i,true) → chainSlotGroup flip (W.mate s)=(i,false)) :
    ∀ r c,physicalTable h (i,true) rs cs r c =
      if (i,true)∈physicalRowGroups flip rs r then physicalTable h (i,false) rs cs r c else 0 := source_table_row_restriction_to h W i (i,false) rs cs small partner

open private mapRow mapRow_group mapRow_covers mapRow_block localRow from graph.polynomial.horizontal.chain

/-- If the source backtracks and every one of its physical rows has
at most two groups, the complete native source/first pair is Wick-isolated.
This tests the mate of every original slot in the literal centering filter. -/
theorem backtracking_pair_isolated_of_regular_rows {c n : ℕ}
    {ts : Fin (c*(n+2)) → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    {C flip : Fin c → Bool} (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (i : Fin c) (hb : ∃e : BipartiteShape.Iso (horizontalSourceShape ts flip i).toShape.transpose (horizontalTailShapes ts flip i 0).toShape,
      ∀a,p.square.r (mapRow ts flip i ⟨0,a⟩) (mapRow ts flip i ⟨1,e.square a⟩))
    (small : ∀s,(i,true)∈chainVertexGroups flip (.inl s : ChainVertex p) →
      (chainVertexGroups flip (.inl s : ChainVertex p)).card≤2) :
    (i,none)∈wickIsolatedCopies (uniformBlockGroup (fun j => orientedGroup headPairGroup (flip j))) W := by
  obtain ⟨e,er⟩ := hb
  let S := horizontalSourceShape ts flip i
  let source (a : Fin S.toShape.squares) := mapRow ts flip i ⟨0,a⟩
  let first (a : Fin S.toShape.squares) := mapRow ts flip i ⟨1,e.square a⟩
  have gs (a) : horizontalChainGroup flip (source a).1=(i,true) := by
    simpa only [decide_true] using mapRow_group ts flip i ⟨0,a⟩
  have gf (a) : horizontalChainGroup flip (first a).1=(i,false) := by
    have hne : (1:Fin (n+2))≠0 := by
      intro e
      have h := congrArg Fin.val e
      change 1%(n+2)=0 at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      contradiction
    simpa only [hne,decide_false] using mapRow_group ts flip i ⟨1,e.square a⟩
  let gp := uniformBlockGroup (fun j => orientedGroup (headPairGroup (n:=n)) (flip j))
  have val (j) (a : localRow ts flip j) : gp (mapRow ts flip j a).1=(j,headPairGroup a.1) := by
    rw [mapRow_block]
    change uniformBlockGroup _ _=_
    rw [uniformBlockGroup_place]
    cases hflip : flip j <;> simp [orientedGroup,hflip]
  have rootEq (a) : Quotient.mk p.square (source a)=Quotient.mk p.square (first a) := Quotient.sound (er a)
  have rows (u : SquareOccurrence (Shapes ts)) : gp u.1=(i,none) ↔
      ∃a,Quotient.mk p.square u=Quotient.mk p.square (source a) := by
    constructor
    · obtain ⟨j,⟨k,a⟩,rfl⟩ := mapRow_covers ts flip u
      rw [val]
      intro he
      obtain ⟨rfl,hk⟩ := Prod.mk.inj he
      rcases (headPairGroup_none_iff k).mp hk with rfl | rfl
      · exact ⟨a,rfl⟩
      · obtain ⟨s,rfl⟩ := e.square.surjective a
        exact ⟨s,(rootEq s).symm⟩
    · rintro ⟨a,he⟩
      let q := Quotient.mk p.square (source a)
      let T := chainVertexGroups (p:=p) flip (.inl q)
      have src : (i,true)∈T := (mem_vertexGroups ..).mpr ⟨source a,rfl,gs a⟩
      have fst : (i,false)∈T := (mem_vertexGroups ..).mpr ⟨first a,(rootEq a).symm,gf a⟩
      have le : T.card≤2 := small q src
      have sets : ({(i,true),(i,false)} : Finset _) = T := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset src (Finset.singleton_subset_iff.mpr fst))
        simpa using le
      have mem : horizontalChainGroup flip u.1∈T := (mem_vertexGroups ..).mpr ⟨u,he,rfl⟩
      rw [←sets,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with hx | hx
      · have ue := recoveredPatternSector_chain_row h u (source a) (hx.trans (gs a).symm) he
        rw [ue]
        exact val i ⟨0,a⟩
      · have ue := recoveredPatternSector_chain_row h u (first a) (hx.trans (gf a).symm) (he.trans (rootEq a))
        rw [ue]
        exact val i ⟨1,e.square a⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := (rows ⟨x.1.1,x.1.2.1⟩).mp hx
  exact (rows ⟨(W.mate x).1.1,(W.mate x).1.2.1⟩).mpr ⟨a,(W.mate_square_class x).trans ha⟩

open private slot_groups from graph.polynomial.horizontal.chain_pairs

/-- Along a native slot the group membership of a regular endpoint
propagates to its other endpoint. -/
theorem regular_membership_subset {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    {u : Fin c × Bool} {x y : ChainGroupVertex (p:=p) flip u}
    (adj : ChainGroupAdjacent flip u x y) (hs : (chainVertexGroups flip x.val).card≤2) :
    chainVertexGroups flip x.val⊆chainVertexGroups flip y.val := by
  obtain ⟨v,_,edge⟩ := adj
  have hm := slot_groups (p:=p) (flip:=flip) (W.mate v)
  have hv := slot_groups (p:=p) (flip:=flip) v
  have hs' : chainRow (p:=p) (W.mate v)=chainRow v := W.mate_square_class v
  have hc' : chainColumn (p:=p) (W.mate v)=chainColumn v := W.mate_circle_class v
  rw [hs',hc'] at hm
  rcases edge with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [chainSlot_regular_groups h W v _ (Or.inl hx) hs,hy]
    exact Finset.insert_subset hv.2 (Finset.singleton_subset_iff.mpr hm.2)
  · rw [chainSlot_regular_groups h W v _ (Or.inr hy) hs,hx]
    exact Finset.insert_subset hv.1 (Finset.singleton_subset_iff.mpr hm.1)

/-- A color occurring anywhere in a connected native group occurs at its
sole exceptional vertex. The Wick partner transports it to the other end
of each slot until the exceptional vertex is reached. -/
theorem single_exception_contains_all_partners {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (g u : Fin c × Bool)
    (e : ChainGroupVertex (p:=p) flip u)
    (small : ∀x : ChainGroupVertex (p:=p) flip u,x≠e → (chainVertexGroups flip x.val).card≤2)
    (a : ChainGroupVertex (p:=p) flip u) (ha : g∈chainVertexGroups flip a.val) :
    g∈chainVertexGroups flip e.val := by
  have step {x y : ChainGroupVertex (p:=p) flip u} (adj : ChainGroupAdjacent flip u x y)
      (hs : (chainVertexGroups flip x.val).card≤2) := regular_membership_subset h W adj hs
  by_contra absent
  have same {x y : ChainGroupVertex (p:=p) flip u} (adj : ChainGroupAdjacent flip u x y) :
      g∈chainVertexGroups flip x.val ↔ g∈chainVertexGroups flip y.val := by
    constructor
    · intro hx
      by_cases he : x=e
      · exact (absent (he ▸ hx)).elim
      · exact step adj (small x he) hx
    · intro hy
      by_cases he : y=e
      · exact (absent (he ▸ hy)).elim
      · exact step (chainGroupAdjacent_symm flip u adj) (small y he) hy
  obtain ⟨r,connected⟩ := chainGroup_connected (p:=p) flip u
  have all (v : ChainGroupVertex (p:=p) flip u) : g∈chainVertexGroups flip r.val ↔ g∈chainVertexGroups flip v.val := by
    have path := connected v
    induction path with
    | refl => rfl
    | tail _ he ih => exact ih.trans (same he)
  exact absent ((all e).mp ((all a).mpr ha))

/-- In a single native tree with ordinary physical rows, changing Wick
partners forces two different exceptional interior columns of that tree.
Encoded boundary columns are excluded because each is attached to a
single distinguished row. -/
theorem two_interior_contacts_of_partner_change {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (k : Fin (c*(n+2)))
    (g : Fin c × Bool)
    (small : ∀a : Fin (Shapes ts k).squares,(chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,a⟩))).card≤2)
    (a b : Fin (Shapes ts k).squares)
    (ha : g∈chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,a⟩)))
    (hb : g∉chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,b⟩))) :
    ∃x y : Fin (Shapes ts k).circles,x≠y ∧
      (x≠(Shapes ts k).left ∧ x≠(Shapes ts k).right ∧
        3≤(chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,x⟩))).card) ∧
      (y≠(Shapes ts k).left ∧ y≠(Shapes ts k).right ∧
        3≤(chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,y⟩))).card) := by
  let T := Shapes ts k
  let R (v : Fin T.squares) := chainVertexGroups (p:=p) flip (.inl (Quotient.mk p.square ⟨k,v⟩))
  let D (v : Fin T.circles) := chainVertexGroups (p:=p) flip (.inr (Quotient.mk p.circle ⟨k,v⟩))
  let color (v : Fin T.squares) (_ : Fin T.circles) := decide (g∈R v)
  obtain ⟨u,hu⟩ := Cactus.encode_square_not_isolated (ts k) a
  obtain ⟨v,hv⟩ := Cactus.encode_square_not_isolated (ts k) b
  have yes : g∈R a := ha
  have no : g∉R b := hb
  have sep := CactusSeparatorProof.cactus_two_color_separator (ts k) color
    ⟨a,u,b,v,Nat.pos_of_ne_zero hu,Nat.pos_of_ne_zero hv,by simp [color,yes,no]⟩
  have zero : Finset.univ.filter (CactusSeparatorProof.SquareMixed T color)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    rintro v _ ⟨x,y,_,_,bad⟩
    exact bad rfl
  change 2*(Finset.univ.filter (CactusSeparatorProof.SquareMixed T color)).card+
    (Finset.univ.filter (CactusSeparatorProof.CircleMixed T color)).card≥2 at sep
  rw [zero,Finset.card_empty,mul_zero,zero_add] at sep
  have each {u : Fin T.circles} (hh : CactusSeparatorProof.CircleMixed T color u) :
      u≠T.left ∧ u≠T.right ∧ 3≤(D u).card := by
    obtain ⟨r,s,hr,hs,hne⟩ := hh
    have rs : r≠s := by rintro rfl;exact hne rfl
    have dif : R r≠R s := by intro he;apply hne;dsimp only [color];rw [he]
    have not_boundary (hb : u=T.left ∨ u=T.right) : False := by
      have sum := encoded_circle_column_sum ts k u
      rw [ite_eq_left hb] at sum
      have both := Finset.sum_le_sum_of_subset_of_nonneg (s:=({r,s}:Finset _)) (t:=Finset.univ)
        (f:=fun a => T.index a u) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair rs,sum] at both
      change 0< T.index r u at hr
      change 0< T.index s u at hs
      omega
    refine ⟨fun he => not_boundary (Or.inl he),fun he => not_boundary (Or.inr he),?_⟩
    by_contra! low
    have same (r' : Fin T.squares) (hh : 0< T.index r' u) : R r'=D u := by
      let x : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r',u⟩,⟨0,hh⟩⟩
      exact (chainSlot_regular_groups h W x _ (Or.inl rfl) (small r')).trans
        (chainSlot_regular_groups h W x _ (Or.inr rfl) (Nat.le_of_lt_succ low)).symm
    exact dif ((same r hr).trans (same s hs).symm)
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp sep
  exact ⟨x,y,ne,each (Finset.mem_filter.mp hx).2,each (Finset.mem_filter.mp hy).2⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof
