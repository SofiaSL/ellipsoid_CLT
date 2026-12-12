import roadmap.critical_first_paired_shape

/-! # Gluing a mutually paired ear back into the original minimum word

A trace seam crosses from the two paired copies into the other six. The
sole shared column is its column class. Thus the paired and complementary
restrictions determine the original pattern uniquely. Inside the pair,
the row and column isomorphisms of the two destination trees reconstruct
the two equivalence relations on the actual occurrences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private mem_copySupport from roadmap.critical_first_regular_ears
open private liftRow liftCol projectedName pairBlock dest masks_rows address_complete
  Addr Masks from roadmap.critical_first_paired_shape

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
private abbrev Pat := TraceOverlapPattern (T w)
private abbrev Slot := FourierSlotOccurrence (T w)

private def inside (e v : Fin 8) (k : Pos) : Prop := copyOf k = e ∨ copyOf k = v

private theorem pair_has_exit : ∀ e v : Fin 8, ∃ k : Pos, inside e v k ∧ ¬ inside e v (nextIndex k) := by
  unfold inside
  decide

/-- Both equivalence relations restricted to a specified set of word positions. -/
def firstPatternRestriction {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (I : Pos → Prop) :=
  (Setoid.comap (Subtype.val : {a : SquareOccurrence (Shapes ts) // I a.1} → _) p.square,
   Setoid.comap (Subtype.val : {a : CircleOccurrence (Shapes ts) // I a.1} → _) p.circle)

/-- A mutually paired ear whose single high-degree column separates it
from the complement; membership is independent of a choice of witness. -/
def FirstSeparatedEar (p : Pat w) (e v : Fin 8) : Prop :=
  p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val) ∧
  (∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) ∧
  v ≠ e ∧ ∃ W : OverlapWickWitness p,
    (∀ a : Slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) ∧
    (∀ a : Slot w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) ∧
    ∃ x : Quotient p.circle, ∀ y, e ∈ classCopies p.circle (fun a => copyOf a.1) y →
      2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x

/-- A row-disjoint minimum whose slots on two specified copies are
reciprocally paired. Other columns may be shared with exterior copies. -/
def FirstReciprocalCopies (p : Pat w) (e v : Fin 8) : Prop :=
  p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val) ∧
  (∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) ∧
  v ≠ e ∧ ∃ W : OverlapWickWitness p,
    (∀ a : Slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) ∧
    (∀ a : Slot w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e)

/-- A full reciprocal pair whose two member copies each have disjoint
rows. Other copies may have arbitrary internal row identifications. -/
def FirstLocallyReciprocalCopies (p : Pat w) (e v : Fin 8) : Prop :=
  p ∈ minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val) ∧
  FirstCopyDisjointRows p e ∧ FirstCopyDisjointRows p v ∧ v≠e ∧ ∃ W : OverlapWickWitness p,
    (∀ a : Slot w, copyOf a.1.1=e → copyOf (W.mate a).1.1=v) ∧
    (∀ a : Slot w, copyOf a.1.1=v → copyOf (W.mate a).1.1=e)

theorem first_local_reciprocal_of_global {p : Pat w} {e v : Fin 8} (h : FirstReciprocalCopies w p e v) :
    FirstLocallyReciprocalCopies w p e v :=
  ⟨h.1,firstCopyDisjointRows_of_all h.2.1 e,firstCopyDisjointRows_of_all h.2.1 v,h.2.2⟩

private theorem ear_reciprocal {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    FirstReciprocalCopies w p e v := by
  obtain ⟨hp,hr,hv,W,hs,hb,_⟩ := h
  exact ⟨hp,hr,hv,W,hs,hb⟩

private theorem cross_separation {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v)
    (k : Pos) (hin : inside e v k) (hout : ¬inside e v (nextIndex k)) :
    (∀ (a b : SquareOccurrence (T w)), inside e v a.1 → ¬ inside e v b.1 → ¬p.square.r a b) ∧
    ∀ (a b : CircleOccurrence (T w)), inside e v a.1 → ¬ inside e v b.1 →
      (p.circle.r a b ↔ p.circle.r a ⟨k,(T w k).right⟩ ∧
        p.circle.r ⟨nextIndex k,(T w (nextIndex k)).left⟩ b) := by
  obtain ⟨hp,_,hv,W,send,back,x,hx⟩ := h
  obtain ⟨sq,cl⟩ := first_single_branch_pair_separation w p W hp e v hv send back x hx
  have support {α : Type} (r : Setoid α) (block : α → Pos) (a b : α)
      (ha : inside e v (block a)) (hb : ¬inside e v (block b)) (hr : r.r a b) :
      let y := Quotient.mk r a
      (e ∈ classCopies r (fun z => copyOf (block z)) y ∨ v ∈ classCopies r (fun z => copyOf (block z)) y) ∧
        classCopies r (fun z => copyOf (block z)) y ≠ {e,v} := by
    intro y
    have hma := mem_copySupport r block a
    have hmb := mem_copySupport r block b
    rw [←Quotient.sound hr] at hmb
    constructor
    · exact ha.elim (fun he => Or.inl (he ▸ hma)) (fun he => Or.inr (he ▸ hma))
    · intro eq
      change copyOf (block b) ∈ classCopies r (fun z => copyOf (block z)) y at hmb
      rw [eq] at hmb
      exact hb (by simpa only [inside,Finset.mem_insert,Finset.mem_singleton] using hmb)
  have pin (a b : CircleOccurrence (T w)) (ha : inside e v a.1) (hb : ¬inside e v b.1) (hr : p.circle.r a b) :
      Quotient.mk p.circle a = x := by
    have s := support p.circle Sigma.fst a b ha hb hr
    by_contra hn
    exact s.2 (cl _ hn s.1)
  constructor
  · intro a b ha hb hr
    have s := support p.square Sigma.fst a b ha hb hr
    exact s.2 (sq _ s.1)
  · intro a b ha hb
    have seam := p.trace_boundary k
    constructor
    · intro hr
      have hl := Quotient.exact ((pin a b ha hb hr).trans (pin _ _ hin hout seam).symm)
      exact ⟨hl,p.circle.trans (p.circle.symm seam) (p.circle.trans (p.circle.symm hl) hr)⟩
    · rintro ⟨hl,hr⟩
      exact p.circle.trans hl (p.circle.trans seam hr)

private theorem rel_of_local {α : Type} {p q : Setoid α} {I : α → Prop}
    (h : Setoid.comap (Subtype.val : {x // I x} → α) p = Setoid.comap Subtype.val q)
    {a b} (ha : I a) (hb : I b) : p.r a b ↔ q.r a b :=
  Setoid.ext_iff.mp h ⟨a,ha⟩ ⟨b,hb⟩

private theorem rel_ext_sides {α : Type} {p q : Setoid α} (I : α → Prop)
    (within : ∀ a b, I a → I b → (p.r a b ↔ q.r a b))
    (outside : ∀ a b, ¬ I a → ¬ I b → (p.r a b ↔ q.r a b))
    (cross : ∀ a b, I a → ¬ I b → (p.r a b ↔ q.r a b)) : p = q := by
  apply Setoid.ext
  intro a b
  by_cases ha : I a <;> by_cases hb : I b
  · exact within a b ha hb
  · exact cross a b ha hb
  · exact ⟨fun h => q.symm ((cross b a hb ha).mp (p.symm h)), fun h => p.symm ((cross b a hb ha).mpr (q.symm h))⟩
  · exact outside a b ha hb

/-- Actual minimum patterns that agree on the paired four trees and on
the other twelve trees have only one possible gluing, with no free column
address. The trace boundary specifies the unique shared column class. -/
theorem first_pair_gluing_unique {p q : Pat w} {e v : Fin 8}
    (hp : FirstSeparatedEar w p e v) (hq : FirstSeparatedEar w q e v)
    (hi : firstPatternRestriction p (inside e v) = firstPatternRestriction q (inside e v))
    (ho : firstPatternRestriction p (fun k => ¬ inside e v k) = firstPatternRestriction q (fun k => ¬ inside e v k)) :
    p = q := by
  obtain ⟨k,hk,hk'⟩ := pair_has_exit e v
  obtain ⟨ps,pc⟩ := cross_separation w hp k hk hk'
  obtain ⟨qs,qc⟩ := cross_separation w hq k hk hk'
  have rows : p.square = q.square := rel_ext_sides (fun a => inside e v a.1)
    (fun _ _ ha hb => rel_of_local (congrArg Prod.fst hi) ha hb)
    (fun _ _ ha hb => rel_of_local (congrArg Prod.fst ho) ha hb)
    (fun a b ha hb => iff_of_false (ps a b ha hb) (qs a b ha hb))
  have cols : p.circle = q.circle := rel_ext_sides (fun a => inside e v a.1)
    (fun _ _ ha hb => rel_of_local (congrArg Prod.snd hi) ha hb)
    (fun _ _ ha hb => rel_of_local (congrArg Prod.snd ho) ha hb)
    (fun a b ha hb => by
      rw [pc a b ha hb,qc a b ha hb]
      exact and_congr (rel_of_local (congrArg Prod.snd hi) ha hk) (rel_of_local (congrArg Prod.snd ho) hk' hb))
  cases p
  cases q
  congr

section Internal
/-! ## Isomorphisms of the two destination trees -/

private abbrev SourceCode (ts : Fin 2 → DerivationTree) := Addr ts × Masks ts
private noncomputable abbrev Selected (ts : Fin 2 → DerivationTree) (c : SourceCode ts) (b : Bool) := firstLocalMaskRows ts c.2 b
private noncomputable abbrev Names (ts : Fin 2 → DerivationTree) (c : SourceCode ts) (b : Bool) :=
  firstInducedColumnNames ts (firstAddressColumnRel ts c.1) (Selected ts c b)
private abbrev Maps (ts : Fin 2 → DerivationTree) (c : SourceCode ts) (b : Bool) (t : DerivationTree) :=
  ((Selected ts c b : Type) ≃ Fin (Cactus.encode t).toShape.squares) ×
    (Fin (Cactus.encode t).toShape.circles ≃ (Names ts c b : Type))

private noncomputable abbrev indEntry (ts : Fin 2 → DerivationTree) (c : SourceCode ts) :=
  firstInducedIndex ts (firstAddressColumnRel ts c.1)

/-- Both bijections implementing an isomorphism, including its choice of
orientation of the boundary columns. -/
noncomputable def firstPairRealizers (ts : Fin 2 → DerivationTree) (c : SourceCode ts) (b : Bool) (t : DerivationTree) :
    Finset (Maps ts c b t) :=
  Finset.univ.filter fun m =>
    (∀ x d, indEntry ts c x.val (m.2 d).val = (Cactus.encode t).toShape.index (m.1 x) d) ∧
    ∀ d, (∑ x : Selected ts c b, indEntry ts c x.val (m.2 d).val) = 1 ↔
      d = (Cactus.encode t).toShape.left ∨ d = (Cactus.encode t).toShape.right

open private isoTargetEquiv from graph.backtrack_leading_covariance

/-- One realizable code admits at most two times the rooted automorphism
count of its destination, including both boundary orientations. -/
theorem first_pair_realizers_card (ts : Fin 2 → DerivationTree) (c : SourceCode ts) (b : Bool) (t : DerivationTree) :
    (firstPairRealizers ts c b t).card ≤ 2*Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) := by
  let U := firstPairRealizers ts c b t
  let S := (Cactus.encode t).toShape
  rcases U.eq_empty_or_nonempty with hn | ⟨m,hm⟩
  · change U.card ≤ _; simp [hn]
  let K := (Equiv.Perm (Fin S.squares)) × (Equiv.Perm (Fin S.circles))
  let enc (n : Maps ts c b t) : K := (m.1.symm.trans n.1,m.2.trans n.2.symm)
  let fwd (I : BipartiteShape.Iso S S) : K := (I.square,I.circle)
  let rev (I : BipartiteShape.Iso S S.transpose) : K := (I.square,I.circle)
  have inj : Function.Injective enc := by
    intro n n' he
    apply Prod.ext
    · apply Equiv.ext
      intro a
      have h := congrArg (fun k : K => k.1 (m.1 a)) he
      simpa only [enc,Equiv.trans_apply,Equiv.symm_apply_apply] using h
    · apply Equiv.symm_bijective.injective
      apply Equiv.ext
      intro x
      have h := congrArg (fun k : K => k.2 (m.2.symm x)) he
      simpa only [enc,Equiv.trans_apply,Equiv.apply_symm_apply] using h
  have hsub : U.image enc ⊆ Finset.univ.image fwd ∪ Finset.univ.image rev := by
    rintro _ hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨me,mb⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨ne,nb⟩ := (Finset.mem_filter.mp hn).2
    let row := m.1.symm.trans n.1
    let col := m.2.trans n.2.symm
    have hc (d : Fin S.circles) : n.2 (col d) = m.2 d := n.2.apply_symm_apply _
    have edge (a : Fin S.squares) (d : Fin S.circles) : S.index (row a) (col d) = S.index a d := by
      calc _ = _ := (ne (m.1.symm a) (col d)).symm
           _ = _ := by rw [hc,me,m.1.apply_symm_apply]
    have boundary (d : Fin S.circles) (hd : d = S.left ∨ d = S.right) :
        col d = S.left ∨ col d = S.right := (nb (col d)).mp (by rw [hc]; exact (mb d).mpr hd)
    have hne : S.left ≠ S.right := fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
    have hdistinct := fun he => hne (col.injective he)
    rcases boundary S.left (.inl rfl) with hl | hl
    · have hr := (boundary S.right (.inr rfl)).resolve_left (fun h => hdistinct (hl.trans h.symm))
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨row,col,hl,hr,edge⟩,Finset.mem_univ _,rfl⟩)
    · have hr := (boundary S.right (.inr rfl)).resolve_right (fun h => hdistinct (hl.trans h.symm))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨row,col,hl,hr,edge⟩,Finset.mem_univ _,rfl⟩)
  have heq := Fintype.card_congr (isoTargetEquiv (τ:=S) ((Cactus.encode t).transposeIso (Cactus.encode_boundarySymmetric t)))
  change U.card ≤ 2*Fintype.card (BipartiteShape.Iso S S)
  calc _ = (U.image enc).card := (Finset.card_image_of_injective _ inj).symm
       _ ≤ _ := Finset.card_le_card hsub
       _ ≤ (Finset.univ.image fwd).card + (Finset.univ.image rev).card := Finset.card_union_le _ _
       _ ≤ Fintype.card (BipartiteShape.Iso S S) + Fintype.card (BipartiteShape.Iso S S.transpose) :=
         Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ) (Finset.card_image_le.trans_eq Finset.card_univ)
       _ = _ := by change Fintype.card (BipartiteShape.Iso S S) = Fintype.card (BipartiteShape.Iso S S.transpose) at heq; omega

private abbrev RealPair (e v : Fin 8) (c : SourceCode (firstSourceTrees w e)) :=
  Maps (firstSourceTrees w e) c true (w (copyFirstTree v)).val ×
  Maps (firstSourceTrees w e) c false (w (copySecondTree v)).val
private def readMaps {e v : Fin 8} {c : SourceCode (firstSourceTrees w e)} (m : RealPair w e v c)
    (b : Bool) : Maps (firstSourceTrees w e) c b (w (dest v b)).val :=
  match b with
  | true => m.1
  | false => m.2

private def Aligned (p : Pat w) (e v : Fin 8) (c : SourceCode (firstSourceTrees w e)) (m : RealPair w e v c) :=
  firstLocalColumnRel w p e = firstAddressColumnRel (firstSourceTrees w e) c.1 ∧
  ∀ b, let iso := readMaps w m b
    (∀ x, p.square.r (liftRow w e x.val) ⟨dest v b,iso.1 x⟩) ∧
    ∀ d, (iso.2 d).val = projectedName w p e ⟨dest v b,d⟩

/-- The compatible sublist of shape codes for a fixed source and destination. -/
noncomputable def firstCompatiblePairCodes (e v : Fin 8) :=
  (firstMutualShapeCodes w e).filter (fun c => ∀ b, firstShapeCodeRealizes (firstSourceTrees w e) c b (w (dest v b)).val)

private theorem aligned_exists {p : Pat w} {e v : Fin 8} (h : FirstLocallyReciprocalCopies w p e v) :
    ∃ c ∈ firstCompatiblePairCodes w e v, ∃ m : RealPair w e v c,
      (∀ b, readMaps w m b ∈ firstPairRealizers (firstSourceTrees w e) c b (w (dest v b)).val) ∧ Aligned w p e v c m := by
  obtain ⟨hp,de,dv,hv,W,send,back⟩ := h
  obtain ⟨z,_,hz⟩ := first_minimum_disjoint_copy_columns w p hp e de
  let B : Masks (firstSourceTrees w e) :=
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e))
  let c := (z,B)
  have hc := address_complete w p e z hz
  have hh (b : Bool) := first_mutual_induced_shape_aligned_on w p W hp e v de dv (Ne.symm hv) send back b
  have h (b : Bool) : ∃ m : Maps (firstSourceTrees w e) c b (w (dest v b)).val,
      m ∈ firstPairRealizers (firstSourceTrees w e) c b (w (dest v b)).val ∧
      (∀ x, p.square.r (liftRow w e x.val) ⟨dest v b,m.1 x⟩) ∧
      ∀ d, (m.2 d).val = projectedName w p e ⟨dest v b,d⟩ := by
    have h' := hh b
    dsimp only at h'
    rw [masks_rows w p W e v b,hc] at h'
    obtain ⟨row,col,hr,hc',he,hb⟩ := h'
    exact ⟨(row,col),Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hb⟩,hr,hc'⟩
  obtain ⟨m₁,hm₁,h₁⟩ := h true
  obtain ⟨m₂,hm₂,h₂⟩ := h false
  refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,first_mutual_tree_masks_cover_on w p W hp e v de dv send back⟩,?_⟩,
    (m₁,m₂),?_,hc,?_⟩
  · intro b
    obtain ⟨m,hm,_⟩ := h b
    exact ⟨m.1,m.2,(Finset.mem_filter.mp hm).2⟩
  · rintro (_|_) <;> assumption
  · rintro (_|_) <;> assumption

open private liftRow_surj from roadmap.critical_first_paired_shape
open private copy_eq_iff from roadmap.critical_first_copy_columns

private theorem liftCol_surj (e : Fin 8) (a : CircleOccurrence (T w)) (ha : copyOf a.1 = e) :
    ∃ x, liftCol w e x = a := by
  rcases a with ⟨k,s⟩
  obtain ⟨⟨u,i⟩,rfl⟩ := finProdFinEquiv.surjective k
  change copyOf (finProdFinEquiv (u,i) : Pos) = e at ha
  simp only [copyOf,Equiv.symm_apply_apply] at ha
  subst e
  exact ⟨⟨i,s⟩,rfl⟩

private theorem dest_cases {j : Pos} {v : Fin 8} (h : copyOf j = v) : ∃ b, j = dest v b := by
  rcases (copy_eq_iff j v).mp h with he|he
  · exact ⟨true,he⟩
  · exact ⟨false,he⟩

private theorem rows_in_copy {p : Pat w} {e : Fin 8} (disj : FirstCopyDisjointRows p e)
    (a b : SquareOccurrence (T w)) (ha : copyOf a.1=e) (hb : copyOf b.1=e) : p.square.r a b ↔ a=b := by
  refine ⟨fun h => ?_,fun h => h ▸ p.square.refl _⟩
  rcases a with ⟨k,s⟩
  rcases b with ⟨j,t⟩
  obtain rfl : k=j := disj _ _ h ha hb
  exact congrArg (Sigma.mk k) (p.square_injective _ _ _ h)

private theorem from_representatives {α β : Type} {p q : Setoid α} (I : α → Prop) (src : β → α)
    (eligible : ∀ a, I a → ∃ z, p.r (src z) a ∧ q.r (src z) a)
    (same : ∀ u v, p.r (src u) (src v) ↔ q.r (src u) (src v)) {a b} (ha : I a) (hb : I b) :
    p.r a b ↔ q.r a b := by
  obtain ⟨x,px,qx⟩ := eligible a ha
  obtain ⟨y,py,qy⟩ := eligible b hb
  exact ⟨fun h => q.trans (q.symm qx) (q.trans ((same x y).mp (p.trans px (p.trans h (p.symm py)))) qy),
    fun h => p.trans (p.symm px) (p.trans ((same x y).mpr (q.trans qx (q.trans h (q.symm qy)))) py)⟩

private theorem aligned_inside {p q : Pat w} {e v : Fin 8}
    (hp : FirstLocallyReciprocalCopies w p e v) (hq : FirstLocallyReciprocalCopies w q e v)
    {c : SourceCode (firstSourceTrees w e)} {m : RealPair w e v c}
    (ap : Aligned w p e v c m) (aq : Aligned w q e v c m) :
    firstPatternRestriction p (inside e v) = firstPatternRestriction q (inside e v) := by
  apply Prod.ext
  · apply Setoid.ext
    intro a b
    apply from_representatives (p:=p.square) (q:=q.square) (fun z => inside e v z.1) (liftRow w e) _ _ a.property b.property
    · rintro ⟨j,s⟩ (he|hv)
      · obtain ⟨x,hx⟩ := liftRow_surj w e ⟨j,s⟩ he
        exact ⟨x,hx ▸ p.square.refl _,hx ▸ q.square.refl _⟩
      · obtain ⟨i,rfl⟩ := dest_cases hv
        let row := (readMaps w m i).1
        obtain ⟨x,rfl⟩ := row.surjective s
        exact ⟨x.val,(ap.2 i).1 x,(aq.2 i).1 x⟩
    · intro x y
      have he (r) : copyOf (liftRow w e r).1=e := by simp [pairBlock,copyOf]
      exact (rows_in_copy w hp.2.1 _ _ (he x) (he y)).trans (rows_in_copy w hq.2.1 _ _ (he x) (he y)).symm
  · apply Setoid.ext
    intro a b
    apply from_representatives (p:=p.circle) (q:=q.circle) (fun z => inside e v z.1) (liftCol w e) _ _ a.property b.property
    · rintro ⟨j,d⟩ (he|hv)
      · obtain ⟨x,hx⟩ := liftCol_surj w e ⟨j,d⟩ he
        exact ⟨x,hx ▸ p.circle.refl _,hx ▸ q.circle.refl _⟩
      · obtain ⟨i,rfl⟩ := dest_cases hv
        let name := ((readMaps w m i).2 d).val
        have hn : name.Nonempty := by
          have hname := ((readMaps w m i).2 d).property
          obtain ⟨a,_,hh⟩ := Finset.mem_biUnion.mp hname
          obtain ⟨d',_,hcol⟩ := Finset.mem_image.mp hh
          refine ⟨⟨a.1,d'⟩,?_⟩
          change _ ∈ ((readMaps w m i).2 d).val
          rw [←hcol]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
        obtain ⟨z,hz⟩ := hn
        have get (r : Pat w) (ar : Aligned w r e v c m) : r.circle.r (liftCol w e z) ⟨dest v i,d⟩ := by
          have hh : z ∈ projectedName w r e ⟨dest v i,d⟩ := (ar.2 i).2 d ▸ hz
          exact (Finset.mem_filter.mp hh).2
        exact ⟨z,get p ap,get q aq⟩
    · intro x y
      change firstLocalColumnRel w p e x y ↔ firstLocalColumnRel w q e x y
      rw [ap.1,aq.1]

end Internal

section Counting
/-! ## Number of original-pattern extensions -/

/-- Original native patterns in one fiber of the outside restriction. -/
noncomputable def firstPairExtensions (e v : Fin 8) (base : Pat w) :=
  (minimumNativePatterns (q:=4) (n:=0) (fun i => (w i).val)).filter fun p =>
    FirstSeparatedEar w p e v ∧
      firstPatternRestriction p (fun k => ¬ inside e v k) = firstPatternRestriction base (fun k => ¬ inside e v k)

/-- A family distinguished by its restrictions to a reciprocal copy pair
has at most the number of compatible codes times the realizer multiplicity.
There is no restriction on intersections of the pair with exterior columns. -/
theorem first_local_reciprocal_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w) (e v : Fin 8)
    (props : ∀ a, FirstLocallyReciprocalCopies w (pat a) e v)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) =
      firstPatternRestriction (pat b) (inside e v) → a = b) :
    Fintype.card A ≤
      (firstCompatiblePairCodes w e v).card *
        (4*Fintype.card (BipartiteShape.Iso (T w (copyFirstTree v)) (T w (copyFirstTree v))) *
          Fintype.card (BipartiteShape.Iso (T w (copySecondTree v)) (T w (copySecondTree v)))) := by
  let C := firstCompatiblePairCodes w e v
  let U (c : C) (b : Bool) := firstPairRealizers (firstSourceTrees w e) c.val b (w (dest v b)).val
  have data (a : A) := aligned_exists w (props a)
  let code (a : A) : C := ⟨(data a).choose,(data a).choose_spec.1⟩
  let maps (a : A) : RealPair w e v (code a).val := (data a).choose_spec.2.choose
  have ok (a : A) : (∀ b, readMaps w (maps a) b ∈ U (code a) b) ∧ Aligned w (pat a) e v (code a).val (maps a) :=
    (data a).choose_spec.2.choose_spec
  let enc (a : A) : Σ c : C, ↥(U c true) × ↥(U c false) :=
    ⟨code a,⟨(maps a).1,(ok a).1 true⟩,⟨(maps a).2,(ok a).1 false⟩⟩
  have inj : Function.Injective enc := by
    intro a b h
    have align : Aligned w (pat b) e v (code a).val (maps a) := by
      let lift (u : Σ c : C, ↥(U c true) × ↥(U c false)) (p : Pat w) : Prop :=
        Aligned w p e v u.1.val (u.2.1.val,u.2.2.val)
      change lift (enc a) (pat b)
      rw [h]
      exact (ok b).2
    exact inj a b (aligned_inside w (props a) (props b) (ok a).2 align)
  have hc := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_prod] at hc
  apply hc.trans
  calc
    _ ≤ ∑ _c : C, (2*Fintype.card (BipartiteShape.Iso (T w (copyFirstTree v)) (T w (copyFirstTree v)))) *
        (2*Fintype.card (BipartiteShape.Iso (T w (copySecondTree v)) (T w (copySecondTree v)))) :=
      Finset.sum_le_sum fun c _ => Nat.mul_le_mul (first_pair_realizers_card _ _ _ _) (first_pair_realizers_card _ _ _ _)
    _ = C.card * (4*Fintype.card (BipartiteShape.Iso (T w (copyFirstTree v)) (T w (copyFirstTree v))) *
          Fintype.card (BipartiteShape.Iso (T w (copySecondTree v)) (T w (copySecondTree v)))) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
      ring

theorem first_reciprocal_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w) (e v : Fin 8)
    (props : ∀ a, FirstReciprocalCopies w (pat a) e v)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) =
      firstPatternRestriction (pat b) (inside e v) → a = b) :
    Fintype.card A ≤
      (firstCompatiblePairCodes w e v).card *
        (4*Fintype.card (BipartiteShape.Iso (T w (copyFirstTree v)) (T w (copyFirstTree v))) *
          Fintype.card (BipartiteShape.Iso (T w (copySecondTree v)) (T w (copySecondTree v)))) :=
  first_local_reciprocal_restrictions_card w pat e v (fun a => first_local_reciprocal_of_global w (props a)) inj

/-- With the remaining six copies fixed, each compatible source code
gives at most four times the product of the two rooted destination
automorphism counts in original minimum patterns. -/
theorem first_pair_extensions_card (e v : Fin 8) (base : Pat w) :
    (firstPairExtensions w e v base).card ≤
      (firstCompatiblePairCodes w e v).card *
        (4*Fintype.card (BipartiteShape.Iso (T w (copyFirstTree v)) (T w (copyFirstTree v))) *
          Fintype.card (BipartiteShape.Iso (T w (copySecondTree v)) (T w (copySecondTree v)))) := by
  let F := firstPairExtensions w e v base
  have props (a : F) := (Finset.mem_filter.mp a.property).2
  apply (Fintype.card_coe F).symm.le.trans
  apply first_reciprocal_restrictions_card w Subtype.val e v (fun a => ear_reciprocal w (props a).1)
  intro a b h
  exact Subtype.ext (first_pair_gluing_unique w (props a).1 (props b).1 h ((props a).2.trans (props b).2.symm))

open private copy_classes_in_partner from roadmap.critical_first_copy_peeling

/-- The pair and its complementary restriction are unchanged when the
source and destination roles are exchanged. -/
theorem first_pair_extensions_comm (e v : Fin 8) (base : Pat w) :
    firstPairExtensions w e v base = firstPairExtensions w v e base := by
  have swap {e v : Fin 8} {p : Pat w} (h : FirstSeparatedEar w p e v) : FirstSeparatedEar w p v e := by
    obtain ⟨hp,hrow,hv,W,send,back,x,hx⟩ := h
    exact ⟨hp,hrow,hv.symm,W,back,send,x,fun y hy => hx y ((copy_classes_in_partner w p W v e back).2 y hy)⟩
  have sides : (fun k => ¬ inside e v k) = (fun k => ¬ inside v e k) := by
    funext k; apply propext; exact not_congr or_comm
  ext p
  simp only [firstPairExtensions,Finset.mem_filter]
  have he := congrArg (fun I => firstPatternRestriction p I = firstPatternRestriction base I) sides
  exact and_congr_right fun _ => and_congr ⟨swap,swap⟩ (Iff.of_eq he)

/-- Every row-disjoint minimum has two distinct choices of ear for which
the gluing bound applies to its actual complement. -/
theorem first_minimum_two_ear_extensions {p : Pat w}
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)), ∃ v : Fin 8, v ≠ e ∧ p ∈ firstPairExtensions w e v p := by
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨i,j,hij,h⟩ := first_minimum_two_marked_copy_partners w p W hp
  refine ⟨i,j,hij,fun e he => ?_⟩
  obtain ⟨x,hx,branch⟩ := h e he
  rcases branch with ⟨a,b,hab,ha,hb,hn⟩ | ⟨v,hv,hs⟩
  · exact (hn (hrow a b hab (ha.trans hb.symm))).elim
  · have send (a : Slot w) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 = v :=
      hs a.1.1 ha a.1.2.1 a.1.2.2 a.2
    have back := first_single_branch_partner_returns w p W hp e v hv send (fun a b hab ha hb => hrow a b hab (ha.trans hb.symm)) x hx
    exact ⟨v,hv,Finset.mem_filter.mpr ⟨hp,⟨hp,hrow,hv,W,send,back,x,hx⟩,rfl⟩⟩

end Counting
end EllipsoidFitting.Roadmap.ShortCollision
