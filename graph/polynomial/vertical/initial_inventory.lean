import graph.vertical.initial.rooted.role_packet
import graph.vertical.initial.local.source
import graph.horizontal.source
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.fresh.internal_middle
import graph.vertical.initial.global.middle_bookkeeping

/-!
# Initial inventory

This module collects the following parts, each in its own section:

- `source_geometry`: Incidence facts shared by complete horizontal words and encoded stems
- `created_deficit`: The fresh-sector deficit for encoded stems
- `initial_inventory`: Source incidence inventory in the actual initial vertical wrap
-/

/-! ## `source_geometry` -/

section

/-! # Incidence facts shared by complete horizontal words and encoded stems -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport Quantitative

def ProfileShape (σ : FramedShape) : Prop := ProperHorizontalShape σ ∨ ∃ t,σ=Cactus.encode t

namespace ProfileShape
variable {σ : FramedShape}

theorem rows (h : ProfileShape σ) : σ.DegreeFourRows := by
  rcases h with h|⟨t,rfl⟩
  · exact degreeFourRows_of_horizontalShape h
  · exact Cactus.encode_degreeFourRows t

theorem cols (h : ProfileShape σ) : σ.RegularColumns := by
  rcases h with h|⟨t,rfl⟩
  · exact horizontal_source_regularColumns h
  · exact Cactus.encode_regularColumns t

theorem balance (h : ProfileShape σ) : σ.Balanced := by
  rcases h with h|⟨t,rfl⟩
  · exact VerticalRootPairGramWick.properHorizontalShape_balanced h
  · exact Cactus.encode_balanced t

theorem connected (h : ProfileShape σ) (x : σ.toShape.Vertex) :
    Relation.ReflTransGen σ.toShape.Adjacent (.inr σ.toShape.left) x := by
  rcases h with h|⟨t,rfl⟩
  · exact horizontal_source_connected h x
  · exact CactusSeparatorProof.encode_connected t x

theorem row_card (σ : FramedShape) (h : ProfileShape σ) (a : Fin σ.squares) :
    Fintype.card (VerticalRootPairGramWick.SourceRowSlots σ a)=4 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact h.rows a a.isLt

theorem wrap_encoded (h : ProfileShape σ) : ∃ t : DerivationTree,σ.wrap=Cactus.encode t := by
  rcases h with h|⟨⟨l,ts⟩,rfl⟩
  · obtain ⟨t,_,he⟩ := horizontal_source_wrap_is_proper h
    exact ⟨t,he⟩
  · exact ⟨.node (l+1) ts,by simp only [Cactus.encode,FramedShape.stem]⟩

end ProfileShape
end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `created_deficit` -/

section

/-! # The fresh-sector deficit for encoded stems

On a fresh root all old slots have external mates. This rules out singleton
circles even for a stem whose top row meets both distinguished coordinates.
At an internal chronological copy a single outer collision forces another
unit of middle-appearance charge by the two-color cactus separator.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
variable (W : Pairing p k) (g : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k) (h0 : ∀ b,k b≠0)

include hm h0 in
private theorem fresh (b : Fin K) : ¬RootIsOld p b := by
  have h := hm b
  by_cases hf : k b=4 <;> simp only [SectorMarked,ite_eq_right (h0 b),hf,ite_true,ite_false] at h <;> exact h.1

include g in
private theorem occupied (b : Fin K) (c : Fin ((τ b).interior+2)) :
    ∃ q : Fin (τ b).squares, 0<(τ b).edge q c := by
  have hc : 0< Fintype.card (SourceCircleSlots (τ b) c) := by
    rw [sourceCircleSlots_card_column,(g b).cols c,ite_eq_left c.isLt]
    split <;> decide
  obtain ⟨q,v⟩ := Fintype.card_pos_iff.mp hc
  exact ⟨q,Nat.zero_lt_of_lt v.isLt⟩

include W g hm h0 in
private theorem row_crosses (x : RowOccurrence τ) : ∃ y, p.square.r y x ∧ rowCopy τ y≠rowCopy τ x := by
  cases x with
  | inl a =>
    obtain ⟨b,a⟩ := a
    have hc := ProfileShape.row_card (τ b) (g b) a
    obtain ⟨c,v⟩ := Fintype.card_pos_iff.mp (by omega : 0< Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) a))
    let t := sourceCircleSlot τ k b c (⟨a,v⟩ : SourceCircleSlots (τ b) c)
    let y := (W.val.val t).1
    have he := fresh_old_source_slot_external p k W b (fresh p k hm h0 b) c ⟨a,v⟩
    refine ⟨factorRow τ y,Quotient.exact (congrArg Prod.fst (W.property t)),?_⟩
    change rowCopy τ (factorRow τ y)≠b
    rwa [factorRow_copy]
  | inr b =>
    let l := p.canonicalLabeling
    have hmark : Marked (τ b) (k b) (l.rootRow b) (l.sourceRows b) (l.sourceCircles b) (l.outerLeft b) (l.outerRight b) := by
      apply (l.marked_iff k b).mpr
      simpa only [l,Pattern.canonicalLabeling_pattern] using hm b
    obtain ⟨u,v,hv⟩ := fresh_marked_external_root_factor τ k l.rootRow l.sourceRows l.sourceCircles
      l.outerLeft l.outerRight (p.canonicalPairing k W) b (h0 b) (l.outer_distinct b) hmark
    let t := rootSlot τ k b u v
    let V := p.canonicalPairing k W
    let y := (V.val.val t).1
    have hnum := (congrFun l.copyCoordinate_eq_numericCoordinate y).symm.trans
      ((V.property t).trans (congrFun l.copyCoordinate_eq_numericCoordinate t.1))
    have hrel : l.pattern.square.r (factorRow τ y) (.inr b) := congrArg Prod.fst hnum
    have hl : l.pattern=p := Pattern.canonicalLabeling_pattern p
    rw [hl] at hrel
    refine ⟨factorRow τ y,hrel,?_⟩
    change rowCopy τ (factorRow τ y)≠b
    rw [factorRow_copy]
    exact hv

include W g hm h0 in
private theorem row_repeats (C : Quotient p.square) : rowFirst p C< rowLast p C := by
  induction C using Quotient.inductionOn with
  | h x =>
    obtain ⟨y,hy,hcopy⟩ := row_crosses p k W g hm h0 x
    have hxy : Quotient.mk p.square y=Quotient.mk p.square x := Quotient.sound hy
    have hx0 := OriginalEstimatesProof.firstAppearance_le p.square (rowCopy τ) x
    have hx1 := OriginalEstimatesProof.le_lastAppearance p.square (rowCopy τ) x
    have hy0 := OriginalEstimatesProof.firstAppearance_le p.square (rowCopy τ) y
    have hy1 := OriginalEstimatesProof.le_lastAppearance p.square (rowCopy τ) y
    rw [hxy] at hy0 hy1
    change OriginalEstimatesProof.firstAppearance p.square (rowCopy τ) (Quotient.mk p.square x) <
      OriginalEstimatesProof.lastAppearance p.square (rowCopy τ) (Quotient.mk p.square x)
    by_contra hnot
    have hback := le_of_not_gt hnot
    exact hcopy (le_antisymm (hy1.trans (hback.trans hx0)) (hx1.trans (hback.trans hy0)))

include W g hm h0 in
private theorem no_singletons (hK : 1< K) (b : Fin K) : singletonCirclesAt p b=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨c,hc⟩ := singletonCirclesAt_source_representative p hK b C hC
  obtain ⟨r,hr⟩ := occupied g b c
  let x := sourceCircleSlot τ k b c (⟨r,⟨0,hr⟩⟩ : SourceCircleSlots (τ b) c)
  have hmate := congrArg Prod.snd (W.property x)
  let y := (W.val.val x).1
  have he : Quotient.mk p.circle (factorCircle τ y)=C := hmate.trans hc
  have hb := singletonCirclesAt_confined p b C hC (factorCircle τ y) he
  have hne := fresh_old_source_slot_external p k W b (fresh p k hm h0 b) c ⟨r,⟨0,hr⟩⟩
  exact hne ((factorCircle_copy τ y).symm.trans hb)

include W g hm h0 in
private theorem loss_one_middle (b : Fin K) (hk : k b=4) (hL : circleLoss p b=1)
    (hb0 : 0< b.val) (hb1 : b.val+1< K) : 1≤ weightedMiddle p b := by
  by_contra! hn
  have hz : middleRowClasses p b=∅ := by
    apply Finset.card_eq_zero.mp
    unfold weightedMiddle at hn
    omega
  by_cases hdir : ∃ u v,wrappedRowDirection p b u≠wrappedRowDirection p b v
  · have hh := loss_one_middle_of_encoded_regular p k W (fun b => (g b).cols) (fun b => (g b).wrap_encoded)
      b (Or.inr hk) hL hdir hz
    omega
  · have hh := fresh_monochrome_middle_of_incidence p k W (occupied g) b hk (fresh p k hm h0 b) hb0 hb1 hz
      (fun u v => by_contra (fun he => hdir ⟨u,v,he⟩))
    omega

include W g hm h0 in
theorem fresh_dimensionDeficit (hK : 1< K) : (K:ℤ) ≤ 2*dimensionDeficit p := by
  have hcount (b) : (τ b).interior+2=2*(τ b).squares+1 := by
    have h := (g b).balance
    unfold FramedShape.Balanced at h
    omega
  have hdim := dimensionDeficit_global_middle_of_circle_count p k hm hcount (row_repeats p k W g hm h0)
  have hsing := singletonCirclesAt_sum_card p
  simp only [no_singletons p k W g hm h0 hK,Finset.card_empty,Finset.sum_const_zero] at hsing
  have hrep (b) : repeatIndicator k b=0 := ite_eq_right (h0 b)
  simp only [hrep,Nat.cast_zero,Finset.sum_const_zero,Int.mul_zero,add_zero,←hsing] at hdim
  have hs (b) : 1 ≤ circleLoss p b := by
    have h := hm b
    by_cases he : k b=4
    · simp only [SectorMarked,ite_eq_right (h0 b),ite_eq_left he] at h
      exact circleLoss_pos_of_collision p b h.2.1
    · have hh : ¬RootIsOld p b ∧ SourceBoundaryMatch p b := by
        simpa only [SectorMarked,ite_eq_right (h0 b),ite_eq_right he] using h
      rw [circleLoss_eq_two_of_boundaryMatch p b hh.2]
      decide
  have hsum := sum_charge_ge_twice_sub_two hK (fun b => (weightedMiddle p b:ℤ)+(circleLoss p b:ℤ))
    (fun b => by have := hs b;omega) (by
      intro b hb0 hb1
      by_cases he : k b=4
      · by_cases hl : circleLoss p b=1
        · have hh := loss_one_middle p k W g hm h0 b he hl hb0 hb1
          omega
        · have hh := hs b
          omega
      · have hh : ¬RootIsOld p b ∧ SourceBoundaryMatch p b := by
          simpa only [SectorMarked,ite_eq_right (h0 b),ite_eq_right he] using hm b
        have hv := circleLoss_eq_two_of_boundaryMatch p b hh.2
        omega)
  rw [Finset.sum_add_distrib] at hsum
  omega

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_inventory` -/

section

/-! # Source incidence inventory in the actual initial vertical wrap

The extra root factors have bounded support. Fix their rows and columns as
well as every class in at least three source graphs. A Wick mate then forces
every remaining class to occur in exactly two different source graphs.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)

def sourceRow (b : Fin K) (r : Fin (τ b).squares) : Quotient p.square :=
  Quotient.mk _ (Sum.inl ⟨b,r⟩)

def sourceCol (b : Fin K) (c : Fin ((τ b).interior+2)) : Quotient p.circle :=
  Quotient.mk _ (sourceCircle τ b c)

noncomputable def rowGroups (r : Quotient p.square) : Finset (Fin K) :=
  Finset.univ.filter fun b => r ∈ Set.range (sourceRow p b)

noncomputable def colGroups (c : Quotient p.circle) : Finset (Fin K) :=
  Finset.univ.filter fun b => c ∈ Set.range (sourceCol p b)

noncomputable def rootRows : Finset (Quotient p.square) :=
  Finset.univ.image (fun b : Fin K => Quotient.mk p.square (Sum.inr b))

noncomputable def rootCols : Finset (Quotient p.circle) :=
  Finset.univ.image (fun t : Fin K × Fin 4 =>
    Quotient.mk p.circle (⟨t.1,rootCircle (τ t.1) t.2⟩ : CircleOccurrence τ))

noncomputable def rowPins : Finset (Quotient p.square) :=
  rootRows p ∪ Finset.univ.filter fun r => 3 ≤ (rowGroups p r).card

noncomputable def colPins : Finset (Quotient p.circle) :=
  rootCols p ∪ Finset.univ.filter fun c => 3 ≤ (colGroups p c).card

theorem rootRows_card : (rootRows p).card ≤ K :=
  Finset.card_image_le.trans_eq (by simp)

theorem rootCols_card : (rootCols p).card ≤ 4*K := by
  exact Finset.card_image_le.trans_eq (by simp [Nat.mul_comm])

theorem sourceRow_injective (b : Fin K) : Function.Injective (sourceRow p b) :=
  fun _ _ he => p.source_square_injective b _ _ (Quotient.exact he)

theorem sourceCol_injective (b : Fin K) : Function.Injective (sourceCol p b) :=
  fun _ _ he => p.source_circle_injective b _ _ (Quotient.exact he)

@[simp] theorem rowGroups_mem {r : Quotient p.square} {b : Fin K} :
    b ∈ rowGroups p r ↔ ∃ x, sourceRow p b x=r := by simp [rowGroups,Set.mem_range]
@[simp] theorem colGroups_mem {c : Quotient p.circle} {b : Fin K} :
    b ∈ colGroups p c ↔ ∃ x, sourceCol p b x=c := by simp [colGroups,Set.mem_range]

private theorem two_of_mem_ne {A : Type} [DecidableEq A] (s : Finset A) {x y : A}
    (hx : x∈s) (hy : y∈s) (hn : x≠y) : 2 ≤ s.card :=
  (Finset.card_pair hn) ▸ Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))

/-- A source factor whose mate is an old source factor in the same copy
would pair two slots in one original Hermite factor. -/
private theorem no_self_source_mate (k : Fin K → Fin 5) (W : Pairing p k)
    (b : Fin K) (a : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (s : Fin ((τ b).edge a c)) (y : Fin (τ b).squares × Fin ((τ b).interior+2))
    (hm : (W.val.val (⟨⟨b,Sum.inl (a,c)⟩,s⟩ : GlobalSlots (copyDegree τ k))).1=⟨b,Sum.inl y⟩) : False := by
  let x : GlobalSlots (copyDegree τ k) := ⟨⟨b,Sum.inl (a,c)⟩,s⟩
  have hc := W.property x
  change coordinateClass p (W.val.val x).1 = coordinateClass p x.1 at hc
  rw [hm] at hc
  have hr := sourceRow_injective p b (show sourceRow p b y.1=sourceRow p b a from congrArg Prod.fst hc)
  have hv := sourceCol_injective p b (show sourceCol p b y.2=sourceCol p b c from congrArg Prod.snd hc)
  exact W.val.property.2 x (hm.trans (by rw [show y=(a,c) from Prod.ext hr hv]))

private theorem root_col_mem (b : Fin K) (u : Fin 4) :
    Quotient.mk p.circle (⟨b,rootCircle (τ b) u⟩ : CircleOccurrence τ) ∈ rootCols p :=
  Finset.mem_image.mpr ⟨(b,u),Finset.mem_univ _,rfl⟩

theorem ordinary_row_two (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (_hm : AllSectorMarked p k)
    (r : Quotient p.square) (hr : r∉rowPins p) : (rowGroups p r).card = 2 := by
  have hor := fun h => hr (Finset.mem_union_left _ h)
  have hup : (rowGroups p r).card < 3 := by
    by_contra! h
    exact hr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  suffices 2≤(rowGroups p r).card by omega
  induction r using Quotient.inductionOn with
  | h x =>
    cases x with
    | inr b => exact False.elim (hor (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
    | inl x =>
      rcases x with ⟨b,a⟩
      have hc := ProfileShape.row_card _ (hshape b) a
      obtain ⟨c,v⟩ := Fintype.card_pos_iff.mp (by omega : 0< Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) a))
      let x : GlobalSlots (copyDegree τ k) := ⟨⟨b,.inl (a,c)⟩,v⟩
      have hmate : coordinateClass p (W.val.val x).1 = coordinateClass p x.1 := W.property x
      generalize hfac : (W.val.val x).1=F at hmate
      obtain ⟨b',f⟩ := F
      cases f with
      | inr i =>
        have he : Quotient.mk p.square (.inr b') = sourceRow p b a := congrArg Prod.fst hmate
        exact (hor (Finset.mem_image.mpr ⟨b',Finset.mem_univ _,he⟩)).elim
      | inl y =>
        have hn : b'≠b := by
          rintro rfl
          exact no_self_source_mate p k W b' a c v y hfac
        exact two_of_mem_ne _ ((rowGroups_mem p).mpr ⟨y.1,congrArg Prod.fst hmate⟩)
          ((rowGroups_mem p).mpr ⟨a,rfl⟩) hn

theorem ordinary_col_two (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (c : Quotient p.circle)
    (hc : c∉colPins p) : (colGroups p c).card=2 := by
  have hoc := fun h => hc (Finset.mem_union_left _ h)
  have hup : (colGroups p c).card < 3 := by
    by_contra! h
    exact hc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  suffices 2≤(colGroups p c).card by omega
  induction c using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨b,t⟩
    cases t with
    | inr u =>
      fin_cases u
      · exact False.elim (hoc (root_col_mem p b 0))
      · exact False.elim (hoc (root_col_mem p b 1))
    | inl e =>
      have hn : 0< Fintype.card (SourceCircleSlots (τ b) e) := by
        rw [sourceCircleSlots_card_column,ProfileShape.cols (hshape b) e,ite_eq_left e.isLt]
        split <;> decide
      obtain ⟨⟨a,s⟩⟩ := Fintype.card_pos_iff.mp hn
      let x : GlobalSlots (copyDegree τ k) := ⟨⟨b,Sum.inl (a,e)⟩,s⟩
      have hmate : coordinateClass p (W.val.val x).1 = coordinateClass p x.1 := W.property x
      generalize hfac : (W.val.val x).1 = F at hmate
      obtain ⟨b',v⟩ := F
      cases v with
      | inr i =>
        have he : Quotient.mk p.circle (⟨b',rootCircle (τ b') i⟩ : CircleOccurrence τ) =
            Quotient.mk p.circle (sourceCircle τ b e) := congrArg Prod.snd hmate
        exact False.elim (hoc (he ▸ root_col_mem p b' i))
      | inl y =>
        have hd : b'≠b := by
          rintro rfl
          exact no_self_source_mate p k W b' a e s y hfac
        exact two_of_mem_ne _ ((colGroups_mem p).mpr ⟨y.2,congrArg Prod.snd hmate⟩)
          ((colGroups_mem p).mpr ⟨e,rfl⟩) hd

private theorem incidence_sum {Q : Type} [Fintype Q] (n : Fin K → ℕ) (e : ∀ b, Fin (n b) ↪ Q) :
    (∑ q : Q, (Finset.univ.filter (fun b => q∈Set.range (e b))).card) = ∑ b,n b := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.card_filter]
  have he : Finset.univ.filter (fun q => q∈Set.range (e b)) = Finset.univ.map (e b) := by
    ext q
    simp [Set.mem_range]
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem rows_sum : (∑ r, (rowGroups p r).card) = ∑ b,(τ b).squares :=
by
  have hi := incidence_sum (fun b => (τ b).squares) (fun b => ⟨sourceRow p b,sourceRow_injective p b⟩)
  apply Eq.trans _ hi
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  ext b
  simp [rowGroups]

theorem cols_sum (hshape : ∀ b,ProfileShape (τ b)) :
    (∑ c, (colGroups p c).card) = 2*(∑ b,(τ b).squares)+K := by
  have hh : (∑ c, (colGroups p c).card) = ∑ b, ((τ b).interior+2) :=
    by
      have hi := incidence_sum (fun b => (τ b).interior+2) (fun b => ⟨sourceCol p b,sourceCol_injective p b⟩)
      apply Eq.trans _ hi
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      ext b
      simp [colGroups]
  rw [hh]
  have hcol (b : Fin K) : (τ b).interior+2=2*(τ b).squares+1 := by
    have h := ProfileShape.balance (hshape b)
    unfold FramedShape.Balanced at h
    omega
  simp_rw [hcol]
  simp [Finset.sum_add_distrib,Finset.mul_sum]

private theorem sum_ordinary {Q : Type} [Fintype Q] (s : Finset Q) (n : Q → ℕ)
    (h : ∀ q∉s, n q = 2) :
    (∑ q,n q)+2*s.card=(∑ q ∈ s,n q)+2*Fintype.card Q := by
  have hpt (q : Q) : n q + (if q∈s then 2 else 0) = (if q∈s then n q else 0) + 2 := by
    by_cases hq : q∈s <;> simp [hq,h]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun q _ => hpt q)
  simpa only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 2] using hh

noncomputable def pinnedRows := ∑ q ∈ rowPins p, (rowGroups p q).card
noncomputable def pinnedCols := ∑ q ∈ colPins p, (colGroups p q).card

/-- Globally frozen root addresses are charged only once. Together with the
four factors of Gaussian variance per root this gives precisely d^(1−z). -/
theorem exact_surplus (k : Fin K → Fin 5) (W : Pairing p k) (hshape : ∀ b,ProfileShape (τ b))
    (hm : AllSectorMarked p k) :
    2*(pinnedRows p : ℤ)+(pinnedCols p : ℤ) - 4*(rowPins p).card - 2*(colPins p).card =
      2*dimensionDeficit p-3*(K:ℤ)-2 := by
  have hr := sum_ordinary (rowPins p) (fun r => (rowGroups p r).card) (ordinary_row_two p k W hshape hm)
  have hc := sum_ordinary (colPins p) (fun c => (colGroups p c).card) (ordinary_col_two p k W hshape)
  rw [rows_sum] at hr
  rw [cols_sum p hshape] at hc
  unfold pinnedRows pinnedCols dimensionDeficit
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.mul_one,Nat.cast_id,Nat.cast_add,Nat.card_eq_fintype_card]
  omega

private theorem pin_size {Q : Type} [Fintype Q] (s t : Finset Q) (n : Q → ℕ)
    (ht : ∀ q∈s, q∉t → 3 ≤ n q) :
    3*s.card ≤ (∑ q ∈ s,n q)+3*t.card := by
  have hpt (q) (hq : q∈s) : 3 ≤ n q + (if q∈t then 3 else 0) := by
    by_cases h : q∈t
    · simp [h]
    · simpa [h] using ht q hq h
  have hh := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.mul_comm 3] at hh ⊢
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)) _)

/-- The polynomial profile can pay for the incidence and cut components
with constants independent of the individual sizes of the sources. -/
theorem pinned_incidence_bound (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k) :
    2*(pinnedRows p : ℤ)+(pinnedCols p : ℤ) ≤ 6*dimensionDeficit p+27*(K:ℤ)-6 := by
  have hr := pin_size (rowPins p) (rootRows p) (fun r => (rowGroups p r).card)
    (fun _ h hn => (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left hn)).2)
  have hc := pin_size (colPins p) (rootCols p) (fun c => (colGroups p c).card)
    (fun _ h hn => (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left hn)).2)
  change _ ≤ pinnedRows p+_ at hr
  change _ ≤ pinnedCols p+_ at hc
  have hs := exact_surplus p k W hshape hm
  have hrr := rootRows_card p
  have hcc := rootCols_card p
  omega

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
