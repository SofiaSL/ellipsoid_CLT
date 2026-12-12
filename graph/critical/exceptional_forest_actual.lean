import graph.critical.zero_circle_root
import graph.critical.R_incoming
import graph.component.exploration

/-!
# Exceptional forest actual

This module collects the following parts, each in its own section:

- `C0_middle_support`: Critical C0 middle-row support is determined by the block word
- `S_mate_propagation`: Actual regular-LAST propagation through a zero-circle S block
- `exceptional_row_forest`: A source-only row forest rooted at exceptional ports or the incoming boundary
- `exceptional_forest_actual`: Actual chronological cases of the source-only exceptional row forest
-/

/-! ## `C0_middle_support` -/

section

/-!
# Critical C0 middle-row support is determined by the block word

There is no free middle-row address at a zero-circle critical S step: it is
the encoded root. Globally the middle occurrences are exactly the roots of
S blocks. Thus equal actual F/R/S words give the same middle-row support
before any exceptional partition packet is compared.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rootRowSupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k)) :
    Finset (SquareOccurrence (Shapes ts)) := S.image (fun i => ⟨i,encodedRootRow ts i⟩)

theorem mem_rootRowSupport_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (b : SquareOccurrence (Shapes ts)) :
    b∈rootRowSupport ts S ↔ b.1∈S ∧ b.2=encodedRootRow ts b.1 := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hi,rfl⟩
  · rcases b with ⟨i,b⟩
    rintro ⟨hi,hb⟩
    change b=encodedRootRow ts i at hb
    subst b
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem rootRowSupport_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k)) :
    (rootRowSupport ts S).card=S.card := by
  apply Finset.card_image_of_injective
  intro i j he
  exact congrArg Sigma.fst he

/-- This is an equality of actual original-occurrence supports. -/
theorem middleOccurrences_eq_rootRowSupport_of_critical_C0 {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p≠0)
    (hcritical : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0) :
    middleOccurrences p.square Sigma.fst=
      rootRowSupport ts (Finset.univ.filter (MiddleBlockStep p)) := by
  ext b
  rcases b with ⟨i,b⟩
  rw [mem_rootRowSupport_iff]
  simp only [middleOccurrences,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hb
    have hS : MiddleBlockStep p i := by
      constructor
      · intro hF
        have he := hF.1 b
        change squareFirst p ⟨i,b⟩ < i ∧ i < squareLast p ⟨i,b⟩ at hb
        rw [he] at hb
        exact (lt_irrefl i) hb.1
      · intro hR
        have he := hR.1 b
        change squareFirst p ⟨i,b⟩ < i ∧ i < squareLast p ⟨i,b⟩ at hb
        rw [he] at hb
        exact (lt_irrefl i) hb.2
    refine ⟨hS,?_⟩
    have hm : b∈middleSquares p i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    rw [S_middleSquares_eq_root_of_critical_no_middle_circles ts d p hp hcritical i hS (hC0 i hS)] at hm
    exact Finset.mem_singleton.mp hm
  · rintro ⟨hS,hb⟩
    subst b
    exact S_root_middle_of_no_middle_circles ts d p hp i hS (hC0 i hS)

/-- Equal S positions synchronize the support domain of the actual
exceptional-row packet; no extra support addresses are stored. -/
theorem middleOccurrences_eq_of_critical_C0_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0)
    (hcriticalp : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (hcriticalq : (middleStepCount q : ℤ)=2*dimensionDeficit ts q)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    (htags : ∀ i, MiddleBlockStep p i ↔ MiddleBlockStep q i) :
    middleOccurrences p.square Sigma.fst=middleOccurrences q.square Sigma.fst := by
  rw [middleOccurrences_eq_rootRowSupport_of_critical_C0 ts d p hp hcriticalp hCp,
    middleOccurrences_eq_rootRowSupport_of_critical_C0 ts d q hq hcriticalq hCq]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact htags i

theorem middleOccurrences_card_eq_middleStepCount_of_critical_C0 {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p≠0)
    (hcritical : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0) :
    (middleOccurrences p.square Sigma.fst).card=middleStepCount p := by
  rw [middleOccurrences_eq_rootRowSupport_of_critical_C0 ts d p hp hcritical hC0,
    rootRowSupport_card]
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `S_mate_propagation` -/

section

/-!
# Actual regular-LAST propagation through a zero-circle S block

An exceptional row gives the other physical slot at an adjacent circle.
The checked LAST-circle completion determines the entering mate of a regular
last row; its shared actual normalized star determines all four mates.
Connected regular-last components reach exceptional rows, so no independent
component-start mate is supplied.

This qualitative statement makes no sharp count claim for the full stars.
Earlier S FIRST rows need not yet be decoded.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem S_propagation_no_middle_circle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k)
    (hC : (middleCircles p i).card=0) (c : Fin (τ i).circles) :
    ¬BlockMiddleCircle p i c := by
  intro hc
  have hp : 0 < (middleCircles p i).card := Finset.card_pos.mpr
    ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  omega

private theorem S_propagation_circle_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p≠0)
    (i : Fin k) (hC : (middleCircles p i).card=0)
    (a : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hac : (Shapes ts i).index a c≠0) (hal : squareLast p ⟨i,a⟩=i) :
    circleLast p ⟨i,c⟩=i := by
  let enter : RowFiber ts ⟨i,a⟩ := ⟨c,⟨0,Nat.pos_of_ne_zero hac⟩⟩
  exact last_circle_of_last_square_not_middle ts d p hp (rowFiberSlot ts ⟨i,a⟩ enter)
    hal (S_propagation_no_middle_circle p i hC c)

/-- All actual regular-LAST rows of the S block are recovered from known
exceptional mates and earlier regular-LAST mates. The full stars are actual
finite permutations in the same source-only coordinates. -/
theorem S_last_rows_mates_agree_of_no_middle_circles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hstar : FullRegularStarsAgree ts W V)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (i : Fin k) (hS : MiddleBlockStep p i)
    (hCp : (middleCircles p i).card=0) (hCq : (middleCircles q i).card=0)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < i →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x)=x.1.1 → W.mate x=V.mate x)
    (a : Fin (Shapes ts i).squares) (ha : RegularSquare ts p ⟨i,a⟩)
    (hal : squareLast p ⟨i,a⟩=i) : FullRowMatesAgree ts W V ⟨i,a⟩ := by
  obtain ⟨b,e,c,hreach,hbr,hbl,hebad,hbc,hec⟩ :=
    S_last_component_touches_exceptional_of_no_middle_circles ts d p hp i hS hCp a ha hal
  have hbe : FullRowMatesAgree ts W V ⟨i,e⟩ := by
    intro s
    exact hex _ hebad
  have heb : e≠b := by
    intro he
    subst e
    exact hebad hbr
  have hb : FullRowMatesAgree ts W V ⟨i,b⟩ :=
    row_mates_propagate_at_last_circle ts W V hreg hdir hstar hex i hprior e b heb c hec hbc
      (S_propagation_circle_last ts d p hp i hCp b c hbc hbl)
      (S_propagation_circle_last ts d q hq i hCq b c hbc ((hdir _ hbr).mp hbl)) hbe
  have hprop : squareLast p ⟨i,a⟩=i → FullRowMatesAgree ts W V ⟨i,a⟩ := by
    refine Relation.ReflTransGen.head_induction_on
      (motive := fun u _ => squareLast p ⟨i,u⟩=i → FullRowMatesAgree ts W V ⟨i,u⟩)
      hreach (fun _ => hb) ?_
    intro u v hstep _ ih hul
    obtain ⟨hur,hvr,z,huz,hvz⟩ := hstep
    have hvl := regular_last_neighbor_of_no_middle_circle ts d p hp i u v z hul hvr
      huz hvz (S_propagation_no_middle_circle p i hCp z)
    by_cases huv : u=v
    · subst v
      exact ih hul
    · exact row_mates_propagate_at_last_circle ts W V hreg hdir hstar hex i hprior
        v u (Ne.symm huv) z hvz huz
        (S_propagation_circle_last ts d p hp i hCp u z huz hul)
        (S_propagation_circle_last ts d q hq i hCq u z huz ((hdir _ hur).mp hul)) (ih hvl)
  exact hprop hal

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `exceptional_row_forest` -/

section

/-!
# A source-only row forest rooted at exceptional ports or the incoming boundary

The row domain and all ranks/entering slots depend only on the original tree
and literal removed-row support E. Every retained row reaches either a row
incident to E or the literal left boundary, by connected original geometry.
Least multi-source distance supplies a lower-rank retained predecessor.
No entering target image or partner row appears in the construction.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.CriticalRowForest

open BipartiteShape

abbrev Shape (t : Quantitative.DerivationTree) := (Cactus.encode t).toShape
abbrev Row (t : Quantitative.DerivationTree) (E : Finset (Fin (Shape t).squares)) :=
  {a : Fin (Shape t).squares // a∉E}

def Step (t : Quantitative.DerivationTree) (E : Finset (Fin (Shape t).squares))
    (a b : Row t E) : Prop :=
  a≠b ∧ ∃ c : Fin (Shape t).circles, (Shape t).index a.val c≠0 ∧ (Shape t).index b.val c≠0

structure Anchor (t : Quantitative.DerivationTree) (E : Finset (Fin (Shape t).squares))
    (a : Row t E) where
  circle : Fin (Shape t).circles
  active : (Shape t).index a.val circle≠0
  origin : circle=(Shape t).left ∨ ∃ e∈E, (Shape t).index e circle≠0

abbrev Seed (t : Quantitative.DerivationTree) (E : Finset (Fin (Shape t).squares))
    (a : Row t E) := Nonempty (Anchor t E a)

/-- Original cactus connectivity reaches one of the literal allowed source
anchors. This is derived even when E removes several rows. -/
theorem exists_seed_reach (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) :
    ∃ s : Row t E, Seed t E s ∧ Relation.ReflTransGen (Step t E) s a := by
  have hproject {v : (Shape t).Vertex}
      (hpath : Relation.ReflTransGen (Shape t).Adjacent (.inr (Shape t).left) v) :
      match v with
      | .inl b => ∀ hb : b∉E, ∃ s : Row t E, Seed t E s ∧
          Relation.ReflTransGen (Step t E) s ⟨b,hb⟩
      | .inr c => c=(Shape t).left ∨
          (∃ e∈E, (Shape t).index e c≠0) ∨
          ∃ (b s : Row t E), Seed t E s ∧ Relation.ReflTransGen (Step t E) s b ∧
            (Shape t).index b.val c≠0 := by
    induction hpath with
    | refl => exact Or.inl rfl
    | @tail v w hp hstep ih =>
      cases v with
      | inl b =>
        cases w with
        | inl e => exact False.elim hstep
        | inr c =>
          by_cases hb : b∈E
          · exact Or.inr (Or.inl ⟨b,hb,hstep⟩)
          · obtain ⟨s,hs,hreach⟩ := ih hb
            exact Or.inr (Or.inr ⟨⟨b,hb⟩,s,hs,hreach,hstep⟩)
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep
        | inl b =>
          intro hb
          rcases ih with hc | he | ⟨e,s,hs,hreach,hec⟩
          · exact ⟨⟨b,hb⟩,⟨⟨c,hstep,Or.inl hc⟩⟩,.refl⟩
          · exact ⟨⟨b,hb⟩,⟨⟨c,hstep,Or.inr he⟩⟩,.refl⟩
          · by_cases heb : e.val=b
            · have heq : e=(⟨b,hb⟩ : Row t E) := Subtype.ext heb
              exact ⟨s,hs,heq ▸ hreach⟩
            · exact ⟨s,hs,hreach.tail ⟨fun he => heb (congrArg Subtype.val he),c,hec,hstep⟩⟩
  exact hproject (CactusSeparatorProof.encode_connected t (.inl a.val)) a.property

private theorem source_length_exists (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) :
    ∃ n : ℕ, ∃ s : Row t E, Seed t E s ∧ TraceTransport.LengthPath (Step t E) s a n := by
  obtain ⟨s,hs,hreach⟩ := exists_seed_reach t E a
  obtain ⟨n,hn⟩ := TraceTransport.exists_lengthPath hreach
  exact ⟨n,s,hs,hn⟩

noncomputable def rank (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) : ℕ :=
  Nat.find (source_length_exists t E a)

theorem rank_seed (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : Seed t E a) : rank t E a=0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (source_length_exists t E a) ⟨a,ha,.root⟩

structure ParentData (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) where
  parent : Row t E
  circle : Fin (Shape t).circles
  lower : rank t E parent < rank t E a
  different : parent≠a
  parent_active : (Shape t).index parent.val circle≠0
  active : (Shape t).index a.val circle≠0

private theorem parentData_exists (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : ¬Seed t E a) :
    Nonempty (ParentData t E a) := by
  obtain ⟨s,hs,hpath⟩ := Nat.find_spec (source_length_exists t E a)
  have has : a≠s := by intro he; exact ha (he.symm ▸ hs)
  obtain ⟨b,n,hn,hprev,hstep⟩ := hpath.last has
  have hb : rank t E b ≤ n :=
    Nat.find_min' (source_length_exists t E b) ⟨s,hs,hprev⟩
  obtain ⟨hba,c,hbc,hac⟩ := hstep
  exact ⟨⟨b,c,by change rank t E b < Nat.find (source_length_exists t E a); omega,
    hba,hbc,hac⟩⟩

noncomputable def anchor (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : Seed t E a) : Anchor t E a :=
  Classical.choice ha

noncomputable def parentData (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : ¬Seed t E a) : ParentData t E a :=
  Classical.choice (parentData_exists t E a ha)

noncomputable def enter (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) : (Shape t).RowSlot a.val :=
  if ha : Seed t E a then
    ⟨(anchor t E a ha).circle,⟨0,Nat.pos_of_ne_zero (anchor t E a ha).active⟩⟩
  else
    ⟨(parentData t E a ha).circle,⟨0,Nat.pos_of_ne_zero (parentData t E a ha).active⟩⟩

/-- A seed's literal entering circle is incoming-left or incident to a
removed source row. There is no ambient target choice. -/
theorem seed_enter_origin (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : Seed t E a) :
    (enter t E a).1=(Shape t).left ∨ ∃ e∈E, (Shape t).index e (enter t E a).1≠0 := by
  simpa only [enter,dite_eq_left ha] using (anchor t E a ha).origin

/-- Every nonseed has a fixed lower-rank retained parent sharing the
literal entering circle. Its corresponding original slot is explicit. -/
theorem nonseed_predecessor (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) (ha : ¬Seed t E a) :
    ∃ b : Row t E, rank t E b < rank t E a ∧ b≠a ∧
      (Shape t).index b.val (enter t E a).1≠0 := by
  let P := parentData t E a ha
  refine ⟨P.parent,P.lower,P.different,?_⟩
  simpa only [enter,dite_eq_right ha] using P.parent_active

/-- The forest contains exactly these three source-side entering cases. -/
theorem enter_cases (t : Quantitative.DerivationTree)
    (E : Finset (Fin (Shape t).squares)) (a : Row t E) :
    (enter t E a).1=(Shape t).left ∨
      (∃ e∈E, (Shape t).index e (enter t E a).1≠0) ∨
      ∃ b : Row t E, rank t E b < rank t E a ∧ b≠a ∧
        (Shape t).index b.val (enter t E a).1≠0 := by
  by_cases ha : Seed t E a
  · exact (seed_enter_origin t E a ha).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (nonseed_predecessor t E a ha))

end EllipsoidFitting.Graph.CriticalRowForest

end

/-! ## `exceptional_forest_actual` -/

section

/-!
# Actual chronological cases of the source-only exceptional row forest

For an actual non-FIRST LAST row, the canonical entering slot is either the
literal left slot of an R block, adjacent to an exceptional row, or adjacent
to a lower-rank retained LAST row. At zero-circle S steps the root is removed,
so their left-boundary seed case is impossible. The forest itself is fixed by
the original tree and literal exceptional support; only these proofs use p.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape CriticalRowForest

theorem rowForest_enter_left_forces_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) (a : CriticalRowForest.Row (ts i) E)
    (hc : (CriticalRowForest.enter (ts i) E a).1=(Shapes ts i).left) :
    a.val=encodedRootRow ts i := by
  have hp : 0 < (Shapes ts i).index a.val (CriticalRowForest.enter (ts i) E a).1 :=
    lt_of_le_of_lt (Nat.zero_le (CriticalRowForest.enter (ts i) E a).2.val)
      (CriticalRowForest.enter (ts i) E a).2.isLt
  rw [hc] at hp
  have hidx := (Cactus.encode_rootedBoundary (ts i) a.val.val).1
  change (Shapes ts i).index a.val (Shapes ts i).left=
    if a.val.val=0 then 1 else 0 at hidx
  have ha0 : a.val.val=0 := by
    by_contra hn
    rw [hidx,ite_eq_right hn] at hp
    omega
  apply Fin.ext
  change a.val.val=0
  exact ha0

theorem S_rowForest_enter_not_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0)
    (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ b, b∉E ↔ RegularSquare ts p ⟨i,b⟩)
    (a : CriticalRowForest.Row (ts i) E) :
    (CriticalRowForest.enter (ts i) E a).1≠(Shapes ts i).left := by
  intro hc
  have ha := rowForest_enter_left_forces_root ts i E a hc
  have hr : RegularSquare ts p ⟨i,encodedRootRow ts i⟩ :=
    ha ▸ (hE a.val).mp a.property
  exact S_root_exceptional_of_no_middle_circles ts d p h i hS hC hr

/-- Seed images in an S block are always supplied by an actual exceptional
row, never a fresh target-reference field. -/
theorem S_rowForest_seed_enter_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0)
    (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ b, b∉E ↔ RegularSquare ts p ⟨i,b⟩)
    (a : CriticalRowForest.Row (ts i) E) (ha : CriticalRowForest.Seed (ts i) E a) :
    ∃ e∈E, (Shapes ts i).index e (CriticalRowForest.enter (ts i) E a).1≠0 := by
  exact (CriticalRowForest.seed_enter_origin (ts i) E a ha).resolve_left
    (S_rowForest_enter_not_left ts d p h i hS hC E hE a)

private theorem forest_no_middle_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (hC : (middleCircles p i).card=0) (c : Fin (Shapes ts i).circles) :
    ¬BlockMiddleCircle p i c := by
  intro hc
  have hh : 0 < (middleCircles p i).card := Finset.card_pos.mpr
    ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  omega

/-- The actual three-case chronological API. All source slots/ranks are
fixed by t and E. Earlier local ranks remain LAST, so they can supply the
physical other-slot mate when traversing the component in rank order. -/
theorem last_rowForest_enter_cases {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card=0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i)
    (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ b, b∉E ↔ RegularSquare ts p ⟨i,b⟩)
    (a : CriticalRowForest.Row (ts i) E) (hal : squareLast p ⟨i,a.val⟩=i) :
    (LastBlockStep p i ∧ (CriticalRowForest.enter (ts i) E a).1=(Shapes ts i).left ∧
      a.val=encodedRootRow ts i) ∨
    (∃ e∈E, (Shapes ts i).index e (CriticalRowForest.enter (ts i) E a).1≠0) ∨
    ∃ b : CriticalRowForest.Row (ts i) E,
      CriticalRowForest.rank (ts i) E b < CriticalRowForest.rank (ts i) E a ∧
      b≠a ∧ (Shapes ts i).index b.val (CriticalRowForest.enter (ts i) E a).1≠0 ∧
        squareLast p ⟨i,b.val⟩=i := by
  have hRS : LastBlockStep p i ∨ MiddleBlockStep p i :=
    (blockStep_trichotomy p i).resolve_left hNF
  rcases CriticalRowForest.enter_cases (ts i) E a with hc | he | ⟨b,hrank,hba,hbc⟩
  · rcases hRS with hR | hS
    · exact Or.inl ⟨hR,hc,rowForest_enter_left_forces_root ts i E a hc⟩
    · exact False.elim (S_rowForest_enter_not_left ts d p h i hS (hC0 i hS) E hE a hc)
  · exact Or.inr (Or.inl he)
  · refine Or.inr (Or.inr ⟨b,hrank,hba,hbc,?_⟩)
    rcases hRS with hR | hS
    · exact hR.1 b.val
    · have hac : (Shapes ts i).index a.val (CriticalRowForest.enter (ts i) E a).1≠0 :=
        Nat.ne_of_gt (lt_of_le_of_lt
          (Nat.zero_le (CriticalRowForest.enter (ts i) E a).2.val)
          (CriticalRowForest.enter (ts i) E a).2.isLt)
      exact regular_last_neighbor_of_no_middle_circle ts d p h i a.val b.val
        (CriticalRowForest.enter (ts i) E a).1 hal ((hE b.val).mp b.property) hac hbc
        (forest_no_middle_circle ts p i (hC0 i hS) _)

/-- A shared positive circle of distinct original rows cannot be the
outgoing boundary, whose weighted column is supported only at the root. -/
theorem encoded_distinct_rows_shared_circle_ne_right
    (t : Quantitative.DerivationTree)
    (a b : Fin (CriticalRowForest.Shape t).squares)
    (c : Fin (CriticalRowForest.Shape t).circles) (hab : a≠b)
    (ha : (CriticalRowForest.Shape t).index a c≠0)
    (hb : (CriticalRowForest.Shape t).index b c≠0) :
    c≠(CriticalRowForest.Shape t).right := by
  intro hc
  have hzero (u : Fin (CriticalRowForest.Shape t).squares)
      (hu : (CriticalRowForest.Shape t).index u c≠0) : u.val=0 := by
    have hi := (Cactus.encode_rootedBoundary t u.val).2
    change (CriticalRowForest.Shape t).index u (CriticalRowForest.Shape t).right=
      if u.val=0 then 1 else 0 at hi
    by_contra hn
    rw [hc,hi,ite_eq_right hn] at hu
    exact hu rfl
  exact hab (Fin.ext ((hzero a ha).trans (hzero b hb).symm))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
