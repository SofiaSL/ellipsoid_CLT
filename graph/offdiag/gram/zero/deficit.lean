import graph.offdiag.gram.active_sample_support
import graph.offdiag.gram.pairing_fiber_uniqueness

/-!
# Deficit

This module collects the following parts, each in its own section:

- `deficit_anchors`: Zero deficit makes the actual non-tree coordinate anchors exhaustive
- `deficit_leaf`: An actual loop-or-singleton ear at zero Gram deficit
- `deficit_supports`: Zero-deficit coordinate twins have identical actual edge supports
- `deficit_blocks`: Zero-deficit twin supports partition the actual Gram edges
- `deficit_loops`: A zero-deficit sample self-loop has literal forced Wick mates
-/

/-! ## `deficit_anchors` -/

section

/-! # Zero deficit makes the actual non-tree coordinate anchors exhaustive

The proved anchor injection has exactly as many target ports as coordinate
classes when the genuine dimension deficit is zero. It is therefore a
bijection, with the literal coordinate-class projection as its inverse.
Every full coordinate class then has exactly one non-tree occurrence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNonTreeCoordinateOccurrence {k : ℕ} (p : GramWickPattern k) :=
  {a : GramCoordinateOccurrence k // a.1∉gramDiscoveryTreeEdges p}

/-- A literal non-tree edge has precisely its two original coordinate ports. -/
def gramNonTreeCoordinateOccurrenceEquiv {k : ℕ} (p : GramWickPattern k) :
    GramNonTreeCoordinateOccurrence p ≃ {e : Fin k // e∉gramDiscoveryTreeEdges p} × Fin 2 where
  toFun a := (⟨a.val.1,a.property⟩,a.val.2)
  invFun a := ⟨(a.1.val,a.2),a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gramNonTreeCoordinateOccurrence_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramNonTreeCoordinateOccurrence p)=2*(k-(gramDiscoveryTreeEdges p).card) := by
  have hc : Nat.card {e : Fin k // e∉gramDiscoveryTreeEdges p}=
      k-(gramDiscoveryTreeEdges p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl
      (fun e : Fin k => e∈gramDiscoveryTreeEdges p)]
    simp only [Fintype.card_fin, Fintype.card_coe]
  rw [Nat.card_congr (gramNonTreeCoordinateOccurrenceEquiv p), Nat.card_prod, hc, Nat.card_fin]
  ring

/-- Zero actual deficit saturates the physical non-tree coordinate budget. -/
theorem gram_coordinate_card_eq_nonTree_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (Quotient p.coordinate)=Nat.card (GramNonTreeCoordinateOccurrence p) := by
  rw [gramNonTreeCoordinateOccurrence_card]
  have ht := gramDiscoveryTree_card p hk
  have hb := Finset.card_le_univ (gramDiscoveryTreeEdges p)
  simp only [Fintype.card_fin] at hb
  unfold gramDimensionDeficit at hz
  omega

/-- The actual mate-based anchor injection is onto every physical non-tree
coordinate port at zero deficit. -/
theorem gramNonTreeCoordinateAnchor_bijective_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Function.Bijective (gramNonTreeCoordinateAnchor p W) := by
  let : Fintype (Quotient p.coordinate) := Fintype.ofFinite _
  have hi := gramNonTreeCoordinateAnchor_injective p W
  refine ⟨hi,?_⟩
  by_contra hn
  have hlt := Fintype.card_lt_of_injective_not_surjective _ hi hn
  have heq := gram_coordinate_card_eq_nonTree_of_zero_deficit p hk hz
  have hltN : Nat.card (Quotient p.coordinate)< Nat.card (GramNonTreeCoordinateOccurrence p) := by
    simpa only [←Nat.card_eq_fintype_card] using hlt
  exact (Nat.ne_of_lt hltN) heq

/-- The inverse reads the actual class of its literal original coordinate
occurrence; it does not choose a compatible class using an oracle. -/
noncomputable def gramZeroDeficitAnchorEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Quotient p.coordinate ≃ GramNonTreeCoordinateOccurrence p where
  toFun := gramNonTreeCoordinateAnchor p W
  invFun a := Quotient.mk p.coordinate a.val
  left_inv := gramNonTreeCoordinateAnchor_class p W
  right_inv a := by
    obtain ⟨C,rfl⟩ := (gramNonTreeCoordinateAnchor_bijective_of_zero_deficit p W hk hz).2 a
    exact congrArg (gramNonTreeCoordinateAnchor p W) (gramNonTreeCoordinateAnchor_class p W C)

theorem gramNonTreeCoordinateAnchor_class_right_inverse_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (a : GramNonTreeCoordinateOccurrence p) :
    gramNonTreeCoordinateAnchor p W (Quotient.mk p.coordinate a.val)=a :=
  (gramZeroDeficitAnchorEquiv p W hk hz).apply_symm_apply a

/-- Distinct non-tree coordinate occurrences have distinct full coordinate
classes. In particular every non-tree edge supplies two different anchors. -/
theorem gramNonTreeCoordinateClass_injective_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) :
    Function.Injective (fun a : GramNonTreeCoordinateOccurrence p => Quotient.mk p.coordinate a.val) :=
  (gramZeroDeficitAnchorEquiv p W hk hz).symm.injective

/-- Every full coordinate class has exactly one actual non-tree physical
coordinate occurrence, rather than merely at least one chosen anchor. -/
theorem gram_coordinate_class_unique_nonTree_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (C : Quotient p.coordinate) :
    ∃! a : GramCoordinateOccurrence k,
      Quotient.mk p.coordinate a=C ∧ a.1∉gramDiscoveryTreeEdges p := by
  refine ⟨(gramNonTreeCoordinateAnchor p W C).val,
    ⟨gramNonTreeCoordinateAnchor_class p W C,(gramNonTreeCoordinateAnchor p W C).property⟩,?_⟩
  intro b hb
  have he : (⟨b,hb.2⟩ : GramNonTreeCoordinateOccurrence p)=gramNonTreeCoordinateAnchor p W C := by
    apply gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz
    exact hb.1.trans (gramNonTreeCoordinateAnchor_class p W C).symm
  exact congrArg Subtype.val he

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_leaf` -/

section

/-! # An actual loop-or-singleton ear at zero Gram deficit

If there is no sample loop, a coordinate class supported at one physical
coordinate occurrence would have odd sample degree. Thus coordinate classes
consume at least two occurrences. If sample classes also all consumed at
least two positions, the exact zero-deficit identity would be impossible.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSamplePositions {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) : Finset (Fin k) :=
  Finset.univ.filter (fun i => Quotient.mk p.sample i=S)

noncomputable def gramCoordinatePositions {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : Finset (GramCoordinateOccurrence k) :=
  Finset.univ.filter (fun a => Quotient.mk p.coordinate a=C)

theorem mem_gramSamplePositions {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (i : Fin k) :
    i∈gramSamplePositions p S ↔ Quotient.mk p.sample i=S := by
  simp only [gramSamplePositions,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_gramCoordinatePositions {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (a : GramCoordinateOccurrence k) :
    a∈gramCoordinatePositions p C ↔ Quotient.mk p.coordinate a=C := by
  simp only [gramCoordinatePositions,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem twice_quotient_card_le_of_no_singleton {A : Type*} [Fintype A]
    (r : Setoid A)
    (hn : ∀ C : Quotient r,(Finset.univ.filter (fun a : A => Quotient.mk r a=C)).card≠1) :
    2*Nat.card (Quotient r)≤ Nat.card A := by
  let _ : Fintype (Quotient r) := Fintype.ofFinite _
  have htwo (C : Quotient r) :
      2≤(Finset.univ.filter (fun a : A => Quotient.mk r a=C)).card := by
    have hne : (Finset.univ.filter (fun a : A => Quotient.mk r a=C)).Nonempty := by
      induction C using Quotient.inductionOn with
      | h a => exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have hp := Finset.card_pos.mpr hne
    have hh := hn C
    omega
  have hsum : (∑ C : Quotient r,
      (Finset.univ.filter (fun a : A => Quotient.mk r a=C)).card)=Fintype.card A := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))
    rw [Fintype.card_sigma] at h
    simpa only [Fintype.card_subtype] using h
  simp only [Nat.card_eq_fintype_card]
  calc
    2*Fintype.card (Quotient r)=(∑ _C : Quotient r,(2 : ℕ)) := by simp [Nat.mul_comm]
    _≤∑ C : Quotient r,(Finset.univ.filter (fun a : A => Quotient.mk r a=C)).card :=
      Finset.sum_le_sum (fun C _ => htwo C)
    _=Fintype.card A := hsum

/-- A singleton physical coordinate class forces a genuine sample loop,
by the even degree of its actual Wick fiber at the source sample class. -/
theorem gramCoordinatePositions_not_singleton_of_no_adjacent {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hno : ∀ e : Fin k,Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e))
    (C : Quotient p.coordinate) : (gramCoordinatePositions p C).card≠1 := by
  intro hone
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hone
  have hac : Quotient.mk p.coordinate a=C := by
    apply (mem_gramCoordinatePositions p C a).mp
    rw [ha]
    exact Finset.mem_singleton_self _
  have huniq (b : GramCoordinateOccurrence k) (hb : Quotient.mk p.coordinate b=C) : b=a := by
    have hm := (mem_gramCoordinatePositions p C b).mpr hb
    rw [ha] at hm
    exact Finset.mem_singleton.mp hm
  have hs : coordinateEdgeSupport p C={a.1} := by
    apply Finset.ext
    intro e
    rw [mem_coordinateEdgeSupport_iff_exists,Finset.mem_singleton]
    constructor
    · rintro ⟨u,hu⟩
      exact congrArg Prod.fst (huniq (e,u) hu)
    · intro he
      subst e
      exact ⟨a.2,hac⟩
  have heven := gramCoordinateSupport_degree_even p W C (Quotient.mk p.sample a.1)
  rw [hs] at heven
  have hn : Quotient.mk p.sample (nextIndex a.1)≠Quotient.mk p.sample a.1 := (hno a.1).symm
  have hd : gramSampleDegree p {a.1} (Quotient.mk p.sample a.1)=1 := by
    simp [gramSampleDegree,hn]
  rw [hd] at heven
  norm_num at heven

/-- With no adjacent equal sample endpoints, every coordinate class consumes
at least two of the original 2k physical coordinate occurrences. -/
theorem gramCoordinateClass_card_le_of_no_adjacent {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hno : ∀ e : Fin k,Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e)) :
    Nat.card (Quotient p.coordinate)≤ k := by
  have h := twice_quotient_card_le_of_no_singleton p.coordinate
    (gramCoordinatePositions_not_singleton_of_no_adjacent p W hno)
  have hc : Nat.card (GramCoordinateOccurrence k)=2*k := by
    simp only [GramCoordinateOccurrence,Nat.card_prod,Nat.card_fin]
    omega
  rw [hc] at h
  omega

/-- The absence of a singleton sample class forces at least two original
cyclic positions per sample quotient class. -/
theorem gramSampleClass_twice_card_le_of_no_singleton {k : ℕ} (p : GramWickPattern k)
    (hno : ∀ S : Quotient p.sample,(gramSamplePositions p S).card≠1) :
    2*Nat.card (Quotient p.sample)≤ k := by
  have h := twice_quotient_card_le_of_no_singleton p.sample hno
  simpa only [Nat.card_fin] using h

/-- Every actual zero-deficit Gram Wick pattern has a literal cyclic sample
loop or a sample class with exactly one original position. No cactus or
noncrossing representation is assumed. -/
theorem gram_zero_deficit_leaf_alternative {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (_hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (∃ e : Fin k,Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)) ∨
      ∃ S : Quotient p.sample,(gramSamplePositions p S).card=1 := by
  by_cases hadj : ∃ e : Fin k,Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)
  · exact Or.inl hadj
  · right
    by_contra hs
    have hno : ∀ e : Fin k,Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e) := by
      intro e he
      exact hadj ⟨e,he⟩
    have hcoordinate := gramCoordinateClass_card_le_of_no_adjacent p W hno
    have hsample := gramSampleClass_twice_card_le_of_no_singleton p (fun S h => hs ⟨S,h⟩)
    unfold gramDimensionDeficit at hz
    omega

/-- A pruning-ready version retaining an actual original singleton index. -/
theorem gram_zero_deficit_ear_alternative {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (∃ e : Fin k,p.sample.r e (nextIndex e)) ∨
      ∃ i : Fin k,∀ j : Fin k,p.sample.r i j → j=i := by
  rcases gram_zero_deficit_leaf_alternative p W hk hz with h|h
  · obtain ⟨e,he⟩ := h
    exact Or.inl ⟨e,Quotient.exact he⟩
  · obtain ⟨S,hS⟩ := h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hS
    have hic : Quotient.mk p.sample i=S := by
      apply (mem_gramSamplePositions p S i).mp
      rw [hi]
      exact Finset.mem_singleton_self _
    refine Or.inr ⟨i,?_⟩
    intro j hij
    have hjc : Quotient.mk p.sample j=S := (Quotient.sound hij).symm.trans hic
    have hj := (mem_gramSamplePositions p S j).mpr hjc
    rw [hi] at hj
    exact Finset.mem_singleton.mp hj

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_supports` -/

section

/-! # Zero-deficit coordinate twins have identical actual edge supports

At zero genuine deficit every full coordinate class has one non-tree
physical coordinate occurrence. Thus its support outside the chronological
tree is a literal singleton. Actual even-support uniqueness reconstructs
all tree edges and identifies the two supports on each non-tree edge.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Off the tree, the coordinate class of a literal anchor can occur on no
other physical edge when the genuine dimension deficit is zero. -/
theorem mem_coordinateEdgeSupport_nonTree_iff_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) (b : Fin k) (hb : b∉gramDiscoveryTreeEdges p) :
    b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u)) ↔ b=e := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp h
    have hsame : (⟨(b,v),hb⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,u),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hv
    exact congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hsame
  · intro h
    subst b
    exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩

/-- The non-tree EDGE support of each zero-deficit anchor is its literal
edge singleton, rather than a supplied fundamental-cycle assumption. -/
theorem coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))\gramDiscoveryTreeEdges p={e} := by
  apply Finset.ext
  intro b
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro h
    exact (mem_coordinateEdgeSupport_nonTree_iff_of_zero_deficit p W hk hz e he u b h.2).mp h.1
  · intro h
    subst b
    exact ⟨(mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩,he⟩

/-- Every full coordinate class has a singleton non-tree edge support,
read from its checked actual anchor. -/
theorem coordinateEdgeSupport_nonTree_eq_anchor_singleton_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (C : Quotient p.coordinate) :
    coordinateEdgeSupport p C\gramDiscoveryTreeEdges p=
      {(gramNonTreeCoordinateAnchor p W C).val.1} := by
  simpa only [Prod.mk.eta, gramNonTreeCoordinateAnchor_class] using
    coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz
      (gramNonTreeCoordinateAnchor p W C).val.1 (gramNonTreeCoordinateAnchor p W C).property
      (gramNonTreeCoordinateAnchor p W C).val.2

/-- The two distinct coordinate classes of every non-tree edge are twins:
actual Wick parity forces their complete physical edge supports to coincide. -/
theorem coordinateEdgeSupport_twins_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
  apply gramCoordinateSupport_eq_of_nonTree_eq p W
  rw [coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz e he 0,
    coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz e he 1]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_blocks` -/

section

/-! # Zero-deficit twin supports partition the actual Gram edges

Each incident twin support consumes both distinct physical coordinate ports
of an edge. The zero-deficit anchor injection then makes supports from
different non-tree edges disjoint. Every physical edge belongs to one of
them, read from its actual first-coordinate anchor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The two classes on an anchor edge exhaust the two coordinates of every
edge in their common support. No graph-cycle premise is supplied. -/
theorem coordinateEdgeSupport_twin_capacity_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (b : Fin k) (hb : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0))) :
    ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
      Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} := by
  have hb' : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,1)) := by
    rw [←coordinateEdgeSupport_twins_of_zero_deficit p W hk hz e he]
    exact hb
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp hb'
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  fin_cases u <;> fin_cases v
  · exact False.elim (hne (hu.symm.trans hv))
  · change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
  · change Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,0) at hu
    change Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,1) at hv
    rw [hu,hv]
    exact Finset.pair_comm _ _
  · exact False.elim (hne (hu.symm.trans hv))

theorem coordinateEdgeSupport_eq_left_twin_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k) (he : e∉gramDiscoveryTreeEdges p)
    (u : Fin 2) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  fin_cases u
  · rfl
  · exact (coordinateEdgeSupport_twins_of_zero_deficit p W hk hz e he).symm

/-- Distinct non-tree edges have disjoint actual twin supports. -/
theorem coordinateEdgeSupport_nonTree_disjoint_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e f : Fin k)
    (he : e∉gramDiscoveryTreeEdges p) (hf : f∉gramDiscoveryTreeEdges p) (hef : e≠f) :
    Disjoint (coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)))
      (coordinateEdgeSupport p (Quotient.mk p.coordinate (f,0))) := by
  apply Finset.disjoint_left.mpr
  intro b hb he'
  have hpair := coordinateEdgeSupport_twin_capacity_of_zero_deficit p W hk hz e he b hb
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ b).mp he'
  have hm : Quotient.mk p.coordinate (f,0)∈
      ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
        Finset (Quotient p.coordinate)) := by
    fin_cases v
    · rw [←hv]
      exact Finset.mem_insert_self _ _
    · rw [←hv]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hpair] at hm
  have hc : Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,0) ∨
      Quotient.mk p.coordinate (f,0)=Quotient.mk p.coordinate (e,1) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hc with hc|hc
  · have hh : (⟨(f,0),hf⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,0),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hc
    exact hef (congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hh).symm
  · have hh : (⟨(f,0),hf⟩ : GramNonTreeCoordinateOccurrence p)=⟨(e,1),he⟩ :=
      gramNonTreeCoordinateClass_injective_of_zero_deficit p W hk hz hc
    exact hef (congrArg (fun a : GramNonTreeCoordinateOccurrence p => a.val.1) hh).symm

/-- Every original edge belongs to an actual non-tree twin support. Its
index is read from the first coordinate's checked anchor. -/
theorem coordinateEdgeSupport_nonTree_cover_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (b : Fin k) :
    ∃ e : Fin k, e∉gramDiscoveryTreeEdges p ∧
      b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  let C := Quotient.mk p.coordinate (b,0)
  let a := gramNonTreeCoordinateAnchor p W C
  have ha : Quotient.mk p.coordinate a.val=C := gramNonTreeCoordinateAnchor_class p W C
  have hb : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate a.val) :=
    (mem_coordinateEdgeSupport_iff_exists p _ b).mpr ⟨0,ha.symm⟩
  refine ⟨a.val.1,a.property,?_⟩
  rw [←coordinateEdgeSupport_eq_left_twin_of_zero_deficit p W hk hz a.val.1 a.property a.val.2]
  simpa only [Prod.mk.eta] using hb

/-- The twin support containing an edge has a unique non-tree index. -/
theorem coordinateEdgeSupport_nonTree_unique_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (b : Fin k) :
    ∃! e : Fin k, e∉gramDiscoveryTreeEdges p ∧
      b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e,0)) := by
  obtain ⟨e,he,hb⟩ := coordinateEdgeSupport_nonTree_cover_of_zero_deficit p W hk hz b
  refine ⟨e,⟨he,hb⟩,?_⟩
  intro f hf
  by_contra hfe
  exact (Finset.disjoint_left.mp
    (coordinateEdgeSupport_nonTree_disjoint_of_zero_deficit p W hk hz f e hf.1 he hfe)) hf.2 hb

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_loops` -/

section

/-! # A zero-deficit sample self-loop has literal forced Wick mates

An adjacent equal sample class is not a discovery edge. Its singleton edge
support has even boundary. Actual forest uniqueness then localizes each
coordinate class of that edge to the same singleton. The only possible mate
is its other original source/target factor with the same coordinate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

/-- A literal sample self-loop cannot introduce a new sample class. -/
theorem gram_selfLoop_not_discovery {k : ℕ} (p : GramWickPattern k) (e : Fin k)
    (hloop : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)) :
    e∉gramDiscoveryTreeEdges p := by
  intro he
  have hr := gramDiscoveryTree_rank_lt p e he
  have hh := congrArg (fun C : Quotient p.sample => (gramSampleFirst p C).val) hloop
  omega

/-- The singleton edge of a sample self-loop has zero boundary mod two. -/
theorem gram_selfLoop_singleton_boundary_zero {k : ℕ} (p : GramWickPattern k) (e : Fin k)
    (hloop : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e))
    (S : Quotient p.sample) : gramSupportBoundary p {e} S=0 := by
  have hi : gramEdgeIncidence p e S=0 := by
    by_cases hS : Quotient.mk p.sample (nextIndex e)=S
    · norm_num [gramEdgeIncidence,hloop,hS]
      exact ZMod.natCast_self 2
    · simp [gramEdgeIncidence,hloop,hS]
  simpa only [gramSupportBoundary,Finset.mem_singleton,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hi

/-- Both coordinate classes of an actual zero-deficit sample self-loop are
supported on this edge alone. -/
theorem gram_selfLoop_coordinate_support_singleton_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k)
    (hloop : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)) (u : Fin 2) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e,u))={e} := by
  have he := gram_selfLoop_not_discovery p e hloop
  apply gram_even_support_eq_of_nonTree_eq p _ {e}
    (gramCoordinateSupport_boundary_zero p W _) (gram_selfLoop_singleton_boundary_zero p e hloop)
  apply (coordinateEdgeSupport_nonTree_eq_singleton_of_zero_deficit p W hk hz e he u).trans
  apply Finset.ext
  intro b
  simp only [Finset.mem_singleton,Finset.mem_sdiff]
  constructor
  · intro hb
    subst b
    exact ⟨rfl,he⟩
  · exact And.left

/-- On a fixed edge, literal coordinate distinctness leaves just the same
factor and its source/target partner. -/
theorem gram_same_edge_factors_eq_or_flip {k : ℕ} (p : GramWickPattern k)
    (x y : GramTraceFactor k) (he : y.1=x.1)
    (hc : Quotient.mk p.coordinate (gramFactorCoordinate y)=
      Quotient.mk p.coordinate (gramFactorCoordinate x)) :
    y=x ∨ y=gramCoordinateFlipFactor x := by
  rcases x with ⟨e,u⟩
  rcases y with ⟨f,v⟩
  change f=e at he
  subst f
  fin_cases u <;> fin_cases v
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact False.elim (p.coordinate_distinct e (Quotient.exact hc))
    | exact False.elim (p.coordinate_distinct e (p.coordinate.symm (Quotient.exact hc)))

/-- A coordinate class supported on one literal edge already forces every
original mate there. This helper does not assume zero deficit or a loop. -/
theorem gram_mate_forced_of_single_edge_coordinate_support {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (x : GramTraceFactor k)
    (hsupport : coordinateEdgeSupport p (Quotient.mk p.coordinate (gramFactorCoordinate x))={x.1}) :
    W.val.val (gramFactorSlot x)=gramFactorSlot (gramCoordinateFlipFactor x) := by
  let a := gramFactorSlot x
  let y : GramTraceFactor k := (W.val.val a).1
  have hc : Quotient.mk p.coordinate (gramFactorCoordinate y)=
      Quotient.mk p.coordinate (gramFactorCoordinate x) := congrArg Prod.snd (W.property a)
  have hy : y.1∈coordinateEdgeSupport p (Quotient.mk p.coordinate (gramFactorCoordinate x)) :=
    (mem_coordinateEdgeSupport_iff_exists p _ y.1).mpr ⟨(gramFactorCoordinate y).2,hc⟩
  rw [hsupport,Finset.mem_singleton] at hy
  have hne := W.val.property.2 a
  change y≠x at hne
  have hflip : y=gramCoordinateFlipFactor x := by
    rcases gram_same_edge_factors_eq_or_flip p x y hy hc with hsame|hflip
    · exact False.elim (hne hsame)
    · exact hflip
  apply Sigma.ext hflip
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The actual zero-deficit loop pairs source and target at each same
literal coordinate. No extra local Wick matching choice is stored. -/
theorem gram_selfLoop_mate_forced_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (e : Fin k)
    (hloop : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)) (u : Fin 4) :
    W.val.val (gramFactorSlot (e,u))=gramFactorSlot (gramCoordinateFlipFactor (e,u)) := by
  apply gram_mate_forced_of_single_edge_coordinate_support p W (e,u)
  exact gram_selfLoop_coordinate_support_singleton_of_zero_deficit p W hk hz e hloop
    (gramFactorCoordinate (e,u)).2

end EllipsoidFitting.Graph.CompressedLiftGram

end
