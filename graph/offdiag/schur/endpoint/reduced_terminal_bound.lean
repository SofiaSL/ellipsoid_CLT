import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.multi.walk.clean.full_signed_family
import graph.offdiag.schur.endpoint.normal_factor_matching
import graph.offdiag.schur.endpoint.singleton_circle_sharp
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.terminal_size_bound
import graph.finite.quotient.boundary_merge

/-!
# Reduced terminal bound

This module collects the following parts, each in its own section:

- `clean_stream_reindex`: Complete signed clean-stream reindex on the TRUE nonsingleton-row subdomain of the original centered Schur endpoint family. The original centered-group filter and actual projector-sector numerical ker
- `dirty_failure_cover`: Literal failure cover for the actual Gram edges. Normal generated circles and actual PT commutation reconstruct all eight original mates; only a bad circle, a genuine retained endpoint hit or an angul
- `dirty_card_bound`: Genuine cardinal bounds on the actual dirty-edge cover. Singleton circle classes are retained explicitly, before any loop reduction.
- `reduced_terminal_bound`: Actual endpoint continuation and true clean-stream terminal size. Literal no original one-edge loop and real nonsingleton rows are explicit; no complete leading reduction or sharp terminal count is as
-/

/-! ## `clean_stream_reindex` -/

section

/-! Complete signed clean-stream reindex on the TRUE nonsingleton-row
subdomain of the original centered Schur endpoint family. The original
centered-group filter and actual projector-sector numerical kernel remain
inside the same reconstructed raw pairing. No analytic estimate is made. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
open MultiWalkSource.RawCleanUnitState
variable {j : ℕ}

noncomputable local instance round64EndpointRawFintype (l : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing l):=Fintype.ofFinite _
noncomputable local instance round64EndpointWalkRawFintype (l : Fin j→ℕ) :
    Fintype (MultiWalkSource.RawPairing (endpointSourceDegree j) l):=Fintype.ofFinite _
noncomputable local instance round64EndpointStreamFintype (n : ℕ) (l : Fin j→ℕ) :
    Fintype {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n //
      cleanStreamProfile c=l}:=Fintype.ofFinite _

noncomputable def decodedEndpointRaw {n : ℕ} (l : Fin j→ℕ)
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n //
      cleanStreamProfile c=l}) : SchurEndpointRawPairing l :=
  (multiWalkRawEquiv l).symm (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c))

/-- The exact eight original mate equalities are the generic clean-cell
predicate, with the original two independent port permutations. -/
theorem multiWalk_cleanPartner_iff (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (a b : MultiWalkSource.Edge l) :
    MultiWalkSource.CleanPartner (endpointSourceDegree j) l (multiWalkRawEquiv l P) a b ↔
      a≠b ∧ ∃π η : Equiv.Perm (Fin 2),∀u t : Fin 2,
        P.val (gramSlot l a.1 a.2 u t)=gramSlot l b.1 b.2 (π u) (η t) := by
  constructor
  · rintro ⟨hne,π,η,hm⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    apply (multiWalkSlotEquiv l).injective
    calc
      multiWalkSlotEquiv l (P.val (gramSlot l a.1 a.2 u t)) =
          (multiWalkRawEquiv l P).val (multiWalkSlotEquiv l (gramSlot l a.1 a.2 u t)) :=
        (multiWalkRawEquiv_mate l P _).symm
      _ = (multiWalkRawEquiv l P).val (MultiWalkSource.gramSlot (endpointSourceDegree j) l a u t) :=
        congrArg (multiWalkRawEquiv l P).val (multiWalkSlotEquiv_gramSlot l a.1 a.2 u t)
      _ = MultiWalkSource.gramSlot (endpointSourceDegree j) l b (π u) (η t) := hm u t
      _ = multiWalkSlotEquiv l (gramSlot l b.1 b.2 (π u) (η t)) :=
        (multiWalkSlotEquiv_gramSlot l b.1 b.2 (π u) (η t)).symm
  · rintro ⟨hne,π,η,hm⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    calc
      (multiWalkRawEquiv l P).val (MultiWalkSource.gramSlot (endpointSourceDegree j) l a u t) =
          (multiWalkRawEquiv l P).val (multiWalkSlotEquiv l (gramSlot l a.1 a.2 u t)) :=
        congrArg (multiWalkRawEquiv l P).val (multiWalkSlotEquiv_gramSlot l a.1 a.2 u t).symm
      _ = multiWalkSlotEquiv l (P.val (gramSlot l a.1 a.2 u t)) := multiWalkRawEquiv_mate l P _
      _ = multiWalkSlotEquiv l (gramSlot l b.1 b.2 (π u) (η t)) :=
        congrArg (multiWalkSlotEquiv l) (hm u t)
      _ = MultiWalkSource.gramSlot (endpointSourceDegree j) l b (π u) (η t) :=
        multiWalkSlotEquiv_gramSlot l b.1 b.2 (π u) (η t)

/-- This is the existing complete parser, transported through the actual
original-color Equiv. Every original signed summand is retained. -/
theorem sum_endpoint_rows_eq_complete_cleanStreams (l : Fin j→ℕ)
    (f : SchurEndpointRawPairing l→ℝ) :
    (∑P : SchurEndpointRawPairing l,if physicalNoSingletonRows l P then f P else 0)=
      ∑n : Fin ((∑b,l b)+1),
        (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
          cleanStreamProfile c=l},f (decodedEndpointRaw l c))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  calc
    _=∑Q : MultiWalkSource.RawPairing (endpointSourceDegree j) l,
        if MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j) l Q
        then f ((multiWalkRawEquiv l).symm Q) else 0 := by
      apply Fintype.sum_equiv (multiWalkRawEquiv l)
      intro P
      have hd:=multiWalk_noSingletonRows_iff l P
      by_cases hp : physicalNoSingletonRows l P
      · have hq:=hd.mpr hp
        simp only [ite_eq_left hp,ite_eq_left hq,Equiv.symm_apply_apply]
      · have hq : ¬MultiWalkSource.NoSingletonRows (endpointSourceDegree j)
            (endpointSourceAttachment j) l (multiWalkRawEquiv l P) := fun h=>hp (hd.mp h)
        simp only [ite_eq_right hp,ite_eq_right hq]
    _=_:=sum_raw_rows_eq_complete_cleanStreams l (fun Q=>f ((multiWalkRawEquiv l).symm Q))

/-- The exact signed projector sector with its original proper numerical
fiber. No inequality, numerical independence, or terminal filter is used. -/
noncomputable def signedEndpointSectorKernel {l : Fin j→ℕ} (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (d m : ℕ) : ℝ :=
  (-(d : ℝ)⁻¹)^(j-S.card)*(Nat.card (NumericSectorLabels P S d m) : ℝ)*
    (d : ℝ)⁻¹^(2*((∑b,l b)+j))

theorem sum_endpoint_centered_sector_rows_eq_cleanStreams
    (l : Fin j→ℕ) (S : Finset (Fin j)) (d m : ℕ) :
    (∑P : SchurEndpointRawPairing l,
      if physicalNoSingletonRows l P ∧EverySchurEndpointGroupCrosses P
      then signedEndpointSectorKernel P S d m else 0)=
      ∑n : Fin ((∑b,l b)+1),
        (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
          cleanStreamProfile c=l},
          if EverySchurEndpointGroupCrosses (decodedEndpointRaw l c)
          then signedEndpointSectorKernel (decodedEndpointRaw l c) S d m else 0)/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  calc
    _=∑P : SchurEndpointRawPairing l,if physicalNoSingletonRows l P then
        (if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      by_cases hr : physicalNoSingletonRows l P <;>
        by_cases hc : EverySchurEndpointGroupCrosses P <;> simp only [hr,hc,and_self,
          false_and,true_and,ite_true,ite_false]
    _=_:=sum_endpoint_rows_eq_complete_cleanStreams l
      (fun P=>if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `dirty_failure_cover` -/

section

/-! Literal failure cover for the actual Gram edges. Normal generated
circles and actual PT commutation reconstruct all eight original mates;
only a bad circle, a genuine retained endpoint hit or an angular fault can
prevent a clean cell. Original numerical port inequalities remain explicit. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- One entered mate, its literal angular companion and both normal
circle classes determine the complete generic clean partner. -/
theorem endpoint_cleanPartner_of_normal_entered (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (a b : EndpointGramEdge l) (v t : Fin 2)
    (hC : ∀u : Fin 2,(quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=2)
    (hm : P.val (gramSlot l a.1 a.2 0 0)=gramSlot l b.1 b.2 v t)
    (hflip : P.val (gramSlot l a.1 a.2 1 0)=gramSlot l b.1 b.2 v.rev t) :
    MultiWalkSource.CleanPartner (endpointSourceDegree j) l (multiWalkRawEquiv l P) a b := by
  let R := sectorCircleSetoid P S
  have hmate (u w : Fin 2) : Quotient.mk R (slotCircle l (P.val (gramSlot l a.1 a.2 u w)))=
      Quotient.mk R (endpointGramCircle l a u) := by
    exact (Quotient.sound ((le_sup_left : circleSetoid P ≤ R)
      (circleSetoid_mate P (gramSlot l a.1 a.2 u w)))).trans
        (congrArg (Quotient.mk R) (slotCircle_gramSlot l a.1 a.2 u w))
  have hab : a≠b := by
    intro he
    subst b
    have hq := hmate 0 0
    rw [hm,slotCircle_gramSlot] at hq
    fin_cases v
    · exact endpointGramCircle_normal_mate_ne P S a 0 0 (hC 0)
        (by rw [hm,slotCircle_gramSlot];rfl)
    · have hh := congrArg X.circle hq
      change (X.gram a.1 a.2).2=(X.gram a.1 a.2).1 at hh
      exact X.gram_distinct a.1 a.2 hh.symm
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 v
  let η : Equiv.Perm (Fin 2) := Equiv.swap 0 t
  have hp0 : π 0=v := Equiv.swap_apply_left _ _
  have hp1 : π 1=v.rev := by fin_cases v <;> rfl
  have he0 : η 0=t := Equiv.swap_apply_left _ _
  have he1 : η 1=t.rev := by fin_cases t <;> rfl
  have hfirst (u : Fin 2) : P.val (gramSlot l a.1 a.2 u 0)=gramSlot l b.1 b.2 (π u) t := by
    fin_cases u
    · change P.val (gramSlot l a.1 a.2 0 0)=gramSlot l b.1 b.2 (π 0) t
      rw [hp0]
      exact hm
    · change P.val (gramSlot l a.1 a.2 1 0)=gramSlot l b.1 b.2 (π 1) t
      rw [hp1]
      exact hflip
  apply (multiWalk_cleanPartner_iff l P a b).mpr
  refine ⟨hab,π,η,?_⟩
  intro u w
  have hcir : endpointGramCircle l a u ≠ endpointGramCircle l b (π u) := by
    intro he
    have hc := congrArg (fun c : (Σb : Fin j,Fin (l b) × Fin 2) =>
      (⟨c.1,c.2.1⟩ : EndpointGramEdge l)) (Sum.inl.inj he)
    exact hab hc
  fin_cases w
  · change P.val (gramSlot l a.1 a.2 u 0)=gramSlot l b.1 b.2 (π u) (η 0)
    rw [he0]
    exact hfirst u
  · have hs := endpointGramCircle_normal_complement P S a b u (π u) 0 t hcir (hC u) (hfirst u)
    change P.val (gramSlot l a.1 a.2 u 1)=gramSlot l b.1 b.2 (π u) t.rev at hs
    change P.val (gramSlot l a.1 a.2 u 1)=gramSlot l b.1 b.2 (π u) (η 1)
    rw [he1]
    exact hs

/-- Complete cover of dirty edges on the SAME original numerical sector.
It does not assume a nonsingleton-row reduction or a no-leading selector. -/
theorem endpoint_dirtyEdge_failure_cover (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (a : EndpointGramEdge l)
    (hd : ¬∃b,MultiWalkSource.CleanPartner (endpointSourceDegree j) l (multiWalkRawEquiv l P) a b) :
    (∃u : Fin 2,(quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card≠2) ∨
        a ∈ endpointRetainedHitEdges l P ∨ a ∈ endpointAngularFaultEdges l P := by
  by_cases hC : ∀u : Fin 2,(quotientPhysicalSupport (sectorCircleSetoid P S)
    (Quotient.mk _ (endpointGramCircle l a u))).card=2
  · obtain ⟨⟨w,t⟩,hw⟩ := (circleSlotEquiv l).surjective (P.val (gramSlot l a.1 a.2 0 0))
    cases w with
    | inr w =>
      rcases w with ⟨b,v⟩
      exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨((b,v),t),hw.symm⟩⟩))
    | inl w =>
      rcases w with ⟨b,e,v⟩
      have hm : P.val (gramSlot l a.1 a.2 0 0)=gramSlot l b e v t := hw.symm
      by_cases ha : a ∈ endpointAngularFaultEdges l P
      · exact Or.inr (Or.inr ha)
      · have hc : P.val ((angularMatching l).val (gramSlot l a.1 a.2 0 0))=
            (angularMatching l).val (P.val (gramSlot l a.1 a.2 0 0)) := by
          by_contra hn
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,0,hn⟩)
        have hf : P.val (gramSlot l a.1 a.2 1 0)=gramSlot l b e v.rev t := by
          simpa only [hm,angularMatching_gramSlot,show (0 : Fin 2).rev=1 by decide] using hc
        exact False.elim (hd ⟨⟨b,e⟩,endpoint_cleanPartner_of_normal_entered P S X a ⟨b,e⟩ v t hC hm hf⟩)
  · push Not at hC
    exact Or.inl hC

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `dirty_card_bound` -/

section

/-! Genuine cardinal bounds on the actual dirty-edge cover. Singleton
circle classes are retained explicitly, before any loop reduction. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ} {l : Fin j→ℕ}

noncomputable def endpointBadCircleEdges (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) : Finset (EndpointGramEdge l) :=
  Finset.univ.filter (fun a => ∃u : Fin 2,
    (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card≠2)

theorem endpointBadCircleEdges_card_le_nonregular (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) :
    (endpointBadCircleEdges P S).card ≤
      (QuotientNormalCut.nonregularRows (sectorCircleSetoid P S)).card := by
  let ports : {a // a ∈ endpointBadCircleEdges P S} → Fin 2 :=
    fun a => Classical.choose (Finset.mem_filter.mp a.property).2
  let enc : {a // a ∈ endpointBadCircleEdges P S} →
      {c // c ∈ QuotientNormalCut.nonregularRows (sectorCircleSetoid P S)} := fun a =>
    ⟨endpointGramCircle l a.val (ports a),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Classical.choose_spec (Finset.mem_filter.mp a.property).2⟩⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have he : endpointGramCircle l a.val (ports a)=
        endpointGramCircle l b.val (ports b) := congrArg Subtype.val h
    exact congrArg (fun c : (Σb : Fin j,Fin (l b)×Fin 2) =>
      (⟨c.1,c.2.1⟩ : EndpointGramEdge l)) (Sum.inl.inj he)
  have hc := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

theorem endpointBadCircleEdges_card_le_continuation_singletons
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) :
    (endpointBadCircleEdges P S).card ≤
      3*quotientContinuationCost (sectorCircleSetoid P S)+
        (quotientSingletonClasses (sectorCircleSetoid P S)).card :=
  (endpointBadCircleEdges_card_le_nonregular P S).trans
    (QuotientNormalCut.nonregularRows_card_le _)

theorem endpointDirtyEdges_card_le_failure_resources
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) :
    Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l (multiWalkRawEquiv l P)) ≤
      (endpointBadCircleEdges P S).card+(endpointRetainedHitEdges l P).card+
        (endpointAngularFaultEdges l P).card := by
  let D : Finset (EndpointGramEdge l) := Finset.univ.filter (fun a =>
    ¬∃b,MultiWalkSource.CleanPartner (endpointSourceDegree j) l (multiWalkRawEquiv l P) a b)
  have hc : Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l (multiWalkRawEquiv l P))=
      D.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hs : D ⊆ endpointBadCircleEdges P S ∪endpointRetainedHitEdges l P ∪
      endpointAngularFaultEdges l P := by
    intro a ha
    rcases endpoint_dirtyEdge_failure_cover P S X a (Finset.mem_filter.mp ha).2 with hb|hb|hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hb)))
    · exact Finset.mem_union.mpr (Or.inr hb)
  rw [hc]
  calc
    _≤(endpointBadCircleEdges P S ∪endpointRetainedHitEdges l P ∪
        endpointAngularFaultEdges l P).card := Finset.card_le_card hs
    _≤(endpointBadCircleEdges P S ∪endpointRetainedHitEdges l P).card+
        (endpointAngularFaultEdges l P).card := Finset.card_union_le _ _
    _≤_ := Nat.add_le_add_right (Finset.card_union_le _ _) _

theorem endpointDirtyEdges_card_le_continuation_singletons_slack
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) :
    (Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
      (multiWalkRawEquiv l P)) : ℤ) ≤
      3*(quotientContinuationCost (sectorCircleSetoid P S) : ℤ)+
        ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ)+
          4*j+20*endpointPairSlack l P := by
  have h := endpointDirtyEdges_card_le_failure_resources P S X
  have hb := endpointBadCircleEdges_card_le_continuation_singletons P S
  have hr := endpointRetainedHitEdges_card_le_four_blocks l P
  have ha := endpointAngularFaultEdges_card_le_twenty_slack l X.samples X.gram X.root
    P X.preserving X.gram_distinct
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `reduced_terminal_bound` -/

section

/-! Actual endpoint continuation and true clean-stream terminal size.
Literal no original one-edge loop and real nonsingleton rows are explicit;
no complete leading reduction or sharp terminal count is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {j d m : ℕ} {l : Fin j→ℕ}

/-- Exact row/circle continuation ledger, retaining genuine singleton
classes and the signed projector's actual inactive cardinal. -/
theorem endpointContinuation_ledger (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) :
    2*(quotientContinuationCost (rowSetoid P) : ℤ)+
        (quotientContinuationCost (sectorCircleSetoid P S) : ℤ)+2+
          2*((j-S.card : ℕ) : ℤ)=
      2*endpointSectorTraceDeficit P S+
        2*((quotientSingletonClasses (rowSetoid P)).card : ℤ)+
          ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) := by
  have hr:=quotientContinuationCost_identity (rowSetoid P)
  have hc:=quotientContinuationCost_identity (sectorCircleSetoid P S)
  have hR : Fintype.card (Row l)=(∑b,l b)+j :=
    (Nat.card_eq_fintype_card).symm.trans (row_card l)
  have hC : Fintype.card (Circle l)=2*((∑b,l b)+j) :=
    (Nat.card_eq_fintype_card).symm.trans (circle_card l)
  rw [hR] at hr
  rw [hC] at hc
  unfold endpointSectorTraceDeficit
  omega

/-- The real physical nonsingleton-row domain excludes singleton
quotient classes; no numerical injectivity is used. -/
theorem endpointRowSingletonClasses_card_eq_zero (P : SchurEndpointRawPairing l)
    (hrows : physicalNoSingletonRows l P) :
    (quotientSingletonClasses (rowSetoid P)).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨a,rfl⟩:=Quotient.exists_rep q
  have h1 : (quotientPhysicalSupport (rowSetoid P)
      (Quotient.mk _ a)).card=1 := (Finset.mem_filter.mp hq).2
  obtain ⟨b,hba,hrel⟩:=hrows a
  exact hba ((quotientPhysicalSupport_card_one_iff (rowSetoid P) a).mp h1 b hrel)

/-- A conservative inequality from the exact ledger. The omitted
constant2 and inactive cost are nonnegative, never negative resources. -/
theorem endpointContinuation_le_deficit_singletons (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (hrows : physicalNoSingletonRows l P) :
    2*(quotientContinuationCost (rowSetoid P) : ℤ)+
      (quotientContinuationCost (sectorCircleSetoid P S) : ℤ) ≤
        2*endpointSectorTraceDeficit P S+
          ((quotientSingletonClasses (sectorCircleSetoid P S)).card : ℤ) := by
  have h:=endpointContinuation_ledger P S
  rw [endpointRowSingletonClasses_card_eq_zero P hrows] at h
  omega

/-- Both physical representative embeddings are literal inverses and
reflect the actual row relation. They give exact continuation-cost equality. -/
theorem multiWalkRow_continuationCost_eq (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    quotientContinuationCost (MultiWalkSource.rowSetoid (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P))=
        quotientContinuationCost (rowSetoid P) := by
  let R:=rowSetoid P
  let Q:=MultiWalkSource.rowSetoid (endpointSourceDegree j)
    (endpointSourceAttachment j) l (multiWalkRawEquiv l P)
  let e:=multiWalkRowEquiv l
  have hforward : ∀a b,R.r a b↔Q.r (e a) (e b) :=
    fun a b=>(multiWalkRow_rel_iff l P a b).symm
  have hbackward : ∀a b,Q.r a b↔R.r (e.symm a) (e.symm b) := by
    intro a b
    obtain ⟨a,rfl⟩:=e.surjective a
    obtain ⟨b,rfl⟩:=e.surjective b
    simpa only [Equiv.symm_apply_apply] using multiWalkRow_rel_iff l P a b
  exact Nat.le_antisymm
    (quotientContinuationCost_le_embedding Q R e.symm.toEmbedding hbackward)
    (quotientContinuationCost_le_embedding R Q e.toEmbedding hforward)

/-- This packages a SAME original raw P and its complete oriented strand
labels; the row field is proved through the actual physical chart. -/
noncomputable def endpointCleanState (P : SchurEndpointRawPairing l) {N : ℕ}
    (E : MultiWalkSource.CleanRunLabels (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P) N)
    (hrows : physicalNoSingletonRows l P) :
    MultiWalkSource.RawCleanUnitState (endpointSourceDegree j) (endpointSourceAttachment j) N where
  length:=l
  raw:=multiWalkRawEquiv l P
  labels:=E
  rows:=(multiWalk_noSingletonRows_iff l P).mpr hrows

/-- Actual terminal size on the stated reduced/no-original-loop domain.
No complete leading-forest reduction or sharp count is inferred here. -/
theorem endpoint_cleanStream_terminal_size_le_deficit
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hloop : ∀a : EndpointGramEdge l,¬endpointGramInternalLoop l P a)
    {N : ℕ} (E : MultiWalkSource.CleanRunLabels (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P) N) :
    ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      12*endpointSectorTraceDeficit P S+25*(j : ℤ)+200*endpointPairSlack l P := by
  have ht:=cleanStreamEquiv_terminal_size_le_original_charge (endpointCleanState P E hrows)
  have hk : quotientContinuationCost
      (MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j)
        (endpointCleanState P E hrows).length (endpointCleanState P E hrows).raw)=
          quotientContinuationCost (rowSetoid P) := multiWalkRow_continuationCost_eq l P
  rw [hk] at ht
  have hdirty : Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j)
      (endpointCleanState P E hrows).length (endpointCleanState P E hrows).raw)=
        Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
          (multiWalkRawEquiv l P)) := rfl
  rw [hdirty] at ht
  have htZ : ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      2*(Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
        (multiWalkRawEquiv l P)) : ℤ)+(j : ℤ)+
          3*(quotientContinuationCost (rowSetoid P) : ℤ) := by
    simp only [Fintype.card_fin] at ht
    exact_mod_cast ht
  have hd:=endpointDirtyEdges_card_le_continuation_singletons_slack P S X
  have hs:=endpointSingletonCircleClasses_card_le_twenty_slack P S X hloop
  have hl:=endpointContinuation_le_deficit_singletons P S hrows
  omega

/-- At j=2q, actual angular faults spend only the genuine dimension
surplus Delta-q. This is a size bound, not a normalized terminal count. -/
theorem endpoint_cleanStream_terminal_size_le_half_order_surplus
    (hj : 0 < j) (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hc : EverySchurEndpointGroupCrosses P)
    (hrows : physicalNoSingletonRows l P)
    (hloop : ∀a : EndpointGramEdge l,¬endpointGramInternalLoop l P a)
    {N : ℕ} (E : MultiWalkSource.CleanRunLabels (endpointSourceDegree j)
      (endpointSourceAttachment j) l (multiWalkRawEquiv l P) N)
    {q : ℕ} (hjq : j=2*q) :
    ((∑b,(cleanStreamEquiv (endpointCleanState P E hrows)).1.val.length b : ℕ) : ℤ) ≤
      62*(q : ℤ)+412*(endpointSectorTraceDeficit P S-(q : ℤ)) := by
  have ht:=endpoint_cleanStream_terminal_size_le_deficit P S X hrows hloop E
  have hc:=endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack hj l P X.samples X.gram
    X.root X.preserving X.gram_distinct hc S
  have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
