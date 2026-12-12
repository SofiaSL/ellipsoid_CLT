import graph.critical.R_incoming
import graph.critical.exceptional_forest_actual
import graph.exceptional.packet_recovery
import graph.minimal
import graph.critical.zero_circle_root
import graph.defect_port_cut

/-!
# Global direction code

This module collects the following parts, each in its own section:

- `C0_mate_decoder`: Actual qualitative mate reconstruction at zero S-middle-circle mass
- `C0_minimal_reconstruction`: The actual C0 qualitative packet reconstructs a minimal marked pattern
- `global_direction_code`: Global regular-row directions from component bits at critical C0
-/

/-! ## `C0_mate_decoder` -/

section

/-!
# Actual qualitative mate reconstruction at zero S-middle-circle mass

The finite code contains the actual restricted exceptional packet, the
actual F/R block word, regular-row direction bits, and normalized full row
stars in fixed original-shape coordinates. It contains NO entering-mate or
component-start images. Entering mates are derived from the chronological
LAST-row induction, actual S anchors, and actual S/R boundary geometry.

This is qualitative injectivity of the mate map. The full direction/star
functions below deliberately make no sharp count claim. The centered trace
bound still requires their compression and owner-mode synchronization.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem first_block_row_not_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (b : Fin (Shapes ts i).squares) : squareLast p ⟨i,b⟩≠i := by
  intro hl
  let a := squareSeed ts ⟨i,b⟩
  have hclass := W.mate_square_class a
  have hlow := firstAppearance_le p.square Sigma.fst (slotSquare ts (W.mate a))
  have hhigh := le_lastAppearance p.square Sigma.fst (slotSquare ts (W.mate a))
  have hefirst := congrArg (firstAppearance p.square Sigma.fst) hclass
  have helast := congrArg (lastAppearance p.square Sigma.fst) hclass
  have ha : slotSquare ts a=⟨i,b⟩ := slotSquare_squareSeed ts ⟨i,b⟩
  change squareFirst p (slotSquare ts (W.mate a))=squareFirst p (slotSquare ts a) at hefirst
  change squareLast p (slotSquare ts (W.mate a))=squareLast p (slotSquare ts a) at helast
  rw [ha,hF.1 b] at hefirst
  rw [ha,hl] at helast
  change squareFirst p (slotSquare ts (W.mate a))≤(W.mate a).1.1 at hlow
  change (W.mate a).1.1 ≤ squareLast p (slotSquare ts (W.mate a)) at hhigh
  rw [hefirst] at hlow
  rw [helast] at hhigh
  have he : (W.mate a).1.1=i := le_antisymm hhigh hlow
  have hablock : a.1.1=i := congrArg Sigma.fst ha
  exact W.mate_block_ne a (he.trans hablock.symm)

/-- All LAST rows are reconstructed by actual chronological induction.
Every R entering mate is derived, and every S component is actually anchored
at a known exceptional row. Earlier S FIRST rows are not assumed decoded.
-/
theorem C0_mates_eq_of_exceptional_directions_and_full_stars {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hstar : FullRegularStarsAgree ts W V)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0) :
    W.mate=V.mate := by
  have hlastRows (n : ℕ) : ∀ i : Fin k, i.val=n →
      ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩ →
      squareLast p ⟨i,b⟩=i → FullRowMatesAgree ts W V ⟨i,b⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi b hb hbl
      have hprior (x : FourierSlotOccurrence (Shapes ts)) (hx : x.1.1 < i)
          (hr : RegularSquare ts p (slotSquare ts x))
          (hl : squareLast p (slotSquare ts x)=x.1.1) : W.mate x=V.mate x := by
        have hlt : x.1.1.val < n := by change x.1.1.val < i.val at hx; omega
        have hh := ih x.1.1.val hlt x.1.1 rfl x.1.2.1 hr hl
        exact hh ⟨x.1.2.2,x.2⟩
      rcases blockStep_trichotomy p i with hFi | hRi | hSi
      · exact False.elim (first_block_row_not_last ts W i hFi b hbl)
      · have hin := R_incoming_mates_agree_of_prior_last ts d hp hNo W V
          hF hR hreg hdir hex hCp hCq i hRi hprior
        exact R_block_rows_mates_agree_of_incoming ts W V hreg hdir hstar hex
          i hRi ((hR i).mp hRi) hprior hin b
      · have hSq : MiddleBlockStep q i :=
          ⟨fun hf => hSi.1 ((hF i).mpr hf),fun hr => hSi.2 ((hR i).mpr hr)⟩
        exact S_last_rows_mates_agree_of_no_middle_circles ts d hp hq W V
          hreg hdir hstar hex i hSi (hCp i hSi) (hCq i hSq) hprior b hb hbl
  apply Equiv.ext
  intro a
  by_cases ha : RegularSquare ts p (slotSquare ts a)
  · by_cases hl : squareLast p (slotSquare ts a)=a.1.1
    · exact hlastRows a.1.1.val a.1.1 rfl a.1.2.1 ha hl ⟨a.1.2.2,a.2⟩
    · have hm : RegularSquare ts p (slotSquare ts (W.mate a)) := by
        simpa only [RegularSquare,slotSquare,W.mate_square_class a] using ha
      have hml := regular_mate_last_of_not_last ts W a ha hl
      have hh := hlastRows (W.mate a).1.1.val (W.mate a).1.1 rfl
        (W.mate a).1.2.1 hm hml ⟨(W.mate a).1.2.2,(W.mate a).2⟩
      change W.mate (W.mate a)=V.mate (W.mate a) at hh
      have hh' := congrArg V.mate hh
      rw [W.mate_involutive a,V.mate_involutive (W.mate a)] at hh'
      exact hh'.symm
  · exact hex a ha

noncomputable def actualC0BlockTags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) : Bool × Bool := (decide (FirstBlockStep p i),decide (LastBlockStep p i))

noncomputable def actualC0Directions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) : Bool := decide (squareLast p b=b.1)

noncomputable def actualC0FullStars {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) : Equiv.Perm FourSlot.Slot :=
  if hb : RegularSquare ts p b then
    normalizedMateStar ts (globalPairRowCoordinates ts) W b hb else Equiv.refl _

abbrev C0QualitativeCode {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (M N : ℕ) := JointRowPartition.DecoratedCode M N ×
  (Fin k → Bool × Bool) × (SquareOccurrence (Shapes ts) → Bool) ×
  (SquareOccurrence (Shapes ts) → Equiv.Perm FourSlot.Slot)

/-- This actual finite packet has no mate-reference field. Full row-star
functions are retained here solely for the qualitative injectivity theorem.
-/
noncomputable def actualC0QualitativeCode {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst=X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N) (W : OverlapWickWitness p) :
    C0QualitativeCode ts M N :=
  (JointRowPartition.exceptionalPacketCode ts p e hX address W,
    actualC0BlockTags ts p,actualC0Directions ts p,actualC0FullStars ts W)

/-- Equal actual finite codes reconstruct the complete actual mate map at
C=0. This does not assert that they reconstruct arbitrary extra circle
identifications or that this qualitative alphabet has the sharp size.
-/
theorem C0_mates_eq_of_qualitative_code_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0) (hNo : NoAdjacentFR p)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hXp : middleOccurrences p.square Sigma.fst=X)
    (hXq : middleOccurrences q.square Sigma.fst=X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    (hc : actualC0QualitativeCode ts p e hXp address W=
      actualC0QualitativeCode ts q e hXq address V) : W.mate=V.mate := by
  have hpacket := congrArg Prod.fst hc
  have htags := congrArg (fun c : C0QualitativeCode ts M N => c.2.1) hc
  have hdirs := congrArg (fun c : C0QualitativeCode ts M N => c.2.2.1) hc
  have hstars := congrArg (fun c : C0QualitativeCode ts M N => c.2.2.2) hc
  have hE := JointRowPartition.exceptionalSquareOccurrences_eq_of_packetCode_eq
    ts p q e hXp hXq address W V hpacket
  have hreg (b : SquareOccurrence (Shapes ts)) : RegularSquare ts p b ↔ RegularSquare ts q b := by
    have he : (b∈exceptionalSquareOccurrences p) ↔ b∈exceptionalSquareOccurrences q := by rw [hE]
    simpa only [exceptionalSquareOccurrences,exceptionalOccurrences,Finset.mem_filter,
      Finset.mem_univ,true_and,RegularSquare,exceptionalSquares] using not_congr he
  apply C0_mates_eq_of_exceptional_directions_and_full_stars ts d hp hq hNo W V
  · intro i
    have hh := congrArg Prod.fst (congrFun htags i)
    change decide (FirstBlockStep p i)=decide (FirstBlockStep q i) at hh
    exact decide_eq_decide.mp hh
  · intro i
    have hh := congrArg Prod.snd (congrFun htags i)
    change decide (LastBlockStep p i)=decide (LastBlockStep q i) at hh
    exact decide_eq_decide.mp hh
  · exact hreg
  · intro b _
    have hh := congrFun hdirs b
    change decide (squareLast p b=b.1)=decide (squareLast q b=b.1) at hh
    exact decide_eq_decide.mp hh
  · intro b hb hqb
    have hh := congrFun hstars b
    simpa only [actualC0QualitativeCode,actualC0FullStars,dite_eq_left hb,
      dite_eq_left hqb] using hh
  · intro a ha
    have hm : slotSquare ts a∈exceptionalSquareOccurrences p := by
      simpa only [exceptionalSquareOccurrences,exceptionalOccurrences,Finset.mem_filter,
        Finset.mem_univ,true_and,RegularSquare,exceptionalSquares,not_not] using ha
    exact JointRowPartition.mate_eq_on_exceptional_of_packetCode_eq
      ts p q e hXp hXq address W V hpacket a hm
  · exact hCp
  · exact hCq

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `C0_minimal_reconstruction` -/

section

/-!
# The actual C0 qualitative packet reconstructs a minimal marked pattern

Global mate equality determines all generated circle and square relations.
For minimal marked patterns with the same literal marks, the qualitative
code therefore reconstructs the full pattern and its actual Wick witness.
The full star alphabet is still retained, so no sharp count is claimed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open MinimalMarkedWick

/-- There are no unrecorded circle identifications in this statement: both
patterns are their actual minimal marked Wick quotients. -/
theorem C0_minimal_patterns_eq_of_qualitative_code_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0) (hNo : NoAdjacentFR p)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hXp : middleOccurrences p.square Sigma.fst=X)
    (hXq : middleOccurrences q.square Sigma.fst=X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    {C : Type*} {copy : Fin k → C} (marks : WithinCopyCollisionMarks (Shapes ts) copy)
    (hMp : marks.Realized p) (hMq : marks.Realized q)
    (hminp : p=pattern W marks hMp) (hminq : q=pattern V marks hMq)
    (hc : actualC0QualitativeCode ts p e hXp address W=
      actualC0QualitativeCode ts q e hXq address V) : p=q := by
  have hm := C0_mates_eq_of_qualitative_code_eq ts d p q hp hq hNo e hXp hXq
    address W V hCp hCq hc
  exact hminp.trans ((pattern_eq_of_mate_eq W V marks hMp hMq hm).trans hminq.symm)

/-- Equal actual qualitative records recover the entire dependent pair of
minimal pattern and coordinate-family Wick witness. -/
theorem C0_minimal_witnesses_eq_of_qualitative_code_eq {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0) (hNo : NoAdjacentFR p)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hXp : middleOccurrences p.square Sigma.fst=X)
    (hXq : middleOccurrences q.square Sigma.fst=X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    {C : Type*} {copy : Fin k → C} (marks : WithinCopyCollisionMarks (Shapes ts) copy)
    (hMp : marks.Realized p) (hMq : marks.Realized q)
    (hminp : p=pattern W marks hMp) (hminq : q=pattern V marks hMq)
    (hc : actualC0QualitativeCode ts p e hXp address W=
      actualC0QualitativeCode ts q e hXq address V) :
    (⟨p,W⟩ : Σ r : TraceOverlapPattern (Shapes ts), OverlapWickWitness r)=⟨q,V⟩ := by
  have hm := C0_mates_eq_of_qualitative_code_eq ts d p q hp hq hNo e hXp hXq
    address W V hCp hCq hc
  have he := C0_minimal_patterns_eq_of_qualitative_code_eq ts d p q hp hq hNo e hXp hXq
    address W V hCp hCq marks hMp hMq hminp hminq hc
  subst q
  have hw : W=V := OverlapWickWitness.mate_injective hm
  cases hw
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_direction_code` -/

section

/-!
# Global regular-row directions from component bits at critical C0

Only S-block positions and the fixed literal exceptional-row support determine
the direction-code domain.  On an S block there is one bit per local component
after removing exceptional rows.  F/R tags determine directions elsewhere.
No row address, target row, or entering-mate image is part of this record.

The alphabet has at most `2^(|S|+4|E|)` elements.  At critical C0, the actual
exceptional support has at most three times as many rows as S positions,
giving the exponential bound `2^(13|S|)`.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open JointRowPartition

noncomputable def directionExceptionalRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) :
    Finset (Fin (Shapes ts i).squares) :=
  Finset.univ.filter (fun a => (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∈ E)

@[simp] theorem mem_directionExceptionalRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (a : Fin (Shapes ts i).squares) :
    a ∈ directionExceptionalRows ts E i ↔ (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∈ E := by
  simp only [directionExceptionalRows,Finset.mem_filter,Finset.mem_univ,true_and]

abbrev GlobalDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (E : Finset (SquareOccurrence (Shapes ts))) :=
  ∀ i : S, LocalDirectionCode ts i.val (directionExceptionalRows ts E i.val)

noncomputable def actualGlobalDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts))) :
    GlobalDirectionCode ts S E :=
  fun i => actualLocalDirectionCode ts p i.val (directionExceptionalRows ts E i.val)

theorem directionExceptionalRows_sum_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (∑ i : S, (directionExceptionalRows ts E i.val).card) ≤ E.card := by
  classical
  let f : (Σ i : S, directionExceptionalRows ts E i.val) → E := fun x =>
    ⟨⟨x.1.val,x.2.val⟩,(mem_directionExceptionalRows ts E x.1.val x.2.val).mp x.2.property⟩
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hrow : (⟨i.val,a.val⟩ : SquareOccurrence (Shapes ts)) = ⟨j.val,b.val⟩ :=
      congrArg Subtype.val h
    have hij : i=j := Subtype.ext (congrArg Sigma.fst hrow)
    subst j
    have hab : a=b := Subtype.ext (eq_of_heq (Sigma.mk.inj hrow).2)
    subst b
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma,Fintype.card_coe] using hcard

theorem globalDirectionCode_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    Nat.card (GlobalDirectionCode ts S E) ≤ 2^(S.card+4*E.card) := by
  classical
  change Nat.card (∀ i : S, LocalDirectionCode ts i.val (directionExceptionalRows ts E i.val)) ≤ _
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : S, 2^(1+4*(directionExceptionalRows ts E i.val).card) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _)
        (fun i _ => localDirectionCode_card_le ts i.val (directionExceptionalRows ts E i.val))
    _ = 2^(∑ i : S, (1+4*(directionExceptionalRows ts E i.val).card)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2^(S.card+4*E.card) := by
      apply Nat.pow_le_pow_right (by decide : 0<2)
      have hsum := directionExceptionalRows_sum_card_le ts S E
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_coe,smul_eq_mul,mul_one,← Finset.mul_sum]
      omega

/-- The shared packet determines the exceptional support; on its complement
S-component bits and the F/R tags determine all actual LAST directions. -/
theorem regular_last_directions_of_globalDirectionCode_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hSp : ∀ i, i∈S ↔ MiddleBlockStep p i)
    (hSq : ∀ i, i∈S ↔ MiddleBlockStep q i)
    (hEp : exceptionalSquareOccurrences p=E) (hEq : exceptionalSquareOccurrences q=E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    (hc : actualGlobalDirectionCode ts p S E=actualGlobalDirectionCode ts q S E) :
    ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1) := by
  rintro ⟨i,a⟩ ha
  rcases blockStep_trichotomy p i with hFi | hRi | hSi
  · have hlastp := square_first_lt_last d p
      (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) hp ⟨i,a⟩
    have hlastq := square_first_lt_last d q
      (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) hq ⟨i,a⟩
    rw [hFi.1 a] at hlastp
    rw [((hF i).mp hFi).1 a] at hlastq
    exact iff_of_false (ne_of_gt hlastp) (ne_of_gt hlastq)
  · exact iff_of_true (hRi.1 a) (((hR i).mp hRi).1 a)
  · have hi : i∈S := (hSp i).mpr hSi
    have hSqi := (hSq i).mp hi
    have hregularp (b : Fin (Shapes ts i).squares)
        (hb : b∉directionExceptionalRows ts E i) : RegularSquare ts p ⟨i,b⟩ := by
      apply (regularSquare_iff_not_exceptionalOccurrence ts p _).mpr
      rw [hEp]
      exact fun he => hb ((mem_directionExceptionalRows ts E i b).mpr he)
    have hregularq (b : Fin (Shapes ts i).squares)
        (hb : b∉directionExceptionalRows ts E i) : RegularSquare ts q ⟨i,b⟩ := by
      apply (regularSquare_iff_not_exceptionalOccurrence ts q _).mpr
      rw [hEq]
      exact fun he => hb ((mem_directionExceptionalRows ts E i b).mpr he)
    have haretained : a∉directionExceptionalRows ts E i := by
      intro hae
      apply (regularSquare_iff_not_exceptionalOccurrence ts p _).mp ha
      rw [hEp]
      exact (mem_directionExceptionalRows ts E i a).mp hae
    exact last_directions_eq_of_localDirectionCode_eq ts d p q hp hq i
      (hCp i hSi) (hCq i hSqi) (directionExceptionalRows ts E i)
      hregularp hregularq (congrFun hc ⟨i,hi⟩) a haretained

/-- Cross-pattern exceptional-packet equality supplies the common literal
row support. The only further direction payload is the S-component code. -/
theorem regular_last_directions_of_packet_and_component_codes {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p≠0) (hq : overlapMoment d q≠0)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hXp : middleOccurrences p.square Sigma.fst=X)
    (hXq : middleOccurrences q.square Sigma.fst=X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hpacket : exceptionalPacketCode ts p e hXp address W=exceptionalPacketCode ts q e hXq address V)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hSp : ∀ i, i∈S ↔ MiddleBlockStep p i)
    (hSq : ∀ i, i∈S ↔ MiddleBlockStep q i)
    (hEp : exceptionalSquareOccurrences p=E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    (hc : actualGlobalDirectionCode ts p S E=actualGlobalDirectionCode ts q S E) :
    ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1) := by
  have hE := exceptionalSquareOccurrences_eq_of_packetCode_eq ts p q e hXp hXq address W V hpacket
  exact regular_last_directions_of_globalDirectionCode_eq ts d p q hp hq S E hSp hSq
    hEp (hE.symm.trans hEp) hF hR hCp hCq hc

theorem globalDirectionCode_card_le_critical_C0 {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p≠0)
    (hcritical : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (hC : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hS : ∀ i, i∈S ↔ MiddleBlockStep p i) (hE : exceptionalSquareOccurrences p=E) :
    Nat.card (GlobalDirectionCode ts S E) ≤ 2^(13*S.card) := by
  have hScard : S.card=middleStepCount p := by
    change S.card=(Finset.univ.filter (MiddleBlockStep p)).card
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hS i
  have hmid := middleOccurrences_card_eq_middleStepCount_of_critical_C0 ts d p hp hcritical hC
  have hexc := exceptionalOccurrences_card_le_three_middle p.square Sigma.fst
    (square_within_block_injective ts p)
  change (exceptionalSquareOccurrences p).card ≤ 3*(middleOccurrences p.square Sigma.fst).card at hexc
  rw [hE,hmid,← hScard] at hexc
  exact (globalDirectionCode_card_le ts S E).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
