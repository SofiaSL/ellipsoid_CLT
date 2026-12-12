import graph.offdiag.schur.collision.trace
import graph.two.slot_row_mate_recovery

/-!
# Identified source receiver

This module collects the following parts, each in its own section:

- `normal_quartet`: Literal terminal-head geometry on the original H1-colored Wick pairing. Only the four terminal colors are centered. A retained mate in the SAME original copy is still an admissible escaping mate.
- `identified_source_receiver`: A genuinely identified normal circle has a computed original source receiver. Numerical equality of two DISTINCT quotient classes is not an identification and is deliberately absent from this theorem'
-/

/-! ## `normal_quartet` -/

section

/-! Literal terminal-head geometry on the original H1-colored Wick pairing.
Only the four terminal colors are centered. A retained mate in the SAME
original copy is still an admissible escaping mate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {K d m : ℕ}

private theorem head88_finTwo_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

private theorem head88_two_pairs_cover (e f : Fin 2) (hef : e ≠ f) (g : Fin 2) :
    g=e ∨ g=f := by
  fin_cases e <;> fin_cases f <;> fin_cases g <;> simp_all

/-- One internal mate on a genuine four-slot PT component determines
both angular pairs and their inverse mates, hence closes this WHOLE head.
The conclusion concerns its exact Some-b mark, not the original copy. -/
theorem normal_internal_head_mate_forces_isolated
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (angularMatching τ l hshape).val z)
    (b : Fin K) (e u f v : Fin 2)
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hm : P.val (headSlot τ l hshape b (e,u))=headSlot τ l hshape b (f,v)) :
    Wick.CopyIsolated (headMark τ l) P (some b) := by
  have hef : e ≠ f := by
    intro he
    subst f
    rcases head88_finTwo_eq_or_rev v u with hv|hv
    · subst v
      exact (rawMatching τ l P).property.2 _ hm
    · subst v
      exact hPT _ (hm.trans (angularMatching_headSlot τ l hshape b e u).symm)
  have hc := pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (angularMatching τ l hshape) hPT
    (headSlot τ l hshape b (e,u)) hn
  change P.val ((angularMatching τ l hshape).val (headSlot τ l hshape b (e,u)))=
    (angularMatching τ l hshape).val (P.val (headSlot τ l hshape b (e,u))) at hc
  rw [angularMatching_headSlot,hm,angularMatching_headSlot] at hc
  have hmback : P.val (headSlot τ l hshape b (f,v))=headSlot τ l hshape b (e,u) := by
    have hi := congrArg P.val hm
    rw [P.property.1] at hi
    exact hi.symm
  have hcback : P.val (headSlot τ l hshape b (f,v.rev))=
      headSlot τ l hshape b (e,u.rev) := by
    have hi := congrArg P.val hc
    rw [P.property.1] at hi
    exact hi.symm
  intro z hz
  obtain ⟨⟨g,w⟩,rfl⟩ := headSlot_covers τ l hshape b z
    ((headMark_some_iff τ l z b).mp hz)
  have hh : ∃t : Fin 2 × Fin 2,
      P.val (headSlot τ l hshape b (g,w))=headSlot τ l hshape b t := by
    rcases head88_two_pairs_cover e f hef g with hg|hg
    · subst g
      rcases head88_finTwo_eq_or_rev w u with hw|hw
      · subst w;exact ⟨(f,v),hm⟩
      · subst w;exact ⟨(f,v.rev),hc⟩
    · subst g
      rcases head88_finTwo_eq_or_rev w v with hw|hw
      · subst w;exact ⟨(e,u),hmback⟩
      · subst w;exact ⟨(e,u.rev),hcback⟩
  obtain ⟨t,ht⟩ := hh
  rw [ht]
  exact headSlot_headMark τ l hshape b t

/-- On the ACTUAL marked-head survivor, each nonlarge head slot has an
external mate. No assertion is made that it leaves the original copy. -/
theorem normal_surviving_head_mate_external
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (angularMatching τ l hshape).val z)
    (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape)) :
    headMark τ l (P.val (headSlot τ l hshape b (e,u))) ≠ some b := by
  intro hi
  obtain ⟨⟨f,v⟩,hm⟩ := headSlot_covers τ l hshape b
    (P.val (headSlot τ l hshape b (e,u)))
    ((headMark_some_iff τ l _ b).mp hi)
  exact hsurv (normal_internal_head_mate_forces_isolated
    τ l hshape P hPT b e u f v hn hm.symm)

/-- The row formulation is useful for the literal source/boundary slot
split. Its forbidden row is only the centered terminal quartet. -/
theorem normal_surviving_head_mate_ne_terminal_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (angularMatching τ l hshape).val z)
    (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape)) :
    slotRow τ l (P.val (headSlot τ l hshape b (e,u))) ≠ .inr ⟨b,Fin.last (l b)⟩ := by
  intro hr
  exact normal_surviving_head_mate_external τ l hshape P hPT b e u hsurv hn
    ((headMark_some_iff τ l _ b).mpr hr)

/-- The no-common-angular-mate premise is derived from the SAME actual
numerical palette, including original source injectivity and proper ports. -/
theorem normal_numeric_surviving_head_mate_ne_terminal_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape)) :
    slotRow τ l (P.val (headSlot τ l hshape b (e,u))) ≠ .inr ⟨b,Fin.last (l b)⟩ :=
  normal_surviving_head_mate_ne_terminal_row τ l hshape P
    (X.no_common_mate hshape) b e u hsurv hn

/-- The computed terminal-row marking is literally the released87
quartet marking, on the SAME raw pairing and all constant/divX branches. -/
theorem terminal_family_head_isolated_iff
    (τ : Fin K → FramedShape) (p : Fin K → Polynomial ℝ)
    (y : Terminal.FamilyIndex τ p d m)
    (P : RawPairing τ (fun b=>Terminal.length (p b) (y b).1)) (b : Fin K) :
    Wick.CopyIsolated (headMark τ (fun b=>Terminal.length (p b) (y b).1)) P (some b)  ↔ 
      Wick.CopyIsolated (fun z : Terminal.FamilySlot y=>Terminal.familyMark y z.1) P (some b) := by
  have hm : headMark τ (fun b=>Terminal.length (p b) (y b).1)=
      (fun z : Terminal.FamilySlot y=>Terminal.familyMark y z.1) := by
    funext z
    exact headMark_eq_familyMark τ p y z
  rw [hm]
  exact Iff.rfl

/-- This directly consumes the actual87 marked-head survivor after its
checked global pairing chart. It introduces no full-copy centering gate. -/
theorem normal_terminal_family_surviving_head_mate_ne_terminal_row
    (τ : Fin K → FramedShape) (p : Fin K → Polynomial ℝ)
    (y : Terminal.FamilyIndex τ p d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ (fun b=>Terminal.length (p b) (y b).1))
    (X : SameRawLabels τ (fun b=>Terminal.length (p b) (y b).1) P d m)
    (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (fun z : Terminal.FamilySlot y=>Terminal.familyMark y z.1) P (some b))
    (hn : headSlot τ (fun b=>Terminal.length (p b) (y b).1) hshape b (e,u)∉largePairSlots
      (rawMatching τ (fun b=>Terminal.length (p b) (y b).1) P)
      (angularMatching τ (fun b=>Terminal.length (p b) (y b).1) hshape)) :
    slotRow τ (fun b=>Terminal.length (p b) (y b).1)
      (P.val (headSlot τ (fun b=>Terminal.length (p b) (y b).1) hshape b (e,u))) ≠ 
        .inr ⟨b,Fin.last (Terminal.length (p b) (y b).1)⟩ := by
  apply normal_numeric_surviving_head_mate_ne_terminal_row
    τ (fun b=>Terminal.length (p b) (y b).1) hshape P X b e u
  · intro hi
    exact hsurv ((terminal_family_head_isolated_iff τ p y P b).mp hi)
  · exact hn

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end

/-! ## `identified_source_receiver` -/

section

/-! A genuinely identified normal circle has a computed original source
receiver. Numerical equality of two DISTINCT quotient classes is not an
identification and is deliberately absent from this theorem's premises. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {K d m : ℕ}

private theorem source88_two_slot_internal_closes
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l)
    (c : Circle τ l) (hcard : Nat.card {z : Slot τ l //slotCircle τ l z=c}=2)
    (z : Slot τ l) (hz : slotCircle τ l z=c) (hp : slotCircle τ l (P.val z)=c) :
    ∀w : Slot τ l,slotCircle τ l w=c → slotCircle τ l (P.val w)=c := by
  let z0 : {w : Slot τ l //slotCircle τ l w=c}:=⟨z,hz⟩
  let z1 : {w : Slot τ l //slotCircle τ l w=c}:=⟨P.val z,hp⟩
  have hn : z1 ≠ z0 := by
    intro h
    exact P.property.2 z (congrArg Sigma.fst (congrArg Subtype.val h))
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' z0).mp hcard
  intro w hw
  let w0 : {w : Slot τ l //slotCircle τ l w=c}:=⟨w,hw⟩
  by_cases he : w0=z0
  · have he' : w=z:=congrArg Subtype.val he
    rw [he']
    exact hp
  · have he' : w0=z1:=(hu w0 he).trans (hu z1 hn).symm
    have he'' : w=P.val z:=congrArg Subtype.val he'
    rw [he'',P.property.1]
    exact hz

private theorem source88_circle_closed_indicator
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l)
    (c : Circle τ l)
    (hclosed : ∀w : Slot τ l,slotCircle τ l w=c → slotCircle τ l (P.val w)=c) :
    circleSetoid τ l P  ≤  Setoid.ker (fun q : Circle τ l=>q=c) := by
  apply Setoid.eqvGen_le
  intro i j h
  cases h with
  | edge w =>
      apply propext
      constructor
      · intro hw
        have hh:=hclosed (P.val w) hw
        rw [P.property.1] at hh
        exact hh
      · exact hclosed w

/-- A literal two-slot circle cannot retain an internal mate while being
identified with another physical circle. This applies to cyclic output
circles as well as Gram circles, with their ACTUAL trace closure. -/
theorem circle_mate_ne_of_physical_identification
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (z : Slot τ l) (c' : Circle τ l) (hne : c' ≠ slotCircle τ l z)
    (hident : Quotient.mk (circleSetoid τ l P) c'=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l z)) :
    slotCircle τ l (P.val z) ≠ slotCircle τ l z := by
  intro hp
  have hc:=source88_two_slot_internal_closes τ l P (slotCircle τ l z)
    (slotCircle_fiber_card_two τ l hshape _) z rfl hp
  have hi:=source88_circle_closed_indicator τ l P (slotCircle τ l z) hc
    (Quotient.exact hident)
  exact hne ((Iff.of_eq hi).mpr rfl)

/-- In an actual two-physical-circle class the other circle is unique.
Thus a SAME-copy source identification determines the mate's literal
source-circle address, rather than just its numerical coordinate. -/
theorem identified_normal_circle_mate_eq
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (z : Slot τ l) (c' : Circle τ l) (hne : c' ≠ slotCircle τ l z)
    (hident : Quotient.mk (circleSetoid τ l P) c'=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l z))
    (hnormal : Nat.card {c : Circle τ l //Quotient.mk (circleSetoid τ l P) c=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l z)}=2) :
    slotCircle τ l (P.val z)=c' := by
  let C:=circleSetoid τ l P
  let V:={c : Circle τ l //Quotient.mk C c=Quotient.mk C (slotCircle τ l z)}
  let v0 : V:=⟨slotCircle τ l z,rfl⟩
  let v1 : V:=⟨slotCircle τ l (P.val z),Quotient.sound (circleSetoid_mate τ l P z)⟩
  let v2 : V:=⟨c',hident⟩
  have h1 : v1 ≠ v0 := by
    intro h
    exact circle_mate_ne_of_physical_identification τ l hshape P z c' hne hident
      (congrArg Subtype.val h)
  have h2 : v2 ≠ v0:=fun h=>hne (congrArg Subtype.val h)
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' v0).mp hnormal
  exact congrArg Subtype.val ((hu v1 h1).trans (hu v2 h2).symm)

/-- Every slot on an ORIGINAL same-copy source circle is an original
source-row slot or that SAME copy's terminal boundary slot. No arbitrary
source receiver or coordinate injection is supplied. -/
theorem source_circle_slot_row_cases
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (t : Fin ((τ b).interior+2)) (z : Slot τ l)
    (hz : slotCircle τ l z=.inl ⟨b,t⟩) :
    (∃q : Fin (τ b).squares,slotRow τ l z=.inl ⟨b,q⟩) ∨
      slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩ := by
  rcases z with ⟨⟨c,u|f⟩,v⟩
  · simp only [slotCircle,Sum.inr_ne_inl] at hz
  · rcases f with ((⟨q,s⟩|u)|g)
    · change (Sum.inl (⟨c,s⟩ : SchurSourcePhysical.SourceCircles τ) : Circle τ l)=.inl ⟨b,t⟩ at hz
      have hc : c=b:=congrArg Sigma.fst (Sum.inl.inj hz)
      subst c
      exact Or.inl ⟨q,rfl⟩
    · change (Sum.inl (⟨c,_⟩ : SchurSourcePhysical.SourceCircles τ) : Circle τ l)=.inl ⟨b,t⟩ at hz
      have hc : c=b:=congrArg Sigma.fst (Sum.inl.inj hz)
      subst c
      exact Or.inr rfl
    · cases hz

/-- Actual quartet survival excludes the only nonsource boundary option.
The receiver is therefore an ORIGINAL same-copy occupied source row. -/
theorem normal_identified_source_head_mate_is_source_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (u : Fin 2)
    (t : Fin ((τ b).interior+2))
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (0,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hident : Quotient.mk (circleSetoid τ l P) (.inl ⟨b,t⟩)=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u))))
    (hnormal : Nat.card {c : Circle τ l //Quotient.mk (circleSetoid τ l P) c=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u)))}=2) :
    ∃q : Fin (τ b).squares,
      slotRow τ l (P.val (headSlot τ l hshape b (0,u)))=.inl ⟨b,q⟩ := by
  have hc:=identified_normal_circle_mate_eq τ l hshape P (headSlot τ l hshape b (0,u))
    (.inl ⟨b,t⟩) (Ne.symm (headSlot_incoming_circle_not_source τ l hshape b u ⟨b,t⟩)) hident hnormal
  rcases source_circle_slot_row_cases τ l b t (P.val (headSlot τ l hshape b (0,u))) hc with hs|hb
  · exact hs
  · exact False.elim (normal_numeric_surviving_head_mate_ne_terminal_row
      τ l hshape P X b 0 u hsurv hn hb)

/-- Identification forces the terminal sample to be one of the SAME
original injected source rows. All other source/path coincidences remain
allowed. The constant branch N=0 is included without a horizon shift. -/
theorem normal_identified_source_head_sample_mem_range
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (u : Fin 2)
    (t : Fin ((τ b).interior+2))
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (0,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hident : Quotient.mk (circleSetoid τ l P) (.inl ⟨b,t⟩)=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u))))
    (hnormal : Nat.card {c : Circle τ l //Quotient.mk (circleSetoid τ l P) c=
      Quotient.mk (circleSetoid τ l P) (slotCircle τ l (headSlot τ l hshape b (0,u)))}=2) :
    Terminal.path (X.data b) (Fin.last (l b))∈Set.range (Terminal.rows (X.data b)) := by
  obtain ⟨q,hq⟩:=normal_identified_source_head_mate_is_source_row
    τ l hshape P X b u t hsurv hn hident hnormal
  refine ⟨q,?_⟩
  have he:=X.rowSetoid_le (rowSetoid_mate τ l P (headSlot τ l hshape b (0,u)))
  rw [hq,headSlot_row] at he
  exact he

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end
