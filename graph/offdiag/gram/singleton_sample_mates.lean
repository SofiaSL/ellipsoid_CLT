import graph.offdiag.gram.active_sample_support

/-! # Original Wick mates at a singleton sample position

The singleton sample fiber has exactly the incoming target ports and the
outgoing source ports. Coordinate distinctness forbids mates on the same
side. The original Wick involution therefore induces an actual bijection
of the two coordinate ports across the incoming and outgoing Gram edges.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def gramSuccessorEquiv (k : ℕ) : Fin k≃Fin k :=
  Equiv.ofBijective nextIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨traceNextIndex_injective,rfl⟩)

noncomputable def gramPrevIndex {k : ℕ} (i : Fin k) : Fin k := (gramSuccessorEquiv k).symm i

@[simp] theorem gram_next_prev {k : ℕ} (i : Fin k) : nextIndex (gramPrevIndex i)=i :=
  (gramSuccessorEquiv k).apply_symm_apply i

@[simp] theorem gram_prev_next {k : ℕ} (i : Fin k) : gramPrevIndex (nextIndex i)=i :=
  (gramSuccessorEquiv k).symm_apply_apply i

theorem gramPrevIndex_ne_self {k : ℕ} (hk : 2≤ k) (i : Fin k) : gramPrevIndex i≠i := by
  intro hi
  have hn := gram_next_prev i
  rw [hi] at hn
  have hv := congrArg Fin.val hn
  change (i.val+1)%k=i.val at hv
  have hib := i.isLt
  by_cases he : i.val+1=k
  · rw [he,Nat.mod_self] at hv
    omega
  · have hl : i.val+1< k := by omega
    rw [Nat.mod_eq_of_lt hl] at hv
    omega

def gramCoordinateRightFactor {k : ℕ} (a : GramCoordinateOccurrence k) : GramTraceFactor k :=
  gramCoordinateFlipFactor (gramCoordinateLeftFactor a)

@[simp] theorem gramCoordinateRightFactor_coordinate {k : ℕ} (a : GramCoordinateOccurrence k) :
    gramFactorCoordinate (gramCoordinateRightFactor a)=a := by
  simp only [gramCoordinateRightFactor,gramCoordinateFlipFactor_coordinate,
    gramCoordinateLeftFactor_coordinate]

@[simp] theorem gramCoordinateLeftFactor_sample {k : ℕ} (a : GramCoordinateOccurrence k) :
    gramFactorSample (gramCoordinateLeftFactor a)=a.1 := by
  rcases a with ⟨e,u⟩
  fin_cases u <;> rfl

@[simp] theorem gramCoordinateRightFactor_sample {k : ℕ} (a : GramCoordinateOccurrence k) :
    gramFactorSample (gramCoordinateRightFactor a)=nextIndex a.1 := by
  rcases a with ⟨e,u⟩
  fin_cases u <;> rfl

private theorem gram_left_reconstruct {k : ℕ} (x : GramTraceFactor k) (hx : x.2.val<2) :
    gramCoordinateLeftFactor (gramFactorCoordinate x)=x := by
  rcases x with ⟨e,u⟩
  fin_cases u <;> norm_num at hx <;> rfl

private theorem gram_right_reconstruct {k : ℕ} (x : GramTraceFactor k) (hx : ¬x.2.val<2) :
    gramCoordinateRightFactor (gramFactorCoordinate x)=x := by
  rcases x with ⟨e,u⟩
  fin_cases u <;> norm_num at hx <;> rfl

def gramOutgoingSlot {k : ℕ} (i : Fin k) (u : Fin 2) : GramWickSlot k :=
  gramFactorSlot (gramCoordinateLeftFactor (i,u))

def gramIncomingSlot {k : ℕ} (e : Fin k) (u : Fin 2) : GramWickSlot k :=
  gramFactorSlot (gramCoordinateRightFactor (e,u))

@[simp] theorem gramOutgoingSlot_coordinate {k : ℕ} (i : Fin k) (u : Fin 2) :
    gramFactorCoordinate (gramOutgoingSlot i u).1=(i,u) := gramCoordinateLeftFactor_coordinate _

@[simp] theorem gramIncomingSlot_coordinate {k : ℕ} (e : Fin k) (u : Fin 2) :
    gramFactorCoordinate (gramIncomingSlot e u).1=(e,u) := gramCoordinateRightFactor_coordinate _

@[simp] theorem gramOutgoingSlot_sample {k : ℕ} (i : Fin k) (u : Fin 2) :
    gramFactorSample (gramOutgoingSlot i u).1=i := gramCoordinateLeftFactor_sample _

@[simp] theorem gramIncomingSlot_sample {k : ℕ} (e : Fin k) (u : Fin 2) :
    gramFactorSample (gramIncomingSlot e u).1=nextIndex e := gramCoordinateRightFactor_sample _

private theorem gramFactorSlot_eta {k : ℕ} (x : GramWickSlot k) : gramFactorSlot x.1=x := by
  rcases x with ⟨f,r⟩
  have hr : r=0 := Subsingleton.elim _ _
  subst r
  rfl

theorem gramCoordinateClass_port_injective {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    Function.Injective (fun u : Fin 2 => Quotient.mk p.coordinate (e,u)) := by
  intro u v h
  fin_cases u <;> fin_cases v
  all_goals first
    | rfl
    | exact False.elim (p.coordinate_distinct e (Quotient.exact h))
    | exact False.elim (p.coordinate_distinct e (p.coordinate.symm (Quotient.exact h)))

/-- The actual sample fiber has only its two incoming and two outgoing
original factors. This is a literal statement before choosing any pairing. -/
theorem gram_singleton_sample_factor_cases {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) (x : GramTraceFactor k)
    (hx : Quotient.mk p.sample (gramFactorSample x)=Quotient.mk p.sample i) :
    (∃ u : Fin 2,x=gramCoordinateLeftFactor (i,u)) ∨
      ∃ u : Fin 2,x=gramCoordinateRightFactor (gramPrevIndex i,u) := by
  have hs : gramFactorSample x=i := hsingle _ (p.sample.symm (Quotient.exact hx))
  by_cases hleft : x.2.val<2
  · have he : x.1=i := by simpa only [gramFactorSample_of_source x hleft] using hs
    refine Or.inl ⟨(gramFactorCoordinate x).2,?_⟩
    exact (gram_left_reconstruct x hleft).symm.trans
      (congrArg gramCoordinateLeftFactor (Prod.ext he rfl))
  · have hn : nextIndex x.1=i := by simpa only [gramFactorSample_of_target x hleft] using hs
    have he : x.1=gramPrevIndex i := traceNextIndex_injective (hn.trans (gram_next_prev i).symm)
    refine Or.inr ⟨(gramFactorCoordinate x).2,?_⟩
    exact (gram_right_reconstruct x hleft).symm.trans
      (congrArg gramCoordinateRightFactor (Prod.ext he rfl))

theorem gram_singleton_sample_slot_cases {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) (x : GramWickSlot k)
    (hx : Quotient.mk p.sample (gramFactorSample x.1)=Quotient.mk p.sample i) :
    (∃ u : Fin 2,x=gramOutgoingSlot i u) ∨
      ∃ u : Fin 2,x=gramIncomingSlot (gramPrevIndex i) u := by
  rcases gram_singleton_sample_factor_cases p i hsingle x.1 hx with ⟨u,hu⟩|⟨u,hu⟩
  · exact Or.inl ⟨u,(gramFactorSlot_eta x).symm.trans (congrArg gramFactorSlot hu)⟩
  · exact Or.inr ⟨u,(gramFactorSlot_eta x).symm.trans (congrArg gramFactorSlot hu)⟩

/-- The actual port map reads the coordinate of the ORIGINAL raw mate. -/
noncomputable def gramSingletonPortMap {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (i : Fin k) (u : Fin 2) : Fin 2 :=
  (gramFactorCoordinate (W.val.val (gramOutgoingSlot i u)).1).2

/-- Every outgoing mate crosses to the actual incoming edge. Same-edge
source/source mates would violate literal coordinate distinctness and color. -/
theorem gram_singleton_outgoing_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) (u : Fin 2) :
    W.val.val (gramOutgoingSlot i u)=
      gramIncomingSlot (gramPrevIndex i) (gramSingletonPortMap W i u) := by
  have hs := congrArg Prod.fst (W.property (gramOutgoingSlot i u))
  change Quotient.mk p.sample (gramFactorSample (W.val.val (gramOutgoingSlot i u)).1)=
    Quotient.mk p.sample (gramFactorSample (gramOutgoingSlot i u).1) at hs
  rw [gramOutgoingSlot_sample] at hs
  rcases gram_singleton_sample_slot_cases p i hsingle (W.val.val (gramOutgoingSlot i u)) hs with
    ⟨v,hv⟩|⟨v,hv⟩
  · have hc := congrArg Prod.snd (W.property (gramOutgoingSlot i u))
    change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramOutgoingSlot i u)).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate (gramOutgoingSlot i u).1) at hc
    rw [hv,gramOutgoingSlot_coordinate,gramOutgoingSlot_coordinate] at hc
    have he := gramCoordinateClass_port_injective p i hc
    have hn := W.val.property.2 (gramOutgoingSlot i u)
    apply False.elim
    apply hn
    rw [hv,he]
  · have hm : gramSingletonPortMap W i u=v := by
      change (gramFactorCoordinate (W.val.val (gramOutgoingSlot i u)).1).2=v
      rw [hv,gramIncomingSlot_coordinate]
    rw [hm]
    exact hv

theorem gramSingletonPortMap_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) :
    Function.Injective (gramSingletonPortMap W i) := by
  intro u v h
  have hm : W.val.val (gramOutgoingSlot i u)=W.val.val (gramOutgoingSlot i v) := by
    rw [gram_singleton_outgoing_mate p W i hsingle u,
      gram_singleton_outgoing_mate p W i hsingle v,h]
  have ho := W.val.val.injective hm
  have hc := congrArg (fun x : GramWickSlot k => (gramFactorCoordinate x.1).2) ho
  simpa only [gramOutgoingSlot_coordinate] using hc

/-- The cross-edge orientation is an actual permutation of two ports. -/
noncomputable def gramSingletonPortEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) : Fin 2≃Fin 2 :=
  Equiv.ofBijective (gramSingletonPortMap W i)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramSingletonPortMap_injective p W i hsingle,rfl⟩)

/-- The original reverse mate is retained, not replaced by a compatible
pairing after a coordinate relabeling. -/
theorem gram_singleton_incoming_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) (v : Fin 2) :
    W.val.val (gramIncomingSlot (gramPrevIndex i) v)=
      gramOutgoingSlot i ((gramSingletonPortEquiv p W i hsingle).symm v) := by
  let E := gramSingletonPortEquiv p W i hsingle
  change W.val.val (gramIncomingSlot (gramPrevIndex i) v)=gramOutgoingSlot i (E.symm v)
  have h := gram_singleton_outgoing_mate p W i hsingle (E.symm v)
  change W.val.val (gramOutgoingSlot i (E.symm v))=
    gramIncomingSlot (gramPrevIndex i) (E (E.symm v)) at h
  rw [E.apply_symm_apply] at h
  rw [←h]
  exact W.val.property.1 (gramOutgoingSlot i (E.symm v))

theorem gram_singleton_coordinate_port_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) (u : Fin 2) :
    Quotient.mk p.coordinate (gramPrevIndex i,gramSingletonPortEquiv p W i hsingle u)=
      Quotient.mk p.coordinate (i,u) := by
  have hc := congrArg Prod.snd (W.property (gramOutgoingSlot i u))
  rw [gram_singleton_outgoing_mate p W i hsingle u] at hc
  simpa [gramSingletonPortEquiv,gramPatternCoordinate] using hc

private theorem finTwoEquiv_orientation (E : Fin 2≃Fin 2) :
    (∀ u,E u=u) ∨ (∀ u,E u=u.rev) := by
  have hcases (u : Fin 2) : u=0 ∨ u=1 := by fin_cases u <;> simp
  rcases hcases (E 0) with h0|h0
  · have h1 : E 1=1 := by
      rcases hcases (E 1) with h1|h1
      · have hc := E.injective (h0.trans h1.symm)
        norm_num at hc
      · exact h1
    left
    intro u
    fin_cases u
    · exact h0
    · exact h1
  · have h1 : E 1=0 := by
      rcases hcases (E 1) with h1|h1
      · exact h1
      · have hc := E.injective (h0.trans h1.symm)
        norm_num at hc
    right
    intro u
    fin_cases u
    · simpa using h0
    · simpa using h1

/-- Exactly the two possible port orientations remain in the actual mate
formulas: identity or reversal. No global zero-deficit premise is used. -/
theorem gram_singleton_mate_orientations {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i) :
    (∀ u : Fin 2,W.val.val (gramOutgoingSlot i u)=gramIncomingSlot (gramPrevIndex i) u) ∨
      (∀ u : Fin 2,W.val.val (gramOutgoingSlot i u)=gramIncomingSlot (gramPrevIndex i) u.rev) := by
  let E := gramSingletonPortEquiv p W i hsingle
  rcases finTwoEquiv_orientation E with h|h
  · left
    intro u
    have hm := gram_singleton_outgoing_mate p W i hsingle u
    change W.val.val (gramOutgoingSlot i u)=gramIncomingSlot (gramPrevIndex i) (E u) at hm
    rw [h u] at hm
    exact hm
  · right
    intro u
    have hm := gram_singleton_outgoing_mate p W i hsingle u
    change W.val.val (gramOutgoingSlot i u)=gramIncomingSlot (gramPrevIndex i) (E u) at hm
    rw [h u] at hm
    exact hm

end EllipsoidFitting.Graph.CompressedLiftGram
