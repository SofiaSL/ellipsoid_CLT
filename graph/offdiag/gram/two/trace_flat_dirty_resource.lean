import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.finite.quotient.singleton_sector_counts
import graph.multi.walk.clean.terminal_size_bound

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof MatchingEdges MatchingFiber
variable {d m : ℕ}

private theorem two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

private theorem nativeSlotCircle_gram (l : Fin 2 → ℕ)
    (a : MultiWalkSource.Edge l) (u t : Fin 2) :
    nativeSlotCircle l (MultiWalkSource.gramSlot sourceDegree l a u t)=
      (.inr ⟨a.1,(a.2,u)⟩ : NativeCircle l) := by
  rcases a with ⟨b,e⟩
  fin_cases u <;> fin_cases t <;> rfl

private theorem nativeCircleClosed_le_kernel (l : Fin 2  →  ℕ) (P : NativeRaw l) (c : NativeCircle l)
    (hc : ∀z,nativeSlotCircle l z=c  →  nativeSlotCircle l (P.val z)=c) :
    fullCircleSetoid l P  ≤  Setoid.ker (fun a : NativeCircle l => a=c) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    apply propext
    constructor
    · intro hp
      have hh := hc (P.val z) hp
      rw [P.property.1] at hh
      exact hh
    · exact hc z

/-- Normal full circle support forbids an internal mate. This covers the
protected H1 circles as well as all path circles. -/
theorem nativeNormalCircle_mate_ne (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (c : NativeCircle l) (t : Fin 2)
    (hc : (quotientPhysicalSupport (fullCircleSetoid l P) (Quotient.mk _ c)).card=2) :
    nativeSlotCircle l (P.val (nativeCircleSlotEquiv l (c,t)))  ≠  c := by
  intro hm
  obtain ⟨⟨a,v⟩,hv⟩ := (nativeCircleSlotEquiv l).surjective (P.val (nativeCircleSlotEquiv l (c,t)))
  have ha : a=c := by rw [←hv,nativeCircleSlotEquiv_circle] at hm; exact hm
  subst a
  have hvt : v  ≠  t := by
    intro he
    subst v
    exact (nativeRawSlotMatching l P).property.2 _ hv.symm
  have hvr : v=t.rev := by
    rcases two_eq_or_rev v t with h|h
    · exact False.elim (hvt h)
    · exact h
  have hmate : P.val (nativeCircleSlotEquiv l (c,t))=nativeCircleSlotEquiv l (c,t.rev) :=
    hv.symm.trans (congrArg (fun w => nativeCircleSlotEquiv l (c,w)) hvr)
  have hclosed : ∀z,nativeSlotCircle l z=c  →  nativeSlotCircle l (P.val z)=c := by
    intro z hz
    obtain ⟨⟨a,w⟩,rfl⟩ := (nativeCircleSlotEquiv l).surjective z
    rw [nativeCircleSlotEquiv_circle] at hz
    subst a
    rcases two_eq_or_rev w t with rfl|rfl
    · rw [hmate,nativeCircleSlotEquiv_circle]
    · have hh := congrArg P.val hmate
      rw [P.property.1] at hh
      rw [←hh,nativeCircleSlotEquiv_circle]
  have hker := nativeCircleClosed_le_kernel l P c hclosed
  have hs : quotientPhysicalSupport (fullCircleSetoid l P) (Quotient.mk _ c) ⊆ {c} := by
    intro a ha
    apply Finset.mem_singleton.mpr
    have h := hker (Quotient.exact (Finset.mem_filter.mp ha).2)
    exact (Iff.of_eq h).mpr rfl
  have h := Finset.card_le_card hs
  simp only [Finset.card_singleton] at h
  omega

/-- The complementary half of a true normal two-circle class is forced
by the original pairing; no coordinate-pair cardinal premise is added. -/
theorem nativeNormalCircle_complement (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (c a : NativeCircle l) (t v : Fin 2) (hca : c  ≠  a)
    (hc : (quotientPhysicalSupport (fullCircleSetoid l P) (Quotient.mk _ c)).card=2)
    (hm : P.val (nativeCircleSlotEquiv l (c,t))=nativeCircleSlotEquiv l (a,v)) :
    P.val (nativeCircleSlotEquiv l (c,t.rev))=nativeCircleSlotEquiv l (a,v.rev) := by
  let R := fullCircleSetoid l P
  have hclass (z : NativeSlots l) : Quotient.mk R (nativeSlotCircle l (P.val z))=
      Quotient.mk R (nativeSlotCircle l z) := Quotient.sound (fullCircleSetoid_mate l P z)
  have hq : Quotient.mk R a=Quotient.mk R c := by
    have hh := hclass (nativeCircleSlotEquiv l (c,t))
    rw [hm,nativeCircleSlotEquiv_circle,nativeCircleSlotEquiv_circle] at hh
    exact hh
  have hs : ({c,a} : Finset (NativeCircle l)) ⊆ quotientPhysicalSupport R (Quotient.mk R c) := by
    intro b hb
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hb) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  have heq : ({c,a} : Finset (NativeCircle l))=quotientPhysicalSupport R (Quotient.mk R c) :=
    Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair hca,hc])
  have hmem : nativeSlotCircle l (P.val (nativeCircleSlotEquiv l (c,t.rev))) ∈
      quotientPhysicalSupport R (Quotient.mk R c) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(hclass _).trans
      (congrArg (Quotient.mk R) (nativeCircleSlotEquiv_circle l c t.rev))⟩
  rw [←heq] at hmem
  have hne := nativeNormalCircle_mate_ne l P c t.rev hc
  have htarget : nativeSlotCircle l (P.val (nativeCircleSlotEquiv l (c,t.rev)))=a := by
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem) with h|h
    · exact False.elim (hne h)
    · exact h
  obtain ⟨⟨b,w⟩,hw⟩ := (nativeCircleSlotEquiv l).surjective (P.val (nativeCircleSlotEquiv l (c,t.rev)))
  have hb : b=a := by rw [←hw,nativeCircleSlotEquiv_circle] at htarget; exact htarget
  subst b
  have hwv : w  ≠  v := by
    intro h
    subst w
    have hh := P.val.injective (hw.symm.trans hm.symm)
    have hh' := (nativeCircleSlotEquiv l).injective hh
    have ht := congrArg Prod.snd hh'
    fin_cases t <;> norm_num at ht
  have hwr : w=v.rev := by
    rcases two_eq_or_rev w v with h|h
    · exact False.elim (hwv h)
    · exact h
  exact hw.symm.trans (congrArg (fun t => nativeCircleSlotEquiv l (a,t)) hwr)

private theorem nativeSlot_source_or_gram (l : Fin 2  →  ℕ) (z : NativeSlots l) :
    (∃f : SourceFactor,z=⟨.inl f,(0 : Fin 1)⟩) ∨
      ∃a : MultiWalkSource.Edge l,∃u t : Fin 2,z=MultiWalkSource.gramSlot sourceDegree l a u t := by
  obtain ⟨⟨c,t⟩,rfl⟩ := (nativeCircleSlotEquiv l).surjective z
  cases c with
  | inl c => rcases c with ⟨b,u⟩; exact Or.inl ⟨(b,(finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (t,u)),rfl⟩
  | inr c => rcases c with ⟨b,e,u⟩; exact Or.inr ⟨⟨b,e⟩,u,t,rfl⟩

def NativeEnteredRetained (l : Fin 2  →  ℕ) (P : NativeRaw l) (a : MultiWalkSource.Edge l) : Prop :=
  ∃f : SourceFactor,P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)=⟨.inl f,(0 : Fin 1)⟩

noncomputable def nativeRetainedHitEdges (l : Fin 2  →  ℕ) (P : NativeRaw l) : Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (NativeEnteredRetained l P)

noncomputable def nativeBadCircleEdges (l : Fin 2  →  ℕ) (P : NativeRaw l) : Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃u : Fin 2,
    (quotientPhysicalSupport (fullCircleSetoid l P) (Quotient.mk _ (.inr ⟨a.1,(a.2,u)⟩))).card  ≠  2)

/-- Literal clean reconstruction from normal C supports and an actual
commuting entry. The proper pair excludes the self-edge branch. -/
theorem nativeCleanPartner_of_normal_entered (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (L : ProperNumericLabels l P d m) (a b : MultiWalkSource.Edge l) (v t : Fin 2)
    (hC : ∀u : Fin 2,(quotientPhysicalSupport (fullCircleSetoid l P)
      (Quotient.mk _ (.inr ⟨a.1,(a.2,u)⟩))).card=2)
    (hm : P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)=MultiWalkSource.gramSlot sourceDegree l b v t)
    (hf : P.val (MultiWalkSource.gramSlot sourceDegree l a 1 0)=MultiWalkSource.gramSlot sourceDegree l b v.rev t) :
    MultiWalkSource.CleanPartner sourceDegree l P a b := by
  have hmate (u w : Fin 2) : Quotient.mk (fullCircleSetoid l P)
      (nativeSlotCircle l (P.val (MultiWalkSource.gramSlot sourceDegree l a u w)))=
      Quotient.mk _ (.inr ⟨a.1,(a.2,u)⟩) := by
    have h : (fullCircleSetoid l P).r
        (nativeSlotCircle l (P.val (MultiWalkSource.gramSlot sourceDegree l a u w)))
        (nativeSlotCircle l (MultiWalkSource.gramSlot sourceDegree l a u w)) :=
      fullCircleSetoid_mate l P (MultiWalkSource.gramSlot sourceDegree l a u w)
    rw [nativeSlotCircle_gram] at h
    exact Quotient.sound h
  have hab : a  ≠  b := by
    intro he
    subst b
    have hq := hmate 0 0
    rw [hm,nativeSlotCircle_gram] at hq
    fin_cases v
    · apply nativeNormalCircle_mate_ne l P (.inr ⟨a.1,(a.2,0)⟩) 0 (hC 0)
      change nativeSlotCircle l (P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0))=
        (.inr ⟨a.1,(a.2,0)⟩ : NativeCircle l)
      have hm0 : P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)=
          MultiWalkSource.gramSlot sourceDegree l a 0 t := hm
      rw [hm0,nativeSlotCircle_gram]
    · change Quotient.mk (fullCircleSetoid l P) (.inr ⟨a.1,(a.2,1)⟩)=
        Quotient.mk _ (.inr ⟨a.1,(a.2,0)⟩) at hq
      exact L.property.2 a.1 a.2 (congrArg L.val.2 hq.symm)
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 v
  let η : Equiv.Perm (Fin 2) := gramCorePathSidePerm t
  have hp0 : π 0=v := Equiv.swap_apply_left _ _
  have hp1 : π 1=v.rev := by fin_cases v <;> rfl
  have ht0 : η 0=t := gramCorePathSidePerm_zero t
  have ht1 : η 1=t.rev := by fin_cases t <;> rfl
  have hfirst (u : Fin 2) : P.val (MultiWalkSource.gramSlot sourceDegree l a u 0)=
      MultiWalkSource.gramSlot sourceDegree l b (π u) t := by
    fin_cases u
    · change P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)=
        MultiWalkSource.gramSlot sourceDegree l b (π 0) t
      rw [hp0]
      exact hm
    · change P.val (MultiWalkSource.gramSlot sourceDegree l a 1 0)=
        MultiWalkSource.gramSlot sourceDegree l b (π 1) t
      rw [hp1]
      exact hf
  refine ⟨hab,π,η,?_⟩
  intro u w
  have hne : (.inr ⟨a.1,(a.2,u)⟩ : NativeCircle l)  ≠  .inr ⟨b.1,(b.2,π u)⟩ := by
    intro h
    exact hab (congrArg (fun c : Σb : Fin 2,Fin (l b) × Fin 2 =>
      (⟨c.1,c.2.1⟩ : MultiWalkSource.Edge l)) (Sum.inr.inj h))
  fin_cases w
  · change P.val (MultiWalkSource.gramSlot sourceDegree l a u 0)=
      MultiWalkSource.gramSlot sourceDegree l b (π u) (η 0)
    rw [ht0]
    exact hfirst u
  · have h := nativeNormalCircle_complement l P (.inr ⟨a.1,(a.2,u)⟩)
      (.inr ⟨b.1,(b.2,π u)⟩) 0 t hne (hC u) (hfirst u)
    change P.val (MultiWalkSource.gramSlot sourceDegree l a u 1)=
      MultiWalkSource.gramSlot sourceDegree l b (π u) t.rev at h
    change P.val (MultiWalkSource.gramSlot sourceDegree l a u 1)=
      MultiWalkSource.gramSlot sourceDegree l b (π u) (η 1)
    rw [ht1]
    exact h

theorem nativeDirtyEdge_failure_cover (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (L : ProperNumericLabels l P d m) (a : MultiWalkSource.Edge l)
    (hd : ¬∃b,MultiWalkSource.CleanPartner sourceDegree l P a b) :
    a ∈ nativeBadCircleEdges l P ∨ a ∈ nativeRetainedHitEdges l P ∨ a ∈ nativeAngularFaultEdges l P := by
  by_cases hC : ∀u : Fin 2,(quotientPhysicalSupport (fullCircleSetoid l P)
    (Quotient.mk _ (.inr ⟨a.1,(a.2,u)⟩))).card=2
  · rcases nativeSlot_source_or_gram l (P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)) with
      ⟨f,hf⟩|⟨b,v,t,hm⟩
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hf⟩))
    · by_cases ha : a ∈ nativeAngularFaultEdges l P
      · exact Or.inr (Or.inr ha)
      · have hc : P.val ((nativeAngularMatching l).val (MultiWalkSource.gramSlot sourceDegree l a 0 0))=
            (nativeAngularMatching l).val (P.val (MultiWalkSource.gramSlot sourceDegree l a 0 0)) := by
          by_contra h
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,0,h⟩)
        rw [nativeAngularMatching_gramSlot,hm,nativeAngularMatching_gramSlot] at hc
        exact False.elim (hd ⟨b,nativeCleanPartner_of_normal_entered l P L a b v t hC hm hc⟩)
  · push Not at hC
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩)

theorem nativeRetainedHitEdges_card_le_eight (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    (nativeRetainedHitEdges l P).card  ≤  8 := by
  let enc : {a // a ∈ nativeRetainedHitEdges l P}  →  SourceFactor := fun a =>
    Classical.choose (Finset.mem_filter.mp a.property).2
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have ha := Classical.choose_spec (Finset.mem_filter.mp a.property).2
    have hb := Classical.choose_spec (Finset.mem_filter.mp b.property).2
    change P.val (MultiWalkSource.gramSlot sourceDegree l a.val 0 0)=⟨.inl (enc a),(0 : Fin 1)⟩ at ha
    change P.val (MultiWalkSource.gramSlot sourceDegree l b.val 0 0)=⟨.inl (enc b),(0 : Fin 1)⟩ at hb
    rw [h] at ha
    exact (MultiWalkSource.gramSlot_injective sourceDegree l (P.val.injective (ha.trans hb.symm))).1
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [SourceFactor,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using h

theorem nativeBadCircleEdges_card_le_nonregular (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    (nativeBadCircleEdges l P).card  ≤  (QuotientNormalCut.nonregularRows (fullCircleSetoid l P)).card := by
  let ports : {a // a ∈ nativeBadCircleEdges l P}  →  Fin 2 := fun a =>
    Classical.choose (Finset.mem_filter.mp a.property).2
  let enc : {a // a ∈ nativeBadCircleEdges l P}  → 
      {c // c ∈ QuotientNormalCut.nonregularRows (fullCircleSetoid l P)} := fun a =>
    ⟨.inr ⟨a.val.1,(a.val.2,ports a)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.choose_spec (Finset.mem_filter.mp a.property).2⟩⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have hh := Sum.inr.inj (congrArg Subtype.val h)
    exact congrArg (fun c : Σb : Fin 2,Fin (l b) × Fin 2 =>
      (⟨c.1,c.2.1⟩ : MultiWalkSource.Edge l)) hh
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

theorem nativeDirtyEdges_card_le_continuation_singletons_slack
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    (Nat.card (MultiWalkSource.DirtyEdge sourceDegree l P) : ℤ)  ≤ 
      3*(quotientContinuationCost (fullCircleSetoid l P) : ℤ)+
        ((quotientSingletonClasses (fullCircleSetoid l P)).card : ℤ)+8+20*nativePairSlack l P := by
  let D := Finset.univ.filter (fun a : MultiWalkSource.Edge l =>
    ¬∃b,MultiWalkSource.CleanPartner sourceDegree l P a b)
  have hD : Nat.card (MultiWalkSource.DirtyEdge sourceDegree l P)=D.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hs : D ⊆ nativeBadCircleEdges l P ∪ nativeRetainedHitEdges l P ∪ nativeAngularFaultEdges l P := by
    intro a ha
    rcases nativeDirtyEdge_failure_cover l P L a (Finset.mem_filter.mp ha).2 with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  have hcard : D.card  ≤  (nativeBadCircleEdges l P).card+(nativeRetainedHitEdges l P).card+
      (nativeAngularFaultEdges l P).card :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hC := (nativeBadCircleEdges_card_le_nonregular l P).trans
    (QuotientNormalCut.nonregularRows_card_le (fullCircleSetoid l P))
  have hR := nativeRetainedHitEdges_card_le_eight l P
  have hA := nativeAngularFaultEdges_card_le_twenty_slack l P L
  rw [hD]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
