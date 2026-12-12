import graph.vertical.root.pair.clean.terminal_source_resources
import graph.two.slot_row_mate_recovery

/-!
# Dirty cover

This module collects the following parts, each in its own section:

- `class_deficit`: Exact original generated-class counts at an arbitrary combined profile. The complete physical circle quotient includes every ghost and the actual outer trace. The compact deficit is the SAME original 
- `dirty_cover`: Literal dirty-edge failure cover on the combined compact source/Gram walks. Circle normality is measured on the FULL actual trace quotient. The angular failure is a computed original-mate inequality, 
-/

/-! ## `class_deficit` -/

section

/-! Exact original generated-class counts at an arbitrary combined profile.
The complete physical circle quotient includes every ghost and the actual
outer trace. The compact deficit is the SAME original deficit, with the
original edge count expressed as a fixed source term plus the walk lengths. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
variable {K : ℕ}

noncomputable def edgeCountAt (σ : Fin K→ FramedShape) (L : Fin K⊕Fin K→ℕ) : ℕ:=
  (∑b : Fin K,((σ b).squares+3))+∑j : Fin K⊕Fin K,L j

noncomputable def rowClassCountAt (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (L : Fin K⊕Fin K→ℕ) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : ℕ:=
  Nat.card (Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P))

noncomputable def circleClassCountAt (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (L : Fin K⊕Fin K→ℕ) (next : Fin K→ Fin K)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : ℕ:=
  Nat.card (Quotient (circleSetoidAt σ κ L next P))

noncomputable def classDeficitAt (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    (L : Fin K⊕Fin K→ℕ) (next : Fin K→ Fin K)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : ℤ:=
  2*(edgeCountAt σ L : ℤ)+1-
    (2*(rowClassCountAt σ κ L P : ℤ)+(circleClassCountAt σ κ L next P : ℤ))

theorem rowClassCountAt_lengthCast (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    {L M : Fin K⊕Fin K→ℕ} (h : L=M)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    rowClassCountAt σ κ M (rawLengthCast (retainedDegree σ κ) h P)=rowClassCountAt σ κ L P := by
  cases h
  rfl

theorem circleClassCountAt_lengthCast (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    {L M : Fin K⊕Fin K→ℕ} (h : L=M) (next : Fin K→ Fin K)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    circleClassCountAt σ κ M next (rawLengthCast (retainedDegree σ κ) h P)=
      circleClassCountAt σ κ L next P := by
  cases h
  rfl

theorem classDeficitAt_lengthCast (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
    {L M : Fin K⊕Fin K→ℕ} (h : L=M) (next : Fin K→ Fin K)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    classDeficitAt σ κ M next (rawLengthCast (retainedDegree σ κ) h P)=classDeficitAt σ κ L next P := by
  cases h
  rfl

theorem originalProfile_edgeCount (σ : Fin K→ FramedShape) (L : Fin K⊕Fin K→ℕ) :
    generatedClassEdgeCount (stemFamily σ (sourceProfile L)) (gramProfile L)=edgeCountAt σ L := by
  have hs (b : Fin K) : (stemFamily σ (sourceProfile L) b).squares=
      sourceProfile L b+((σ b).squares+1) := by
    change (FramedShape.stem (sourceProfile L b) (σ b).wrap).squares=_
    rw [FramedShape.stem_squares]
    rfl
  calc
    _=∑b : Fin K,((σ b).squares+3+L (.inl b)+L (.inr b)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [hs]
      change L (.inr b)+((σ b).squares+1)+2+L (.inl b)=_
      omega
    _=edgeCountAt σ L := by
      simp only [edgeCountAt,Finset.sum_add_distrib,Fintype.sum_sum_type]
      omega

variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (L : Fin K⊕Fin K→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b))
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

theorem originalProfileRaw_rowCount :
    generatedRowCount (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P)=rowClassCountAt σ κ L P := by
  let r:=sourceProfile L
  let l:=gramProfile L
  let Q:=profileRaw σ κ L P
  let E : Quotient (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) Q)≃
      Quotient (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ Q)):=
    Quotient.congr (rowEquiv σ r l) (by
      intro x y
      rw [rowSetoid_eq_comap σ r κ l hσ Q]
      rfl)
  have he:=Nat.card_congr E
  have hc:=rowClassCountAt_lengthCast σ κ (combinedLength_eq L).symm P
  exact he.symm.trans hc

theorem originalProfileRaw_circleCount (next : Fin K→ Fin K) :
    generatedCircleCount (stemFamily σ (sourceProfile L)) κ (gramProfile L) next
      (originalProfileRaw σ κ L hσ P)=circleClassCountAt σ κ L next P := by
  let r:=sourceProfile L
  let l:=gramProfile L
  let Q:=profileRaw σ κ L P
  let E :=(circleAtQuotientEquiv σ r κ l next Q).trans
    (circleQuotientEquiv σ r κ l hσ next Q)
  have he:=Nat.card_congr E
  have hc:=circleClassCountAt_lengthCast σ κ (combinedLength_eq L).symm next P
  exact he.symm.trans hc

theorem classDeficitAt_eq_originalProfileRaw (next : Fin K→ Fin K) :
    classDeficitAt σ κ L next P=
      generatedClassDeficit (stemFamily σ (sourceProfile L)) κ (gramProfile L) next
        (originalProfileRaw σ κ L hσ P) := by
  unfold generatedClassDeficit
  rw [originalProfile_edgeCount,originalProfileRaw_rowCount σ κ L hσ P,
    originalProfileRaw_circleCount σ κ L hσ P next]
  rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `dirty_cover` -/

section

/-! Literal dirty-edge failure cover on the combined compact source/Gram
walks. Circle normality is measured on the FULL actual trace quotient.
The angular failure is a computed original-mate inequality, not a supplied
classifier. Its later angular/PT interpretation is kept separate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MatchingEdges CompressedLiftGram
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
local notation "r₀"=>retainedDegree σ κ
variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

def gramCircleAt (a : MultiWalkSource.Edge L) (u : Fin 2) : CircleAt σ L:=.inr ⟨a.1,a.2,u⟩

omit [Fintype B] in
theorem gramSlot_circleAt (a : MultiWalkSource.Edge L) (u t : Fin 2) :
    factorCircleAt σ L (gramSlot r₀ L a u t).1=gramCircleAt σ L a u := by
  fin_cases u <;> fin_cases t <;> rfl

omit [Fintype B] in
private theorem slot_retained_or_gram (z : GlobalSlots (MultiWalkSource.degree r₀ L)) :
    edgeOfFactor L z.1=none ∨ ∃a : MultiWalkSource.Edge L,∃u t : Fin 2,z=gramSlot r₀ L a u t := by
  rcases z with ⟨f,h⟩
  cases f with
  | inl f=>exact Or.inl rfl
  | inr f=>
    rcases f with ⟨j,e,v⟩
    have hv:=v.isLt
    let u : Fin 2:=⟨v.val%2,Nat.mod_lt _ (by omega)⟩
    let t : Fin 2:=⟨v.val/2,by omega⟩
    refine Or.inr ⟨⟨j,e⟩,u,t,?_⟩
    have hf : (Sum.inr ⟨j,(e,v)⟩ : MultiWalkSource.Factor (RetainedFactor σ) (B⊕B) L)=
        (gramSlot r₀ L (⟨j,e⟩ : MultiWalkSource.Edge L) u t).1 := by
      apply congrArg Sum.inr
      apply congrArg (Sigma.mk j)
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change v.val=v.val%2+2*(v.val/2)
        omega
    apply Sigma.ext hf
    apply (Fin.heq_ext_iff (congrArg (MultiWalkSource.degree r₀ L) hf)).mpr
    have hh : h.val<1:=h.isLt
    change h.val=0
    omega

omit [Fintype B] in
theorem gramCircle_slots_cover (a : MultiWalkSource.Edge L) (u : Fin 2)
    (z : GlobalSlots (MultiWalkSource.degree r₀ L))
    (hz : factorCircleAt σ L z.1=gramCircleAt σ L a u) :
    ∃t : Fin 2,z=gramSlot r₀ L a u t := by
  rcases slot_retained_or_gram σ κ L z with hs|⟨b,v,t,rfl⟩
  · rcases z with ⟨f,h⟩
    cases f with
    | inl f=>
      simp only [factorCircleAt,gramCircleAt] at hz
      cases hz
    | inr f=>
      simp only [edgeOfFactor] at hs
      cases hs
  · rw [gramSlot_circleAt] at hz
    have hc : (⟨b.1,(b.2,v)⟩ : GramCircles L)=⟨a.1,(a.2,u)⟩:=Sum.inr.inj hz
    have he : b=a:=congrArg (fun c : GramCircles L=>(⟨c.1,c.2.1⟩ : MultiWalkSource.Edge L)) hc
    have hu : v=u:=congrArg (fun c : GramCircles L=>c.2.2) hc
    subst b
    subst v
    exact ⟨t,rfl⟩

private theorem two_eq_or_rev (u v : Fin 2) : u = v ∨ u = v.rev := by
  fin_cases u <;> fin_cases v <;> decide

omit [Fintype B] in
private theorem circleClosed_preserves (a : MultiWalkSource.Edge L) (u : Fin 2)
    (hclosed : ∀ z : GlobalSlots (MultiWalkSource.degree r₀ L),
      factorCircleAt σ L z.1 = gramCircleAt σ L a u →
      factorCircleAt σ L (P.val z).1 = gramCircleAt σ L a u) :
    circleSetoidAt σ κ L next P ≤ Setoid.ker (fun c : CircleAt σ L => c = gramCircleAt σ L a u) := by
  apply Setoid.eqvGen_le
  intro x y hxy
  cases hxy with
  | mate z =>
    apply propext
    constructor
    · intro hp
      have hh := hclosed (P.val z) hp
      rw [P.property.1] at hh
      exact hh
    · exact hclosed z
  | trace b => simp [gramCircleAt]

theorem gramCircle_normal_mate_ne (a : MultiWalkSource.Edge L) (u t : Fin 2)
    (hC : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card = 2) :
    factorCircleAt σ L (P.val (gramSlot r₀ L a u t)).1 ≠ gramCircleAt σ L a u := by
  intro hm
  obtain ⟨v,hv⟩ := gramCircle_slots_cover σ κ L a u _ hm
  have hne : v ≠ t := by
    intro he
    subst v
    exact P.property.2 _ (congrArg Sigma.fst hv)
  have hv' : v = t.rev := by
    rcases two_eq_or_rev v t with h|h
    · exact (hne h).elim
    · exact h
  have hf : P.val (gramSlot r₀ L a u t) = gramSlot r₀ L a u t.rev := hv.trans (congrArg (gramSlot r₀ L a u) hv')
  have hclosed : ∀ z : GlobalSlots (MultiWalkSource.degree r₀ L),
      factorCircleAt σ L z.1 = gramCircleAt σ L a u →
      factorCircleAt σ L (P.val z).1 = gramCircleAt σ L a u := by
    intro z hz
    obtain ⟨v,rfl⟩ := gramCircle_slots_cover σ κ L a u z hz
    rcases two_eq_or_rev v t with rfl|rfl
    · rw [hf,gramSlot_circleAt]
    · have hh := congrArg P.val hf
      rw [P.property.1] at hh
      rw [←hh,gramSlot_circleAt]
  let R := circleSetoidAt σ κ L next P
  have hrel := circleClosed_preserves σ κ L next P a u hclosed
  have hsub : quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a u))⊆
      {gramCircleAt σ L a u} := by
    intro c hc
    apply Finset.mem_singleton.mpr
    have hh := hrel (Quotient.exact (Finset.mem_filter.mp hc).2)
    exact (Iff.of_eq hh).mpr rfl
  have hb := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hb
  change (quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a u))).card = 2 at hC
  omega

theorem gramCircle_normal_complement (a b : MultiWalkSource.Edge L) (u v t z : Fin 2)
    (hcir : gramCircleAt σ L a u ≠ gramCircleAt σ L b v)
    (hC : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card = 2)
    (hm : P.val (gramSlot r₀ L a u t) = gramSlot r₀ L b v z) :
    P.val (gramSlot r₀ L a u t.rev) = gramSlot r₀ L b v z.rev := by
  let R := circleSetoidAt σ κ L next P
  have hmate (w : GlobalSlots (MultiWalkSource.degree r₀ L)) :
      Quotient.mk R (factorCircleAt σ L (P.val w).1) = Quotient.mk R (factorCircleAt σ L w.1) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (CircleStepAt.mate w))
  have hq : Quotient.mk R (gramCircleAt σ L b v) = Quotient.mk R (gramCircleAt σ L a u) := by
    have hh := hmate (gramSlot r₀ L a u t)
    rw [hm,gramSlot_circleAt,gramSlot_circleAt] at hh
    exact hh
  have hsub : ({gramCircleAt σ L a u,gramCircleAt σ L b v} : Finset (CircleAt σ L))⊆
      quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a u)) := by
    intro c hc
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hc) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  have heq : ({gramCircleAt σ L a u,gramCircleAt σ L b v} : Finset (CircleAt σ L)) =
      quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a u)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hcir,hC])
  have hmem : factorCircleAt σ L (P.val (gramSlot r₀ L a u t.rev)).1∈
      quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a u)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (hmate _).trans (congrArg (Quotient.mk R) (gramSlot_circleAt σ κ L a u t.rev))
  rw [←heq] at hmem
  have hnot := gramCircle_normal_mate_ne σ κ L next P a u t.rev hC
  have htarget : factorCircleAt σ L (P.val (gramSlot r₀ L a u t.rev)).1 = gramCircleAt σ L b v := by
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem) with he|he
    · exact (hnot he).elim
    · exact he
  obtain ⟨q,hq⟩ := gramCircle_slots_cover σ κ L b v _ htarget
  have hne : q ≠ z := by
    intro he
    subst q
    have hh := P.val.injective (hq.trans hm.symm)
    have ht := (gramSlot_injective r₀ L hh).2.2
    fin_cases t <;> norm_num at ht
  have hqz : q = z.rev := by
    rcases two_eq_or_rev q z with h|h
    · exact (hne h).elim
    · exact h
  exact hq.trans (congrArg (gramSlot r₀ L b v) hqz)

def EnteredRetained (σ' : B → FramedShape) (κ' : B → Fin 3) (L' : B⊕B → ℕ)
    (P' : MultiWalkSource.RawPairing (retainedDegree σ' κ') L') (a : MultiWalkSource.Edge L') : Prop :=
  edgeOfFactor L' (P'.val (gramSlot (retainedDegree σ' κ') L' a 0 0)).1 = none

def EnteredAngularFailure (σ' : B → FramedShape) (κ' : B → Fin 3) (L' : B⊕B → ℕ)
    (P' : MultiWalkSource.RawPairing (retainedDegree σ' κ') L') (a : MultiWalkSource.Edge L') : Prop :=
  ∃ b : MultiWalkSource.Edge L',∃ v t : Fin 2,
    P'.val (gramSlot (retainedDegree σ' κ') L' a 0 0) = gramSlot (retainedDegree σ' κ') L' b v t ∧
    P'.val (gramSlot (retainedDegree σ' κ') L' a 1 0) ≠ gramSlot (retainedDegree σ' κ') L' b v.rev t

theorem cleanPartner_of_normal_entered (a b : MultiWalkSource.Edge L) (v t : Fin 2)
    (hp : AllGramProperAt σ κ L next P)
    (hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card = 2)
    (hm : P.val (gramSlot r₀ L a 0 0) = gramSlot r₀ L b v t)
    (hflip : P.val (gramSlot r₀ L a 1 0) = gramSlot r₀ L b v.rev t) :
    CleanPartner r₀ L P a b := by
  have hmate (u w : Fin 2) : Quotient.mk (circleSetoidAt σ κ L next P)
      (factorCircleAt σ L (P.val (gramSlot r₀ L a u w)).1) =
      Quotient.mk _ (gramCircleAt σ L a u) := by
    exact (Quotient.sound (Relation.EqvGen.rel _ _ (CircleStepAt.mate (gramSlot r₀ L a u w)))).trans
      (congrArg (Quotient.mk _) (gramSlot_circleAt σ κ L a u w))
  have hab : a ≠ b := by
    intro he
    subst b
    have hq := hmate 0 0
    rw [hm,gramSlot_circleAt] at hq
    fin_cases v
    · exact gramCircle_normal_mate_ne σ κ L next P a 0 0 (hC 0)
        (by
          rw [hm,gramSlot_circleAt]
          change gramCircleAt σ L a (0 : Fin 2) = gramCircleAt σ L a 0
          rfl)
    · exact hp a.1 a.2 hq.symm
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 v
  let η : Equiv.Perm (Fin 2) := gramCorePathSidePerm t
  have hp0 : π 0 = v := Equiv.swap_apply_left _ _
  have hp1 : π 1 = v.rev := by fin_cases v <;> rfl
  have he0 : η 0 = t := gramCorePathSidePerm_zero t
  have he1 : η 1 = t.rev := by fin_cases t <;> rfl
  have hfirst (u : Fin 2) : P.val (gramSlot r₀ L a u 0) = gramSlot r₀ L b (π u) t := by
    fin_cases u
    · change P.val (gramSlot r₀ L a 0 0) = gramSlot r₀ L b (π 0) t
      rw [hp0]
      exact hm
    · change P.val (gramSlot r₀ L a 1 0) = gramSlot r₀ L b (π 1) t
      rw [hp1]
      exact hflip
  refine ⟨hab,π,η,?_⟩
  intro u w
  have hcir : gramCircleAt σ L a u ≠ gramCircleAt σ L b (π u) := by
    intro he
    have hc := congrArg (fun c : GramCircles L => (⟨c.1,c.2.1⟩ : MultiWalkSource.Edge L)) (Sum.inr.inj he)
    exact hab hc
  fin_cases w
  · change P.val (gramSlot r₀ L a u 0) = gramSlot r₀ L b (π u) (η 0)
    rw [he0]
    exact hfirst u
  · have hs := gramCircle_normal_complement σ κ L next P a b u (π u) 0 t hcir (hC u) (hfirst u)
    change P.val (gramSlot r₀ L a u 1) = gramSlot r₀ L b (π u) t.rev at hs
    change P.val (gramSlot r₀ L a u 1) = gramSlot r₀ L b (π u) (η 1)
    rw [he1]
    exact hs

theorem dirtyEdge_failure_cover (a : MultiWalkSource.Edge L)
    (hp : AllGramProperAt σ κ L next P) (hd : ¬∃ b,CleanPartner r₀ L P a b) :
    (∃ u : Fin 2,(quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card ≠ 2) ∨
      EnteredRetained σ κ L P a ∨ EnteredAngularFailure σ κ L P a := by
  by_cases hC : ∀ u : Fin 2,(quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card = 2
  · rcases slot_retained_or_gram σ κ L (P.val (gramSlot r₀ L a 0 0)) with hr|⟨b,v,t,hm⟩
    · exact Or.inr (Or.inl hr)
    · by_cases hf : P.val (gramSlot r₀ L a 1 0) = gramSlot r₀ L b v.rev t
      · exact (hd ⟨b,cleanPartner_of_normal_entered σ κ L next P a b v t hp hC hm hf⟩).elim
      · exact Or.inr (Or.inr ⟨b,v,t,hm,hf⟩)
  · push Not at hC
    exact Or.inl hC


end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
