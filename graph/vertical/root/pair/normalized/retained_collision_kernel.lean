import graph.vertical.root.pair.retained.unit_compact_proper
import graph.vertical.root.pair.terminal.gaussian_fresh_weight
import graph.finite.collision.retained_hit_mask

/-! Exact retained collision kernel normalization. All source pair
occurrences, both signs/ranks, exact joint hit support and full terminal
properness pass through the actual increasing hit-index class rename
before the complete signed pair-list permutation. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
noncomputable local instance normalized58QuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

abbrev NormalizedRetainedRow (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) := WriterRowClass σ κ T ⊕ (Σi : Fin N,Fin (h i))
abbrev NormalizedRetainedCircle (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) := WriterCircleClass σ κ next T ⊕ ((Σi : Fin N,Fin (h i))×Fin 2)

def normalizedRetainedProper (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) {d : ℕ}
    (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h))→ Fin d) : Prop :=
  CompactPortProperAt σ κ T.length next T.raw
    (fun q=>g (Quotient.mk _ (.inl q))) ∧
  ∀z : (Σi : Fin N,Fin (h i)),
    Function.Injective (fun u : Fin 2=>g (Quotient.mk _ (.inr (z,u))))

def NontrivialRetainedTag {A : Type} (s : Setoid A) (x : A) : Prop :=
  ∃y : A,y≠x ∧s.r x y

def normalizedRetainedAllHits (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ)
    (sR : Setoid (NormalizedRetainedRow σ κ T h))
    (sC : Setoid (NormalizedRetainedCircle σ κ next T h)) : Prop :=
  ∀z : (Σi : Fin N,Fin (h i)),
    NontrivialRetainedTag sR (.inr z) ∨
      ∃u : Fin 2,NontrivialRetainedTag sC (.inr (z,u))

noncomputable def normalizedRetainedHitMass (σ : B→ FramedShape) (κ : B→ Fin 3)
    (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) (d m : ℕ) (weight : ℕ→ℕ→ℝ) (a : ℝ) : ℝ :=
  jointFilteredSignedSum
    (⊥ : Setoid (NormalizedRetainedRow σ κ T h))
    (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h))
    (normalizedHitRowPairs σ κ T h) (normalizedHitCirclePairs σ κ next T h)
    (normalizedRetainedAllHits σ κ next T h) weight
    (fun (_ : Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h))→ Fin m)
      (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h))→ Fin d)=>
      if normalizedRetainedProper σ κ next T h g then a else 0)

private noncomputable def normalized58BotClassRename {A C : Type} (E : A≃C) :
    Quotient (⊥ : Setoid A)≃Quotient (⊥ : Setoid C) :=
  Setoid.quotientBotEquiv.trans (E.trans Setoid.quotientBotEquiv.symm)

private theorem normalized58BotClassRename_mk {A C : Type} (E : A≃C) (x : A) :
    normalized58BotClassRename E (Quotient.mk _ x)=Quotient.mk _ (E x) := rfl

private theorem normalized58BotClassRename_pairs {A C : Type} (E : A≃C) (ps : List (A×A)) :
    List.Forall₂ (collisionEndpointsMatch (normalized58BotClassRename E)) ps
      (ps.map (fun p=>(E p.1,E p.2))) := by
  induction ps with
  | nil =>exact .nil
  | cons p ps ih =>exact .cons ⟨rfl,rfl⟩ ih

private theorem normalized58BottomSupport_iff {A : Type} {ps : List (A×A)}
    (c : Code A (⊥ : Setoid A) ps) (x : A) :
    Quotient.mk (⊥ : Setoid A) x∈support c ↔ NontrivialRetainedTag (terminal c) x := by
  rw [mk_mem_support_iff]
  change (∃y,¬x=y ∧(terminal c).r x y) ↔ ∃y,y≠x ∧(terminal c).r x y
  constructor
  · rintro ⟨y,hne,ht⟩
    exact ⟨y,fun he=>hne he.symm,ht⟩
  · rintro ⟨y,hne,ht⟩
    exact ⟨y,fun he=>hne he.symm,ht⟩

private theorem normalized58Tracked_eq_univ_iff
    {AR AC U V : Type} [Finite AR] [Finite AC] [Fintype U] {rR : Setoid AR} {rC : Setoid AC}
    {rs : List (AR×AR)} {cs : List (AC×AC)}
    (row : U→ Quotient rR) (circle : U×V→ Quotient rC)
    (c : Code AR rR rs) (e : Code AC rC cs) :
    jointTrackedHits row circle c e=Finset.univ ↔
      ∀z : U,row z∈support c ∨∃u : V,circle (z,u)∈support e := by
  constructor
  · intro h z
    have hz : z∈jointTrackedHits row circle c e := by rw [h];exact Finset.mem_univ z
    exact (Finset.mem_filter.mp hz).2
  · intro h
    apply Finset.eq_univ_iff_forall.mpr
    intro z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,h z⟩

private theorem normalized58ProperWeight
    {AR AC : Type} [Finite AR] [Finite AC] {r : Setoid AR} {s : Setoid AC}
    {rs : List (AR×AR)} {cs : List (AC×AC)} {d m : ℕ}
    (P : (Quotient s→ Fin d)→ Prop) [DecidablePred P]
    (T : Prop) [Decidable T] (w a : ℝ) (c : Code AR r rs) (e : Code AC s cs) :
    (if T then w*jointSignedTerm
      (fun (_ : Quotient r→ Fin m) g=>if P g then a else 0) c e else 0)=
      jointSignedTerm (fun (_ : Quotient r→ Fin m) g=>
        if P g then (if T then w*a else 0) else 0) c e := by
  by_cases ht : T
  · rw [ite_eq_left ht]
    have he : (fun (_ : Quotient r→ Fin m) (g : Quotient s→ Fin d)=>
        if P g then (if T then w*a else 0) else 0)=
        (fun (_ : Quotient r→ Fin m) g=>w*(if P g then a else 0)) := by
      funext f g
      by_cases hp : P g <;> simp only [ht,hp,ite_true,ite_false,mul_zero]
    rw [he]
    unfold jointSignedTerm
    simp_rw [←Finset.mul_sum]
    ring
  · simp only [ht,ite_false,ite_self,jointSignedTerm,Finset.sum_const_zero,mul_zero]

section Actual
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

private theorem normalized58Mask_iff_all
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) :
    terminalRetainedHitMask σ κ next X H c e=H ↔
      ∀z : {u : IntrinsicUnit X //u∈H},
        Quotient.mk _ (.inr z)∈support c ∨
          ∃u : Fin 2,Quotient.mk _ (.inr (z,u))∈support e := by
  have hR (z : IntrinsicUnit X) :
      z∈retainedUnitHits H c ↔ ∃hz : z∈H,
        Quotient.mk (⊥ : Setoid (RetainedUnitRowCarrier σ κ (cleanStreamEquiv X).1.val X H))
          (.inr ⟨z,hz⟩)∈support c := by
    simp only [retainedUnitHits,Finset.mem_filter,Finset.mem_univ,true_and]
  have hC (z : IntrinsicUnit X) :
      z∈retainedCoordinateHits H e ↔ ∃hz : z∈H,∃u : Fin 2,
        Quotient.mk (⊥ : Setoid (RetainedUnitCircleCarrier σ κ next (cleanStreamEquiv X).1.val X H))
          (.inr (⟨z,hz⟩,u))∈support e := by
    simp only [retainedCoordinateHits,Finset.mem_filter,Finset.mem_univ,true_and]
  change retainedUnitHits H c ∪ retainedCoordinateHits H e=H ↔ _
  constructor
  · intro hh z
    have hz : z.val∈retainedUnitHits H c ∪ retainedCoordinateHits H e := by rw [hh];exact z.property
    rcases Finset.mem_union.mp hz with hr|hc
    · obtain ⟨hmem,hs⟩:=(hR z.val).mp hr
      exact Or.inl hs
    · obtain ⟨hmem,u,hs⟩:=(hC z.val).mp hc
      exact Or.inr ⟨u,hs⟩
  · intro h
    apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_union.mp hz with hr|hc
      · obtain ⟨hmem,_⟩:=(hR z).mp hr
        exact hmem
      · obtain ⟨hmem,_⟩:=(hC z).mp hc
        exact hmem
    · intro z hz
      rcases h ⟨z,hz⟩ with hr|hc
      · exact Finset.mem_union_left _ ((hR z).mpr ⟨hz,hr⟩)
      · obtain ⟨u,hc⟩:=hc
        exact Finset.mem_union_right _ ((hC z).mpr ⟨hz,u,hc⟩)

private theorem normalized58Mask_iff_tracked
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) :
    terminalRetainedHitMask σ κ next X H c e=H ↔
      jointTrackedHits
        (fun z : {u : IntrinsicUnit X //u∈H}=>Quotient.mk _ (.inr z))
        (fun z : {u : IntrinsicUnit X //u∈H}×Fin 2=>Quotient.mk _ (.inr z)) c e=Finset.univ :=
  (normalized58Mask_iff_all σ κ next X H c e).trans
    (normalized58Tracked_eq_univ_iff (U:={u : IntrinsicUnit X //u∈H}) (V:=Fin 2)
      (fun z : {u : IntrinsicUnit X //u∈H}=>Quotient.mk _ (.inr z))
      (fun z : {u : IntrinsicUnit X //u∈H}×Fin 2=>Quotient.mk _ (.inr z)) c e).symm

private theorem normalized58Proper_rename {d : ℕ}
    (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next
      (cleanStreamEquiv X).1.val (hitUnitCount X H)))→ Fin d) :
    retainedProper σ κ next (cleanStreamEquiv X).1.val X H
      (g ∘ normalized58BotClassRename (retainedCircleHitIndexEquiv σ κ next X H)) ↔
      normalizedRetainedProper σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H) g := by
  change (CompactPortProperAt σ κ (cleanStreamEquiv X).1.val.length next
      (cleanStreamEquiv X).1.val.raw (fun q=>g (Quotient.mk _ (.inl q))) ∧
      ∀z : {u : IntrinsicUnit X //u∈H},
        Function.Injective (fun u : Fin 2=>g (Quotient.mk _
          (.inr (((hitUnitIndexEquiv X H).symm z),u)))) ) ↔ _
  constructor
  · rintro ⟨hT,hz⟩
    refine ⟨hT,?_⟩
    intro k
    simpa only [Equiv.symm_apply_apply] using hz (hitUnitIndexEquiv X H k)
  · rintro ⟨hT,hz⟩
    exact ⟨hT,fun z=>hz ((hitUnitIndexEquiv X H).symm z)⟩

private theorem normalized58Tracked_rename_iff
    {rs : List ((NormalizedRetainedRow σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H))×
      (NormalizedRetainedRow σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H)))}
    {cs : List ((NormalizedRetainedCircle σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H))×
      (NormalizedRetainedCircle σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H)))}
    (c : Code _ (⊥ : Setoid (NormalizedRetainedRow σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H))) rs)
    (e : Code _ (⊥ : Setoid (NormalizedRetainedCircle σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H))) cs) :
    jointTrackedHits
      ((normalized58BotClassRename (retainedRowHitIndexEquiv σ κ X H)) ∘
        (fun z : {u : IntrinsicUnit X //u∈H}=>Quotient.mk _ (.inr z)))
      ((normalized58BotClassRename (retainedCircleHitIndexEquiv σ κ next X H)) ∘
        (fun z : {u : IntrinsicUnit X //u∈H}×Fin 2=>Quotient.mk _ (.inr z))) c e=Finset.univ ↔
      normalizedRetainedAllHits σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H)
        (terminal c) (terminal e) := by
  rw [normalized58Tracked_eq_univ_iff]
  have hr (z : {u : IntrinsicUnit X //u∈H}) :
      normalized58BotClassRename (retainedRowHitIndexEquiv σ κ X H) (Quotient.mk _ (.inr z))=
        Quotient.mk _ (.inr ((hitUnitIndexEquiv X H).symm z)) := rfl
  have hc (z : {u : IntrinsicUnit X //u∈H}) (u : Fin 2) :
      normalized58BotClassRename (retainedCircleHitIndexEquiv σ κ next X H)
        (Quotient.mk _ (.inr (z,u)))=Quotient.mk _ (.inr ((hitUnitIndexEquiv X H).symm z,u)) := rfl
  simp_rw [Function.comp_apply,hr,hc,normalized58BottomSupport_iff]
  constructor
  · intro h k
    simpa only [Equiv.symm_apply_apply] using h (hitUnitIndexEquiv X H k)
  · intro h z
    exact h ((hitUnitIndexEquiv X H).symm z)

/-- Actual exact retained kernel independence of all absolute unhit
positions and orientation letters. The only geometric premise is the
same original structural source admissibility used by the checked lists. -/
theorem terminalRetainedHitMass_eq_normalizedRetainedHitMass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (d m : ℕ) (weight : ℕ→ℕ→ℝ) (a : ℝ) :
    terminalRetainedHitMass σ κ next X H d m weight a=
      normalizedRetainedHitMass σ κ next (cleanStreamEquiv X).1.val
        (hitUnitCount X H) d m weight a := by
  let normalized58ActualHitSubtypeDecEq : DecidableEq {u : IntrinsicUnit X //u∈H}:=
    Classical.typeDecidableEq _
  let T:= (cleanStreamEquiv X).1.val
  let h:=hitUnitCount X H
  let AR:=RetainedUnitRowCarrier σ κ T X H
  let AC:=RetainedUnitCircleCarrier σ κ next T X H
  let BR:=NormalizedRetainedRow σ κ T h
  let BC:=NormalizedRetainedCircle σ κ next T h
  let rs : List (AR×AR):=retainedLowerPairs (terminalUntouchedSourceRowChart σ κ next X H)
    (sourceRowForbiddenAt σ X.length)
  let cs : List (AC×AC):=retainedLowerPairs (terminalUntouchedSourceCircleChart σ κ next X H)
    (sourceCircleForbiddenAt σ X.length)
  let ER0 : AR≃BR:=retainedRowHitIndexEquiv σ κ X H
  let EC0 : AC≃BC:=retainedCircleHitIndexEquiv σ κ next X H
  let ER:=normalized58BotClassRename ER0
  let EC:=normalized58BotClassRename EC0
  let rs' : List (BR×BR):=rs.map (fun p=>(ER0 p.1,ER0 p.2))
  let cs' : List (BC×BC):=cs.map (fun p=>(EC0 p.1,EC0 p.2))
  let row : {u : IntrinsicUnit X //u∈H}→ Quotient (⊥ : Setoid AR):=fun z=>Quotient.mk _ (.inr z)
  let circle : {u : IntrinsicUnit X //u∈H}×Fin 2→ Quotient (⊥ : Setoid AC):=fun z=>Quotient.mk _ (.inr z)
  let F : (Quotient (⊥ : Setoid AR)→ Fin m)→(Quotient (⊥ : Setoid AC)→ Fin d)→ℝ:=
    fun _ g=>if retainedProper σ κ next T X H g then a else 0
  let G : (Quotient (⊥ : Setoid BR)→ Fin m)→(Quotient (⊥ : Setoid BC)→ Fin d)→ℝ:=
    fun _ g=>if normalizedRetainedProper σ κ next T h g then a else 0
  have hr : List.Forall₂ (collisionEndpointsMatch ER) rs rs':=
    normalized58BotClassRename_pairs ER0 rs
  have hc : List.Forall₂ (collisionEndpointsMatch EC) cs cs':=
    normalized58BotClassRename_pairs EC0 cs
  have hF : (fun f g=>F (f∘ER) (g∘EC))=G := by
    funext f g
    dsimp only [F,G]
    rw [normalized58Proper_rename σ κ next X H]
  have hstart : terminalRetainedHitMass σ κ next X H d m weight a=
      ∑ c : Code AR ⊥ rs,∑ e : Code AC ⊥ cs,
        if jointTrackedHits row circle c e=Finset.univ then
          weight (rank c) (rank e)*jointSignedTerm F c e else 0 := by
    unfold terminalRetainedHitMass
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    have hp := normalized58ProperWeight (d:=d) (m:=m)
      (retainedProper σ κ next T X H)
      (terminalRetainedHitMask σ κ next X H c e=H) (weight (rank c) (rank e)) a c e
    dsimp only [F]
    rw [←hp]
    have hhiff : terminalRetainedHitMask σ κ next X H c e=H ↔
        jointTrackedHits row circle c e=Finset.univ :=
      normalized58Mask_iff_tracked σ κ next X H c e
    by_cases hh : jointTrackedHits row circle c e=Finset.univ
    · have hm:=hhiff.mpr hh
      simp only [hm,ite_true]
      exact (ite_eq_left hh).symm
    · have hm : ¬terminalRetainedHitMask σ κ next X H c e=H:=fun h=>hh (hhiff.mp h)
      simp only [hm,ite_false]
      exact (ite_eq_right hh).symm
  have hn := sum_jointSignedTerm_rank_mask_quotient_natural
    ER EC hr hc row circle Finset.univ weight F
  have hfinish :
      (∑ c : Code BR ⊥ rs',∑ e : Code BC ⊥ cs',
        if jointTrackedHits (ER∘row) (EC∘circle) c e=Finset.univ then
          weight (rank c) (rank e)*jointSignedTerm (fun f g=>F (f∘ER) (g∘EC)) c e else 0)=
      jointFilteredSignedSum (⊥ : Setoid BR) (⊥ : Setoid BC) rs' cs'
        (normalizedRetainedAllHits σ κ next T h) weight G := by
    unfold jointFilteredSignedSum
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    rw [hF]
    have hhiff : jointTrackedHits (ER∘row) (EC∘circle) c e=Finset.univ ↔
        normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e) :=
      normalized58Tracked_rename_iff σ κ next X H c e
    by_cases hh : jointTrackedHits (ER∘row) (EC∘circle) c e=Finset.univ
    · have hm:=hhiff.mp hh
      simp only [hh,hm,ite_true]
    · have hm : ¬normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e):=
        fun h=>hh (hhiff.mpr h)
      simp only [hh,hm,ite_false]
  have hpR := retainedSourceRowPairs_perm σ κ next X hs H
  have hpC := retainedSourceCirclePairs_perm σ κ next X hs H
  change rs'.Perm (normalizedHitRowPairs σ κ T h) at hpR
  change cs'.Perm (normalizedHitCirclePairs σ κ next T h) at hpC
  calc
    _ = ∑ c : Code AR ⊥ rs,∑ e : Code AC ⊥ cs,
        if jointTrackedHits row circle c e=Finset.univ then
          weight (rank c) (rank e)*jointSignedTerm F c e else 0 := hstart
    _ = ∑ c : Code BR ⊥ rs',∑ e : Code BC ⊥ cs',
        if jointTrackedHits (ER∘row) (EC∘circle) c e=Finset.univ then
          weight (rank c) (rank e)*jointSignedTerm (fun f g=>F (f∘ER) (g∘EC)) c e else 0 := hn
    _ = jointFilteredSignedSum (⊥ : Setoid BR) (⊥ : Setoid BC) rs' cs'
        (normalizedRetainedAllHits σ κ next T h) weight G := hfinish
    _ = _ := jointFilteredSignedSum_perm hpR hpC (⊥ : Setoid BR) (⊥ : Setoid BC)
        (normalizedRetainedAllHits σ κ next T h) weight G
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
