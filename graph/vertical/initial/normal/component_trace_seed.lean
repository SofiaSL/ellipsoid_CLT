import graph.vertical.initial.exceptional_circle_support
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.physical
import graph.vertical.initial.full.row_transport
import graph.vertical.initial.full.trace
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.forced_trace_seed

/-!
# Component trace seed

This module collects the following parts, each in its own section:

- `circle_cross_entry`: A regular physical circle always supplies a cross-row entry
- `row_components`: Actual normal-row components of the completed physical trace
- `component_count`: Actual normal-component mate image at fixed supplied seeds
- `component_trace_seed`: A literal trace fiber seeds its entire normal component for free
-/

/-! ## `circle_cross_entry` -/

section

/-! # A regular physical circle always supplies a cross-row entry

Original old-source colors exclude a mate in the same old row. For a full
physical root, two outer factors cannot coincide, the two source boundary
factors cannot coincide, and an outer/source coincidence would be an actual
local-loss class. Thus regularity supplies the cross-entry premise for the
full two-row decoder even when the normal row contains a fresh root.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- Restricted to any one regular class, the four ORIGINAL root factor
indices are injective. This is not whole-wrap injectivity. -/
theorem root_factor_index_eq_of_regular_circle_class
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (b : Fin K) (C : Quotient p.circle) (hreg : RegularCircleClass p C)
    (u v : Fin 4)
    (hu : Quotient.mk p.circle (⟨b,rootCircle (τ b) u⟩ : CircleOccurrence τ)=C)
    (hv : Quotient.mk p.circle (⟨b,rootCircle (τ b) v⟩ : CircleOccurrence τ)=C) : u=v := by
  have hrel := Quotient.exact (hv.trans hu.symm)
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (p.outer_distinct b (p.circle.symm hrel))
  · exact False.elim (hreg.2 ⟨b,0,(τ b).toShape.left,hu,hv⟩)
  · exact False.elim (hreg.2 ⟨b,0,(τ b).toShape.right,hu,hv⟩)
  · exact False.elim (p.outer_distinct b hrel)
  · rfl
  · exact False.elim (hreg.2 ⟨b,1,(τ b).toShape.left,hu,hv⟩)
  · exact False.elim (hreg.2 ⟨b,1,(τ b).toShape.right,hu,hv⟩)
  · exact False.elim (hreg.2 ⟨b,0,(τ b).toShape.left,hv,hu⟩)
  · exact False.elim (hreg.2 ⟨b,1,(τ b).toShape.left,hv,hu⟩)
  · rfl
  · exact False.elim ((Ne.symm (τ b).boundary_distinct)
      (p.source_circle_injective b (τ b).toShape.right (τ b).toShape.left hrel))
  · exact False.elim (hreg.2 ⟨b,0,(τ b).toShape.right,hv,hu⟩)
  · exact False.elim (hreg.2 ⟨b,1,(τ b).toShape.right,hv,hu⟩)
  · exact False.elim ((τ b).boundary_distinct
      (p.source_circle_injective b (τ b).toShape.left (τ b).toShape.right hrel))
  · rfl

/-- No marked-sector premise, minimality, or assumed fresh-root injection
is needed: regular-circle loss exclusion and the original colored pairing
force the ACTUAL mate into a distinct original physical row. -/
theorem normal_circle_mate_row_ne_self
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (z : FullSlots τ)
    (hreg : RegularCircleClass p (circleClass p (slotCircle τ z))) :
    slotRow τ (W.val.val z)≠slotRow τ z := by
  rcases z with ⟨⟨b,f⟩,r⟩
  cases f with
  | inl a =>
    exact source_slot_mate_row_ne_self p (fun _ => 0) W b a.1 ⟨a.2,r⟩
  | inr u =>
    intro hrow
    have hc := congrArg Prod.snd (W.property (⟨⟨b,Sum.inr u⟩,r⟩))
    have hne := W.val.property.2 (⟨⟨b,Sum.inr u⟩,r⟩)
    rcases hm : W.val.val (⟨⟨b,Sum.inr u⟩,r⟩) with ⟨⟨c,f⟩,s⟩
    rw [hm] at hrow hc hne
    cases f with
    | inl a => cases hrow
    | inr v =>
      have hcb : c=b := Sum.inr.inj hrow
      subst c
      let C := circleClass p (slotCircle τ (⟨⟨b,Sum.inr u⟩,r⟩))
      have hu : Quotient.mk p.circle (⟨b,rootCircle (τ b) u⟩ : CircleOccurrence τ)=C :=
        (circleClass_slotCircle p (⟨⟨b,Sum.inr u⟩,r⟩)).symm
      have hv : Quotient.mk p.circle (⟨b,rootCircle (τ b) v⟩ : CircleOccurrence τ)=C :=
        hc.trans hu
      have huv := root_factor_index_eq_of_regular_circle_class p b C hreg u v hu hv
      exact hne (congrArg (fun v => (⟨b,Sum.inr v⟩ : CopyFactor τ)) huv.symm)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_components` -/

section

/-! # Actual normal-row components of the completed physical trace

The retained rows are selected by absence of their actual role class, and
the retained circles by actual chronological regularity. A local
eight-slot code is constructed from the genuine full-root pairing. One
known entry over a retained circle reconstructs its row; reconstructed
rows then propagate across every retained physical circle.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

def RowAvoidsRoles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : RowOccurrence τ) : Prop :=
  ∀ x∈rootedRowRoleSupport p,
    Quotient.mk p.square x≠Quotient.mk p.square a

noncomputable def normalRows {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (RowOccurrence τ) :=
  Finset.univ.filter (RowAvoidsRoles p)

@[simp] theorem mem_normalRows {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : RowOccurrence τ) :
    a∈normalRows p ↔ RowAvoidsRoles p a := by
  simp only [normalRows,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def regularPhysicalCircles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (TraceCircleIndex τ) :=
  Finset.univ.filter (fun c => RegularCircleClass p (circleClass p c))

@[simp] theorem mem_regularPhysicalCircles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) :
    c∈regularPhysicalCircles p ↔ RegularCircleClass p (circleClass p c) := by
  simp only [regularPhysicalCircles,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The second row is selected from the proved actual two-row class.
It is not an additional address stored by the component code. -/
noncomputable def normalRowPartner {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ)
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) :
    RowOccurrence τ :=
  Classical.choose (twoPhysicalRowClass_of_role_support_absent p hrepeat
    a.val ((mem_normalRows p a.val).mp (hR a.property)))

theorem normalRowPartner_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ)
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) :
    TwoPhysicalRowClass p a.val (normalRowPartner p hrepeat R hR a) :=
  Classical.choose_spec (twoPhysicalRowClass_of_role_support_absent p hrepeat
    a.val ((mem_normalRows p a.val).mp (hR a.property)))

/-- A fixed physical row step; neither ambient quotient nor mate targets
can choose its source circle or its two physical rows. -/
def normalRowStep {K : ℕ} (τ : Fin K → FramedShape)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ)) (a b : R) : Prop :=
  a≠b ∧ ∃ c∈C,NetworkIncidence τ a.val c ∧ NetworkIncidence τ b.val c

theorem normalRowStep_symm {K : ℕ} (τ : Fin K → FramedShape)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ)) {a b : R}
    (h : normalRowStep τ R C a b) : normalRowStep τ R C b a := by
  obtain ⟨hne,c,hc,ha,hb⟩ := h
  exact ⟨Ne.symm hne,c,hc,hb,ha⟩

noncomputable def normalComponentCode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) : R→ FullRowMateCode :=
  fun a => fullRowMateCode p W hshape a.val
    (normalRowPartner p hrepeat R hR a) (normalRowPartner_spec p hrepeat R hR a)

/-- Regularity proves the cross-row entry needed by the whole-class
105-symbol decoder. The known target may be an old row or a full root. -/
theorem fullRowMateCode_determines_mates_of_regular_enter
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV)
    (z : FullSlots τ) (hz : slotRow τ z=a)
    (hreg : RegularCircleClass p (circleClass p (slotCircle τ z)))
    (hseed : W.val.val z=V.val.val z)
    (hc : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a s)=
      V.val.val (fullRowSlot τ hshape a s) := by
  let n := (fullRowSlotCoordinates τ hshape z).2
  have hs : fullRowSlot τ hshape a n=z := (fullRowSlot_of_row τ hshape z a hz).symm
  have hcross : factorRow τ (W.val.val (fullRowSlot τ hshape a n)).1≠a := by
    rw [hs]
    change slotRow τ (W.val.val z)≠a
    rw [←hz]
    exact normal_circle_mate_row_ne_self p W z hreg
  exact (fullRowMateCode_determines_mates_from_cross_enter p q W V hshape
    a bW bV hp hq n (by simpa only [hs] using hseed) hcross hc).2

/-- Knowing all original mates on one retained row determines those of its
next retained physical neighbor. The circle itself carries no new address. -/
theorem normal_component_step_determines_mates
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ))
    (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hCp : C⊆regularPhysicalCircles p) (hCq : C⊆regularPhysicalCircles q)
    (a b : R) (hstep : normalRowStep τ R C a b)
    (ha : ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s))
    (hc : normalComponentCode p W hshape hpRepeat R hRp b=
      normalComponentCode q V hshape hqRepeat R hRq b) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape b.val s)=
      V.val.val (fullRowSlot τ hshape b.val s) := by
  obtain ⟨_,c,hcC,hac,hbc⟩ := hstep
  obtain ⟨x,hxr,hxc⟩ := networkIncidence_exists_slot τ hac
  obtain ⟨y,hyr,hyc⟩ := networkIncidence_exists_slot τ hbc
  have hx : W.val.val x=V.val.val x := by
    have hx' := fullRowSlot_of_row τ hshape x a.val hxr
    rw [hx']
    exact ha _
  have hpreg := (mem_regularPhysicalCircles p c).mp (hCp hcC)
  have hqreg := (mem_regularPhysicalCircles q c).mp (hCq hcC)
  have hy := regular_physical_circle_mates_eq_of_one p q W V hshape hK c
    hpreg hqreg x hxc hx y hyc
  apply fullRowMateCode_determines_mates_of_regular_enter p q W V hshape b.val
    (normalRowPartner p hpRepeat R hRp b) (normalRowPartner q hqRepeat R hRq b)
    (normalRowPartner_spec p hpRepeat R hRp b) (normalRowPartner_spec q hqRepeat R hRq b)
    y hyr ?_ hy hc
  simpa only [hyc] using hpreg

/-- Actual finite local symbols and an actual regular-circle entering mate
recover every original mate in the reachable physical row component.
There is no assumed target-row map or component decoder. -/
theorem normalComponentCode_determines_mates
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ))
    (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hCp : C⊆regularPhysicalCircles p) (hCq : C⊆regularPhysicalCircles q)
    (root : R) (z : FullSlots τ) (hz : slotRow τ z=root.val)
    (hzc : slotCircle τ z∈C) (hseed : W.val.val z=V.val.val z)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (a : R) (hreach : Relation.ReflTransGen (normalRowStep τ R C) root a) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s) := by
  have hroot : ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape root.val s)=
      V.val.val (fullRowSlot τ hshape root.val s) := by
    exact fullRowMateCode_determines_mates_of_regular_enter p q W V hshape root.val
      (normalRowPartner p hpRepeat R hRp root) (normalRowPartner q hqRepeat R hRq root)
      (normalRowPartner_spec p hpRepeat R hRp root) (normalRowPartner_spec q hqRepeat R hRq root)
      z hz ((mem_regularPhysicalCircles p _).mp (hCp hzc)) hseed (congrFun hcode root)
  induction hreach with
  | refl => exact hroot
  | @tail a b _ hstep ih =>
    exact normal_component_step_determines_mates p q W V hshape hK hpRepeat hqRepeat
      R C hRp hRq hCp hCq a b hstep ih (congrFun hcode b)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `component_count` -/

section

/-! # Actual normal-component mate image at fixed supplied seeds

The realizations retain the ORIGINAL marked sector pairing. Their completed
pairing is the actual checked root inflation, and chronological row
repetition is derived from the original pairing. For fixed physical normal
sets and fixed entering mates, the actual finite mate-data image has at most
105 choices per retained physical row. No root-matching or varying-pattern
multiplicity is counted separately.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

structure SeededNormalRowRealization {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (R : Finset (RowOccurrence τ))
    (C : Finset (TraceCircleIndex τ)) {J : Type*}
    (seedSlot target : J → FullSlots τ) where
  pattern : Pattern τ
  original : Pairing pattern k
  marked : AllSectorMarked pattern k
  normal : R⊆normalRows pattern
  regular : C⊆regularPhysicalCircles pattern
  seed_eq : ∀ j,(allRootsPairing pattern k marked original).val.val (seedSlot j)=target j

abbrev NormalRowMateData {K : ℕ} (τ : Fin K → FramedShape)
    (R : Finset (RowOccurrence τ)) := R → Fin 4 → FullSlots τ

noncomputable def SeededNormalRowRealization.completed {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    {seedSlot target : J → FullSlots τ}
    (X : SeededNormalRowRealization τ k R C seedSlot target) : Pairing X.pattern (fun _ => 0) :=
  allRootsPairing X.pattern k X.marked X.original

noncomputable def SeededNormalRowRealization.mates {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    {seedSlot target : J → FullSlots τ}
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (X : SeededNormalRowRealization τ k R C seedSlot target) : NormalRowMateData τ R :=
  fun a n => X.completed.val.val (fullRowSlot τ hshape a.val n)

/-- Patterns and original pairings are counted only through their literal
completed mate data on the retained physical rows. -/
abbrev ActualSeededNormalRowMateData {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ)) {J : Type*}
    (seedSlot target : J → FullSlots τ) :=
  {F : NormalRowMateData τ R // ∃ X : SeededNormalRowRealization τ k R C seedSlot target,
    X.mates hshape=F}

noncomputable def actualSeededNormalRowRealization {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    {hshape : ∀ b,ProperHorizontalShape (τ b)}
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    {seedSlot target : J → FullSlots τ}
    (F : ActualSeededNormalRowMateData τ k hshape R C seedSlot target) :
    SeededNormalRowRealization τ k R C seedSlot target := Classical.choose F.property

theorem actualSeededNormalRowRealization_mates {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    {hshape : ∀ b,ProperHorizontalShape (τ b)}
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    {seedSlot target : J → FullSlots τ}
    (F : ActualSeededNormalRowMateData τ k hshape R C seedSlot target) :
    (actualSeededNormalRowRealization F).mates hshape=F.val := Classical.choose_spec F.property

noncomputable def encodeActualSeededNormalRowMateData {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    {seedSlot target : J → FullSlots τ}
    (F : ActualSeededNormalRowMateData τ k hshape R C seedSlot target) : R→ FullRowMateCode :=
  let X := actualSeededNormalRowRealization F
  normalComponentCode X.pattern X.completed hshape
    (rowFirst_lt_rowLast X.pattern k X.original hshape X.marked) R X.normal

/-- Every seed is an actual fixed input slot/target, and the reachability
cover is the actual finite physical row relation. The decoding theorem is
proved in normal_row_components; it is not supplied as an assumption. -/
theorem encodeActualSeededNormalRowMateData_injective {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    (root : J→ R) (seedSlot target : J→ FullSlots τ)
    (hrow : ∀ j,slotRow τ (seedSlot j)=(root j).val)
    (hcircle : ∀ j,slotCircle τ (seedSlot j)∈C)
    (hcover : ∀ a : R,∃ j,Relation.ReflTransGen (normalRowStep τ R C) (root j) a) :
    Function.Injective (encodeActualSeededNormalRowMateData (k:=k) (R:=R) (C:=C) hshape
      (seedSlot:=seedSlot) (target:=target)) := by
  intro F G hcode
  let X := actualSeededNormalRowRealization F
  let Y := actualSeededNormalRowRealization G
  have hX : X.mates hshape=F.val := actualSeededNormalRowRealization_mates F
  have hY : Y.mates hshape=G.val := actualSeededNormalRowRealization_mates G
  apply Subtype.ext
  rw [←hX,←hY]
  funext a n
  obtain ⟨j,hreach⟩ := hcover a
  apply normalComponentCode_determines_mates X.pattern Y.pattern X.completed Y.completed
    hshape hK (rowFirst_lt_rowLast X.pattern k X.original hshape X.marked)
    (rowFirst_lt_rowLast Y.pattern k Y.original hshape Y.marked)
    R C X.normal Y.normal X.regular Y.regular (root j) (seedSlot j)
    (hrow j) (hcircle j) ?_ hcode a hreach n
  exact (X.seed_eq j).trans (Y.seed_eq j).symm

/-- At fixed enclosing packet/forced-trace seed data there is no independent
root-matching factor, no pattern factor, and no additional target address.
The bound is for the ACTUAL realizable local mate image across all original
marked patterns and original colored pairings in these physical sets. -/
theorem actualSeededNormalRowMateData_card_le {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    {R : Finset (RowOccurrence τ)} {C : Finset (TraceCircleIndex τ)} {J : Type*}
    (root : J→ R) (seedSlot target : J→ FullSlots τ)
    (hrow : ∀ j,slotRow τ (seedSlot j)=(root j).val)
    (hcircle : ∀ j,slotCircle τ (seedSlot j)∈C)
    (hcover : ∀ a : R,∃ j,Relation.ReflTransGen (normalRowStep τ R C) (root j) a) :
    Nat.card (ActualSeededNormalRowMateData τ k hshape R C seedSlot target)≤105^R.card := by
  apply (Nat.card_le_card_of_injective _
    (encodeActualSeededNormalRowMateData_injective (k:=k) hshape hK root seedSlot target
      hrow hcircle hcover)).trans_eq
  rw [Nat.card_fun,fullRowMateCode_card,Nat.card_eq_fintype_card,Fintype.card_coe]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `component_trace_seed` -/

section

/-! # A literal trace fiber seeds its entire normal component for free

A retained regular trace circle has a forced original edge. Choosing an
actual incidence at any retained neighbor therefore needs no root-matching
record and no independent entering target-slot address.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem normalComponentCode_determines_mates_from_trace_seed
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ))
    (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hCp : C⊆regularPhysicalCircles p) (hCq : C⊆regularPhysicalCircles q)
    (b : Fin K) (hb : Sum.inr b∈C)
    (root : R) (hroot : NetworkIncidence τ root.val (Sum.inr b))
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (a : R) (hreach : Relation.ReflTransGen (normalRowStep τ R C) root a) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s) := by
  obtain ⟨z,hzr,hzc⟩ := networkIncidence_exists_slot τ hroot
  obtain ⟨u,hu⟩ := (physicalCircleFiberEquiv τ (Sum.inr b)).surjective ⟨z,hzc⟩
  have huz : traceSlot τ b u=z := congrArg Subtype.val hu
  have hseed : W.val.val z=V.val.val z := by
    rw [←huz]
    exact regular_trace_seed_eq_across_patterns p q W V hK b
      ((mem_regularPhysicalCircles p _).mp (hCp hb))
      ((mem_regularPhysicalCircles q _).mp (hCq hb)) u
  apply normalComponentCode_determines_mates p q W V hshape hK hpRepeat hqRepeat
    R C hRp hRq hCp hCq root z hzr ?_ hseed hcode a hreach
  simpa only [hzc] using hb

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
