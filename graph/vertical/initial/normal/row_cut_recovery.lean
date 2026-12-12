import graph.vertical.initial.normal.component_trace_seed
import graph.vertical.initial.rooted.role_packet

/-!
# Row cut recovery

This module collects the following parts, each in its own section:

- `component_packet_seed`: Constructed role packets seed global normal-row components
- `row_cut_recovery`: The actual role record reconstructs the normal row cut
-/

/-! ## `component_packet_seed` -/

section

/-! # Constructed role packets seed global normal-row components

A removed row class is known from the actual role packet. At an incident
retained circle, its original slot mate determines the normal neighbor's
entering mate. The global normal component then uses only the finite
105-symbol row cells. No independent boundary target address is recorded.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

theorem classTouchesRoles_iff_row_not_normal {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (x : FullSlots τ) :
    ClassTouchesRoles p e x ↔ slotRow τ x∉normalRows p := by
  constructor
  · rintro ⟨i,hi⟩ hn
    have hav := (mem_normalRows p (slotRow τ x)).mp hn
    have hr : (e i).val∈rootedRowRoleSupport p := by
      rw [hX]
      exact (e i).property
    exact hav (e i).val hr hi.symm
  · intro hn
    by_contra ht
    apply hn
    apply (mem_normalRows p (slotRow τ x)).mpr
    intro r hr he
    have hrX : r∈X := by rw [←hX];exact hr
    obtain ⟨i,hi⟩ := e.surjective ⟨r,hrX⟩
    apply ht
    refine ⟨i,?_⟩
    have hir : (e i).val=r := congrArg Subtype.val hi
    exact he.symm.trans (congrArg (Quotient.mk p.square) hir.symm)

/-- The seed is computed from the actual finite role record, rather than
supplied as an extra equality of the unknown normal-row mates. -/
theorem actualRolePacket_normalComponentCode_determines_mates
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ r,readRow (address r)=r)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ))
    (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hCp : C⊆regularPhysicalCircles p) (hCq : C⊆regularPhysicalCircles q)
    (root : R) (c : TraceCircleIndex τ) (hc : c∈C)
    (x : FullSlots τ) (hx : slotRow τ x∉normalRows p) (hxc : slotCircle τ x=c)
    (hroot : NetworkIncidence τ root.val c)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (a : R) (hreach : Relation.ReflTransGen (normalRowStep τ R C) root a) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s) := by
  have hlookup : W.val.val x=V.val.val x :=
    actualRolePacket_eq_mates p q hshape hpRepeat hqRepeat e hX hY address readRow
      hread W V hpacket x ((classTouchesRoles_iff_row_not_normal p e hX x).mpr hx)
  obtain ⟨y,hyr,hyc⟩ := networkIncidence_exists_slot τ hroot
  have hseed : W.val.val y=V.val.val y :=
    regular_physical_circle_mates_eq_of_one p q W V hshape hK c
      ((mem_regularPhysicalCircles p c).mp (hCp hc))
      ((mem_regularPhysicalCircles q c).mp (hCq hc)) x hxc hlookup y hyc
  apply normalComponentCode_determines_mates p q W V hshape hK hpRepeat hqRepeat
    R C hRp hRq hCp hCq root y hyr ?_ hseed hcode a hreach
  simpa only [hyc] using hc

/-- Every actual row-cut/retained-circle incidence supplies its own original
known slot. This is the literal packet-to-component boundary bridge. -/
theorem actualRolePacket_seeds_normal_component_at_row_boundary
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ r,readRow (address r)=r)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (C : Finset (TraceCircleIndex τ))
    (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hCp : C⊆regularPhysicalCircles p) (hCq : C⊆regularPhysicalCircles q)
    (root : R) (d : RowOccurrence τ) (hd : d∉normalRows p)
    (c : TraceCircleIndex τ) (hc : c∈C)
    (hdc : NetworkIncidence τ d c) (hroot : NetworkIncidence τ root.val c)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (a : R) (hreach : Relation.ReflTransGen (normalRowStep τ R C) root a) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s) := by
  obtain ⟨x,hxr,hxc⟩ := networkIncidence_exists_slot τ hdc
  apply actualRolePacket_normalComponentCode_determines_mates p q W V hshape hK
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R C hRp hRq hCp hCq
    root c hc x ?_ hxc hroot hcode a hreach
  simpa only [hxr] using hd

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_cut_recovery` -/

section

/-! # The actual role record reconstructs the normal row cut

The domain of the reconstructed original-slot mate graph is exactly the
union of row classes that meet the actual role support. Thus equal finite
role packets determine the complete physical row cut, rather than requiring
it as a shared-field hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

theorem classTouchesRoles_iff_of_actualRolePacket_eq
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hp : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hq : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ r,readRow (address r)=r)
    (hpacket : actualRolePacket p hshape hp e hX address W=
      actualRolePacket q hshape hq e hY address V)
    (x : FullSlots τ) :
    ClassTouchesRoles p e x ↔ ClassTouchesRoles q e x := by
  constructor
  · intro hx
    have hg := (packetMateGraph_actual p hshape hp e hX address W readRow hread
      x (W.val.val x)).mpr ⟨hx,rfl⟩
    rw [hpacket] at hg
    exact ((packetMateGraph_actual q hshape hq e hY address V readRow hread
      x (W.val.val x)).mp hg).1
  · intro hx
    have hg := (packetMateGraph_actual q hshape hq e hY address V readRow hread
      x (V.val.val x)).mpr ⟨hx,rfl⟩
    rw [←hpacket] at hg
    exact ((packetMateGraph_actual p hshape hp e hX address W readRow hread
      x (V.val.val x)).mp hg).1

/-- Equal CONSTRUCTED packets determine which original physical rows are
normal. Only the common fixed role enumeration and literal address reader
are used; no equality of the unknown quotient partitions is assumed. -/
theorem normalRows_eq_of_actualRolePacket_eq
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hp : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hq : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ r,readRow (address r)=r)
    (hpacket : actualRolePacket p hshape hp e hX address W=
      actualRolePacket q hshape hq e hY address V) :
    normalRows p=normalRows q := by
  ext a
  let z := fullRowSlot τ hshape a 0
  have ht := classTouchesRoles_iff_of_actualRolePacket_eq p q W V hshape hp hq
    e hX hY address readRow hread hpacket z
  rw [classTouchesRoles_iff_row_not_normal p e hX z,
    classTouchesRoles_iff_row_not_normal q e hY z] at ht
  have hnot : (a∉normalRows p) ↔ (a∉normalRows q) := by
    simpa only [z,slotRow,fullRowSlot_row] using ht
  constructor
  · intro ha
    by_contra hb
    exact (hnot.mpr hb) ha
  · intro ha
    by_contra hb
    exact (hnot.mp hb) ha

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
