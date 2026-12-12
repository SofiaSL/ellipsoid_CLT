import graph.vertical.initial.single_row_seed
import graph.vertical.initial.normal.row_cut_recovery
import graph.vertical.initial.circle.budget_ledger

/-! # Actual free or one-target root seeding

A literal outgoing trace mate is a free cross entry. Otherwise a normal
root needs just the canonical cross target selected from its finite row
cell; a wholly internal root needs no target. True role packets cover the
other roots. Paid copies avoid all forced singleton-trace seeds.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton RootedRolePacket

def RootTraceFree {K : ℕ} {τ : Fin K → FramedShape} {p : Pattern τ}
    (W : Pairing p (fun _ => 0)) (b : Fin K) : Prop :=
  W.val.val (traceSlot τ b false)=traceSlot τ b true

/-- The Boolean identifies a deterministic free trace target. The optional
address is present only for a nonfree root with an actual cross cell. -/
noncomputable def rootSeedRecord {K : ℕ} {τ : Fin K → FramedShape} {p : Pattern τ}
    (W : Pairing p (fun _ => 0)) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (F : FullRowMateCode) : Bool × Option (FullSlots τ) := by
  classical
  exact (decide (RootTraceFree W b),
    if RootTraceFree W b then none else
      if HasCrossRowCell F then
        some (W.val.val (fullRowSlot τ hshape (Sum.inr b) (rowCrossPort F))) else none)

private theorem seed_nextIndex_ne_self {K : ℕ} (hK : 1< K) (b : Fin K) :
    nextIndex b≠b := by
  intro he
  have hv := congrArg Fin.val he
  change (b.val+1)%K=b.val at hv
  have hb : b.val+1≤ K := by omega
  rcases lt_or_eq_of_le hb with hb | hb
  · rw [Nat.mod_eq_of_lt hb] at hv
    omega
  · rw [hb,Nat.mod_self] at hv
    omega

/-- One known outgoing trace mate is genuinely cross-row whenever there
are at least two original copies. -/
theorem rootTraceFree_actual_cross {K : ℕ} {τ : Fin K → FramedShape}
    {p : Pattern τ} (W : Pairing p (fun _ => 0)) (hK : 1< K) (b : Fin K)
    (hf : RootTraceFree W b) :
    factorRow τ (W.val.val (traceSlot τ b false)).1≠Sum.inr b := by
  rw [hf]
  change (Sum.inr (nextIndex b) : RowOccurrence τ)≠Sum.inr b
  exact fun h => seed_nextIndex_ne_self hK b (Sum.inr.inj h)

/-- The free flag or the one stored canonical target recovers ALL mates
of a normal original root, even when its partner rows differ a priori. -/
theorem rootSeedRecord_determines_row {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (b : Fin K) (bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p (Sum.inr b) bW)
    (hq : TwoPhysicalRowClass q (Sum.inr b) bV)
    (hc : fullRowMateCode p W hshape (Sum.inr b) bW hp=
      fullRowMateCode q V hshape (Sum.inr b) bV hq)
    (hs : rootSeedRecord W hshape b (fullRowMateCode p W hshape (Sum.inr b) bW hp)=
      rootSeedRecord V hshape b (fullRowMateCode q V hshape (Sum.inr b) bV hq)) :
    ∀ n : Fin 4,W.val.val (fullRowSlot τ hshape (Sum.inr b) n)=
      V.val.val (fullRowSlot τ hshape (Sum.inr b) n) := by
  classical
  have hflag := congrArg Prod.fst hs
  by_cases hfW : RootTraceFree W b
  · have hfV : RootTraceFree V b := by
      by_contra hn
      simp [rootSeedRecord,hfW,hn] at hflag
    let n := (fullRowSlotCoordinates τ hshape (traceSlot τ b false)).2
    have hn : fullRowSlot τ hshape (Sum.inr b) n=traceSlot τ b false :=
      (fullRowSlot_of_row τ hshape (traceSlot τ b false) (Sum.inr b) rfl).symm
    have he : W.val.val (fullRowSlot τ hshape (Sum.inr b) n)=
        V.val.val (fullRowSlot τ hshape (Sum.inr b) n) := by
      rw [hn]
      exact hfW.trans hfV.symm
    apply (fullRowMateCode_determines_mates_from_cross_enter p q W V hshape
      (Sum.inr b) bW bV hp hq n he ?_ hc).2
    rw [hn]
    exact rootTraceFree_actual_cross W hK b hfW
  · have hfV : ¬RootTraceFree V b := by
      intro hfV
      simp [rootSeedRecord,hfW,hfV] at hflag
    apply fullRowMateCode_determines_row_from_canonical_seed p q W V hshape
      (Sum.inr b) bW bV hp hq hc
    intro hcross
    have hcrossV : HasCrossRowCell (fullRowMateCode q V hshape (Sum.inr b) bV hq) := by
      rw [←hc]
      exact hcross
    have ht := congrArg Prod.snd hs
    simp only [rootSeedRecord,ite_eq_right hfW,ite_eq_right hfV,
      ite_eq_left hcross,ite_eq_left hcrossV] at ht
    rw [←hc] at ht
    exact Option.some.inj ht

/-- The literal actual paid family: only normal roots with a cross cell
and without the free outgoing trace target consume an address. -/
noncomputable def paidRootSeedCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (fun b => ∃ hb : (Sum.inr b : RowOccurrence τ)∈R,
    ¬RootTraceFree W b ∧
      HasCrossRowCell (normalComponentCode p W hshape hrepeat R hR ⟨Sum.inr b,hb⟩))

theorem paidRootSeedCopies_avoids_traceSingletonCopies {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    ∀ b∈paidRootSeedCopies p W hshape hrepeat R hR,b∉traceSingletonCopies p := by
  intro b hb ht
  obtain ⟨_,hn,_⟩ := (Finset.mem_filter.mp hb).2
  exact hn (traceSingletonCopies_forces_outgoing_mate p W b ht)

theorem paidRootSeedCopies_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    (paidRootSeedCopies p W hshape hrepeat R hR).card≤
      K-(traceSingletonCopies p).card :=
  root_seed_subset_card_le p _
    (paidRootSeedCopies_avoids_traceSingletonCopies p W hshape hrepeat R hR)

/-- Equal actual packets, normal cells and root seed records recover all
root mates. Normal-row metadata cover only the actual normal roots; there
is no assumption about unknown physical components or their seed coverage. -/
theorem actualRolePacket_rootSeeds_determine_all_roots
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (hpRepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (hqRepeat : ∀ C : Quotient q.square,rowFirst q C< rowLast q C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ a,readRow (address a)=a)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hRroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈normalRows p → Sum.inr b∈R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hseed : ∀ (b : Fin K) (hb : (Sum.inr b : RowOccurrence τ)∈R),
      rootSeedRecord W hshape b
          (normalComponentCode p W hshape hpRepeat R hRp ⟨Sum.inr b,hb⟩)=
        rootSeedRecord V hshape b
          (normalComponentCode q V hshape hqRepeat R hRq ⟨Sum.inr b,hb⟩)) :
    ∀ (b : Fin K) (n : Fin 4),W.val.val (fullRowSlot τ hshape (Sum.inr b) n)=
      V.val.val (fullRowSlot τ hshape (Sum.inr b) n) := by
  intro b
  by_cases hn : (Sum.inr b : RowOccurrence τ)∈normalRows p
  · let r : R := ⟨Sum.inr b,hRroot b hn⟩
    exact rootSeedRecord_determines_row p q W V hshape hK b
      (normalRowPartner p hpRepeat R hRp r) (normalRowPartner q hqRepeat R hRq r)
      (normalRowPartner_spec p hpRepeat R hRp r)
      (normalRowPartner_spec q hqRepeat R hRq r)
      (congrFun hcode r) (hseed b r.property)
  · intro n
    let x := fullRowSlot τ hshape (Sum.inr b) n
    have hx : slotRow τ x∉normalRows p := by
      simpa only [x,slotRow,fullRowSlot_row] using hn
    exact actualRolePacket_eq_mates p q hshape hpRepeat hqRepeat e hX hY address readRow
      hread W V hpacket x ((classTouchesRoles_iff_row_not_normal p e hX x).mpr hx)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
