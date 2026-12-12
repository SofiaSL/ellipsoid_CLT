import graph.vertical.initial.alternating_cycle_geometry
import graph.wick.matching_edge_chart
import graph.vertical.initial.local.source
import graph.vertical.initial.rooted.singleton_circle_bound

/-!
# Singleton forced mate

This module collects the following parts, each in its own section:

- `iterated_matching_contraction`: Exact repeated contraction of a fixed old-slot pairing
- `mixed_source_middle`: Actual external mates above a mixed source circle create a middle class
- `singleton_forced_mate`: A singleton source-circle debt has a forced root mate
-/

/-! ## `iterated_matching_contraction` -/

section

/-! # Exact repeated contraction of a fixed old-slot pairing

Each fixed pair is removed by the checked matching surgery. The original
entering partners, together with the final root matching, recover the entire
original matching. Only the final root alphabet has the sharp half-degree
bound here; no sharp bound for the complete partner record is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

universe u
variable {A B I : Type*}

/-- An injective coloring has exactly the same legal pairings as plain slots. -/
def injectiveColorEquiv (color : A → I) (hcolor : Function.Injective color) :
    Wick.Pairing color ≃ PlainMatching A where
  toFun := forgetColors
  invFun P := ⟨P.val,P.property.1,fun x h => P.property.2 x (hcolor h)⟩
  left_inv P := by apply Subtype.ext; rfl
  right_inv P := by apply Subtype.ext; rfl

/-- Relabel a plain matching while retaining its exact mate permutation. -/
def plainMatchingEquiv (E : A ≃ B) : PlainMatching A ≃ PlainMatching B where
  toFun P := ⟨E.symm.trans (P.val.trans E),
    fun b => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun b h => P.property.2 (E.symm b) (by
      have hh := congrArg E.symm h
      simpa only [id_eq,Equiv.trans_apply,Equiv.symm_apply_apply] using hh)⟩
  invFun P := ⟨E.trans (P.val.trans E.symm),
    fun a => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun a h => P.property.2 (E a) (by
      have hh := congrArg E h
      simpa only [id_eq,Equiv.trans_apply,Equiv.apply_symm_apply] using hh)⟩
  left_inv P := by
    apply Wick.Pairing.ext
    intro a
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  right_inv P := by
    apply Wick.Pairing.ext
    intro b
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]

@[simp] theorem plainMatchingEquiv_apply (E : A ≃ B) (P : PlainMatching A) (a : A) :
    (plainMatchingEquiv E P).val (E a)=E (P.val a) := by
  change E (P.val (E.symm (E a)))=E (P.val a)
  rw [Equiv.symm_apply_apply]

/-- The complement of the displayed final pair is literally the old slots. -/
noncomputable def stripFinalPairEquiv (A : Type*) : A ≃ Wick.Remaining
    (Sum.inr false : A ⊕ Bool) (Sum.inr true) :=
  Equiv.ofBijective (fun a => ⟨Sum.inl a,by simp⟩) (by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨z,ha,hb⟩
      cases z with
      | inl a => exact ⟨a,rfl⟩
      | inr b =>
        cases b with
        | false => exact False.elim (ha rfl)
        | true => exact False.elim (hb rfl))

/-- Reindex the actual remaining matching, whose subtype-value coloring is
injective, back to its retained plain slots. -/
noncomputable def remainingMatchingEquiv (A : Type*) :
    Wick.Pairing (fun z : Wick.Remaining
      (Sum.inr false : A ⊕ Bool) (Sum.inr true) => (z : A ⊕ Bool)) ≃ PlainMatching A :=
  (injectiveColorEquiv _ Subtype.val_injective).trans
    (plainMatchingEquiv (stripFinalPairEquiv A).symm)

private theorem finalPair_ne (A : Type*) :
    (Sum.inr false : A ⊕ Bool) ≠ Sum.inr true := by simp

noncomputable def contractFinalPair (P : PlainMatching (A ⊕ Bool)) :
    (A ⊕ Bool) × PlainMatching A :=
  (P.val (Sum.inr false), remainingMatchingEquiv A
    (contractionRemainder P (Sum.inr false) (Sum.inr true) (finalPair_ne A)))

noncomputable def restoreFinalPair (record : (A ⊕ Bool) × PlainMatching A) :
    PlainMatching (A ⊕ Bool) :=
  restoreMatching (Sum.inr false) (Sum.inr true) (finalPair_ne A) record.1
    ((remainingMatchingEquiv A).symm record.2)

theorem restore_contractFinalPair (P : PlainMatching (A ⊕ Bool)) :
    restoreFinalPair (contractFinalPair P)=P := by
  unfold restoreFinalPair contractFinalPair
  rw [Equiv.symm_apply_apply]
  exact restore_contraction P (Sum.inr false) (Sum.inr true) (finalPair_ne A)

theorem contractFinalPair_injective : Function.Injective (@contractFinalPair A) := by
  intro P Q h
  exact (restore_contractFinalPair P).symm.trans
    ((congrArg restoreFinalPair h).trans (restore_contractFinalPair Q))

/-- Repeated fixed pairs are explicit summands, so their order and endpoints
are part of the input rather than choices made by the pruning algorithm. -/
def IteratedSlots (R : Type u) : ℕ → Type u
  | 0 => R
  | n+1 => IteratedSlots R n ⊕ Bool

/-- All non-root data retained by exact surgery are original entering
partners. This record is exact but is not claimed to have sharp entropy. -/
def PruningRecord (R : Type u) : ℕ → Type u
  | 0 => PlainMatching R
  | n+1 => IteratedSlots R (n+1) × PruningRecord R n

noncomputable def pruneRecord (R : Type u) :
    (n : ℕ) → PlainMatching (IteratedSlots R n) → PruningRecord R n
  | 0,P => P
  | n+1,P => let step := contractFinalPair P
    (step.1,pruneRecord R n step.2)

noncomputable def restoreRecord (R : Type u) :
    (n : ℕ) → PruningRecord R n → PlainMatching (IteratedSlots R n)
  | 0,P => P
  | n+1,record => restoreFinalPair (record.1,restoreRecord R n record.2)

theorem restore_pruneRecord (R : Type u) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) :
    restoreRecord R n (pruneRecord R n P)=P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change restoreFinalPair ((contractFinalPair P).1,
      restoreRecord R n (pruneRecord R n (contractFinalPair P).2))=P
    rw [ih]
    exact restore_contractFinalPair P

theorem pruneRecord_injective (R : Type u) (n : ℕ) :
    Function.Injective (pruneRecord R n) := by
  intro P Q h
  exact (restore_pruneRecord R n P).symm.trans
    ((congrArg (restoreRecord R n) h).trans (restore_pruneRecord R n Q))

def recordRootMatching (R : Type u) : (n : ℕ) → PruningRecord R n → PlainMatching R
  | 0,P => P
  | n+1,record => recordRootMatching R n record.2

noncomputable def prunedRootMatching (R : Type u) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) : PlainMatching R :=
  recordRootMatching R n (pruneRecord R n P)

/-- There are four literal full-root slots per copy. Their final pairing
alphabet spends one choice for each of its two-root pairs. -/
theorem rootMatching_card_le (K : ℕ) :
    Nat.card (PlainMatching (Fin K × Fin 4)) ≤ (4*K)^(2*K) := by
  have h := Wick.pairing_card_le_pow_half (id : Fin K × Fin 4 → Fin K × Fin 4)
  have hc : Fintype.card (Fin K × Fin 4)=4*K := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    omega
  rw [hc] at h
  have hh : 4*K/2=2*K := by omega
  simpa only [PlainMatching,hh] using h

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `mixed_source_middle` -/

section

/-! # Actual external mates above a mixed source circle create a middle class -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport CactusSeparatorProof

/-- Opposite chronological row colors at one physical source circle send
actual mates to both sides of this copy. The unchanged circle class is
therefore a genuine middle appearance. -/
theorem mixed_source_circle_middle_of_external {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (b : Fin K) (hk : k b=0 ∨ k b=4) (e : Fin ((τ b).interior+2))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e))
    (hext : ∀ x : LocalSourceSlots (τ b) e,
      (W.val.val (localSourceSlot τ k b hk e x)).1.1 ≠ b)
    (hz : middleRowClasses p b=∅) : 1 ≤ weightedMiddle p b := by
  obtain ⟨x,y,hne⟩ := mixed_wrap_circle_direction_nonconstant p k b hk e hmix
  have hrow (z : LocalSourceSlots (τ b) e) :
      rowFirst p (Quotient.mk p.square (factorRow τ (localSourceSlot τ k b hk e z).1))=b ∨
      rowLast p (Quotient.mk p.square (factorRow τ (localSourceSlot τ k b hk e z).1))=b := by
    apply rowClass_first_or_last_of_no_middle p b hz
    exact (mem_squareAt_iff p b _).mpr ⟨factorRow τ (localSourceSlot τ k b hk e z).1,
      by rw [factorRow_copy,localSourceSlot_copy],rfl⟩
  have hboth (u v : LocalSourceSlots (τ b) e)
      (hf : rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e u).1))=b)
      (hl : rowLast p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e v).1))=b) :
      1 ≤ weightedMiddle p b := by
    have hfuture := external_mate_circle_future_of_rowFirst p k W
      (localSourceSlot τ k b hk e u)
      (by simpa only [localSourceSlot_copy] using hext u)
      (by simpa only [localSourceSlot_copy] using hf)
    have hpast := external_mate_circle_past_of_rowLast p k W
      (localSourceSlot τ k b hk e v)
      (by simpa only [localSourceSlot_copy] using hext v)
      (by simpa only [localSourceSlot_copy] using hl)
    simp only [localSourceSlot_copy,localSourceSlot_circle] at hfuture hpast
    exact weightedMiddle_pos_of_circle_middle p b _
      (circle_class_mem_middle p b (sourceCircle τ b e) rfl hpast hfuture)
  by_cases hx : rowFirst p (Quotient.mk p.square
      (factorRow τ (localSourceSlot τ k b hk e x).1))=b
  · have hy : ¬rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e y).1))=b := by
      intro hy
      exact hne (by simp only [localSourceDirection,hx,hy,decide_true])
    exact hboth x y hx ((hrow y).resolve_left hy)
  · have hy : rowFirst p (Quotient.mk p.square
        (factorRow τ (localSourceSlot τ k b hk e y).1))=b := by
      by_contra hy
      exact hne (by simp only [localSourceDirection,hx,hy,decide_false])
    exact hboth y x hy ((hrow x).resolve_left hx)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `singleton_forced_mate` -/

section

/-! # A singleton source-circle debt has a forced root mate

The source endpoint and the original root port determine this mate without
reading a global address. This is a concrete singleton refund for a later
sharp rooted code; it is not a configuration-count estimate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

def repeatedRootOrdinal {K : ℕ} (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0)
    (u : Fin 4) : Fin (extraDegree (k b) u) :=
  ⟨0,by simp [extraDegree,hk]⟩

theorem singleton_source_slot_forced_root_mate {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (C : Quotient p.circle) (hC : C∈singletonCirclesAt p b)
    (e : Fin ((τ b).interior+2)) (he : Quotient.mk p.circle (sourceCircle τ b e)=C)
    (x : SourceCircleSlots (τ b) e) :
    ∃ hk : k b=0,
      (e=(τ b).toShape.left ∧ W.val.val (sourceCircleSlot τ k b e x)=
        rootSlot τ k b 2 (repeatedRootOrdinal k b hk 2)) ∨
      (e=(τ b).toShape.right ∧ W.val.val (sourceCircleSlot τ k b e x)=
        rootSlot τ k b 3 (repeatedRootOrdinal k b hk 3)) := by
  have hk := singletonCirclesAt_sector_zero p k W hK hshape hm b C hC
  refine ⟨hk,?_⟩
  have hs := congrArg Prod.fst (W.property (sourceCircleSlot τ k b e x))
  have hc := congrArg Prod.snd (W.property (sourceCircleSlot τ k b e x))
  change Quotient.mk p.square (factorRow τ (W.val.val (sourceCircleSlot τ k b e x)).1)=
    Quotient.mk p.square (Sum.inl ⟨b,x.1⟩) at hs
  change Quotient.mk p.circle (factorCircle τ (W.val.val (sourceCircleSlot τ k b e x)).1)=
    Quotient.mk p.circle (sourceCircle τ b e) at hc
  have hcopy : (W.val.val (sourceCircleSlot τ k b e x)).1.1=b := by
    have hh := singletonCirclesAt_confined p b C hC _ (hc.trans he)
    simpa only [factorCircle_copy] using hh
  have hne := W.val.property.2 (sourceCircleSlot τ k b e x)
  rcases hz : W.val.val (sourceCircleSlot τ k b e x) with ⟨⟨d,f⟩,r⟩
  rw [hz] at hs hc hcopy hne
  change d=b at hcopy
  subst d
  cases f with
  | inl z =>
    have hq : z.1=x.1 := p.source_square_injective b z.1 x.1 (Quotient.exact hs)
    have he' : z.2=e := p.source_circle_injective b z.2 e (Quotient.exact hc)
    exfalso
    apply hne
    change (⟨b,Sum.inl z⟩ : CopyFactor τ)=⟨b,Sum.inl (x.1,e)⟩
    exact congrArg (fun z => (⟨b,Sum.inl z⟩ : CopyFactor τ)) (Prod.ext hq he')
  | inr u =>
    fin_cases u
    · exact False.elim (confined_circle_not_outer p hK b C
        (singletonCirclesAt_confined p b C hC) b 0 (hc.trans he))
    · exact False.elim (confined_circle_not_outer p hK b C
        (singletonCirclesAt_confined p b C hC) b 1 (hc.trans he))
    · have he' : (τ b).toShape.left=e := p.source_circle_injective b _ _ (Quotient.exact hc)
      exact Or.inl ⟨he'.symm,rootSlot_ordinal_zero τ k b (Or.inl hk) 2 r⟩
    · have he' : (τ b).toShape.right=e := p.source_circle_injective b _ _ (Quotient.exact hc)
      exact Or.inr ⟨he'.symm,rootSlot_ordinal_zero τ k b (Or.inl hk) 3 r⟩

/-- Across different rooted kernels, this physical old-slot mate is fixed
by its singleton source endpoint alone. -/
theorem singleton_source_slot_mate_determined {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hK : 1 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hm : AllSectorMarked p k) (hn : AllSectorMarked q k) (b : Fin K)
    (C : Quotient p.circle) (D : Quotient q.circle)
    (hC : C∈singletonCirclesAt p b) (hD : D∈singletonCirclesAt q b)
    (e : Fin ((τ b).interior+2))
    (he : Quotient.mk p.circle (sourceCircle τ b e)=C)
    (hf : Quotient.mk q.circle (sourceCircle τ b e)=D) (x : SourceCircleSlots (τ b) e) :
    W.val.val (sourceCircleSlot τ k b e x)=V.val.val (sourceCircleSlot τ k b e x) := by
  obtain ⟨hk,hW⟩ := singleton_source_slot_forced_root_mate p k W hK hshape hm b C hC e he x
  obtain ⟨hj,hV⟩ := singleton_source_slot_forced_root_mate q k V hK hshape hn b D hD e hf x
  rcases hW with ⟨heL,hW⟩ | ⟨heR,hW⟩ <;>
    rcases hV with ⟨heL',hV⟩ | ⟨heR',hV⟩
  · exact hW.trans hV.symm
  · exact False.elim ((τ b).boundary_distinct (heL.symm.trans heR'))
  · exact False.elim ((τ b).boundary_distinct (heL'.symm.trans heR))
  · exact hW.trans hV.symm

end EllipsoidFitting.Graph.InitialRootedWick

end
