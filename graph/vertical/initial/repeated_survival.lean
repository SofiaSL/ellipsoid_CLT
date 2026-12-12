import graph.vertical.initial.hermite_wick
import graph.vertical.initial.fresh.survival
import graph.vertical.initial.mp_defect
import graph.vertical.root.pair.gram.normal_trace_circles

/-!
# Repeated survival

This module collects the following parts, each in its own section:

- `multi_forced_matching_count`: Exact counts with disjoint prescribed matching edges
- `repeated_survival`: A repeated initial root cannot be an isolated regular row pair
-/

/-! ## `multi_forced_matching_count` -/

section

/-! # Exact counts with disjoint prescribed matching edges

The fixed edges are an embedding of literal endpoint pairs, so no endpoint
is reused. Repeated existing Wick fixed-partner deletion gives the exact
remaining matching count. The local marked-join ratio is then linear in the
old class size. Endpoint-address reuse is excluded separately by distinct
literal anchors, rather than being hidden in a degree estimate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof.JointRowPartition Wick

abbrev ForcedEdgePairings {α ι : Type*} {r : ℕ} (color : α → ι)
    (e : (Fin r × Fin 2) ↪ α) :=
  {P : Wick.Pairing color // ∀ i : Fin r,P.val (e (i,0))=e (i,1)}

private theorem forcedEdge_endpoints_ne {α : Type*} {r : ℕ}
    (e : (Fin r × Fin 2) ↪ α) (i : Fin r) : e (i,0)≠e (i,1) := by
  intro h
  have hh := congrArg Prod.snd (e.injective h)
  exact (by decide : (0 : Fin 2) ≠ 1) hh

private theorem forcedEdge_color_ne {α ι : Type*} {r : ℕ}
    (color : α → ι) (hc : Function.Injective color) (e : (Fin r × Fin 2) ↪ α) (i : Fin r) :
    color (e (i,1))≠color (e (i,0)) := by
  intro h
  exact forcedEdge_endpoints_ne e i (hc h).symm

private def forcedEdgeRemainderEmbedding {α : Type*} {r : ℕ}
    (e : (Fin (r+1) × Fin 2) ↪ α) :
    (Fin r × Fin 2) ↪ Wick.Remaining (e (Fin.last r,0)) (e (Fin.last r,1)) where
  toFun z := ⟨e (z.1.castSucc,z.2),by
    constructor <;> intro h <;>
      exact Fin.castSucc_ne_last z.1 (congrArg Prod.fst (e.injective h))⟩
  inj' x y h := by
    have hh := e.injective (congrArg Subtype.val h)
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : Fin (r+1) × Fin 2 => z.1.val) hh
    · exact congrArg (fun z : Fin (r+1) × Fin 2 => z.2) hh

/-- Remove only the final literal forced edge; all earlier prescribed edges
remain prescribed in the actual remaining slot alphabet. -/
private noncomputable def deleteFinalForcedEdgeEquiv {α ι : Type*} {r : ℕ}
    (color : α → ι) (hc : Function.Injective color)
    (e : (Fin (r+1) × Fin 2) ↪ α) :
    ForcedEdgePairings color e ≃
      ForcedEdgePairings
        (fun z : Wick.Remaining (e (Fin.last r,0)) (e (Fin.last r,1)) => color z.val)
        (forcedEdgeRemainderEmbedding e) where
  toFun P := by
    refine ⟨Wick.remove P.val (P.property (Fin.last r)),?_⟩
    intro i
    apply Subtype.ext
    exact P.property i.castSucc
  invFun Q := by
    let hcol := forcedEdge_color_ne color hc e (Fin.last r)
    refine ⟨Wick.insert hcol Q.val,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Wick.insert_apply,Wick.insertMap_left]
    · let x := forcedEdgeRemainderEmbedding e (j,0)
      change (Wick.insert hcol Q.val).val x.val=
        (forcedEdgeRemainderEmbedding e (j,1)).val
      rw [Wick.insert_apply,Wick.insertMap_remaining]
      exact congrArg Subtype.val (Q.property j)
  left_inv P := by
    apply Subtype.ext
    have hh := (Wick.fiberEquiv color (e (Fin.last r,0))
      ⟨e (Fin.last r,1),forcedEdge_color_ne color hc e (Fin.last r)⟩).left_inv
        ⟨P.val,Subtype.ext (P.property (Fin.last r))⟩
    exact congrArg (fun z : {Q : Wick.Pairing color // Wick.partner (e (Fin.last r,0)) Q=
      ⟨e (Fin.last r,1),forcedEdge_color_ne color hc e (Fin.last r)⟩} => z.val) hh
  right_inv Q := by
    apply Subtype.ext
    exact (Wick.fiberEquiv color (e (Fin.last r,0))
      ⟨e (Fin.last r,1),forcedEdge_color_ne color hc e (Fin.last r)⟩).right_inv Q.val

/-- Distinct prescribed edges consume their literal two endpoints each. -/
theorem forcedEdge_count_le_half {α : Type*} [Fintype α] {r n : ℕ}
    (e : (Fin r × Fin 2) ↪ α) (hcard : Fintype.card α=2*n) : r ≤ n := by
  have hh := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  rw [hcard] at hh
  omega

/-- Exact finite cardinality after all disjoint literal forced edges have
been deleted. The original slot coloring may be any injective coloring. -/
theorem disjointForcedEdgesPairing_natCard (r : ℕ) :
    ∀ (α ι : Type*) [Fintype α] (n : ℕ) (_hcard : Fintype.card α=2*n)
      (color : α → ι) (_hc : Function.Injective color) (e : (Fin r × Fin 2) ↪ α),
      Nat.card (ForcedEdgePairings color e)=Wick.unrestrictedPairingCount (n-r) := by
  induction r with
  | zero =>
    intro α ι _ n hcard color hc e
    let E : ForcedEdgePairings color e ≃ Wick.Pairing color := {
      toFun := Subtype.val
      invFun := fun P => ⟨P,fun i => Fin.elim0 i⟩
      left_inv := fun P => Subtype.ext rfl
      right_inv := fun P => rfl }
    rw [Nat.card_congr E]
    simpa only [Nat.sub_zero] using
      Wick.pairing_card_of_injective_color n α ι hcard color hc
  | succ r ih =>
    intro α ι _ n hcard color hc e
    have hremaining : Fintype.card (Wick.Remaining (e (Fin.last r,0)) (e (Fin.last r,1)))=
        2*(n-1) := by
      rw [Wick.card_remaining (forcedEdge_endpoints_ne e (Fin.last r)),hcard]
      omega
    rw [Nat.card_congr (deleteFinalForcedEdgeEquiv color hc e)]
    have hh := ih (Wick.Remaining (e (Fin.last r,0)) (e (Fin.last r,1))) ι (n-1)
      hremaining (fun z => color z.val) (hc.comp Subtype.val_injective) (forcedEdgeRemainderEmbedding e)
    rw [hh]
    congr 1
    omega

noncomputable def rowPacketForcedCount (s r : ℕ) : ℕ :=
  Wick.unrestrictedPairingCount (2*(s+2)-r)

theorem classSlots_disjointForcedEdges_natCard {M r : ℕ}
    (R : Setoid (Fin M)) (q : Quotient R) (e : (Fin r × Fin 2) ↪ ClassSlots R q) :
    Nat.card (ForcedEdgePairings (id : ClassSlots R q → ClassSlots R q) e)=
      rowPacketForcedCount (blockSize (ofSetoid R) (classIndex R q)) r := by
  apply disjointForcedEdgesPairing_natCard r (ClassSlots R q) (ClassSlots R q)
    (2*(blockSize (ofSetoid R) (classIndex R q)+2)) ?_ id Function.injective_id e
  rw [card_ClassSlots]
  omega

/-- Adding four slots with one prescribed new/old edge leaves only two
additional free slots, so the matching factor is linear in the old size. -/
theorem rowPacketForcedCount_marked_join (s r : ℕ) (hr : r ≤ 2*(s+2)) :
    rowPacketForcedCount (s+1) (r+1)=
      (4*s+9-2*r)*rowPacketForcedCount s r := by
  unfold rowPacketForcedCount
  have hn : 2*(s+1+2)-(r+1)=(2*(s+2)-r)+1 := by omega
  rw [hn,Wick.unrestrictedPairingCount_succ]
  congr 1
  omega

theorem marked_join_factor_le (s r N : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    4*s+9-2*r ≤ 13*N := by omega

theorem rowPacketForcedCount_marked_join_le (s r N : ℕ)
    (hr : r ≤ 2*(s+2)) (hs : 1 ≤ s) (hsN : s ≤ N) :
    rowPacketForcedCount (s+1) (r+1) ≤ 13*N*rowPacketForcedCount s r := by
  rw [rowPacketForcedCount_marked_join s r hr]
  exact Nat.mul_le_mul_right _ (marked_join_factor_le s r N hs hsN)

/-- A literal endpoint address cannot be reused by distinct old-row anchors.
This is the injectivity needed before claiming one address refund per mark. -/
theorem endpointPositions_injective_of_distinct_anchors
    {A : Type*} {t N : ℕ} (anchor : Fin t ↪ Fin N) (position : Fin t → A)
    (read : A → Fin N) (hread : ∀ i,read (position i)=anchor i) :
    Function.Injective position := by
  intro i j h
  apply anchor.injective
  exact (hread i).symm.trans ((congrArg read h).trans (hread j))

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `repeated_survival` -/

section

/-! # A repeated initial root cannot be an isolated regular row pair

Four old slots must consume all four root slots if no third sample-row
occurrence exists. A horizontal source row misses at least one of the two
source endpoints, contradicting that complete pairing. The conclusion is an
actual positive slot in another copy with the same numerical sample label.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

abbrev RootAddresses (k : Fin 5) := Σ u : Fin 4,Fin (extraDegree k u)

def sourceRowSlot (τ : B → FramedShape) (k : B → Fin 5) (b : B)
    (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    GlobalSlots (copyDegree τ k) :=
  ⟨⟨b,Sum.inl (q,x.1)⟩,x.2⟩

theorem sourceRowSlot_injective (τ : B → FramedShape) (k : B → Fin 5)
    (b : B) (q : Fin (τ b).squares) : Function.Injective (sourceRowSlot τ k b q) := by
  intro x y h
  have hfac := congrArg Sigma.fst h
  have he : Sum.inl (q,x.1)=Sum.inl (q,y.1) := eq_of_heq (Sigma.mk.inj hfac).2
  have hxy : x.1=y.1 := congrArg Prod.snd (Sum.inl.inj he)
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change x=y at hxy
  subst y
  apply congrArg (fun z : Fin ((τ b).edge q x) => (⟨x,z⟩ : VerticalRootPairGramWick.SourceRowSlots (τ b) q))
  apply Fin.ext
  exact congrArg (fun z : GlobalSlots (copyDegree τ k) => z.2.val) h

/-- Old-old mates in one copy are excluded by the original injective source
labels and by the original Hermite factor colors. -/
theorem source_row_mate_is_root_of_same_copy (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (hcopy : (W.val.val (sourceRowSlot τ k b q x)).1.1=b) :
    ∃ z : RootAddresses (k b),W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b z.1 z.2 := by
  have hcoord := W.property (sourceRowSlot τ k b q x)
  have hcolor := W.val.property.2 (sourceRowSlot τ k b q x)
  rcases hm : W.val.val (sourceRowSlot τ k b q x) with ⟨⟨b',f⟩,r⟩
  rw [hm] at hcopy hcoord hcolor
  change b'=b at hcopy
  subst b'
  cases f with
  | inl y =>
    have hs : y.1=q := (s b).injective (congrArg Prod.fst hcoord)
    have hc : y.2=x.1 := (c b).injective (congrArg Prod.snd hcoord)
    have hy : y=(q,x.1) := Prod.ext hs hc
    subst y
    exact False.elim (hcolor rfl)
  | inr u => exact ⟨⟨u,r⟩,rfl⟩

/-- The repeated row in a genuine initial horizontal wrap must occur in a
third positive row occurrence. In a pure sector0 moment this excludes the
regular eight-slot row and forces at least twelve slots; mixed sectors may
instead supply a two-slot root, so the literal positive-slot conclusion is
retained without an unsupported degree claim. -/
theorem repeated_root_has_external_sample_slot (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b=0) (hshape : ProperHorizontalShape (τ b))
    (hrepeat : a b ∈ Set.range (s b)) :
    ∃ z : GlobalSlots (copyDegree τ k),
      (copyCoordinate τ a s c i j z.1).1=a b ∧ z.1.1 ≠ b := by
  classical
  obtain ⟨q,hq⟩ := hrepeat
  by_contra hex
  let O := VerticalRootPairGramWick.SourceRowSlots (τ b) q
  let R := RootAddresses (k b)
  have hcopy (x : O) : (W.val.val (sourceRowSlot τ k b q x)).1.1=b := by
    by_contra hne
    apply hex
    refine ⟨W.val.val (sourceRowSlot τ k b q x),?_,hne⟩
    have h := congrArg Prod.fst (W.property (sourceRowSlot τ k b q x))
    exact h.trans hq
  have hroot (x : O) : ∃ z : R,W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b z.1 z.2 :=
    source_row_mate_is_root_of_same_copy τ k a s c i j W b q x (hcopy x)
  let f : O → R := fun x => Classical.choose (hroot x)
  have hf (x : O) : W.val.val (sourceRowSlot τ k b q x)=
      rootSlot τ k b (f x).1 (f x).2 := Classical.choose_spec (hroot x)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply sourceRowSlot_injective τ k b q
    apply W.val.val.injective
    exact (hf x).trans ((congrArg (fun z : R => rootSlot τ k b z.1 z.2) hxy).trans
      (hf y).symm)
  have hO : Fintype.card O=4 := by
    dsimp only [O,VerticalRootPairGramWick.SourceRowSlots]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact degreeFourRows_of_horizontalShape hshape q q.isLt
  have hR : Fintype.card R=4 := by
    dsimp only [R,RootAddresses]
    rw [Fintype.card_sigma]
    simp [extraDegree,hk]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj,hO.trans hR.symm⟩).2
  rcases ChildTransport.row_endpoint_nonincidence hshape q with hl | hr
  · let z : R := ⟨2,⟨0,by simp [extraDegree,hk]⟩⟩
    obtain ⟨x,hx⟩ := hsurj z
    have he := hf x
    rw [hx] at he
    have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
    rw [he] at hc
    change c b (τ b).toShape.left=c b x.1 at hc
    have hcx := (c b).injective hc
    have hh := Nat.zero_lt_of_lt x.2.isLt
    rw [← hcx] at hh
    change 0 < (τ b).edge q 0 at hh
    omega
  · let z : R := ⟨3,⟨0,by simp [extraDegree,hk]⟩⟩
    obtain ⟨x,hx⟩ := hsurj z
    have he := hf x
    rw [hx] at he
    have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
    rw [he] at hc
    change c b (τ b).toShape.right=c b x.1 at hc
    have hcx := (c b).injective hc
    have hh := Nat.zero_lt_of_lt x.2.isLt
    rw [← hcx] at hh
    change 0 < (τ b).edge q 1 at hh
    omega

end EllipsoidFitting.Graph.InitialWrapSurvival

end
