import graph.offdiag.schur.collision.wrap
import graph.offdiag.schur.collision.trace_singleton

/-!
# Wrapped receiver

This module collects the following parts, each in its own section:

- `wrapped_receiver_rigidity`: Actual wrapped receivers, without a false ProperHorizontalShape instance for the wrap. The full receiver premise below is the literal same-P row predicate. Its port permutation is computed, and the or
- `wrapped_receiver_cut`: Exact local eight-slot deletion, with the zero-walk branch separate. The original H1 output colors are retained when a Gram edge is erased. The actual global pairing is restricted only to the proved m
-/

/-! ## `wrapped_receiver_rigidity` -/

section

/-! Actual wrapped receivers, without a false ProperHorizontalShape
instance for the wrap. The full receiver premise below is the literal
same-P row predicate. Its port permutation is computed, and the original
injective C labels reduce it to exactly two incoming orientations. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource
open InitialWrapHermite SingletonGeometry
variable {K d m : ℕ}
abbrev Port := Fin 2 × Fin 2

private theorem actualSlot_ext {F : Type*} {r : F → ℕ}
    (z w : GlobalSlots r) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩;rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have h : u=v:=Fin.ext hv
  cases h;rfl

private noncomputable def shapeFreePhysicalWalkEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (q : Fin (l b+1)) :
    Port ≃ SchurSourcePhysical.RowSlots τ l (fun _=>0) (.inr ⟨b,q⟩) :=
  Fin.cases (SchurSourcePhysical.outputRowEndpointSlotsEquiv τ l b)
    (fun e=>(finProdFinEquiv : Port ≃ Fin 4).trans
      (SchurSourcePhysical.freeRowSlotsEquiv τ l (fun _=>0) b e)) q

/-- This is precisely the FREE-row branch of the strict endpoint chart.
It uses no assertion about any source row of τ. -/
noncomputable def shapeFreeWalkEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (q : Fin (l b+1)) :
    Port ≃ {z : Slot τ l //slotRow τ l z=.inr ⟨b,q⟩} :=
  (shapeFreePhysicalWalkEquiv τ l b q).trans
    (Equiv.subtypeEquiv (geometrySlotEquiv τ l).symm (fun z=>by
      change SchurSourcePhysical.factorRow τ l z.1=.inr ⟨b,q⟩  ↔ 
        SchurSourcePhysical.factorRow τ l (geometrySlotEquiv τ l ((geometrySlotEquiv τ l).symm z)).1=.inr ⟨b,q⟩
      rw [Equiv.apply_symm_apply]))

noncomputable def shapeFreeHeadEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :=
  shapeFreeWalkEquiv τ l b (Fin.last (l b))
noncomputable def shapeFreeHeadSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (w : Port) : Slot τ l := (shapeFreeHeadEquiv τ l b w).val

theorem shapeFreeHeadSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (w : Port) :
    slotRow τ l (shapeFreeHeadSlot τ l b w)=.inr ⟨b,Fin.last (l b)⟩ :=
  (shapeFreeHeadEquiv τ l b w).property

theorem shapeFreeHeadSlot_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :
    Function.Injective (shapeFreeHeadSlot τ l b) := by
  intro u v h
  exact (shapeFreeHeadEquiv τ l b).injective (Subtype.ext h)

theorem shapeFreeHeadSlot_covers (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (z : Slot τ l) (hz : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩) :
    ∃w,shapeFreeHeadSlot τ l b w=z :=
  ⟨(shapeFreeHeadEquiv τ l b).symm ⟨z,hz⟩,
    congrArg Subtype.val ((shapeFreeHeadEquiv τ l b).apply_symm_apply ⟨z,hz⟩)⟩

theorem shapeFreeHeadSlot_boundary (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (u : Fin 2) : shapeFreeHeadSlot τ l b (1,u)=boundarySlot τ l b u := by
  apply (geometrySlotEquiv τ l).injective
  change (geometrySlotEquiv τ l) ((geometrySlotEquiv τ l).symm
    (shapeFreePhysicalWalkEquiv τ l b (Fin.last (l b)) (1,u)).val)=
      (geometrySlotEquiv τ l) ((geometrySlotEquiv τ l).symm (SchurSourcePhysical.sourceBoundarySlot τ l b u))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  by_cases hz : l b=0
  · have hr : Fin.last (l b)=(0 : Fin (l b+1)):=Fin.ext hz
    rw [hr]
    change SchurSourcePhysical.outputRowEndpointSlot τ l b 1 u=SchurSourcePhysical.sourceBoundarySlot τ l b u
    apply actualSlot_ext
    · simp only [SchurSourcePhysical.sourceBoundarySlot,SchurSourcePhysical.outputRowEndpointSlot,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,SchurSourcePhysical.outputNeighborFactor,dite_eq_left hz]
    · rfl
  · let q : Fin (l b):=⟨l b-1,by omega⟩
    have hq : q.val+1=l b:=by dsimp [q];omega
    have hr : Fin.last (l b)=q.succ:=Fin.ext hq.symm
    rw [hr]
    change SchurSourcePhysical.freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv ((1 : Fin 2),u))=
      SchurSourcePhysical.sourceBoundarySlot τ l b u
    apply actualSlot_ext
    · fin_cases u <;> simp [SchurSourcePhysical.sourceBoundarySlot,SchurSourcePhysical.freeRowSlot,
        SchurSourcePhysical.freeRowFactor,finProdFinEquiv,hq]
    · rfl

theorem shapeFreeHeadSlot_zero (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (h0 : l b=0) (u : Fin 2) :
    shapeFreeHeadSlot τ l b (0,u)=outputSlot τ l b u := by
  have hr : Fin.last (l b)=(0 : Fin (l b+1)):=Fin.ext h0
  change (geometrySlotEquiv τ l).symm
    ((shapeFreePhysicalWalkEquiv τ l b (Fin.last (l b)) (0,u)).val)=_
  rw [hr]
  rfl

theorem shapeFreeHeadSlot_succ (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (n : ℕ) (hn : l b=n+1) (u : Fin 2) :
    shapeFreeHeadSlot τ l b (0,u)=
      gramSlot τ l b ⟨n,by omega⟩ u 1 := by
  let q : Fin (l b):=⟨n,by omega⟩
  have hr : Fin.last (l b)=q.succ:=Fin.ext (by dsimp [q];omega)
  change (geometrySlotEquiv τ l).symm
    ((shapeFreePhysicalWalkEquiv τ l b (Fin.last (l b)) (0,u)).val)=_
  rw [hr]
  fin_cases u <;> rfl

def wrappedRootSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (u : Fin 4) :
    Slot (wrappedSources τ) l :=
  ⟨⟨b,sourceFactor (τ b).wrap (l b) (rootColor (τ b) u)⟩,
    ⟨0,by change 0 < sourceDegree (τ b).wrap (rootColor (τ b) u);rw [rootColor_degree];omega⟩⟩

theorem wrappedRootSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (u : Fin 4) :
    slotRow (wrappedSources τ) l (wrappedRootSlot τ l b u)=.inl ⟨b,wrapRoot (τ b)⟩ := rfl

theorem wrappedRootSlot_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :
    Function.Injective (wrappedRootSlot τ l b) := by
  intro u v h
  have hf:=eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
  exact rootColor_injective (τ b) (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hf)))

theorem wrappedRootSlot_covers (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (z : Slot (wrappedSources τ) l)
    (hz : slotRow (wrappedSources τ) l z=.inl ⟨b,wrapRoot (τ b)⟩) :
    ∃u,wrappedRootSlot τ l b u=z := by
  rcases z with ⟨⟨c,f⟩,v⟩
  rcases f with u|((⟨q,e⟩|u)|g)
  · change (Sum.inr _ : Row (wrappedSources τ) l)=.inl _ at hz
    cases hz
  · have hrow : (⟨c,q⟩ : VerticalRootPairGramWick.SourceRows (wrappedSources τ))=⟨b,wrapRoot (τ b)⟩:=Sum.inl.inj hz
    have hc : c=b:=congrArg Sigma.fst hrow
    subst c
    have hq : q=wrapRoot (τ b):=eq_of_heq (Sigma.mk.inj hrow).2
    subst q
    have hv:=v.isLt
    change v.val < (if e.val < 4 then 1 else 0) at hv
    have he : e.val < 4 := by by_contra h;simp only [h,ite_false] at hv;omega
    refine ⟨⟨e.val,he⟩,?_⟩
    apply actualSlot_ext
    · rfl
    · change 0=v.val
      have hh : v.val < 1:=by simpa only [he,ite_true] using hv
      omega
  · change (Sum.inr _ : Row (wrappedSources τ) l)=.inl _ at hz
    cases hz
  · change (Sum.inr _ : Row (wrappedSources τ) l)=.inl _ at hz
    cases hz

noncomputable def wrappedRootEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :
    Fin 4 ≃ {z : Slot (wrappedSources τ) l //slotRow (wrappedSources τ) l z=.inl ⟨b,wrapRoot (τ b)⟩} :=
  Equiv.ofBijective (fun u=>⟨wrappedRootSlot τ l b u,wrappedRootSlot_row τ l b u⟩) (by
    constructor
    · intro u v h;exact wrappedRootSlot_injective τ l b (congrArg Subtype.val h)
    · intro z;obtain ⟨u,hu⟩:=wrappedRootSlot_covers τ l b z.val z.property;exact ⟨u,Subtype.ext hu⟩)
noncomputable def wrappedRootPortEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :=
  (finProdFinEquiv : Port ≃ Fin 4).trans (wrappedRootEquiv τ l b)
def wrappedRootPortSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (w : Port) :=
  wrappedRootSlot τ l b (finProdFinEquiv w)

theorem wrappedRootPortSlot_coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (Y : Data (wrappedSources τ) l d m) (i : Fin K → Fin d) (b : Fin K) (w : Port) :
    coordinate (wrappedSources τ) l Y i (wrappedRootPortSlot τ l b w).1=
      (Terminal.rows (Y b) (wrapRoot (τ b)),Terminal.circles (Y b) (rootColumn (τ b) (finProdFinEquiv w))) := rfl

noncomputable def wrappedReceiverPorts (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) : Equiv.Perm Port := by
  let H:=wrappedRootPortEquiv τ l b
  let f : Port → Port:=fun u=>H.symm ⟨P.val (shapeFreeHeadSlot (wrappedSources τ) l b u),
    hR _ (shapeFreeHeadSlot_row _ _ _ _)⟩
  have hi : Function.Injective f := by
    intro u v he
    have hh:=congrArg (fun w : Port=>(H w).val) he
    simp only [f,Equiv.apply_symm_apply] at hh
    exact shapeFreeHeadSlot_injective _ _ _ (P.val.injective hh)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem wrappedReceiverPorts_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (w : Port) :
    P.val (shapeFreeHeadSlot (wrappedSources τ) l b w)=wrappedRootPortSlot τ l b (wrappedReceiverPorts τ l P b hR w) := by
  exact (congrArg Subtype.val ((wrappedRootPortEquiv τ l b).apply_symm_apply
    ⟨P.val (shapeFreeHeadSlot (wrappedSources τ) l b w),hR _ (shapeFreeHeadSlot_row _ _ _ _)⟩)).symm

theorem wrappedReceiverPorts_boundary (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (u : Fin 2) :
    wrappedReceiverPorts τ l P b hR (1,u)=(0,u) := by
  have he:=X.preserving (shapeFreeHeadSlot (wrappedSources τ) l b (1,u))
  rw [wrappedReceiverPorts_mate τ l P b hR (1,u),wrappedRootPortSlot_coordinate,shapeFreeHeadSlot_boundary,
    boundarySlot_coordinate] at he
  have hc:=(Terminal.circles (X.data b)).injective (congrArg Prod.snd he)
  have hv:=congrArg Fin.val hc
  let w:=wrappedReceiverPorts τ l P b hR (1,u)
  change w.2.val+2*w.1.val=u.val at hv
  have he1:=w.1.isLt;have he2:=w.2.isLt;have hu:=u.isLt
  apply Prod.ext <;> apply Fin.ext <;> change _=_ <;> dsimp only [w] at * <;> omega

theorem wrappedReceiverPorts_incoming_first (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (u : Fin 2) :
    (wrappedReceiverPorts τ l P b hR (0,u)).1=1 := by
  let w:=wrappedReceiverPorts τ l P b hR (0,u)
  have hn : w.1 ≠ 0 := by
    intro h0
    have hh : wrappedReceiverPorts τ l P b hR (0,u)=wrappedReceiverPorts τ l P b hR (1,w.2) := by
      rw [wrappedReceiverPorts_boundary τ l P X b hR]
      exact Prod.ext h0 rfl
    have hp:=(wrappedReceiverPorts τ l P b hR).injective hh
    have hz:=congrArg Prod.fst hp
    norm_num at hz
  apply Fin.ext
  have hw:=w.1.isLt
  have hn0 : w.1.val ≠ 0:=fun h=>hn (Fin.ext h)
  change w.1.val=1
  omega

noncomputable def wrappedIncomingOrientation (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) : Equiv.Perm (Fin 2) := by
  let f : Fin 2 → Fin 2:=fun u=>(wrappedReceiverPorts τ l P b hR (0,u)).2
  have hi : Function.Injective f := by
    intro u v h
    have hh : wrappedReceiverPorts τ l P b hR (0,u)=wrappedReceiverPorts τ l P b hR (0,v) :=
      Prod.ext ((wrappedReceiverPorts_incoming_first τ l P X b hR u).trans
        (wrappedReceiverPorts_incoming_first τ l P X b hR v).symm) h
    exact congrArg Prod.snd ((wrappedReceiverPorts τ l P b hR).injective hh)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem wrappedReceiverPorts_incoming (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (u : Fin 2) :
    wrappedReceiverPorts τ l P b hR (0,u)=(1,wrappedIncomingOrientation τ l P X b hR u) :=
  Prod.ext (wrappedReceiverPorts_incoming_first τ l P X b hR u) rfl

theorem wrapped_receiver_sample_eq (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) :
    Terminal.path (X.data b) (Fin.last (l b))=Terminal.rows (X.data b) (wrapRoot (τ b)) := by
  have he:=X.preserving (shapeFreeHeadSlot (wrappedSources τ) l b (1,0))
  rw [wrappedReceiverPorts_mate τ l P b hR (1,0),wrappedReceiverPorts_boundary τ l P X b hR,
    wrappedRootPortSlot_coordinate,shapeFreeHeadSlot_boundary,boundarySlot_coordinate] at he
  exact (congrArg Prod.fst he).symm

theorem wrapped_receiver_sample_fresh_old (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) :
    Terminal.path (X.data b) (Fin.last (l b))∉Set.range (restrictRows (τ b) (Terminal.rows (X.data b))) := by
  rw [wrapped_receiver_sample_eq τ l P X b hR]
  exact root_sample_not_mem_old (τ b) (Terminal.rows (X.data b))

theorem wrapped_receiver_incoming_coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (u : Fin 2) :
    coordinate (wrappedSources τ) l X.data X.query (shapeFreeHeadSlot (wrappedSources τ) l b (0,u)).1=
      (Terminal.rows (X.data b) (wrapRoot (τ b)),
        Terminal.circles (X.data b) (rootColumn (τ b) (finProdFinEquiv
          ((1 : Fin 2),wrappedIncomingOrientation τ l P X b hR u)))) := by
  have he:=X.preserving (shapeFreeHeadSlot (wrappedSources τ) l b (0,u))
  rw [wrappedReceiverPorts_mate τ l P b hR (0,u),wrappedReceiverPorts_incoming τ l P X b hR,
    wrappedRootPortSlot_coordinate] at he
  exact he.symm

/-- Actual successor and constant specializations of the derived incoming
coordinate law; these supply the cut's literal column premise. -/
theorem wrapped_receiver_last_pair_columns (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)))
    (n : ℕ) (hn : l b=n+1) (u : Fin 2) :
    (if u=0 then (Terminal.pairs (X.data b) ⟨n,by omega⟩).1 else
      (Terminal.pairs (X.data b) ⟨n,by omega⟩).2)=
      Terminal.circles (X.data b) (rootColumn (τ b) (finProdFinEquiv
        ((1 : Fin 2),wrappedIncomingOrientation τ l P X b hR u))) := by
  have he:=congrArg Prod.snd (wrapped_receiver_incoming_coordinate τ l P X b hR u)
  rw [shapeFreeHeadSlot_succ _ _ b n hn u] at he
  fin_cases u <;> exact he

theorem wrapped_receiver_zero_query_columns (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)))
    (h0 : l b=0) (u : Fin 2) :
    (if u=0 then X.query b else X.query (OriginalEstimatesProof.nextIndex b))=
      Terminal.circles (X.data b) (rootColumn (τ b) (finProdFinEquiv
        ((1 : Fin 2),wrappedIncomingOrientation τ l P X b hR u))) := by
  have he:=congrArg Prod.snd (wrapped_receiver_incoming_coordinate τ l P X b hR u)
  rw [shapeFreeHeadSlot_zero _ _ b h0 u] at he
  exact he

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource

end

/-! ## `wrapped_receiver_cut` -/

section

/-! Exact local eight-slot deletion, with the zero-walk branch separate.
The original H1 output colors are retained when a Gram edge is erased.
The actual global pairing is restricted only to the proved mate-closed
complement. No Gaussian family or polynomial-coefficient identity follows
by fiat from these local slot and label charts. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource
open InitialWrapHermite SingletonGeometry
variable {K d m : ℕ}

abbrev LocalSlot (τ : FramedShape) (N : ℕ) := GlobalSlots (Terminal.degree τ N)
abbrev LocalSlotCode (τ : FramedShape) (N : ℕ) :=
  Fin 2 ⊕ (SourceSlot τ ⊕ (Fin 2 ⊕ (Fin N × Fin 4)))

private theorem localSlot_ext {τ : FramedShape} {N : ℕ} (z w : LocalSlot τ N)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩;rcases w with ⟨g,v⟩
  change f=g at hf;subst g
  have h : u=v:=Fin.ext hv
  cases h;rfl

/-- A complete original-color slot chart. Degree0 source colors have
empty slot fibers, but are not identified with another factor color. -/
def localSlotCodeEquiv (τ : FramedShape) (N : ℕ) : LocalSlot τ N ≃ LocalSlotCode τ N where
  toFun
    | ⟨.inl u,_⟩=>.inl u
    | ⟨.inr (.inl (.inl f)),v⟩=>.inr (.inl ⟨f,v⟩)
    | ⟨.inr (.inl (.inr u)),_⟩=>.inr (.inr (.inl u))
    | ⟨.inr (.inr g),_⟩=>.inr (.inr (.inr g))
  invFun
    | .inl u=>⟨.inl u,⟨0,by change 0 < 1;omega⟩⟩
    | .inr (.inl ⟨f,v⟩)=>⟨.inr (.inl (.inl f)),v⟩
    | .inr (.inr (.inl u))=>⟨.inr (.inl (.inr u)),⟨0,by change 0 < 1;omega⟩⟩
    | .inr (.inr (.inr g))=>⟨.inr (.inr g),⟨0,by change 0 < 1;omega⟩⟩
  left_inv z:=by
    rcases z with ⟨u|((f|u)|g),v⟩
    · change (⟨.inl u,⟨0,by change 0 < 1;omega⟩⟩ : LocalSlot τ N)=⟨.inl u,v⟩
      apply localSlot_ext
      · rfl
      · have hv:=v.isLt;change v.val < 1 at hv;change 0=v.val;omega
    · rfl
    · change (⟨.inr (.inl (.inr u)),⟨0,by change 0 < 1;omega⟩⟩ : LocalSlot τ N)=
        ⟨.inr (.inl (.inr u)),v⟩
      apply localSlot_ext
      · rfl
      · have hv:=v.isLt;change v.val < 1 at hv;change 0=v.val;omega
    · change (⟨.inr (.inr g),⟨0,by change 0 < 1;omega⟩⟩ : LocalSlot τ N)=⟨.inr (.inr g),v⟩
      apply localSlot_ext
      · rfl
      · have hv:=v.isLt;change v.val < 1 at hv;change 0=v.val;omega
  right_inv z:=by rcases z with u|(f|(u|g)) <;> rfl

private def pathCutCodeMap (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) :
    (Fin 4 ⊕ Port) ⊕ LocalSlotCode τ n → LocalSlotCode τ.wrap (n+1)
  | .inl (.inl u)=>.inr (.inl (rootSourceSlot τ u))
  | .inl (.inr (e,u))=>if e=0 then
      .inr (.inr (.inr (Fin.last n,⟨u.val+2,by have h:=u.isLt;omega⟩))) else
      .inr (.inr (.inl u))
  | .inr (.inl u)=>.inl u
  | .inr (.inr (.inl z))=>.inr (.inl (oldSourceSlot τ z))
  | .inr (.inr (.inr (.inl u)))=>
      .inr (.inr (.inr (Fin.last n,⟨(ρ.symm u).val,by have h:=(ρ.symm u).isLt;omega⟩)))
  | .inr (.inr (.inr (.inr (e,u))))=>.inr (.inr (.inr (e.castSucc,u)))

private noncomputable def pathCutCodeRead (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) :
    LocalSlotCode τ.wrap (n+1) → (Fin 4 ⊕ Port) ⊕ LocalSlotCode τ n
  | .inl u=>.inr (.inl u)
  | .inr (.inl z)=>match (wrapSourceSlotsEquiv τ).symm z with
      | .inl u=>.inl (.inl u)
      | .inr w=>.inr (.inr (.inl w))
  | .inr (.inr (.inl u))=>.inl (.inr (1,u))
  | .inr (.inr (.inr (e,u)))=>if he : e.val < n then
      .inr (.inr (.inr (.inr (⟨e.val,he⟩,u)))) else
      if hu : u.val < 2 then .inr (.inr (.inr (.inl (ρ ⟨u.val,hu⟩)))) else
        .inl (.inr (0,⟨u.val-2,by have h:=u.isLt;omega⟩))

private theorem pathCutCode_left (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2))
    (z : (Fin 4 ⊕ Port) ⊕ LocalSlotCode τ n) :
    pathCutCodeRead τ n ρ (pathCutCodeMap τ n ρ z)=z := by
  rcases z with (u|⟨e,u⟩)|(u|(z|(u|⟨e,u⟩)))
  · change (match (wrapSourceSlotsEquiv τ).symm (rootSourceSlot τ u) with
      | .inl v=>Sum.inl (Sum.inl v) | .inr v=>Sum.inr (Sum.inr (Sum.inl v)))=_
    rw [←wrapSourceSlotsEquiv_root,Equiv.symm_apply_apply]
  · fin_cases e <;> fin_cases u <;>
      simp [pathCutCodeMap,pathCutCodeRead]
  · rfl
  · change (match (wrapSourceSlotsEquiv τ).symm (oldSourceSlot τ z) with
      | .inl v=>Sum.inl (Sum.inl v) | .inr v=>Sum.inr (Sum.inr (Sum.inl v)))=_
    rw [←wrapSourceSlotsEquiv_old,Equiv.symm_apply_apply]
  · have hu:=(ρ.symm u).isLt
    simp [pathCutCodeMap,pathCutCodeRead,hu,Fin.eta]
  · simp only [pathCutCodeMap,pathCutCodeRead,Fin.val_castSucc,e.isLt,dite_eq_left]

private theorem pathCutCode_right (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2))
    (z : LocalSlotCode τ.wrap (n+1)) : pathCutCodeMap τ n ρ (pathCutCodeRead τ n ρ z)=z := by
  rcases z with u|(z|(u|⟨e,u⟩))
  · rfl
  · obtain ⟨a,ha⟩:=(wrapSourceSlotsEquiv τ).surjective z
    rw [←ha]
    cases a with
    | inl v=>
        change pathCutCodeMap τ n ρ (match (wrapSourceSlotsEquiv τ).symm
          (wrapSourceSlotsEquiv τ (.inl v)) with
            | .inl w=>Sum.inl (Sum.inl w) | .inr w=>Sum.inr (Sum.inr (Sum.inl w)))=_
        rw [Equiv.symm_apply_apply]
        rfl
    | inr v=>
        change pathCutCodeMap τ n ρ (match (wrapSourceSlotsEquiv τ).symm
          (wrapSourceSlotsEquiv τ (.inr v)) with
            | .inl w=>Sum.inl (Sum.inl w) | .inr w=>Sum.inr (Sum.inr (Sum.inl w)))=_
        rw [Equiv.symm_apply_apply]
        rfl
  · rfl
  · by_cases he : e.val < n
    · simp only [pathCutCodeRead,he,dite_eq_left,pathCutCodeMap]
      apply congrArg (fun g : Fin (n+1) × Fin 4=>
        (Sum.inr (Sum.inr (Sum.inr g)) : LocalSlotCode τ.wrap (n+1)))
      exact Prod.ext (Fin.ext rfl) rfl
    · have hel : e=Fin.last n:=Fin.ext (by
        change e.val=n
        have h:=e.isLt
        omega)
      subst e
      by_cases hu : u.val < 2
      · simp only [pathCutCodeRead,Fin.val_last,Nat.lt_irrefl,dite_false,hu,dite_eq_left,pathCutCodeMap,
          Equiv.symm_apply_apply]
      · simp only [pathCutCodeRead,Fin.val_last,Nat.lt_irrefl,dite_false,hu,pathCutCodeMap]
        apply congrArg (fun v : Fin 4=>(Sum.inr (Sum.inr (Sum.inr (Fin.last n,v))) :
          LocalSlotCode τ.wrap (n+1)))
        exact Fin.ext (by have h:=u.isLt;change u.val-2+2=u.val;omega)

/-- The eight removed slots have their ACTUAL old factor colors; the
remaining boundary color u is the last-Gram left color rho.symm(u). -/
noncomputable def wrappedPathSlotEquiv (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) :
    (Fin 4 ⊕ Port) ⊕ LocalSlot τ n ≃ LocalSlot τ.wrap (n+1) :=
  ((Equiv.sumCongr (Equiv.refl _) (localSlotCodeEquiv τ n)).trans
    ⟨pathCutCodeMap τ n ρ,pathCutCodeRead τ n ρ,pathCutCode_left τ n ρ,pathCutCode_right τ n ρ⟩).trans
      (localSlotCodeEquiv τ.wrap (n+1)).symm

theorem wrappedPathSlotEquiv_root (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) (u : Fin 4) :
    (wrappedPathSlotEquiv τ n ρ (.inl (.inl u))).1=sourceFactor τ.wrap (n+1) (rootColor τ u) := rfl

theorem wrappedPathSlotEquiv_output (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (wrappedPathSlotEquiv τ n ρ (.inr ⟨.inl u,⟨0,by change 0 < 1;omega⟩⟩)).1=.inl u := rfl

theorem wrappedPathSlotEquiv_boundary (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (wrappedPathSlotEquiv τ n ρ (.inr ⟨.inr (.inl (.inr u)),⟨0,by change 0 < 1;omega⟩⟩)).1=
      .inr (.inr (Fin.last n,⟨(ρ.symm u).val,by have h:=(ρ.symm u).isLt;omega⟩)) := rfl

theorem wrappedPathSlotEquiv_source (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2))
    (f : SourceColor τ) (v : Fin (sourceDegree τ f)) :
    (wrappedPathSlotEquiv τ n ρ (.inr ⟨sourceFactor τ n f,v⟩)).1=
      sourceFactor τ.wrap (n+1) (oldColor τ f) := rfl

theorem wrappedPathSlotEquiv_gram (τ : FramedShape) (n : ℕ) (ρ : Equiv.Perm (Fin 2))
    (e : Fin n) (u : Fin 4) :
    (wrappedPathSlotEquiv τ n ρ (.inr ⟨.inr (.inr (e,u)),⟨0,by change 0 < 1;omega⟩⟩)).1=
      .inr (.inr (e.castSucc,u)) := rfl

private noncomputable def constantCodeMap (τ : FramedShape) :
    (Fin 4 ⊕ Port) ⊕ SourceSlot τ → LocalSlotCode τ.wrap 0
  | .inl (.inl u)=>.inr (.inl (rootSourceSlot τ u))
  | .inl (.inr (e,u))=>if e=0 then .inl u else .inr (.inr (.inl u))
  | .inr z=>.inr (.inl (oldSourceSlot τ z))
private noncomputable def constantCodeRead (τ : FramedShape) :
    LocalSlotCode τ.wrap 0 → (Fin 4 ⊕ Port) ⊕ SourceSlot τ
  | .inl u=>.inl (.inr (0,u))
  | .inr (.inl z)=>match (wrapSourceSlotsEquiv τ).symm z with
      | .inl u=>.inl (.inl u) | .inr v=>.inr v
  | .inr (.inr (.inl u))=>.inl (.inr (1,u))
  | .inr (.inr (.inr (e,_)))=>Fin.elim0 e

/-- Zero length has source-only remainder. It is not a negative walk,
and its TWO original H1 output factors belong to the removed head. -/
noncomputable def wrappedConstantSlotEquiv (τ : FramedShape) :
    (Fin 4 ⊕ Port) ⊕ SourceSlot τ ≃ LocalSlot τ.wrap 0 :=
  (show (Fin 4 ⊕ Port) ⊕ SourceSlot τ ≃ LocalSlotCode τ.wrap 0 from
    ⟨constantCodeMap τ,constantCodeRead τ,by
      intro z
      rcases z with (u|⟨e,u⟩)|z
      · change (match (wrapSourceSlotsEquiv τ).symm (rootSourceSlot τ u) with
          | .inl v=>Sum.inl (Sum.inl v) | .inr v=>Sum.inr v)=_
        rw [←wrapSourceSlotsEquiv_root,Equiv.symm_apply_apply]
      · fin_cases e <;> rfl
      · change (match (wrapSourceSlotsEquiv τ).symm (oldSourceSlot τ z) with
          | .inl v=>Sum.inl (Sum.inl v) | .inr v=>Sum.inr v)=_
        rw [←wrapSourceSlotsEquiv_old,Equiv.symm_apply_apply],by
      intro z
      rcases z with u|(z|(u|⟨e,u⟩))
      · rfl
      · obtain ⟨a,ha⟩:=(wrapSourceSlotsEquiv τ).surjective z
        rw [←ha]
        cases a with
        | inl v=>
            change constantCodeMap τ (match (wrapSourceSlotsEquiv τ).symm
              (wrapSourceSlotsEquiv τ (.inl v)) with | .inl w=>Sum.inl (Sum.inl w) | .inr w=>Sum.inr w)=_
            rw [Equiv.symm_apply_apply];rfl
        | inr v=>
            change constantCodeMap τ (match (wrapSourceSlotsEquiv τ).symm
              (wrapSourceSlotsEquiv τ (.inr v)) with | .inl w=>Sum.inl (Sum.inl w) | .inr w=>Sum.inr w)=_
            rw [Equiv.symm_apply_apply];rfl
      · rfl
      · exact Fin.elim0 e⟩).trans (localSlotCodeEquiv τ.wrap 0).symm

/-- Literal lower labels. The free path and Gram tuples are truncated;
only the original S/C tails are restricted. No remaining sample or query
is required to be different from the removed sample. -/
def wrappedPathCutData (τ : FramedShape) (n : ℕ) (Y : Terminal.Data τ.wrap (n+1) d m) :
    Terminal.Data τ n d m :=
  ((fun a=>Terminal.path Y a.castSucc),(fun e=>Terminal.pairs Y e.castSucc),
    restrictRows τ (Terminal.rows Y),restrictCircles τ (Terminal.circles Y))

theorem wrappedPathCutData_coordinate (τ : FramedShape) (n : ℕ)
    (Y : Terminal.Data τ.wrap (n+1) d m) (i j : Fin d) (ρ : Equiv.Perm (Fin 2))
    (hcols : ∀u : Fin 2,(if u=0 then (Terminal.pairs Y (Fin.last n)).1 else
      (Terminal.pairs Y (Fin.last n)).2)=
      Terminal.circles Y (rootColumn τ (finProdFinEquiv ((1 : Fin 2),ρ u))))
    (z : LocalSlot τ n) :
    Terminal.coordinate Y i j (wrappedPathSlotEquiv τ n ρ (.inr z)).1=
      Terminal.coordinate (wrappedPathCutData τ n Y) i j z.1 := by
  rcases z with ⟨u|((f|u)|⟨e,u⟩),v⟩
  · rfl
  · rfl
  · have hv : v=(⟨0,by change 0 < 1;omega⟩ :
        Fin (Terminal.degree τ n (.inr (.inl (.inr u))))) := Fin.ext (by
      change v.val=0
      have h:=v.isLt
      change v.val < 1 at h
      omega)
    subst v
    rw [wrappedPathSlotEquiv_boundary]
    have hc:=hcols (ρ.symm u)
    rw [Equiv.apply_symm_apply] at hc
    have hb : rootColumn τ (finProdFinEquiv ((1 : Fin 2),u))=
        (SchurSourcePhysical.sourceBoundaryCircle τ u).succ.succ := by
      apply Fin.ext
      change u.val+2=u.val+1+1
      omega
    rw [hb] at hc
    simp only [Terminal.coordinate,schurSourceCoordinate,Sum.elim_inr,Sum.elim_inl,
      gramTraceCoordinate,VerticalRootPairGramWick.pathLabels,(ρ.symm u).isLt,ite_true]
    change (Terminal.path Y (Fin.last n).castSucc,
        if (ρ.symm u).val=0 ∨ (ρ.symm u).val=2 then
          (Terminal.pairs Y (Fin.last n)).1 else (Terminal.pairs Y (Fin.last n)).2)=
      (Terminal.path Y (Fin.last n).castSucc,
        Terminal.circles Y (SchurSourcePhysical.sourceBoundaryCircle τ u).succ.succ)
    apply Prod.ext
    · rfl
    · have hn : (ρ.symm u).val ≠ 2:=by have hv:=(ρ.symm u).isLt;omega
      simpa only [Fin.ext_iff,Fin.val_zero,hn,or_false] using hc
  · fin_cases u <;> rfl

theorem wrappedConstantSlotEquiv_source (τ : FramedShape) (z : SourceSlot τ) :
    (wrappedConstantSlotEquiv τ (.inr z)).1=sourceFactor τ.wrap 0 (oldColor τ z.1) := rfl

theorem wrappedConstantSlotEquiv_source_coordinate (τ : FramedShape)
    (Y : Terminal.Data τ.wrap 0 d m) (i j : Fin d) (z : SourceSlot τ) :
    Terminal.coordinate Y i j (wrappedConstantSlotEquiv τ (.inr z)).1=
      (restrictRows τ (Terminal.rows Y) z.1.1,restrictCircles τ (Terminal.circles Y) z.1.2) := rfl

def ReceiverErasedSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) :=
  {z : Slot (wrappedSources τ) l //
    slotRow (wrappedSources τ) l z ≠ .inr ⟨b,Fin.last (l b)⟩ ∧
    slotRow (wrappedSources τ) l z ≠ .inl ⟨b,wrapRoot (τ b)⟩}

theorem wrapped_receiver_root_mate_head_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)))
    (z : Slot (wrappedSources τ) l) (hz : slotRow (wrappedSources τ) l z=.inl ⟨b,wrapRoot (τ b)⟩) :
    slotRow (wrappedSources τ) l (P.val z)=.inr ⟨b,Fin.last (l b)⟩ := by
  obtain ⟨v,hv⟩:=wrappedRootSlot_covers τ l b z hz
  let u : Port:=finProdFinEquiv.symm v
  obtain ⟨w,hw⟩:=(wrappedReceiverPorts τ l P b hR).surjective u
  have hm:=wrappedReceiverPorts_mate τ l P b hR w
  rw [hw] at hm
  have hr : wrappedRootPortSlot τ l b u=z := by
    dsimp only [wrappedRootPortSlot,u]
    rw [Equiv.apply_symm_apply]
    exact hv
  rw [hr] at hm
  have he:=congrArg P.val hm
  rw [P.property.1] at he
  rw [←he]
  exact shapeFreeHeadSlot_row _ _ _ _

theorem ReceiverErasedSlot_mate_mem (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)))
    (z : ReceiverErasedSlot τ l b) :
    slotRow (wrappedSources τ) l (P.val z.val) ≠ .inr ⟨b,Fin.last (l b)⟩ ∧
    slotRow (wrappedSources τ) l (P.val z.val) ≠ .inl ⟨b,wrapRoot (τ b)⟩ := by
  constructor
  · intro hh
    have he:=hR (P.val z.val) hh
    rw [P.property.1] at he
    exact z.property.2 he
  · intro hh
    have he:=wrapped_receiver_root_mate_head_row τ l P b hR (P.val z.val) hh
    rw [P.property.1] at he
    exact z.property.1 he

/-- Restriction of the SAME original P to its actual mate-closed
complement. The coloring remains the literal ORIGINAL factor identity. -/
noncomputable def wrappedReceiverErasedPairing (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) :
    Wick.Pairing (fun z : ReceiverErasedSlot τ l b=>z.val.1) := by
  let f : ReceiverErasedSlot τ l b → ReceiverErasedSlot τ l b:=
    fun z=>⟨P.val z.val,ReceiverErasedSlot_mate_mem τ l P b hR z⟩
  have hi : Function.Involutive f:=by intro z;apply Subtype.ext;exact P.property.1 z.val
  exact ⟨hi.toPerm f,hi,fun z h=>P.property.2 z.val h⟩

theorem wrappedReceiverErasedPairing_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (b : Fin K)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b))) (z : ReceiverErasedSlot τ l b) :
    ((wrappedReceiverErasedPairing τ l P b hR).val z).val=P.val z.val := rfl

theorem wrappedReceiverErasedPairing_preserving (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)))
    (z : ReceiverErasedSlot τ l b) :
    coordinate (wrappedSources τ) l X.data X.query
      (((wrappedReceiverErasedPairing τ l P b hR).val z).val).1=
        coordinate (wrappedSources τ) l X.data X.query z.val.1 := X.preserving z.val

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource

end
