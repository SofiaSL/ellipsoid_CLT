import graph.offdiag.schur.collision.wrapped_receiver
import graph.vertical.root.pair.source.geometry

/-!
# Wrapped normal receiver

This module collects the following parts, each in its own section:

- `geometry_angular_matching`: The angular involution on the ACTUAL original-colored H1 trace slots. Source rows use their proved parent/descendant incidence.  Free rows use the literal shape-free endpoint chart, including the cycl
- `wrapped_normal_receiver`: Normal source entry for the actual wrapped terminal head.  The source geometry is the constructed zero-stem cactus geometry, while P and its complete numerical palette retain their original H1 colors.
-/

/-! ## `geometry_angular_matching` -/

section

/-! The angular involution on the ACTUAL original-colored H1 trace slots.
Source rows use their proved parent/descendant incidence.  Free rows use
the literal shape-free endpoint chart, including the cyclic output H1s.
No wrapped source is asserted to be a proper horizontal concatenation. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.GeometryAngular
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape MatchingEdges
open VerticalRootPairGramWick WrappedSource
variable {K d m : ℕ}

private def endpointSplit : Port ≃ Fin 2 ⊕ Fin 2 where
  toFun w:=if w.1=0 then .inl w.2 else .inr w.2
  invFun w:=match w with | .inl u=>(0,u) | .inr u=>(1,u)
  left_inv w:=by rcases w with ⟨e,u⟩;fin_cases e <;> rfl
  right_inv w:=by cases w <;> rfl

/-- This chart enumerates actual parent and descendant source slots,
then returns to the unchanged original H1 factor colors. -/
noncomputable def sourceSlotsEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (q : Fin (τ b).squares) :
    Port ≃ {z : Slot τ l //slotRow τ l z=.inl ⟨b,q⟩} :=
  (((endpointSplit.trans (Equiv.sumCongr
    (SourceGeometry.parentSlotsEquiv (G b) q)
    (SourceGeometry.descendantSlotsEquiv (G b) q))).trans
      (Equiv.sumCompl (fun u : (τ b).toShape.RowSlot q=>
        (τ b).toShape.ExteriorVertex q (Sum.inr u.1)))).trans
        (SchurSourcePhysical.sourceRowSlotsEquiv τ l (fun _=>0) b q)).trans
    (Equiv.subtypeEquiv (geometrySlotEquiv τ l).symm (fun z=>by
      change SchurSourcePhysical.factorRow τ l z.1=.inl ⟨b,q⟩  ↔ 
        SchurSourcePhysical.factorRow τ l
          (geometrySlotEquiv τ l ((geometrySlotEquiv τ l).symm z)).1=.inl ⟨b,q⟩
      rw [Equiv.apply_symm_apply]))

theorem sourceSlotsEquiv_parent (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (q : Fin (τ b).squares) (u : Fin 2) :
    (sourceSlotsEquiv τ l G b q (0,u)).val=(geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q
        (SourceGeometry.parentSlotsEquiv (G b) q u).val) := rfl

theorem sourceSlotsEquiv_descendant (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (q : Fin (τ b).squares) (u : Fin 2) :
    (sourceSlotsEquiv τ l G b q (1,u)).val=(geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q
        (SourceGeometry.descendantSlotsEquiv (G b) q u).val) := rfl

noncomputable def rowSlotsEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : Row τ l) :
    Port ≃ {z : Slot τ l //slotRow τ l z=r} :=
  match r with
  | .inl ⟨b,q⟩=>sourceSlotsEquiv τ l G b q
  | .inr ⟨b,q⟩=>shapeFreeWalkEquiv τ l b q

abbrev AngularPort (τ : Fin K → FramedShape) (l : Fin K → ℕ) := Σ_r : Row τ l,Port

noncomputable def globalSlotsEquiv (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) : AngularPort τ l ≃ Slot τ l :=
  (Equiv.sigmaCongrRight (rowSlotsEquiv τ l G)).trans
    (Equiv.sigmaFiberEquiv (slotRow τ l))

theorem globalSlotsEquiv_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : Row τ l) (w : Port) :
    slotRow τ l (globalSlotsEquiv τ l G ⟨r,w⟩)=r :=
  (rowSlotsEquiv τ l G r w).property

private def flip (τ : Fin K → FramedShape) (l : Fin K → ℕ) : AngularPort τ l → AngularPort τ l :=
  fun w=>⟨w.1,w.2.1,w.2.2.rev⟩
private theorem flip_involutive (τ : Fin K → FramedShape) (l : Fin K → ℕ) :
    Function.Involutive (flip τ l) := by
  rintro ⟨r,e,u⟩
  fin_cases u <;> rfl
private theorem rev_ne (u : Fin 2) : u.rev ≠ u := by fin_cases u <;> decide

noncomputable def mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : Slot τ l) : Slot τ l :=
  globalSlotsEquiv τ l G (flip τ l ((globalSlotsEquiv τ l G).symm z))

theorem mate_involutive (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Function.Involutive (mate τ l G) := by
  intro z
  simp only [mate,Equiv.symm_apply_apply]
  rw [flip_involutive τ l]
  exact (globalSlotsEquiv τ l G).apply_symm_apply z

theorem mate_ne (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : Slot τ l) : mate τ l G z ≠ z := by
  intro h
  have he:=congrArg (globalSlotsEquiv τ l G).symm h
  simp only [mate,Equiv.symm_apply_apply] at he
  exact rev_ne _ (congrArg (fun w : AngularPort τ l=>w.2.2) he)

/-- The involution is on H1 trace slots themselves; no numerical Wick
pairing is transported from the distinct H2-root model. -/
noncomputable def matching (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Wick.Pairing (id : Slot τ l → _) :=
  ⟨(mate_involutive τ l G).toPerm (mate τ l G),⟨mate_involutive τ l G,mate_ne τ l G⟩⟩

theorem matching_chart (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : Row τ l) (e u : Fin 2) :
    (matching τ l G).val (globalSlotsEquiv τ l G ⟨r,e,u⟩)=
      globalSlotsEquiv τ l G ⟨r,e,u.rev⟩ := by
  change mate τ l G (globalSlotsEquiv τ l G ⟨r,e,u⟩)=_
  simp only [mate,Equiv.symm_apply_apply,flip]

theorem matching_row (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : Slot τ l) :
    slotRow τ l ((matching τ l G).val z)=slotRow τ l z := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ l G).surjective z
  rw [matching_chart,globalSlotsEquiv_row,globalSlotsEquiv_row]

/-- Walk endpoint laws do not depend on any source geometry proof. -/
theorem matching_walk (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (q : Fin (l b+1)) (e u : Fin 2) :
    (matching τ l G).val (shapeFreeWalkEquiv τ l b q (e,u)).val=
      (shapeFreeWalkEquiv τ l b q (e,u.rev)).val :=
  matching_chart τ l G (.inr ⟨b,q⟩) e u

theorem matching_head (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (e u : Fin 2) :
    (matching τ l G).val (shapeFreeHeadSlot τ l b (e,u))=
      shapeFreeHeadSlot τ l b (e,u.rev) :=
  matching_walk τ l G b (Fin.last (l b)) e u

/-- C injectivity and original-color exclusion prevent a source slot
from returning to its own source row, for the SAME numerical palette. -/
theorem numeric_source_mate_row_ne (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
    slotRow τ l (P.val ((geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q u))) ≠ .inl ⟨b,q⟩ := by
  let z : Slot τ l:=⟨⟨b,.inr (.inl (.inl (q,u.1)))⟩,u.2⟩
  change slotRow τ l (P.val z) ≠ .inl ⟨b,q⟩
  intro hr
  have hc:=congrArg Prod.snd (X.preserving z)
  have hcolor:=P.property.2 z
  rcases hm : P.val z with ⟨⟨b',f⟩,v⟩
  rw [hm] at hr hc hcolor
  cases f with
  | inl w=>cases hr
  | inr f=>cases f with
    | inr g=>cases hr
    | inl f=>cases f with
      | inr w=>cases hr
      | inl f=>
          rcases f with ⟨q',c'⟩
          change (Sum.inl (⟨b',q'⟩ : SourceRows τ) : Row τ l)=.inl ⟨b,q⟩ at hr
          have he:=Sum.inl.inj hr
          have hb : b'=b:=congrArg Sigma.fst he
          subst b'
          have hq : q'=q:=Fin.ext (congrArg (fun r : SourceRows τ=>r.2.val) he)
          subst q'
          have hec : c'=u.1:=(Terminal.circles (X.data b)).injective hc
          subst c'
          exact hcolor rfl

private theorem nonoutput_coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (y : Data τ l d m) (i : Fin K → Fin d)
    (z : GlobalSlots (SchurSourcePhysical.sectorDegree τ l (fun _=>0)))
    (hn : ∀b,z.1 ≠ .inr b) :
    coordinate τ l y i ((geometrySlotEquiv τ l).symm z).1=
      VerticalDiagonalMixedRootWick.coordinate
        (schurSourceProductCoordinate τ l (fun c=>Terminal.rows (y c))
          (fun c=>Terminal.circles (y c)) (fun c=>Terminal.path (y c))
          (fun c=>Terminal.pairs (y c)))
        (fun c=>Terminal.path (y c) 0) (fun c=>(0,i c)) z.1 := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>rcases f with ⟨b,f⟩;rfl
  | inr b=>exact False.elim (hn b rfl)

/-- Every literal endpoint has two different numerical columns.  The
output branch uses the two ACTUAL cyclic queries, not a single H2 label. -/
theorem numeric_walk_endpoint_injective (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (q : Fin (l b+1)) (e : Fin 2) :
    Function.Injective (fun u : Fin 2=>
      (coordinate τ l X.data X.query (shapeFreeWalkEquiv τ l b q (e,u)).val.1).2) := by
  intro u v h
  induction q using Fin.cases with
  | zero=>
      change (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
        (SchurSourcePhysical.outputRowEndpointSlot τ l b e u)).1).2=
        (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.outputRowEndpointSlot τ l b e v)).1).2 at h
      fin_cases e
      · fin_cases u <;> fin_cases v
        · rfl
        · exact False.elim (X.output_distinct b h)
        · exact False.elim (X.output_distinct b h.symm)
        · rfl
      · have he (w : Fin 2) :
            (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
              (SchurSourcePhysical.outputRowEndpointSlot τ l b 1 w)).1).2=
            (VerticalDiagonalMixedRootWick.coordinate
              (schurSourceProductCoordinate τ l (fun c=>Terminal.rows (X.data c))
                (fun c=>Terminal.circles (X.data c)) (fun c=>Terminal.path (X.data c))
                (fun c=>Terminal.pairs (X.data c)))
              (fun c=>Terminal.path (X.data c) 0) (fun c=>(0,X.query c))
              (SchurSourcePhysical.outputNeighborFactor τ l b w)).2 := by
          exact congrArg Prod.snd (nonoutput_coordinate τ l X.data X.query
            (SchurSourcePhysical.outputRowEndpointSlot τ l b 1 w) (by
              intro c
              unfold SchurSourcePhysical.outputRowEndpointSlot
              simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false]
              unfold SchurSourcePhysical.outputNeighborFactor
              split_ifs <;> intro h <;> cases h))
        have hh:=(he u).symm.trans (h.trans (he v))
        exact SchurSourcePhysical.outputNeighborFactor_coordinate_injective τ l
          (fun c=>Terminal.rows (X.data c)) (fun c=>Terminal.circles (X.data c))
          (fun c=>Terminal.path (X.data c)) (fun c=>Terminal.pairs (X.data c))
          (fun c=>(0,X.query c)) X.gram_distinct b hh
  | succ q=>
      have he (w : Fin 2) :
          (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
            (SchurSourcePhysical.freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,w)))).1).2=
          (VerticalDiagonalMixedRootWick.coordinate
            (schurSourceProductCoordinate τ l (fun c=>Terminal.rows (X.data c))
              (fun c=>Terminal.circles (X.data c)) (fun c=>Terminal.path (X.data c))
              (fun c=>Terminal.pairs (X.data c)))
            (fun c=>Terminal.path (X.data c) 0) (fun c=>(0,X.query c))
            (SchurSourcePhysical.freeRowFactor τ l b q (finProdFinEquiv (e,w)))).2 := by
        exact congrArg Prod.snd (nonoutput_coordinate τ l X.data X.query
          (SchurSourcePhysical.freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,w))) (by
            intro c
            change SchurSourcePhysical.freeRowFactor τ l b q (finProdFinEquiv (e,w)) ≠ .inr c
            unfold SchurSourcePhysical.freeRowFactor
            split_ifs <;> intro h <;> cases h))
      change (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
        (SchurSourcePhysical.freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,u)))).1).2=
        (coordinate τ l X.data X.query ((geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,v)))).1).2 at h
      rw [he u,he v] at h
      exact SchurSourcePhysical.freeRowEndpointFactor_coordinate_injective τ l
        (fun c=>Terminal.rows (X.data c)) (fun c=>Terminal.circles (X.data c))
        (fun c=>Terminal.path (X.data c)) (fun c=>Terminal.pairs (X.data c))
        X.query X.gram_distinct b q e h

/-- No-common-angular-mate is derived on the SAME complete numerical
palette. SourceGeometry only constructs T; it supplies no numeric gate. -/
theorem no_common_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (z : Slot τ l) :
    P.val z ≠ (matching τ l G).val z := by
  intro he
  cases hr : slotRow τ l z with
  | inl r=>
      rcases r with ⟨b,q⟩
      obtain ⟨u,hu⟩:=SchurSourcePhysical.sourceRawSlot_covers τ l (fun _=>0) b q
        ⟨geometrySlotEquiv τ l z,hr⟩
      have hz : (geometrySlotEquiv τ l).symm
          (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q u)=z :=
        (congrArg (geometrySlotEquiv τ l).symm hu).trans
          ((geometrySlotEquiv τ l).symm_apply_apply z)
      have hn:=numeric_source_mate_row_ne τ l P X b q u
      rw [hz,he,matching_row,hr] at hn
      exact hn rfl
  | inr r=>
      rcases r with ⟨b,q⟩
      let E:=shapeFreeWalkEquiv τ l b q
      let w:=E.symm ⟨z,hr⟩
      have hz : (E w).val=z:=congrArg Subtype.val (E.apply_symm_apply ⟨z,hr⟩)
      have hc:=congrArg Prod.snd (X.preserving z)
      have hT : (matching τ l G).val z=(E (w.1,w.2.rev)).val := by
        rw [←hz]
        exact matching_walk τ l G b q w.1 w.2
      rw [he,hT,←hz] at hc
      have hu : w.2.rev=w.2:=numeric_walk_endpoint_injective τ l P X b q w.1 hc
      exact rev_ne _ hu

/-- The zero-stem cactus geometry is constructed from the original
proper source. It is not a ProperHorizontalShape assertion on its wrap. -/
noncomputable def wrappedGeometry (τ : Fin K → FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) : SourceGeometry ((wrappedSources τ) b) :=
  stemSourceGeometry (hshape b) 0

noncomputable def wrappedMatching (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Wick.Pairing (id : Slot (wrappedSources τ) l → _) :=
  matching (wrappedSources τ) l (wrappedGeometry τ hshape)

theorem wrappedMatching_head (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (e u : Fin 2) :
    (wrappedMatching τ l hshape).val (shapeFreeHeadSlot (wrappedSources τ) l b (e,u))=
      shapeFreeHeadSlot (wrappedSources τ) l b (e,u.rev) :=
  matching_head (wrappedSources τ) l (wrappedGeometry τ hshape) b e u

theorem wrapped_no_common_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing (wrappedSources τ) l)
    (X : SameRawLabels (wrappedSources τ) l P d m) (z : Slot (wrappedSources τ) l) :
    P.val z ≠ (wrappedMatching τ l hshape).val z :=
  no_common_mate (wrappedSources τ) l (wrappedGeometry τ hshape) P X z

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.GeometryAngular

end

/-! ## `wrapped_normal_receiver` -/

section

/-! Normal source entry for the actual wrapped terminal head.  The
source geometry is the constructed zero-stem cactus geometry, while P
and its complete numerical palette retain their original H1 colors.
The R2 and marked-survivor hypotheses are actual same-P predicates;
no whole-family cancellation or unrestricted lower-palette identity is
asserted by this local identification. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.GeometryAngular
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges WrappedSource
open VerticalRootPairGramWick
variable {K d m : ℕ}

private theorem two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide
private theorem two_pairs_cover (e f : Fin 2) (hef : e ≠ f) (g : Fin 2) : g=e ∨ g=f := by
  fin_cases e <;> fin_cases f <;> fin_cases g <;> simp_all

/-- The actual angular flip on the head suffices: one normal internal
mate closes both pairs and their inverse mates, hence the whole Some b. -/
theorem normal_internal_head_mate_forces_isolated
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (matching τ l G).val z)
    (b : Fin K) (e u f v : Fin 2)
    (hn : shapeFreeHeadSlot τ l b (e,u)∉largePairSlots (rawMatching τ l P) (matching τ l G))
    (hm : P.val (shapeFreeHeadSlot τ l b (e,u))=shapeFreeHeadSlot τ l b (f,v)) :
    Wick.CopyIsolated (headMark τ l) P (some b) := by
  have hef : e ≠ f := by
    intro he
    subst f
    rcases two_eq_or_rev v u with hv|hv
    · subst v
      exact (rawMatching τ l P).property.2 _ hm
    · subst v
      exact hPT _ (hm.trans (matching_head τ l G b e u).symm)
  have hc:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (matching τ l G) hPT (shapeFreeHeadSlot τ l b (e,u)) hn
  change P.val ((matching τ l G).val (shapeFreeHeadSlot τ l b (e,u)))=
    (matching τ l G).val (P.val (shapeFreeHeadSlot τ l b (e,u))) at hc
  rw [matching_head,hm,matching_head] at hc
  have hmback : P.val (shapeFreeHeadSlot τ l b (f,v))=shapeFreeHeadSlot τ l b (e,u) := by
    have hi:=congrArg P.val hm
    rw [P.property.1] at hi
    exact hi.symm
  have hcback : P.val (shapeFreeHeadSlot τ l b (f,v.rev))=shapeFreeHeadSlot τ l b (e,u.rev) := by
    have hi:=congrArg P.val hc
    rw [P.property.1] at hi
    exact hi.symm
  intro z hz
  obtain ⟨⟨g,w⟩,rfl⟩:=shapeFreeHeadSlot_covers τ l b z ((headMark_some_iff τ l z b).mp hz)
  have hh : ∃t : Port,P.val (shapeFreeHeadSlot τ l b (g,w))=shapeFreeHeadSlot τ l b t := by
    rcases two_pairs_cover e f hef g with hg|hg
    · subst g
      rcases two_eq_or_rev w u with hw|hw
      · subst w;exact ⟨(f,v),hm⟩
      · subst w;exact ⟨(f,v.rev),hc⟩
    · subst g
      rcases two_eq_or_rev w v with hw|hw
      · subst w;exact ⟨(e,u),hmback⟩
      · subst w;exact ⟨(e,u.rev),hcback⟩
  obtain ⟨t,ht⟩:=hh
  rw [ht]
  exact (headMark_some_iff τ l _ b).mpr (shapeFreeHeadSlot_row τ l b t)

/-- ONE actual nonlarge entered port forces all four head mates outside
that head.  They may still be in the same original copy. -/
theorem normal_surviving_head_all_mates_ne_terminal_row
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (matching τ l G).val z)
    (b : Fin K) (e u : Fin 2)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : shapeFreeHeadSlot τ l b (e,u)∉largePairSlots (rawMatching τ l P) (matching τ l G)) :
    ∀w : Port,slotRow τ l (P.val (shapeFreeHeadSlot τ l b w)) ≠ .inr ⟨b,Fin.last (l b)⟩ := by
  have hfirst : slotRow τ l (P.val (shapeFreeHeadSlot τ l b (e,u))) ≠ .inr ⟨b,Fin.last (l b)⟩ := by
    intro hr
    obtain ⟨⟨f,v⟩,hf⟩:=shapeFreeHeadSlot_covers τ l b (P.val (shapeFreeHeadSlot τ l b (e,u))) hr
    exact hsurv (normal_internal_head_mate_forces_isolated τ l G P hPT b e u f v hn hf.symm)
  have hc:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (matching τ l G) hPT (shapeFreeHeadSlot τ l b (e,u)) hn
  change P.val ((matching τ l G).val (shapeFreeHeadSlot τ l b (e,u)))=
    (matching τ l G).val (P.val (shapeFreeHeadSlot τ l b (e,u))) at hc
  rw [matching_head] at hc
  have hpair (v : Fin 2) :
      slotRow τ l (P.val (shapeFreeHeadSlot τ l b (e,v))) ≠ .inr ⟨b,Fin.last (l b)⟩ := by
    rcases two_eq_or_rev v u with hv|hv
    · subst v;exact hfirst
    · subst v
      rw [hc,matching_row]
      exact hfirst
  rintro ⟨g,w⟩
  by_cases hg : g=e
  · subst g;exact hpair w
  · intro hr
    obtain ⟨⟨f,v⟩,hf⟩:=shapeFreeHeadSlot_covers τ l b (P.val (shapeFreeHeadSlot τ l b (g,w))) hr
    have hp : P.val (shapeFreeHeadSlot τ l b (g,w))=shapeFreeHeadSlot τ l b (f,v):=hf.symm
    by_cases hfe : f=e
    · subst f
      have hb:=congrArg P.val hp
      rw [P.property.1] at hb
      exact hpair v ((congrArg (slotRow τ l) hb).symm.trans (shapeFreeHeadSlot_row τ l b (g,w)))
    · have hfg : f=g:=(two_pairs_cover e g (Ne.symm hg) f).resolve_left hfe
      subst f
      rcases two_eq_or_rev v w with hv|hv
      · subst v
        exact (rawMatching τ l P).property.2 _ hp
      · subst v
        exact hPT _ (hp.trans (matching_head τ l G b g w).symm)

/-- The numeric witness supplies no-common; the actual row quotient R2
then makes the one entered source row the receiver of the whole head. -/
theorem normal_source_row_receiver_of_entry
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (q : Fin (τ b).squares)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : shapeFreeHeadSlot τ l b (e,u)∉largePairSlots (rawMatching τ l P) (matching τ l G))
    (hentry : slotRow τ l (P.val (shapeFreeHeadSlot τ l b (e,u)))=.inl ⟨b,q⟩)
    (hrow : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    FullSourceRowReceiver τ l P b q := by
  let R:=rowSetoid τ l P
  let V:={r : Row τ l //Quotient.mk R r=Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩)}
  let v0 : V:=⟨.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  have hsource : Quotient.mk R (.inl ⟨b,q⟩)=Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩) := by
    have hh:=Quotient.sound (rowSetoid_mate τ l P (shapeFreeHeadSlot τ l b (e,u)))
    rw [hentry,shapeFreeHeadSlot_row] at hh
    exact hh
  let v1 : V:=⟨.inl ⟨b,q⟩,hsource⟩
  have hv1 : v1 ≠ v0:=by intro h;cases congrArg Subtype.val h
  obtain ⟨v,hv,hu⟩:=(Nat.card_eq_two_iff' v0).mp hrow
  intro z hz
  obtain ⟨w,rfl⟩:=shapeFreeHeadSlot_covers τ l b z hz
  have hw : Quotient.mk R (slotRow τ l (P.val (shapeFreeHeadSlot τ l b w)))=
      Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩) := by
    have hh:=Quotient.sound (rowSetoid_mate τ l P (shapeFreeHeadSlot τ l b w))
    rw [shapeFreeHeadSlot_row] at hh
    exact hh
  let v2 : V:=⟨slotRow τ l (P.val (shapeFreeHeadSlot τ l b w)),hw⟩
  have hv2 : v2 ≠ v0:=fun h=>normal_surviving_head_all_mates_ne_terminal_row τ l G P
    (no_common_mate τ l G P X) b e u hsurv hn w (congrArg Subtype.val h)
  exact congrArg Subtype.val ((hu v2 hv2).trans (hu v1 hv1).symm)

/-- Actual wrapped normal source entry identifies the literal new root.
No ProperHorizontalShape premise is asserted on the wrapped source. -/
theorem normal_wrapped_source_entry_forces_full_root_receiver
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (e u : Fin 2) (q : Fin (τ b).wrap.squares)
    (hsurv : ¬Wick.CopyIsolated (headMark (wrappedSources τ) l) P (some b))
    (hn : shapeFreeHeadSlot (wrappedSources τ) l b (e,u)∉largePairSlots
      (rawMatching (wrappedSources τ) l P) (wrappedMatching τ l hshape))
    (hentry : slotRow (wrappedSources τ) l (P.val (shapeFreeHeadSlot (wrappedSources τ) l b (e,u)))=
      .inl ⟨b,q⟩)
    (hrow : Nat.card {r : Row (wrappedSources τ) l //Quotient.mk (rowSetoid (wrappedSources τ) l P) r=
      Quotient.mk (rowSetoid (wrappedSources τ) l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    q=wrapRoot (τ b) ∧ FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)) := by
  have hR:=normal_source_row_receiver_of_entry (wrappedSources τ) l
    (wrappedGeometry τ hshape) P X b e u q hsurv hn hentry hrow
  exact ⟨full_source_row_receiver_eq_wrapRoot τ l P X b q hR,
    full_source_row_receiver_wrapRoot τ l P X b q hR⟩

/-- The genuine receiver now yields its COMPUTED incoming permutation,
both literal mate laws, and only the actual old-source sample freshness.
The two elements of Perm(Fin2) are retained; neither orientation is erased. -/
theorem normal_wrapped_receiver_oriented_mates
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (e u : Fin 2) (q : Fin (τ b).wrap.squares)
    (hsurv : ¬Wick.CopyIsolated (headMark (wrappedSources τ) l) P (some b))
    (hn : shapeFreeHeadSlot (wrappedSources τ) l b (e,u)∉largePairSlots
      (rawMatching (wrappedSources τ) l P) (wrappedMatching τ l hshape))
    (hentry : slotRow (wrappedSources τ) l (P.val (shapeFreeHeadSlot (wrappedSources τ) l b (e,u)))=
      .inl ⟨b,q⟩)
    (hrow : Nat.card {r : Row (wrappedSources τ) l //Quotient.mk (rowSetoid (wrappedSources τ) l P) r=
      Quotient.mk (rowSetoid (wrappedSources τ) l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    ∃hR : FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)),
      (∀v : Fin 2,P.val (shapeFreeHeadSlot (wrappedSources τ) l b (1,v))=
        wrappedRootPortSlot τ l b (0,v)) ∧
      (∀v : Fin 2,P.val (shapeFreeHeadSlot (wrappedSources τ) l b (0,v))=
        wrappedRootPortSlot τ l b (1,wrappedIncomingOrientation τ l P X b hR v)) ∧
      Terminal.path (X.data b) (Fin.last (l b))=Terminal.rows (X.data b) (wrapRoot (τ b)) ∧
      Terminal.path (X.data b) (Fin.last (l b))∉Set.range (restrictRows (τ b) (Terminal.rows (X.data b))) := by
  have hR:=(normal_wrapped_source_entry_forces_full_root_receiver
    τ l hshape P X b e u q hsurv hn hentry hrow).2
  refine ⟨hR,?_,?_,wrapped_receiver_sample_eq τ l P X b hR,wrapped_receiver_sample_fresh_old τ l P X b hR⟩
  · intro v
    rw [wrappedReceiverPorts_mate τ l P b hR,wrappedReceiverPorts_boundary τ l P X b hR]
  · intro v
    rw [wrappedReceiverPorts_mate τ l P b hR,wrappedReceiverPorts_incoming τ l P X b hR]

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.GeometryAngular

end
