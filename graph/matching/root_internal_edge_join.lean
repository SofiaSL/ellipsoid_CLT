import graph.finite.partition.opened_kernel
import graph.finite.incidence
import graph.matching.fiber_uncut_row_label
import graph.finite.quotient.boundary_merge

/-!
# Root internal edge join

This module collects the following parts, each in its own section:

- `partition_join_loss`: Adding actual matching edges loses at most one class per pair
- `root_internal_edge_join`: Actual added edges internal to the chosen root set
-/

/-! ## `partition_join_loss` -/

section

/-! # Adding actual matching edges loses at most one class per pair

The matching is represented by its literal two-endpoint edge quotient.
The genuine incidence-rank inequality bounds its identification loss;
partition marginal monotonicity handles an arbitrary existing quotient.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]
noncomputable local instance partitionEdgeFintype (P : Wick.Pairing (id : X→ X)) :
    Fintype (Edge P):=Fintype.ofFinite _

 omit [Fintype X] [Fintype R] in
 theorem imageSetoid_eq_endpoint_components (P : Wick.Pairing (id : X→ X)) (f : X→ R) :
    imageSetoid P f=componentSetoid (fun e : Edge P=> f (endpoint0 P e))
      (fun e : Edge P=> f (endpoint1 P e)):=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge x=>
      let e:=edgeOf P x
      let s:=componentSetoid (fun e : Edge P=>f (endpoint0 P e)) (fun e : Edge P=>f (endpoint1 P e))
      have he : s.r (f (endpoint0 P e)) (f (endpoint1 P e)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge e)
      rcases (edgeOf_eq_iff_endpoints P x e).mp rfl with hx|hx
      · have ha : f (P.val x)=f (endpoint1 P e):=congrArg (fun z=>f (P.val z)) hx
        have hb : f x=f (endpoint0 P e):=congrArg f hx
        have hh:=congrArg₂ (fun a b=>s.r a b) ha hb
        exact hh.symm ▸ s.symm he
      · have ha : f (P.val x)=f (endpoint0 P e):=
          (congrArg (fun z=>f (P.val z)) hx).trans (congrArg f (P.property.1 (endpoint0 P e)))
        have hb : f x=f (endpoint1 P e):=congrArg f hx
        have hh:=congrArg₂ (fun a b=>s.r a b) ha hb
        exact hh.symm ▸ he
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge e=> exact (imageSetoid P f).symm (Relation.EqvGen.rel _ _ (EdgeStep.edge (endpoint0 P e)))

 omit [Fintype X] in
 theorem matching_edge_card (P : Wick.Pairing (id : X→ X)) : Nat.card (Edge P)=Nat.card X/2:=by
  have h:=Nat.card_congr (endpointsEquiv P)
  simp only [Nat.card_prod,Nat.card_fin] at h
  omega

omit [Fintype R] in
private theorem quotient_bot_card : Nat.card (Quotient (⊥ : Setoid R))=Nat.card R:=by
  let E : Quotient (⊥ : Setoid R)≃ R:=
    {toFun:=Quotient.lift id (by intro a b hab;exact hab),invFun:=Quotient.mk _,
     left_inv:=by intro C;induction C using Quotient.inductionOn with | h r=> rfl,
     right_inv:=by intro r;rfl}
  exact Nat.card_congr E

 theorem quotient_join_matching_loss_le (s : Setoid R)
    (P : Wick.Pairing (id : X→ X)) (f : X→ R) :
    Nat.card (Quotient s)≤ Nat.card (Quotient (s⊔imageSetoid P f))+Nat.card X/2:=by
  have hm:=FinitePartitionLoss.quotient_join_loss_le_of_base_le (⊥ : Setoid R) s
    (imageSetoid P f) bot_le
  rw [bot_sup_eq,quotient_bot_card] at hm
  have hv:=vertices_le_edges_add_components (fun e : Edge P=> f (endpoint0 P e))
    (fun e : Edge P=> f (endpoint1 P e))
  rw [←imageSetoid_eq_endpoint_components,matching_edge_card] at hv
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `root_internal_edge_join` -/

section

/-! # Actual added edges internal to the chosen root set

Adding these genuine matching edges leaves the anchored physical union
unchanged. The induced root kernel is exactly the old induced kernel
joined with their literal root labels. Thus its component loss is bounded
by the actual half-edge count, rather than a chosen component interval.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.RootInternalJoin
open MatchingFiber FiniteIncidence QuotientAnchorLedger
variable {X R : Type*} [Fintype X] [Fintype R]

noncomputable def rootMap (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) (x : X) : B:=⟨f x,hB x⟩
private noncomputable def label (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) (a : R) :
    Option (Quotient (Setoid.comap (Subtype.val : B→ R) r⊔imageSetoid P (rootMap f B hB))):=
  if h : ∃b : B,r.r a b.val then some (Quotient.mk _ (Classical.choose h)) else none

omit [Fintype X] [Fintype R] in
private theorem label_related_root (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) (a : R) (b : B) (hab : r.r a b.val) :
    label r P f B hB a=some (Quotient.mk _ b):=by
  have h : ∃c : B,r.r a c.val:=⟨b,hab⟩
  simp only [label,dite_eq_left h]
  apply congrArg some
  apply Quotient.sound
  exact (le_sup_left : Setoid.comap (Subtype.val : B→ R) r≤ _)
    (r.trans (r.symm (Classical.choose_spec h)) hab)

omit [Fintype X] [Fintype R] in
private theorem label_root (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) (b : B) :
    label r P f B hB b.val=some (Quotient.mk _ b):=
  label_related_root r P f B hB b.val b (r.refl b.val)

omit [Fintype X] [Fintype R] in
private theorem label_old (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) : r≤ Setoid.ker (label r P f B hB):=by
  intro a b hab
  by_cases ha : ∃c : B,r.r a c.val
  · obtain ⟨c,hc⟩:=ha
    exact (label_related_root r P f B hB a c hc).trans
      (label_related_root r P f B hB b c (r.trans (r.symm hab) hc)).symm
  · have hb : ¬∃c : B,r.r b c.val:=by rintro ⟨c,hc⟩;exact ha ⟨c,r.trans hab hc⟩
    have hla : label r P f B hB a=none:=dite_eq_right ha
    have hlb : label r P f B hB b=none:=dite_eq_right hb
    exact hla.trans hlb.symm

omit [Fintype X] [Fintype R] in
private theorem label_added (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) :
    imageSetoid P f≤ Setoid.ker (label r P f B hB):=by
  apply Setoid.eqvGen_le
  intro a b hg
  cases hg with
  | edge x=>
    change label r P f B hB (rootMap f B hB (P.val x)).val=label r P f B hB (rootMap f B hB x).val
    rw [label_root,label_root]
    exact congrArg some (Quotient.sound ((le_sup_right : imageSetoid P (rootMap f B hB)≤ _)
      (Relation.EqvGen.rel _ _ (EdgeStep.edge x))))

 omit [Fintype X] [Fintype R] in
 theorem root_kernel_eq (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) :
    Setoid.comap (Subtype.val : B→ R) (r⊔imageSetoid P f)=
      Setoid.comap (Subtype.val : B→ R) r⊔imageSetoid P (rootMap f B hB):=by
  apply le_antisymm
  · intro a b hab
    have hlabel : r⊔imageSetoid P f≤ Setoid.ker (label r P f B hB):=
      sup_le (label_old r P f B hB) (label_added r P f B hB)
    have he:=hlabel hab
    change label r P f B hB a.val=label r P f B hB b.val at he
    rw [label_root,label_root] at he
    exact Quotient.exact (Option.some.inj he)
  · apply sup_le
    · intro a b h
      exact (le_sup_left : r≤ r⊔imageSetoid P f) h
    · apply Setoid.eqvGen_le
      intro a b h
      cases h with
      | edge x=>
        exact (le_sup_right : imageSetoid P f≤ r⊔imageSetoid P f)
          (Relation.EqvGen.rel _ _ (EdgeStep.edge x))

 omit [Fintype X] in
 theorem anchoredSupport_eq (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) :
    anchoredSupport (r⊔imageSetoid P f) B=anchoredSupport r B:=by
  let H:=anchoredSupport r B
  have hr : r≤ Setoid.ker (fun a : R=> a∈H):=by
    intro a b hab
    apply propext
    constructor
    · intro ha
      obtain ⟨c,hc,hac⟩:=(mem_anchoredSupport_iff r B a).mp ha
      exact (mem_anchoredSupport_iff r B b).mpr ⟨c,hc,r.trans (r.symm hab) hac⟩
    · intro hb
      obtain ⟨c,hc,hbc⟩:=(mem_anchoredSupport_iff r B b).mp hb
      exact (mem_anchoredSupport_iff r B a).mpr ⟨c,hc,r.trans hab hbc⟩
  have ht : imageSetoid P f≤ Setoid.ker (fun a : R=> a∈H):=by
    apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      exact (eq_true ((roots_subset_anchoredSupport r B) (hB (P.val x)))).trans
        (eq_true ((roots_subset_anchoredSupport r B) (hB x))).symm
  have hfull : r⊔imageSetoid P f≤ Setoid.ker (fun a : R=> a∈H):=sup_le hr ht
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,hab⟩:=(mem_anchoredSupport_iff (r⊔imageSetoid P f) B a).mp ha
    exact Eq.mpr (hfull hab) ((roots_subset_anchoredSupport r B) hb)
  · intro ha
    obtain ⟨b,hb,hab⟩:=(mem_anchoredSupport_iff r B a).mp ha
    exact (mem_anchoredSupport_iff (r⊔imageSetoid P f) B a).mpr ⟨b,hb,(le_sup_left : r≤ _) hab⟩

 omit [Fintype R] in
 theorem root_component_loss_le (r : Setoid R) (P : Wick.Pairing (id : X→ X))
    (f : X→ R) (B : Finset R) (hB : ∀x,f x∈B) :
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) r))≤
      Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (r⊔imageSetoid P f)))+Nat.card X/2:=by
  rw [root_kernel_eq]
  exact quotient_join_matching_loss_le (Setoid.comap (Subtype.val : B→ R) r) P (rootMap f B hB)

end EllipsoidFitting.Graph.MatchingEdges.RootInternalJoin

end
