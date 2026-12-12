import graph.vertical.root.pair.fixed.source_walk_domain
import graph.vertical.stem.original_source_columns
import graph.wick.slot_color_relation_equiv
import graph.vertical.root.pair.source.geometry
import graph.vertical.root.pair.free.flags_pattern
import graph.multi.walk.clean.edge_cast_algebra
import graph.vertical.root.pair.polynomial_trace_moment

/-!
# Source

This module collects the following parts, each in its own section:

- `source_walk_slots`: Compact, fixed retained colors and literal actual slots. FactorMap is an embedding, not a factor equivalence. Original omitted colors have degree zero and no Wick slots.
- `source_slot_coverage`: Every positive original factor and every original Gaussian slot is covered by the fixed-source/two-walk chart. Omitted auxiliary colors have degree zero. No independent source-walk labels are introduc
- `source_raw_equiv`: The fixed retained-source chart is a bijection on actual Gaussian slots. Cardinality uses the genuine original horizontal source and its proved stem incidence geometry. Empty auxiliary factor colors d
- `source_row_transport`: Literal physical-row and numerical-coordinate transport for the compact two-walk chart. Numerical data are pulled back from the SAME actual source injections; no independent source-walk labels are add
- `source_free_flags`: Exact original free-singleton flags versus the intrinsic full-row nonsingleton domain. Source and terminal exclusions come from genuine original admissible mates; no protected row is declared free and
- `source_hermite_product`: Exact finite products on the compact chart, including the omitted zero-degree colors. All coordinates are the SAME pulled-back numerical labels. This is a pointwise polynomial identity, not an indepen
- `source_signed_reindex`: Exact signed Gaussian and finite numerical reindexing through the compact source/two-walk chart. The numerical domain is the ORIGINAL coupled source injections, anchors, trace joins and proper Gram po
-/

/-! ## `source_walk_slots` -/

section

/-! Compact, fixed retained colors and literal actual slots.
FactorMap is an embedding, not a factor equivalence. Original omitted
colors have degree zero and no Wick slots. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit
variable {B : Type}

def hookDepth (r : ℕ) (u : Fin 4) : Fin (r+1):=
  if u.val<2 then 0 else Fin.last r

def internalDepth (r : ℕ) (e : Fin r) (u : Fin 4) : Fin (r+1):=
  ⟨e.val+u.val/2,by have he:=e.isLt;have hu:=u.isLt;omega⟩
def internalPort (u : Fin 4) : Fin 4:=⟨(u.val+2)%4,Nat.mod_lt _ (by omega)⟩

def factorMap (σ : B→ FramedShape) (r l : B→ℕ) :
    Factor σ r l→ ProductFactor (stemFamily σ r) l
  | .inl ⟨b,.inl (q,c)⟩=>⟨b,.inl (.inl
      (stemOriginalSourceRow (σ b) (r b) q,stemOriginalSourceColumn (σ b) (r b) c))⟩
  | .inl ⟨b,.inr (.inl u)⟩=>⟨b,.inl (.inr u)⟩
  | .inl ⟨b,.inr (.inr u)⟩=>⟨b,.inl (.inl
      (stemBackboneRow (σ b) (r b) (hookDepth (r b) u),
       backboneColumn (σ b) (r b) (hookDepth (r b) u) u))⟩
  | .inr ⟨.inl b,(e,u)⟩=>⟨b,.inr (e,u)⟩
  | .inr ⟨.inr b,(e,u)⟩=>⟨b,.inl (.inl
      (stemBackboneRow (σ b) (r b) (internalDepth (r b) e u),
       backboneColumn (σ b) (r b) (internalDepth (r b) e u) (internalPort u)))⟩

theorem factorMap_degree (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (f : Factor σ r l) :
    productDegree (stemFamily σ r) κ l (factorMap σ r l f)=
      MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f := by
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>
      rcases f with ⟨q,c⟩
      exact stemOriginalSource_edge (σ b) (r b) q c
    | inr f=>
      cases f with
      | inl u=>rfl
      | inr u=>exact backboneColumn_edge (σ b) (r b) (hookDepth (r b) u) u
  | inr f=>
    rcases f with ⟨tag,e,u⟩
    cases tag with
    | inl b=>rfl
    | inr b=>exact backboneColumn_edge (σ b) (r b) (internalDepth (r b) e u) (internalPort u)

def slotMap (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (z : Slots σ r κ l) : GlobalSlots (productDegree (stemFamily σ r) κ l):=
  ⟨factorMap σ r l z.1,finCongr (factorMap_degree σ r κ l z.1).symm z.2⟩

@[simp] theorem slotMap_factor (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (z : Slots σ r κ l) : (slotMap σ r κ l z).1=factorMap σ r l z.1:=rfl
@[simp] theorem slotMap_ordinal (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (z : Slots σ r κ l) : (slotMap σ r κ l z).2.val=z.2.val:=rfl

theorem internalColumn_val (σ : FramedShape) (r : ℕ) (e : Fin r) (u : Fin 4) :
    (backboneColumn σ r (internalDepth r e u) (internalPort u)).val=
      2*e.val+2+u.val%2 := by
  change 2*(e.val+u.val/2)+(u.val+2)%4=2*e.val+2+u.val%2
  fin_cases u <;> omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_slot_coverage` -/

section

/-! Every positive original factor and every original Gaussian slot is
covered by the fixed-source/two-walk chart. Omitted auxiliary colors
have degree zero. No independent source-walk labels are introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit
variable {B : Type}

private theorem slot_ext {F : Type} {d : F→ℕ} (x y : GlobalSlots d)
    (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,u⟩
  rcases y with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

private theorem backboneFactor_covered (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (a : Fin (r b+1)) (u : Fin 4) :
    ∃f : Factor σ r l,factorMap σ r l f=
      ⟨b,.inl (.inl (stemBackboneRow (σ b) (r b) a,backboneColumn (σ b) (r b) a u))⟩ := by
  by_cases hu : u.val<2
  · by_cases ha : a.val=0
    · have hd : hookDepth (r b) u=a:=by
        simp only [hookDepth,hu,ite_true]
        apply Fin.ext
        change 0=a.val
        omega
      refine ⟨.inl ⟨b,.inr (.inr u)⟩,?_⟩
      change (⟨b,.inl (.inl (stemBackboneRow (σ b) (r b) (hookDepth (r b) u),
        backboneColumn (σ b) (r b) (hookDepth (r b) u) u))⟩ : ProductFactor (stemFamily σ r) l)=_
      rw [hd]
    · let e : Fin (r b):=⟨a.val-1,by have ha':=a.isLt;omega⟩
      let v : Fin 4:=⟨u.val+2,by omega⟩
      have hd : internalDepth (r b) e v=a:=by
        apply Fin.ext
        change a.val-1+(u.val+2)/2=a.val
        omega
      have hv : internalPort v=u:=by
        apply Fin.ext
        change (u.val+2+2)%4=u.val
        omega
      refine ⟨.inr ⟨.inr b,(e,v)⟩,?_⟩
      change (⟨b,.inl (.inl (stemBackboneRow (σ b) (r b) (internalDepth (r b) e v),
        backboneColumn (σ b) (r b) (internalDepth (r b) e v) (internalPort v)))⟩ : ProductFactor (stemFamily σ r) l)=_
      rw [hd,hv]
  · by_cases ha : a.val=r b
    · have hd : hookDepth (r b) u=a:=by
        simp only [hookDepth,hu,ite_false]
        apply Fin.ext
        exact ha.symm
      refine ⟨.inl ⟨b,.inr (.inr u)⟩,?_⟩
      change (⟨b,.inl (.inl (stemBackboneRow (σ b) (r b) (hookDepth (r b) u),
        backboneColumn (σ b) (r b) (hookDepth (r b) u) u))⟩ : ProductFactor (stemFamily σ r) l)=_
      rw [hd]
    · let e : Fin (r b):=⟨a.val,by have ha':=a.isLt;omega⟩
      let v : Fin 4:=⟨u.val-2,by have hu':=u.isLt;omega⟩
      have hd : internalDepth (r b) e v=a:=by
        apply Fin.ext
        change a.val+(u.val-2)/2=a.val
        have hu':=u.isLt
        omega
      have hv : internalPort v=u:=by
        apply Fin.ext
        change (u.val-2+2)%4=u.val
        have hu':=u.isLt
        omega
      refine ⟨.inr ⟨.inr b,(e,v)⟩,?_⟩
      change (⟨b,.inl (.inl (stemBackboneRow (σ b) (r b) (internalDepth (r b) e v),
        backboneColumn (σ b) (r b) (internalDepth (r b) e v) (internalPort v)))⟩ : ProductFactor (stemFamily σ r) l)=_
      rw [hd,hv]

/-- The complement of the compact factor embedding has no Gaussian slots. -/
theorem factorMap_covers_positive (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (f : ProductFactor (stemFamily σ r) l)
    (hp : 0< productDegree (stemFamily σ r) κ l f) :
    ∃g : Factor σ r l,factorMap σ r l g=f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inr f=>
    rcases f with ⟨e,u⟩
    exact ⟨.inr ⟨.inl b,(e,u)⟩,rfl⟩
  | inl f=>
    cases f with
    | inr u=>exact ⟨.inl ⟨b,.inr (.inl u)⟩,rfl⟩
    | inl f=>
      rcases f with ⟨q,c⟩
      obtain ⟨v,rfl⟩:=(stemRowSplitEquiv (σ b) (r b)).surjective q
      cases v with
      | inl a=>
        change 0<(stemFamily σ r b).edge (stemBackboneRow (σ b) (r b) a) c at hp
        let z : SourceRowSlots (stemFamily σ r b) (stemBackboneRow (σ b) (r b) a):=⟨c,⟨0,hp⟩⟩
        obtain ⟨u,hu⟩:=backboneSourceSlot_covers (σ b) (r b) a z
        have hc : backboneColumn (σ b) (r b) a u=c:=congrArg Sigma.fst hu
        obtain ⟨g,hg⟩:=backboneFactor_covered σ r l b a u
        refine ⟨g,hg.trans ?_⟩
        rw [hc]
        rfl
      | inr q=>
        change 0<(stemFamily σ r b).edge (stemOriginalSourceRow (σ b) (r b) q) c at hp
        obtain ⟨c₀,hc⟩:=stemOriginalSourceColumn_covers_positive (σ b) (r b) q c hp
        refine ⟨.inl ⟨b,.inl (q,c₀)⟩,?_⟩
        change (⟨b,.inl (.inl (stemOriginalSourceRow (σ b) (r b) q,
          stemOriginalSourceColumn (σ b) (r b) c₀))⟩ : ProductFactor (stemFamily σ r) l)=_
        rw [hc]
        rfl

/-- The SAME original Hermite ordinal supplies a preimage once its
positive factor has been identified. -/
theorem slotMap_preimage_of_factor (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (w : GlobalSlots (productDegree (stemFamily σ r) κ l)) (f : Factor σ r l)
    (hf : factorMap σ r l f=w.1) :
    ∃z : Slots σ r κ l,slotMap σ r κ l z=w := by
  have ho : w.2.val< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f:=by
    have hd : productDegree (stemFamily σ r) κ l w.1=
        MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f:=
      (congrArg (productDegree (stemFamily σ r) κ l) hf).symm.trans
        (factorMap_degree σ r κ l f)
    exact lt_of_lt_of_eq w.2.isLt hd
  let z : Slots σ r κ l:=⟨f,⟨w.2.val,ho⟩⟩
  refine ⟨z,slot_ext _ _ ?_ ?_⟩
  · exact hf
  · rfl

/-- Full original-slot coverage, including all root sectors and hooks.
Source/coordinate injection constraints remain the original coupled data. -/
theorem slotMap_surjective (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ) :
    Function.Surjective (slotMap σ r κ l) := by
  intro w
  have hp : 0< productDegree (stemFamily σ r) κ l w.1:=by
    have hw:=w.2.isLt
    omega
  obtain ⟨f,hf⟩:=factorMap_covers_positive σ r κ l w.1 hp
  exact slotMap_preimage_of_factor σ r κ l w f hf
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_raw_equiv` -/

section

/-! The fixed retained-source chart is a bijection on actual Gaussian
slots. Cardinality uses the genuine original horizontal source and its
proved stem incidence geometry. Empty auxiliary factor colors disappear
without changing equality of the positive factor colors. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type} [Fintype B]

private theorem retainedDegree_sum (σ : B→ FramedShape) (κ : B→ Fin 3) :
    (∑f : RetainedFactor σ,retainedDegree σ κ f)=
      ∑b : B,((∑f : VerticalRootPairWick.Factor (σ b),
        VerticalRootPairWick.degree (σ b) (κ b) f)+4) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fintype.sum_sum_type,retainedDegree,VerticalRootPairWick.degree,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  omega

/-- Exact compact slot count, before choosing any mate or numerical labels. -/
theorem compactSlot_card (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ) :
    Nat.card (Slots σ r κ l)=
      ∑b : B,((∑f : VerticalRootPairWick.Factor (σ b),
        VerticalRootPairWick.degree (σ b) (κ b) f)+4+4*l b+4*r b) := by
  have hwalk : (∑f : (Σt : B⊕B,Fin (walkLength r l t)×Fin 4),(1 : ℕ))=
      ∑t : B⊕B,4*walkLength r l t:=by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_id]
    omega
  calc
    _=∑f : Factor σ r l,Nat.card (Fin
        (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f)):=Nat.card_sigma
    _=(∑f : RetainedFactor σ,retainedDegree σ κ f)+
        ∑t : B⊕B,4*walkLength r l t := by
      simp only [Nat.card_fin]
      rw [Fintype.sum_sum_type]
      change (∑f : RetainedFactor σ,retainedDegree σ κ f)+
        (∑f : (Σt : B⊕B,Fin (walkLength r l t)×Fin 4),(1 : ℕ))=_
      rw [hwalk]
    _=_:=by
      rw [retainedDegree_sum,Fintype.sum_sum_type]
      simp only [walkLength,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
      omega

/-- Stem geometry supplies the actual target slot count; the proper-shape
premise is only on the original horizontal source σ. -/
theorem slotMap_card_eq (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) :
    Nat.card (Slots σ r κ l)=
      Nat.card (GlobalSlots (productDegree (stemFamily σ r) κ l)) := by
  have hn : Nat.card (Slots σ r κ l)+
      2*(∑b : B,VerticalRootPairWick.coefficientPower (κ b))=
      4*generatedClassEdgeCount (stemFamily σ r) l := by
    rw [compactSlot_card,Finset.mul_sum,←Finset.sum_add_distrib]
    unfold generatedClassEdgeCount
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have ht:=VerticalRootPairWick.total_degree_with_coefficient (σ b)
      (fun q=>degreeFourRows_of_horizontalShape (hσ b) q q.isLt) (κ b)
    have hs : (stemFamily σ r b).squares=r b+((σ b).squares+1):=by
      change (FramedShape.stem (r b) (σ b).wrap).squares=_
      rw [FramedShape.stem_squares]
      rfl
    rw [hs]
    omega
  have ho:=SourceGeometry.originalSlot_card_add_ghosts (stemFamily σ r) κ l
    (stemFamilySourceGeometry σ r hσ)
  rw [sourceGhost_card_sum] at ho
  omega

theorem slotMap_bijective (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) : Function.Bijective (slotMap σ r κ l) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨slotMap_surjective σ r κ l,?_⟩
  simpa only [Nat.card_eq_fintype_card] using slotMap_card_eq σ r κ l hσ

noncomputable def slotEquiv (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) :
    Slots σ r κ l≃GlobalSlots (productDegree (stemFamily σ r) κ l):=
  Equiv.ofBijective (slotMap σ r κ l) (slotMap_bijective σ r κ l hσ)

@[simp] theorem slotEquiv_apply (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (z : Slots σ r κ l) :
    slotEquiv σ r κ l hσ z=slotMap σ r κ l z:=rfl

private theorem original_slot_ext {F : Type} {d : F→ℕ} (x y : GlobalSlots d)
    (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,u⟩
  rcases y with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

/-- Same-factor equality is preserved and reflected ON actual slots;
no equivalence of the discarded degree-zero factor colors is needed. -/
theorem slotEquiv_color_iff (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (z w : Slots σ r κ l) :
    z.1=w.1↔(slotEquiv σ r κ l hσ z).1=(slotEquiv σ r κ l hσ w).1 := by
  constructor
  · exact congrArg (factorMap σ r l)
  · intro h
    have hz : 0< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) z.1:=by
      have hu:=z.2.isLt
      omega
    have hw : 0< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) w.1:=by
      have hu:=w.2.isLt
      omega
    let z₀ : Slots σ r κ l:=⟨z.1,⟨0,hz⟩⟩
    let w₀ : Slots σ r κ l:=⟨w.1,⟨0,hw⟩⟩
    have he : slotEquiv σ r κ l hσ z₀=slotEquiv σ r κ l hσ w₀:=by
      apply original_slot_ext
      · exact h
      · rfl
    have hzw : z₀=w₀:=(slotEquiv σ r κ l hσ).injective he
    have hf:=congrArg (fun x : Slots σ r κ l=>x.1) hzw
    exact hf

noncomputable def rawPairingEquiv (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) :
    MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)≃
      RawPairing (stemFamily σ r) κ l:=
  Wick.slotColorRelationPairingEquiv (slotEquiv σ r κ l hσ)
    (fun z=>z.1) (fun z=>z.1) (slotEquiv_color_iff σ r κ l hσ)

theorem rawPairingEquiv_mate (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (z : Slots σ r κ l) :
    (rawPairingEquiv σ r κ l hσ P).val (slotEquiv σ r κ l hσ z)=
      slotEquiv σ r κ l hσ (P.val z):=
  Wick.slotColorRelationPairingEquiv_mate (slotEquiv σ r κ l hσ)
    (fun z=>z.1) (fun z=>z.1) (slotEquiv_color_iff σ r κ l hσ) P z

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_row_transport` -/

section

/-! Literal physical-row and numerical-coordinate transport for the
compact two-walk chart. Numerical data are pulled back from the SAME
actual source injections; no independent source-walk labels are added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type} [Fintype B]

omit [Fintype B] in
theorem factorMap_row (σ : B→ FramedShape) (r l : B→ℕ) (f : Factor σ r l) :
    factorRow (stemFamily σ r) l (factorMap σ r l f)=
      rowEquiv σ r l (MultiWalkSource.factorRow (retainedAttachment σ) (walkLength r l) f) := by
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>rcases f with ⟨q,c⟩;rfl
    | inr f=>
      cases f with
      | inl u=>
        by_cases hu : u.val<2 <;>
          simp [factorMap,factorRow,MultiWalkSource.factorRow,retainedAttachment,
            MultiWalkSource.attachRow,rowEquiv,walkLength,hu]; rfl
      | inr u=>
        by_cases hu : u.val<2 <;>
          simp [factorMap,factorRow,MultiWalkSource.factorRow,retainedAttachment,
            MultiWalkSource.attachRow,rowEquiv,walkLength,hookDepth,hu]; rfl
  | inr f=>
    rcases f with ⟨tag,e,u⟩
    cases tag with
    | inl b=>rfl
    | inr b=>fin_cases u <;> rfl

/-- Every new source-walk Gaussian slot is a literal original backbone
slot, with its actual endpoint and port addresses. -/
theorem slotEquiv_source_gramSlot (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (b : B) (e : Fin (r b)) (u t : Fin 2) :
    slotEquiv σ r κ l hσ
      (MultiWalkSource.gramSlot (retainedDegree σ κ) (walkLength r l) ⟨.inr b,e⟩ u t)=
      sourceSlot (stemFamily σ r) κ l b
        (stemBackboneRow (σ b) (r b) (internalDepth (r b) e
          ⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩))
        (backboneSourceSlot (σ b) (r b) (internalDepth (r b) e
          ⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩)
          (internalPort ⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩)):=rfl

/-- The mate-generated physical row relation is transported in both
 directions, with every original source and endpoint row retained. -/
theorem rowSetoid_eq_comap (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P=
      Setoid.comap (rowEquiv σ r l)
        (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)) := by
  let s:=MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P
  let t:=generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)
  have hf : s≤ Setoid.comap (rowEquiv σ r l) t:=by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z=>
      have hh:=generatedRowSetoid_mate (stemFamily σ r) κ l
        (rawPairingEquiv σ r κ l hσ P) (slotEquiv σ r κ l hσ z)
      rw [rawPairingEquiv_mate] at hh
      change t.r (factorRow (stemFamily σ r) l (factorMap σ r l (P.val z).1))
        (factorRow (stemFamily σ r) l (factorMap σ r l z.1)) at hh
      rw [factorMap_row,factorMap_row] at hh
      exact hh
  have hb : t≤ Setoid.comap (rowEquiv σ r l).symm s:=by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z=>
      obtain ⟨w,rfl⟩:=(slotEquiv σ r κ l hσ).surjective z
      rw [rawPairingEquiv_mate]
      change s.r
        ((rowEquiv σ r l).symm (factorRow (stemFamily σ r) l (factorMap σ r l (P.val w).1)))
        ((rowEquiv σ r l).symm (factorRow (stemFamily σ r) l (factorMap σ r l w.1)))
      rw [factorMap_row,factorMap_row,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact MultiWalkSource.rowSetoid_mate _ _ _ P w
  apply le_antisymm hf
  intro x y hxy
  have hh:=hb hxy
  change s.r ((rowEquiv σ r l).symm (rowEquiv σ r l x))
    ((rowEquiv σ r l).symm (rowEquiv σ r l y)) at hh
  simpa only [Equiv.symm_apply_apply] using hh

/-- Exact numerical Wick transport for an arbitrary actual factor-label
map. In applications this is the original coupled S/C injection datum. -/
noncomputable def numericPairingEquiv {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (label : ProductFactor (stemFamily σ r) l→ Fin m×Fin d) :
    GlobalNumericPairing (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l))
      (fun f=>label (factorMap σ r l f))≃
    GlobalNumericPairing (productDegree (stemFamily σ r) κ l) label := by
  apply Equiv.subtypeEquiv (rawPairingEquiv σ r κ l hσ)
  intro P
  constructor
  · intro h z
    obtain ⟨w,rfl⟩:=(slotEquiv σ r κ l hσ).surjective z
    rw [rawPairingEquiv_mate]
    exact h w
  · intro h z
    have hh:=h (slotEquiv σ r κ l hσ z)
    rw [rawPairingEquiv_mate] at hh
    exact hh

@[simp] theorem numericPairingEquiv_raw {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (label : ProductFactor (stemFamily σ r) l→ Fin m×Fin d)
    (W : GlobalNumericPairing (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l))
      (fun f=>label (factorMap σ r l f))) :
    (numericPairingEquiv σ r κ l hσ label W).val=rawPairingEquiv σ r κ l hσ W.val:=rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_free_flags` -/

section

/-! Exact original free-singleton flags versus the intrinsic full-row
nonsingleton domain. Source and terminal exclusions come from genuine
original admissible mates; no protected row is declared free and no
State field is added. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ}

 theorem noSingletonRows_iff_original_rows
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    MultiWalkSource.NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P ↔
      ∀x : PhysicalRow (stemFamily σ r) l,∃y,y≠x ∧
        (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)).r y x := by
  let E:=rowEquiv σ r l
  have hr:=rowSetoid_eq_comap σ r κ l hσ P
  constructor
  · intro h x
    obtain ⟨y,hy,hyx⟩:=h (E.symm x)
    refine ⟨E y,?_,?_⟩
    · intro he
      exact hy (E.injective (he.trans (E.apply_symm_apply x).symm))
    · rw [hr] at hyx
      change (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)).r
        (E y) (E (E.symm x)) at hyx
      simpa only [Equiv.apply_symm_apply] using hyx
  · intro h x
    obtain ⟨y,hy,hyx⟩:=h (E x)
    refine ⟨E.symm y,?_,?_⟩
    · intro he
      exact hy ((E.apply_symm_apply y).symm.trans (congrArg E he))
    · rw [hr]
      change (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)).r
        (E (E.symm y)) (E x)
      simpa only [Equiv.apply_symm_apply] using hyx

 theorem noSingletonRows_iff_original_freeFlags
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (Y : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m) :
    MultiWalkSource.NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P ↔
      ∀b (q : Fin (l b)),¬GeneratedFreeSingleton (stemFamily σ r) κ l
        (rawPairingEquiv σ r κ l hσ P) b q := by
  rw [noSingletonRows_iff_original_rows σ r κ l hσ P]
  constructor
  · intro h b q hs
    obtain ⟨y,hy,hyx⟩:=h (Sum.inr ⟨b,q.castSucc⟩)
    exact hy (hs y hyx)
  · intro hf x
    let s:=generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)
    have hp : ∀b (q : Fin (stemFamily σ r b).squares),
        0<∑c : Fin ((stemFamily σ r b).interior+2),(stemFamily σ r b).edge q c := by
      intro b q
      have hd : (∑c : Fin ((stemFamily σ r b).interior+2),(stemFamily σ r b).edge q c)=4:=
        (stemFamilySourceGeometry σ r hσ b).degreeFourRows q q.isLt
      rw [hd]
      norm_num
    have hc:=sameRaw_rowSupport_card_ge_two_of_no_free_singletons (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ P) Y hp hf (Quotient.mk s x)
    by_contra hn
    have hs : ∀y,s.r y x→ y=x := by
      intro y hy
      by_contra hne
      exact hn ⟨y,hne,hy⟩
    have h1 : (quotientPhysicalSupport s (Quotient.mk s x)).card=1:=
      (quotientPhysicalSupport_card_one_iff s x).mpr hs
    change 2≤(quotientPhysicalSupport s (Quotient.mk s x)).card at hc
    rw [h1] at hc
    omega

 theorem rawState_original_freeFlags
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B) {N : ℕ}
    (X : MultiWalkSource.RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hL : X.length=walkLength r l)
    (Y : SameRawNumericLabels (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ (MultiWalkSource.rawLengthCast (retainedDegree σ κ) hL X.raw)) d m) :
    ∀b (q : Fin (l b)),¬GeneratedFreeSingleton (stemFamily σ r) κ l
      (rawPairingEquiv σ r κ l hσ (MultiWalkSource.rawLengthCast (retainedDegree σ κ) hL X.raw)) b q :=
  (noSingletonRows_iff_original_freeFlags σ r κ l hσ next _ Y).mp
    ((MultiWalkSource.noSingletonRows_lengthCast_iff (retainedDegree σ κ) (retainedAttachment σ) hL X.raw).mpr X.rows)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_hermite_product` -/

section

/-! Exact finite products on the compact chart, including the omitted
zero-degree colors. All coordinates are the SAME pulled-back numerical
labels. This is a pointwise polynomial identity, not an independent-label
factorization. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]

private theorem slot_ext_source_hermite_product {F : Type} {d : F→ℕ} (x y : GlobalSlots d)
    (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,u⟩
  rcases y with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

noncomputable def positiveFactorEquiv (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) :
    {f : Factor σ r l //0< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f}≃
      {f : ProductFactor (stemFamily σ r) l //0< productDegree (stemFamily σ r) κ l f}:=by
  let f : {f : Factor σ r l //0< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f}→
      {f : ProductFactor (stemFamily σ r) l //0< productDegree (stemFamily σ r) κ l f}:=
    fun x=>⟨factorMap σ r l x.val,by rw [factorMap_degree];exact x.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    let z : Slots σ r κ l:=⟨x.val,⟨0,x.property⟩⟩
    let w : Slots σ r κ l:=⟨y.val,⟨0,y.property⟩⟩
    have he : slotMap σ r κ l z=slotMap σ r κ l w:=by
      apply slot_ext_source_hermite_product
      · exact congrArg Subtype.val h
      · rfl
    have hzw : z=w:=(slotMap_bijective σ r κ l hσ).1 he
    have hf:=congrArg (fun x : Slots σ r κ l=>x.1) hzw
    exact Subtype.ext hf
  · intro x
    obtain ⟨g,hg⟩:=factorMap_covers_positive σ r κ l x.val x.property
    have hp : 0< MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) g:=by
      rw [←factorMap_degree σ r κ l g,hg]
      exact x.property
    exact ⟨⟨g,hp⟩,Subtype.ext hg⟩

private theorem product_positive {F : Type} [Fintype F] (d : F→ℕ) (W : F→ℝ)
    (hzero : ∀f,d f=0→ W f=1) :
    (∏f : F,W f)=∏f : {f : F //0< d f},W f.val := by
  have h:=Fintype.prod_subtype_mul_prod_subtype (fun f=>0< d f) W
  have hz : (∏f : {f : F //¬0< d f},W f.val)=1:=by
    apply Finset.prod_eq_one
    intro f _
    exact hzero f.val (Nat.eq_zero_of_not_pos f.property)
  rw [hz,mul_one] at h
  exact h.symm

/-- Removing only absent Gaussian factors preserves every actual finite
product whose zero-degree factors are one. -/
theorem factor_product_eq (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (W : ProductFactor (stemFamily σ r) l→ℝ)
    (hzero : ∀f,productDegree (stemFamily σ r) κ l f=0→ W f=1) :
    (∏f : Factor σ r l,W (factorMap σ r l f))=
      ∏f : ProductFactor (stemFamily σ r) l,W f := by
  have hn (f : Factor σ r l)
      (hf : MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f=0) :
      W (factorMap σ r l f)=1:=
    hzero _ ((factorMap_degree σ r κ l f).trans hf)
  rw [product_positive _ _ hn,product_positive _ _ hzero]
  exact (positiveFactorEquiv σ r κ l hσ).prod_comp (fun f=>W f.val)

/-- The two-walk Hermite product is literally the original marked-source
product at its coupled coordinate labels, before any integration or abs. -/
theorem hermite_product_eq {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (label : ProductFactor (stemFamily σ r) l→ Fin m×Fin d)
    (v : Fin m→ Fin d→ℝ) :
    (∏f : Factor σ r l,(sampleHermite d
        (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f)).eval
      (v (label (factorMap σ r l f)).1 (label (factorMap σ r l f)).2))=
    ∏f : ProductFactor (stemFamily σ r) l,
      (sampleHermite d (productDegree (stemFamily σ r) κ l f)).eval
        (v (label f).1 (label f).2) := by
  let W : ProductFactor (stemFamily σ r) l→ℝ:=fun f=>
    (sampleHermite d (productDegree (stemFamily σ r) κ l f)).eval
      (v (label f).1 (label f).2)
  have hz (f : ProductFactor (stemFamily σ r) l)
      (hf : productDegree (stemFamily σ r) κ l f=0) : W f=1:=by
    simp only [W,hf,sampleHermite_zero,Polynomial.eval_one]
  calc
    _=∏f : Factor σ r l,W (factorMap σ r l f):=by
      simp only [W,factorMap_degree]
    _=_:=factor_product_eq σ r κ l hσ W hz

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_signed_reindex` -/

section

/-! Exact signed Gaussian and finite numerical reindexing through the
compact source/two-walk chart. The numerical domain is the ORIGINAL
coupled source injections, anchors, trace joins and proper Gram ports.
Only the raw original-slot matching is reindexed. -/
open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof
variable {B : Type} [Fintype B]

noncomputable local instance compactRawPairingFintype
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ) :
    Fintype (MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)):=
  Fintype.ofFinite _

/-- A pullback of the SAME original numerical fiber, including all
source-C metadata even at absent degree-zero Hermite colors. -/
abbrev CoupledNumericLabels (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) (d m : ℕ) :=
  SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m

/-- Arbitrary root/output or signed weights stay INSIDE the original
coupled numeric sum throughout the raw-matching reindex. -/
theorem coupled_numeric_weight_sum (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B) (d m : ℕ)
    (w : ∀P : RawPairing (stemFamily σ r) κ l,
      SameRawNumericLabels (stemFamily σ r) κ l next P d m→ℝ) :
    (∑P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l),
      ∑X : CoupledNumericLabels σ r κ l hσ next P d m,w (rawPairingEquiv σ r κ l hσ P) X)=
    ∑P : RawPairing (stemFamily σ r) κ l,
      ∑X : SameRawNumericLabels (stemFamily σ r) κ l next P d m,w P X :=
  (rawPairingEquiv σ r κ l hσ).sum_comp (fun P=>
    ∑X : SameRawNumericLabels (stemFamily σ r) κ l next P d m,w P X)

theorem coupled_numeric_card_sum_eq_generated (σ : B→ FramedShape) (r : B→ℕ)
    (κ : B→ Fin 3) (l : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (next : B→ B) (d m : ℕ) :
    (∑P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l),
      (Nat.card (CoupledNumericLabels σ r κ l hσ next P d m) : ℝ))=
    ∑P : RawPairing (stemFamily σ r) κ l,
      (Nat.card (GeneratedClassLabels (stemFamily σ r) κ l next P d m) : ℝ) := by
  calc
    _=∑P : RawPairing (stemFamily σ r) κ l,
        (Nat.card (SameRawNumericLabels (stemFamily σ r) κ l next P d m) : ℝ):=
      (rawPairingEquiv σ r κ l hσ).sum_comp (fun P=>
        (Nat.card (SameRawNumericLabels (stemFamily σ r) κ l next P d m) : ℝ))
    _=_:=by
      apply Finset.sum_congr rfl
      intro P _
      rw [sameRawGeneratedLabels_card]

def mixedTraceFactorLabel {d m : ℕ} (σ : B→ FramedShape) (r l : B→ℕ)
    {next : B→ B} (x : MixedTraceLabels (stemFamily σ r) l next d m) :
    ProductFactor (stemFamily σ r) l→ Fin m×Fin d:=
  productCoordinate (stemFamily σ r) l x.val.1 x.val.2.1 (walkOutput l x.val.2.2.1)
    x.val.2.2.2.2.1 x.val.2.2.2.2.2
    (fun b=>pathLabels (x.val.2.2.1 b) (x.val.2.2.2.1 b))

noncomputable def compactMixedTraceSectorProduct {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    {next : B→ B} (x : MixedTraceLabels (stemFamily σ r) l next d m)
    (v : Fin m→ Fin d→ℝ) : ℝ:=
  (∏b : B,VerticalRootPairWick.coefficient d (κ b))*
    ∏f : Factor σ r l,(sampleHermite d
      (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l) f)).eval
      (v (mixedTraceFactorLabel σ r l x (factorMap σ r l f)).1
        (mixedTraceFactorLabel σ r l x (factorMap σ r l f)).2)

theorem compactMixedTraceSectorProduct_eq_actual {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) {next : B→ B}
    (x : MixedTraceLabels (stemFamily σ r) l next d m) (v : Fin m→ Fin d→ℝ) :
    compactMixedTraceSectorProduct σ r κ l x v=mixedTraceSectorProduct κ x v := by
  unfold compactMixedTraceSectorProduct
  rw [hermite_product_eq σ r κ l hσ]
  unfold mixedTraceSectorProduct
  rw [Fintype.prod_sigma]
  rfl

/-- Literal Gaussian equality on the original coupled numeric domain.
The compact raw fibers carry the full unchanged normalization. -/
theorem integral_compactMixedTraceSectorSum_eq_coupled_raw
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B) (d m : ℕ) :
    (∫v : Fin m→ Fin d→ℝ,
      (∑x : MixedTraceLabels (stemFamily σ r) l next d m,
        compactMixedTraceSectorProduct σ r κ l x v) ∂gaussianSample d m)=
    (∑P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l),
      (Nat.card (CoupledNumericLabels σ r κ l hσ next P d m) : ℝ))*
      (d : ℝ)⁻¹^(2*(∑b : B,((stemFamily σ r b).squares+2+l b))) := by
  simp_rw [compactMixedTraceSectorProduct_eq_actual σ r κ l hσ]
  rw [integral_mixedTraceSectorSum_eq_generated_classes (stemFamily σ r) κ l next d m
    (fun b q=>(stemFamilySourceGeometry σ r hσ b).degreeFourRows q q.isLt)]
  exact congrArg (fun z : ℝ=>z*(d : ℝ)⁻¹^(2*(∑b : B,((stemFamily σ r b).squares+2+l b))))
    (coupled_numeric_card_sum_eq_generated σ r κ l hσ next d m).symm

/-- The actual whole signed polynomial-response trace moment, reindexed
on compact raw matchings with the SAME original source labels. Polynomial
coefficients stay inside the finite sum, including constant sectors. -/
theorem integral_stem_polynomial_responses_trace_eq_coupled_raw {K d m : ℕ}
    (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (p : Fin K→ℝ[X])
    (hK : 0< K) (hσ : ∀b,ProperHorizontalShape (σ b)) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (stemFamily σ r b) v))).prod.trace
      ∂gaussianSample d m)=
    ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
      (∑κ : Fin K→ Fin 3,
        (∑P : MultiWalkSource.RawPairing (retainedDegree σ κ)
            (walkLength r (fun b=>(L b).val)),
          (Nat.card (CoupledNumericLabels σ r κ (fun b=>(L b).val) hσ nextIndex P d m) : ℝ))*
          (d : ℝ)⁻¹^(2*(∑b,((stemFamily σ r b).squares+2+(L b).val)))) := by
  rw [integral_rootPair_polynomial_responses_trace_eq_generated_classes
    (stemFamily σ r) p hK
    (fun b q=>(stemFamilySourceGeometry σ r hσ b).degreeFourRows q q.isLt)]
  apply Finset.sum_congr rfl
  intro L _
  apply congrArg (fun z : ℝ=>(∏b,(p b).coeff (L b).val)*z)
  apply Finset.sum_congr rfl
  intro κ _
  apply congrArg (fun z : ℝ=>z*(d : ℝ)⁻¹^(2*(∑b,((stemFamily σ r b).squares+2+(L b).val))))
  exact (coupled_numeric_card_sum_eq_generated σ r κ (fun b=>(L b).val) hσ nextIndex d m).symm

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
