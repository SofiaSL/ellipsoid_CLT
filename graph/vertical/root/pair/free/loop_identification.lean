import graph.vertical.root.pair.gram.generated_kernels
import graph.vertical.root.pair.gram.root_survival

/-!
# Loop identification

This module collects the following parts, each in its own section:

- `singleton_mates`: True four-slot mate orientation at a generated free singleton
- `leading_identification`: A genuine regular free singleton is an actual leading two-edge leaf
- `leading_protection`: The actual regular free bubble is closed and source-unprotected
- `loop_identification`: A singleton generated Gram-circle pair is an actual one-edge loop
-/

/-! ## `singleton_mates` -/

section

/-! # True four-slot mate orientation at a generated free singleton

The sample condition is on the generated minimum, so arbitrary numerical
collisions do not affect it. The actual original involution is confined
to the four literal slots and has one genuine two-port orientation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {d m : ℕ}

def freeIncomingSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  freeRowSlot τ k l b q ⟨u.val,by have h:=u.isLt;omega⟩

def freeOutgoingSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨b,Sum.inr (q,⟨u.val,by have h:=u.isLt;omega⟩)⟩,⟨0,by change 0<1;omega⟩⟩

 theorem freeOutgoingSlot_chart (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 2) :
    freeOutgoingSlot τ k l b q u=freeRowSlot τ k l b q ⟨u.val+2,by have h:=u.isLt;omega⟩ := by
  fin_cases u <;> simp [freeOutgoingSlot,freeRowSlot,freeRowFactor]

 theorem freeOutgoingSlot_row (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 2) :
    factorRow τ l (freeOutgoingSlot τ k l b q u).1=Sum.inr ⟨b,q.castSucc⟩ := by
  rw [freeOutgoingSlot_chart]
  exact freeRowSlot_row τ k l b q _

 theorem freeIncomingSlot_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) : Function.Injective (freeIncomingSlot τ k l b q) := by
  intro u v h
  have hv:=congrArg Fin.val (freeRowSlot_injective τ k l b q h)
  exact Fin.ext hv

 theorem freeOutgoingSlot_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) : Function.Injective (freeOutgoingSlot τ k l b q) := by
  intro u v h
  have he:=congrArg (fun z : GlobalSlots (productDegree τ k l) =>
    match z.1.2 with | Sum.inr x => x.2.val | _ => 0) h
  exact Fin.ext he

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
  (b : B) (q : Fin (l b))

 theorem freeOutgoingSlot_coordinate_injective (hD : (D b q).1 ≠ (D b q).2) :
    Function.Injective (fun u : Fin 2 => productCoordinate τ l S C (walkOutput l A) i j
      (fun b => pathLabels (A b) (D b)) (freeOutgoingSlot τ k l b q u).1) := by
  intro u v h
  have hc:=congrArg Prod.snd h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hD (by simpa [freeOutgoingSlot,productCoordinate,coordinate,
      gramTraceCoordinate,pathLabels] using hc))
  · exact False.elim (hD (by simpa [freeOutgoingSlot,productCoordinate,coordinate,
      gramTraceCoordinate,pathLabels] using hc.symm))
  · rfl

 theorem freeOutgoing_mate_ne_outgoing (hD : (D b q).1 ≠ (D b q).2) (u v : Fin 2) :
    W.val.val (freeOutgoingSlot τ k l b q u) ≠ freeOutgoingSlot τ k l b q v := by
  intro hm
  have hc:=W.property (freeOutgoingSlot τ k l b q u)
  rw [hm] at hc
  have hv:=freeOutgoingSlot_coordinate_injective τ k l S C A D i j b q hD hc
  apply W.val.property.2 (freeOutgoingSlot τ k l b q u)
  rw [hm,hv]

 theorem generated_free_singleton_mate_row
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorRow τ l z.1=Sum.inr ⟨b,q.castSucc⟩) :
    factorRow τ l (W.val.val z).1=Sum.inr ⟨b,q.castSucc⟩ := by
  apply hsingle
  have h:=generatedRowSetoid_mate τ k l W.val z
  exact Eq.mp (congrArg (fun a => (generatedRowSetoid τ k l W.val).r
    (factorRow τ l (W.val.val z).1) a) hz) h

 theorem exists_free_singleton_outgoing_mate
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) (u : Fin 2) :
    ∃ v : Fin 2, W.val.val (freeOutgoingSlot τ k l b q u)=freeIncomingSlot τ k l b q v := by
  have hr:=generated_free_singleton_mate_row τ k l S C A D i j W b q hsingle
    (freeOutgoingSlot τ k l b q u) (freeOutgoingSlot_row τ k l b q u)
  obtain ⟨v,hv⟩:=freeRowSlot_covers τ k l b q (W.val.val (freeOutgoingSlot τ k l b q u)) hr
  fin_cases v
  · exact ⟨0,hv.symm⟩
  · exact ⟨1,hv.symm⟩
  · have hm : W.val.val (freeOutgoingSlot τ k l b q u)=freeOutgoingSlot τ k l b q 0 :=
      hv.symm.trans (freeOutgoingSlot_chart τ k l b q 0).symm
    exact False.elim (freeOutgoing_mate_ne_outgoing τ k l S C A D i j W b q hD u 0 hm)
  · have hm : W.val.val (freeOutgoingSlot τ k l b q u)=freeOutgoingSlot τ k l b q 1 :=
      hv.symm.trans (freeOutgoingSlot_chart τ k l b q 1).symm
    exact False.elim (freeOutgoing_mate_ne_outgoing τ k l S C A D i j W b q hD u 1 hm)

noncomputable def freeSingletonPortMap
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) (u : Fin 2) : Fin 2 :=
  Classical.choose (exists_free_singleton_outgoing_mate τ k l S C A D i j W b q hsingle hD u)

 theorem freeSingletonPortMap_mate
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) (u : Fin 2) :
    W.val.val (freeOutgoingSlot τ k l b q u)=
      freeIncomingSlot τ k l b q (freeSingletonPortMap τ k l S C A D i j W b q hsingle hD u) :=
  Classical.choose_spec (exists_free_singleton_outgoing_mate τ k l S C A D i j W b q hsingle hD u)

 theorem freeSingletonPortMap_injective
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) :
    Function.Injective (freeSingletonPortMap τ k l S C A D i j W b q hsingle hD) := by
  intro u v h
  have he : W.val.val (freeOutgoingSlot τ k l b q u)=W.val.val (freeOutgoingSlot τ k l b q v) := by
    rw [freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD u,
      freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD v,h]
  exact freeOutgoingSlot_injective τ k l b q (W.val.val.injective he)

noncomputable def freeSingletonPortEquiv
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (freeSingletonPortMap τ k l S C A D i j W b q hsingle hD)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨freeSingletonPortMap_injective τ k l S C A D i j W b q hsingle hD,rfl⟩)

 theorem freeSingletonPortEquiv_reverse_mate
    (hsingle : ∀ x : PhysicalRow τ l,
      (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
    (hD : (D b q).1 ≠ (D b q).2) (v : Fin 2) :
    W.val.val (freeIncomingSlot τ k l b q v)=freeOutgoingSlot τ k l b q
      ((freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD).symm v) := by
  let E:=freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD
  have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD (E.symm v)
  change W.val.val (freeOutgoingSlot τ k l b q (E.symm v))=freeIncomingSlot τ k l b q (E (E.symm v)) at hm
  rw [E.apply_symm_apply] at hm
  rw [← hm]
  exact W.val.property.1 _
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_identification` -/

section

/-! # A genuine regular free singleton is an actual leading two-edge leaf

The middle row supplies its actual Fin2 orientation. A circle class of
cardinality two then forces the two remaining original endpoint slots to
mate. Thus the neighboring sample classes agree on the generated minimum;
no numerical singleton or desired erasure/reconstruction is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*}

def gramEdgeRightSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨b,Sum.inr (e,⟨u.val+2,by have h:=u.isLt;omega⟩)⟩,⟨0,by change 0<1;omega⟩⟩

 theorem gramEdgeRightSlot_circle (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorCircle τ l (gramEdgeRightSlot τ k l b e u).1=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  fin_cases u <;> norm_num [gramEdgeRightSlot,factorCircle]

 theorem freeOutgoingSlot_circle (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorCircle τ l (freeOutgoingSlot τ k l b e u).1=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  fin_cases u <;> rfl

 theorem gramEdgeRightSlot_row (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorRow τ l (gramEdgeRightSlot τ k l b e u).1=Sum.inr ⟨b,e.succ⟩ := by
  fin_cases u <;> rfl

 theorem gramEdgeRightSlot_ne_left (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u v : Fin 2) :
    gramEdgeRightSlot τ k l b e u≠freeOutgoingSlot τ k l b e v := by
  intro h
  have hv:=congrArg (fun z : GlobalSlots (productDegree τ k l) =>
    match z.1.2 with | Sum.inr x => x.2.val | _ => 0) h
  change u.val+2=v.val at hv
  have hu:=u.isLt
  have hv':=v.isLt
  omega

/-- A physical Gram circle has exactly its two original edge slots. -/
 theorem gramPhysicalCircle_slots (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) (z : GlobalSlots (productDegree τ k l))
    (hc : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    z=freeOutgoingSlot τ k l b e u ∨ z=gramEdgeRightSlot τ k l b e u := by
  have hb:=congrArg (physicalCircleCopy τ l) hc
  rw [physicalCircleCopy_factorCircle] at hb
  rcases z with ⟨⟨b',f⟩,a⟩
  change b'=b at hb
  subst b'
  cases f with
  | inl f =>
    cases f with
    | inl f =>
      change (Sum.inl _ : PhysicalCircle τ l)=Sum.inr _ at hc
      cases hc
    | inr v => fin_cases v <;> simp [factorCircle] at hc
  | inr x =>
    rcases x with ⟨e',v⟩
    have hh : (⟨b,e',⟨v.val%2,Nat.mod_lt _ (by omega)⟩⟩ : GramCircles l)=⟨b,e,u⟩ :=
      Sum.inr.inj (Sum.inr.inj hc)
    have he:=congrArg (fun x : GramCircles l => x.2.1.val) hh
    change e'.val=e.val at he
    have he':e'=e:=Fin.ext he
    subst e'
    have hp:=congrArg (fun x : GramCircles l => x.2.2.val) hh
    change v.val%2=u.val at hp
    have ha : a=⟨0,by change 0<1;omega⟩ := by
      apply Fin.ext
      change a.val=0
      have h:=a.isLt
      change a.val<1 at h
      omega
    subst a
    fin_cases v <;> fin_cases u <;> norm_num at hp
    all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem generated_two_point_cover {α : Type*} [Fintype α] (r : Setoid α)
    (a b : α) (hne : a≠b) (hab : r.r b a)
    (hcard : Nat.card {x : α // r.r x a}=2) (x : α) (hx : r.r x a) : x=a ∨ x=b := by
  let a' : {x : α // r.r x a}:=⟨a,r.refl a⟩
  let b' : {x : α // r.r x a}:=⟨b,hab⟩
  have hn : a'≠b' := fun h => hne (congrArg Subtype.val h)
  have heq : ({a',b'} : Finset {x : α // r.r x a})=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,hcard,Finset.card_pair hn]
  have hm : (⟨x,hx⟩ : {x : α // r.r x a})∈({a',b'} : Finset {x : α // r.r x a}) := by
    rw [heq]
    exact Finset.mem_univ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.elim (fun h => Or.inl (congrArg Subtype.val h))
    (fun h => Or.inr (congrArg Subtype.val h))

/-- One actual middle mate and the genuine two-circle fiber determine the
other original mate, without numerical-label assumptions. -/
 theorem gramTwoPhysicalCircles_other_mate [Fintype B]
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (b : B) (e f : Fin (l b)) (hef : e≠f) (u v : Fin 2)
    (hm : P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b f v)
    (hcard : Nat.card {x : PhysicalCircle τ l //
      (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩))}=2) :
    P.val (gramEdgeRightSlot τ k l b e u)=freeOutgoingSlot τ k l b f v := by
  have hne : (Sum.inr (Sum.inr ⟨b,e,u⟩) : PhysicalCircle τ l)≠Sum.inr (Sum.inr ⟨b,f,v⟩) := by
    intro h
    have hv:=congrArg (fun x : GramCircles l => x.2.1.val) (Sum.inr.inj (Sum.inr.inj h))
    exact hef (Fin.ext hv)
  have hr:=generatedCircleSetoid_mate τ k l next P (freeOutgoingSlot τ k l b e u)
  rw [hm,gramEdgeRightSlot_circle,freeOutgoingSlot_circle] at hr
  have hc:=generatedCircleSetoid_mate τ k l next P (gramEdgeRightSlot τ k l b e u)
  rw [gramEdgeRightSlot_circle] at hc
  rcases generated_two_point_cover (generatedCircleSetoid τ k l next P) _ _ hne hr hcard _ hc with hc|hc
  · rcases gramPhysicalCircle_slots τ k l b e u _ hc with ha|ha
    · have hh:=P.property.1 (gramEdgeRightSlot τ k l b e u)
      rw [ha,hm] at hh
      apply False.elim
      apply hne
      exact (gramEdgeRightSlot_circle τ k l b e u).symm.trans
        ((congrArg (fun z : GlobalSlots (productDegree τ k l) => factorCircle τ l z.1) hh).symm.trans
          (gramEdgeRightSlot_circle τ k l b f v))
    · apply False.elim
      apply P.property.2 (gramEdgeRightSlot τ k l b e u)
      exact congrArg (fun z : GlobalSlots (productDegree τ k l) => z.1) ha
  · rcases gramPhysicalCircle_slots τ k l b f v _ hc with ha|ha
    · exact ha
    · have hh:=P.val.injective (ha.trans hm.symm)
      exact False.elim (gramEdgeRightSlot_ne_left τ k l b e u u hh)

def freePrecedingEdge (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0< q.val) : Fin (l b) :=
  ⟨q.val-1,by have h:=q.isLt;omega⟩

private theorem freeLeadingSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,c⟩
  change f=g at hf
  subst g
  have h:a=c:=Fin.ext hv
  subst c
  rfl

 theorem freeIncomingSlot_eq_preceding (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (hq : 0< q.val) (u : Fin 2) :
    freeIncomingSlot τ k l b q u=
      gramEdgeRightSlot τ k l b (freePrecedingEdge l b q hq) u := by
  have hq0 : q.val≠0:=by omega
  apply freeLeadingSlot_ext
  · fin_cases u <;> simp [freeIncomingSlot,freeRowSlot,freeRowFactor,hq0,
      gramEdgeRightSlot,freePrecedingEdge]
  · rfl

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
  (b : B) (q : Fin (l b)) (hq : 0< q.val)
  (hsingle : ∀ x : PhysicalRow τ l,
    (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
  (hD : (D b q).1≠(D b q).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ l //
    (generatedCircleSetoid τ k l next W.val).r x (Sum.inr (Sum.inr ⟨b,q,u⟩))}=2)

include hsingle hD hcircle

 theorem free_singleton_regular_remaining_mate (u : Fin 2) :
    W.val.val (gramEdgeRightSlot τ k l b q u)=
      freeOutgoingSlot τ k l b (freePrecedingEdge l b q hq)
        (freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD u) := by
  have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD u
  change W.val.val (freeOutgoingSlot τ k l b q u)=freeIncomingSlot τ k l b q
    (freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD u) at hm
  rw [freeIncomingSlot_eq_preceding τ k l b q hq] at hm
  apply gramTwoPhysicalCircles_other_mate τ k l next W.val b q (freePrecedingEdge l b q hq) _ u _ hm (hcircle u)
  intro he
  have hv:=congrArg Fin.val he
  change q.val=q.val-1 at hv
  omega

/-- The genuine predecessor and successor are in the same generated
sample class: this regular free singleton is a leading leaf. -/
 theorem free_singleton_regular_neighbor_rows_related :
    (generatedRowSetoid τ k l W.val).r
      (Sum.inr ⟨b,(freePrecedingEdge l b q hq).castSucc⟩) (Sum.inr ⟨b,q.succ⟩) := by
  have h:=generatedRowSetoid_mate τ k l W.val (gramEdgeRightSlot τ k l b q 0)
  rw [free_singleton_regular_remaining_mate τ k l next S C A D i j W b q hq hsingle hD hcircle,
    freeOutgoingSlot_row,gramEdgeRightSlot_row] at h
  exact h
end Actual

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_protection` -/

section

/-! # The actual regular free bubble is closed and source-unprotected

Both literal Gram edges, including all four original ports on each, form
a mate-invariant domain. Its singleton row and its two coordinate classes
miss every protected source/root class. Numerical labels may still agree.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

def FreeLeadingBubbleCircle (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (hq : 0< q.val) (c : PhysicalCircle τ l) : Prop :=
  ∃ u : Fin 2, c=Sum.inr (Sum.inr ⟨b,q,u⟩) ∨
    c=Sum.inr (Sum.inr ⟨b,freePrecedingEdge l b q hq,u⟩)

abbrev FreeLeadingBubbleSlots (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (hq : 0< q.val) :=
  {z : GlobalSlots (productDegree τ k l) // FreeLeadingBubbleCircle τ l b q hq (factorCircle τ l z.1)}

section Actual
variable {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
  (b : B) (q : Fin (l b)) (hq : 0< q.val)
  (hsingle : ∀ x : PhysicalRow τ l,
    (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
  (hD : (D b q).1≠(D b q).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ l //
    (generatedCircleSetoid τ k l next W.val).r x (Sum.inr (Sum.inr ⟨b,q,u⟩))}=2)

include hq hsingle hD hcircle

 theorem free_singleton_regular_circle_support (u : Fin 2) (x : PhysicalCircle τ l)
    (hx : (generatedCircleSetoid τ k l next W.val).r x (Sum.inr (Sum.inr ⟨b,q,u⟩))) :
    x=Sum.inr (Sum.inr ⟨b,q,u⟩) ∨
      x=Sum.inr (Sum.inr ⟨b,freePrecedingEdge l b q hq,
        freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD u⟩) := by
  have hr:=generatedCircleSetoid_mate τ k l next W.val (freeOutgoingSlot τ k l b q u)
  have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD u
  change W.val.val (freeOutgoingSlot τ k l b q u)=freeIncomingSlot τ k l b q
    (freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD u) at hm
  rw [hm,freeIncomingSlot_eq_preceding τ k l b q hq,gramEdgeRightSlot_circle,
    freeOutgoingSlot_circle] at hr
  apply generated_two_point_cover (generatedCircleSetoid τ k l next W.val) _ _ _ hr (hcircle u) x hx
  intro he
  have hv:=congrArg (fun x : GramCircles l => x.2.1.val) (Sum.inr.inj (Sum.inr.inj he))
  change q.val=q.val-1 at hv
  omega

/-- These actual coordinate classes cannot be protected by a source
column or a trace boundary, regardless of numerical coincidences. -/
 theorem free_singleton_regular_circle_not_protected (u : Fin 2) :
    Quotient.mk (generatedCircleSetoid τ k l next W.val) (Sum.inr (Sum.inr ⟨b,q,u⟩))∉
      protectedGeneratedCircles τ k l next W.val := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨b',c⟩,_,hc⟩:=Finset.mem_image.mp h
    have hs:=free_singleton_regular_circle_support τ k l next S C A D i j W b q hq
      hsingle hD hcircle u (Sum.inl ⟨b',c⟩) (Quotient.exact hc)
    rcases hs with hs|hs <;> cases hs
  · obtain ⟨⟨b',c⟩,_,hc⟩:=Finset.mem_image.mp h
    have hs:=free_singleton_regular_circle_support τ k l next S C A D i j W b q hq
      hsingle hD hcircle u (Sum.inr (Sum.inl (b',c))) (Quotient.exact hc)
    rcases hs with hs|hs <;> cases hs

omit hq hD hcircle in
 theorem free_singleton_row_not_protected :
    Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨b,q.castSucc⟩)∉
      protectedGeneratedRows τ k l W.val := by
  intro h
  obtain ⟨⟨b',a⟩,_,hc⟩:=Finset.mem_image.mp h
  have hp:=hsingle _ (Quotient.exact hc)
  induction a using Fin.cases with
  | zero =>
    change (Sum.inr (⟨b',Fin.last (l b')⟩ : WalkRows l) : PhysicalRow τ l)=Sum.inr ⟨b,q.castSucc⟩ at hp
    have hb:=congrArg Sigma.fst (Sum.inr.inj hp)
    change b'=b at hb
    subst b'
    have hv:=congrArg (fun x : WalkRows l => x.2.val) (Sum.inr.inj hp)
    change l b=q.val at hv
    have hq':=q.isLt
    omega
  | succ a =>
    change (Sum.inl _ : PhysicalRow τ l)=Sum.inr _ at hp
    cases hp

/-- All eight original first-Hermite slots of the two literal Gram edges
are closed under the actual Wick involution. -/
 theorem free_singleton_regular_bubble_mate_closed
    (z : GlobalSlots (productDegree τ k l))
    (hz : FreeLeadingBubbleCircle τ l b q hq (factorCircle τ l z.1)) :
    FreeLeadingBubbleCircle τ l b q hq (factorCircle τ l (W.val.val z).1) := by
  let E:=freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD
  obtain ⟨v,hz|hz⟩:=hz
  · have hr:=generatedCircleSetoid_mate τ k l next W.val z
    rw [hz] at hr
    rcases free_singleton_regular_circle_support τ k l next S C A D i j W b q hq
      hsingle hD hcircle v _ hr with h|h
    · exact ⟨v,Or.inl h⟩
    · exact ⟨E v,Or.inr h⟩
  · have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD (E.symm v)
    change W.val.val (freeOutgoingSlot τ k l b q (E.symm v))=freeIncomingSlot τ k l b q (E (E.symm v)) at hm
    rw [E.apply_symm_apply,freeIncomingSlot_eq_preceding τ k l b q hq] at hm
    have hr:=generatedCircleSetoid_mate τ k l next W.val (freeOutgoingSlot τ k l b q (E.symm v))
    rw [hm,gramEdgeRightSlot_circle,freeOutgoingSlot_circle] at hr
    have hz':=(generatedCircleSetoid τ k l next W.val).trans
      (generatedCircleSetoid_mate τ k l next W.val z) (by simpa only [hz] using hr)
    rcases free_singleton_regular_circle_support τ k l next S C A D i j W b q hq
      hsingle hD hcircle (E.symm v) _ hz' with h|h
    · exact ⟨E.symm v,Or.inl h⟩
    · exact ⟨E (E.symm v),Or.inr h⟩
end Actual

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_identification` -/

section

/-! # A singleton generated Gram-circle pair is an actual one-edge loop

Each physical circle has its two original first-Hermite slots. If its
GENERATED class has no other physical representative, their Wick mate is
forced. The four-slot edge is closed, its endpoint sample classes agree,
and its coordinate classes avoid every original source and trace circle.
No sample-class exclusion or numerical singleton is imposed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (P : RawPairing τ k l) (b : B) (e : Fin (l b))
  (hs : ∀ u : Fin 2, ∀ x : PhysicalCircle τ l,
    (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩)) →
      x=Sum.inr (Sum.inr ⟨b,e,u⟩))

include hs

 omit [Fintype B] in
 theorem free_loop_left_mate (u : Fin 2) :
    P.val (freeOutgoingSlot τ k l b e u)=gramEdgeRightSlot τ k l b e u := by
  have hc:=generatedCircleSetoid_mate τ k l next P (freeOutgoingSlot τ k l b e u)
  rw [freeOutgoingSlot_circle] at hc
  have hh:=hs u _ hc
  rcases gramPhysicalCircle_slots τ k l b e u _ hh with hm|hm
  · exact False.elim (P.property.2 _ (congrArg
      (fun z : GlobalSlots (productDegree τ k l) => z.1) hm))
  · exact hm

 omit [Fintype B] in
 theorem free_loop_right_mate (u : Fin 2) :
    P.val (gramEdgeRightSlot τ k l b e u)=freeOutgoingSlot τ k l b e u := by
  have h:=P.property.1 (freeOutgoingSlot τ k l b e u)
  rw [free_loop_left_mate τ k l next P b e hs u] at h
  exact h

 omit [Fintype B] in
 theorem free_loop_endpoint_rows_related :
    (generatedRowSetoid τ k l P).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,e.succ⟩) := by
  have h:=generatedRowSetoid_mate τ k l P (freeOutgoingSlot τ k l b e 0)
  rw [free_loop_left_mate τ k l next P b e hs 0,
    gramEdgeRightSlot_row,freeOutgoingSlot_row] at h
  exact (generatedRowSetoid τ k l P).symm h

 theorem free_loop_circle_not_protected (u : Fin 2) :
    Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inr ⟨b,e,u⟩))∉
      protectedGeneratedCircles τ k l next P := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨b',c⟩,_,hc⟩:=Finset.mem_image.mp h
    have hh:=hs u (Sum.inl ⟨b',c⟩) (Quotient.exact hc)
    cases hh
  · obtain ⟨⟨b',c⟩,_,hc⟩:=Finset.mem_image.mp h
    have hh:=hs u (Sum.inr (Sum.inl (b',c))) (Quotient.exact hc)
    cases hh

 omit [Fintype B] in
 theorem free_loop_physical_circle_mate (u : Fin 2)
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    factorCircle τ l (P.val z).1=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  apply hs u
  have h:=generatedCircleSetoid_mate τ k l next P z
  simpa only [hz] using h

omit [Fintype B] in
/-- All four original factors on the literal loop edge are mate closed. -/
 theorem free_loop_edge_mate_closed (z : GlobalSlots (productDegree τ k l))
    (hz : ∃ u : Fin 2, factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    ∃ u : Fin 2, factorCircle τ l (P.val z).1=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  obtain ⟨u,hu⟩:=hz
  exact ⟨u,free_loop_physical_circle_mate τ k l next P b e hs u z hu⟩
end Fixed

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
