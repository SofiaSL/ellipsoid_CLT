import graph.offdiag.schur.gram.neighbor_transport
import graph.offdiag.schur.root.circle
import graph.vertical.initial.local.source
import graph.offdiag.schur.normal.h2_receiver

/-!
# Two h2 circles

This module collects the following parts, each in its own section:

- `circle_slots`: All original physical Schur circles have two genuine slots
- `two_h2_circles`: Two distinct genuine H₂ circles in every proper horizontal source
-/

/-! ## `circle_slots` -/

section

/-! # All original physical Schur circles have two genuine slots

The source boundary contribution is one actual H₁ color at the end of
the free walk, kept separate from the old source slot. This establishes
the full physical fiber before any numerical or generated-class merging.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
variable {I : Type*}

def sourceBoundaryCircle (σ : FramedShape) (u : Fin 2) : Fin (σ.interior+2):=
  ⟨u.val,by have h:=u.isLt;omega⟩

abbrev SourcePhysicalCircleSlots (σ : FramedShape) (c : Fin (σ.interior+2)):=
  SourceCircleSlots σ c ⊕ {u : Fin 2 // sourceBoundaryCircle σ u=c}

private theorem sourceBoundaryCircle_injective (σ : FramedShape) :
    Function.Injective (sourceBoundaryCircle σ):=by
  intro u v h
  exact Fin.ext (congrArg (fun c : Fin (σ.interior+2)=>c.val) h)

private theorem sourceBoundaryCircleFiber_card (σ : FramedShape) (c : Fin (σ.interior+2)) :
    Fintype.card {u : Fin 2 // sourceBoundaryCircle σ u=c}=if c.val<2 then 1 else 0:=by
  by_cases hc : c.val<2
  · rw [ite_eq_left hc]
    have he : Nonempty {u : Fin 2 // sourceBoundaryCircle σ u=c}:=
      ⟨⟨⟨c.val,hc⟩,Fin.ext rfl⟩⟩
    let : Nonempty {u : Fin 2 // sourceBoundaryCircle σ u=c}:=he
    let : Subsingleton {u : Fin 2 // sourceBoundaryCircle σ u=c}:=⟨by
      intro u v
      exact Subtype.ext (sourceBoundaryCircle_injective σ (u.property.trans v.property.symm))⟩
    simpa only [Nat.card_eq_fintype_card] using
      (Nat.card_unique (α:={u : Fin 2 // sourceBoundaryCircle σ u=c}))
  · rw [ite_eq_right hc]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    intro u
    have h:=congrArg (fun v : Fin (σ.interior+2)=>v.val) u.property
    have hu:=u.val.isLt
    change u.val.val=c.val at h
    omega

theorem sourcePhysicalCircleSlots_card (σ : FramedShape) (c : Fin (σ.interior+2))
    (hσ : ProperHorizontalShape σ) : Fintype.card (SourcePhysicalCircleSlots σ c)=2:=by
  rw [Fintype.card_sum,sourceCircleSlots_card_column,sourceBoundaryCircleFiber_card,
    horizontal_source_regularColumns hσ c,ite_eq_left c.isLt]
  split_ifs <;> omega

def sourcePhysicalCircleSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) :
    SourcePhysicalCircleSlots (τ b) c→ GlobalSlots (sectorDegree τ l s)
  | .inl z=>⟨.inl ⟨b,.inl (.inl (z.1,c))⟩,z.2⟩
  | .inr u=>⟨.inl ⟨b,.inl (.inr u.val)⟩,⟨0,by change 0<1;omega⟩⟩

@[simp] theorem sourcePhysicalCircleSlot_circle (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) (z : SourcePhysicalCircleSlots (τ b) c) :
    factorCircle τ l (sourcePhysicalCircleSlot τ l s b c z).1=.inl ⟨b,c⟩:=by
  cases z with
  | inl z=>rfl
  | inr u=>
    change (Sum.inl (⟨b,sourceBoundaryCircle (τ b) u.val⟩ : SourceCircles τ) : Circle τ l)=.inl ⟨b,c⟩
    exact congrArg (fun e : Fin ((τ b).interior+2)=>(Sum.inl (⟨b,e⟩ : SourceCircles τ) : Circle τ l)) u.property

theorem sourcePhysicalCircleSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) : Function.Injective (sourcePhysicalCircleSlot τ l s b c):=by
  intro z w h
  have hf:=congrArg Sigma.fst h
  cases z with
  | inl z=>cases w with
    | inr w=>cases hf
    | inl w=>
      rcases z with ⟨q,u⟩
      rcases w with ⟨r,v⟩
      have hq : q=r:=by
        have hr:=congrArg (factorRow τ l) hf
        exact Fin.ext (congrArg (fun r : Row τ l=>match r with | .inl a=>a.2.val | .inr _=>0) hr)
      subst r
      have hu : u=v:=Fin.ext (congrArg (fun a : GlobalSlots (sectorDegree τ l s)=>a.2.val) h)
      subst v
      rfl
  | inr z=>cases w with
    | inl w=>cases hf
    | inr w=>
      have hu : z.val=w.val:=by
        have hv:=congrArg (fun f : Factor τ l=>match f with
          | .inl ⟨_,.inl (.inr u)⟩=>u.val | _=>0) hf
        exact Fin.ext hv
      exact congrArg Sum.inr (Subtype.ext hu)

/-- Every actual old or newly added boundary slot is covered. -/
theorem sourcePhysicalCircleSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) (z : GlobalSlots (sectorDegree τ l s))
    (hz : factorCircle τ l z.1=.inl ⟨b,c⟩) :
    ∃u,sourcePhysicalCircleSlot τ l s b c u=z:=by
  have hb:=congrArg (circleCopy τ l) hz
  rw [circleCopy_factorCircle] at hb
  rcases z with ⟨f,t⟩
  cases f with
  | inr b'=>cases hz
  | inl f=>
    rcases f with ⟨b',f⟩
    change b'=b at hb
    subst b'
    cases f with
    | inr f=>cases hz
    | inl f=>cases f with
      | inl f=>
        rcases f with ⟨q,e⟩
        have he : e=c:=by
          exact Fin.ext (congrArg (fun v : Circle τ l=>match v with
            | .inl a=>a.2.val | .inr _=>0) hz)
        subst e
        exact ⟨.inl ⟨q,t⟩,rfl⟩
      | inr u=>
        have he : sourceBoundaryCircle (τ b) u=c:=by
          exact Fin.ext (congrArg (fun v : Circle τ l=>match v with
            | .inl a=>a.2.val | .inr _=>0) hz)
        refine ⟨.inr ⟨u,he⟩,freeSlot_ext _ _ rfl ?_⟩
        have ht:=t.isLt
        change t.val<1 at ht
        change 0=t.val
        omega

noncomputable def sourcePhysicalCircleSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) :
    SourcePhysicalCircleSlots (τ b) c≃
      {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inl ⟨b,c⟩}:=
  Equiv.ofBijective (fun z=>⟨sourcePhysicalCircleSlot τ l s b c z,
    sourcePhysicalCircleSlot_circle τ l s b c z⟩) (by
      constructor
      · intro u v h
        exact sourcePhysicalCircleSlot_injective τ l s b c (congrArg Subtype.val h)
      · intro z
        obtain ⟨u,hu⟩:=sourcePhysicalCircleSlot_covers τ l s b c z.val z.property
        exact ⟨u,Subtype.ext hu⟩)

theorem sourcePhysicalCircleFiber_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (c : Fin ((τ b).interior+2)) (hσ : ProperHorizontalShape (τ b)) :
    Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inl ⟨b,c⟩}=2:=by
  rw [←Nat.card_congr (sourcePhysicalCircleSlotsEquiv τ l s b c),Nat.card_eq_fintype_card,
    sourcePhysicalCircleSlots_card _ _ hσ]

/-- Exact two-slot physical geometry in the actual all-H₂ sector. -/
theorem physicalCircleFiber_card_two (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    Nat.card {z : GlobalSlots (sectorDegree τ l (fun _=>0)) // factorCircle τ l z.1=c}=2:=by
  cases c with
  | inl c=>exact sourcePhysicalCircleFiber_card τ l _ c.1 c.2 (hshape c.1)
  | inr c=>cases c with
    | inl c=>exact gramCircleSlots_card τ l _ c.1 c.2.1 c.2.2
    | inr b=>simpa only [VerticalDiagonalMixedRootWick.rootDegree,ite_true] using rootCircleSlots_card τ l (fun _=>0) b

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `two_h2_circles` -/

section

/-! # Two distinct genuine H₂ circles in every proper horizontal source

The source grammar has at least two encoded children. Each finite
encoded child has a terminal leaf and therefore an original index-two
incidence. Regular columns ensure these incidences occupy distinct
physical source circles. No normality or Wick-matching premise is used.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialRootedWick HorizontalSpaceSupport Quantitative

private theorem derivation_leafCount_pos (t : DerivationTree) : 0< t.leafCount:=by
  match t with
  | .node _ []=>simp [DerivationTree.leafCount]
  | .node l (u::us)=>
    have hu:=derivation_leafCount_pos u
    simp only [DerivationTree.leafCount,List.isEmpty_cons,Bool.false_eq_true,ite_false,
      List.map_cons,List.sum_cons]
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ (by simp)

private theorem encoded_secondCount_pos (t : DerivationTree) : 0<(Cactus.encode t).secondCount:=by
  have he:=Cactus.encode_indexTwoCount t
  change (Cactus.encode t).secondCount=t.leafCount at he
  rw [he]
  exact derivation_leafCount_pos t

theorem proper_horizontal_secondCount_ge_two {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) : 2≤σ.secondCount:=by
  obtain ⟨j,hj,ts,hp,rfl⟩:=hσ
  rw [FramedShape.chain_secondCount,List.map_ofFn,List.sum_ofFn]
  calc
    2≤ j:=hj
    _=∑_i : Fin j,1:=by simp
    _≤∑i : Fin j,(Cactus.encode (ts i)).secondCount:=by
      apply Finset.sum_le_sum
      intro i _
      exact encoded_secondCount_pos (ts i)

private theorem source_column_sum (σ : FramedShape) (c : Fin (σ.interior+2)) :
    (∑a : Fin σ.squares,σ.edge a c)=σ.column c:=by
  unfold FramedShape.column
  apply Finset.sum_congr rfl
  intro a _
  simp [FramedShape.value,a.isLt,c.isLt]

/-- A regular source column cannot carry two distinct H₂ factors. -/
theorem source_index_two_row_unique {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (q q' : Fin σ.squares) (c : Fin (σ.interior+2))
    (hq : σ.edge q c=2) (hq' : σ.edge q' c=2) : q=q':=by
  by_contra hn
  have hc:=source_index_ge_two_is_interior σ hσ q c (by omega)
  have hcol : σ.column c=2:=by
    rw [horizontal_source_regularColumns hσ c,ite_eq_right (by omega : ¬c.val<2),ite_eq_left c.isLt]
  have hm : q∈(Finset.univ : Finset (Fin σ.squares)).erase q':=
    Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
  have he:=Finset.add_sum_erase (Finset.univ : Finset (Fin σ.squares))
    (fun a=>σ.edge a c) (Finset.mem_univ q')
  have hl : σ.edge q c≤∑a∈(Finset.univ : Finset (Fin σ.squares)).erase q',σ.edge a c:=
    Finset.single_le_sum (f:=fun a : Fin σ.squares=>σ.edge a c) (fun a _=>Nat.zero_le _) hm
  rw [source_column_sum σ c,hcol,hq'] at he
  omega

/-- Literal old circle indices are retained, not an independent pair of
abstract H₂ decorations. -/
theorem proper_horizontal_exists_two_h2_circles {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) :
    ∃(q q' : Fin σ.squares)(c c' : Fin (σ.interior+2)),
      c≠c' ∧σ.edge q c=2 ∧σ.edge q' c'=2:=by
  let H : Finset (Fin σ.squares×Fin (σ.interior+2)):=
    Finset.univ.filter (fun f=>σ.edge f.1 f.2=2)
  have he : H.card=σ.secondCount:=by
    have hh:=Finset.sum_boole (R:=ℕ) (fun f : Fin σ.squares×Fin (σ.interior+2)=>σ.edge f.1 f.2=2)
      Finset.univ
    simpa only [H,FramedShape.secondCount,Fintype.sum_prod_type,Nat.cast_id] using hh.symm
  have hp : 1< H.card:=by rw [he];have h:=proper_horizontal_secondCount_ge_two hσ;omega
  obtain ⟨f,hf,g,hg,hfg⟩:=Finset.one_lt_card.mp hp
  have hf2 : σ.edge f.1 f.2=2:=(Finset.mem_filter.mp hf).2
  have hg2 : σ.edge g.1 g.2=2:=(Finset.mem_filter.mp hg).2
  refine ⟨f.1,g.1,f.2,g.2,?_,hf2,hg2⟩
  intro hc
  have hq:=source_index_two_row_unique hσ f.1 g.1 f.2 hf2 (by simpa only [hc] using hg2)
  exact hfg (Prod.ext hq hc)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
