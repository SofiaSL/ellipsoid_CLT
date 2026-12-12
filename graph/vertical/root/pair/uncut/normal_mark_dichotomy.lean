import graph.vertical.root.pair.normal.endcap_unique_h2
import graph.vertical.root.pair.normal.h2_factor_alignment

/-!
# Normal mark dichotomy

This module collects the following parts, each in its own section:

- `endcap_circle_two`: An uncut nonzero-sector free endcap has a genuine two-circle fiber
- `normal_mark_dichotomy`: A normal uncut root either transports one H₂ factor or pays a boundary
-/

/-! ## `endcap_circle_two` -/

section

/-! # An uncut nonzero-sector free endcap has a genuine two-circle fiber

Normal generated row support and uncut propagation leave only the active
mark and one coordinate of the literal last Gram edge. Properness of that
edge distinguishes its two coordinate ports. The mate-generated relation
preserves this actual pair of physical circles, including inactive ghosts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]
section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hshape hanchor

 theorem uncut_endcap_circle_support_two (b : B) (hk : k b≠0)
    (e : Fin (l b)) (u : Fin 2) (helast : e.val+1=l b) (hD : (D b e).1≠(D b e).2)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
    (hG : Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨b,e,u⟩))=
      Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)) :
    (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (activeMarkedPhysicalCircle τ l k b))).card=2 := by
  let r:=pretraceCircleSetoid τ k l W.val
  let M:=activeMarkedPhysicalCircle τ l k b
  let G : PhysicalCircle τ l:=Sum.inr (Sum.inr ⟨b,e,u⟩)
  let K:=Quotient.mk r M
  have hKu : ¬HasCircleRowCut τ l k W.val K:=huncut
  let z:=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) 0
  have hz : factorCircle τ l z.1=M:=activeMarkedFactor_circle τ l k b
  have hGun : ¬HasCircleRowCut τ l k W.val (Quotient.mk r G):=by rw [hG];exact huncut
  have hslot (w : GlobalSlots (productDegree τ k l))
      (hw : Quotient.mk r (factorCircle τ l w.1)=K) : factorCircle τ l w.1=M ∨factorCircle τ l w.1=G := by
    have hr : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l w.1)=ghostRootClass τ l k W.val b:=by
      have hh:=uncutCircleClass_original_slot_row_eq τ l k hshape W.val K huncut w z hw
        (congrArg (Quotient.mk r) hz)
      simpa only [z,NormalMarkedGram.markSlot_row,ghostRootClass] using hh
    have hhi:=originalFactorDegree_le_two τ k l hshape w.1
    have hlo : 0< productDegree τ k l w.1:=lt_of_le_of_lt (Nat.zero_le _) w.2.isLt
    by_cases h2 : productDegree τ k l w.1=2
    · have hf:=normalLastRoot_degree_two_factor_eq_active τ l k hshape W.val b hk e u helast hnormal hGun w.1 h2 hr
      exact Or.inl ((congrArg (factorCircle τ l) hf).trans (activeMarkedFactor_circle τ l k b))
    · have h1 : productDegree τ k l w.1=1:=by omega
      cases hc : factorCircle τ l w.1 with
      | inl c=>
        rcases c with ⟨a,c⟩
        have hcut:=protectedSourceH1_hasCircleRowCut τ k l S C A D i j W hshape hanchor w.1 h1 a c hc
        have he:=(congrArg (Quotient.mk r) hc).symm.trans hw
        exact (hKu (he ▸hcut)).elim
      | inr c=>cases c with
        | inl c=>
          rcases c with ⟨a,v⟩
          have hcut:=outerCircle_hasCircleRowCut τ l k W.val a v
          have he:=(congrArg (Quotient.mk r) hc).symm.trans hw
          exact (hKu (he ▸hcut)).elim
        | inr c=>
          rcases c with ⟨a,f,v⟩
          have he:=(congrArg (Quotient.mk r) hc).symm.trans hw
          have hu : ¬HasCircleRowCut τ l k W.val (Quotient.mk r (Sum.inr (Sum.inr ⟨a,f,v⟩))):=by
            intro h;exact hKu (he ▸h)
          obtain ⟨ha,hflast⟩:=normalRoot_uncutGramCircle_last τ l k hshape W.val b hnormal a f v hu w hc hr
          subst a
          have hfe : f=e:=Fin.ext (by omega)
          subst f
          have hnum:=pretraceCircleSetoid_le_numeric τ k l S C A D i j W (Quotient.exact (he.trans hG.symm))
          have hve : v=u:=by
            fin_cases v <;> fin_cases u <;> simp [circleLabel] at hnum ⊢
            · exact (hD hnum).elim
            · exact (hD hnum.symm).elim
          exact Or.inr (by rw [hve])
  let p (c : PhysicalCircle τ l):=c=M ∨c=G
  have hclosed (w : GlobalSlots (productDegree τ k l)) (hw : p (factorCircle τ l w.1)) :
      p (factorCircle τ l (W.val.val w).1) := by
    have hwK : Quotient.mk r (factorCircle τ l w.1)=K:=by
      rcases hw with hm|hg
      · rw [hm]
      · exact (congrArg (Quotient.mk r) hg).trans hG
    exact hslot (W.val.val w) ((Quotient.sound (pretraceCircleSetoid_mate τ k l W.val w)).trans hwK)
  have hker : r≤ Setoid.ker p := by
    apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | mate w=>
      apply propext
      constructor
      · intro h
        have hh:=hclosed (W.val.val w) h
        rw [W.val.property.1] at hh
        exact hh
      · exact hclosed w
  have hsub : quotientPhysicalSupport r K⊆({M,G} : Finset (PhysicalCircle τ l)) := by
    intro c hc
    have hr:=Quotient.exact (Finset.mem_filter.mp hc).2
    have he:=hker hr
    have hp : p c:=(Iff.of_eq he).mpr (Or.inl rfl)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hp
  have hMG : M≠G:=by
    intro h
    dsimp only [M,G,activeMarkedPhysicalCircle,NormalMarkedGram.markCircle] at h
    cases h
  have hback : ({M,G} : Finset (PhysicalCircle τ l))⊆quotientPhysicalSupport r K := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have hc' : c=G:=Finset.mem_singleton.mp hc
      subst c
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG⟩
  rw [Finset.Subset.antisymm hsub hback,Finset.card_pair hMG]
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `normal_mark_dichotomy` -/

section

/-! # A normal uncut root either transports one H₂ factor or pays a boundary

This dichotomy is on the unchanged original pairing. Both actual mark ports
align with one real H₂ receiver outside the actual H₁ event. In the other
case a genuine last-edge free endcap has both endpoint rows in the normal
root class, so one of its two literal source boundary circle classes has
at least three physical representatives.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem normal_uncut_active_mark_aligned_or_boundary
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b))) :
    (∃g : ProductFactor τ l,productDegree τ k l g=2 ∧
      g≠NormalMarkedGram.markFactor τ l b (activeMarkedPort k b) ∧
      ∀u : Fin 2,(W.val.val (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
        (activeMarkedFactor_degree_two τ l k b) u)).1=g) ∨
    (∃v : Fin 2,3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (NormalMarkedGram.boundaryCircle τ l b v))).card) := by
  let f:=NormalMarkedGram.markFactor τ l b (activeMarkedPort k b)
  have hf : productDegree τ k l f=2:=activeMarkedFactor_degree_two τ l k b
  by_cases hbad : H2AnyH1Receiver τ k l W.val f hf
  · obtain ⟨u,hu⟩:=hbad
    have hu' : productDegree τ k l (W.val.val (NormalMarkedGram.markSlot τ k l b
        (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) u)).1=1:=hu
    obtain ⟨e,v,he,hm⟩:=uncut_normal_mark_h1_receiver_same_copy_last τ k l S C A D i j W hshape hanchor b u hnormal huncut hu'
    let z:=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) u
    have hcircle : factorCircle τ l (W.val.val z).1=Sum.inr (Sum.inr ⟨b,e,v⟩):=by
      rcases hm with hm|hm
      · rw [hm,freeOutgoingSlot_circle]
      · rw [hm,gramEdgeRightSlot_circle]
    have hG : Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨b,e,v⟩))=
        Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b):=by
      have hh:=Quotient.sound (pretraceCircleSetoid_mate τ k l W.val z)
      rw [hcircle] at hh
      exact hh.trans (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) (activeMarkedFactor_circle τ l k b))
    have hGun : ¬HasCircleRowCut τ l k W.val
        (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨b,e,v⟩))):=by
      rw [hG]
      exact huncut
    have he' : e.succ=Fin.last (l b):=Fin.ext he
    have hr : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.succ⟩) (Sum.inr ⟨b,Fin.last (l b)⟩):=by
      rw [he']
    have hl : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,Fin.last (l b)⟩):=by
      apply Quotient.exact
      exact (uncutGramCircle_endpoint_row_eq τ l k hshape W.val b e v hGun).trans (Quotient.sound hr)
    have hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
        (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))).card=2:=by
      have hs : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
          ghostRootClass τ l k W.val b}=
          (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (ghostRootClass τ l k W.val b)).card:=by
        simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,Finset.card_filter]
      exact hs.symm.trans hnormal
    exact Or.inr (NormalMarkedGram.endcap_forces_boundary_continuation τ k l S C A D i j W b
      (hshape b) hanchor e he hl hr hrow)
  · have hrow : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
        Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l f)}=2:=by
      simpa only [f,activeMarkedFactor_row,ghostRootClass] using hnormal
    obtain ⟨g,hg,hne,hall⟩:=normal_h2_whole_factor_alignment τ k l S C A D i j W hshape f hf hrow hbad
    exact Or.inl ⟨g,hg,hne,fun u=>hall u⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
