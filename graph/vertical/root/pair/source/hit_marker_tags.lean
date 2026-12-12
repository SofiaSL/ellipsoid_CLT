import graph.vertical.root.pair.three_uncut_h2_rows
import graph.vertical.root.pair.protected.source_carriers
import graph.vertical.root.pair.clean.source
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.full_signed_family

/-!
# Hit marker tags

This module collects the following parts, each in its own section:

- `gram_boundary_charge`: Actual source-boundary classes paid by the free Euler excess
- `hit_marker_tags`: Retained source incidence is indexed by each strand's increasing hit enumeration. Its source-copy predicate uses the genuine terminal word on the same external Fin N; absolute unhit positions disappea
-/

/-! ## `gram_boundary_charge` -/

section

/-! # Actual source-boundary classes paid by the free Euler excess

Classes represented by an original Gram coordinate and by no outer trace
port have a genuine non-discovery anchor. Free circles and protected source
boundary classes consume disjoint anchors in the SAME original matching.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
variable {B : Type*} [Fintype B]

noncomputable def nonouterGramCoveredCircles (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Finset (Quotient (generatedCircleSetoid τ k l next P)):=by
  classical
  exact (Finset.univ.image (globalGramCircleClass τ k l next P)).filter
    (fun C=>∀x : B×Fin 2,Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl x))≠C)

 theorem mem_nonouterGramCoveredCircles (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (C : Quotient (generatedCircleSetoid τ k l next P)) :
    C∈nonouterGramCoveredCircles τ k l next P ↔
      (∃a : GramCircles l,globalGramCircleClass τ k l next P a=C) ∧
      (∀x : B×Fin 2,Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl x))≠C):=by
  classical
  simp only [nonouterGramCoveredCircles,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]

noncomputable def nonouterGramNonDiscoveryAnchor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (C : nonouterGramCoveredCircles τ k l next P) :
    {a : GramCircles l // (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ k l P).discoveryEdges}:=
  let hc:=(mem_nonouterGramCoveredCircles τ k l next P C.val).mp C.property
  ⟨Classical.choose (gram_circle_has_nonDiscovery_occurrence τ k l next P hports C.val hc.1 hc.2),
    (Classical.choose_spec (gram_circle_has_nonDiscovery_occurrence τ k l next P hports C.val hc.1 hc.2)).2⟩

 theorem nonouterGramNonDiscoveryAnchor_class (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports)
    (C : nonouterGramCoveredCircles τ k l next P) :
    globalGramCircleClass τ k l next P (nonouterGramNonDiscoveryAnchor τ k l next P hports C).val=C.val:=
  (Classical.choose_spec (gram_circle_has_nonDiscovery_occurrence τ k l next P hports C.val
    ((mem_nonouterGramCoveredCircles τ k l next P C.val).mp C.property).1
    ((mem_nonouterGramCoveredCircles τ k l next P C.val).mp C.property).2)).1

 theorem nonouterGramNonDiscoveryAnchor_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports) :
    Function.Injective (nonouterGramNonDiscoveryAnchor τ k l next P hports):=by
  intro C D h
  apply Subtype.ext
  have hh:=congrArg (fun a=>globalGramCircleClass τ k l next P a.val) h
  simpa only [nonouterGramNonDiscoveryAnchor_class] using hh

 theorem nonouterGramCoveredCircles_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    (nonouterGramCoveredCircles τ k l next P).card≤
      2*((∑b : B,l b)-(generatedAnchoredWalkSystem τ k l P).discoveryEdges.card):=by
  classical
  have hc : Nat.card {e : GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ k l P).discoveryEdges}=
      (∑b : B,l b)-(generatedAnchoredWalkSystem τ k l P).discoveryEdges.card:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun e : GlobalGramEdge l=>e∈(generatedAnchoredWalkSystem τ k l P).discoveryEdges)]
    simp only [GlobalGramEdge,Fintype.card_sigma,Fintype.card_fin]
    congr 1
    exact @Fintype.card_coe _ _
      (@Subtype.fintype (GlobalGramEdge l)
        (fun e=>e∈(generatedAnchoredWalkSystem τ k l P).discoveryEdges)
        (fun e=>Classical.propDecidable _) inferInstance)
  calc
    _=Nat.card (nonouterGramCoveredCircles τ k l next P):=by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _≤ Nat.card {a : GramCircles l // (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉
        (generatedAnchoredWalkSystem τ k l P).discoveryEdges}:=
      Nat.card_le_card_of_injective _ (nonouterGramNonDiscoveryAnchor_injective τ k l next P hports)
    _=Nat.card ({e : GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ k l P).discoveryEdges}×Fin 2):=
      Nat.card_congr (nonDiscoveryGramCoordinateEquiv τ k l P)
    _=_:=by rw [Nat.card_prod,hc,Nat.card_fin];omega

noncomputable def protectedGramBoundaryClasses (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Finset (Quotient (generatedCircleSetoid τ k l next P)):=by
  classical
  exact nonouterGramCoveredCircles τ k l next P ∩ protectedGeneratedCircles τ k l next P

 theorem free_circle_mem_nonouterGramCovered (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (C : Quotient (generatedCircleSetoid τ k l next P))
    (hC : C∉protectedGeneratedCircles τ k l next P) : C∈nonouterGramCoveredCircles τ k l next P:=by
  apply (mem_nonouterGramCoveredCircles τ k l next P C).mpr
  constructor
  · obtain ⟨b,e,u,h⟩:=unprotectedGeneratedCircle_free τ k l next P C hC
    exact ⟨⟨b,e,u⟩,h⟩
  · intro x hx
    apply hC
    rw [←hx]
    exact generatedOuterCircleClass_mem_protected τ k l next P x

 theorem protectedGramBoundaryClasses_le_freeEulerExcess (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    (protectedGramBoundaryClasses τ k l next P).card≤ generatedFreeEulerExcess τ k l next P:=by
  classical
  let F : Finset (Quotient (generatedCircleSetoid τ k l next P)):=
    Finset.univ\protectedGeneratedCircles τ k l next P
  have hF : F.card=generatedFreeCircleCount τ k l next P:=by
    dsimp only [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have h:=generatedCircleCount_protected_free τ k l next P
    dsimp only [generatedCircleCount] at h
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hd : Disjoint F (protectedGramBoundaryClasses τ k l next P):=by
    apply Finset.disjoint_left.mpr
    intro C hCF hCB
    exact (Finset.mem_sdiff.mp hCF).2 (Finset.mem_inter.mp hCB).2
  have hsub : F∪protectedGramBoundaryClasses τ k l next P⊆nonouterGramCoveredCircles τ k l next P:=by
    intro C hC
    rcases Finset.mem_union.mp hC with h|h
    · exact free_circle_mem_nonouterGramCovered τ k l next P C (Finset.mem_sdiff.mp h).2
    · exact (Finset.mem_inter.mp h).1
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hF] at hc
  have hb:=nonouterGramCoveredCircles_card_le τ k l next P hports
  have ht:=generatedFreeDiscoveryEdges_card τ k l P
  change (generatedAnchoredWalkSystem τ k l P).discoveryEdges.card=generatedFreeRowCount τ k l P at ht
  unfold generatedFreeEulerExcess
  omega

 theorem generatedClassDeficit_ge_boundaryCorrectedSource (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    generatedProtectedSourceDeficit τ k l next P+
      ((protectedGramBoundaryClasses τ k l next P).card : ℤ)≤ generatedClassDeficit τ k l next P:=by
  rw [generatedClassDeficit_protected_free τ k l next P hports]
  have hb : ((protectedGramBoundaryClasses τ k l next P).card : ℤ)≤
      (generatedFreeEulerExcess τ k l next P : ℤ):=Int.ofNat_le.mpr
    (protectedGramBoundaryClasses_le_freeEulerExcess τ k l next P hports)
  omega

noncomputable def boundaryResidualEulerExcess (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℕ:=
  generatedFreeEulerExcess τ k l next P-(protectedGramBoundaryClasses τ k l next P).card

 theorem generatedClassDeficit_sourceBoundary_residual (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    generatedClassDeficit τ k l next P=generatedProtectedSourceDeficit τ k l next P+
      ((protectedGramBoundaryClasses τ k l next P).card : ℤ)+
        (boundaryResidualEulerExcess τ k l next P : ℤ):=by
  rw [generatedClassDeficit_protected_free τ k l next P hports]
  unfold boundaryResidualEulerExcess
  rw [Nat.cast_sub (protectedGramBoundaryClasses_le_freeEulerExcess τ k l next P hports)]
  ring

 theorem generatedDimensionPower_sourceBoundary_residual (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    {d : ℕ} (hd : 0< d) :
    (d : ℝ)^(1-generatedClassDeficit τ k l next P)=
      (d : ℝ)^(1-generatedProtectedSourceDeficit τ k l next P)*
        (d : ℝ)⁻¹^((protectedGramBoundaryClasses τ k l next P).card)*
          (d : ℝ)⁻¹^(boundaryResidualEulerExcess τ k l next P):=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  rw [generatedClassDeficit_sourceBoundary_residual τ k l next P hports]
  have he : 1-(generatedProtectedSourceDeficit τ k l next P+
      ((protectedGramBoundaryClasses τ k l next P).card : ℤ)+
        (boundaryResidualEulerExcess τ k l next P : ℤ))=
      ((1-generatedProtectedSourceDeficit τ k l next P)+
        (-((protectedGramBoundaryClasses τ k l next P).card : ℤ)))+
          (-(boundaryResidualEulerExcess τ k l next P : ℤ)):=by ring
  rw [he,zpow_add₀ hd0,zpow_add₀ hd0,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,inv_pow]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `hit_marker_tags` -/

section

/-! Retained source incidence is indexed by each strand's increasing
hit enumeration. Its source-copy predicate uses the genuine terminal
word on the same external Fin N; absolute unhit positions disappear. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

theorem cleanRunSourceOccurs_terminal {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (b : B) :
    cleanRunSourceOccurs X i b↔cleanRunSourceOccurs (cleanStreamEquiv X).1.val i b := by
  unfold cleanRunSourceOccurs
  rw [cleanStreamEquiv_source X i,cleanStreamEquiv_target X i]

noncomputable def sourceHitUnitEquiv {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) (b : B) :
    {z : IntrinsicUnit X // z∈H∧cleanRunSourceOccurs X z.1 b} ≃
    {z : HitUnitIndex X H // cleanRunSourceOccurs (cleanStreamEquiv X).1.val z.1 b} where
  toFun z := ⟨(hitUnitIndexEquiv X H).symm ⟨z.val,z.property.1⟩,
    (cleanRunSourceOccurs_terminal X z.val.1 b).mp z.property.2⟩
  invFun z := ⟨(hitUnitIndexEquiv X H z.val).val,
    ⟨(hitUnitIndexEquiv X H z.val).property,
      (cleanRunSourceOccurs_terminal X z.val.1 b).mpr z.property⟩⟩
  left_inv z := Subtype.ext (congrArg (fun y : {w : IntrinsicUnit X //w∈H}=>y.val)
    ((hitUnitIndexEquiv X H).apply_symm_apply ⟨z.val,z.property.1⟩))
  right_inv z := Subtype.ext ((hitUnitIndexEquiv X H).symm_apply_apply z.val)

@[simp] theorem sourceHitUnitEquiv_strand {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) (b : B)
    (z : {z : IntrinsicUnit X // z∈H∧cleanRunSourceOccurs X z.1 b}) :
    (sourceHitUnitEquiv X H b z).val.1=z.val.1 := rfl

noncomputable def sourceHitCircleEquiv {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) (b : B) :
    {w : IntrinsicUnit X×Fin 2 // w.1∈H∧cleanRunSourceOccurs X w.1.1 b} ≃
    {w : HitUnitIndex X H×Fin 2 // cleanRunSourceOccurs (cleanStreamEquiv X).1.val w.1.1 b} where
  toFun w := ⟨((hitUnitIndexEquiv X H).symm ⟨w.val.1,w.property.1⟩,w.val.2),
    (cleanRunSourceOccurs_terminal X w.val.1.1 b).mp w.property.2⟩
  invFun w := ⟨((hitUnitIndexEquiv X H w.val.1).val,w.val.2),
    ⟨(hitUnitIndexEquiv X H w.val.1).property,
      (cleanRunSourceOccurs_terminal X w.val.1.1 b).mpr w.property⟩⟩
  left_inv w := Subtype.ext (Prod.ext (congrArg (fun y : {z : IntrinsicUnit X //z∈H}=>y.val)
    ((hitUnitIndexEquiv X H).apply_symm_apply ⟨w.val.1,w.property.1⟩)) rfl)
  right_inv w := Subtype.ext (Prod.ext ((hitUnitIndexEquiv X H).symm_apply_apply w.val.1) rfl)

@[simp] theorem sourceHitCircleEquiv_coordinate {σ : B→ FramedShape} {κ : B→ Fin 3} {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) (b : B)
    (w : {w : IntrinsicUnit X×Fin 2 // w.1∈H∧cleanRunSourceOccurs X w.1.1 b}) :
    (sourceHitCircleEquiv X H b w).val.2=w.val.2 := rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
