import graph.offdiag.gram.intrinsic.damaged_incidence
import graph.offdiag.gram.minimal
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Fixed block colors

This module collects the following parts, each in its own section:

- `coordinate_labels`: Exact finite-label factorization at positive Gram deficit
- `fixed_block_colors`: Fixing one actual intrinsic clean coordinate pair
-/

/-! ## `coordinate_labels` -/

section

/-! # Exact finite-label factorization at positive Gram deficit

The clean factors are independent unequal ordered color pairs. The other
factor retains the literal proper-color condition on the actual dirty
coordinate classes. No falling-factorial or coefficient triangle estimate
is used in this equivalence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance intrinsicColorQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramIntrinsicCleanCoordinatePort {k : ℕ} (p : GramWickPattern k) :=
  GramIntrinsicCleanBlocks p×Fin 2

abbrev GramIntrinsicDirtyCoordinateClass {k : ℕ} (p : GramWickPattern k) :=
  ↥(gramIntrinsicDirtyCoordinateClasses p)

/-- This ordering is used only for a finite coloring equivalence; no cyclic
compatibility of the arbitrary ordering is assumed. -/
noncomputable def gramIntrinsicBlockPortEquiv {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) : Fin 2 ≃ ↥B.val :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using B.property.1)).symm

noncomputable def gramIntrinsicCleanPortClass {k : ℕ} (p : GramWickPattern k)
    (a : GramIntrinsicCleanCoordinatePort p) : Quotient p.coordinate :=
  (gramIntrinsicBlockPortEquiv p a.1 a.2).val

theorem gramIntrinsicCleanPortClass_mem {k : ℕ} (p : GramWickPattern k)
    (a : GramIntrinsicCleanCoordinatePort p) : gramIntrinsicCleanPortClass p a∈a.1.val :=
  (gramIntrinsicBlockPortEquiv p a.1 a.2).property

theorem gramIntrinsicCleanPortClass_injective {k : ℕ} (p : GramWickPattern k) :
    Function.Injective (gramIntrinsicCleanPortClass p) := by
  rintro ⟨B,u⟩ ⟨D,v⟩ h
  have hB := gramIntrinsicCleanPortClass_mem p (B,u)
  have hD := gramIntrinsicCleanPortClass_mem p (D,v)
  have hD' : gramIntrinsicCleanPortClass p (B,u)∈D.val := by rw [h];exact hD
  have hBD : B=D := gramIntrinsicCleanBlock_eq_of_common_class p B D _ hB hD'
  subst D
  have huv : u=v := (gramIntrinsicBlockPortEquiv p B).injective (Subtype.ext h)
  subst v
  rfl

theorem mem_gramIntrinsicCleanPortClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : C∈gramIntrinsicCleanCoordinateClasses p ↔
      ∃ a : GramIntrinsicCleanCoordinatePort p,gramIntrinsicCleanPortClass p a=C := by
  rw [mem_gramIntrinsicCleanCoordinateClasses]
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨u,hu⟩ := (gramIntrinsicBlockPortEquiv p B).surjective ⟨C,hB⟩
    exact ⟨(B,u),congrArg Subtype.val hu⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.1,gramIntrinsicCleanPortClass_mem p a⟩

/-- This is the actual induced dirty coloring condition, on every original
edge whose two coordinate classes lie in the dirty domain. -/
noncomputable def GramIntrinsicDirtyCoordinateClassLabels {k : ℕ} (p : GramWickPattern k) (d : ℕ) :=
  {c : GramIntrinsicDirtyCoordinateClass p → Fin d // ∀ (e : Fin k)
    (h0 : Quotient.mk p.coordinate (e,0)∈gramIntrinsicDirtyCoordinateClasses p)
    (h1 : Quotient.mk p.coordinate (e,1)∈gramIntrinsicDirtyCoordinateClasses p),
    c ⟨Quotient.mk p.coordinate (e,0),h0⟩≠c ⟨Quotient.mk p.coordinate (e,1),h1⟩}

noncomputable def gramIntrinsicCoordinateClassSum {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCleanCoordinatePort p⊕GramIntrinsicDirtyCoordinateClass p → Quotient p.coordinate :=
  Sum.elim (gramIntrinsicCleanPortClass p) Subtype.val

noncomputable def gramIntrinsicCoordinateClassSumEquiv {k : ℕ} (p : GramWickPattern k) :
    (GramIntrinsicCleanCoordinatePort p⊕GramIntrinsicDirtyCoordinateClass p)≃Quotient p.coordinate :=
  Equiv.ofBijective (gramIntrinsicCoordinateClassSum p) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (gramIntrinsicCleanPortClass_injective p h)
        | inr b =>
          exact False.elim ((mem_gramIntrinsicDirtyCoordinateClasses p b.val).mp b.property
            ((mem_gramIntrinsicCleanPortClasses p b.val).mpr ⟨a,h⟩))
      | inr a =>
        cases b with
        | inl b =>
          exact False.elim ((mem_gramIntrinsicDirtyCoordinateClasses p a.val).mp a.property
            ((mem_gramIntrinsicCleanPortClasses p a.val).mpr ⟨b,h.symm⟩))
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro C
      by_cases hc : C∈gramIntrinsicCleanCoordinateClasses p
      · obtain ⟨a,ha⟩ := (mem_gramIntrinsicCleanPortClasses p C).mp hc
        exact ⟨Sum.inl a,ha⟩
      · exact ⟨Sum.inr ⟨C,(mem_gramIntrinsicDirtyCoordinateClasses p C).mpr hc⟩,rfl⟩)

noncomputable def gramAssembleIntrinsicCoordinateColors {k d : ℕ} (p : GramWickPattern k)
    (c : GramIntrinsicCleanBlocks p → (Fin 2↪Fin d)) (r : GramIntrinsicDirtyCoordinateClassLabels p d) :
    Quotient p.coordinate → Fin d :=
  fun C => match (gramIntrinsicCoordinateClassSumEquiv p).symm C with
    | .inl a => c a.1 a.2
    | .inr D => r.val D

theorem gramAssembleIntrinsicCoordinateColors_clean {k d : ℕ} (p : GramWickPattern k)
    (c : GramIntrinsicCleanBlocks p → (Fin 2↪Fin d)) (r : GramIntrinsicDirtyCoordinateClassLabels p d)
    (a : GramIntrinsicCleanCoordinatePort p) :
    gramAssembleIntrinsicCoordinateColors p c r (gramIntrinsicCleanPortClass p a)=c a.1 a.2 := by
  change (match (gramIntrinsicCoordinateClassSumEquiv p).symm
      ((gramIntrinsicCoordinateClassSumEquiv p) (.inl a)) with
      | .inl b => c b.1 b.2 | .inr D => r.val D)=_
  rw [Equiv.symm_apply_apply]

theorem gramAssembleIntrinsicCoordinateColors_dirty {k d : ℕ} (p : GramWickPattern k)
    (c : GramIntrinsicCleanBlocks p → (Fin 2↪Fin d)) (r : GramIntrinsicDirtyCoordinateClassLabels p d)
    (D : GramIntrinsicDirtyCoordinateClass p) :
    gramAssembleIntrinsicCoordinateColors p c r D.val=r.val D := by
  change (match (gramIntrinsicCoordinateClassSumEquiv p).symm
      ((gramIntrinsicCoordinateClassSumEquiv p) (.inr D)) with
      | .inl b => c b.1 b.2 | .inr E => r.val E)=_
  rw [Equiv.symm_apply_apply]

theorem gramIntrinsicColorLabels_injective_block {k d : ℕ} (p : GramWickPattern k)
    (c : GramCoordinateClassLabels p d) (B : GramIntrinsicCleanBlocks p) :
    Function.Injective (fun C : ↥B.val => c.val C.val) := by
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty p B
  have hpair := gramIntrinsicCleanBlock_edge_pair p B e he
  intro C D h
  apply Subtype.ext
  have hC : C.val∈({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} : Finset _) := by
    simpa only [hpair] using C.property
  have hD : D.val∈({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} : Finset _) := by
    simpa only [hpair] using D.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at hC hD
  rcases hC with hC|hC <;> rcases hD with hD|hD
  · exact hC.trans hD.symm
  · exact False.elim (c.property e (by simpa only [hC,hD] using h))
  · exact False.elim (c.property e (by simpa only [hC,hD] using h.symm))
  · exact hC.trans hD.symm

noncomputable def gramIntrinsicCleanPairLabels {k d : ℕ} (p : GramWickPattern k)
    (c : GramCoordinateClassLabels p d) (B : GramIntrinsicCleanBlocks p) : Fin 2↪Fin d where
  toFun u := c.val (gramIntrinsicCleanPortClass p (B,u))
  inj' := by
    intro u v h
    apply (gramIntrinsicBlockPortEquiv p B).injective
    exact gramIntrinsicColorLabels_injective_block p c B h

noncomputable def gramIntrinsicDirtyPairLabels {k d : ℕ} (p : GramWickPattern k)
    (c : GramCoordinateClassLabels p d) : GramIntrinsicDirtyCoordinateClassLabels p d :=
  ⟨fun D => c.val D.val,fun e _ _ => c.property e⟩

theorem gramAssembleIntrinsicCoordinateColors_proper {k d : ℕ} (p : GramWickPattern k)
    (c : GramIntrinsicCleanBlocks p → (Fin 2↪Fin d))
    (r : GramIntrinsicDirtyCoordinateClassLabels p d) (b : Fin k) :
    gramAssembleIntrinsicCoordinateColors p c r (Quotient.mk p.coordinate (b,0))≠
      gramAssembleIntrinsicCoordinateColors p c r (Quotient.mk p.coordinate (b,1)) := by
  rcases gramIntrinsicCoordinateConflict_clean_or_dirty p b with ⟨B,hB⟩|⟨h0,h1⟩
  · have h0 : Quotient.mk p.coordinate (b,0)∈B.val := by rw [←hB];simp
    have h1 : Quotient.mk p.coordinate (b,1)∈B.val := by rw [←hB];simp
    obtain ⟨u,hu⟩ := (gramIntrinsicBlockPortEquiv p B).surjective ⟨_,h0⟩
    obtain ⟨v,hv⟩ := (gramIntrinsicBlockPortEquiv p B).surjective ⟨_,h1⟩
    have hu' : gramIntrinsicCleanPortClass p (B,u)=Quotient.mk p.coordinate (b,0) :=
      congrArg Subtype.val hu
    have hv' : gramIntrinsicCleanPortClass p (B,v)=Quotient.mk p.coordinate (b,1) :=
      congrArg Subtype.val hv
    rw [←hu',←hv',gramAssembleIntrinsicCoordinateColors_clean,gramAssembleIntrinsicCoordinateColors_clean]
    intro h
    have huv := (c B).injective h
    have hh := hu'.symm.trans ((congrArg (fun z => gramIntrinsicCleanPortClass p (B,z)) huv).trans hv')
    exact p.coordinate_distinct b (Quotient.exact hh)
  · rw [gramAssembleIntrinsicCoordinateColors_dirty p c r ⟨_,h0⟩,
      gramAssembleIntrinsicCoordinateColors_dirty p c r ⟨_,h1⟩]
    exact r.property b h0 h1

/-- Exact independent clean ordered-pair factors times the true dirty
coloring space, with the original finite coordinate pool unchanged. -/
noncomputable def gramIntrinsicCleanDirtyCoordinateColorEquiv {k d : ℕ}
    (p : GramWickPattern k) :
    GramCoordinateClassLabels p d≃
      (GramIntrinsicCleanBlocks p → (Fin 2↪Fin d))×GramIntrinsicDirtyCoordinateClassLabels p d where
  toFun c := (gramIntrinsicCleanPairLabels p c,gramIntrinsicDirtyPairLabels p c)
  invFun z := ⟨gramAssembleIntrinsicCoordinateColors p z.1 z.2,
    gramAssembleIntrinsicCoordinateColors_proper p z.1 z.2⟩
  left_inv c := by
    apply Subtype.ext
    funext C
    obtain ⟨z,rfl⟩ := (gramIntrinsicCoordinateClassSumEquiv p).surjective C
    cases z with
    | inl a =>
      change gramAssembleIntrinsicCoordinateColors p _ _ (gramIntrinsicCleanPortClass p a)=_
      rw [gramAssembleIntrinsicCoordinateColors_clean]
      rfl
    | inr D =>
      change gramAssembleIntrinsicCoordinateColors p _ _ D.val=_
      rw [gramAssembleIntrinsicCoordinateColors_dirty]
      rfl
  right_inv z := by
    apply Prod.ext
    · funext e
      apply Function.Embedding.ext
      intro u
      change gramAssembleIntrinsicCoordinateColors p z.1 z.2 (gramIntrinsicCleanPortClass p (e,u))=_
      exact gramAssembleIntrinsicCoordinateColors_clean p z.1 z.2 (e,u)
    · apply Subtype.ext
      funext D
      exact gramAssembleIntrinsicCoordinateColors_dirty p z.1 z.2 D

theorem gramCoordinateClassLabels_card_intrinsic_clean_dirty {k d : ℕ}
    (p : GramWickPattern k) :
    Nat.card (GramCoordinateClassLabels p d)=
      (d.descFactorial 2)^Nat.card (GramIntrinsicCleanBlocks p)*
        Nat.card (GramIntrinsicDirtyCoordinateClassLabels p d) := by
  rw [Nat.card_congr (gramIntrinsicCleanDirtyCoordinateColorEquiv p),Nat.card_prod,Nat.card_fun]
  congr 1
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]

theorem gramIntrinsicDirtyCoordinateClassLabels_card_le {k d : ℕ} (p : GramWickPattern k) :
    Nat.card (GramIntrinsicDirtyCoordinateClassLabels p d)≤ d^(gramIntrinsicDirtyCoordinateClasses p).card := by
  calc
    _≤ Nat.card (GramIntrinsicDirtyCoordinateClass p → Fin d) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _=_ := by simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fixed_block_colors` -/

section

/-! # Fixing one actual intrinsic clean coordinate pair

Fixing one ordered unequal pair removes exactly that independent clean
factor. Other clean pairs and actual dirty propercolors remain arbitrary,
including all allowed numerical coincidences with the fixed pair.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
namespace IntrinsicFixedColorFiber

private def fixedProductEquiv {β γ : Type*} (b : β) :
    {z : β×γ // z.1=b} ≃ γ where
  toFun z := z.val.2
  invFun c := ⟨(b,c),rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl

noncomputable def fixedFunctionProductEquiv {α β γ : Type*} (a : α) (b : β) :
    {z : (α→β)×γ // z.1 a=b} ≃ ({x : α // x≠a}→β)×γ := by
  let E : ((α→β)×γ) ≃ β×(({x : α // x≠a}→β)×γ) :=
    (Equiv.prodCongr (Equiv.funSplitAt a β) (Equiv.refl γ)).trans (Equiv.prodAssoc _ _ _)
  exact (E.subtypeEquiv (p := fun z => z.1 a=b) (q := fun z => z.1=b)
    (fun _ => Iff.rfl)).trans (fixedProductEquiv b)

end IntrinsicFixedColorFiber

abbrev GramIntrinsicFixedBlockColors {k d : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin 2 ↪ Fin d) :=
  {L : GramCoordinateClassLabels p d // gramIntrinsicCleanPairLabels p L B=e}

/-- A genuine restriction/reassembly equivalence of the actual proper
color fiber, without inequalities between independent clean blocks. -/
noncomputable def gramIntrinsicFixedBlockColorsEquiv {k d : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin 2 ↪ Fin d) :
    GramIntrinsicFixedBlockColors p B e ≃
      ({D : GramIntrinsicCleanBlocks p // D≠B}→(Fin 2 ↪ Fin d))×
        GramIntrinsicDirtyCoordinateClassLabels p d :=
  ((gramIntrinsicCleanDirtyCoordinateColorEquiv p).subtypeEquiv
    (p := fun L => gramIntrinsicCleanPairLabels p L B=e)
    (q := fun z => z.1 B=e) (fun _ => Iff.rfl)).trans
      (IntrinsicFixedColorFiber.fixedFunctionProductEquiv B e)

theorem gramIntrinsicFixedBlockColors_card {k d : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin 2 ↪ Fin d) :
    Nat.card (GramIntrinsicFixedBlockColors p B e)=
      (d.descFactorial 2)^(Nat.card (GramIntrinsicCleanBlocks p)-1)*
        Nat.card (GramIntrinsicDirtyCoordinateClassLabels p d) := by
  rw [Nat.card_congr (gramIntrinsicFixedBlockColorsEquiv p B e),Nat.card_prod,Nat.card_fun]
  have hrest : Nat.card {D : GramIntrinsicCleanBlocks p // D≠B}=
      Nat.card (GramIntrinsicCleanBlocks p)-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun D : GramIntrinsicCleanBlocks p => D=B)]
    simp only [Fintype.card_subtype_eq,Nat.card_eq_fintype_card]
  rw [hrest]
  congr 1
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end
