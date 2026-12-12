import graph.offdiag.gram.clean.coordinate_classes
import graph.offdiag.gram.minimal
import Mathlib.Data.Fintype.CardEmbedding

/-! # Exact finite-label factorization at positive Gram deficit

The clean factors are independent unequal ordered color pairs. The other
factor retains the literal proper-color condition on the actual dirty
coordinate classes. No falling-factorial or coefficient triangle estimate
is used in this equivalence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance cleanColorQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- This is the actual induced dirty coloring condition, on every original
edge whose two coordinate classes lie in the dirty domain. -/
noncomputable def GramDirtyCoordinateClassLabels {k : ℕ} (p : GramWickPattern k) (d : ℕ) :=
  {c : GramDirtyCoordinateClass p → Fin d // ∀ (e : Fin k)
    (h0 : Quotient.mk p.coordinate (e,0)∈gramDirtyCoordinateClasses p)
    (h1 : Quotient.mk p.coordinate (e,1)∈gramDirtyCoordinateClasses p),
    c ⟨Quotient.mk p.coordinate (e,0),h0⟩≠c ⟨Quotient.mk p.coordinate (e,1),h1⟩}

def gramCoordinateClassSum {k : ℕ} (p : GramWickPattern k) :
    GramCleanCoordinatePort p⊕GramDirtyCoordinateClass p → Quotient p.coordinate :=
  Sum.elim (gramCleanCoordinateClass p) Subtype.val

noncomputable def gramCoordinateClassSumEquiv {k : ℕ} (p : GramWickPattern k) :
    (GramCleanCoordinatePort p⊕GramDirtyCoordinateClass p)≃Quotient p.coordinate :=
  Equiv.ofBijective (gramCoordinateClassSum p) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (gramCleanCoordinateClass_injective p h)
        | inr b =>
          exact False.elim ((mem_gramDirtyCoordinateClasses p b.val).mp b.property
            ((mem_gramCleanCoordinateClasses p b.val).mpr ⟨a,h⟩))
      | inr a =>
        cases b with
        | inl b =>
          exact False.elim ((mem_gramDirtyCoordinateClasses p a.val).mp a.property
            ((mem_gramCleanCoordinateClasses p a.val).mpr ⟨b,h.symm⟩))
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro C
      by_cases hc : C∈gramCleanCoordinateClasses p
      · obtain ⟨a,ha⟩ := (mem_gramCleanCoordinateClasses p C).mp hc
        exact ⟨Sum.inl a,ha⟩
      · exact ⟨Sum.inr ⟨C,(mem_gramDirtyCoordinateClasses p C).mpr hc⟩,rfl⟩)

noncomputable def gramAssembleCoordinateColors {k d : ℕ} (p : GramWickPattern k)
    (c : gramCleanAnchorEdges p → (Fin 2↪Fin d)) (r : GramDirtyCoordinateClassLabels p d) :
    Quotient p.coordinate → Fin d :=
  fun C => match (gramCoordinateClassSumEquiv p).symm C with
    | .inl a => c a.1 a.2
    | .inr D => r.val D

theorem gramAssembleCoordinateColors_clean {k d : ℕ} (p : GramWickPattern k)
    (c : gramCleanAnchorEdges p → (Fin 2↪Fin d)) (r : GramDirtyCoordinateClassLabels p d)
    (a : GramCleanCoordinatePort p) :
    gramAssembleCoordinateColors p c r (gramCleanCoordinateClass p a)=c a.1 a.2 := by
  change (match (gramCoordinateClassSumEquiv p).symm
      ((gramCoordinateClassSumEquiv p) (.inl a)) with
      | .inl b => c b.1 b.2 | .inr D => r.val D)=_
  rw [Equiv.symm_apply_apply]

theorem gramAssembleCoordinateColors_dirty {k d : ℕ} (p : GramWickPattern k)
    (c : gramCleanAnchorEdges p → (Fin 2↪Fin d)) (r : GramDirtyCoordinateClassLabels p d)
    (D : GramDirtyCoordinateClass p) :
    gramAssembleCoordinateColors p c r D.val=r.val D := by
  change (match (gramCoordinateClassSumEquiv p).symm
      ((gramCoordinateClassSumEquiv p) (.inr D)) with
      | .inl b => c b.1 b.2 | .inr E => r.val E)=_
  rw [Equiv.symm_apply_apply]

noncomputable def gramCleanPairLabels {k d : ℕ} (p : GramWickPattern k)
    (c : GramCoordinateClassLabels p d) (e : gramCleanAnchorEdges p) : Fin 2↪Fin d where
  toFun u := c.val (Quotient.mk p.coordinate (e.val,u))
  inj' := by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (c.property e.val h)
    · exact False.elim (c.property e.val h.symm)
    · rfl

noncomputable def gramDirtyPairLabels {k d : ℕ} (p : GramWickPattern k)
    (c : GramCoordinateClassLabels p d) : GramDirtyCoordinateClassLabels p d :=
  ⟨fun D => c.val D.val,fun e _ _ => c.property e⟩

theorem gramAssembleCoordinateColors_proper {k d : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (c : gramCleanAnchorEdges p → (Fin 2↪Fin d))
    (r : GramDirtyCoordinateClassLabels p d) (b : Fin k) :
    gramAssembleCoordinateColors p c r (Quotient.mk p.coordinate (b,0))≠
      gramAssembleCoordinateColors p c r (Quotient.mk p.coordinate (b,1)) := by
  rcases gramCoordinateConflict_clean_or_dirty p W b with ⟨e,he⟩|⟨h0,h1⟩
  · have hb0 : Quotient.mk p.coordinate (b,0)∈
        ({Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} :
          Finset (Quotient p.coordinate)) := by rw [←he];simp
    have hb1 : Quotient.mk p.coordinate (b,1)∈
        ({Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} :
          Finset (Quotient p.coordinate)) := by rw [←he];simp
    have hn : Quotient.mk p.coordinate (b,0)≠Quotient.mk p.coordinate (b,1) :=
      fun h => p.coordinate_distinct b (Quotient.exact h)
    have hc : gramAssembleCoordinateColors p c r (Quotient.mk p.coordinate (e.val,0))≠
        gramAssembleCoordinateColors p c r (Quotient.mk p.coordinate (e.val,1)) := by
      rw [show Quotient.mk p.coordinate (e.val,0)=gramCleanCoordinateClass p (e,0) from rfl,
        show Quotient.mk p.coordinate (e.val,1)=gramCleanCoordinateClass p (e,1) from rfl,
        gramAssembleCoordinateColors_clean,gramAssembleCoordinateColors_clean]
      exact (c e).injective.ne (by decide : (0 : Fin 2)≠1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb0 hb1
    rcases hb0 with h0|h0 <;> rcases hb1 with h1|h1
    · exact False.elim (hn (h0.trans h1.symm))
    · rw [h0,h1];exact hc
    · rw [h0,h1];exact hc.symm
    · exact False.elim (hn (h0.trans h1.symm))
  · have h0' := gramAssembleCoordinateColors_dirty p c r ⟨_,h0⟩
    have h1' := gramAssembleCoordinateColors_dirty p c r ⟨_,h1⟩
    rw [h0',h1']
    exact r.property b h0 h1

/-- Exact independent clean ordered-pair factors times the true dirty
coloring space, with the original finite coordinate pool unchanged. -/
noncomputable def gramCleanDirtyCoordinateColorEquiv {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    GramCoordinateClassLabels p d≃
      (gramCleanAnchorEdges p → (Fin 2↪Fin d))×GramDirtyCoordinateClassLabels p d where
  toFun c := (gramCleanPairLabels p c,gramDirtyPairLabels p c)
  invFun z := ⟨gramAssembleCoordinateColors p z.1 z.2,
    gramAssembleCoordinateColors_proper p W z.1 z.2⟩
  left_inv c := by
    apply Subtype.ext
    funext C
    obtain ⟨z,rfl⟩ := (gramCoordinateClassSumEquiv p).surjective C
    cases z with
    | inl a =>
      change gramAssembleCoordinateColors p _ _ (gramCleanCoordinateClass p a)=_
      rw [gramAssembleCoordinateColors_clean]
      rfl
    | inr D =>
      change gramAssembleCoordinateColors p _ _ D.val=_
      rw [gramAssembleCoordinateColors_dirty]
      rfl
  right_inv z := by
    apply Prod.ext
    · funext e
      apply Function.Embedding.ext
      intro u
      change gramAssembleCoordinateColors p z.1 z.2 (gramCleanCoordinateClass p (e,u))=_
      exact gramAssembleCoordinateColors_clean p z.1 z.2 (e,u)
    · apply Subtype.ext
      funext D
      exact gramAssembleCoordinateColors_dirty p z.1 z.2 D

theorem gramCoordinateClassLabels_card_clean_dirty {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Nat.card (GramCoordinateClassLabels p d)=
      (d.descFactorial 2)^(gramCleanAnchorEdges p).card*
        Nat.card (GramDirtyCoordinateClassLabels p d) := by
  rw [Nat.card_congr (gramCleanDirtyCoordinateColorEquiv p W),Nat.card_prod,Nat.card_fun]
  congr 1
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

theorem gramDirtyCoordinateClassLabels_card_le {k d : ℕ} (p : GramWickPattern k) :
    Nat.card (GramDirtyCoordinateClassLabels p d)≤ d^(gramDirtyCoordinateClasses p).card := by
  calc
    _≤ Nat.card (GramDirtyCoordinateClass p → Fin d) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _=_ := by simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

end EllipsoidFitting.Graph.CompressedLiftGram
