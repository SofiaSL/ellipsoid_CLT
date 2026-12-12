import graph.offdiag.schur.stationary.source
import graph.vertical.root.pair.free.interval_local_pattern

/-!
# Right boundary

This module collects the following parts, each in its own section:

- `source_label_product`: Exact admissible label product under a genuine leading insertion. The old source injections and all unrelated numerical coincidences are retained; only the two coordinate ports of each fresh Gram fact
- `source_rooted_product`: Exact independent local leading-label factor for a coupled Schur source. The local sample root receives its value from the actual old word. The signed output sum is reindexed before any absolute value
- `right_boundary`: The selected stationary Schur path has exactly two original factors at its right endpoint. They are its genuine source-boundary H₁ pair; all other copies and all output factors remain outside this pai
-/

/-! ## `source_label_product` -/

section

/-! Exact admissible label product under a genuine leading insertion.
The old source injections and all unrelated numerical coincidences are
retained; only the two coordinate ports of each fresh Gram factor must
differ. The actual output weights therefore stay in the coupled old sum. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
variable {I : Type} [Fintype I] {n t d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0< t) (hδ : gramDimensionDeficit g=0)
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)

 omit [Fintype I] in
 theorem splitChartAdmissible_iff
    (X : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+t)
        (StationaryGramSource.rawInsert (retainedDegree τ l s b) p W.val P) d m) :
    ChartAdmissible τ l s b (n+t) (StationaryGramSource.rawInsert (retainedDegree τ l s b) p W.val P) X ↔
      ChartAdmissible τ l s b n P
        (StationaryGramSource.splitNumericalLabels (retainedDegree τ l s b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht hδ P X).old ∧
      ∀e : Fin t,
        (StationaryGramSource.splitNumericalLabels (retainedDegree τ l s b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht hδ P X).circle
            (Quotient.mk _ (e,0))≠
        (StationaryGramSource.splitNumericalLabels (retainedDegree τ l s b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht hδ P X).circle
            (Quotient.mk _ (e,1)):=by
  let Y:=StationaryGramSource.splitNumericalLabels (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht hδ P X
  have hr (q : RetainedRow τ l b) : Y.old.1 (Quotient.mk _ (.inl q))=
      X.1 (Quotient.mk _ (.inl q)):=
    StationaryGramSource.splitNumericalLabels_old_row _ _ _ _ p g W ht hδ P X (.inl q)
  have hc (q : RetainedCircle τ l b) : Y.old.2 (Quotient.mk _ (.inl q))=
      X.2 (Quotient.mk _ (.inl q)):=
    StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hδ P X (.inl q)
  have ho (e : Fin n) (u : Fin 2) : Y.old.2 (Quotient.mk _ (.inr (e,u)))=
      X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,u))):=
    StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hδ P X (.inr (e,u))
  have hn (e : Fin t) (u : Fin 2) : Y.circle (Quotient.mk _ (e,u))=
      X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,u))):=
    StationaryGramSource.splitNumericalLabels_interval_circle _ _ _ _ p g W ht hδ P X (e,u)
  change ChartAdmissible τ l s b (n+t) _ X ↔
    ChartAdmissible τ l s b n P Y.old ∧ ∀e : Fin t,
      Y.circle (Quotient.mk _ (e,0))≠Y.circle (Quotient.mk _ (e,1))
  constructor
  · intro h
    constructor
    · constructor
      · intro c q r he
        apply h.sourceRow_injective c
        simpa only [hr] using he
      · intro c q r he
        apply h.sourceCircle_injective c
        simpa only [hc] using he
      · intro c e
        simpa only [hc] using h.otherGram_distinct c e
      · intro e
        rw [ho,ho]
        exact h.selectedGram_distinct _
    · intro e
      rw [hn,hn]
      exact h.selectedGram_distinct _
  · rintro ⟨h,hnew⟩
    constructor
    · intro c q r he
      apply h.sourceRow_injective c
      simpa only [hr] using he
    · intro c q r he
      apply h.sourceCircle_injective c
      simpa only [hc] using he
    · intro c e
      have he:=h.otherGram_distinct c e
      simpa only [hc] using he
    · intro e
      obtain ⟨e,rfl⟩:=(edgeEquiv (t:=t) p).surjective e
      cases e with
      | inl e=>
        have he:=h.selectedGram_distinct e
        simpa [ho,edgeEquiv,edgeMap] using he
      | inr e=>
        have he:=hnew e
        simpa [hn,edgeEquiv,edgeMap] using he

abbrev LeadingAdmissibleLabels :=
  {Y : StationaryGramSource.LeadingNumericalLabels (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht P (d:=d) (m:=m) //
    ChartAdmissible τ l s b n P Y.old ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0))≠Y.circle (Quotient.mk _ (e,1))}

noncomputable def graftGeneratedLabelsEquiv :
    SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s (graftRaw τ l s b p W.val P) d m ≃
      LeadingAdmissibleLabels τ l s b p g W ht P (d:=d) (m:=m) :=
  (generatedLabelsChartEquiv τ l s b (n+t)
    (StationaryGramSource.rawInsert (retainedDegree τ l s b) p W.val P)).trans
      ((StationaryGramSource.leadingNumericalLabelsEquiv (retainedDegree τ l s b)
        (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ p g W ht hδ P).subtypeEquiv
          (fun X=>splitChartAdmissible_iff τ l s b p g W ht hδ P X))

noncomputable def LeadingAdmissibleLabels.oldGenerated
    (Y : LeadingAdmissibleLabels τ l s b p g W ht P (d:=d) (m:=m)) :
    SchurSourcePhysical.GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m:=
  (generatedLabelsChartEquiv τ l s b n P).symm ⟨Y.val.old,Y.property.1⟩

 omit [Fintype I] in
 theorem graftGeneratedLabels_output_circle
    (X : SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s
      (graftRaw τ l s b p W.val P) d m) (c : I) :
    ((graftGeneratedLabelsEquiv τ l s b p g W ht hδ P X).oldGenerated τ l s b p g W ht P).circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=by
  exact graftLabels_output_circle τ l s b p g W ht hδ P (X.row,X.circle) c

end Product
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `source_rooted_product` -/

section

/-! Exact independent local leading-label factor for a coupled Schur
source. The local sample root receives its value from the actual old
word. The signed output sum is reindexed before any absolute value, and
its original Gaussian normalization factors exactly. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval (RootedIntervalLabels rootedIntervalLabels_card)
variable {I : Type} [Fintype I] {n t d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0< t) (hδ : gramDimensionDeficit g=0)
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)

noncomputable def leadingRootedLabelProductEquiv :
    LeadingAdmissibleLabels τ l s b p g W ht P (d:=d) (m:=m) ≃
      {O : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
        (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ n P d m //
          ChartAdmissible τ l s b n P O} × RootedIntervalLabels g W ht d m where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(fun q=>Y.val.row q.val,⟨Y.val.circle,Y.property.2⟩))
  invFun D:=⟨{
    old:=D.1.val
    row:=fun q=>if h:q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
      D.1.val.1 (StationaryGramSource.oldRowRoot (retainedDegree τ l s b)
        (retainedAttachment τ l b) p P) else D.2.1 ⟨q,h⟩
    circle:=D.2.2.val
    root:=by simp },D.1.property,D.2.2.property⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryGramSource.LeadingNumericalLabels.ext
    · rfl
    · funext q
      change (if h:q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
        Y.val.old.1 (StationaryGramSource.oldRowRoot (retainedDegree τ l s b)
          (retainedAttachment τ l b) p P) else Y.val.row q)=Y.val.row q
      by_cases hq : q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht
      · subst q
        simp only [dite_eq_ite,ite_true]
        exact Y.val.root
      · simp only [dite_eq_right hq]
    · rfl
  right_inv D:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext q
        change (if h:q.val=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
          D.1.val.1 (StationaryGramSource.oldRowRoot (retainedDegree τ l s b)
            (retainedAttachment τ l b) p P) else D.2.1 ⟨q.val,h⟩)=D.2.1 q
        have hq : q.val≠EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht:=q.property
        simp only [dite_eq_right hq]
      · rfl

noncomputable def graftIndependentLabelsEquiv :
    SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s (graftRaw τ l s b p W.val P) d m ≃
      SchurSourcePhysical.GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m ×
        RootedIntervalLabels g W ht d m :=
  (graftGeneratedLabelsEquiv τ l s b p g W ht hδ P).trans
    ((leadingRootedLabelProductEquiv τ l s b p g W ht P).trans
      (Equiv.prodCongr (generatedLabelsChartEquiv τ l s b n P).symm (Equiv.refl _)))

 omit [Fintype I] in
 theorem graftIndependentLabels_output_circle
    (X : SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s
      (graftRaw τ l s b p W.val P) d m) (c : I) :
    (graftIndependentLabelsEquiv τ l s b p g W ht hδ P X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=
  graftGeneratedLabels_output_circle τ l s b p g W ht hδ P X c

include hδ in
 theorem graft_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s (graftRaw τ l s b p W.val P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))=
    (Nat.card (RootedIntervalLabels g W ht d m) : ℝ)*
      (∑X : SchurSourcePhysical.GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))) :=by
  let E:=graftIndependentLabelsEquiv τ l s b p g W ht hδ P (d:=d) (m:=m)
  let f : SchurSourcePhysical.GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m ×
      RootedIntervalLabels g W ht d m→ℝ:=fun X=>
    ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.1.circle (Quotient.mk _ (.inr (.inr c))))
  have hE:=E.sum_comp f
  have hpoint (X : SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s
      (graftRaw τ l s b p W.val P) d m) : f (E X)=
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))):=by
    apply Finset.prod_congr rfl
    intro c _
    rw [graftIndependentLabels_output_circle]
  simp_rw [hpoint] at hE
  rw [hE,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]

include hδ in
 theorem graft_normalized_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑X : SchurSourcePhysical.GeneratedLabels τ (setLength l b (n+t)) s (graftRaw τ l s b p W.val P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
        (d : ℝ)⁻¹^(2*(N+t))=
    gramRootedGeneratedColorWeight W.val ht d m *
      ((∑X : SchurSourcePhysical.GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*N)):=by
  rw [graft_signed_root_label_sum τ l s b p g W ht hδ P kind,rootedIntervalLabels_card g W ht hδ]
  unfold gramRootedGeneratedColorWeight
  rw [Nat.mul_add,pow_add]
  ring

end Product
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `right_boundary` -/

section

/-! The selected stationary Schur path has exactly two original factors
at its right endpoint. They are its genuine source-boundary H₁ pair;
all other copies and all output factors remain outside this pair. This
literal exhaustion is also valid when the selected shorter path is empty. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type}

def rightBoundaryFactor (τ : I→ FramedShape) (l : I→ℕ) (b : I) (u : Fin 2) : RetainedFactor τ l b:=
  .inl ⟨b,.inl (.inr u)⟩

 theorem rightBoundaryFactor_injective (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    Function.Injective (rightBoundaryFactor τ l b):=by
  intro u v h
  have hh:=congrArg (fun f : RetainedFactor τ l b=>
    match f with | .inl ⟨_,.inl (.inr w)⟩=>w | _=>0) h
  change u=v at hh
  exact hh

def rightBoundaryEmbedding (τ : I→ FramedShape) (l : I→ℕ) (b : I) : Fin 2↪RetainedFactor τ l b:=
  ⟨rightBoundaryFactor τ l b,rightBoundaryFactor_injective τ l b⟩

 theorem rightBoundaryFactor_degree (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (u : Fin 2) : retainedDegree τ l s b (rightBoundaryFactor τ l b u)=1:=rfl

 theorem rightBoundaryFactor_attachment (τ : I→ FramedShape) (l : I→ℕ) (b : I) (u : Fin 2) :
    retainedAttachment τ l b (rightBoundaryFactor τ l b u)=.inr (1 : Fin 2):=by
  simp [rightBoundaryFactor,retainedAttachment]

 theorem retainedAttachment_right_iff (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (f : RetainedFactor τ l b) :
    retainedAttachment τ l b f=.inr (1 : Fin 2)↔∃u : Fin 2,rightBoundaryFactor τ l b u=f:=by
  constructor
  · intro h
    cases f with
    | inr c=>
      by_cases hc : c=b <;> simp [retainedAttachment,hc] at h
    | inl f=>
      rcases f with ⟨c,f⟩
      cases f with
      | inl f=>
        cases f with
        | inl f=>simp only [retainedAttachment,Sum.inl_ne_inr] at h
        | inr u=>
          by_cases hc : c=b
          · subst c
            exact ⟨u,rfl⟩
          · simp only [retainedAttachment,dite_eq_right hc,Sum.inl_ne_inr] at h
      | inr f=>
        rcases f with ⟨e,u⟩
        by_cases hc : c=b
        · have he : False:=by
            simpa only [setLength,hc,ite_true,Nat.not_lt_zero] using e.isLt
          exact False.elim he
        · simp only [retainedAttachment,dite_eq_right hc,Sum.inl_ne_inr] at h
  · rintro ⟨u,rfl⟩
    exact rightBoundaryFactor_attachment τ l b u

 theorem rightBoundaryFactor_circle (τ : I→ FramedShape) (l : I→ℕ) (b : I) (u : Fin 2) :
    retainedFactorCircle τ l b (rightBoundaryFactor τ l b u)=
      .inl ⟨b,⟨u.val,by have hu:=u.isLt;omega⟩⟩:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
