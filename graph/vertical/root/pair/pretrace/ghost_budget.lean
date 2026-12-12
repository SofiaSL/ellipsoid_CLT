import graph.vertical.root.pair.trace.euler_decomposition
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.generated.label_equiv

/-!
# Ghost budget

This module collects the following parts, each in its own section:

- `singletons`: Actual singleton circles before chronological trace closure
- `finite_labels`: Canonical finite labels for the actual mate-only source geometry
- `ghost_budget`: Exact marked-copy budget for actual pretrace singleton circles
-/

/-! ## `singletons` -/

section

/-! # Actual singleton circles before chronological trace closure

An outer H₁ circle is never singleton. Every active protected source circle
has an original mate at another physical circle. Consequently, once the
literal one-edge Gram loops have been removed, every remaining singleton
is the unique inactive marked source circle of its original copy.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
namespace OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem pretrace_sourceGhost_class_singleton (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (b : B) (c : Fin ((τ b).interior+4))
    (hg : sourceCircleGhost (τ b) (k b) c) (x : PhysicalCircle τ l) :
    (pretraceCircleSetoid τ k l P).r x (Sum.inl ⟨b,c⟩) ↔ x = Sum.inl ⟨b,c⟩ := by
  constructor
  · intro h
    exact (generated_sourceGhost_class_singleton τ k l id P b c hg x).mp
      (pretraceCircleSetoid_le_generated τ k l id P h)
  · rintro rfl
    exact (pretraceCircleSetoid τ k l P).refl _

 omit [Fintype B] in
 theorem pretrace_outer_has_other (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) (b : B) (u : Fin 2) :
    ∃ y : PhysicalCircle τ l, y ≠ Sum.inr (Sum.inl (b,u)) ∧
      (pretraceCircleSetoid τ k l P).r y (Sum.inr (Sum.inl (b,u))) := by
  let z := outerSlot τ k l b u
  refine ⟨factorCircle τ l (P.val z).1, ?_, ?_⟩
  · intro hy
    have he := outerPhysicalCircle_slot_unique τ k l b u (P.val z) hy
    exact P.property.2 z (congrArg Sigma.fst he)
  · have h := pretraceCircleSetoid_mate τ k l P z
    simpa only [z,outerSlot_circle] using h

 omit [Fintype B] in
 theorem pretrace_active_source_has_other {d m : ℕ} (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ)
    (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
    (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
    (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
    (i j : B → Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
    (b : B) (hτ : ProperHorizontalShape (τ b)) (c : Fin ((τ b).interior+4))
    (ha : ¬ sourceCircleGhost (τ b) (k b) c) :
    ∃ y : PhysicalCircle τ l, y ≠ Sum.inl ⟨b,c⟩ ∧
      (pretraceCircleSetoid τ k l W.val).r y (Sum.inl ⟨b,c⟩) := by
  obtain ⟨z,hz⟩ := sourceCircle_has_original_slot τ k l b hτ c ha
  refine ⟨factorCircle τ l (W.val.val z).1,
    protected_source_slot_mate_circle_ne τ k l S C A D i j W z b c hz, ?_⟩
  rw [← hz]
  exact pretraceCircleSetoid_mate τ k l W.val z

 theorem sourceCircleGhost_index_eq (τ : FramedShape) (k : Fin 3)
    (c e : Fin (τ.interior+4)) (hc : sourceCircleGhost τ k c)
    (he : sourceCircleGhost τ k e) : c = e := by
  apply Fin.ext
  rcases hc with ⟨hk,hc⟩ | ⟨hk,hc⟩ <;>
    rcases he with ⟨hj,he⟩ | ⟨hj,he⟩ <;> simp_all

noncomputable def pretraceCircleContinuationCost (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) : ℕ :=
  quotientContinuationCost (pretraceCircleSetoid τ k l P)

noncomputable def pretraceSingletonCircles (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) :=
  quotientSingletonClasses (pretraceCircleSetoid τ k l P)

 theorem generatedPretraceDeficit_continuation_identity (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l)
    (hτ : ∀ b, ProperHorizontalShape (τ b)) :
    2 * generatedPretraceDeficit τ k l P = (Fintype.card B : ℤ) + 2 +
      2 * (generatedRowContinuationCost τ k l P : ℤ) +
      (pretraceCircleContinuationCost τ k l P : ℤ) -
      2 * ((generatedSingletonRows τ k l P).card : ℤ) -
      ((pretraceSingletonCircles τ k l P).card : ℤ) := by
  have hr := quotientContinuationCost_identity (generatedRowSetoid τ k l P)
  have hc := quotientContinuationCost_identity (pretraceCircleSetoid τ k l P)
  rw [physicalRow_card τ l] at hr
  rw [physicalCircle_card τ l hτ] at hc
  have hri := congrArg (fun n : ℕ => (n : ℤ)) hr
  have hci := congrArg (fun n : ℕ => (n : ℤ)) hc
  unfold generatedPretraceDeficit
  rw [generatedClassEdgeCount_eq]
  dsimp only [generatedRowContinuationCost,pretraceCircleContinuationCost,
    generatedSingletonRows,pretraceSingletonCircles,generatedRowCount]
  push_cast at hri hci ⊢
  omega

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `finite_labels` -/

section

/-! # Canonical finite labels for the actual mate-only source geometry

The unchanged original matching is relabeled by its generated sample
classes and its mate-only physical-circle classes. Numerical coincidences
added by trace folding are absent, so literal normal pretrace supports
become exact two-point numerical fibers for the existing source transport.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer
variable {B : Type} [Fintype B] {d m : ℕ}

noncomputable def pretraceCircleCount (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : ℕ := Nat.card (Quotient (pretraceCircleSetoid τ k l P))

noncomputable def pretraceFiniteCircleLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (c : PhysicalCircle τ l) : Fin (pretraceCircleCount τ k l P) :=
  generatedQuotientFin (pretraceCircleSetoid τ k l P) (Quotient.mk _ c)

 theorem pretraceFiniteCircleLabel_eq_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (c e : PhysicalCircle τ l) :
    pretraceFiniteCircleLabel τ k l P c=pretraceFiniteCircleLabel τ k l P e ↔
      (pretraceCircleSetoid τ k l P).r c e := by
  constructor
  · intro h;exact Quotient.exact ((generatedQuotientFin _).injective h)
  · intro h;exact congrArg (generatedQuotientFin _) (Quotient.sound h)

noncomputable def pretraceFiniteGramCircles (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (b : B) (e : Fin (l b)) :
    Fin (pretraceCircleCount τ k l P)×Fin (pretraceCircleCount τ k l P) :=
  (pretraceFiniteCircleLabel τ k l P (Sum.inr (Sum.inr ⟨b,e,0⟩)),
    pretraceFiniteCircleLabel τ k l P (Sum.inr (Sum.inr ⟨b,e,1⟩)))

noncomputable def pretraceFiniteOuterLeft (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (b : B) : Fin (pretraceCircleCount τ k l P) :=
  pretraceFiniteCircleLabel τ k l P (Sum.inr (Sum.inl (b,0)))

omit [Fintype B] in
noncomputable def pretraceFiniteOuterRight (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (b : B) : Fin (pretraceCircleCount τ k l P) :=
  pretraceFiniteCircleLabel τ k l P (Sum.inr (Sum.inl (b,1)))

 theorem quotientFinLabel_fiber_card {X : Type*} [Fintype X] (r : Setoid X) (a : X) :
    Nat.card {x : X // generatedQuotientFin r (Quotient.mk r x)=
      generatedQuotientFin r (Quotient.mk r a)}=(quotientPhysicalSupport r (Quotient.mk r a)).card := by
  let E : {x : X //generatedQuotientFin r (Quotient.mk r x)=generatedQuotientFin r (Quotient.mk r a)} ≃
      {x : X //x∈quotientPhysicalSupport r (Quotient.mk r a)} :=
    Equiv.subtypeEquivRight (fun x=>by
      rw [(generatedQuotientFin r).apply_eq_iff_eq]
      simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and])
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))

 omit [Fintype B] in
 theorem pretraceCircleSetoid_le_numeric :
    pretraceCircleSetoid τ k l W.val≤ Setoid.ker (circleLabel τ l C D i j) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    change circleLabel τ l C D i j (factorCircle τ l (W.val.val z).1)=
      circleLabel τ l C D i j (factorCircle τ l z.1)
    rw [circleLabel_factorCircle,circleLabel_factorCircle]
    exact congrArg Prod.snd (W.property z)

noncomputable def pretraceFiniteSourceCircles (b : B) :
    Fin ((τ b).interior+4)↪Fin (pretraceCircleCount τ k l W.val) where
  toFun c:=pretraceFiniteCircleLabel τ k l W.val (Sum.inl ⟨b,c⟩)
  inj' := by
    intro c e h
    have hr:=(pretraceFiniteCircleLabel_eq_iff τ k l W.val _ _).mp h
    have hn:=pretraceCircleSetoid_le_numeric τ k l S C A D i j W hr
    exact (C b).injective hn

 theorem pretraceFinite_circleLabel (c : PhysicalCircle τ l) :
    circleLabel τ l (pretraceFiniteSourceCircles τ k l S C A D i j W)
      (pretraceFiniteGramCircles τ k l W.val)
      (pretraceFiniteOuterLeft τ k l W.val) (pretraceFiniteOuterRight τ k l W.val) c=
      pretraceFiniteCircleLabel τ k l W.val c := by
  cases c with
  | inl c=>rfl
  | inr c=>
    cases c with
    | inl c=>rcases c with ⟨b,u⟩;fin_cases u <;> rfl
    | inr c=>rcases c with ⟨b,e,u⟩;fin_cases u <;> rfl

noncomputable def pretraceFiniteCoordinate (hanchor : ∀b,A b (Fin.last (l b))=S b 0) :
    ProductFactor τ l→ Fin (generatedRowCount τ k l W.val)×Fin (pretraceCircleCount τ k l W.val) :=
  productCoordinate τ l (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
    (pretraceFiniteSourceCircles τ k l S C A D i j W)
    (walkOutput l (generatedFiniteWalkRows τ k l W.val))
    (pretraceFiniteOuterLeft τ k l W.val) (pretraceFiniteOuterRight τ k l W.val)
    (fun b=>pathLabels (generatedFiniteWalkRows τ k l W.val b) (pretraceFiniteGramCircles τ k l W.val b))

 theorem pretraceFiniteCoordinate_fst (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (f : ProductFactor τ l) :
    (pretraceFiniteCoordinate τ k l S C A D i j W hanchor f).1=
      generatedFiniteRowLabel τ k l W.val (factorRow τ l f) :=
  (rowLabel_factorRow τ l _ _ _ _ _ _ (generatedFinite_anchor τ k l S C A D i j W hanchor) f).symm.trans
    (generatedFinite_rowLabel τ k l S C A D i j W hanchor _)

 theorem pretraceFiniteCoordinate_snd (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (f : ProductFactor τ l) :
    (pretraceFiniteCoordinate τ k l S C A D i j W hanchor f).2=
      pretraceFiniteCircleLabel τ k l W.val (factorCircle τ l f) :=
  (circleLabel_factorCircle τ l _ _ _ _ _ _ f).symm.trans
    (pretraceFinite_circleLabel τ k l S C A D i j W _)

noncomputable def pretraceFinitePairing (hanchor : ∀b,A b (Fin.last (l b))=S b 0) :
    GlobalNumericPairing (productDegree τ k l) (pretraceFiniteCoordinate τ k l S C A D i j W hanchor) := by
  refine ⟨W.val,?_⟩
  intro z
  apply Prod.ext
  · rw [pretraceFiniteCoordinate_fst,pretraceFiniteCoordinate_fst]
    exact (generatedFiniteRowLabel_eq_iff τ k l W.val _ _).mpr (generatedRowSetoid_mate τ k l W.val z)
  · rw [pretraceFiniteCoordinate_snd,pretraceFiniteCoordinate_snd]
    exact (pretraceFiniteCircleLabel_eq_iff τ k l W.val _ _).mpr (pretraceCircleSetoid_mate τ k l W.val z)

 theorem pretraceFinitePairing_raw (hanchor : ∀b,A b (Fin.last (l b))=S b 0) :
    (pretraceFinitePairing τ k l S C A D i j W hanchor).val=W.val := rfl

 theorem pretraceFinite_circle_fiber_card (c : PhysicalCircle τ l) :
    Nat.card {x : PhysicalCircle τ l //
      circleLabel τ l (pretraceFiniteSourceCircles τ k l S C A D i j W)
        (pretraceFiniteGramCircles τ k l W.val) (pretraceFiniteOuterLeft τ k l W.val)
        (pretraceFiniteOuterRight τ k l W.val) x=
      circleLabel τ l (pretraceFiniteSourceCircles τ k l S C A D i j W)
        (pretraceFiniteGramCircles τ k l W.val) (pretraceFiniteOuterLeft τ k l W.val)
        (pretraceFiniteOuterRight τ k l W.val) c}=
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ c)).card := by
  simp only [pretraceFinite_circleLabel]
  exact quotientFinLabel_fiber_card (pretraceCircleSetoid τ k l W.val) c

 theorem pretraceFinite_row_fiber_card (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (a : PhysicalRow τ l) :
    Nat.card {x : PhysicalRow τ l //
      rowLabel τ l (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
        (generatedFiniteWalkRows τ k l W.val) x=
      rowLabel τ l (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
        (generatedFiniteWalkRows τ k l W.val) a}=
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ a)).card := by
  simp only [generatedFinite_rowLabel]
  exact quotientFinLabel_fiber_card (generatedRowSetoid τ k l W.val) a
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ghost_budget` -/

section

/-! # Exact marked-copy budget for actual pretrace singleton circles

Only inactive source circles remain singleton if the actual Gram circle
classes have no singleton physical support. Their original copy is an
injective address, and every such copy belongs to a nonzero Hermite sector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
namespace OuterTransfer
variable {B : Type} [Fintype B] {d m : ℕ}
omit [Fintype B] in
private theorem ghostSourceCircle_eq_of_copy_eq (τ : B → FramedShape) (k : B → Fin 3)
    (a e : SourceCircles τ) (hb : a.1=e.1)
    (ha : sourceCircleGhost (τ a.1) (k a.1) a.2)
    (he : sourceCircleGhost (τ e.1) (k e.1) e.2) : a=e := by
  rcases a with ⟨b,a⟩
  rcases e with ⟨c,e⟩
  change b=c at hb
  subst c
  exact congrArg (fun x : Fin ((τ b).interior+4) => (⟨b,x⟩ : SourceCircles τ))
    (sourceCircleGhost_index_eq _ _ _ _ ha he)

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
    (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
    (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
    (i j : B → Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
    (hτ : ∀ b, ProperHorizontalShape (τ b))
    (hGram : ∀ g : GramCircles l,
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
        (Quotient.mk _ (Sum.inr (Sum.inr g)))).card ≠ 1)

include S C A D i j hτ hGram in
 theorem pretraceSingletonCircle_sourceGhost
    (Q : {Q : Quotient (pretraceCircleSetoid τ k l W.val) //
      Q ∈ pretraceSingletonCircles τ k l W.val}) :
    ∃ b, ∃ c : Fin ((τ b).interior+4), sourceCircleGhost (τ b) (k b) c ∧
      Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inl ⟨b,c⟩) = Q.val := by
  have hQ : (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) Q.val).card = 1 :=
    (Finset.mem_filter.mp Q.property).2
  obtain ⟨x,hx⟩ := Quotient.exists_rep Q.val
  have hs : ∀ y, (pretraceCircleSetoid τ k l W.val).r y x → y=x := by
    apply (quotientPhysicalSupport_card_one_iff _ x).mp
    simpa only [hx] using hQ
  cases x with
  | inl x =>
    rcases x with ⟨b,c⟩
    by_cases hg : sourceCircleGhost (τ b) (k b) c
    · exact ⟨b,c,hg,hx⟩
    · obtain ⟨y,hy,hr⟩ := pretrace_active_source_has_other τ k l S C A D i j W b (hτ b) c hg
      exact False.elim (hy (hs y hr))
  | inr x =>
    cases x with
    | inl x =>
      obtain ⟨y,hy,hr⟩ := pretrace_outer_has_other τ k l W.val x.1 x.2
      exact False.elim (hy (hs y hr))
    | inr g => exact False.elim (hGram g (by simpa only [hx] using hQ))

include S C A D i j hτ hGram in
 theorem pretraceSingletonCircles_card_le_nonzero_sectors :
    (pretraceSingletonCircles τ k l W.val).card ≤ Nat.card {b : B // k b ≠ 0} := by
  classical
  let Qs := {Q : Quotient (pretraceCircleSetoid τ k l W.val) //
    Q ∈ pretraceSingletonCircles τ k l W.val}
  have hx (Q : Qs) := pretraceSingletonCircle_sourceGhost τ k l S C A D i j W hτ hGram Q
  let b : Qs → B := fun Q => Classical.choose (hx Q)
  let c (Q : Qs) : Fin ((τ (b Q)).interior+4) := Classical.choose (Classical.choose_spec (hx Q))
  have hc (Q : Qs) : sourceCircleGhost (τ (b Q)) (k (b Q)) (c Q) ∧
      Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inl ⟨b Q,c Q⟩) = Q.val :=
    Classical.choose_spec (Classical.choose_spec (hx Q))
  have hb (Q : Qs) : k (b Q) ≠ 0 := by
    rcases (hc Q).1 with ⟨hk,_⟩ | ⟨hk,_⟩ <;> simp [hk]
  let f : Qs → {b : B // k b ≠ 0} := fun Q => ⟨b Q,hb Q⟩
  have hf : Function.Injective f := by
    intro Q R h
    have he : b Q=b R := congrArg Subtype.val h
    have hcir : (⟨b Q,c Q⟩ : SourceCircles τ)=⟨b R,c R⟩ :=
      ghostSourceCircle_eq_of_copy_eq τ k _ _ he (hc Q).1 (hc R).1
    apply Subtype.ext
    exact (hc Q).2.symm.trans ((congrArg
      (fun a : SourceCircles τ => Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inl a))
      hcir).trans (hc R).2)
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Qs,Nat.card_eq_fintype_card,Fintype.card_coe] using h

include S C A D i j hτ hGram in
 theorem pretraceSingletonCircles_card_le_copies :
    (pretraceSingletonCircles τ k l W.val).card ≤ Fintype.card B := by
  have h := pretraceSingletonCircles_card_le_nonzero_sectors τ k l S C A D i j W hτ hGram
  exact h.trans (by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _)

include S C A D i j hτ hGram in
 theorem pretraceSingletonCircles_eq_empty_of_zero_sectors (hk : ∀ b, k b=0) :
    pretraceSingletonCircles τ k l W.val = ∅ := by
  have h := pretraceSingletonCircles_card_le_nonzero_sectors τ k l S C A D i j W hτ hGram
  have he : IsEmpty {b : B // k b ≠ 0} := ⟨fun b => b.property (hk b.val)⟩
  have := he
  have hz : Nat.card {b : B // k b ≠ 0}=0 := by simp
  exact Finset.card_eq_zero.mp (by omega)
end Actual
end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
