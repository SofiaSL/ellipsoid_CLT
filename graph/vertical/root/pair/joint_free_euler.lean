import graph.vertical.root.pair.source.collision_expansion
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.free.interval_chronology

/-!
# Joint free euler

This module collects the following parts, each in its own section:

- `collision_rank_deficit`: The exact dimension deficit of the ACTUAL two coalescence quotients. Original cycle cancellation precedes these ranks. Row contractions cost two dimension powers and circle contractions cost one; this
- `coalesced_label_mass`: Fixed-raw, F=1 coalesced numerical-label fibers. The true pulled-back outer/Gram inequalities are retained. This is a finite label-cardinality bound with the original Gaussian normalization; it is not
- `eligible_source_collision_sum`: Restrict to the true nonempty ORIGINAL numerical fiber before any termwise collision estimate. Each eligible fixed raw pairing has one chosen genuine original witness; contracted labels are never requ
- `joint_free_euler`: The genuine joint free row/circle Euler bound
-/

/-! ## `collision_rank_deficit` -/

section

/-! The exact dimension deficit of the ACTUAL two coalescence quotients.
Original cycle cancellation precedes these ranks. Row contractions cost
two dimension powers and circle contractions cost one; this is an exact
cardinality identity, not a bound on a coupled numerical kernel. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]

noncomputable def coalescedClassDeficit (τ : B → FramedShape) (κ : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ κ l)
    (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P) : ℤ :=
  2 * (generatedClassEdgeCount τ l : ℤ) + 1 -
    (2 * (Nat.card (Quotient (terminal c)) : ℤ) +
      (Nat.card (Quotient (terminal e)) : ℤ))

theorem coalescedClassDeficit_eq_add_rank (τ : B → FramedShape) (κ : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ κ l)
    (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P) :
    coalescedClassDeficit τ κ l next P c e = generatedClassDeficit τ κ l next P +
      2 * (rank c : ℤ) + (rank e : ℤ) := by
  have hr := row_collision_rank_exact τ κ l P c
  have hc := circle_collision_rank_exact τ κ l next P e
  unfold coalescedClassDeficit generatedClassDeficit generatedRowCount generatedCircleCount
  omega

theorem originalClassDeficit_le_coalesced (τ : B → FramedShape) (κ : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ κ l)
    (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P) :
    generatedClassDeficit τ κ l next P ≤ coalescedClassDeficit τ κ l next P c e := by
  rw [coalescedClassDeficit_eq_add_rank]
  omega

theorem coalesced_normalized_color_mass_aspect (τ : B → FramedShape) (κ : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ κ l)
    (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2 * ((m : ℝ) / (d : ℝ)^2) = γ) :
    (m : ℝ)^(Nat.card (Quotient (terminal c))) *
        (d : ℝ)^(Nat.card (Quotient (terminal e))) *
        (d : ℝ)⁻¹^(2 * generatedClassEdgeCount τ l) =
      (γ / 2)^(Nat.card (Quotient (terminal c))) *
        (d : ℝ)^(1 - coalescedClassDeficit τ κ l next P c e) :=
  normalizedGeneratedColorWeight_aspect _ _ _ d m hd hcal
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `coalesced_label_mass` -/

section

/-! Fixed-raw, F=1 coalesced numerical-label fibers. The true pulled-back
outer/Gram inequalities are retained. This is a finite label-cardinality
bound with the original Gaussian normalization; it is not a signed
variable-length or response-kernel estimate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]
noncomputable local instance coalescedLabelQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev CoalescedLabelPair (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ):=(Quotient (terminal c)→ Fin m)×(Quotient (terminal e)→ Fin d)

abbrev CoalescedProperLabels (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ):={Y : CoalescedLabelPair τ κ l next P c e d m //PortProper τ κ l next P (Y.2∘classMap e)}

 theorem coalescedProperLabels_card_le (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ) :
    Nat.card (CoalescedProperLabels τ κ l next P c e d m)≤
      m^Nat.card (Quotient (terminal c))*d^Nat.card (Quotient (terminal e)) := by
  have h:=Nat.card_le_card_of_injective
    (Subtype.val : CoalescedProperLabels τ κ l next P c e d m → CoalescedLabelPair τ κ l next P c e d m)
    Subtype.val_injective
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

/-- An actual coalesced fiber is the full proper-label indicator sum,
including every isolated original source-C class and both root ports. -/
 theorem coalescedProperLabels_card_sum (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ) :
    (Nat.card (CoalescedProperLabels τ κ l next P c e d m) : ℝ)=
      ∑_f : Quotient (terminal c)→ Fin m,∑g : Quotient (terminal e)→ Fin d,
        if PortProper τ κ l next P (g∘classMap e) then 1 else 0 := by
  classical
  have h : (Nat.card (CoalescedProperLabels τ κ l next P c e d m) : ℝ)=
      ∑Y : CoalescedLabelPair τ κ l next P c e d m,
        if PortProper τ κ l next P (Y.2∘classMap e) then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [Finset.sum_boole]
  simpa only [Fintype.sum_prod_type] using h

 theorem coalescedDeficit_eq (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P) :
    2*(generatedClassEdgeCount τ l : ℤ)+1-
      (2*(Nat.card (Quotient (terminal c)) : ℤ)+(Nat.card (Quotient (terminal e)) : ℤ))=
    generatedClassDeficit τ κ l next P+2*(rank c : ℤ)+(rank e : ℤ) := by
  have hr:=row_collision_rank_exact τ κ l P c
  have hc:=circle_collision_rank_exact τ κ l next P e
  unfold generatedClassDeficit generatedRowCount generatedCircleCount
  omega

 theorem coalescedProperLabels_normalized_mass_le (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    (d m : ℕ) (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (Nat.card (CoalescedProperLabels τ κ l next P c e d m) : ℝ)*
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)≤
      (γ/2)^Nat.card (Quotient (terminal c))*
        (d : ℝ)^(1-(generatedClassDeficit τ κ l next P+2*(rank c : ℤ)+(rank e : ℤ))) := by
  have hc : (Nat.card (CoalescedProperLabels τ κ l next P c e d m) : ℝ)≤
      (m : ℝ)^Nat.card (Quotient (terminal c))*(d : ℝ)^Nat.card (Quotient (terminal e)) := by
    exact_mod_cast coalescedProperLabels_card_le τ κ l next P c e d m
  have h:=mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (2*generatedClassEdgeCount τ l))
  have he:=normalizedGeneratedColorWeight_aspect (generatedClassEdgeCount τ l)
    (Nat.card (Quotient (terminal c))) (Nat.card (Quotient (terminal e))) d m hd hcal
  rw [coalescedDeficit_eq τ κ l next P c e] at he
  exact h.trans_eq he
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `eligible_source_collision_sum` -/

section

/-! Restrict to the true nonempty ORIGINAL numerical fiber before any
termwise collision estimate. Each eligible fixed raw pairing has one
chosen genuine original witness; contracted labels are never required to
satisfy source injections. Empty-fiber cancellation occurs at the full
signed sum, not term by term. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]
noncomputable local instance eligibleRawFintype (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) :
    Fintype (RawPairing τ κ l):=Fintype.ofFinite _
noncomputable local instance eligibleQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev EligibleRaw (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ):=
  {P : RawPairing τ κ l //Nonempty (GeneratedClassLabels τ κ l next P d m)}

omit [Fintype B] in
noncomputable def originalNumericWitness (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ) (P : EligibleRaw τ κ l next d m) :
    SameRawNumericLabels τ κ l next P.val d m:=
  (Classical.choice P.property).toNumeric

 omit [Fintype B] in
 theorem originalNumericWitness_raw (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ) (P : EligibleRaw τ κ l next d m) :
    (originalNumericWitness τ κ l next d m P).pairing.val=P.val:=rfl

 theorem empty_original_fiber_sum (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ)
    (h : ¬Nonempty (GeneratedClassLabels τ κ l next P d m))
    (F : RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : GeneratedClassLabels τ κ l next P d m,F X.row X.circle)=0 := by
  let : IsEmpty (GeneratedClassLabels τ κ l next P d m):=⟨fun X=>h ⟨X⟩⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty]

 theorem empty_original_fiber_collision_cancellation (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ)
    (h : ¬Nonempty (GeneratedClassLabels τ κ l next P d m))
    (F : RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑c : RowCodes τ κ l P,sourceCollisionTerm τ κ l next P d m F c)=0 := by
  rw [←generated_source_collision_expansion]
  exact empty_original_fiber_sum τ κ l next P d m h F

 theorem original_raw_sum_eq_eligible_collision (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑P : RawPairing τ κ l,∑X : GeneratedClassLabels τ κ l next P d m,F P X.row X.circle)=
      ∑P : EligibleRaw τ κ l next d m,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m (F P.val) c := by
  classical
  let W (P : RawPairing τ κ l):=∑X : GeneratedClassLabels τ κ l next P d m,F P X.row X.circle
  have hzero (P : RawPairing τ κ l)
      (h : ¬Nonempty (GeneratedClassLabels τ κ l next P d m)) : W P=0:=
    empty_original_fiber_sum τ κ l next P d m h (F P)
  calc
    _=∑P : RawPairing τ κ l,if Nonempty (GeneratedClassLabels τ κ l next P d m) then W P else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      change W P=(if Nonempty (GeneratedClassLabels τ κ l next P d m) then W P else 0)
      by_cases h : Nonempty (GeneratedClassLabels τ κ l next P d m)
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h,hzero P h]
    _=∑P : EligibleRaw τ κ l next d m,W P.val := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype
        (Finset.univ.filter (fun P : RawPairing τ κ l=>Nonempty (GeneratedClassLabels τ κ l next P d m)))
        (fun (P : RawPairing τ κ l)=>by simp) W
    _=_ := by
      apply Finset.sum_congr rfl
      intro P _
      exact generated_source_collision_expansion τ κ l next P.val d m (F P.val)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `joint_free_euler` -/

section

/-! # The genuine joint free row/circle Euler bound

Every free coordinate class is encoded by one nonforest ORIGINAL Gram
coordinate occurrence. The discovery forest has one edge per free row
class. Thus2Rfree+Cfree≤2Σl, with arbitrary free label coincidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

noncomputable def freeCircleNonDiscoveryAnchor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (C : {C : Quotient (generatedCircleSetoid τ k l next P) // C∉protectedGeneratedCircles τ k l next P}) :
    {a : GramCircles l // (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ k l P).discoveryEdges}:=
  ⟨Classical.choose (free_circle_has_nonDiscovery_occurrence τ k l next P hports C.val C.property),
    (Classical.choose_spec (free_circle_has_nonDiscovery_occurrence τ k l next P hports C.val C.property)).2⟩

 theorem freeCircleNonDiscoveryAnchor_class (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (C : {C : Quotient (generatedCircleSetoid τ k l next P) // C∉protectedGeneratedCircles τ k l next P}) :
    globalGramCircleClass τ k l next P (freeCircleNonDiscoveryAnchor τ k l next P hports C).val=C.val:=
  (Classical.choose_spec (free_circle_has_nonDiscovery_occurrence τ k l next P hports C.val C.property)).1

 theorem freeCircleNonDiscoveryAnchor_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    Function.Injective (freeCircleNonDiscoveryAnchor τ k l next P hports):=by
  intro C D h
  apply Subtype.ext
  have hh:=congrArg (fun a=>globalGramCircleClass τ k l next P a.val) h
  simpa only [freeCircleNonDiscoveryAnchor_class] using hh

noncomputable def nonDiscoveryGramCoordinateEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    {a : GramCircles l // (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ k l P).discoveryEdges} ≃
      {e : GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ k l P).discoveryEdges}×Fin 2 where
  toFun a:=(⟨⟨a.val.1,a.val.2.1⟩,a.property⟩,a.val.2.2)
  invFun a:=⟨⟨a.1.val.1,a.1.val.2,a.2⟩,a.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

 theorem freeCircleCount_le_nonDiscovery_budget (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    Nat.card {C : Quotient (generatedCircleSetoid τ k l next P) // C∉protectedGeneratedCircles τ k l next P}≤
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
    _≤ Nat.card {a : GramCircles l // (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉
        (generatedAnchoredWalkSystem τ k l P).discoveryEdges}:=
      Nat.card_le_card_of_injective _ (freeCircleNonDiscoveryAnchor_injective τ k l next P hports)
    _=Nat.card ({e : GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ k l P).discoveryEdges}×Fin 2):=
      Nat.card_congr (nonDiscoveryGramCoordinateEquiv τ k l P)
    _=_:=by rw [Nat.card_prod,hc,Nat.card_fin];omega

 theorem generated_joint_free_euler (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    2*Nat.card {R : Quotient (generatedRowSetoid τ k l P) // R∉protectedGeneratedRows τ k l P}+
      Nat.card {C : Quotient (generatedCircleSetoid τ k l next P) // C∉protectedGeneratedCircles τ k l next P}≤
        2*(∑b : B,l b):=by
  have hc:=freeCircleCount_le_nonDiscovery_budget τ k l next P hports
  have ht:=generatedFreeDiscoveryEdges_card τ k l P
  have hEdge : Fintype.card ((generatedAnchoredWalkSystem τ k l P).Edge)=∑b : B,l b:=by
    change Fintype.card (Σb : B,Fin (l b))=_
    simp only [Fintype.card_sigma,Fintype.card_fin]
  have hb : (generatedAnchoredWalkSystem τ k l P).discoveryEdges.card≤∑b : B,l b:=
    (Finset.card_le_univ _).trans_eq hEdge
  omega

 theorem actual_generated_joint_free_euler {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (next : B→ B) (htrace : ∀b,j b=i (next b)) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*Nat.card {R : Quotient (generatedRowSetoid τ k l W.val) // R∉protectedGeneratedRows τ k l W.val}+
      Nat.card {C : Quotient (generatedCircleSetoid τ k l next W.val) // C∉protectedGeneratedCircles τ k l next W.val}≤
        2*(∑b : B,l b):=by
  apply generated_joint_free_euler τ k l next W.val
  intro e
  exact generatedGramCircle_ports_ne τ k l S C A D i j W next htrace e.1 e.2 (hD e.1 e.2)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
