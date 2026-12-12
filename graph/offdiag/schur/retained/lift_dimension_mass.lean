import graph.offdiag.schur.retained.lift_physical_matchings
import graph.matching.fiber_uncut_row_label
import graph.three
import graph.offdiag.schur.retained.lift
import graph.vertical.diagonal_mixed_root_wick

/-!
# Lift dimension mass

This module collects the following parts, each in its own section:

- `lift_physical_euler`: Genuine retained-lift P/Q/T Euler accounting on original slots. The ledger is UNSUBTRACTED. In particular no natural subtraction is used for a possibly negative raw dimension deficit, and G is the act
- `lift_projector_component_sum`: Exact cancellation and one-component averaging on the ACTUAL fixed-P retained-lift palette. Both signed projector branches stay together until cancellation. The absolute masked estimate removes one co
- `lift_surviving_components`: Component counts for the complete signed palette of the actual retained rectangle. Every component is a quotient of an original arm address. A detached component has at least one B arm, and a nonzero 
- `lift_projector_mass`: Iteration of the proved actual component action. Exterior projector weights remain throughout the induction. The final cardinal is the actual constrained palette, not an assumed decoder or a supplied 
- `lift_dimension_mass`: The effective exponent uses the unsubtracted Euler inequality. In particular no possibly negative raw deficit is truncated to a natural. Every geometric hypothesis below is discharged on the same actu
-/

/-! ## `lift_physical_euler` -/

section

/-! Genuine retained-lift P/Q/T Euler accounting on original slots.
The ledger is UNSUBTRACTED. In particular no natural subtraction is used
for a possibly negative raw dimension deficit, and G is the actual arm
quotient, never replaced by a connectedness assertion. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges MatchingFiber
variable {K d m : ℕ}

theorem slotRow_surjective (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (slotRow τ r s) := by
  intro q
  cases q with
  | inl q =>
      obtain ⟨z,hz⟩:=SchurEndpointPhysical.slotRow_surjective r q
      refine ⟨(splitSlotEquiv τ r s).symm (.inl z),?_⟩
      simpa only [slotRow,Equiv.apply_symm_apply,Sum.elim_inl] using congrArg Sum.inl hz
  | inr q =>
      let z:=SchurSourcePhysical.angularRowSlotsEquiv τ s hshape q (0,0)
      refine ⟨(splitSlotEquiv τ r s).symm (.inr z.val),?_⟩
      simpa only [slotRow,Equiv.apply_symm_apply,Sum.elim_inr] using congrArg Sum.inr z.property

theorem row_join_classes_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s) :
    Nat.card (Quotient (rowFiberJoin (rawMatching τ r s P) (angularMatching τ r s hshape)
      (slotRow τ r s)))=Nat.card (Quotient (rowSetoid τ r s P)) :=
  rowFiberQuotient_card _ _ _ (slotRow_surjective τ r s hshape) (angularMatching_row τ r s hshape)

theorem circle_pair_classes_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : ComponentPalette.RawPairing τ r s) :
    Nat.card (Quotient (pairSetoid (rawMatching τ r s P) (circleMatching τ r s hshape)))=
      Nat.card (Quotient (circleSetoid τ r s P)) := by
  have hj : rowFiberJoin (rawMatching τ r s P) (circleMatching τ r s hshape) (slotCircle τ r s)=
      pairSetoid (rawMatching τ r s P) (circleMatching τ r s hshape) := by
    unfold rowFiberJoin
    rw [←circleMatching_setoid τ r s hshape]
    exact sup_eq_left.mpr le_sup_right
  rw [←hj]
  exact rowFiberQuotient_card _ _ _ (slotCircle_surjective τ r s hshape)
    (fun z=>(circleMate_spec τ r s hshape z).1)

theorem qt_faces_ge_rows_add_copies_add_one (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) :
    physicalRowCount τ r s+K+1 ≤ Nat.card (Quotient
      (pairSetoid (circleMatching τ r s hshape) (angularMatching τ r s hshape))) := by
  have he : pairSetoid (circleMatching τ r s hshape) (angularMatching τ r s hshape)=
      angularPhysicalFaceSetoid τ r s hshape := by
    change matchingSetoid (circleMatching τ r s hshape) ⊔
      matchingSetoid (angularMatching τ r s hshape)=_
    rw [circleMatching_setoid]
    rfl
  rw [he]
  exact angular_faces_ge_rows_add_copies_add_one τ r s hshape hK

theorem whole_join_classes_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) (P : ComponentPalette.RawPairing τ r s) :
    Nat.card (Quotient ((pairSetoid (rawMatching τ r s P) (angularMatching τ r s hshape) ⊔
      matchingSetoid (circleMatching τ r s hshape)) ⊔ Setoid.ker (slotRow τ r s)))=
        Nat.card (ComponentPalette.Component τ r s P) := by
  have hT : matchingSetoid (angularMatching τ r s hshape) ≤ Setoid.ker (slotRow τ r s) := by
    rintro z w (h|h)
    · exact congrArg (slotRow τ r s) h
    · change slotRow τ r s z=slotRow τ r s w
      rw [h,angularMatching_row]
  have hj : (pairSetoid (rawMatching τ r s P) (angularMatching τ r s hshape) ⊔
      matchingSetoid (circleMatching τ r s hshape)) ⊔ Setoid.ker (slotRow τ r s)=
        wholeSetoid τ r s P := by
    calc
      _=(matchingSetoid (rawMatching τ r s P) ⊔
          (matchingSetoid (angularMatching τ r s hshape) ⊔ Setoid.ker (slotRow τ r s))) ⊔
            matchingSetoid (circleMatching τ r s hshape) := by
        change ((matchingSetoid (rawMatching τ r s P) ⊔ matchingSetoid (angularMatching τ r s hshape)) ⊔
          matchingSetoid (circleMatching τ r s hshape)) ⊔ Setoid.ker (slotRow τ r s)=_
        ac_rfl
      _=(matchingSetoid (rawMatching τ r s P) ⊔ Setoid.ker (slotRow τ r s)) ⊔
          matchingSetoid (circleMatching τ r s hshape) := by rw [sup_eq_right.mpr hT]
      _=wholeSetoid τ r s P := by rw [circleMatching_setoid];rfl
  rw [hj]
  exact wholeComponents_card_eq_armComponents τ r s hshape hK P

/-- The actual retained-lift Euler ledger. X supplies actual P/T
exclusion only; all row, circle, face and whole-component terms are
computed on the SAME original colored matching. -/
theorem retained_unsubtracted_euler (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K)
    (P : ComponentPalette.RawPairing τ r s) (X : ComponentPalette.SameRawLabels τ r s P d m) :
    2*Nat.card (Quotient (rowSetoid τ r s P))+Nat.card (Quotient (circleSetoid τ r s P))+
      angularPairSlack τ r s hshape P+K+1 ≤ 2*physicalRowCount τ r s+
        2*Nat.card (ComponentPalette.Component τ r s P) := by
  have he:=ThreeMatching.row_join_euler (rawMatching τ r s P) (circleMatching τ r s hshape)
    (angularMatching τ r s hshape) (Setoid.ker (slotRow τ r s))
  have hr:=row_join_classes_card τ r s hshape P
  change Nat.card (Quotient (pairSetoid (rawMatching τ r s P) (angularMatching τ r s hshape) ⊔
    Setoid.ker (slotRow τ r s)))=Nat.card (Quotient (rowSetoid τ r s P)) at hr
  rw [hr,circle_pair_classes_card τ r s hshape P,slot_card τ r s hshape,
    whole_join_classes_card τ r s hshape hK P] at he
  have hf:=qt_faces_ge_rows_add_copies_add_one τ r s hshape hK
  have ht:=angularPairSlack_add_ptClassCount τ r s hshape P X
  change 2*Nat.card (Quotient (rowSetoid τ r s P))+Nat.card (Quotient (circleSetoid τ r s P))+
    Nat.card (Quotient (pairSetoid (circleMatching τ r s hshape) (angularMatching τ r s hshape))) ≤ 
      4*physicalRowCount τ r s/2+ptClassCount τ r s hshape P+
        2*Nat.card (ComponentPalette.Component τ r s P) at he
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end

/-! ## `lift_projector_component_sum` -/

section

/-! Exact cancellation and one-component averaging on the ACTUAL
fixed-P retained-lift palette. Both signed projector branches stay
together until cancellation. The absolute masked estimate removes
one computed component and is suitable for later iteration; it makes
no independence, global rank, physical Euler or moment assumption. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette
open GramRankOne InitialWrapHermite
variable {K d m : ℕ}

noncomputable def componentFiber (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) : Finset (Fin K) :=
  Finset.univ.filter (fun b=>armClass τ r s P (some b)=g)

noncomputable def projectorCoefficient {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} (B : Finset (Fin K)) (X : SameRawLabels τ r s P d m) : ℝ :=
  ∏b∈B,traceFreeDiagonalWeight (leftMiddle X b) (rightMiddle X b)
noncomputable def absoluteCoefficient {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} (B : Finset (Fin K)) (X : SameRawLabels τ r s P d m) : ℝ :=
  ∏b∈B,|traceFreeDiagonalWeight (leftMiddle X b) (rightMiddle X b)|

theorem absoluteCoefficient_nonneg {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} (B : Finset (Fin K)) (X : SameRawLabels τ r s P d m) :
    0 ≤ absoluteCoefficient B X := Finset.prod_nonneg (fun _ _=>abs_nonneg _)
theorem abs_projectorCoefficient {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} (B : Finset (Fin K)) (X : SameRawLabels τ r s P d m) :
    |projectorCoefficient B X|=absoluteCoefficient B X := Finset.abs_prod _ _

theorem projector_translate_abs_sum_le_two (hd : d ≠ 0) (a c : Fin d) :
    (∑t : Fin d,|traceFreeDiagonalWeight a (finCycle t c)|) ≤ 2 := by
  let : NeZero d := ⟨hd⟩
  have hdi : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hp (x : Fin d) : |traceFreeDiagonalWeight a x| ≤ 
      (if x=a then (1 : ℝ) else 0)+(d : ℝ)⁻¹ := by
    have hi : (0 : ℝ) ≤ if x=a then 1 else 0 := by split_ifs <;> norm_num
    simpa only [traceFreeDiagonalWeight,abs_of_nonneg hi,abs_of_nonneg hdi] using
      (abs_sub (if x=a then (1 : ℝ) else 0) (d : ℝ)⁻¹)
  calc
    _=∑t : Fin d,|traceFreeDiagonalWeight a (finCycle c t)| := by
      apply Finset.sum_congr rfl
      intro t _
      rw [finCycle_apply,finCycle_apply,add_comm]
    _=∑t : Fin d,|traceFreeDiagonalWeight a t| :=
      Equiv.sum_comp (finCycle c) (fun t : Fin d=>|traceFreeDiagonalWeight a t|)
    _ ≤ ∑t : Fin d,((if t=a then (1 : ℝ) else 0)+(d : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun t _=>hp t)
    _=2 := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_inv_cancel₀ hdR]
      norm_num

theorem projectorCoefficient_recolor_singleton
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (g : Component τ r s P) (hg : g ≠ armClass τ r s P none) (b0 : Fin K)
    (hSingle : ∀b,armClass τ r s P (some b)=g  ↔  b=b0)
    (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) :
    projectorCoefficient Finset.univ (recolorEquiv τ r s P g hg π X)=
      traceFreeDiagonalWeight (leftMiddle X b0) (π (rightMiddle X b0))*
        projectorCoefficient (Finset.univ.erase b0) X := by
  unfold projectorCoefficient
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
  congr 1
  · rw [recolorEquiv_leftMiddle,recolorEquiv_rightMiddle,
      ite_eq_left ((hSingle b0).mpr rfl)]
  · apply Finset.prod_congr rfl
    intro b hb
    have hn : armClass τ r s P (some b) ≠ g := by
      intro h
      exact (Finset.mem_erase.mp hb).1 ((hSingle b).mp h)
    rw [recolorEquiv_leftMiddle,recolorEquiv_rightMiddle,ite_eq_right hn]

/-- A detached ONE-B-arm component cancels in the COMPLETE signed
palette. Sample labels may coincide across different components. -/
theorem projector_sum_eq_zero_of_singleton_component (hd : d ≠ 0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (g : Component τ r s P) (hg : g ≠ armClass τ r s P none) (b0 : Fin K)
    (hSingle : ∀b,armClass τ r s P (some b)=g  ↔  b=b0) :
    (∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X)=0 := by
  have hEach (X : SameRawLabels τ r s P d m) :
      (∑t : Fin d,projectorCoefficient Finset.univ
        (recolorEquiv τ r s P g hg (finCycle t) X))=0 := by
    simp_rw [projectorCoefficient_recolor_singleton τ r s P g hg b0 hSingle]
    rw [←Finset.sum_mul,SchurSourcePhysical.sum_traceFreeDiagonalWeight_translate hd,zero_mul]
  have hm : (d : ℝ)*(∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X)=0 := by
    calc
      _=∑_t : Fin d,∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _=∑t : Fin d,∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ
          (recolorEquiv τ r s P g hg (finCycle t) X) := by
        apply Finset.sum_congr rfl
        intro t _
        exact (recolor_sum_comp τ r s P g hg (finCycle t) _).symm
      _=∑X : SameRawLabels τ r s P d m,∑t : Fin d,projectorCoefficient Finset.univ
          (recolorEquiv τ r s P g hg (finCycle t) X) := Finset.sum_comm
      _=0 := by simp_rw [hEach];simp only [Finset.sum_const_zero]
  exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hd)

theorem componentFiber_card_ne_one_of_projector_sum_ne_zero (hd : d ≠ 0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (hn : (∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X) ≠ 0) :
    (componentFiber τ r s P g).card ≠ 1 := by
  intro hc
  obtain ⟨b0,hb0⟩ := Finset.card_eq_one.mp hc
  apply hn
  apply projector_sum_eq_zero_of_singleton_component hd τ r s P g hg b0
  intro b
  have hh : b∈componentFiber τ r s P g  ↔  b=b0 := by
    rw [hb0]
    exact Finset.mem_singleton
  simpa only [componentFiber,Finset.mem_filter,Finset.mem_univ,true_and] using hh

/-- Actual action formula with an arbitrary retained index mask B.
All exterior projector weights remain, so this can later be iterated. -/
theorem absoluteCoefficient_recolor (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (B : Finset (Fin K)) (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) :
    absoluteCoefficient B (recolorEquiv τ r s P g hg π X)=
      (∏b∈B.filter (fun b=>armClass τ r s P (some b)=g),
        |traceFreeDiagonalWeight (leftMiddle X b) (π (rightMiddle X b))|)*
      absoluteCoefficient (B.filter (fun b=>armClass τ r s P (some b) ≠ g)) X := by
  unfold absoluteCoefficient
  rw [←Finset.prod_filter_mul_prod_filter_not B
    (fun b=>armClass τ r s P (some b)=g)]
  congr 1
  · apply Finset.prod_congr rfl
    intro b hb
    rw [recolorEquiv_leftMiddle,recolorEquiv_rightMiddle,ite_eq_left (Finset.mem_filter.mp hb).2]
  · apply Finset.prod_congr rfl
    intro b hb
    rw [recolorEquiv_leftMiddle,recolorEquiv_rightMiddle,ite_eq_right (Finset.mem_filter.mp hb).2]

/-- One computed detached component gains2/d on the COMPLETE actual
palette. Other projector weights in that component are bounded by1;
every exterior weight is preserved literally. -/
theorem absolute_projector_component_mass_le (hd : d ≠ 0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (B : Finset (Fin K)) (b0 : Fin K) (hb0 : b0∈B)
    (hbg : armClass τ r s P (some b0)=g) :
    (d : ℝ)*(∑X : SameRawLabels τ r s P d m,absoluteCoefficient B X) ≤ 
      2*(∑X : SameRawLabels τ r s P d m,
        absoluteCoefficient (B.filter (fun b=>armClass τ r s P (some b) ≠ g)) X) := by
  let F := B.filter (fun b=>armClass τ r s P (some b)=g)
  let E := B.filter (fun b=>armClass τ r s P (some b) ≠ g)
  have h0 : b0∈F := Finset.mem_filter.mpr ⟨hb0,hbg⟩
  have hEach (X : SameRawLabels τ r s P d m) :
      (∑t : Fin d,absoluteCoefficient B (recolorEquiv τ r s P g hg (finCycle t) X)) ≤ 
        2*absoluteCoefficient E X := by
    have hp (t : Fin d) : absoluteCoefficient B (recolorEquiv τ r s P g hg (finCycle t) X) ≤ 
        |traceFreeDiagonalWeight (leftMiddle X b0) (finCycle t (rightMiddle X b0))| *
          absoluteCoefficient E X := by
      rw [absoluteCoefficient_recolor]
      change (∏b∈F,|traceFreeDiagonalWeight (leftMiddle X b) (finCycle t (rightMiddle X b))|)*
        absoluteCoefficient E X ≤ _
      apply mul_le_mul_of_nonneg_right _ (absoluteCoefficient_nonneg E X)
      rw [←Finset.mul_prod_erase _ _ h0]
      have hrest : (∏b∈F.erase b0,
          |traceFreeDiagonalWeight (leftMiddle X b) (finCycle t (rightMiddle X b))|) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro b _;exact abs_nonneg _
        · intro b _;exact VerticalTraceFreeDiagonalWick.abs_traceFreeDiagonalWeight_le_one hd _ _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
    calc
      _ ≤ ∑t : Fin d,|traceFreeDiagonalWeight (leftMiddle X b0) (finCycle t (rightMiddle X b0))| *
          absoluteCoefficient E X := Finset.sum_le_sum (fun t _=>hp t)
      _=(∑t : Fin d,|traceFreeDiagonalWeight (leftMiddle X b0) (finCycle t (rightMiddle X b0))|)*
          absoluteCoefficient E X := (Finset.sum_mul _ _ _).symm
      _ ≤ 2*absoluteCoefficient E X := mul_le_mul_of_nonneg_right
        (projector_translate_abs_sum_le_two hd _ _) (absoluteCoefficient_nonneg E X)
  calc
    _=∑_t : Fin d,∑X : SameRawLabels τ r s P d m,absoluteCoefficient B X := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=∑t : Fin d,∑X : SameRawLabels τ r s P d m,
        absoluteCoefficient B (recolorEquiv τ r s P g hg (finCycle t) X) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (recolor_sum_comp τ r s P g hg (finCycle t) _).symm
    _=∑X : SameRawLabels τ r s P d m,∑t : Fin d,
        absoluteCoefficient B (recolorEquiv τ r s P g hg (finCycle t) X) := Finset.sum_comm
    _ ≤ ∑X : SameRawLabels τ r s P d m,2*absoluteCoefficient E X :=
      Finset.sum_le_sum (fun X _=>hEach X)
    _=_ := (Finset.mul_sum _ _ _).symm

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette

end

/-! ## `lift_surviving_components` -/

section

/-! Component counts for the complete signed palette of the actual retained
rectangle. Every component is a quotient of an original arm address. A
detached component has at least one B arm, and a nonzero signed sum excludes
exactly one B arm. No physical connectivity or label-count bound is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette
variable {K d m : ℕ}

noncomputable instance componentFintype (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) : Fintype (Component τ r s P) := Fintype.ofFinite _

noncomputable def detachedComponents (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) : Finset (Component τ r s P) :=
  Finset.univ.erase (armClass τ r s P none)

theorem mem_detachedComponents (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) :
    g ∈ detachedComponents τ r s P  ↔  g  ≠  armClass τ r s P none := by
  simp only [detachedComponents,Finset.mem_erase,Finset.mem_univ,and_true]

theorem detachedComponents_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) :
    (detachedComponents τ r s P).card=Nat.card (Component τ r s P)-1 := by
  simp only [detachedComponents,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Nat.card_eq_fintype_card]

theorem exists_arm_of_detached (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P)
    (hg : g  ≠  armClass τ r s P none) :
    ∃b : Fin K,armClass τ r s P (some b)=g := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep g
  cases a with
  | none => exact False.elim (hg ha.symm)
  | some b => exact ⟨b,ha⟩

theorem componentFiber_nonempty_of_detached (τ : Fin K → FramedShape)
    (r s : Fin K → ℕ) (P : RawPairing τ r s) (g : Component τ r s P)
    (hg : g  ≠  armClass τ r s P none) :
    (componentFiber τ r s P g).Nonempty := by
  obtain ⟨b,hb⟩ := exists_arm_of_detached τ r s P g hg
  exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩⟩

theorem componentFiber_card_ge_two_of_projector_sum_ne_zero (hd : d  ≠  0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (g : Component τ r s P) (hg : g  ≠  armClass τ r s P none)
    (hn : (∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X)  ≠  0) :
    2  ≤  (componentFiber τ r s P g).card := by
  have hp := Finset.card_pos.mpr (componentFiber_nonempty_of_detached τ r s P g hg)
  have hn1 := componentFiber_card_ne_one_of_projector_sum_ne_zero hd τ r s P g hg hn
  omega

theorem sum_componentFiber_card_le (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (D : Finset (Component τ r s P)) :
    (∑g ∈ D,(componentFiber τ r s P g).card)  ≤  K := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin K))
    D (fun b=>armClass τ r s P (some b))
  have hl := Finset.card_le_card (Finset.filter_subset
    (fun b=>armClass τ r s P (some b) ∈ D) (Finset.univ : Finset (Fin K)))
  calc
    _=(Finset.univ.filter (fun b=>armClass τ r s P (some b) ∈ D)).card := h
    _  ≤  (Finset.univ : Finset (Fin K)).card := hl
    _=K := by simp only [Finset.card_univ,Fintype.card_fin]

theorem twice_detachedComponents_card_le_of_projector_sum_ne_zero (hd : d  ≠  0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (hn : (∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X)  ≠  0) :
    2*(detachedComponents τ r s P).card  ≤  K := by
  calc
    _=∑_g ∈ detachedComponents τ r s P,2 := by simp [mul_comm]
    _  ≤  ∑g ∈ detachedComponents τ r s P,(componentFiber τ r s P g).card := by
      apply Finset.sum_le_sum
      intro g hg
      exact componentFiber_card_ge_two_of_projector_sum_ne_zero hd τ r s P g
        ((mem_detachedComponents τ r s P g).mp hg) hn
    _  ≤  K := sum_componentFiber_card_le τ r s P _

theorem component_card_le_half_add_one_of_projector_sum_ne_zero (q : ℕ) (hd : d  ≠  0)
    (τ : Fin (2*q) → FramedShape) (r s : Fin (2*q) → ℕ) (P : RawPairing τ r s)
    (hn : (∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X)  ≠  0) :
    Nat.card (Component τ r s P)  ≤  q+1 := by
  have h := twice_detachedComponents_card_le_of_projector_sum_ne_zero hd τ r s P hn
  rw [detachedComponents_card] at h
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette

end

/-! ## `lift_projector_mass` -/

section

/-! Iteration of the proved actual component action. Exterior projector
weights remain throughout the induction. The final cardinal is the actual
constrained palette, not an assumed decoder or a supplied moment estimate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette
variable {K d m : ℕ}

noncomputable def outsideComponentMask (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (D : Finset (Component τ r s P)) : Finset (Fin K) :=
  Finset.univ.filter (fun b=>armClass τ r s P (some b) ∉ D)

theorem outsideComponentMask_empty (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) : outsideComponentMask τ r s P ∅=Finset.univ := by
  simp only [outsideComponentMask,Finset.notMem_empty,not_false_eq_true,Finset.filter_true]

theorem outsideComponentMask_insert (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (D : Finset (Component τ r s P)) (g : Component τ r s P) :
    (outsideComponentMask τ r s P D).filter (fun b=>armClass τ r s P (some b)  ≠  g)=
      outsideComponentMask τ r s P (insert g D) := by
  ext b
  simp only [outsideComponentMask,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,not_or]
  exact and_comm

theorem absoluteCoefficient_le_one (hd : d  ≠  0) {τ : Fin K → FramedShape}
    {r s : Fin K → ℕ} {P : RawPairing τ r s} (B : Finset (Fin K))
    (X : SameRawLabels τ r s P d m) : absoluteCoefficient B X  ≤  1 := by
  apply Finset.prod_le_one₀
  · intro b _;exact abs_nonneg _
  · intro b _;exact VerticalTraceFreeDiagonalWick.abs_traceFreeDiagonalWeight_le_one hd _ _

theorem absolute_projector_mask_mass_le (hd : d  ≠  0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s)
    (D : Finset (Component τ r s P))
    (hD : ∀g ∈ D,g  ≠  armClass τ r s P none) :
    (d : ℝ)^D.card*(∑X : SameRawLabels τ r s P d m,absoluteCoefficient Finset.univ X)  ≤ 
      2^D.card*(∑X : SameRawLabels τ r s P d m,
        absoluteCoefficient (outsideComponentMask τ r s P D) X) := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.card_empty,pow_zero,one_mul,outsideComponentMask_empty,le_refl]
  | @insert g D hgD ih =>
      have hg := hD g (Finset.mem_insert_self _ _)
      have hD' : ∀a ∈ D,a  ≠  armClass τ r s P none :=
        fun a ha=>hD a (Finset.mem_insert_of_mem ha)
      obtain ⟨b,hb⟩ := exists_arm_of_detached τ r s P g hg
      have hbM : b ∈ outsideComponentMask τ r s P D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b,by simpa only [hb] using hgD⟩
      have hstep := absolute_projector_component_mass_le (m:=m) hd τ r s P g hg
        (outsideComponentMask τ r s P D) b hbM hb
      rw [outsideComponentMask_insert] at hstep
      rw [Finset.card_insert_of_notMem hgD,pow_succ,pow_succ]
      calc
        _=(d : ℝ)*((d : ℝ)^D.card*
          (∑X : SameRawLabels τ r s P d m,absoluteCoefficient Finset.univ X)) := by ring
        _  ≤  (d : ℝ)*(2^D.card*(∑X : SameRawLabels τ r s P d m,
          absoluteCoefficient (outsideComponentMask τ r s P D) X)) :=
          mul_le_mul_of_nonneg_left (ih hD') (Nat.cast_nonneg d)
        _=2^D.card*((d : ℝ)*(∑X : SameRawLabels τ r s P d m,
          absoluteCoefficient (outsideComponentMask τ r s P D) X)) := by ring
        _  ≤  2^D.card*(2*(∑X : SameRawLabels τ r s P d m,
          absoluteCoefficient (outsideComponentMask τ r s P (insert g D)) X)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _=_ := by ring

theorem absolute_projector_mass_le_actual_palette_card (hd : d  ≠  0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s) :
    (d : ℝ)^(Nat.card (Component τ r s P)-1)*
      (∑X : SameRawLabels τ r s P d m,absoluteCoefficient Finset.univ X)  ≤ 
      2^(Nat.card (Component τ r s P)-1)*(Nat.card (SameRawLabels τ r s P d m) : ℝ) := by
  have h := absolute_projector_mask_mass_le (m:=m) hd τ r s P (detachedComponents τ r s P)
    (fun g hg=>(mem_detachedComponents τ r s P g).mp hg)
  rw [detachedComponents_card] at h
  have hmass : (∑X : SameRawLabels τ r s P d m,
      absoluteCoefficient (outsideComponentMask τ r s P (detachedComponents τ r s P)) X)  ≤ 
      (Nat.card (SameRawLabels τ r s P d m) : ℝ) := by
    calc
      _  ≤  ∑_X : SameRawLabels τ r s P d m,(1 : ℝ) :=
        Finset.sum_le_sum (fun X _=>absoluteCoefficient_le_one hd _ X)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
        Nat.card_eq_fintype_card]
  exact h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))

theorem signed_projector_mass_le_actual_palette_card (hd : d  ≠  0)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s) :
    (d : ℝ)^(Nat.card (Component τ r s P)-1)*
      |∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X|  ≤ 
      2^(Nat.card (Component τ r s P)-1)*(Nat.card (SameRawLabels τ r s P d m) : ℝ) := by
  have h : |∑X : SameRawLabels τ r s P d m,projectorCoefficient Finset.univ X|  ≤ 
      ∑X : SameRawLabels τ r s P d m,absoluteCoefficient Finset.univ X := by
    simpa only [abs_projectorCoefficient] using
      (Finset.abs_sum_le_sum_abs (fun X : SameRawLabels τ r s P d m=>
        projectorCoefficient Finset.univ X) Finset.univ)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (absolute_projector_mass_le_actual_palette_card hd τ r s P)

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette

end

/-! ## `lift_dimension_mass` -/

section

/-! The effective exponent uses the unsubtracted Euler inequality. In
particular no possibly negative raw deficit is truncated to a natural.
Every geometric hypothesis below is discharged on the same actual palette. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport
variable {K d m : ℕ}

private theorem retained94_normalize_pow_room {D W : ℝ} {a b c n q : ℕ}
    (hD : 1  ≤  D) (hm : D^a*W  ≤  2^a*D^c) (hroom : c+n  ≤  b+a) (ha : a  ≤  q) :
    D⁻¹^b*W  ≤  2^q*D⁻¹^n := by
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hDa : 0 < D^a := pow_pos hDp _
  have hDn : 0 < D^n := pow_pos hDp _
  have hDb : 0 < D^b := pow_pos hDp _
  have hmul : D^a*(W*D^n)  ≤  D^a*(2^q*D^b) := by
    calc
      _=(D^a*W)*D^n := by ring
      _  ≤  (2^a*D^c)*D^n := mul_le_mul_of_nonneg_right hm hDn.le
      _=2^a*D^(c+n) := by rw [pow_add];ring
      _  ≤  2^q*D^(b+a) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  2) ha)
          (pow_le_pow_right₀ hD hroom) (by positivity) (by positivity)
      _=D^a*(2^q*D^b) := by rw [pow_add];ring
  have hfin : W*D^n  ≤  2^q*D^b := le_of_mul_le_mul_left hmul hDa
  have hleft : (D⁻¹^b*W)*(D^b*D^n)=W*D^n := by
    rw [inv_pow]
    field_simp [hDp.ne']
  have hright : (2^q*D⁻¹^n)*(D^b*D^n)=2^q*D^b := by
    rw [inv_pow]
    field_simp [hDp.ne']
  have hprod : (D⁻¹^b*W)*(D^b*D^n) ≤ (2^q*D⁻¹^n)*(D^b*D^n) := by
    rw [hleft,hright]
    exact hfin
  exact le_of_mul_le_mul_right hprod (mul_pos hDb hDn)

/-- The actual palette cardinal, with the true component projector gain.
No decoder, connectedness, power-count or dimension-gain premise is given. -/
theorem signed_projector_mass_le_class_powers (hd : d  ≠  0) (hm : m  ≤  d^2)
    (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : ComponentPalette.RawPairing τ r s) :
    (d : ℝ)^(Nat.card (ComponentPalette.Component τ r s P)-1)*
      |∑X : ComponentPalette.SameRawLabels τ r s P d m,
        ComponentPalette.projectorCoefficient Finset.univ X|  ≤ 
      2^(Nat.card (ComponentPalette.Component τ r s P)-1)*
        (d : ℝ)^(2*Nat.card (Quotient (rowSetoid τ r s P))+
          Nat.card (Quotient (circleSetoid τ r s P))) := by
  let R := Nat.card (Quotient (rowSetoid τ r s P))
  let C := Nat.card (Quotient (circleSetoid τ r s P))
  have hcard : (Nat.card (ComponentPalette.SameRawLabels τ r s P d m) : ℝ)  ≤ 
      (m : ℝ)^R*(d : ℝ)^C := by
    exact_mod_cast sameRawLabels_card_le (τ:=τ) (r:=r) (s:=s) (P:=P) (d:=d) (m:=m)
  have hmR : (m : ℝ)  ≤  (d : ℝ)^2 := by exact_mod_cast hm
  have hcount : (Nat.card (ComponentPalette.SameRawLabels τ r s P d m) : ℝ)  ≤ 
      (d : ℝ)^(2*R+C) := by
    calc
      _  ≤  (m : ℝ)^R*(d : ℝ)^C := hcard
      _  ≤  ((d : ℝ)^2)^R*(d : ℝ)^C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hmR R) (by positivity)
      _=(d : ℝ)^(2*R+C) := by rw [←pow_mul,←pow_add]
  exact (ComponentPalette.signed_projector_mass_le_actual_palette_card hd τ r s P).trans
    (mul_le_mul_of_nonneg_left hcount (by positivity))

/-- The normalization is the literal Gaussian degree: 4E slots give d^-2E. -/
noncomputable def signedPaletteMass (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) (d m : ℕ) : ℝ :=
  (d : ℝ)⁻¹^(2*physicalRowCount τ r s)*
    ∑X : ComponentPalette.SameRawLabels τ r s P d m,
      ComponentPalette.projectorCoefficient Finset.univ X

private theorem retained94_nonzero_palette_witness (τ : Fin K → FramedShape)
    (r s : Fin K → ℕ) (P : ComponentPalette.RawPairing τ r s)
    (hn : (∑X : ComponentPalette.SameRawLabels τ r s P d m,
      ComponentPalette.projectorCoefficient Finset.univ X)  ≠  0) :
    Nonempty (ComponentPalette.SameRawLabels τ r s P d m) := by
  by_contra hX
  let : IsEmpty (ComponentPalette.SameRawLabels τ r s P d m) := not_nonempty_iff.mp hX
  apply hn
  simp only [Finset.univ_eq_empty,Finset.sum_empty]

/-- Sharp computed dimension mass for each literal 2q-copy retained palette.
The zero case is included; the nonzero case supplies its own admissible
numerical witness and its own G<=q+1 component bound. -/
theorem signedPaletteMass_abs_le_own_dimension (q : ℕ) (hq : 0 < q)
    (hd : 0 < d) (hm : m  ≤  d^2) (τ : Fin (2*q) → FramedShape)
    (r s : Fin (2*q) → ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : ComponentPalette.RawPairing τ r s) :
    |signedPaletteMass τ r s P d m|  ≤ 
      2^q*(d : ℝ)⁻¹^(q-1+angularPairSlack τ r s hshape P) := by
  let W : ℝ := ∑X : ComponentPalette.SameRawLabels τ r s P d m,
    ComponentPalette.projectorCoefficient Finset.univ X
  by_cases hz : W=0
  · change |(d : ℝ)⁻¹^(2*physicalRowCount τ r s)*W|  ≤  _
    rw [hz,mul_zero,abs_zero]
    positivity
  · obtain ⟨X⟩ := retained94_nonzero_palette_witness τ r s P hz
    let E := physicalRowCount τ r s
    let R := Nat.card (Quotient (rowSetoid τ r s P))
    let C := Nat.card (Quotient (circleSetoid τ r s P))
    let G := Nat.card (ComponentPalette.Component τ r s P)
    let t := angularPairSlack τ r s hshape P
    have hG : G  ≤  q+1 :=
      ComponentPalette.component_card_le_half_add_one_of_projector_sum_ne_zero q hd.ne' τ r s P hz
    have hGp : 0 < G := by
      let : Nonempty (ComponentPalette.Component τ r s P) :=
        ⟨ComponentPalette.armClass τ r s P none⟩
      exact Nat.card_pos
    have heuler : 2*R+C+t+2*q+1  ≤  2*E+2*G :=
      retained_unsubtracted_euler τ r s hshape (by omega) P X
    have hroom : (2*R+C)+(q-1+t)  ≤  2*E+(G-1) := by omega
    have ha : G-1  ≤  q := by omega
    have hD : (1 : ℝ)  ≤  d := by exact_mod_cast hd
    have hmass : (d : ℝ)^(G-1)*|W|  ≤  2^(G-1)*(d : ℝ)^(2*R+C) :=
      signed_projector_mass_le_class_powers hd.ne' hm τ r s P
    have h := retained94_normalize_pow_room hD hmass hroom ha
    change |(d : ℝ)⁻¹^(2*E)*W| ≤ 2^q*(d : ℝ)⁻¹^(q-1+t)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (d : ℝ)⁻¹^(2*E) by positivity)]
    exact h

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end
