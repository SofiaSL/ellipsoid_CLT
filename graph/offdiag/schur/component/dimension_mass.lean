import graph.offdiag.schur.surviving
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Dimension mass

This module collects the following parts, each in its own section:

- `absolute_average`: Genuine absolute coordinate gain from each surviving root component
- `label_mass`: Actual surviving label mass loses one d-factor per root component
- `continuation_ledger`: Exact Schur dimension ledger with the genuine root-component gain
- `dimension_mass`: Exact normalized Schur label mass with its actual component deficit
-/

/-! ## `absolute_average` -/

section

/-! # Genuine absolute coordinate gain from each surviving root component

The coordinate action is a bijection of the constrained SAME-raw label
fiber. Each surviving component has two actual projected roots. Their
translated projector rows have squared norm at most one, so averaging the
whole component removes one ambient coordinate factor, with no constant
per source row or free-walk length.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurAverageQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

private theorem sum_sq_weight_translate_le_one {d : ℕ} (hd : d≠0) (a c : Fin d) :
    (∑t : Fin d,|traceFreeDiagonalWeight a (finCycle t c)|^2)≤1:=by
  let : NeZero d:=⟨hd⟩
  calc
    _=∑t : Fin d,|traceFreeDiagonalWeight a (finCycle c t)|^2:=by
      apply Finset.sum_congr rfl
      intro t _
      rw [finCycle_apply,finCycle_apply,add_comm]
    _=∑t : Fin d,|traceFreeDiagonalWeight a t|^2:=Equiv.sum_comp (finCycle c) (fun t : Fin d=>|traceFreeDiagonalWeight a t|^2)
    _≤1:=VerticalTraceFreeDiagonalWick.sum_abs_traceFreeDiagonalWeight_pow_le_one hd a (by omega)

omit [Fintype I] in
/-- Two distinct original root factors suffice even when their numerical
coordinates coincide. The remaining actual root factors only decrease the
absolute product. -/
theorem sum_abs_root_product_translate_le_one {d : ℕ} (hd : d≠0)
    (a : Fin d) (F : Finset I) (x : I→ Fin d) (b0 b1 : I)
    (h0 : b0∈F) (h1 : b1∈F) (hne : b0≠b1) :
    (∑t : Fin d,∏b∈F,|traceFreeDiagonalWeight a (finCycle t (x b))|)≤1:=by
  have h1' : b1∈F.erase b0:=Finset.mem_erase.mpr ⟨hne.symm,h1⟩
  have hp (t : Fin d) :
      2*(∏b∈F,|traceFreeDiagonalWeight a (finCycle t (x b))|)≤
        |traceFreeDiagonalWeight a (finCycle t (x b0))|^2+
          |traceFreeDiagonalWeight a (finCycle t (x b1))|^2:=by
    have hr : (∏b∈(F.erase b0).erase b1,
        |traceFreeDiagonalWeight a (finCycle t (x b))|)≤1:=by
      apply Finset.prod_le_one₀
      · intro b _;exact abs_nonneg _
      · intro b _;exact VerticalTraceFreeDiagonalWick.abs_traceFreeDiagonalWeight_le_one hd _ _
    have hh : (∏b∈F,|traceFreeDiagonalWeight a (finCycle t (x b))|)≤
        |traceFreeDiagonalWeight a (finCycle t (x b0))| *
          |traceFreeDiagonalWeight a (finCycle t (x b1))|:=by
      rw [←Finset.mul_prod_erase _ _ h0,←Finset.mul_prod_erase _ _ h1']
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) (abs_nonneg _)
    nlinarith [sq_nonneg (|traceFreeDiagonalWeight a (finCycle t (x b0))|-
      |traceFreeDiagonalWeight a (finCycle t (x b1))|)]
  have hs:=Finset.sum_le_sum (fun t (_ : t∈(Finset.univ : Finset (Fin d)))=>hp t)
  have hq0:=sum_sq_weight_translate_le_one hd a (x b0)
  have hq1:=sum_sq_weight_translate_le_one hd a (x b1)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hs
  linarith

noncomputable def componentAbsoluteCoefficient {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (A : Finset (Quotient (coordinateConstraintSetoid τ l s P)))
    (X : GeneratedLabels τ l s P d m) (a : Fin d) : ℝ:=
  ∏b : I,if rootConstraintClass τ l s P b∈A then
    |traceFreeDiagonalWeight a (X.circle (rootCircleClass τ l s P b))| else 1

theorem componentAbsoluteCoefficient_nonneg {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (A : Finset (Quotient (coordinateConstraintSetoid τ l s P)))
    (X : GeneratedLabels τ l s P d m) (a : Fin d) :
    0≤ componentAbsoluteCoefficient τ l s P A X a:=by
  apply Finset.prod_nonneg
  intro b _
  split_ifs <;> positivity

theorem componentAbsoluteCoefficient_recolor_insert {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (A : Finset (Quotient (coordinateConstraintSetoid τ l s P)))
    (K : Quotient (coordinateConstraintSetoid τ l s P)) (hK : K∉A)
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l s P d m) (a : Fin d) :
    componentAbsoluteCoefficient τ l s P (insert K A)
      (generatedLabelsRecolorEquiv τ l s P K π X) a=
      (∏b∈rootConstraintFiber τ l s P K,
        |traceFreeDiagonalWeight a (π (X.circle (rootCircleClass τ l s P b)))|)*
          componentAbsoluteCoefficient τ l s P A X a:=by
  unfold componentAbsoluteCoefficient
  rw [rootConstraintFiber,Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rw [generatedLabelsRecolorEquiv_circle]
  change (if rootConstraintClass τ l s P b∈insert K A then
      |traceFreeDiagonalWeight a (if rootConstraintClass τ l s P b=K then
        π (X.circle (rootCircleClass τ l s P b)) else X.circle (rootCircleClass τ l s P b))| else 1)=_
  by_cases hb : rootConstraintClass τ l s P b=K
  · have hn : rootConstraintClass τ l s P b∉A:=by simpa only [hb] using hK
    simp only [hb,hK,Finset.mem_insert_self,ite_true,ite_false,mul_one]
  · simp only [Finset.mem_insert,hb,false_or,ite_false]
    split_ifs <;> simp

/-- This inequality averages over the actual whole constrained label fiber,
including every original source embedding. -/
theorem componentAbsoluteCoefficient_insert_mass {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (hP : ¬HasSingleRootConstraintComponent τ l s P)
    (A : Finset (Quotient (coordinateConstraintSetoid τ l s P)))
    (K : Quotient (coordinateConstraintSetoid τ l s P)) (hK : K∉A)
    (hmem : K∈rootConstraintComponents τ l s P) (a : Fin d) :
    (d : ℝ)*(∑X : GeneratedLabels τ l s P d m,
      componentAbsoluteCoefficient τ l s P (insert K A) X a)≤
      ∑X : GeneratedLabels τ l s P d m,componentAbsoluteCoefficient τ l s P A X a:=by
  obtain ⟨b0,hb0,hc0⟩:=Finset.mem_image.mp hmem
  have h0 : b0∈rootConstraintFiber τ l s P K:=Finset.mem_filter.mpr ⟨hb0,hc0⟩
  have hp : 1<(rootConstraintFiber τ l s P K).card:=by
    have hn:=rootConstraintFiber_card_ne_one τ l s P hP K
    have hz:=Finset.card_pos.mpr ⟨b0,h0⟩
    omega
  obtain ⟨b1,h1,hne⟩:=Finset.exists_mem_ne hp b0
  have hEach (X : GeneratedLabels τ l s P d m) :
      (∑t : Fin d,componentAbsoluteCoefficient τ l s P (insert K A)
        (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a)≤
      componentAbsoluteCoefficient τ l s P A X a:=by
    simp_rw [componentAbsoluteCoefficient_recolor_insert τ l s P A K hK]
    rw [←Finset.sum_mul]
    have hb:=sum_abs_root_product_translate_le_one hd a (rootConstraintFiber τ l s P K)
      (fun b=>X.circle (rootCircleClass τ l s P b)) b0 b1 h0 h1 hne.symm
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb
      (componentAbsoluteCoefficient_nonneg τ l s P A X a)
  calc
    _=∑_t : Fin d,∑X : GeneratedLabels τ l s P d m,
        componentAbsoluteCoefficient τ l s P (insert K A) X a:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=∑t : Fin d,∑X : GeneratedLabels τ l s P d m,
        componentAbsoluteCoefficient τ l s P (insert K A)
          (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a:=by
      apply Finset.sum_congr rfl
      intro t _
      exact (generatedLabelsRecolor_sum_comp τ l s P K (finCycle t)
        (fun X=>componentAbsoluteCoefficient τ l s P (insert K A) X a)).symm
    _=∑X : GeneratedLabels τ l s P d m,∑t : Fin d,
        componentAbsoluteCoefficient τ l s P (insert K A)
          (generatedLabelsRecolorEquiv τ l s P K (finCycle t) X) a:=Finset.sum_comm
    _≤_:=Finset.sum_le_sum (fun X _=>hEach X)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `label_mass` -/

section

/-! # Actual surviving label mass loses one d-factor per root component

The finite averaging inequality is iterated over the computed root
components. Source coordinate injections and original Gram port
inequalities remain imposed throughout. No dimension-gap or moment
estimate is assumed, and there is no entropy constant per component.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurOrbitMassQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Fixed
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
  (P : RawPairing τ l s)

theorem componentAbsoluteCoefficient_power_mass (hd : d≠0)
    (hP : ¬HasSingleRootConstraintComponent τ l s P)
    (A : Finset (Quotient (coordinateConstraintSetoid τ l s P)))
    (hA : A⊆rootConstraintComponents τ l s P) (a : Fin d) :
    (d : ℝ)^A.card*(∑X : GeneratedLabels τ l s P d m,
      componentAbsoluteCoefficient τ l s P A X a)≤
        (Nat.card (GeneratedLabels τ l s P d m) : ℝ):=by
  revert hA
  induction A using Finset.induction_on with
  | empty=>
    intro _
    simp [componentAbsoluteCoefficient,Nat.card_eq_fintype_card]
  | @insert K A hK ih=>
    intro hA
    have hKA : K∈rootConstraintComponents τ l s P:=hA (Finset.mem_insert_self K A)
    have hsub : A⊆rootConstraintComponents τ l s P:=fun z hz=>hA (Finset.mem_insert_of_mem hz)
    have hs:=componentAbsoluteCoefficient_insert_mass (m:=m) hd τ l s P hP A K hK hKA a
    rw [Finset.card_insert_of_notMem hK,pow_succ]
    calc
      _=(d : ℝ)^A.card*((d : ℝ)*∑X : GeneratedLabels τ l s P d m,
          componentAbsoluteCoefficient τ l s P (insert K A) X a):=by ring
      _≤(d : ℝ)^A.card*(∑X : GeneratedLabels τ l s P d m,
          componentAbsoluteCoefficient τ l s P A X a):=
        mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg d) _)
      _≤_:=ih hsub

theorem componentAbsoluteCoefficient_all (X : GeneratedLabels τ l s P d m) (a : Fin d) :
    componentAbsoluteCoefficient τ l s P (rootConstraintComponents τ l s P) X a=
      |generatedRootCoefficient X a|:=by
  unfold componentAbsoluteCoefficient generatedRootCoefficient
  rw [Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro b _
  have hb : rootConstraintClass τ l s P b∈rootConstraintComponents τ l s P:=
    Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  rw [ite_eq_left hb]

/-- Complete true generated-label entropy, retaining every numerical
coincidence allowed by the actual source and Gram constraints. -/
theorem generatedRootCoefficient_power_abs_mass (hd : d≠0)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (a : Fin d) :
    (d : ℝ)^(rootConstraintComponents τ l s P).card*
      (∑X : GeneratedLabels τ l s P d m,|generatedRootCoefficient X a|)≤
        (Nat.card (GeneratedLabels τ l s P d m) : ℝ):=by
  have h:=componentAbsoluteCoefficient_power_mass (m:=m) τ l s P hd hP
    (rootConstraintComponents τ l s P) (Finset.Subset.refl _) a
  simpa only [componentAbsoluteCoefficient_all] using h

theorem generatedLabels_card_le_class_powers : Nat.card (GeneratedLabels τ l s P d m)≤
    m^(Nat.card (Quotient (rowSetoid τ l s P)))*
      d^(Nat.card (Quotient (circleSetoid τ l s P))):=by
  have h:=Nat.card_le_card_of_injective
    (fun X : GeneratedLabels τ l s P d m=>(X.row,X.circle)) (by
      intro X Y he
      exact GeneratedLabels.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

theorem rootConstraintComponents_card_le_circle_classes :
    (rootConstraintComponents τ l s P).card≤ Nat.card (Quotient (circleSetoid τ l s P)):=by
  have h1:=Finset.card_le_univ (rootConstraintComponents τ l s P)
  have h2:=Nat.card_le_card_of_surjective (coordinateConstraintClass τ l s P)
    (fun K=>Quotient.exists_rep K)
  have h1' : (rootConstraintComponents τ l s P).card≤
      Nat.card (Quotient (coordinateConstraintSetoid τ l s P)):=by
    simpa only [Nat.card_eq_fintype_card] using h1
  exact h1'.trans h2

/-- Every surviving ROOT-CONSTRAINT component, including one meeting an
original source embedding, removes one true ambient-coordinate factor. -/
theorem generatedRootCoefficient_abs_mass_le_component_class_powers (hd : d≠0)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (a : Fin d) :
    (∑X : GeneratedLabels τ l s P d m,|generatedRootCoefficient X a|)≤
      (m : ℝ)^(Nat.card (Quotient (rowSetoid τ l s P)))*
        (d : ℝ)^(Nat.card (Quotient (circleSetoid τ l s P))-
          (rootConstraintComponents τ l s P).card):=by
  have hc:=rootConstraintComponents_card_le_circle_classes τ l s P
  have hpow : (d : ℝ)^(Nat.card (Quotient (circleSetoid τ l s P)))=
      (d : ℝ)^(rootConstraintComponents τ l s P).card*
        (d : ℝ)^(Nat.card (Quotient (circleSetoid τ l s P))-
          (rootConstraintComponents τ l s P).card):=by
    rw [←pow_add,Nat.add_sub_of_le hc]
  have hdpos : 0<(d : ℝ)^(rootConstraintComponents τ l s P).card:=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) _
  apply (mul_le_mul_iff_right₀ hdpos).mp
  calc
    _≤(Nat.card (GeneratedLabels τ l s P d m) : ℝ):=
      generatedRootCoefficient_power_abs_mass τ l s P hd hP a
    _≤(m : ℝ)^(Nat.card (Quotient (rowSetoid τ l s P)))*
        (d : ℝ)^(Nat.card (Quotient (circleSetoid τ l s P))):=by
      exact_mod_cast (generatedLabels_card_le_class_powers (d:=d) (m:=m) τ l s P)
    _=_:=by rw [hpow];ring

/-- The final bound is on the genuine ORIGINAL numerical SAME-raw fiber. -/
theorem abs_sameRaw_root_sum_le_component_class_powers (hd : d≠0)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (a : Fin d) :
    |∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b)|≤
      (m : ℝ)^(Nat.card (Quotient (rowSetoid τ l s P)))*
        (d : ℝ)^(Nat.card (Quotient (circleSetoid τ l s P))-
          (rootConstraintComponents τ l s P).card):=by
  have he:=sameRawGeneratedLabelsEquiv.sum_comp
    (fun X : GeneratedLabels τ l s P d m=>generatedRootCoefficient X a)
  change (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))=
    ∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a at he
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (generatedRootCoefficient_abs_mass_le_component_class_powers τ l s P hd hP a)

end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `continuation_ledger` -/

section

/-! # Exact Schur dimension ledger with the genuine root-component gain

The coordinate-constraint average loses one actual coordinate-label power
per surviving root component. Keeping that gain explicitly, the original
source and free-walk sizes cancel from the exact joint continuation ledger.
The final equivalence is arithmetic, not a source sharp-count assertion.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

noncomputable local instance schurContinuationQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem schurPhysicalRow_card (τ : I → FramedShape) (l : I → ℕ) :
    Nat.card (Row τ l)=(∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I := by
  rw [Nat.card_eq_fintype_card]
  simp only [Row,VerticalRootPairGramWick.SourceRows,VerticalRootPairGramWick.WalkRows,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

 theorem schurPhysicalCircle_card (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Circle τ l)=2*((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I) := by
  have hlocal (b : I) : (τ b).interior+2=2*(τ b).squares+1:=by
    have h:=VerticalRootPairGramWick.properHorizontalShape_balanced (hshape b)
    unfold FramedShape.Balanced at h
    omega
  rw [Nat.card_eq_fintype_card]
  simp only [Circle,SourceCircles,VerticalRootPairGramWick.GramCircles,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin,hlocal,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,←Finset.sum_mul]
  omega

noncomputable def generatedComponentDeficit (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) : ℤ:=
  2*((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I : ℕ)+1-
    2*(Nat.card (Quotient (rowSetoid τ l s P)) : ℤ)-
      (Nat.card (Quotient (circleSetoid τ l s P)) : ℤ)+
        ((rootConstraintComponents τ l s P).card : ℤ)

 theorem generatedComponentDeficit_continuation_identity
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (P : RawPairing τ l s)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    2*generatedComponentDeficit τ l s P=2+
      2*(quotientContinuationCost (rowSetoid τ l s P) : ℤ)+
        (quotientContinuationCost (circleSetoid τ l s P) : ℤ)-
          2*((quotientSingletonClasses (rowSetoid τ l s P)).card : ℤ)-
            ((quotientSingletonClasses (circleSetoid τ l s P)).card : ℤ)+
              2*((rootConstraintComponents τ l s P).card : ℤ) := by
  have hr:=quotientContinuationCost_identity (rowSetoid τ l s P)
  have hc:=quotientContinuationCost_identity (circleSetoid τ l s P)
  simp only [←Nat.card_eq_fintype_card] at hr hc
  rw [schurPhysicalRow_card] at hr
  rw [schurPhysicalCircle_card τ l hshape] at hc
  have hri:=congrArg (fun n : ℕ => (n : ℤ)) hr
  have hci:=congrArg (fun n : ℕ => (n : ℤ)) hc
  unfold generatedComponentDeficit
  push_cast at hri hci ⊢
  omega

 theorem generatedComponentDeficit_ge_iff_continuation_charge
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (P : RawPairing τ l s)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) :
    (q : ℤ)≤ generatedComponentDeficit τ l s P ↔
      2*(q : ℤ)+2*((quotientSingletonClasses (rowSetoid τ l s P)).card : ℤ)+
        ((quotientSingletonClasses (circleSetoid τ l s P)).card : ℤ)≤
      2+2*(quotientContinuationCost (rowSetoid τ l s P) : ℤ)+
        (quotientContinuationCost (circleSetoid τ l s P) : ℤ)+
          2*((rootConstraintComponents τ l s P).card : ℤ) := by
  have h:=generatedComponentDeficit_continuation_identity τ l s P hshape
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `dimension_mass` -/

section

/-! # Exact normalized Schur label mass with its actual component deficit

The full original numerical fiber is summed with its projector signs
before taking its absolute value. The proved component average and actual
Gaussian normalization then give the signed dimension exponent exactly.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite GramRankOne
variable {I : Type} [Fintype I]

noncomputable local instance schurComponentMassQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem sameRaw_component_normalized_mass_le {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (P : RawPairing τ l s)
    (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (a : Fin d) :
    |∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b)| *
      (d : ℝ)⁻¹^(2*((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I))≤
        (γ/2)^(Nat.card (Quotient (rowSetoid τ l s P)))*
          (d : ℝ)^(1-generatedComponentDeficit τ l s P) := by
  let E:=(∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I
  let R:=Nat.card (Quotient (rowSetoid τ l s P))
  let C:=Nat.card (Quotient (circleSetoid τ l s P))
  let g:=(rootConstraintComponents τ l s P).card
  have hc : g≤ C:=rootConstraintComponents_card_le_circle_classes τ l s P
  have hm:=abs_sameRaw_root_sum_le_component_class_powers (m:=m) τ l s P hd.ne' hP a
  have he:=VerticalRootPairGramWick.normalizedGeneratedColorWeight_aspect E R (C-g) d m hd hcal
  have hδ : 2*(E : ℤ)+1-(2*(R : ℤ)+((C-g : ℕ) : ℤ))=
      generatedComponentDeficit τ l s P := by
    rw [Nat.cast_sub hc]
    unfold generatedComponentDeficit
    dsimp only [E,R,C,g]
    push_cast
    ring
  rw [hδ] at he
  exact (mul_le_mul_of_nonneg_right hm
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (2*E))).trans_eq he

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
