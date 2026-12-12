import graph.offdiag.gram.trace.wick
import graph.trace.free
import graph.offdiag.tracefree.diagonal
import graph.centered.hermite_copy_moments
import graph.cyclic_bipartite_incidence_count

/-!
# Centered generated label equiv

This module collects the following parts, each in its own section:

- `covariance_trace_wick`: The genuine iid second-Hermite covariance trace count
- `centered_covariance_wick`: Exact centered iid second-Hermite covariance moments
- `centered_generated_incidence`: The true row and coordinate deficit of a centered covariance witness
- `centered_generated_label_equiv`: Every genuine centered covariance configuration has exact class labels
-/

/-! ## `covariance_trace_wick` -/

section

/-! # The genuine iid second-Hermite covariance trace count

Every entry is the actual centered square of one Gaussian coordinate.
Each trace position retains two distinct ORIGINAL Hermite factor colors
of degree two. Sample and circle labels may coincide arbitrarily; the
finite Wick formula retains all of those numerical coincidences.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.H2Covariance
open InitialWrapHermite GramRankOne

noncomputable def h2Gram {d m : ℕ} (v : Fin m→ Fin d→ℝ) : Mat d:=
  (CompressedLiftGram.centeredSquareCoordinates v)ᵀ*CompressedLiftGram.centeredSquareCoordinates v

 theorem h2Gram_apply {d m : ℕ} (v : Fin m→ Fin d→ℝ) (a b : Fin d) :
    h2Gram v a b=∑i,centeredSquareCoordinate v (i,a)*centeredSquareCoordinate v (i,b):=rfl

 theorem h2Gram_isPolyFn {d m : ℕ} (a b : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>h2Gram v a b):=by
  simp only [h2Gram_apply]
  exact IsPolyFn.sum Finset.univ (fun i _=>
    (centeredSquareCoordinate_isPolyFn (i,a)).mul (centeredSquareCoordinate_isPolyFn (i,b)))

abbrev H2TraceFactor (k : ℕ):=Fin k×Fin 2
abbrev H2TraceRawLabels (k d m : ℕ):=TraceEndpoints k d×(Fin k→ Fin m)

def h2TraceCoordinate {k d m : ℕ} (l : H2TraceRawLabels k d m) (x : H2TraceFactor k) :
    Fin m×Fin d:=(l.2 x.1,if x.2.val=0 then (l.1 x.1).1 else (l.1 x.1).2)

noncomputable def h2TraceMonomial {k d m : ℕ}
    (v : Fin m→ Fin d→ℝ) (l : H2TraceRawLabels k d m) : ℝ:=
  ∏x : H2TraceFactor k,centeredSquareCoordinate v (h2TraceCoordinate l x)

abbrev H2TracePairing {k d m : ℕ} (l : H2TraceRawLabels k d m):=
  GlobalNumericPairing (fun _ : H2TraceFactor k=>2) (h2TraceCoordinate l)

abbrev H2TraceLabels (k d m : ℕ):={l : H2TraceRawLabels k d m // CyclicTraceEndpoints l.1}
abbrev H2TraceWickConfiguration (k d m : ℕ):=Σl : H2TraceLabels k d m,H2TracePairing l.val

noncomputable instance h2TraceLabelsFintype (k d m : ℕ) : Fintype (H2TraceLabels k d m):=
  Fintype.ofFinite _

 theorem h2TraceMonomial_eq {k d m : ℕ} (v : Fin m→ Fin d→ℝ)
    (e : TraceEndpoints k d) (s : Fin k→ Fin m) :
    h2TraceMonomial v (e,s)=∏b,centeredSquareCoordinate v (s b,(e b).1)*
      centeredSquareCoordinate v (s b,(e b).2):=by
  unfold h2TraceMonomial H2TraceFactor
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  simp only [Fin.prod_univ_two,h2TraceCoordinate,Fin.val_zero,Fin.val_one,
    ite_true,ite_false,show ¬(1 : ℕ)=0 from by omega]

 theorem h2TraceMonomial_isPolyFn {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>h2TraceMonomial v l):=
  IsPolyFn.prod Finset.univ (fun x _=>centeredSquareCoordinate_isPolyFn (h2TraceCoordinate l x))

 theorem product_h2Gram_entries {k d m : ℕ} (v : Fin m→ Fin d→ℝ) (e : TraceEndpoints k d) :
    (∏b,h2Gram v (e b).1 (e b).2)=∑s : Fin k→ Fin m,h2TraceMonomial v (e,s):=by
  simp only [h2Gram_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact (h2TraceMonomial_eq v e s).symm

 theorem integral_h2TraceMonomial {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    (∫v : Fin m→ Fin d→ℝ,h2TraceMonomial v l ∂gaussianSample d m)=
      (Nat.card (H2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k):=by
  have h:=integral_numeric_hermite_product_global
    (fun _ : H2TraceFactor k=>2) (h2TraceCoordinate l)
  have hexp:(∑_x : H2TraceFactor k,(2 : ℕ))/2=2*k:=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,H2TraceFactor,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_id]
    omega
  simpa only [sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,hexp,h2TraceMonomial,centeredSquareCoordinate] using h

 theorem integral_h2Gram_trace_pow_pos {k d m : ℕ} (hk : 0 < k) :
    (∫v : Fin m→ Fin d→ℝ,(h2Gram v^k).trace ∂gaussianSample d m)=
      (Nat.card (H2TraceWickConfiguration k d m) : ℝ)*(d : ℝ)⁻¹^(2*k):=by
  have htrace (v : Fin m→ Fin d→ℝ) :
      (h2Gram v^k).trace=∑e : TraceEndpoints k d,
        if CyclicTraceEndpoints e then ∏b,h2Gram v (e b).1 (e b).2 else 0:=by
    simpa only [List.ofFn_const,List.prod_replicate] using
      matrixProduct_trace_eq_cyclic_entries (fun _ : Fin k=>h2Gram v) hk
  have hentry (e : TraceEndpoints k d) :
      (∫v : Fin m→ Fin d→ℝ,
        (if CyclicTraceEndpoints e then ∏b,h2Gram v (e b).1 (e b).2 else 0) ∂gaussianSample d m)=
      ∑s : Fin k→ Fin m,if CyclicTraceEndpoints e then
        (Nat.card (H2TracePairing (e,s)) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0:=by
    by_cases he:CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      simp_rw [product_h2Gram_entries]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun s _=>integral_h2TraceMonomial (e,s))
      · intro s _
        exact (h2TraceMonomial_isPolyFn (e,s)).integrable
    · simp only [ite_eq_right he,Finset.sum_const_zero,integral_zero]
  simp_rw [htrace]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs := (Fintype.sum_prod_type (fun l : H2TraceRawLabels k d m=>
      if CyclicTraceEndpoints l.1 then
        (Nat.card (H2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)).symm
    rw [hs]
    change (∑l : H2TraceRawLabels k d m,if CyclicTraceEndpoints l.1 then
      (Nat.card (H2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)=_
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun l : H2TraceRawLabels k d m=>CyclicTraceEndpoints l.1)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [H2TraceWickConfiguration,Nat.card_sigma,Nat.cast_sum]
  · intro e _
    by_cases he:CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      exact (IsPolyFn.prod Finset.univ (fun b _=>h2Gram_isPolyFn (e b).1 (e b).2)).integrable
    · simpa only [ite_eq_right he] using (IsPolyFn.const (d := d) (m := m) 0).integrable

end EllipsoidFitting.Graph.H2Covariance

end

/-! ## `centered_covariance_wick` -/

section

/-! # Exact centered iid second-Hermite covariance moments

The centering is the actual Gaussian mean at each literal trace position.
The original degree-two colors are retained. The surviving finite count has
an actual crossing mate at every trace position, even when labels coincide.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.H2Covariance
open InitialWrapHermite GramRankOne Wick

abbrev H2Slot (k : ℕ):=H2TraceFactor k×Fin 2
abbrev H2RawPairing (k : ℕ):=Wick.Pairing (fun a : H2Slot k=>a.1)

 theorem h2Slot_fiberCount {k : ℕ} (x : H2TraceFactor k) :
    fiberCount (fun a : H2Slot k=>a.1) x=2:=by
  classical
  let E : {a : H2Slot k // a.1=x} ≃ Fin 2:={
    toFun:=fun a=>a.val.2
    invFun:=fun z=>⟨(x,z),rfl⟩
    left_inv:=by rintro ⟨⟨y,z⟩,h⟩;cases h;rfl
    right_inv:=fun _=>rfl }
  exact (@Fintype.card_congr _ _
    (@Subtype.fintype (H2Slot k) (fun a=>a.1=x)
      (fun a=>Classical.propDecidable (a.1=x)) inferInstance)
    inferInstance E).trans (Fintype.card_fin 2)

 theorem h2HermiteCopy_eq {k d m : ℕ} (l : H2TraceRawLabels k d m)
    (b : Fin k) (v : Fin m→ Fin d→ℝ) :
    hermiteCopyProduct (fun a : H2Slot k=>a.1) (h2TraceCoordinate l)
      (fun x : H2TraceFactor k=>x.1) b v=
      centeredSquareCoordinate v (l.2 b,(l.1 b).1)*
        centeredSquareCoordinate v (l.2 b,(l.1 b).2):=by
  simp only [hermiteCopyProduct,h2Slot_fiberCount,H2TraceFactor,Fintype.prod_prod_type]
  have hp (x : Fin k) :
      (∏y : Fin 2,if x=b then
        (sampleHermite d 2).eval (v (h2TraceCoordinate l (x,y)).1 (h2TraceCoordinate l (x,y)).2) else 1)=
      if x=b then ∏y : Fin 2,
        (sampleHermite d 2).eval (v (h2TraceCoordinate l (x,y)).1 (h2TraceCoordinate l (x,y)).2) else 1:=by
    by_cases hx:x=b <;> simp [hx]
  simp_rw [hp]
  rw [Finset.prod_ite_eq']
  simp only [Finset.mem_univ,ite_true,Fin.prod_univ_two,h2TraceCoordinate,
    Fin.val_zero,Fin.val_one,show ¬(1 : ℕ)=0 from by omega,ite_true,ite_false,
    sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,centeredSquareCoordinate]

noncomputable def centeredH2Entry {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    (i : Fin m) (a b : Fin d) : ℝ:=
  centeredSquareCoordinate v (i,a)*centeredSquareCoordinate v (i,b)-
    (if a=b then 2*(1/(d : ℝ))^2 else 0)

 theorem centeredH2Entry_isPolyFn {d m : ℕ} (i : Fin m) (a b : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>centeredH2Entry v i a b):=
by
  simpa only [centeredH2Entry,sub_eq_add_neg] using
    ((centeredSquareCoordinate_isPolyFn (i,a)).mul
      (centeredSquareCoordinate_isPolyFn (i,b))).add
        (IsPolyFn.const (-(if a=b then 2*(1/(d : ℝ))^2 else 0)))

noncomputable def centeredH2Gram {d m : ℕ} (v : Fin m→ Fin d→ℝ) : Mat d:=
  fun a b=>∑i,centeredH2Entry v i a b

 theorem centeredH2Gram_eq {d m : ℕ} (v : Fin m→ Fin d→ℝ) :
    centeredH2Gram v=h2Gram v-(2*(m : ℝ)/(d : ℝ)^2)•(1 : Mat d):=by
  ext a b
  simp only [centeredH2Gram,centeredH2Entry,Finset.sum_sub_distrib,h2Gram_apply,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hab:a=b
  · simp only [hab,ite_true,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  · simp only [hab,ite_false,mul_zero,Finset.sum_const_zero,sub_zero]

 theorem centeredH2Gram_isPolyFn {d m : ℕ} (a b : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>centeredH2Gram v a b):=
  IsPolyFn.sum Finset.univ (fun i _=>centeredH2Entry_isPolyFn i a b)

noncomputable def centeredH2TraceMonomial {k d m : ℕ}
    (v : Fin m→ Fin d→ℝ) (l : H2TraceRawLabels k d m) : ℝ:=
  ∏b,centeredH2Entry v (l.2 b) (l.1 b).1 (l.1 b).2

 theorem centeredH2TraceMonomial_isPolyFn {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>centeredH2TraceMonomial v l):=
  IsPolyFn.prod Finset.univ (fun b _=>centeredH2Entry_isPolyFn (l.2 b) (l.1 b).1 (l.1 b).2)

abbrev CenteredH2TracePairing {k d m : ℕ} (l : H2TraceRawLabels k d m):=
  {P : H2RawPairing k //
    PreservesPartition (fun a : H2Slot k=>h2TraceCoordinate l a.1) P ∧
      isolatedCopies (fun a : H2Slot k=>a.1.1) P=∅}

abbrev CenteredH2TraceWickConfiguration (k d m : ℕ):=
  Σl : H2TraceLabels k d m,CenteredH2TracePairing l.val

noncomputable instance h2RawPairingFintype (k : ℕ) : Fintype (H2RawPairing k):=Fintype.ofFinite _
noncomputable instance centeredH2TracePairingFintype {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    Fintype (CenteredH2TracePairing l):=Fintype.ofFinite _

 theorem integral_centeredH2TraceMonomial {k d m : ℕ} (l : H2TraceRawLabels k d m) :
    (∫v : Fin m→ Fin d→ℝ,centeredH2TraceMonomial v l ∂gaussianSample d m)=
      (Nat.card (CenteredH2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k):=by
  have h:=integral_centered_hermiteCopyProduct_eq_surviving
    (fun a : H2Slot k=>a.1) (h2TraceCoordinate l) (fun x : H2TraceFactor k=>x.1)
  simp_rw [h2HermiteCopy_eq,integral_centeredSquareCoordinate_mul] at h
  have hexp:Fintype.card (H2Slot k)/2=2*k:=by simp [H2Slot,H2TraceFactor];omega
  simp only [Prod.mk.injEq,true_and,hexp] at h
  change (∫v : Fin m→ Fin d→ℝ,centeredH2TraceMonomial v l ∂gaussianSample d m)=_ at h
  rw [h,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

 theorem product_centeredH2Gram_entries {k d m : ℕ} (v : Fin m→ Fin d→ℝ)
    (e : TraceEndpoints k d) :
    (∏b,centeredH2Gram v (e b).1 (e b).2)=
      ∑s : Fin k→ Fin m,centeredH2TraceMonomial v (e,s):=by
  simp only [centeredH2Gram,centeredH2TraceMonomial]
  exact Fintype.prod_sum _

 theorem integral_centeredH2Gram_trace_pow_pos {k d m : ℕ} (hk : 0 < k) :
    (∫v : Fin m→ Fin d→ℝ,(centeredH2Gram v^k).trace ∂gaussianSample d m)=
      (Nat.card (CenteredH2TraceWickConfiguration k d m) : ℝ)*(d : ℝ)⁻¹^(2*k):=by
  have htrace (v : Fin m→ Fin d→ℝ) :
      (centeredH2Gram v^k).trace=∑e : TraceEndpoints k d,
        if CyclicTraceEndpoints e then ∏b,centeredH2Gram v (e b).1 (e b).2 else 0:=by
    simpa only [List.ofFn_const,List.prod_replicate] using
      matrixProduct_trace_eq_cyclic_entries (fun _ : Fin k=>centeredH2Gram v) hk
  have hentry (e : TraceEndpoints k d) :
      (∫v : Fin m→ Fin d→ℝ,
        (if CyclicTraceEndpoints e then ∏b,centeredH2Gram v (e b).1 (e b).2 else 0) ∂gaussianSample d m)=
      ∑s : Fin k→ Fin m,if CyclicTraceEndpoints e then
        (Nat.card (CenteredH2TracePairing (e,s)) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0:=by
    by_cases he:CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      simp_rw [product_centeredH2Gram_entries]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun s _=>integral_centeredH2TraceMonomial (e,s))
      · intro s _
        exact (centeredH2TraceMonomial_isPolyFn (e,s)).integrable
    · simp only [ite_eq_right he,Finset.sum_const_zero,integral_zero]
  simp_rw [htrace]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs := (Fintype.sum_prod_type (fun l : H2TraceRawLabels k d m=>
      if CyclicTraceEndpoints l.1 then
        (Nat.card (CenteredH2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)).symm
    rw [hs]
    change (∑l : H2TraceRawLabels k d m,if CyclicTraceEndpoints l.1 then
      (Nat.card (CenteredH2TracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)=_
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun l : H2TraceRawLabels k d m=>CyclicTraceEndpoints l.1)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [CenteredH2TraceWickConfiguration,Nat.card_sigma,Nat.cast_sum]
  · intro e _
    by_cases he:CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      exact (IsPolyFn.prod Finset.univ (fun b _=>centeredH2Gram_isPolyFn (e b).1 (e b).2)).integrable
    · simpa only [ite_eq_right he] using (IsPolyFn.const (d := d) (m := m) 0).integrable

 theorem centeredH2_survivor_crosses {k d m : ℕ} (l : H2TraceRawLabels k d m)
    (P : CenteredH2TracePairing l) (b : Fin k) :
    ∃a : H2Slot k,a.1.1=b ∧ (P.val.val a).1.1≠b:=
  crossing_of_no_isolated (fun a : H2Slot k=>a.1.1) P.val P.property.2 b

end EllipsoidFitting.Graph.H2Covariance

end

/-! ## `centered_generated_incidence` -/

section

/-! # The true row and coordinate deficit of a centered covariance witness

The classes below are generated by the actual original-slot Wick mates.
The circle chronology is already built into the physical Fin k coordinates.
Every centered survivor has at least two positions in each row class, and
the genuine cyclic incidence graph gives R+C≤ k+1.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.H2Covariance
open InitialWrapHermite OriginalEstimatesProof Wick

inductive H2RowStep {k : ℕ} (P : H2RawPairing k) : Fin k→ Fin k→ Prop
  | mate (a : H2Slot k) : H2RowStep P (P.val a).1.1 a.1.1

inductive H2CircleStep {k : ℕ} (P : H2RawPairing k) : Fin k→ Fin k→ Prop
  | mate (a : H2Slot k) : H2CircleStep P (cyclicFactorCircle (P.val a).1) (cyclicFactorCircle a.1)

def h2RowSetoid {k : ℕ} (P : H2RawPairing k) : Setoid (Fin k):=
  Relation.EqvGen.setoid (H2RowStep P)

def h2CircleSetoid {k : ℕ} (P : H2RawPairing k) : Setoid (Fin k):=
  Relation.EqvGen.setoid (H2CircleStep P)

noncomputable instance h2RowQuotientFintype {k : ℕ} (P : H2RawPairing k) :
    Fintype (Quotient (h2RowSetoid P)):=Fintype.ofFinite _
noncomputable instance h2CircleQuotientFintype {k : ℕ} (P : H2RawPairing k) :
    Fintype (Quotient (h2CircleSetoid P)):=Fintype.ofFinite _

def h2RowClass {k : ℕ} (P : H2RawPairing k) (b : Fin k) : Quotient (h2RowSetoid P):=
  Quotient.mk _ b

def h2CircleClass {k : ℕ} (P : H2RawPairing k) (b : Fin k) : Quotient (h2CircleSetoid P):=
  Quotient.mk _ b

 theorem h2RowClass_mate {k : ℕ} (P : H2RawPairing k) (a : H2Slot k) :
    h2RowClass P (P.val a).1.1=h2RowClass P a.1.1:=
  Quotient.sound (Relation.EqvGen.rel _ _ (H2RowStep.mate a))

 theorem h2CircleClass_mate {k : ℕ} (P : H2RawPairing k) (a : H2Slot k) :
    h2CircleClass P (cyclicFactorCircle (P.val a).1)=h2CircleClass P (cyclicFactorCircle a.1):=
  Quotient.sound (Relation.EqvGen.rel _ _ (H2CircleStep.mate a))

noncomputable def h2RowCount {k : ℕ} (P : H2RawPairing k) : ℕ:=
  Fintype.card (Quotient (h2RowSetoid P))
noncomputable def h2CircleCount {k : ℕ} (P : H2RawPairing k) : ℕ:=
  Fintype.card (Quotient (h2CircleSetoid P))

 theorem centered_h2RowCount_le_half {k : ℕ} (P : H2RawPairing k)
    (h : isolatedCopies (fun a : H2Slot k=>a.1.1) P=∅) :
    2*h2RowCount P≤ k:=by
  have hp (q : Quotient (h2RowSetoid P)) :
      ∃a a',a≠a' ∧ h2RowClass P a=q ∧ h2RowClass P a'=q:=by
    induction q using Quotient.inductionOn with
    | h b=>
      obtain ⟨a,ha,hne⟩:=crossing_of_no_isolated (fun a : H2Slot k=>a.1.1) P h b
      refine ⟨(P.val a).1.1,b,hne,?_,rfl⟩
      exact (h2RowClass_mate P a).trans (congrArg (h2RowClass P) ha)
  simpa only [h2RowCount,Fintype.card_fin] using
    two_mul_card_le_of_fiber_pair (h2RowClass P) hp

 theorem h2_generated_incidence_vertex_bound {k : ℕ} (P : H2RawPairing k) (hk : 0 < k) :
    h2RowCount P+h2CircleCount P≤ k+1:=by
  apply cyclic_incidence_vertex_bound (h2RowClass P) (h2CircleClass P)
    Quotient.mk_surjective Quotient.mk_surjective hk
  intro x
  let a : H2Slot k:=(x,0)
  refine ⟨(P.val a).1,P.property.2 a,?_⟩
  exact Prod.ext (h2RowClass_mate P a) (h2CircleClass_mate P a)

 theorem h2TraceCoordinate_chronological {k d m : ℕ} (l : H2TraceLabels k d m)
    (x : H2TraceFactor k) :
    h2TraceCoordinate l.val x=(l.val.2 x.1,(l.val.1 (cyclicFactorCircle x)).1):=by
  unfold h2TraceCoordinate cyclicFactorCircle
  by_cases hx:x.2.val=0
  · simp only [hx,ite_true]
  · simp only [hx,ite_false]
    exact Prod.ext rfl (l.property x.1)

 theorem h2RowSetoid_le_numeric {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) :
    h2RowSetoid P.val≤ Setoid.ker l.val.2:=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>exact congrArg Prod.fst (P.property.1 z)

 theorem h2CircleSetoid_le_numeric {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) :
    h2CircleSetoid P.val≤ Setoid.ker (fun b=>(l.val.1 b).1):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have hc:=congrArg Prod.snd (P.property.1 z)
    change (h2TraceCoordinate l.val (P.val.val z).1).2=(h2TraceCoordinate l.val z.1).2 at hc
    rw [h2TraceCoordinate_chronological l,h2TraceCoordinate_chronological l] at hc
    exact hc

noncomputable def h2NumericRowClassLabel {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) : Quotient (h2RowSetoid P.val)→ Fin m:=
  Quotient.lift l.val.2 (fun _ _ h=>h2RowSetoid_le_numeric l P h)

noncomputable def h2NumericCircleClassLabel {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) : Quotient (h2CircleSetoid P.val)→ Fin d:=
  Quotient.lift (fun b=>(l.val.1 b).1) (fun _ _ h=>h2CircleSetoid_le_numeric l P h)

 theorem h2NumericRowClassLabel_apply {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) (b : Fin k) :
    h2NumericRowClassLabel l P (h2RowClass P.val b)=l.val.2 b:=rfl

 theorem h2NumericCircleClassLabel_apply {k d m : ℕ} (l : H2TraceLabels k d m)
    (P : CenteredH2TracePairing l.val) (b : Fin k) :
    h2NumericCircleClassLabel l P (h2CircleClass P.val b)=(l.val.1 b).1:=rfl

end EllipsoidFitting.Graph.H2Covariance

end

/-! ## `centered_generated_label_equiv` -/

section

/-! # Every genuine centered covariance configuration has exact class labels

The equivalence keeps the SAME original mate involution. All numerical
coincidences between generated classes remain legal, and their actual count
is the full function-label count m^R d^C.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.H2Covariance
open InitialWrapHermite OriginalEstimatesProof Wick

abbrev CenteredH2RawPairing (k : ℕ):=
  {P : H2RawPairing k // isolatedCopies (fun a : H2Slot k=>a.1.1) P=∅}

noncomputable instance centeredH2RawPairingFintype (k : ℕ) : Fintype (CenteredH2RawPairing k):=
  Fintype.ofFinite _

abbrev H2GeneratedClassLabels {k : ℕ} (P : H2RawPairing k) (d m : ℕ):=
  (Quotient (h2RowSetoid P)→ Fin m)×(Quotient (h2CircleSetoid P)→ Fin d)

noncomputable def h2GeneratedNumericLabeling {k d m : ℕ} (P : H2RawPairing k)
    (f : H2GeneratedClassLabels P d m) : H2TraceLabels k d m:=
  ⟨((fun b=>(f.2 (h2CircleClass P b),f.2 (h2CircleClass P (nextIndex b)))),
    fun b=>f.1 (h2RowClass P b)),fun _=>rfl⟩

noncomputable def h2GeneratedNumericPairing {k d m : ℕ} (P : CenteredH2RawPairing k)
    (f : H2GeneratedClassLabels P.val d m) :
    CenteredH2TracePairing (h2GeneratedNumericLabeling P.val f).val:=by
  refine ⟨P.val,?_,P.property⟩
  intro a
  change h2TraceCoordinate (h2GeneratedNumericLabeling P.val f).val (P.val.val a).1=
    h2TraceCoordinate (h2GeneratedNumericLabeling P.val f).val a.1
  rw [h2TraceCoordinate_chronological (h2GeneratedNumericLabeling P.val f),
    h2TraceCoordinate_chronological (h2GeneratedNumericLabeling P.val f)]
  exact Prod.ext (congrArg f.1 (h2RowClass_mate P.val a))
    (congrArg f.2 (h2CircleClass_mate P.val a))

noncomputable def h2ConfigurationFromGeneratedLabels {k d m : ℕ}
    (x : ΣP : CenteredH2RawPairing k,H2GeneratedClassLabels P.val d m) :
    CenteredH2TraceWickConfiguration k d m:=
  ⟨h2GeneratedNumericLabeling x.1.val x.2,h2GeneratedNumericPairing x.1 x.2⟩

noncomputable def h2ConfigurationGeneratedLabels {k d m : ℕ}
    (x : CenteredH2TraceWickConfiguration k d m) :
    ΣP : CenteredH2RawPairing k,H2GeneratedClassLabels P.val d m:=
  ⟨⟨x.2.val,x.2.property.2⟩,(h2NumericRowClassLabel x.1 x.2,h2NumericCircleClassLabel x.1 x.2)⟩

 theorem h2GeneratedNumericLabeling_of_configuration {k d m : ℕ}
    (l : H2TraceLabels k d m) (P : CenteredH2TracePairing l.val) :
    h2GeneratedNumericLabeling P.val
      (h2NumericRowClassLabel l P,h2NumericCircleClassLabel l P)=l:=by
  apply Subtype.ext
  apply Prod.ext
  · funext b
    apply Prod.ext
    · rfl
    · exact (l.property b).symm
  · rfl

 theorem h2ConfigurationFromGeneratedLabels_generated {k d m : ℕ}
    (x : CenteredH2TraceWickConfiguration k d m) :
    h2ConfigurationFromGeneratedLabels (h2ConfigurationGeneratedLabels x)=x:=by
  rcases x with ⟨l,P⟩
  have hl:=h2GeneratedNumericLabeling_of_configuration l P
  exact Sigma.subtype_ext hl rfl

 theorem h2ConfigurationGeneratedLabels_from {k d m : ℕ}
    (x : ΣP : CenteredH2RawPairing k,H2GeneratedClassLabels P.val d m) :
    h2ConfigurationGeneratedLabels (h2ConfigurationFromGeneratedLabels x)=x:=by
  rcases x with ⟨P,f⟩
  dsimp only [h2ConfigurationGeneratedLabels,h2ConfigurationFromGeneratedLabels,h2GeneratedNumericPairing]
  refine Sigma.ext ?_ ?_
  · exact Subtype.ext rfl
  apply heq_of_eq
  apply Prod.ext
  · funext q
    induction q using Quotient.inductionOn with
    | h b=>rfl
  · funext q
    induction q using Quotient.inductionOn with
    | h b=>rfl

noncomputable def h2CenteredGeneratedLabelEquiv (k d m : ℕ) :
    CenteredH2TraceWickConfiguration k d m ≃
      ΣP : CenteredH2RawPairing k,H2GeneratedClassLabels P.val d m where
  toFun:=h2ConfigurationGeneratedLabels
  invFun:=h2ConfigurationFromGeneratedLabels
  left_inv:=h2ConfigurationFromGeneratedLabels_generated
  right_inv:=h2ConfigurationGeneratedLabels_from

 theorem h2CenteredConfiguration_card (k d m : ℕ) :
    Nat.card (CenteredH2TraceWickConfiguration k d m)=
      ∑P : CenteredH2RawPairing k,m^h2RowCount P.val*d^h2CircleCount P.val:=by
  rw [Nat.card_congr (h2CenteredGeneratedLabelEquiv k d m),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro P _
  simp only [H2GeneratedClassLabels,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,h2RowCount,h2CircleCount]

end EllipsoidFitting.Graph.H2Covariance

end
