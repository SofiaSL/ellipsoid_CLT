import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import graph.offdiag.gram.zero.deficit_even_subset_closed
import graph.offdiag.gram.two.cycle_concatenate_labels
import graph.offdiag.gram.two.trace_flat
import graph.finite.quotient.boundary_merge
import graph.multi.walk.clean.length_profile
import graph.two.slot_row_mate_recovery

/-!
# Trace flat physical matchings

This module collects the following parts, each in its own section:

- `trace_crossing_reciprocal_integral`: INERT75, UNCOMPILED. Exact finite signed reciprocal integral. This does not assert any strip-count law or analytic covariance bound. The complete signed sum is kept inside the scalar integral.
- `trace_crossing_deficit`: INERT72, uncompiled candidate. A literal original cross-copy mate in TWO positive complete cyclic Gram traces forces their exact deficit >=1. The SAME row/C setoids and original proper coordinate pair
- `trace_flat_two_path_deficit`
- `trace_flat_continuation_ledger`
- `trace_flat_physical_matchings`
-/

/-! ## `trace_crossing_reciprocal_integral` -/

section

/-! INERT75, UNCOMPILED. Exact finite signed reciprocal integral.
This does not assert any strip-count law or analytic covariance bound.
The complete signed sum is kept inside the scalar integral. -/
open scoped BigOperators Interval
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

private theorem reciprocal_nat_eq_integral (A : ℕ) (hA : 0 < A) :
    (A : ℝ)⁻¹ = ∫ t : ℝ in (0 : ℝ)..1, t^(A-1) := by
  have h : A-1+1=A := Nat.sub_add_cancel hA
  have hc : ((A-1 : ℕ) : ℝ)+1=(A : ℝ) := by exact_mod_cast h
  rw [integral_pow,h]
  simp only [one_pow,zero_pow (Nat.ne_of_gt hA),sub_zero,one_div,hc]

theorem finite_signed_reciprocal_eq_integral {J : Type*} [Fintype J]
    (A : J  →  ℕ) (hA : ∀ j,0 < A j) (f : J  →  ℝ) :
    (∑ j,f j/(A j : ℝ)) =
      ∫ t : ℝ in (0 : ℝ)..1,∑ j,f j*t^(A j-1) := by
  have hi (j : J) : IntervalIntegrable (fun t : ℝ => f j*t^(A j-1))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,←reciprocal_nat_eq_integral (A j) (hA j)]
  exact div_eq_mul_inv _ _

/-- The actual residual crossing count is positive. Each genuine count
increment contributes exactly its monomial weight, including t=0. -/
theorem crossing_count_monomial_split (A c : ℕ) (hA : 0 < A) (t : ℝ) :
    t^(A+c-1)=t^(A-1)*t^c := by
  have h : A+c-1=(A-1)+c := by omega
  rw [h,pow_add]

/-- A whole strip with C genuinely proved cross units gets t^(4C).
This is conditional only on a literal equality of natural exponents;
no count equality is supplied or claimed for a raw network here. -/
theorem cross_units_monomial_split (A C : ℕ) (hA : 0 < A) (t : ℝ) :
    t^(A+4*C-1)=t^(A-1)*(t^4)^C := by
  rw [crossing_count_monomial_split A (4*C) hA,pow_mul]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_crossing_deficit` -/

section

/-! INERT72, uncompiled candidate. A literal original cross-copy mate in
TWO positive complete cyclic Gram traces forces their exact deficit >=1.
The SAME row/C setoids and original proper coordinate pairs are retained.
No connectedness gain, codec or counting inequality is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

theorem gramTwoCycleOnLeft_sample {n₀ n₁ : ℕ} (x : GramTwoCycleFactor n₀ n₁) :
    gramTwoCycleOnLeft (gramTwoCycleSample x)↔gramTwoCycleOnLeft x.1 := by
  rcases x with ⟨e,u⟩
  cases e with
  | inl i=>
    by_cases h : u.val < 2 <;>
      simp only [gramTwoCycleSample,h,ite_true,ite_false,gramTwoCycleNext,gramTwoCycleOnLeft]
  | inr i=>
    by_cases h : u.val < 2 <;>
      simp only [gramTwoCycleSample,h,ite_true,ite_false,gramTwoCycleNext,gramTwoCycleOnLeft]

/-- The original two-trace dimension exponent, with BOTH physical cyclic
sample carriers. The escaping mate derives the source seam relation;
zero-deficit rigidity then excludes the remaining zero-deficit case. -/
theorem gramTwoCycle_dimensionDeficit_ge_one_of_crossing {n₀ n₁ : ℕ}
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁))
    (hq : ∀i,¬q.r (i,0) (i,1)) (P : GramTwoCycleRawPairing n₀ n₁)
    (hP : Wick.PreservesPartition (fun z=>gramTwoCyclePatternCoordinate r q z.1) P)
    (z : GramTwoCycleSlot n₀ n₁)
    (hz : gramTwoCycleOnLeft z.1.1) (hm : ¬gramTwoCycleOnLeft (P.val z).1.1) :
    1 ≤ 2*(((n₀+1)+(n₁+1) : ℕ) : ℤ)+2-
      (2*(Nat.card (Quotient r) : ℤ)+(Nat.card (Quotient q) : ℤ)) := by
  have hzS : gramTwoCycleOnLeft (gramTwoCycleSample z.1) :=
    (gramTwoCycleOnLeft_sample z.1).mpr hz
  have hmS : ¬gramTwoCycleOnLeft (gramTwoCycleSample (P.val z).1) := by
    intro h
    exact hm ((gramTwoCycleOnLeft_sample (P.val z).1).mp h)
  cases hsz : gramTwoCycleSample z.1 with
  | inr a=>simp only [hsz,gramTwoCycleOnLeft] at hzS
  | inl a=>
    cases hsm : gramTwoCycleSample (P.val z).1 with
    | inl b=>simp only [hsm,gramTwoCycleOnLeft,not_true_eq_false] at hmS
    | inr b=>
      have hab:=gramTwoCycle_crossing_source_relation r q P hP z a b hsz hsm
      let p:=gramTwoCycleJoinedPattern a b r q hq
      let V:=gramTwoCycleJoinedPairing a b r q hq hab P hP
      let E:=gramTwoCycleSlotJoin a b
      let F:=Finset.univ.filter (fun i=>gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b i))
      let z':=E.symm z
      have hOld (w : GramTwoCycleSlot n₀ n₁) :
          gramTwoCycleEdgeJoin a b (E.symm w).1.1=w.1.1 :=
        congrArg (fun y : GramTwoCycleSlot n₀ n₁=>y.1.1) (E.apply_symm_apply w)
      have hz' : z'.1.1∈F := by
        simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
        change gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b (E.symm z).1.1)
        rw [hOld]
        exact hz
      have hmate : gramTwoCycleEdgeJoin a b (V.val.val z').1.1=(P.val z).1.1 := by
        have hh:=gramTwoCycleRawJoin_conjugate a b P z'
        change E (V.val.val z')=P.val (E z') at hh
        have he:=congrArg (fun y : GramTwoCycleSlot n₀ n₁=>y.1.1) hh
        change gramTwoCycleEdgeJoin a b (V.val.val z').1.1=(P.val (E z')).1.1 at he
        simpa only [z',Equiv.apply_symm_apply] using he
      have hm' : (V.val.val z').1.1∉F := by
        intro hi
        have hh:= (Finset.mem_filter.mp hi).2
        rw [hmate] at hh
        exact hm hh
      have hd:=gram_dimension_deficit_ge_one_of_even_subset_crossing p V
        (by omega) F (gramTwoCycleJoinedPattern_left_even a b r q hq hab) z' hz' hm'
      have hc:=gramTwoCycleJoinedPattern_class_cards a b r q hq
      unfold gramDimensionDeficit at hd
      change 1 ≤ 2*(((n₀+1)+(n₁+1) : ℕ) : ℤ)+2-
        (2*(Nat.card (Quotient p.sample) : ℤ)+(Nat.card (Quotient p.coordinate) : ℤ)) at hd
      rw [hc.1,hc.2] at hd
      exact hd

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `trace_flat_two_path_deficit` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
variable {d m : ℕ}

private def actualRowTwin (l : Fin 2  →  ℕ) :
    ActualRow l ≃ GramTwoCycleEdge (l 0) (l 1) where
  toFun a := (show (∀b : Fin 2,Fin (l b+1) → GramTwoCycleEdge (l 0) (l 1)) from
    Fin.cons Sum.inl (Fin.cons Sum.inr finZeroElim)) a.1 a.2
  invFun a := match a with | .inl a => ⟨0,a⟩ | .inr a => ⟨1,a⟩
  left_inv a := by rcases a with ⟨b,a⟩; fin_cases b <;> rfl
  right_inv a := by cases a <;> rfl

private def actualPortTwin (l : Fin 2  →  ℕ) (V : Type) :
    (Σb : Fin 2, Fin (l b+1) × V) ≃
      (GramTwoCycleEdge (l 0) (l 1) × V) where
  toFun a := (actualRowTwin l ⟨a.1,a.2.1⟩,a.2.2)
  invFun a := match a.1 with | .inl b => ⟨0,(b,a.2)⟩ | .inr b => ⟨1,(b,a.2)⟩
  left_inv a := by rcases a with ⟨b,a,v⟩; fin_cases b <;> rfl
  right_inv a := by rcases a with ⟨a,v⟩; cases a <;> rfl

private theorem actualRowTwin_zero (l : Fin 2 → ℕ) (a : Fin (l 0+1)) :
    actualRowTwin l ⟨0,a⟩=.inl a := rfl
private theorem actualRowTwin_one (l : Fin 2 → ℕ) (a : Fin (l 1+1)) :
    actualRowTwin l ⟨1,a⟩=.inr a := rfl
private theorem actualPortTwin_zero (l : Fin 2 → ℕ) (V : Type) (a : Fin (l 0+1)) (v : V) :
    actualPortTwin l V ⟨0,(a,v)⟩=(.inl a,v) := rfl
private theorem actualPortTwin_one (l : Fin 2 → ℕ) (V : Type) (a : Fin (l 1+1)) (v : V) :
    actualPortTwin l V ⟨1,(a,v)⟩=(.inr a,v) := rfl

private theorem actualTwin_sample (l : Fin 2  →  ℕ) (f : ActualFactor l) :
    actualRowTwin l (actualFactorRow l f)=
      gramTwoCycleSample (actualPortTwin l (Fin 4) f) := by
  rcases f with ⟨b,a,u⟩
  fin_cases b
  · change actualRowTwin l ⟨0,gramFactorSample (a,u)⟩=
      gramTwoCycleSample (actualPortTwin l (Fin 4) ⟨0,(a,u)⟩)
    rw [actualRowTwin_zero,actualPortTwin_zero]
    by_cases h : u.val < 2 <;>
      simp only [gramFactorSample,gramTwoCycleSample,gramTwoCycleNext,h,ite_true,ite_false]
  · change actualRowTwin l ⟨1,gramFactorSample (a,u)⟩=
      gramTwoCycleSample (actualPortTwin l (Fin 4) ⟨1,(a,u)⟩)
    rw [actualRowTwin_one,actualPortTwin_one]
    by_cases h : u.val < 2 <;>
      simp only [gramFactorSample,gramTwoCycleSample,gramTwoCycleNext,h,ite_true,ite_false]

private theorem actualTwin_circle (l : Fin 2  →  ℕ) (f : ActualFactor l) :
    actualPortTwin l (Fin 2) (actualFactorCircle l f)=
      gramTwoCycleCoordinate (actualPortTwin l (Fin 4) f) := by
  rcases f with ⟨b,a,u⟩
  fin_cases b <;> rfl

def twinRowChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRow l ≃ GramTwoCycleEdge (l 0) (l 1) :=
  (rowChart l e0).trans (actualRowTwin l)

def twinCircleChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeCircle l ≃ GramTwoCycleCircle (l 0) (l 1) :=
  (circleChart l e0).trans (actualPortTwin l (Fin 2))

def twinFactorChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeFactor l ≃ GramTwoCycleFactor (l 0) (l 1) :=
  (factorChart l e0).trans (actualPortTwin l (Fin 4))

theorem twinFactorChart_sample (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (f : NativeFactor l) :
    twinRowChart l e0 (MultiWalkSource.factorRow sourceAttachment l f)=
      gramTwoCycleSample (twinFactorChart l e0 f) := by
  change actualRowTwin l (rowChart l e0 (MultiWalkSource.factorRow sourceAttachment l f))=_
  rw [factorChart_row]
  exact actualTwin_sample l (factorChart l e0 f)

theorem twinFactorChart_circle (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (f : NativeFactor l) :
    twinCircleChart l e0 (nativeFactorCircle l f)=
      gramTwoCycleCoordinate (twinFactorChart l e0 f) := by
  change actualPortTwin l (Fin 2) (circleChart l e0 (nativeFactorCircle l f))=_
  rw [factorChart_circle]
  exact actualTwin_circle l (factorChart l e0 f)

private theorem twinDegree (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (f : NativeFactor l) :
    (fun _ : GramTwoCycleFactor (l 0) (l 1) => 1) (twinFactorChart l e0 f)=
      MultiWalkSource.degree sourceDegree l f := by
  cases f <;> rfl

noncomputable def twinSlotChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeSlots l ≃ GramTwoCycleSlot (l 0) (l 1) :=
  OriginalColorChart.slotEquiv (MultiWalkSource.degree sourceDegree l)
    (fun _ : GramTwoCycleFactor (l 0) (l 1) => 1) (twinFactorChart l e0) (twinDegree l e0)

noncomputable def twinRawChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRaw l ≃ GramTwoCycleRawPairing (l 0) (l 1) :=
  OriginalColorChart.rawPairingEquiv (MultiWalkSource.degree sourceDegree l)
    (fun _ : GramTwoCycleFactor (l 0) (l 1) => 1) (twinFactorChart l e0) (twinDegree l e0)

theorem twinRawChart_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (z : NativeSlots l) :
    (twinRawChart l e0 P).val (twinSlotChart l e0 z)=twinSlotChart l e0 (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ _ _ P z

private theorem twinSlot_factor (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (z : NativeSlots l) :
    (twinSlotChart l e0 z).1=twinFactorChart l e0 z.1 := rfl

def twinRowSetoid (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) :=
  Setoid.comap (twinRowChart l e0).symm
    (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)

def twinCircleSetoid (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) :=
  Setoid.comap (twinCircleChart l e0).symm (fullCircleSetoid l P)

noncomputable def twinRowQuotientEquiv (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) ≃
      Quotient (twinRowSetoid l e0 P) :=
  Quotient.congr (twinRowChart l e0) (fun a b => by
    change _  ↔  (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P).r
      ((twinRowChart l e0).symm (twinRowChart l e0 a))
      ((twinRowChart l e0).symm (twinRowChart l e0 b))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])

noncomputable def twinCircleQuotientEquiv (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    Quotient (fullCircleSetoid l P) ≃ Quotient (twinCircleSetoid l e0 P) :=
  Quotient.congr (twinCircleChart l e0) (fun a b => by
    change _  ↔  (fullCircleSetoid l P).r
      ((twinCircleChart l e0).symm (twinCircleChart l e0 a))
      ((twinCircleChart l e0).symm (twinCircleChart l e0 b))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])

theorem twinRawChart_preserves_generated (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    Wick.PreservesPartition (fun z =>
      gramTwoCyclePatternCoordinate (twinRowSetoid l e0 P) (twinCircleSetoid l e0 P) z.1)
      (twinRawChart l e0 P) := by
  intro z
  obtain ⟨w,rfl⟩ := (twinSlotChart l e0).surjective z
  rw [twinRawChart_mate]
  apply Prod.ext
  · apply Quotient.sound
    change (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P).r
      ((twinRowChart l e0).symm (gramTwoCycleSample (twinSlotChart l e0 (P.val w)).1))
      ((twinRowChart l e0).symm (gramTwoCycleSample (twinSlotChart l e0 w).1))
    rw [twinSlot_factor,twinSlot_factor,←twinFactorChart_sample,←twinFactorChart_sample,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact MultiWalkSource.rowSetoid_mate _ _ _ P w
  · apply Quotient.sound
    change (fullCircleSetoid l P).r
      ((twinCircleChart l e0).symm (gramTwoCycleCoordinate (twinSlotChart l e0 (P.val w)).1))
      ((twinCircleChart l e0).symm (gramTwoCycleCoordinate (twinSlotChart l e0 w).1))
    rw [twinSlot_factor,twinSlot_factor,←twinFactorChart_circle,←twinFactorChart_circle,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact fullCircleSetoid_mate l P w

/-- Separation is obtained from the SAME proper numerical fiber. The
setoids used in the dimension count remain generated by original mates. -/
theorem twinCircleSetoid_proper (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    ∀a, ¬(twinCircleSetoid l e0 P).r (a,0) (a,1) := by
  intro a h
  have hh := congrArg L.val.2 (Quotient.sound h)
  cases a with
  | inl a =>
    change circleFromNative l e0 P L.val ⟨0,(a,0)⟩=
      circleFromNative l e0 P L.val ⟨0,(a,1)⟩ at hh
    exact (actualFromNative l e0 P L 0).coordinate_distinct a hh
  | inr a =>
    change circleFromNative l e0 P L.val ⟨1,(a,0)⟩=
      circleFromNative l e0 P L.val ⟨1,(a,1)⟩ at hh
    exact (actualFromNative l e0 P L 1).coordinate_distinct a hh

private theorem actualTwin_onLeft (l : Fin 2  →  ℕ) (f : ActualFactor l) :
    gramTwoCycleOnLeft (actualPortTwin l (Fin 4) f).1  ↔  f.1=0 := by
  rcases f with ⟨b,a,u⟩
  fin_cases b
  · change gramTwoCycleOnLeft (actualPortTwin l (Fin 4) ⟨0,(a,u)⟩).1 ↔ (0 : Fin 2)=0
    rw [actualPortTwin_zero]
    norm_num [gramTwoCycleOnLeft]
  · change gramTwoCycleOnLeft (actualPortTwin l (Fin 4) ⟨1,(a,u)⟩).1 ↔ (1 : Fin 2)=0
    rw [actualPortTwin_one]
    norm_num [gramTwoCycleOnLeft]

private theorem twinFactor_onLeft (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (f : NativeFactor l) :
    gramTwoCycleOnLeft (twinFactorChart l e0 f).1  ↔  nativeFactorCopy l f=0 := by
  change gramTwoCycleOnLeft (actualPortTwin l (Fin 4) (factorChart l e0 f)).1  ↔  _
  rw [actualTwin_onLeft,factorChart_copy]

noncomputable def nativeDimensionDeficit (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℤ :=
  2*((((l 0+1)+(l 1+1) : ℕ)) : ℤ)+2-
    (2*(Nat.card (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)) : ℤ)+
      (Nat.card (Quotient (fullCircleSetoid l P)) : ℤ))

/-- The exact native-generated deficit is positive on a genuine proper
numerical crossing fiber. No all-Raw crossing theorem is asserted. -/
theorem nativeDimensionDeficit_ge_one_of_numeric_crossing
    (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l)
    (L : ProperNumericLabels l P d m) (z : NativeSlots l)
    (hz : nativeFactorCopy l z.1=0) (hm : nativeFactorCopy l (P.val z).1=1) :
    1  ≤  nativeDimensionDeficit l P := by
  have hleft : gramTwoCycleOnLeft (twinSlotChart l e0 z).1.1 := by
    rw [twinSlot_factor]
    exact (twinFactor_onLeft l e0 z.1).mpr hz
  have hright : ¬gramTwoCycleOnLeft
      ((twinRawChart l e0 P).val (twinSlotChart l e0 z)).1.1 := by
    rw [twinRawChart_mate,twinSlot_factor]
    intro h
    have hh := (twinFactor_onLeft l e0 (P.val z).1).mp h
    rw [hm] at hh
    exact (by decide : (1 : Fin 2)  ≠  0) hh
  have h := gramTwoCycle_dimensionDeficit_ge_one_of_crossing
    (twinRowSetoid l e0 P) (twinCircleSetoid l e0 P)
    (twinCircleSetoid_proper l e0 P L) (twinRawChart l e0 P)
    (twinRawChart_preserves_generated l e0 P) (twinSlotChart l e0 z) hleft hright
  have hR := Nat.card_congr (twinRowQuotientEquiv l e0 P)
  have hC := Nat.card_congr (twinCircleQuotientEquiv l e0 P)
  rw [←hR,←hC] at h
  exact h

/-- A nonempty actual proper fiber is sufficient; it is not silently
replaced by a hypothesis on every raw pairing. -/
theorem nativeDimensionDeficit_ge_one_of_nonempty_numeric_crossing
    (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l)
    (hnum : Nonempty (ProperNumericLabels l P d m)) (z : NativeSlots l)
    (hz : nativeFactorCopy l z.1=0) (hm : nativeFactorCopy l (P.val z).1=1) :
    1  ≤  nativeDimensionDeficit l P := by
  obtain ⟨L⟩ := hnum
  exact nativeDimensionDeficit_ge_one_of_numeric_crossing l e0 P L z hz hm

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_continuation_ledger` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof

/-- There are no unused retained sample rows. -/
theorem nativeRow_card (l : Fin 2  →  ℕ) :
    Fintype.card (NativeRow l)=(l 0+1)+(l 1+1) := by
  simp [NativeRow,MultiWalkSource.Row,MultiWalkSource.WalkRow,
    Fintype.card_sigma,Fin.sum_univ_two]

/-- Both protected edges contribute their two actual circle occurrences. -/
theorem nativeCircle_card (l : Fin 2  →  ℕ) :
    Fintype.card (NativeCircle l)=2*((l 0+1)+(l 1+1)) := by
  simp [NativeCircle,SourceCircle,Fintype.card_sigma,Fin.sum_univ_two]
  omega

/-- The two genuine cyclic copies leave the explicit constant four. -/
theorem nativeContinuation_ledger (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    2*(quotientContinuationCost
        (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) : ℤ)+
      (quotientContinuationCost (fullCircleSetoid l P) : ℤ)+4 =
    2*nativeDimensionDeficit l P+
      2*((quotientSingletonClasses
        (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)).card : ℤ)+
      ((quotientSingletonClasses (fullCircleSetoid l P)).card : ℤ) := by
  have hr:=quotientContinuationCost_identity
    (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)
  have hc:=quotientContinuationCost_identity (fullCircleSetoid l P)
  rw [show Fintype.card (MultiWalkSource.Row Empty (Fin 2) l)=
    (l 0+1)+(l 1+1) from nativeRow_card l] at hr
  rw [nativeCircle_card l] at hc
  unfold nativeDimensionDeficit
  omega

theorem nativeRowSingletonClasses_card_eq_zero (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P) :
    (quotientSingletonClasses
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨a,rfl⟩:=Quotient.exists_rep q
  have h1 : (quotientPhysicalSupport
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)
      (Quotient.mk _ a)).card=1 := (Finset.mem_filter.mp hq).2
  obtain ⟨b,hba,hrel⟩:=hrows a
  exact hba ((quotientPhysicalSupport_card_one_iff
    (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) a).mp h1 b hrel)

theorem nativeContinuation_ledger_noSingletonRows (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P) :
    2*(quotientContinuationCost
        (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) : ℤ)+
      (quotientContinuationCost (fullCircleSetoid l P) : ℤ)+4 =
    2*nativeDimensionDeficit l P+
      ((quotientSingletonClasses (fullCircleSetoid l P)).card : ℤ) := by
  have h:=nativeContinuation_ledger l P
  rw [nativeRowSingletonClasses_card_eq_zero l P hrows] at h
  simpa only [Nat.cast_zero,mul_zero,add_zero] using h

theorem nativeContinuation_le_deficit_circleSingletons
    (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P) :
    2*(quotientContinuationCost
        (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) : ℤ)+
      (quotientContinuationCost (fullCircleSetoid l P) : ℤ)  ≤ 
    2*nativeDimensionDeficit l P+
      ((quotientSingletonClasses (fullCircleSetoid l P)).card : ℤ) := by
  have h:=nativeContinuation_ledger_noSingletonRows l P hrows
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_physical_matchings` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof MatchingEdges MatchingFiber
variable {d m : ℕ}

def nativeSourceSlot (l : Fin 2  →  ℕ) (b : Fin 2) (u t : Fin 2) : NativeSlots l :=
  ⟨.inl (b,(finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (t,u)),(0 : Fin 1)⟩

def nativeSlotCircle (l : Fin 2  →  ℕ) (z : NativeSlots l) : NativeCircle l :=
  nativeFactorCircle l z.1

def nativeSlotRow (l : Fin 2  →  ℕ) (z : NativeSlots l) : NativeRow l :=
  MultiWalkSource.factorRow sourceAttachment l z.1

def nativeCircleSlotEquiv (l : Fin 2  →  ℕ) : NativeCircle l × Fin 2 ≃ NativeSlots l where
  toFun x := match x with
    | (.inl (b,u),t) => nativeSourceSlot l b u t
    | (.inr ⟨b,(e,u)⟩,t) => MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ u t
  invFun z := match z with
    | ⟨.inl (b,v),_⟩ => (.inl (b,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).2),
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).1)
    | ⟨.inr ⟨b,(e,v)⟩,_⟩ => (.inr ⟨b,(e,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).2)⟩,
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).1)
  left_inv x := by
    rcases x with ⟨c,t⟩
    cases c with
    | inl c => rcases c with ⟨b,u⟩; fin_cases u <;> fin_cases t <;> rfl
    | inr c => rcases c with ⟨b,e,u⟩; fin_cases u <;> fin_cases t <;> rfl
  right_inv z := by
    rcases z with ⟨f,v⟩
    cases f with
    | inl f =>
      rcases f with ⟨b,u⟩
      have hv : v=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance v 0
      subst v
      fin_cases u <;> rfl
    | inr f =>
      rcases f with ⟨b,e,u⟩
      have hv : v=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance v 0
      subst v
      fin_cases u <;> rfl

def nativeAngleSlotEquiv (l : Fin 2  →  ℕ) : NativeCircle l × Fin 2 ≃ NativeSlots l :=
  { toFun := fun x => match x with
      | (.inl (b,t),u) => nativeSourceSlot l b u t
      | (.inr ⟨b,(e,t)⟩,u) => MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ u t
    invFun := fun z => match z with
      | ⟨.inl (b,v),_⟩ => (.inl (b,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).1),
          ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).2)
      | ⟨.inr ⟨b,(e,v)⟩,_⟩ => (.inr ⟨b,(e,((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).1)⟩,
          ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm v).2)
    left_inv := by
      rintro ⟨c,u⟩
      cases c with
      | inl c => rcases c with ⟨b,t⟩; fin_cases u <;> fin_cases t <;> rfl
      | inr c => rcases c with ⟨b,e,t⟩; fin_cases u <;> fin_cases t <;> rfl
    right_inv := by
      rintro ⟨f,v⟩
      cases f with
      | inl f =>
        rcases f with ⟨b,u⟩
        have hv : v=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance v 0
        subst v
        fin_cases u <;> rfl
      | inr f =>
        rcases f with ⟨b,e,u⟩
        have hv : v=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance v 0
        subst v
        fin_cases u <;> rfl }

def nativeAngleRow (l : Fin 2  →  ℕ) : NativeCircle l  →  NativeRow l
  | .inl (b,t) => .inr ⟨b,if t=0 then Fin.last (l b) else 0⟩
  | .inr ⟨b,(e,t)⟩ => .inr ⟨b,if t=0 then e.castSucc else e.succ⟩

@[simp] theorem nativeCircleSlotEquiv_circle (l : Fin 2  →  ℕ) (c : NativeCircle l) (t : Fin 2) :
    nativeSlotCircle l (nativeCircleSlotEquiv l (c,t))=c := by
  cases c with
  | inl c => rcases c with ⟨b,u⟩; fin_cases u <;> fin_cases t <;> rfl
  | inr c => rcases c with ⟨b,e,u⟩; fin_cases u <;> fin_cases t <;> rfl

@[simp] theorem nativeAngleSlotEquiv_row (l : Fin 2  →  ℕ) (c : NativeCircle l) (u : Fin 2) :
    nativeSlotRow l (nativeAngleSlotEquiv l (c,u))=nativeAngleRow l c := by
  cases c with
  | inl c => rcases c with ⟨b,t⟩; fin_cases u <;> fin_cases t <;> rfl
  | inr c => rcases c with ⟨b,e,t⟩; fin_cases u <;> fin_cases t <;> rfl

private def chartMate {C X : Type*} (e : C × Fin 2 ≃ X) (z : X) : X :=
  e ((e.symm z).1,(e.symm z).2.rev)
private theorem chartMate_involutive {C X : Type*} (e : C × Fin 2 ≃ X) :
    Function.Involutive (chartMate e) := by
  intro z
  simp only [chartMate,Equiv.symm_apply_apply,Fin.rev_rev,Prod.mk.eta,Equiv.apply_symm_apply]
private theorem chartMate_ne {C X : Type*} (e : C × Fin 2 ≃ X) (z : X) : chartMate e z  ≠  z := by
  intro h
  have hh := congrArg (fun x : X => (e.symm x).2) h
  simp only [chartMate,Equiv.symm_apply_apply] at hh
  have hn (u : Fin 2) : u.rev  ≠  u := by fin_cases u <;> decide
  exact hn _ hh
private noncomputable def chartMatching {C X : Type*} (e : C × Fin 2 ≃ X) : Wick.Pairing (id : X  →  X) :=
  ⟨(chartMate_involutive e).toPerm (chartMate e),chartMate_involutive e,chartMate_ne e⟩
private theorem chartMatching_chart {C X : Type*} (e : C × Fin 2 ≃ X) (c : C) (u : Fin 2) :
    (chartMatching e).val (e (c,u))=e (c,u.rev) := by
  change chartMate e (e (c,u))=_
  simp only [chartMate,Equiv.symm_apply_apply]

noncomputable def nativeCircleMatching (l : Fin 2  →  ℕ) : Wick.Pairing (id : NativeSlots l  →  NativeSlots l) :=
  chartMatching (nativeCircleSlotEquiv l)
noncomputable def nativeAngularMatching (l : Fin 2  →  ℕ) : Wick.Pairing (id : NativeSlots l  →  NativeSlots l) :=
  chartMatching (nativeAngleSlotEquiv l)
noncomputable def nativeRawSlotMatching (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    Wick.Pairing (id : NativeSlots l  →  NativeSlots l) :=
  ⟨P.val,P.property.1,fun z h => P.property.2 z (congrArg (fun w : NativeSlots l => w.1) h)⟩

theorem nativeCircleMatching_chart (l : Fin 2  →  ℕ) (c : NativeCircle l) (t : Fin 2) :
    (nativeCircleMatching l).val (nativeCircleSlotEquiv l (c,t))=nativeCircleSlotEquiv l (c,t.rev) :=
  chartMatching_chart (nativeCircleSlotEquiv l) c t

theorem nativeAngularMatching_chart (l : Fin 2  →  ℕ) (c : NativeCircle l) (u : Fin 2) :
    (nativeAngularMatching l).val (nativeAngleSlotEquiv l (c,u))=nativeAngleSlotEquiv l (c,u.rev) :=
  chartMatching_chart (nativeAngleSlotEquiv l) c u

@[simp] theorem nativeCircleMatching_sourceSlot (l : Fin 2  →  ℕ) (b : Fin 2) (u t : Fin 2) :
    (nativeCircleMatching l).val (nativeSourceSlot l b u t)=nativeSourceSlot l b u t.rev :=
  nativeCircleMatching_chart l (.inl (b,u)) t
@[simp] theorem nativeAngularMatching_sourceSlot (l : Fin 2  →  ℕ) (b : Fin 2) (u t : Fin 2) :
    (nativeAngularMatching l).val (nativeSourceSlot l b u t)=nativeSourceSlot l b u.rev t :=
  nativeAngularMatching_chart l (.inl (b,t)) u
@[simp] theorem nativeCircleMatching_gramSlot (l : Fin 2  →  ℕ) (a : MultiWalkSource.Edge l) (u t : Fin 2) :
    (nativeCircleMatching l).val (MultiWalkSource.gramSlot sourceDegree l a u t)=
      MultiWalkSource.gramSlot sourceDegree l a u t.rev :=
  nativeCircleMatching_chart l (.inr ⟨a.1,(a.2,u)⟩) t
@[simp] theorem nativeAngularMatching_gramSlot (l : Fin 2  →  ℕ) (a : MultiWalkSource.Edge l) (u t : Fin 2) :
    (nativeAngularMatching l).val (MultiWalkSource.gramSlot sourceDegree l a u t)=
      MultiWalkSource.gramSlot sourceDegree l a u.rev t :=
  nativeAngularMatching_chart l (.inr ⟨a.1,(a.2,t)⟩) u

theorem nativeAngularMatching_row (l : Fin 2  →  ℕ) (z : NativeSlots l) :
    nativeSlotRow l ((nativeAngularMatching l).val z)=nativeSlotRow l z := by
  obtain ⟨⟨c,u⟩,rfl⟩ := (nativeAngleSlotEquiv l).surjective z
  rw [nativeAngularMatching_chart,nativeAngleSlotEquiv_row,nativeAngleSlotEquiv_row]
theorem nativeCircleMatching_circle (l : Fin 2  →  ℕ) (z : NativeSlots l) :
    nativeSlotCircle l ((nativeCircleMatching l).val z)=nativeSlotCircle l z := by
  obtain ⟨⟨c,t⟩,rfl⟩ := (nativeCircleSlotEquiv l).surjective z
  rw [nativeCircleMatching_chart,nativeCircleSlotEquiv_circle,nativeCircleSlotEquiv_circle]

theorem nativeSlot_card (l : Fin 2  →  ℕ) :
    Nat.card (NativeSlots l)=4*((l 0+1)+(l 1+1)) := by
  have h := Nat.card_congr (nativeCircleSlotEquiv l)
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,nativeCircle_card] at h
  omega

/-- Properness is needed also on the protected H1 factors; unlike H2,
there is no same-original-factor exclusion for their angular partners. -/
theorem nativeRaw_ne_angular (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (L : ProperNumericLabels l P d m) (z : NativeSlots l) :
    (nativeRawSlotMatching l P).val z  ≠  (nativeAngularMatching l).val z := by
  obtain ⟨⟨c,u⟩,rfl⟩ := (nativeAngleSlotEquiv l).surjective z
  intro he
  have hh := congrArg L.val.2 (Quotient.sound (fullCircleSetoid_mate l P (nativeAngleSlotEquiv l (c,u))))
  change L.val.2 (Quotient.mk _ (nativeSlotCircle l (P.val (nativeAngleSlotEquiv l (c,u)))))=
    L.val.2 (Quotient.mk _ (nativeSlotCircle l (nativeAngleSlotEquiv l (c,u)))) at hh
  change P.val (nativeAngleSlotEquiv l (c,u))=(nativeAngularMatching l).val (nativeAngleSlotEquiv l (c,u)) at he
  rw [he,nativeAngularMatching_chart] at hh
  cases c with
  | inl c =>
    rcases c with ⟨b,t⟩
    have hev (v : Fin 2) :
        nativeSlotCircle l (nativeAngleSlotEquiv l (.inl (b,t),v))=.inl (b,v) := by
      fin_cases v <;> fin_cases t <;> rfl
    simp only [hev] at hh
    fin_cases u
    · exact L.property.1 b hh.symm
    · exact L.property.1 b hh
  | inr c =>
    rcases c with ⟨b,e,t⟩
    have hev (v : Fin 2) :
        nativeSlotCircle l (nativeAngleSlotEquiv l (.inr ⟨b,(e,t)⟩,v))=.inr ⟨b,(e,v)⟩ := by
      fin_cases v <;> fin_cases t <;> rfl
    simp only [hev] at hh
    fin_cases u
    · exact L.property.2 b e hh.symm
    · exact L.property.2 b e hh

noncomputable def nativePairSlack (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℤ :=
  (((l 0+1)+(l 1+1) : ℕ) : ℤ)-
    (Nat.card (Quotient (pairSetoid (nativeRawSlotMatching l P) (nativeAngularMatching l))) : ℤ)

theorem nativePairSlack_nonneg (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    0  ≤  nativePairSlack l P := by
  have h := four_mul_matching_join_classes_le_slots (nativeRawSlotMatching l P)
    (nativeAngularMatching l) (nativeRaw_ne_angular l P L)
  change 4*Nat.card (Quotient (pairSetoid (nativeRawSlotMatching l P)
    (nativeAngularMatching l))) ≤ Nat.card (NativeSlots l) at h
  rw [nativeSlot_card] at h
  unfold nativePairSlack
  omega

theorem nativeLargePairSlots_card_le_twenty_slack
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    ((largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)).card : ℤ)  ≤ 
      20*nativePairSlack l P := by
  have h := largePairSlots_card_add_twenty_components_le_five_slots
    (nativeRawSlotMatching l P) (nativeAngularMatching l) (nativeRaw_ne_angular l P L)
  rw [nativeSlot_card] at h
  unfold nativePairSlack
  omega

noncomputable def nativeAngularFaultEdges (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    Finset (MultiWalkSource.Edge l) :=
  Finset.univ.filter (fun a => ∃u t : Fin 2,
    P.val ((nativeAngularMatching l).val (MultiWalkSource.gramSlot sourceDegree l a u t))  ≠ 
      (nativeAngularMatching l).val (P.val (MultiWalkSource.gramSlot sourceDegree l a u t)))

private def nativeSlotEdge (l : Fin 2  →  ℕ) : NativeSlots l  →  Option (MultiWalkSource.Edge l)
  | ⟨.inl _,_⟩ => none
  | ⟨.inr ⟨b,(e,_)⟩,_⟩ => some ⟨b,e⟩

private noncomputable def nativeAngularFaultPorts (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (a : {a // a ∈ nativeAngularFaultEdges l P}) : Fin 2 × Fin 2 :=
  ⟨Classical.choose (Finset.mem_filter.mp a.property).2,
    Classical.choose (Classical.choose_spec (Finset.mem_filter.mp a.property).2)⟩

theorem nativeAngularFaultEdges_card_le_largePairSlots
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    (nativeAngularFaultEdges l P).card  ≤ 
      (largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)).card := by
  let enc : {a // a ∈ nativeAngularFaultEdges l P}  → 
      {z // z ∈ largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)} := fun a =>
    ⟨MultiWalkSource.gramSlot sourceDegree l a.val (nativeAngularFaultPorts l P a).1
      (nativeAngularFaultPorts l P a).2,by
      by_contra hn
      exact (Classical.choose_spec (Classical.choose_spec (Finset.mem_filter.mp a.property).2))
        (pairMatchings_commute_of_not_mem_largePairSlots (nativeRawSlotMatching l P)
          (nativeAngularMatching l) (nativeRaw_ne_angular l P L) _ hn)⟩
  have hi : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    have he := congrArg (fun z => nativeSlotEdge l z.val) h
    simpa only [enc,MultiWalkSource.gramSlot,nativeSlotEdge,Option.some.injEq] using he
  have h := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

theorem nativeAngularFaultEdges_card_le_twenty_slack
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m) :
    ((nativeAngularFaultEdges l P).card : ℤ)  ≤  20*nativePairSlack l P := by
  have h := nativeAngularFaultEdges_card_le_largePairSlots l P L
  have hb := nativeLargePairSlots_card_le_twenty_slack l P L
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end
