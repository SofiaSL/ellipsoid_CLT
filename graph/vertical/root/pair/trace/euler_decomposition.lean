import graph.vertical.root.pair.sample_wick
import graph.vertical.initial.trace.moment
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments
import graph.vertical.root.pair.actual.run_payload
import graph.vertical.root.pair.pretrace.outer_pair_fibers

/-!
# Euler decomposition

This module collects the following parts, each in its own section:

- `moment`: The genuine finite Wick moment of the vertical root-pair remainder
- `euler_decomposition`: The exact source/trace Euler decomposition of the original word
-/

/-! ## `moment` -/

section

/-! # The genuine finite Wick moment of the vertical root-pair remainder

The literal source label injections, three retained sectors, original Gaussian
factor colors, and cyclic outer indices are all part of the finite count.
The coefficient normalization is exact; no diagram-cardinality bound is used.
-/

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof

private theorem rootPairTermProduct_isPolyFn {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>termProduct τ k v S C i j) := by
  unfold termProduct
  apply IsPolyFn.prod
  intro x _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord (coordinate τ S C i j x).1
    (coordinate τ S C i j x).2).pow n).smul _

theorem rootPairRemainder_isPolyFn {d m : ℕ} (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>rootPairRemainder τ v i j) := by
  simp_rw [rootPairRemainder_eq_assignments]
  apply IsPolyFn.sum
  intro x _
  by_cases hij : i=j
  · simp only [assignmentTerm,hij,ite_true]
    exact IsPolyFn.const 0
  · simp only [assignmentTerm,ite_eq_right hij]
    exact (rootPairTermProduct_isPolyFn τ _ _ _ _ _).smul _

theorem rootPairRemainder_isSymm {d m : ℕ} (τ : FramedShape) (v : Fin m→ Fin d→ℝ) :
    (rootPairRemainder τ v).IsSymm := by
  change (rootPairRemainder τ v).transpose=rootPairRemainder τ v
  ext i j
  by_cases hij : i=j
  · subst j
    rfl
  simp only [Matrix.transpose_apply,rootPairRemainder,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro C _
  ring

/-- Entry-product moments are genuine original-factor Wick counts. -/
theorem integral_product_rootPairRemainder_eq_count {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (i j : B→ Fin d) :
    (∫v : Fin m→ Fin d→ℝ,(∏b : B,rootPairRemainder (τ b) v (i b) (j b))
      ∂gaussianSample d m)=
      ∑x : (∀b,Assignment (τ b) d m),if ∀b,i b≠j b then
        (Nat.card (GlobalNumericPairing (productDegree τ (fun b=>(x b).2.2))
          (productCoordinate τ (fun b=>(x b).1) (fun b=>(x b).2.1) i j)) : ℝ)*
          (d : ℝ)⁻¹^(2*(∑b : B,((τ b).squares+2))) else 0 := by
  have hterm (b : B) (x : Assignment (τ b) d m) (v : Fin m→ Fin d→ℝ) :
      assignmentTerm (τ b) v x (i b) (j b)=
        if i b≠j b then coefficient d x.2.2*termProduct (τ b) x.2.2 v x.1 x.2.1 (i b) (j b) else 0 := by
    by_cases hij : i b=j b <;> simp [assignmentTerm,hij]
  have hp (v : Fin m→ Fin d→ℝ) :
      (∏b : B,rootPairRemainder (τ b) v (i b) (j b))=
      ∑x : (∀b,Assignment (τ b) d m),if ∀b,i b≠j b then
        (∏b : B,coefficient d (x b).2.2)*
          (∏b : B,termProduct (τ b) (x b).2.2 v (x b).1 (x b).2.1 (i b) (j b)) else 0 := by
    simp_rw [rootPairRemainder_eq_assignments]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hterm,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀b,i b≠j b
    · simp only [ite_eq_left hx]
      rw [integral_const_mul]
      exact coefficient_product_integral_normalized τ hrows _ _ _ _ _
    · simp only [ite_eq_right hx,integral_zero]
  · intro x _
    by_cases hx : ∀b,i b≠j b
    · simp only [ite_eq_left hx]
      exact ((IsPolyFn.prod Finset.univ (fun b _=>
        rootPairTermProduct_isPolyFn (τ b) _ _ _ _ _)).smul _).integrable
    · simp only [ite_eq_right hx]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

abbrev RootPairRawTraceData {K : ℕ} (τ : Fin K→ FramedShape) (d m : ℕ) :=
  TraceEndpoints K d × (∀b,Assignment (τ b) d m)

def RootPairValidTraceData {K d m : ℕ} (τ : Fin K→ FramedShape)
    (p : RootPairRawTraceData τ d m) : Prop:=
  CyclicTraceEndpoints p.1 ∧ ∀b,(p.1 b).1≠(p.1 b).2

abbrev RootPairTraceLabeling {K : ℕ} (τ : Fin K→ FramedShape) (d m : ℕ) :=
  {p : RootPairRawTraceData τ d m // RootPairValidTraceData τ p}

abbrev RootPairTracePairing {K d m : ℕ} (τ : Fin K→ FramedShape)
    (p : RootPairRawTraceData τ d m) :=
  GlobalNumericPairing (productDegree τ (fun b=>(p.2 b).2.2))
    (productCoordinate τ (fun b=>(p.2 b).1) (fun b=>(p.2 b).2.1)
      (fun b=>(p.1 b).1) (fun b=>(p.1 b).2))

abbrev RootPairTraceWickConfiguration {K : ℕ} (τ : Fin K→ FramedShape) (d m : ℕ) :=
  Σp : RootPairTraceLabeling τ d m,RootPairTracePairing τ p.val

noncomputable def rootPairTraceMass {K : ℕ} (τ : Fin K→ FramedShape) (d m : ℕ) : ℝ:=
  (Nat.card (RootPairTraceWickConfiguration τ d m) : ℝ)*
    (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+2)))

theorem rootPairTraceMass_nonneg {K : ℕ} (τ : Fin K→ FramedShape) (d m : ℕ) :
    0≤ rootPairTraceMass τ d m :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)

/-- The actual cyclic trace moment, before any combinatorial mass bound. -/
theorem integral_rootPairRemainder_trace_eq_count {K d m : ℕ}
    (τ : Fin K→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (hK : 0< K) :
    (∫v : Fin m→ Fin d→ℝ,(List.ofFn (fun b=>rootPairRemainder (τ b) v)).prod.trace
      ∂gaussianSample d m)=rootPairTraceMass τ d m := by
  classical
  let : Fintype (RootPairTraceLabeling τ d m):=Fintype.ofFinite _
  have hentry (e : TraceEndpoints K d) :
      (∫v : Fin m→ Fin d→ℝ,(if CyclicTraceEndpoints e then
        ∏b,rootPairRemainder (τ b) v (e b).1 (e b).2 else 0) ∂gaussianSample d m)=
      ∑x : (∀b,Assignment (τ b) d m),if RootPairValidTraceData τ (e,x) then
        (Nat.card (RootPairTracePairing τ (e,x)) : ℝ)*
          (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+2))) else 0 := by
    by_cases he : CyclicTraceEndpoints e
    · simp only [RootPairValidTraceData,he,true_and,ite_true]
      rw [integral_product_rootPairRemainder_eq_count (d := d) (m := m) τ hrows
        (fun b=>(e b).1) (fun b=>(e b).2)]
      apply Finset.sum_congr
      · ext x
        simp
      · intro x _
        exact ite_congr rfl (fun _=>rfl) (fun _=>rfl)
    · simp only [RootPairValidTraceData,he,false_and,ite_false,
        integral_zero,Finset.sum_const_zero]
  simp_rw [matrixProduct_trace_eq_cyclic_entries _ hK]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs:=(Fintype.sum_prod_type (fun p : RootPairRawTraceData τ d m=>
      if RootPairValidTraceData τ p then (Nat.card (RootPairTracePairing τ p) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+2))) else 0)).symm
    rw [hs]
    change (∑p : RootPairRawTraceData τ d m,if RootPairValidTraceData τ p then
      (Nat.card (RootPairTracePairing τ p) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+2))) else 0)=_
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun p : RootPairRawTraceData τ d m=>RootPairValidTraceData τ p)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [rootPairTraceMass,RootPairTraceWickConfiguration,Nat.card_sigma,Nat.cast_sum]
  · intro e _
    by_cases he : CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      exact (IsPolyFn.prod Finset.univ (fun b _=>rootPairRemainder_isPolyFn _ _ _)).integrable
    · simp only [ite_eq_right he]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

/-- The true even operator-norm moment is bounded by the literal finite mass.
This does not impose any upper bound on that mass. -/
theorem integral_rootPairRemainder_norm_even_le_count {d m q : ℕ}
    (τ : FramedShape)
    (hrows : ∀a : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge a c=4) (hq : 0< q) :
    (∫v : Fin m→ Fin d→ℝ,‖rootPairRemainder τ v‖^(2*q) ∂gaussianSample d m)≤
      rootPairTraceMass (fun _ : Fin (2*q)=>τ) d m := by
  have htrace : Integrable (fun v : Fin m→ Fin d→ℝ=>(rootPairRemainder τ v^(2*q)).trace)
      (gaussianSample d m) :=
    (IsPolyFn.trace_pow (rootPairRemainder_isPolyFn (d := d) (m := m) τ) (2*q)).integrable
  have hnorm:=integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v : Fin m→ Fin d→ℝ=>
      pow_nonneg (norm_nonneg (rootPairRemainder τ v)) (2*q))) htrace
    (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
      (rootPairRemainder_isSymm τ v) hq))
  apply hnorm.trans_eq
  simpa only [List.ofFn_const,List.prod_replicate] using
    integral_rootPairRemainder_trace_eq_count (d := d) (m := m)
      (fun _ : Fin (2*q)=>τ) (fun _=>hrows) (by omega)

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `euler_decomposition` -/

section

/-! # The exact source/trace Euler decomposition of the original word

Both terms below are computed from the SAME original raw pairing. The
chronological outer term is nonnegative. The pretrace source term is kept
as an integer until its separate weighted source inequality is established.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof
namespace OuterTransfer
variable {K : ℕ}

noncomputable def actualOuterComponentCount (τ : Fin K → FramedShape)
    (k : Fin K → Fin 3) (l : Fin K → ℕ) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) : ℕ :=
  Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P)))

noncomputable def pretraceSourceEulerSlack (τ : Fin K → FramedShape)
    (k : Fin K → Fin 3) (l : Fin K → ℕ) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) : ℤ :=
  2 * (generatedClassEdgeCount τ l : ℤ) - (K : ℤ) +
    2 * (actualOuterComponentCount τ k l hτ P : ℤ) -
      (2 * (generatedRowCount τ k l P : ℤ) +
        (Nat.card (Quotient (pretraceCircleSetoid τ k l P)) : ℤ))

noncomputable def outerTraceEulerSlack (τ : Fin K → FramedShape)
    (k : Fin K → Fin 3) (l : Fin K → ℕ) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) : ℕ :=
  K + 1 - (actualOuterComponentCount τ k l hτ P +
    (outerTraceCircleClasses τ k l P).card)

 theorem outerTraceEulerSlack_identity (τ : Fin K → FramedShape)
    (k : Fin K → Fin 3) (l : Fin K → ℕ) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) (hK : 0 < K) :
    outerTraceEulerSlack τ k l hτ P + actualOuterComponentCount τ k l hτ P +
      (outerTraceCircleClasses τ k l P).card = K + 1 := by
  have h := actualOuterCopyComponents_add_traceClasses_le τ k l hτ P hK
  change actualOuterComponentCount τ k l hτ P + _ ≤ K + 1 at h
  unfold outerTraceEulerSlack
  omega

 theorem generatedClassDeficit_source_trace_identity (τ : Fin K → FramedShape)
    (k : Fin K → Fin 3) (l : Fin K → ℕ) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) (hK : 0 < K) :
    generatedClassDeficit τ k l nextIndex P =
      (K : ℤ) - (actualOuterComponentCount τ k l hτ P : ℤ) +
        pretraceSourceEulerSlack τ k l hτ P + (outerTraceEulerSlack τ k l hτ P : ℤ) := by
  have hm := actualTraceMergeLoss_add_postBoundary τ k l P
  rw [pretraceOuterCircleClasses_card τ k l hτ P, Fintype.card_fin] at hm
  have hmi := congrArg (fun n : ℕ => (n : ℤ)) hm
  have he := congrArg (fun n : ℕ => (n : ℤ))
    (outerTraceEulerSlack_identity τ k l hτ P hK)
  rw [generatedClassDeficit_pretrace_merge]
  unfold generatedPretraceDeficit pretraceSourceEulerSlack
  push_cast at hmi he
  omega

 theorem generatedClassDeficit_sub_traceOrder (q : ℕ) (τ : Fin (2*q) → FramedShape)
    (k : Fin (2*q) → Fin 3) (l : Fin (2*q) → ℕ)
    (hτ : ∀ b, ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (hq : 0 < q) :
    generatedClassDeficit τ k l nextIndex P - (q : ℤ) =
      (q : ℤ) - (actualOuterComponentCount τ k l hτ P : ℤ) +
        pretraceSourceEulerSlack τ k l hτ P + (outerTraceEulerSlack τ k l hτ P : ℤ) := by
  have h := generatedClassDeficit_source_trace_identity τ k l hτ P (by omega)
  push_cast at h
  omega

 theorem actualOuterComponentCount_le_traceOrder (q : ℕ) (τ : Fin (2*q) → FramedShape)
    (k : Fin (2*q) → Fin 3) (l : Fin (2*q) → ℕ)
    (hτ : ∀ b, ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    {d m : ℕ} (X : GeneratedClassLabels τ k l nextIndex P d m) :
    actualOuterComponentCount τ k l hτ P ≤ q := by
  have h := actualOuterCopyComponents_two_mul_card_le τ k l hτ nextIndex P X
  rw [Fintype.card_fin] at h
  change 2 * actualOuterComponentCount τ k l hτ P ≤ 2*q at h
  omega

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
