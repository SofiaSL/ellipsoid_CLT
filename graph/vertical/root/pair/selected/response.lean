import graph.vertical.root.pair.raw.combination_probability
import graph.vertical.root.pair.sample_wick

/-!
# Response

This module collects the following parts, each in its own section:

- `moment`: Literal fixed Hermite sectors of the root-pair response.  Sector selection is outside the source-depth and walk sums, so all cancellations in the existing per-sector terminal masses are retained.
- `response`
-/

/-! ## `moment` -/

section

/-! Literal fixed Hermite sectors of the root-pair response.  Sector
selection is outside the source-depth and walk sums, so all cancellations
in the existing per-sector terminal masses are retained. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram
open MPInverse FixedSourceWalk FreeInterval HorizontalMPEvolution
variable {K d m : ℕ}

noncomputable def sectorSampleWeight (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑S : Fin (τ.squares+1) ↪ Fin m,
    (∑C : Fin (τ.interior+4) ↪ Fin d,
      VerticalRootPairWick.coefficient d k * VerticalRootPairSampleWick.termProduct τ k v S C) •
        Pi.single (S 0) 1

noncomputable def sectorCollision (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) : Mat d := offdiagLift v (sectorSampleWeight τ k v)

noncomputable def sectorPowerResponse (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  offdiagLift v ((offdiagGram v^n)*ᵥsectorSampleWeight τ k v)

noncomputable def sectorPathProduct {τ : FramedShape} {n d m : ℕ}
    (k : Fin 3) (v : Fin m → Fin d → ℝ) (x : SourcePathAssignment τ n d m)
    (i j : Fin d) : ℝ :=
  v (x.2.2.1 0) i * v (x.2.2.1 0) j *
    (VerticalRootPairWick.coefficient d k *
      VerticalRootPairSampleWick.termProduct τ k v x.1 x.2.1) *
    gramTraceMonomial v (pathLabels x.2.2.1 x.2.2.2)

private theorem offdiagLift_entry (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) (i j : Fin d) :
    offdiagLift v w i j = if i=j then 0 else ∑a, (v a i*v a j)*w a := by
  rw [offdiagLift_eq_sum]
  by_cases hij : i=j
  · simp [Matrix.sum_apply, Matrix.smul_apply, offdiagFeature, offdiagProjection_apply,
      SeedAlgebra.seedOffDiag, hij]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, offdiagFeature,
      offdiagProjection_apply, SeedAlgebra.seedOffDiag, ite_eq_right hij, vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem sectorSampleWeight_apply (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    sectorSampleWeight τ k v a =
      ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
        if a=S 0 then VerticalRootPairWick.coefficient d k *
          VerticalRootPairSampleWick.termProduct τ k v S C else 0 := by
  simp only [sectorSampleWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : a=S 0 <;> simp [h]

/-- The actual marked source and its unrestricted response walk. -/
theorem sectorPowerResponse_entry (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (n : ℕ) (i j : Fin d) :
    sectorPowerResponse τ k v n i j =
      ∑x : SourcePathAssignment τ n d m,
        if i≠j ∧ SourcePathValid x then sectorPathProduct k v x i j else 0 := by
  unfold sectorPowerResponse
  rw [offdiagLift_entry]
  by_cases hij : i=j
  · simp only [hij, ite_true, ne_eq, not_true_eq_false, false_and, ite_false,
      Finset.sum_const_zero]
  · rw [ite_eq_right hij, ←matrix_open_walk_sum (offdiagGram v)
      (fun a => v a i*v a j) (sectorSampleWeight τ k v) n]
    simp_rw [sectorSampleWeight_apply, Finset.mul_sum]
    simp only [SourcePathAssignment, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
    change (∑C : Fin (τ.interior+4) ↪ Fin d,
      ∑A : Fin (n+1) → Fin m, (v (A 0) i*v (A 0) j)*
        (∏e : Fin n, offdiagGram v (A e.castSucc) (A e.succ))*
          (if A (Fin.last n)=S 0 then VerticalRootPairWick.coefficient d k *
            VerticalRootPairSampleWick.termProduct τ k v S C else 0)) = _
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro A _
    rw [product_offdiagGram_entries v (fun e => (A e.castSucc, A e.succ)),
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    by_cases ha : A (Fin.last n)=S 0
    · by_cases hD : ∀e, (D e).1≠(D e).2
      · have hv : i≠j ∧ SourcePathValid (S,C,A,D) := ⟨hij,ha,hD⟩
        rw [ite_eq_left hD, ite_eq_left ha, ite_eq_left hv]
        dsimp only [sectorPathProduct, pathLabels]
        ring
      · simp only [ha, hD, SourcePathValid, hij, ne_eq, not_false_eq_true, ite_true,
          and_false, ite_false, mul_zero, zero_mul]
    · simp only [ha, SourcePathValid, hij, ne_eq, not_false_eq_true, true_and, false_and,
        ite_false, mul_zero]

private theorem movingRootTerm_eq_sample (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (C : Fin (τ.interior+4) ↪ Fin d) (a : Fin m) (i j : Fin d) :
    movingRootTerm τ k v S C a i j =
      v a i * v a j * VerticalRootPairSampleWick.termProduct τ k v S C := by
  unfold movingRootTerm VerticalRootPairSampleWick.termProduct
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  fin_cases k <;>
    norm_num [VerticalRootPairWick.degree, VerticalRootPairWick.extraDegree,
      movingRootCoordinate, movingExtraCoordinate, VerticalRootPairSampleWick.degree,
      VerticalRootPairSampleWick.extraDegree, VerticalRootPairSampleWick.coordinate,
      VerticalRootPairSampleWick.extraCoordinate, Fin.prod_univ_succ,
      sampleHermite_zero, sampleHermite_one] <;> ring

 theorem sectorPathProduct_eq_term {τ : FramedShape} {n : ℕ} (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (x : SourcePathAssignment τ n d m) (i j : Fin d) :
    sectorPathProduct k v x i j =
      VerticalRootPairWick.coefficient d k *
        termProduct τ k v x.1 x.2.1 (x.2.2.1 0) i j (pathLabels x.2.2.1 x.2.2.2) := by
  rw [termProduct_factor, movingRootTerm_eq_sample]
  unfold sectorPathProduct
  ring

private noncomputable def sectorMixedTraceProduct (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (l : Fin K → ℕ) (x : MixedTraceRawLabels τ l d m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏b, sectorPathProduct (κ b) v
    (x.1 b, x.2.1 b, x.2.2.1 b, x.2.2.2.1 b)
    (x.2.2.2.2.1 b) (x.2.2.2.2.2 b)

private theorem mixedTrace_sum_subtype {τ : Fin K → FramedShape} {l : Fin K → ℕ}
    (F : MixedTraceRawLabels τ l d m → ℝ) :
    (∑x : MixedTraceLabels τ l nextIndex d m, F x.val) =
      ∑x : MixedTraceRawLabels τ l d m, if MixedTraceValid nextIndex x then F x else 0 := by
  symm
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun x : MixedTraceRawLabels τ l d m =>
    MixedTraceValid nextIndex x) (F := inferInstance) (by simp)]

 theorem sectorPowerResponse_trace_eq_sectorSum (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (l : Fin K → ℕ) (hK : 0 < K)
    (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b))).prod.trace =
      ∑x : MixedTraceLabels τ l nextIndex d m, mixedTraceSectorProduct κ x v := by
  let F : MixedTraceRawLabels τ l d m → ℝ := fun x => sectorMixedTraceProduct τ κ l x v
  have htrace : (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b))).prod.trace =
      ∑y : TraceEndpoints K d × (∀b, SourcePathAssignment (τ b) (l b) d m),
        if MixedTraceValid nextIndex (mixedTraceRawSourceEquiv τ l d m y)
        then F (mixedTraceRawSourceEquiv τ l d m y) else 0 := by
    rw [matrixProduct_trace_eq_cyclic_entries _ hK, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    simp_rw [sectorPowerResponse_entry]
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_ite_zero]
    by_cases he : CyclicTraceEndpoints e
    · simp only [he, ite_true]
      apply Finset.sum_congr rfl
      intro x _
      rw [mixedTraceRawSourceEquiv_valid]
      simp only [he, true_and]
      by_cases hx : ∀b, (e b).1≠(e b).2 ∧ SourcePathValid (x b)
      · simp only [ite_eq_left hx]
        rfl
      · simp only [ite_eq_right hx]
    · simp only [he, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [mixedTraceRawSourceEquiv_valid]
      simp only [he, false_and, ite_false]
  have hf (x : MixedTraceLabels τ l nextIndex d m) :
      F x.val = mixedTraceSectorProduct κ x v := by
    unfold F sectorMixedTraceProduct mixedTraceSectorProduct
    simp_rw [sectorPathProduct_eq_term]
    exact Finset.prod_mul_distrib
  simp_rw [←hf]
  rw [htrace, mixedTrace_sum_subtype]
  exact (mixedTraceRawSourceEquiv τ l d m).sum_comp
    (fun x => if MixedTraceValid nextIndex x then F x else 0)

 theorem integral_sectorPowerResponse_trace_eq_nativeMass (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (l : Fin K → ℕ) (hK : 0 < K)
    (hrows : ∀b (q : Fin (τ b).squares),
      ∑c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b))).prod.trace
        ∂gaussianSample d m) =
      nativeWordSignedMass τ κ nextIndex d m l (fun _ => 1) := by
  simp_rw [sectorPowerResponse_trace_eq_sectorSum τ κ l hK]
  rw [integral_mixedTraceSectorSum_eq_generated_classes τ κ l nextIndex d m hrows,
    nativeWordSignedMass_one_eq_generated_classes]
  rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end

/-! ## `response` -/

section

open Matrix MeasureTheory Polynomial Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram
open MPInverse FixedSourceWalk FreeInterval HorizontalMPEvolution
open ActualIndependentGap SourceCollision FiniteCoordinateAdjoint
variable {K d m : ℕ}

 theorem sectorPowerResponse_isPolyFn (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (l : Fin K → ℕ) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b))).prod.trace) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑x : MixedTraceLabels τ l nextIndex d m, mixedTraceSectorProduct κ x v) :=
    IsPolyFn.sum Finset.univ (fun x _ => mixedTraceSectorProduct_isPolyFn κ x)
  convert hh using 1
  funext v
  exact sectorPowerResponse_trace_eq_sectorSum τ κ l hK v

noncomputable def sectorPolynomialResponse (τ : FramedShape) (k : Fin 3)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (WrapTelescope.offdiagLiftConstraint v) p (sectorCollision τ k v)

 theorem sectorPolynomialResponse_eq_sample (τ : FramedShape) (k : Fin 3)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) :
    sectorPolynomialResponse τ k p v =
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥsectorSampleWeight τ k v) := by
  exact offdiagLift_matrix_polynomial_intertwine v p (sectorSampleWeight τ k v)

 theorem sectorPolynomialResponse_eq_sum (τ : FramedShape) (k : Fin 3)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) :
    sectorPolynomialResponse τ k p v =
      ∑n : Fin (p.natDegree+1), p.coeff n.val • sectorPowerResponse τ k v n.val := by
  rw [sectorPolynomialResponse_eq_sample]
  simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Matrix.smul_mulVec,
    map_sum, map_smul, sectorPowerResponse]
  exact (Fin.sum_univ_eq_sum_range
    (fun n : ℕ => p.coeff n • offdiagLift v ((offdiagGram v)^n*ᵥsectorSampleWeight τ k v))
      (p.natDegree+1)).symm

 theorem sectorPolynomial_trace_eq_sum (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (p : Fin K → ℝ[X]) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => sectorPolynomialResponse (τ b) (κ b) (p b) v)).prod.trace =
      ∑l : (b : Fin K) → Fin ((p b).natDegree+1), (∏b, (p b).coeff (l b).val) *
        (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b).val)).prod.trace := by
  simp_rw [sectorPolynomialResponse_eq_sum]
  rw [matrixProduct_sum, Matrix.trace_sum]
  simp_rw [matrixProduct_smul, Matrix.trace_smul, smul_eq_mul]

 theorem sectorPolynomial_trace_isPolyFn (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (p : Fin K → ℝ[X]) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => sectorPolynomialResponse (τ b) (κ b) (p b) v)).prod.trace) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑l : (b : Fin K) → Fin ((p b).natDegree+1), (∏b, (p b).coeff (l b).val) *
        (List.ofFn (fun b => sectorPowerResponse (τ b) (κ b) v (l b).val)).prod.trace) :=
    IsPolyFn.sum Finset.univ (fun l _ =>
      (sectorPowerResponse_isPolyFn τ κ (fun b => (l b).val) hK).smul _)
  convert hh using 1
  funext v
  exact sectorPolynomial_trace_eq_sum τ κ p v

 theorem integral_sectorPolynomial_trace_eq_nativeMass (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (p : Fin K → ℝ[X]) (hK : 0 < K)
    (hrows : ∀b (q : Fin (τ b).squares),
      ∑c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => sectorPolynomialResponse (τ b) (κ b) (p b) v)).prod.trace
        ∂gaussianSample d m) =
      ∑l : (b : Fin K) → Fin ((p b).natDegree+1), (∏b, (p b).coeff (l b).val) *
        nativeWordSignedMass τ κ nextIndex d m (fun b => (l b).val) (fun _ => 1) := by
  simp_rw [sectorPolynomial_trace_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_sectorPowerResponse_trace_eq_nativeMass τ κ (fun b => (l b).val) hK hrows]
  · intro l _
    exact ((sectorPowerResponse_isPolyFn τ κ (fun b => (l b).val) hK).smul _).integrable

 theorem integral_sectorPolynomial_trace_eq_commonBox (τ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (p : Fin K → ℝ[X]) (hK : 0 < K)
    (hrows : ∀b (q : Fin (τ b).squares),
      ∑c : Fin ((τ b).interior+2), (τ b).edge q c=4)
    (L : ℕ) (hL : ∀b, (p b).natDegree ≤ L) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => sectorPolynomialResponse (τ b) (κ b) (p b) v)).prod.trace
        ∂gaussianSample d m) =
      ∑q : Fin K → Fin (L+1), noLeadingFreeSignedMass τ κ nextIndex d m Finset.univ
        (fun b => (q b).val) (fun _ => 1) *
          ∏b, mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m *
            (PowerSeries.X * gramIndependentGapWeightSeries d m)^(q b).val) := by
  rw [integral_sectorPolynomial_trace_eq_nativeMass τ κ p hK hrows]
  have hi := actual_independent_gap_signed_polynomial_adjoint
    (d:=d) (m:=m) τ κ nextIndex p (fun _ => 1)
  convert hi.trans ?_ using 1
  · apply Finset.sum_congr
    · ext Z; simp
    · intro Z _; rfl
  · let f : (Fin K → Fin (L+1)) → ℝ := fun q =>
      noLeadingFreeSignedMass τ κ nextIndex d m Finset.univ
        (fun b => (q b).val) (fun _ => 1) *
          ∏b, mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m *
            (PowerSeries.X * gramIndependentGapWeightSeries d m)^(q b).val)
    have hz (q : Fin K → Fin (L+1)) (hq : ∃b, (p b).natDegree < (q b).val) : f q = 0 := by
      obtain ⟨b, hb⟩ := hq
      have hh := mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p b)
        (gramIndependentGapWeightSeries d m) (q b).val hb
      have hp : (∏b, mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m *
          (PowerSeries.X * gramIndependentGapWeightSeries d m)^(q b).val)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b) hh
      dsimp only [f]
      rw [hp, mul_zero]
    calc
      _ = ∑q : (b : Fin K) → Fin ((p b).natDegree+1),
          f (finiteBoxEmbedding (fun b => (p b).natDegree) L hL q) := by
        apply Finset.sum_congr
        · ext Z; simp
        · intro q _
          simp only [f, finiteBoxEmbedding]
          congr 1
          apply Finset.prod_congr rfl
          intro b _
          rw [independent_gap_mode_normal_form]
          rfl
      _ = _ := by
        convert finiteBox_sum_eq_of_vanishing (fun b => (p b).natDegree) L hL f hz using 1
        all_goals
          apply Finset.sum_congr
          · ext Z; simp
          · intro Z _; rfl

 theorem integral_sectorPolynomial_trace_eq_stream (σ : Fin K → FramedShape)
    (r : Fin K → ℕ) (κ : Fin K → Fin 3)
    (hσ : ∀b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (p : Fin K → ℝ[X]) (hK : 0 < K) (L : ℕ) (hL : ∀b, (p b).natDegree ≤ L) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => sectorPolynomialResponse (stemFamily σ r b) (κ b) (p b) v)).prod.trace
        ∂gaussianSample d m) =
      ∑q : Fin K → Fin (L+1), originalCollisionStreamMass σ r κ (fun b => (q b).val)
        hσ nextIndex d m (fun _ _ _ =>
          (d : ℝ)⁻¹^(2*generatedClassEdgeCount (stemFamily σ r) (fun b => (q b).val))) *
            ∏b, mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m *
              (PowerSeries.X * gramIndependentGapWeightSeries d m)^(q b).val) := by
  have hrows : ∀b (a : Fin (stemFamily σ r b).squares),
      (∑c : Fin ((stemFamily σ r b).interior+2), (stemFamily σ r b).edge a c)=4 :=
    fun b a => (stemFamilySourceGeometry σ r hσ b).degreeFourRows a a.isLt
  rw [integral_sectorPolynomial_trace_eq_commonBox (stemFamily σ r) κ p hK hrows L hL]
  apply Finset.sum_congr rfl
  intro q _
  rw [noLeadingFreeSignedMass_one_eq_structural_collision,
    sum_original_source_collisions_eq_complete_cleanStreams σ r κ (fun b => (q b).val)
      hσ nextIndex d m (fun _ _ _ =>
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount (stemFamily σ r) (fun b => (q b).val)))]

noncomputable def sectorRawResponse (σ : FramedShape) (k : Fin 3) (γ : ℝ) (N : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑r : Fin (N+1), (-1 : ℝ)^r.val •
    sectorPolynomialResponse (FramedShape.stem r.val σ.wrap) k
      (rawMPPrimitivePolynomial γ (N-r.val)) v

 theorem sectorRawResponse_trace_eq_sum (σ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (γ : ℝ) (N : ℕ) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => sectorRawResponse (σ b) (κ b) γ N v)).prod.trace =
      ∑r : Fin K → Fin (N+1), (∏b, (-1 : ℝ)^(r b).val) *
        (List.ofFn (fun b => sectorPolynomialResponse (stemFamily σ (fun b => (r b).val) b)
          (κ b) (rawMPPrimitivePolynomial γ (N-(r b).val)) v)).prod.trace := by
  simp only [sectorRawResponse]
  rw [matrixProduct_sum, Matrix.trace_sum]
  simp_rw [matrixProduct_smul, Matrix.trace_smul, smul_eq_mul]

 theorem integral_sectorRawResponse_trace_eq_terminalMass (σ : Fin K → FramedShape)
    (κ : Fin K → Fin 3) (hσ : ∀b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0 < K) (hd : 0 < d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => sectorRawResponse (σ b) (κ b) γ N v)).prod.trace
        ∂gaussianSample d m) =
      terminalHitResummedGaussianMass σ κ nextIndex d m γ N := by
  simp_rw [sectorRawResponse_trace_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have he (r : Fin K → Fin (N+1)) :=
      integral_sectorPolynomial_trace_eq_stream (d:=d) (m:=m) σ (fun b => (r b).val) κ hσ
        (fun b => rawMPPrimitivePolynomial γ (N-(r b).val)) hK N
        (fun b => (rawMPPrimitivePolynomial_natDegree_le γ (N-(r b).val)).trans (Nat.sub_le _ _))
    simp_rw [he]
    simp_rw [originalCollisionStreamMass_constant_eq_retainedCollisionStreamMass,
      retainedCollisionStreamMass_gaussian_eq_orientedSkeleton σ κ nextIndex _ _ d m hd hcal]
    simp_rw [Finset.mul_sum]
    rw [sum_signed_oriented_eq_boundedSkeleton σ κ nextIndex d m γ N,
      boundedSkeletonGaussianMass_eq_terminalHitResummed]
  · intro r _
    exact ((sectorPolynomial_trace_isPolyFn (stemFamily σ (fun b => (r b).val)) κ
      (fun b => rawMPPrimitivePolynomial γ (N-(r b).val)) hK).smul _).integrable

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end
