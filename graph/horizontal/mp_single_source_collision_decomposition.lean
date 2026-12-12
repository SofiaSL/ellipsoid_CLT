import graph.vertical.root.pair.raw.coupled_source_response
import graph.mp.series_coefficient_support
import graph.horizontal.mp_whole_terminal_bound

/-!
# Mp single source collision decomposition

This module collects the following parts, each in its own section:

- `mp_raw_primitive_tail`: A literal tail of the actual raw primitive polynomial has the SAME ordinary independent-gap response. Every discarded graph term has degree below the response index, so its coefficient is genuinely an
- `mp_single_source_collision_decomposition`: Exact single-source primitive and its direct root-pair response
-/

/-! ## `mp_raw_primitive_tail` -/

section

/-! A literal tail of the actual raw primitive polynomial has the SAME
ordinary independent-gap response. Every discarded graph term has degree
below the response index, so its coefficient is genuinely annihilated. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse VerticalRawEvaluation

noncomputable def rawMPPrimitiveTail (γ : ℝ) (L q : ℕ) : ℝ[X] :=
  ∑k∈(Finset.range (L+1)).filter (fun k=>q≤ k),
    (rawPathCutMultiplier γ L k*(-1 : ℝ)^k) • mpGraphPolynomial γ k

theorem rawMPPrimitiveTail_natDegree_le (γ : ℝ) (L q : ℕ) :
    (rawMPPrimitiveTail γ L q).natDegree≤ L := by
  unfold rawMPPrimitiveTail
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hkL: k< L+1:=Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  exact (natDegree_smul_le _ _).trans ((mpGraphPolynomial_natDegree_le γ k).trans (by omega))

/-- All coefficients at or above q are unchanged by the literal tail. -/
theorem rawMPPrimitiveTail_coeff_eq (γ : ℝ) (L q j : ℕ) (hq : q≤ j) :
    (rawMPPrimitiveTail γ L q).coeff j=(rawMPPrimitivePolynomial γ L).coeff j := by
  unfold rawMPPrimitiveTail rawMPPrimitivePolynomial
  simp only [finsetSum_coeff]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : q≤ k
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    have hz : (mpGraphPolynomial γ k).coeff j=0 :=
      coeff_eq_zero_of_natDegree_lt ((mpGraphPolynomial_natDegree_le γ k).trans_lt (by omega))
    simp only [Polynomial.coeff_smul,hz,smul_zero]

private theorem coefficientFunctional_eq_sum_of_degree_le
    (p : ℝ[X]) (S : PowerSeries ℝ) (L : ℕ) (hp : p.natDegree≤ L) :
    mpSeriesCoefficientFunctional p S=∑j∈Finset.range (L+1),p.coeff j*PowerSeries.coeff j S := by
  unfold mpSeriesCoefficientFunctional
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1))
  intro j _ hj
  have hd : p.natDegree< j := by
    have hn : ¬j< p.natDegree+1:=by simpa only [Finset.mem_range] using hj
    omega
  rw [coeff_eq_zero_of_natDegree_lt hd,zero_mul]

/-- The complete original ordinary coefficient is recovered from the
actual high-degree graph tail; no approximation or absolute value occurs. -/
theorem rawMPPrimitiveTail_independent_gap_response (γ : ℝ) (L q : ℕ)
    (T : PowerSeries ℝ) :
    mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ L) (T*(PowerSeries.X*T)^q)=
      mpSeriesCoefficientFunctional (rawMPPrimitiveTail γ L q) (T*(PowerSeries.X*T)^q) := by
  rw [coefficientFunctional_eq_sum_of_degree_le _ _ L (rawMPPrimitivePolynomial_natDegree_le γ L),
    coefficientFunctional_eq_sum_of_degree_le _ _ L (rawMPPrimitiveTail_natDegree_le γ L q)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : q≤ j
  · rw [rawMPPrimitiveTail_coeff_eq γ L q j hj]
  · have hz : PowerSeries.coeff j (T*(PowerSeries.X*T)^q)=0 := by
      rw [independent_gap_mode_normal_form,PowerSeries.coeff_X_pow_mul',ite_eq_right hj]
    rw [hz,mul_zero,mul_zero]

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_single_source_collision_decomposition` -/

section

/-! # Exact single-source primitive and its direct root-pair response

The actual alternating lifted prefix is retained intact.  The root-pair
response has coefficient minus one at the original shifted cap; all other
compensated collision terms remain literal matrices.  No estimate is made.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation WrapProductBridge
  SeedFirstWrapContractions FreshBoundaryPairContractions

variable {d m : ℕ}

/-- The actual alternating prefix starts at the symmetrized oriented source. -/
noncomputable def singleSourceAlternatingSourcePrefix (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  alternatingSourcePrefix (symmetrizedFramedSource τ v) (actualStemMatrix τ v)

/-- The calibrated one-wrap formula on each actual later source. -/
theorem singleSourceStem_succ_eq_compensated (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (N r : ℕ)
    (hm : τ.squares+N ≤ m) (hr : r < N) :
    actualStemMatrix τ v (r+1) =
      offdiagLiftConstraint v (actualStemMatrix τ v r)-γ • actualStemMatrix τ v r-
        compensatedWrapCollision (FramedShape.stem r τ.wrap) v := by
  have hs : (FramedShape.stem r τ.wrap).squares ≤ m := by
    rw [FramedShape.stem_squares]
    change r+(τ.squares+1) ≤ m
    omega
  have hsym : ((FramedShape.stem r τ.wrap).toShape.matrix v).transpose =
      (FramedShape.stem r τ.wrap).toShape.matrix v :=
    (BipartiteShape.matrix_isSymm _
      ((FramedShape.stem r τ.wrap).transposeIso
        (FramedShape.stem_boundarySymmetric r (FramedShape.wrap_boundarySymmetric τ))) v).eq
  change (FramedShape.stem r τ.wrap).wrap.toShape.matrix v = _
  rw [wrap_eq_compensated (FramedShape.stem r τ.wrap) v γ hs hcal,hsym]
  change offdiagLiftConstraint v (actualStemMatrix τ v r)-
    (γ/2) • (actualStemMatrix τ v r+actualStemMatrix τ v r)-_ = _
  module

/-- No horizontal-span assumption is imposed on an individual oriented source. -/
theorem singleSourceMPPrimitive_eq_collision_residual (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (N r : ℕ)
    (hm : τ.squares+N ≤ m) (hr : r < N) :
    singleSourceMPPrimitive τ v γ (r+1) =
      offdiagLiftConstraint v (singleSourceAlternatingSourcePrefix τ v r)-
        compensatedWrapCollision (FramedShape.stem r τ.wrap) v := by
  have hp := forcingPrimitive_eq_sequence_residual γ (offdiagLiftConstraint v)
    (actualStemMatrix τ v) (symmetrizedFramedSource τ v)
    (-compensatedWrapCollision τ v) (singleSourceMPForcing τ v γ) N
    (by simpa only [sub_eq_add_neg] using
      actualStem_zero_eq_symmetrized_source τ v γ (by omega) hcal)
    (fun j hj => actualStem_forcing_eq_symmetrized_source τ v γ hcal N j hm hj) r hr
  change singleSourceMPPrimitive τ v γ (r+1) = _ at hp
  rw [singleSourceStem_succ_eq_compensated τ v γ hcal N r hm hr] at hp
  change singleSourceMPPrimitive τ v γ (r+1) =
    _+offdiagLiftConstraint v (singleSourceAlternatingSourcePrefix τ v r) at hp
  rw [hp]
  module

/-- Every non-root term of the compensated wrap, with its finite coefficients. -/
noncomputable def singleSourceCompensatedWrapRemainder (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  rootPairCoefficient τ d • freshRowLift τ v+
    nonrootRepeatedSampleCollision τ v+
    boundaryPairRemainder τ.wrap v+otherFreshCoordinateCollision τ.wrap v-
    ((τ.wrap.squares : ℝ)/(d : ℝ)^2) •
      (τ.wrap.toShape.matrix v+(τ.wrap.toShape.matrix v).transpose)

/-- The root-pair remainder has coefficient one, without a root-pair count. -/
theorem compensatedWrapCollision_wrap_eq_rootPair_add_remainder (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    compensatedWrapCollision τ.wrap v =
      rootPairRemainder τ v+singleSourceCompensatedWrapRemainder τ v := by
  rw [compensatedWrapCollision,repeated_wrap_eq_root_add_nonroot,
    rootRepeatedSampleCollision_eq]
  unfold singleSourceCompensatedWrapRemainder
  abel

/-- The actual lifted prefix is kept under its complete original signed sum. -/
noncomputable def singleSourceLiftedPrefixRawResponse (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) : Mat d :=
  ∑ r ∈ Finset.range N, (-1 : ℝ)^(r+1) •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-(r+1)))
      (offdiagLiftConstraint v (singleSourceAlternatingSourcePrefix τ v r))

/-- All remaining compensated branches share the same literal response modes. -/
noncomputable def singleSourceCompensatedRemainderResponse (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  ∑ r ∈ Finset.range (L+1), (-1 : ℝ)^r •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L-r))
      (singleSourceCompensatedWrapRemainder (FramedShape.stem r τ.wrap) v)

private theorem neg_one_pow_add_two (r : ℕ) :
    (-1 : ℝ)^(r+1+1) = (-1 : ℝ)^r := by
  rw [pow_succ,pow_succ]
  ring

private theorem compensated_collision_response_split (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    (∑ r ∈ Finset.range (L+2), (-1 : ℝ)^(r+1) •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2-(r+1)))
        (compensatedWrapCollision (FramedShape.stem r τ.wrap) v)) =
      -aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+1))
          (compensatedWrapCollision τ.wrap v)+
        VerticalRootPairGramWick.FreeInterval.rawRootPairSourceResponse τ γ L v+
        singleSourceCompensatedRemainderResponse τ v γ L := by
  have htail :
      (∑ r ∈ Finset.range (L+1), (-1 : ℝ)^(r+1+1) •
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2-(r+1+1)))
          (compensatedWrapCollision (FramedShape.stem (r+1) τ.wrap) v)) =
        VerticalRootPairGramWick.FreeInterval.rawRootPairSourceResponse τ γ L v+
          singleSourceCompensatedRemainderResponse τ v γ L := by
    rw [VerticalRootPairGramWick.FreeInterval.rawRootPairSourceResponse_eq_sum_range]
    unfold singleSourceCompensatedRemainderResponse
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hi : L+2-(r+1+1) = L-r := by omega
    rw [hi,neg_one_pow_add_two]
    change (-1 : ℝ)^r •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L-r))
        (compensatedWrapCollision (FramedShape.stem r τ.wrap).wrap v) = _
    rw [compensatedWrapCollision_wrap_eq_rootPair_add_remainder,map_add,smul_add]
  rw [Finset.sum_range_succ',htail]
  simp only [zero_add,pow_one,neg_one_smul]
  change (_+_) + -aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+1))
    (compensatedWrapCollision τ.wrap v) = _
  abel

/-- The complete actual error at cap L+2 has a direct root-pair response at L.
The initial compensation, finite boundary and actual signed lifted prefix
remain explicit; this identity supplies no quantitative bound on them. -/
theorem singleSourceRawMPError_eq_rootPair_decomposition (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (L : ℕ)
    (hm : τ.squares+(L+2) ≤ m) :
    singleSourceRawMPError τ v γ (L+2) =
      -aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
          (compensatedWrapCollision τ v)+
        singleSourceLiftedPrefixRawResponse τ v γ (L+2)+
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+1))
          (compensatedWrapCollision τ.wrap v)-
        VerticalRootPairGramWick.FreeInterval.rawRootPairSourceResponse τ γ L v-
        singleSourceCompensatedRemainderResponse τ v γ L := by
  have hp0 : singleSourceMPPrimitive τ v γ 0 = -compensatedWrapCollision τ v := rfl
  have hsum :
      (∑ r ∈ Finset.range (L+2), (-1 : ℝ)^(r+1) •
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2-(r+1)))
          (singleSourceMPPrimitive τ v γ (r+1))) =
        singleSourceLiftedPrefixRawResponse τ v γ (L+2)-
          ∑ r ∈ Finset.range (L+2), (-1 : ℝ)^(r+1) •
            aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2-(r+1)))
              (compensatedWrapCollision (FramedShape.stem r τ.wrap) v) := by
    unfold singleSourceLiftedPrefixRawResponse
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [singleSourceMPPrimitive_eq_collision_residual τ v γ hcal (L+2) r hm
      (Finset.mem_range.mp hr),map_sub,smul_sub]
  rw [singleSourceRawMPError_eq_primitive_polynomial τ v γ hcal (L+2) hm,
    Finset.sum_range_succ',hsum]
  simp only [Nat.sub_zero,pow_zero,one_smul,hp0,map_neg]
  rw [compensated_collision_response_split]
  abel

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
