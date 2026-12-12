import roadmap.critical_schur_normal_occupied

open Polynomial MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  MPForcedRecurrence CompressedLiftGram HorizontalMPEvolution MPInverse MPInsertion.GaussianIBP RemainingScaffold.FreshQuadraticGate

/-- Propagate the actual initial normal-occupied collision through every MP step,
with the later normal forcing set to zero. -/
noncomputable def initialNormalResponse {d m : ℕ} (v : Fin m→ Fin d→ℝ) (γ : ℝ) (H : FramedCombination) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (normalInitial H v) (fun _ => 0)) N

theorem normalResponse_eq_initial_add_later {d m : ℕ} (v : Fin m→ Fin d→ℝ) (γ : ℝ) (H : FramedCombination) (N : ℕ) :
    normalOccupiedRawResponse H v γ N = initialNormalResponse v γ H N+
      rawPrimitiveConvolution v γ (forcingPrimitive 0 (normalForcing H v)) N := by
  let F := normalForcing H v
  have he (j : ℕ) : forcingPrimitive (normalInitial H v) F j =
      forcingPrimitive (normalInitial H v) (fun _=>0) j+forcingPrimitive 0 F j := by
    simpa only [add_zero,zero_add] using
      forcingPrimitive_add (normalInitial H v) (0:Mat d) (fun _=>0) F j
  simp only [normalOccupiedRawResponse,initialNormalResponse,rawPrimitiveConvolution,←show F=normalForcing H v from rfl,
    he,map_add,smul_add,Finset.sum_add_distrib]

/-- The initial sector gains the inverse square root of dimension under the native
deletion estimate, with only one factor of the MP propagation length in the radius. -/
theorem initial_normal_response_tail {d n : ℕ} (hd : 0< d) (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ) {γ u : ℝ} (hl : 1/4≤γ) (hu : γ≤3/4) (ht : 0< u)
    (hcost : ∀r : Fin (n+1), let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
      (∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) ≤4800000000*d/((n+1:ℕ):ℝ)) :
    gaussianSample d (n+1) {v | QFBound (offdiagGram v-(1+γ) • (1:Mat (n+1)))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
      ¬QFBound (initialNormalResponse v γ H N) (2*primitiveFrobConstant*((N:ℝ)+1)*u)} ≤
      ENNReal.ofReal (144000000000/((d:ℝ)*u^2)) := by
  let μ := gaussianSample d (n+1)
  let Z (v : Fin (n+1)→ Fin d→ℝ) := signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v
  have hZ (v) : 0≤ Z v := vector_energy_nonneg _
  have hM := normal_occupied_vector_second hd H hH hcost
  have hI : Integrable Z μ := by simpa only [pow_one] using integrable_signedNormalOccupied_energy_pow (d:=d) (m:=n+1) H 1
  have hC : 0≤ primitiveFrobConstant := by norm_num [primitiveFrobConstant]
  refine (measure_mono (t:={v | u^2≤ Z v}) (fun v h => ?_)).trans ?_
  · by_contra hbad
    have hsmall : Z v≤ u^2 := (lt_of_not_ge hbad).le
    let I := normalInitial H v
    let G := forcingPrimitive I (fun _ => (0:Mat d))
    have hI' : frobInner I I ≤ 4*Z v := by
      change frobInner (-offdiagLift v _) (-offdiagLift v _) ≤ _
      rw [frob_neg_self]
      exact offdiagLift_frob_le_of_mp_window v hl hu h.1 _
    have hG (j : ℕ) : frobInner (G j) (G j)=frobInner I I := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change frobInner (0-G j) (0-G j)=_
        rw [zero_sub,frob_neg_self,ih]
    have hP := rawPrimitiveConvolution_frob_le v hl hu h.1 G N
      (fun j _ => forcingPrimitive_offdiag I _ j (offdiag_normalInitial H v) (fun _ _=>map_zero _))
      (fun j _ => (hG j).le.trans hI')
    have hsym : (initialNormalResponse v γ H N).IsSymm := rawPrimitiveConvolution_isSymm v γ G N
      (fun j _ => forcingPrimitive_isSymm I _ j (offdiagLift_isSymm _ _).neg (fun _ _=>Matrix.isSymm_zero))
    apply h.2 (QFBound_of_frobInner_self_le hsym (by positivity) _)
    apply hP.trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤4))
      (by positivity : 0≤ primitiveFrobConstant^2*((N:ℝ)+1)^2)).trans_eq (by ring)
  · have h := (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (.of_forall hZ) hI (u^2)).trans hM
    rw [←ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [←div_div]
    exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by simpa only [mul_comm] using h)

end EllipsoidFitting.Roadmap.VerticalPolynomial
