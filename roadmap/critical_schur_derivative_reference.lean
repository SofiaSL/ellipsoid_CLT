import roadmap.critical_schur_initial_derivative

open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  CompressedLiftGram HorizontalMPEvolution MPForcedRecurrence MPInverse

/-- Probability control of a second physical scalar sector of the complete projected
collision convolution. Both the reference matrix and the forcing use the full sample. -/
theorem initial_derivative_reference_tail {d n : ℕ} (hd : 0< d) {γ : ℝ} (hl : 1/4≤γ) (hu : γ≤3/4)
    (K : ℕ) (f : DerivationTree→₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (N : ℕ) {t : ℝ} (ht : 0< t) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let D (s : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow s v) H
    (∀ s,(∫v,frobInner (D s v) (D s v) ∂gaussianSample d (n+1)) ≤4800000000*d/((n+1:ℕ):ℝ)) →
    gaussianSample d (n+1) {v | let Y := projPerp v (1:Mat d)
      QFBound (offdiagGram v-(1+γ) • (1:Mat (n+1))) (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
      frobInner Y Y≤4096 ∧ 128*primitiveFrobConstant*((N:ℝ)+1)*t <
       |frobInner Y (sourceDerivativeInitialRawResponse H v γ N)|} ≤ ENNReal.ofReal (2707200000000/t^2) := by
  intro H D hcost
  let E (v : Fin (n+1)→ Fin d→ℝ) := sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients K) (12*K+2) f hf
  have hI : Integrable E (gaussianSample d (n+1)) := by
    change Integrable (fun v : Fin (n+1)→ Fin d→ℝ => ∑i,sourceDerivativeInitialCoordinates H v i*sourceDerivativeInitialCoordinates H v i) _
    exact integrable_finsetSum _ fun i _ => ((sourceDerivativeInitialCoordinates_isPolyFn H hH i).mul
      (sourceDerivativeInitialCoordinates_isPolyFn H hH i)).integrable
  have hM := initial_derivative_vector_second hd K f hf hcost
  have hpos : 0≤ primitiveFrobConstant := by norm_num [primitiveFrobConstant]
  refine (measure_mono (t:={v | t^2≤ E v}) (fun v h => ?_)).trans ?_
  · by_contra hbad
    have hs : E v≤ t^2 := (lt_of_not_ge hbad).le
    let Y := projPerp v (1:Mat d)
    let I := sourceDerivativeInitial H v
    let P := forcingPrimitive I (fun _ => (0:Mat d))
    let Z := sourceDerivativeInitialRawResponse H v γ N
    have hOff : offdiagProjection d I=I := by
      dsimp only [I]
      rw [sourceDerivativeInitial_eq_offdiagLift]
      apply offdiagProjection_eq_self_of_diag_zero
      intro i
      simp only [offdiagLift_apply,SeedAlgebra.seedOffDiag,ite_true]
    have hI' : frobInner I I ≤ 4*E v := by
      dsimp only [I,E]
      rw [sourceDerivativeInitial_eq_offdiagLift]
      exact offdiagLift_frob_le_of_mp_window v hl hu h.1 _
    have hP (j : ℕ) : frobInner (P j) (P j)=frobInner I I := by
      induction j with
      | zero => rfl
      | succ j ih => change frobInner (0-P j) (0-P j)=_; rw [zero_sub,frob_neg_self,ih]
    have hbound : frobInner Z Z ≤ primitiveFrobConstant^2*((N:ℝ)+1)^2*(4*E v) :=
      rawPrimitiveConvolution_frob_le v hl hu h.1 P N
        (fun j _ => forcingPrimitive_offdiag I _ j hOff (fun _ _=>map_zero _))
        (fun j _ => (hP j).le.trans hI')
    apply (not_lt_of_ge _ h.2.2)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    apply (frobInner_sq_le_self_mul_self Y Z).trans
    apply (mul_le_mul h.2.1 hbound (frobInner_self_nonneg _) (by norm_num : (0:ℝ)≤4096)).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤4))
      (by positivity : 0≤ primitiveFrobConstant^2*((N:ℝ)+1)^2)) (by norm_num : (0:ℝ)≤4096)).trans_eq (by ring)
  · have h := (mul_meas_ge_le_integral_of_nonneg (μ:=gaussianSample d (n+1)) (.of_forall
      (fun v => show 0≤ E v from vector_energy_nonneg _)) hI (t^2)).trans hM
    rw [←ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos ht)).mpr (by simpa only [mul_comm] using h))

end EllipsoidFitting.Roadmap.VerticalPolynomial
