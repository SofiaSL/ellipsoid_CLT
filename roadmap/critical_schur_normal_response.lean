import roadmap.critical_schur_normal_occupied
import roadmap.critical_schur_stem_deletion
import graph.polynomial.vertical.recurrent_normal

open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.FreshQuadraticGate
  GaussianPolynomialEnergy VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  CompressedLiftGram HorizontalSpaceSupport MPInsertion.GaussianIBP HorizontalMPEvolution VerticalTailVariance

theorem normal_occupied_vector_cost {d n : ℕ} (hd : 0< d) (B : ℝ) (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows)
    (hcost : ∀r : Fin (n+1), let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
      (∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) ≤ B*d/((n+1:ℕ):ℝ)) :
    (∫v, signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v ∂gaussianSample d (n+1)) ≤ 30*B/(d:ℝ) := by
  let w (r : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := signedNormalOccupiedSampleWeight H v r
  have hi (r : Fin (n+1)) : Integrable (fun v => (w r v)^2) (gaussianSample d (n+1)) := by
    have hp : IsPolyFn (w r) := ⟨signedNormalOccupiedPolynomial H r, fun v => by
      simp only [w,signedNormalOccupiedPolynomial,signedNormalOccupiedSampleWeight,normalOccupiedSampleWeight,map_sum,
        MvPolynomial.smul_eval]⟩
    exact (hp.pow 2).integrable
  change (∫v, ∑r,w r v*w r v ∂gaussianSample d (n+1)) ≤ _
  simp only [←sq]
  rw [integral_finsetSum _ (fun r _ => hi r)]
  have z := Finset.sum_le_sum (s:=Finset.univ) fun r _ =>
    (normal_occupied_weight_deletion_second r H hH).trans (mul_le_mul_of_nonneg_left (hcost r) (by positivity : 0≤30*((d:ℝ)⁻¹)^2))
  apply z.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hdp : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  exact le_of_eq (by field_simp)


/-- A finite-dimensional exceptional-probability bound for the complete signed
normal-occupied impulse response, from the initial forcing through every stem. -/
theorem full_normal_response_frob_tail {d m : ℕ} (hd : 0< d) {γ : ℝ} (hl : 1/4≤γ) (hu : γ≤3/4)
    (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2) (K : ℕ) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f≤1) (N : ℕ) {r : ℝ} (hr : 0< r) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let D (s : Fin (m+1)) (v : Fin (m+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow s v) H
    (∀ s, (∫v,frobInner (D s v) (D s v) ∂gaussianSample d (m+1)) ≤4800000000*d/((m+1:ℕ):ℝ)) →
    FiniteForcing.costMoment γ f ≤ 300000000 →
    gaussianSample d (m+1) {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat (m+1)))
       (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ r^2 < frobInner (normalOccupiedRawResponse H v γ N) (normalOccupiedRawResponse H v γ N)} ≤
      ENNReal.ofReal (4*primitiveFrobConstant^2*((N:ℝ)+1)^5*
        (480*((N:ℝ)+1+300000000)/(d:ℝ))/r^2) := by
  intro H D hD hM
  let A := 480*((N:ℝ)+1+300000000)/(d:ℝ)
  let B := 4*primitiveFrobConstant^2*((N:ℝ)+1)^4
  let E (j : Fin (N+1)) (v : Fin (m+1)→ Fin d→ℝ) := normalComponent H v N j ⬝ᵥ normalComponent H v N j
  let F (v : Fin (m+1)→ Fin d→ℝ) := ∑j,E j v
  have hi (j : Fin (N+1)) : Integrable (E j) (gaussianSample d (m+1)) := by
    simpa only [E,pow_one] using normalComponent_energy_pow_integrable (m:=m+1) H N j 1
  have hF : Integrable F (gaussianSample d (m+1)) := integrable_finsetSum _ fun j _ => hi j
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients K) (12*K+2) f hf)
  have hcomp (j : Fin (N+1)) : (∫v,E j v ∂gaussianSample d (m+1)) ≤ A := by
    by_cases hj : j.val=0
    · simp only [E,normalComponent,hj,ite_true]
      apply (normal_occupied_vector_second hd H (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hH τ hτ)) hD).trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      have h0 := Nat.cast_nonneg N (α:=ℝ)
      linarith
    · let n := j.val-1
      let Z := sourceMap H (some n)
      let L := 16*((N:ℝ)+1+300000000)
      have hn : n≤ N := by dsimp only [n];omega
      have hdel (s : Fin (m+1)) :
          let Y (v : Fin (m+1)→ Fin d→ℝ) := evaluateFramed v Z-evaluateFramed (deleteRow s v) Z
          (∫v,frobInner (Y v) (Y v) ∂gaussianSample d (m+1)) ≤ L*d/((m+1:ℕ):ℝ) := by
        intro Y
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm]
        apply (activated_stem_deletion hd s (by linarith only [hl]) hcal K f hf hv n).trans
        rw [mul_comm L]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
        have hM0 : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun t _ => by
          exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hl]) _) (sq_nonneg _)) (sq_nonneg _)
        have hpow := pow_le_one₀ (by linarith only [hl] : 0≤γ) (by linarith only [hu] : γ≤1) (n:=n+1)
        have hnorm := mul_le_of_le_one_left (by positivity : 0≤16*((n+1:ℝ)+FiniteForcing.costMoment γ f)) hpow
        change γ^(n+1)*16*((n+1:ℝ)+FiniteForcing.costMoment γ f) ≤ 16*((N:ℝ)+1+300000000)
        rw [mul_assoc]
        exact hnorm.trans (by linarith only [hM,show (n:ℝ)≤ N by exact_mod_cast hn])
      have h := normal_occupied_vector_cost hd L Z (sourceMap_degreeFourRows H hH (some n)) hdel
      simp only [E,normalComponent,hj,ite_false]
      change (∫v,normalSourceLinear v (some n) H ⬝ᵥ normalSourceLinear v (some n) H ∂gaussianSample d (m+1))≤ A
      simp only [normalSourceLinear_map]
      exact h.trans_eq (by dsimp only [A,L];ring)
  have hMean : (∫v,F v ∂gaussianSample d (m+1))≤((N:ℝ)+1)*A := by
    rw [show F=(fun v => ∑j,E j v) from rfl,integral_finsetSum _ (fun j _=>hi j)]
    exact (Finset.sum_le_sum fun j _=>hcomp j).trans_eq (by simp)
  have hB : 0≤ B := by dsimp only [B];positivity
  apply (((hF.const_mul B).div_const (r^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg hB (Finset.sum_nonneg fun _ _=>vector_energy_nonneg _)) (sq_nonneg r))
    (fun v h => ?_)).trans
  · rw [integral_div,integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean hB) (sq_nonneg r)).trans_eq
    dsimp only [A,B]; ring
  · have hresp := normalOccupiedRawResponse_frob_le_component_sum H v hl hu h.1 N
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    apply le_trans _ hresp
    exact h.2.le

theorem full_normal_response_tail {d m : ℕ} (hd : 0< d) {γ : ℝ} (hl : 1/4≤γ) (hu : γ≤3/4)
    (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2) (K : ℕ) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f≤1) (N : ℕ) {r : ℝ} (hr : 0< r) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let D (s : Fin (m+1)) (v : Fin (m+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow s v) H
    (∀ s, (∫v,frobInner (D s v) (D s v) ∂gaussianSample d (m+1)) ≤4800000000*d/((m+1:ℕ):ℝ)) →
    FiniteForcing.costMoment γ f ≤ 300000000 →
    gaussianSample d (m+1) {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat (m+1)))
       (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ ¬QFBound (normalOccupiedRawResponse H v γ N) r} ≤
      ENNReal.ofReal (4*primitiveFrobConstant^2*((N:ℝ)+1)^5*
        (480*((N:ℝ)+1+300000000)/(d:ℝ))/r^2) := by
  intro H D hD hcost
  refine (measure_mono (fun v hv => ⟨hv.1,lt_of_not_ge fun hF => hv.2
    (QFBound_of_frobInner_self_le (normalOccupiedRawResponse_isSymm H v γ N) hr.le hF)⟩) : _ ≤
      gaussianSample d (m+1) {v | QFBound (offdiagGram v-(1+γ) • (1:Mat (m+1)))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ r^2< frobInner (normalOccupiedRawResponse H v γ N)
          (normalOccupiedRawResponse H v γ N)}).trans ?_
  exact full_normal_response_frob_tail hd hl hu hcal K f hf hv N hr hD hcost

end EllipsoidFitting.Roadmap.VerticalPolynomial
