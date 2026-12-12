import roadmap.critical_schur_activated_radial
import roadmap.critical_schur_full_normal_calibrated

open Filter Matrix MeasureTheory Topology
open scoped Classical BigOperators ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion polynomialWitness OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied VerticalTailVariance FreshBoundaryCovariance
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.InitialInsertion
  RemainingScaffold.VerticalLong.SingleHitDefect VerticalRootPairWick.OriginalSourceOpening RadialGaussianStein
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The probability estimate tests every finite vertical depth simultaneously,
and the entire signed horizontal source, on a single Gaussian sample. -/
theorem all_radial_depths_tail {d m : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ) (hu : γ≤3/4)
    (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2) (hsize : ((m+1:ℕ):ℝ)≤(d:ℝ)^2)
    (K : ℕ) (f : DerivationTree→₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) {t : ℝ} (ht : 0< t) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    gaussianSample d (m+1) {v | ∃L : ℕ,t<∑s∈Finset.range L,∑i,
      (rootRadialCoordinates (sourceMap H (newestRootDepth s)) v i)^2} ≤ ENNReal.ofReal (26624/t) := by
  intro H
  let μ := gaussianSample d (m+1)
  let R (s : ℕ) (v : Fin (m+1)→ Fin d→ℝ) := ∑i : Fin (m+1),(rootRadialCoordinates (sourceMap H (newestRootDepth s)) v i)^2
  let G (L : ℕ) (v : Fin (m+1)→ Fin d→ℝ) := ∑s∈Finset.range L,R s v
  let E (L : ℕ) := {v | t< G L v}
  have hR (s : ℕ) : Integrable (R s) μ := by
    let Q := sourceMap H (newestRootDepth s)
    apply integrable_finsetSum
    intro i _
    have h := deleted_radial_quadratic_poly (d:=d) i (initialRootWeightedSource d Q)
    have he (v : Fin (m+1)→ Fin d→ℝ) :
        actualFreshCoefficient (initialRootWeightedSource d Q) v i =
          v i ⬝ᵥ (evaluateFramed (deleteRow i v) (initialRootWeightedSource d Q) *ᵥ v i) :=
      signedRootPairFresh_eq_deleted_quadratic _ v i
    simpa only [Q,rootRadialCoordinates,sqRadius_eq_dot,he] using (h.pow 2).integrable
  have h0 (s v) : 0≤ R s v := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hsum (L : ℕ): (∫v,G L v ∂μ)≤26624 := by
    rw [show (∫v,G L v ∂μ) = ∑s∈Finset.range L,∫v,R s v ∂μ from integral_finsetSum _ (fun s _=>hR s)]
    apply (Finset.sum_le_sum (s:=Finset.range L) (fun s _ => activated_radial_vector_second hd hg hcal hsize K f hf hm s)).trans
    rw [←Finset.mul_sum]
    have hG := Finset.sum_le_sum (s:=Finset.range L) (fun s _=>pow_le_pow_left₀ hg hu s)
    have h4 : (∑s∈Finset.range L,(3/4:ℝ)^s)≤4 := by
      have hs := geom_sum_Ico_le_of_lt_one (m:=0) (n:=L) (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)
      norm_num only [Nat.Ico_zero_eq_range,pow_zero] at hs
      exact hs.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hG.trans h4) (by norm_num : (0:ℝ)≤6656)).trans (by norm_num)
  have hmono : Monotone E := fun n l h v hv=> lt_of_lt_of_le hv
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun s _ _=>h0 s v))
  change μ {v | ∃L : ℕ, v∈E L} ≤ _
  rw [show {v | ∃L : ℕ,v∈E L}=⋃L,E L by ext; simp only [Set.mem_setOf_eq,Set.mem_iUnion],hmono.measure_iUnion]
  apply iSup_le
  intro L
  have hmark := (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (.of_forall fun v=>Finset.sum_nonneg (s:=Finset.range L) (fun s _=>h0 s v))
    (integrable_finsetSum _ fun s _=>hR s) t).trans (hsum L)
  refine (measure_mono (t:={v|t≤ G L v}) (fun v h=>(show t< G L v from h).le)).trans ?_
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr ((mul_comm _ t).le.trans hmark))

/-- The squared radial coordinates at all vertical depths are tight, uniformly
over the calibrated horizontal degree on both critical sample schedules. -/
theorem calibrated_radial_depths {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀L : ℕ, (∑s∈Finset.range L,∑i,
      (rootRadialCoordinates (sourceMap (source ε c S d) (newestRootDepth s)) v i)^2) ≤ (d:ℝ)^η) := by
  intro S
  let γ (d : ℕ) := aspect d (m d)
  let P := witness hε hu
  have ha : AdmissibleFamily 0 1 m γ := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  have ht := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 26624
  apply feedback_good_of_rate (r:=fun d=>ENNReal.ofReal (26624*(d:ℝ)^(-η))) (by simpa using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range,feedback_dimensions ha] with d hdata hg hdim
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim.2.2.ne'
  have hn' : m d=n+1 := hn
  let f := retainedWith ε c S d
  have hd := hdata.1
  have hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2≤γ d/2 := by rw [←hn'];dsimp only [γ,aspect];apply le_of_eq;ring
  have hsize : ((n+1:ℕ):ℝ)≤(d:ℝ)^2 := by rw [←hn'];exact_mod_cast hdim.2.1
  have hf : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hdata.2.2.1
  have hv : orderedMass (γ d) f≤1 := by
    have := hdata.2.2.2.2.1
    unfold retainedWith at this
    rwa [retained_leadingVariance_eq _ _ _ _ hdata.2.2.1] at this
  change gaussianSample d (m d) {v|¬∀L : ℕ, (∑s∈Finset.range L,∑i,
      (rootRadialCoordinates (sourceMap (source ε c S d) (newestRootDepth s)) v i)^2)≤(d:ℝ)^η}≤_
  rw [hn]
  simp only [not_forall,not_le]
  have hp : 0≤γ d := by linarith only [hg.1]
  have h := all_radial_depths_tail hd hp hg.2 hcal hsize (degree ε d) f hf hv (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) η)
  rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv]
  exact h

end EllipsoidFitting.Roadmap.VerticalPolynomial
