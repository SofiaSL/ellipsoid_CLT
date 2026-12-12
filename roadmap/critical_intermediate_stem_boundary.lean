import roadmap.critical_intermediate_vertical
import proof.polynomial.vertical.vector_transport

/-! At the one-third-logarithmic cutoff and its successor the two individual
measured stem matrices have Frobenius norm at most d^(2/5) with probability
tending to one on both calibrated samples. This supplies the boundary values
for summation of the inverse Jacobi recurrence. -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalTailVariance
  VerticalLongFiniteCoefficients VerticalRawEvaluation

open private calibrated_aspect_close from roadmap.critical_vertical_unit_path
open private stem_power_bound from roadmap.critical_intermediate_transverse

private theorem measured_stem_second_moment {d m D K : ℕ} (hd : 0 < d) {γ : ℝ} (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (hc : ∑ j : Fin (D+1), (activationCoefficients K j.val)^2 ≤ 4) (l : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    let Z := fun v : Fin m → Fin d → ℝ => measuredHorizontalStem H v (l+1)
    (∫ v, frobInner (Z v) (Z v) ∂gaussianSample d m) ≤ (d:ℝ)*(γ^(l+1)*4) := by
  intro H Z
  let b := nonconstantCoefficients (activationCoefficients K)
  let g := pathLevel b D f l
  have hb : b 1 = 0 := by simp [b]
  have he (v : Fin m → Fin d → ℝ) : evaluate v g = (-1:ℝ)^l • Z v := by
    rw [show evaluate v g = verticalLevel v l H from ?_,verticalLevel_eq_signed_horizontalStem]
    · simp only [Z,measuredHorizontalStem_succ]
    · simp only [g,b,evaluate_pathLevel v _ hb,nonconstantCoefficients_zero,zero_smul,zero_add,nonconstant_horizontal,H]
  have hsq : ((-1:ℝ)^l)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have htr (v : Fin m → Fin d → ℝ) : frobInner (Z v) (Z v) = (evaluate v g ^ 2).trace := calc
    _ = frobInner ((-1:ℝ)^l • Z v) ((-1:ℝ)^l • Z v) := by rw [frob_smul_self,hsq,one_mul]
    _ = frobInner (evaluate v g) (evaluate v g) := congrArg₂ frobInner (he v).symm (he v).symm
    _ = _ := by simp only [frobInner,(evaluate_isSymm g v).eq,pow_two]
  simp_rw [htr]
  apply (evaluate_second_trace_moment_le g d m hd hcal).trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d))
  exact ((leadingVariance_le _ (pathLevel_support_proper b hb D f hf l) hg).trans
    (pathLevel_mass_le γ hg b D f hm l)).trans
      (mul_le_mul_of_nonneg_left ((nonconstant_square_sum_le _ _).trans hc) (pow_nonneg hg _))

/-- The same second moment estimate holds at any deterministic position beyond
the one-third logarithm, with no loss from the sign of the wrapped stem. -/
theorem intermediate_boundary_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≥ ⌈Real.log (d:ℝ)/3⌉₊,
      let H := source ε c (witness hε hu).size d
      let Y := fun v : Fin (m d) → Fin d → ℝ => measuredHorizontalStem H v j
      (∫ v, frobInner (Y v) (Y v) ∂gaussianSample d (m d)) ≤ 4*(d:ℝ)^(7/9:ℝ) := by
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,calibrated_aspect_close hε hu fam,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const (by norm_num : (1:ℝ)<4),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with d ⟨hd,_,_,hf,_,hm,_⟩ hγ hcoef hlog j hj
  have hdim : 0 < (d:ℝ) := by exact_mod_cast hd
  change 1 ≤ Real.log (d:ℝ) at hlog
  let T := ⌈Real.log (d:ℝ)/3⌉₊
  have hp : 0 < T := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((hp.trans_le hj).ne')
  let K := degree ε d
  have hc : ∑ j : Fin (12*K+2+1), activationCoefficients K j.val^2 ≤ 4 := by
    rw [←show (∑ j : Fin (12*K+2+1), primalActivationCoefficients K j.val^2) =
      (∑ j : Fin (12*K+2+1), activationCoefficients K j.val^2) by
        simp only [primalActivationCoefficients,neg_sq],primalActivationCoefficients_mass]
    exact hcoef
  have hg : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  apply (measured_stem_second_moment hd hg (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2
    from le_of_eq (by unfold aspect; ring)) _ hf hm hc l).trans
  have hq : (71/100:ℝ)^T ≤ (d:ℝ)^(-1/9:ℝ) := by
    have h := stem_power_bound hd (1/3)
    norm_num [T,div_eq_inv_mul] at h ⊢
    exact h
  have hdec : aspect d (m d)^(l+1) ≤ (d:ℝ)^(-2/9:ℝ) := calc
    _ ≤ ((71/100:ℝ)^2)^(l+1) := pow_le_pow_left₀ hg (by linarith only [hγ]) _
    _ = ((71/100:ℝ)^(l+1))^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ ((d:ℝ)^(-1/9:ℝ))^2 := pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans hq) _
    _ = _ := by rw [←Real.rpow_mul_natCast hdim.le]; norm_num
  calc (d:ℝ)*(aspect d (m d)^(l+1)*4) ≤ (d:ℝ)*((d:ℝ)^(-2/9:ℝ)*4) := by gcongr
       _ = _ := by nth_rw 1 [←Real.rpow_one (d:ℝ)]; rw [←mul_assoc,←Real.rpow_add hdim]; norm_num; ring

private theorem measured_boundary_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (j : ℕ → ℕ) (hj : ∀ d : ℕ, ⌈Real.log (d:ℝ)/3⌉₊ ≤ j d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let X := measuredHorizontalStem (source ε c (witness hε hu).size d) v (j d)
      frobInner X X ≤ (d:ℝ)^(4/5:ℝ)) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/45)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4:ℝ)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [intermediate_boundary_energy hε hu fam,eventually_gt_atTop (0:ℕ)] with d h hd
  let H := source ε c (witness hε hu).size d
  let Z := fun v : Fin (m d) → Fin d → ℝ => measuredHorizontalStem H v (j d)
  let E := fun v => frobInner (Z v) (Z v)
  have hi : Integrable E (gaussianSample d (m d)) := by
    apply IsPolyFn.integrable
    simp only [E,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun k _ => (evaluateFramed_isPolyFn _ i k).mul (evaluateFramed_isPolyFn _ i k)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    E (fun _ => frobInner_self_nonneg _) 1 (by simpa using hi) ((d:ℝ)^(4/5:ℝ)) _
    (by positivity) (by simpa only [E,Z,pow_one] using h (j d) (hj d))
  simp only [not_le]
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one,mul_div_assoc,←Real.rpow_sub hd0]
  norm_num

/-- Both successive boundary matrices fit the scalar budget concurrently. -/
theorem intermediate_stem_boundary_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌈Real.log (d:ℝ)/3⌉₊
      let H := source ε c (witness hε hu).size d
      let X := measuredHorizontalStem H v T
      let Y := measuredHorizontalStem H v (T+1)
      frobInner X X ≤ (d:ℝ)^(4/5:ℝ) ∧ frobInner Y Y ≤ (d:ℝ)^(4/5:ℝ)) :=
  (measured_boundary_good hε hu fam _ (fun _ => le_rfl)).and
    (measured_boundary_good hε hu fam _ (fun _ => Nat.le_succ _))

end EllipsoidFitting.Roadmap.VerticalPolynomial
