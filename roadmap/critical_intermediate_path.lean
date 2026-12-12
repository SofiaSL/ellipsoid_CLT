import roadmap.critical_intermediate_vertical
import roadmap.critical_vertical_unit_path

/-! # The scalar test with a common one-third-logarithmic cutoff

On both calibrated Gaussian samples the reference pairing at power 2/5
can be tested with unit terminal weights. Both the inverse polynomial and
the native vertical stems stop at the ceiling of (log d)/3. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse VerticalRawEvaluation VerticalTailVariance
  AngularProjection VerticalLongFiniteCoefficients
open private abs_pair_le from roadmap.critical_vertical_scalar_polynomial
open private frobInner_sub_left from graph.gram_positive_rank_one_decomposition

/-- A signed scalar formed from a short Gram inverse polynomial and a short native stem sum. -/
noncomputable def thirdLogScalar {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : ℝ :=
  frobInner ((d:ℝ)⁻¹ • unitPathAt v γ ⌈Real.log (d:ℝ)/3⌉₊) (thirdLogReceiver v γ H)

private theorem third_log_unit_path_error {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let E := (d:ℝ)⁻¹ • (centeredPath v γ (mpLongInverseCap 1280 d 0) -
        unitPathAt v γ ⌈Real.log (d:ℝ)/3⌉₊)
      frobInner E E ≤ (1000*(d:ℝ)^(-(6001/60000:ℝ)))^2) := by
  apply unit_path_error_at_cap hε hu fam (by norm_num) (by norm_num)
  filter_upwards [calibrated_fractional_log_inverse_error hε hu (θ := 1/3) (a := 6001/60000)
    (by norm_num) (by norm_num) (by norm_num) fam] with d h γ v hv
  rw [show Real.log (d:ℝ)/3 = 1/3*Real.log (d:ℝ) by ring]
  exact h v hv

/-- Replacing both long factors in the native pairing costs O(d^(2/5)).
The inverse radius d^(-6001/60000) beats the tenth-power saving required
against a receiver of Frobenius size just above the square-root scale. -/
theorem third_log_scalar_error_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      |nativePathScalar v γ H - thirdLogScalar v γ H| ≤ 102000*(d:ℝ)^(2/5:ℝ)) := by
  let a : ℝ := 6001/60000
  let b : ℝ := 30001/60000
  let T := fun d : ℕ => ⌈Real.log (d:ℝ)/3⌉₊
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  have hpath := third_log_unit_path_error hε hu fam
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((((normalized_path_frob_good ha).and hpath).and
    (native_receiver_frob_good_all_slacks hε hu (by norm_num [b] : 1/2 < b) fam)).and
    (third_log_stem_frob_good hε hu fam N)).mono
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hlog,ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hl hg hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let Z := nativeReceiver v γ H
  let R := thirdLogReceiver v γ H
  let P := ((d:ℝ)⁻¹) • centeredPath v γ (mpLongInverseCap 1280 d 0)
  let U := ((d:ℝ)⁻¹) • unitPathAt v γ (T d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hZR : frobInner (Z-R) (Z-R) ≤ ((d:ℝ)^(2/5:ℝ))^2 := by
    rw [show Z-R = _ from nativeReceiver_sub_thirdLogReceiver v (by dsimp [γ]; linarith [hg.2] : γ ≠ 1) H hl]
    exact h.2
  have hsmall : frobInner (Z-R) (Z-R) ≤ ((d:ℝ)^b)^2 :=
    hZR.trans (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num [b])) 2)
  have hZ : frobInner Z Z ≤ ((d:ℝ)^b)^2 := h.1.2
  have hR : frobInner R R ≤ (2*(d:ℝ)^b)^2 := by
    have he : R = Z+(-1:ℝ) • (Z-R) := by rw [neg_one_smul]; abel
    calc _ = frobInner (Z+(-1:ℝ) • (Z-R)) (Z+(-1:ℝ) • (Z-R)) := congrArg₂ frobInner he he
         _ ≤ _ := frob_two_add_le _ _
         _ ≤ _ := by rw [frob_smul_self]; nlinarith only [hZ,hsmall]
  have hPU : frobInner (P-U) (P-U) ≤ (1000*(d:ℝ)^(-a))^2 := by
    dsimp only [P,U]
    rw [←smul_sub]
    exact h.1.1.2
  have h₁ : |frobInner P (Z-R)| ≤ 100000*((d:ℝ)^(2/5:ℝ)) :=
    abs_pair_le (by norm_num) (by positivity) h.1.1.1 hZR
  have h₂ := abs_pair_le (by positivity : 0 ≤ 1000*(d:ℝ)^(-a))
    (by positivity : 0 ≤ 2*(d:ℝ)^b) hPU hR
  have he : (1000*(d:ℝ)^(-a))*(2*(d:ℝ)^b) = 2000*(d:ℝ)^(2/5:ℝ) := by
    rw [mul_mul_mul_comm,← Real.rpow_add hd0]
    norm_num [a,b]
  rw [he] at h₂
  change |frobInner P Z - frobInner U R| ≤ _
  rw [show frobInner P Z - frobInner U R = frobInner P (Z-R) + frobInner (P-U) R by
    rw [frobInner_sub_right,frobInner_sub_left]; ring]
  exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Scalar condition at the common cutoff on the actual sample. -/
def ThirdLogScalarPower (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    |thirdLogScalar v (aspect d (m d)) (source ε c S d)| ≤ M*(d:ℝ)^(2/5:ℝ))

/-- Every factor of the shortened score is a polynomial in the Gaussian coordinates. -/
theorem thirdLogScalar_poly {d m : ℕ} (hd : 0 < d) (γ : ℝ) (H : FramedCombination) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => thirdLogScalar v γ H) := by
  simp only [thirdLogScalar,thirdLogReceiver,verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,
    frobInner_eq_sum,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply IsPolyFn.sum
  intro i _
  apply IsPolyFn.sum
  intro j _
  apply ((unitPathAt_poly hd γ _ i j).smul _).mul
  apply IsPolyFn.add _ ((evaluateFramed_isPolyFn H i j).smul _)
  exact IsPolyFn.sum _ fun l _ => IsPolyFn.sum _ fun τ _ =>
    (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j).smul _).smul _

/-- A second-moment saving of any size relative to d^(4/5) suffices for the shortened score. -/
def ThirdLogSecondMoment (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  Tendsto (fun d => (∫ v : Fin (m d) → Fin d → ℝ,
    (thirdLogScalar v (aspect d (m d)) (source ε c S d))^2 ∂gaussianSample d (m d)) /
    (d:ℝ)^(4/5:ℝ)) atTop (𝓝 0)

theorem third_log_scalar_power_of_second_moment {ε : ℝ}
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {S : ℕ → ℕ} (hm : ThirdLogSecondMoment ε m c S) :
    ThirdLogScalarPower ε m c S := by
  refine ⟨1,zero_le_one,?_⟩
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  let γ := aspect d (m d)
  let H := source ε c S d
  let X := fun v : Fin (m d) → Fin d → ℝ => thirdLogScalar v γ H
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hi : Integrable (fun v => |X v|^2) (gaussianSample d (m d)) := by
    simpa only [sq_abs] using ((thirdLogScalar_poly (m := m d) hd γ H).pow 2).integrable
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    (fun v => |X v|) (fun _ => abs_nonneg _) 2 hi ((d:ℝ)^(2/5:ℝ)) _ (by positivity) le_rfl
  simpa only [one_mul,not_le,sq_abs,←Real.rpow_mul_natCast hd0.le,
    show (2/5:ℝ)*((2:ℕ):ℝ) = 4/5 by norm_num] using hp

theorem reference_pairing_of_third_log_scalar {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hp : ThirdLogScalarPower ε m c (witness hε hu).size) :
    ReferencePairingPower (2/5) ε m c (witness hε hu).size := by
  obtain ⟨M,hM,hp⟩ := hp
  apply reference_pairing_of_native_path_all_slacks hε hu (by norm_num) fam
  refine ⟨102000+M,by positivity,((third_log_scalar_error_good hε hu fam).and hp).mono ?_⟩
  filter_upwards with d v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  have he : |nativePathScalar v γ H - thirdLogScalar v γ H| ≤ _ := h.1
  have hs : |thirdLogScalar v γ H| ≤ _ := h.2
  change |nativePathScalar v γ H| ≤ _
  calc _ = |(nativePathScalar v γ H-thirdLogScalar v γ H)+thirdLogScalar v γ H| := by rw [sub_add_cancel]
       _ ≤ _ := abs_add_le ..
       _ ≤ _ := (add_le_add he hs).trans_eq (by ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
