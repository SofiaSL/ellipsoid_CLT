import roadmap.ellipsoid_clt_offset_smoothing

/-!
# Orthogonal splitting for rank-one offsets

Resample the Gaussian coordinates outside a fixed subspace. This retains
the discarded matrix measurements and makes the remainder measurements
independent of them.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j : ℕ} {P T : Mat d}

/-! ## Orthogonal splitting of Gaussian vectors -/

abbrev Point (d : ℕ) := Fin d → ℝ

def combine (P : Mat d) (p : Point d × Point d) :=
  P *ᵥ p.1 + (1 - P) *ᵥ p.2

private lemma adjoint (hP : Pᵀ = P) (x y : Point d) :
    y ⬝ᵥ (P *ᵥ x) = (P *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,hP]

private lemma proj_norm (hP : Pᵀ = P) (h2 : P * P = P) (t : V (Fin d)) :
    ‖(toLp 2 (P *ᵥ t.ofLp) : V (Fin d))‖^2 +
      ‖(toLp 2 ((1-P) *ᵥ t.ofLp) : V (Fin d))‖^2 = ‖t‖^2 := by
  have hQ : (1-P)ᵀ = 1-P := by rw [transpose_sub,transpose_one,hP]
  have hQ2 : (1-P)*(1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h2,sub_self,sub_zero]
  have hd (x : V (Fin d)) : ‖x‖^2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [hd,hd,hd]
  dsimp only
  rw [← adjoint hP,← adjoint hQ,mulVec_mulVec,mulVec_mulVec,h2,hQ2,
    ← dotProduct_add,← add_mulVec,add_sub_cancel,one_mulVec]

private lemma inner_point (v : Point d) (t : V (Fin d)) :
    ⟪(toLp 2 v : V (Fin d)),t⟫ = t.ofLp ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

private def character (t : V (Fin d)) (x : Point d) :=
  Complex.exp (⟪(toLp 2 x : V (Fin d)),t⟫ * Complex.I)

private lemma character_mean (t : V (Fin d)) :
    (∫ x, character t x ∂stdGaussianPi d) = charFun (stdGaussian (V (Fin d))) t := by
  rw [charFun_apply,← map_pi_eq_stdGaussian,integral_map
    (measurable_toLp 2 _).aemeasurable (by fun_prop)]
  rfl

private lemma combine_char (hP : Pᵀ = P) (p : Point d × Point d) (t : V (Fin d)) :
    character t (combine P p) =
      character (toLp 2 (P *ᵥ t.ofLp)) p.1 * character (toLp 2 ((1-P) *ᵥ t.ofLp)) p.2 := by
  have hQ : (1-P)ᵀ = 1-P := by rw [transpose_sub,transpose_one,hP]
  simp only [character,combine,inner_point,dotProduct_add,adjoint hP,adjoint hQ,
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem combine_preserving (hP : Pᵀ = P) (h2 : P * P = P) :
    MeasurePreserving (combine P) ((stdGaussianPi d).prod (stdGaussianPi d)) (stdGaussianPi d) := by
  have hm : Measurable (combine P) := by
    unfold combine mulVec dotProduct
    fun_prop
  refine ⟨hm,(charFun_eq_pi_iff (μ := fun _ : Fin d => gaussianReal 0 1)).mp fun t => ?_⟩
  rw [← charFun_pi,map_pi_eq_stdGaussian,Measure.map_map (measurable_toLp 2 _) hm]
  let u : V (Fin d) := toLp 2 (P *ᵥ t.ofLp)
  let v : V (Fin d) := toLp 2 ((1-P) *ᵥ t.ofLp)
  have he : charFun (((stdGaussianPi d).prod (stdGaussianPi d)).map
      (toLp 2 ∘ combine P)) t =
      (∫ x, character u x ∂stdGaussianPi d) * (∫ y, character v y ∂stdGaussianPi d) := by
    rw [charFun_apply,integral_map ((measurable_toLp 2 _).comp hm).aemeasurable
      (by fun_prop),← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun p => combine_char hP p t)
  rw [he,character_mean,character_mean,charFun_stdGaussian,charFun_stdGaussian,
    charFun_stdGaussian,← Complex.exp_add]
  congr 1
  have h : (‖u‖:ℂ)^2 + (‖v‖:ℂ)^2 = (‖t‖:ℂ)^2 := by
    exact_mod_cast (show ‖u‖^2 + ‖v‖^2 = ‖t‖^2 from proj_norm hP h2 t)
  rw [← h]
  ring

/-! ## Complementary measurements -/

theorem combine_first (hP : Pᵀ = P) (hT : T.IsHermitian) (hPT : P*T = T)
    (p : Point d × Point d) :
    frobInner (rankOneRow (combine P p)) T = frobInner (rankOneRow p.1) T := by
  have hQ : (1-P)ᵀ = 1-P := by rw [transpose_sub,transpose_one,hP]
  have ht : Tᵀ = T := by rw [← conjTranspose_eq_transpose_of_trivial,hT.eq]
  have hTP : T*P = T := by simpa only [transpose_mul,ht,hP] using congrArg transpose hPT
  have hv : T *ᵥ combine P p = T *ᵥ p.1 := by
    rw [combine,mulVec_add,mulVec_mulVec,mulVec_mulVec,mul_sub,mul_one,hTP,sub_self,
      zero_mulVec,add_zero]
  rw [rankOne_evaluation,rankOne_evaluation,hv,dotProduct_comm (combine P p),combine,
    dotProduct_add,adjoint hP,adjoint hQ,mulVec_mulVec,mulVec_mulVec,sub_mul,one_mul,hPT,
    sub_self,zero_mulVec,zero_dotProduct,add_zero,dotProduct_comm]

theorem combine_second (hP : Pᵀ = P) (hT : T.IsHermitian) (hPT : P*T = 0)
    (p : Point d × Point d) :
    frobInner (rankOneRow (combine P p)) T = frobInner (rankOneRow p.2) T := by
  have hQ : (1-P)ᵀ = 1-P := by rw [transpose_sub,transpose_one,hP]
  have hQT : (1-P)*T = T := by rw [sub_mul,one_mul,hPT,sub_zero]
  have he : combine P p = combine (1-P) p.swap := by
    rw [combine,combine,sub_sub_cancel,add_comm]
    rfl
  rw [he]
  exact combine_first hQ hT hQT p.swap

abbrev Cloud (d j : ℕ) := Fin j → Point d
abbrev cloudLaw (d j : ℕ) := iid (stdGaussianPi d) j

private def mix (P : Mat d) (p : Cloud d j × Cloud d j) (i : Fin j) :=
  combine P (p.1 i,p.2 i)

private theorem mix_preserving (j : ℕ) (hP : Pᵀ = P) (h2 : P * P = P) :
    MeasurePreserving (mix (j := j) P) ((cloudLaw d j).prod (cloudLaw d j)) (cloudLaw d j) := by
  have hp := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin j)
    (fun _ => stdGaussianPi d) (fun _ => stdGaussianPi d)).symm _
  exact (measurePreserving_pi (fun _ : Fin j => (stdGaussianPi d).prod (stdGaussianPi d))
    (fun _ => stdGaussianPi d) (f := fun _ => combine P) (fun _ => combine_preserving hP h2)).comp hp

def feature (x : Fin d → ℝ) : MatE d := ofMat (rankOneRow x)

theorem measurable_feature (d : ℕ) : Measurable (feature (d := d)) := by
  unfold feature ofMat rankOneRow
  fun_prop

theorem feature_inner (x : Point d) (B : MatE d) :
    ⟪feature x,B⟫ = frobInner (rankOneRow x) (toMat B) := by
  rw [feature,← ofMat_toMat B,inner_ofMat,toMat_ofMat,toMat_ofMat]

def trueLoss (T : Mat d) (v : Cloud d j) (B : MatE d) :=
  ∑ i, loss (frobInner (rankOneRow (v i)) (T + toMat B))

private theorem trueLoss_split (hP : Pᵀ = P) (hT : T.IsHermitian) (hPT : P*T = T)
    (p : Cloud d j × Cloud d j) {B : MatE d} (hB : (toMat B).IsHermitian)
    (hPB : P * toMat B = 0) :
    trueLoss T (mix P p) B = totalLoss (offsets T p.1) (feature ∘ p.2) B := by
  unfold trueLoss totalLoss offsets mix
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply,feature_inner,frobInner_add_right,
    combine_first hP hT hPT,combine_second hP hB hPB,add_comm]


/-! ## Conditioning -/

private theorem sections_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set (X × X)} (hm : MeasurableSet S)
    {E : Set X} {a b : ℝ} (hb : 0 ≤ b) (he : μ.real E ≤ a)
    (h : ∀ x ∉ E, μ.real (Prod.mk x ⁻¹' S) ≤ b) :
    (μ.prod μ).real S ≤ a+b := by
  let U := toMeasurable μ E
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  let f := S.indicator (1 : X × X → ℝ)
  have hi : Integrable f (μ.prod μ) := (integrable_const _).indicator hm
  let g := U.indicator (1 : X → ℝ)
  have hg : Integrable g μ := (integrable_const _).indicator hU
  have hu : (∫ x, g x ∂μ) ≤ a := by
    unfold g U
    rw [integral_indicator_one hU,Measure.real_def,measure_toMeasurable]
    exact he
  have hp (x : X) : (∫ y, f (x,y) ∂μ) ≤ g x + b := by
    have hx : (∫ y, f (x,y) ∂μ) = μ.real (Prod.mk x ⁻¹' S) :=
      integral_indicator_one (hm.preimage (measurable_const.prodMk measurable_id))
    rw [hx]
    by_cases hu : x ∈ U
    · rw [show g x = 1 from Set.indicator_of_mem hu _]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hb)
    rw [show g x = 0 from Set.indicator_of_notMem hu _,zero_add]
    exact h x (fun hx => hu (subset_toMeasurable μ E hx))
  rw [← integral_indicator_one hm,integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hg.add (integrable_const b)) hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hg (integrable_const b),integral_const,probReal_univ,one_smul]
  exact add_le_add_left hu _

def lowTrue (T : Mat d) (S : Set (MatE d)) (a : ℝ) : Set (Cloud d j) :=
  {v | ∃ B ∈ S, trueLoss T v B ≤ a}

private theorem measurable_lowTrue (T : Mat d) (S : Set (MatE d)) [Fintype S] (a : ℝ) :
    MeasurableSet (lowTrue (j := j) T S a) := by
  have he : lowTrue (j := j) T S a = ⋃ B : S, {v | trueLoss T v B ≤ a} := by
    ext v
    simp [lowTrue]
  rw [he]
  refine MeasurableSet.iUnion fun B => measurableSet_le ?_ measurable_const
  unfold trueLoss loss
  simp_rw [rankOne_evaluation]
  unfold dotProduct mulVec
  fun_prop


/-- Low empirical loss for the actual, unsplit rank-one sample, conditional
only on the independent Gaussian estimate and the weighted one-row comparison. -/
theorem fixed_frame_tail {β e η : ℝ} (hη : 0 ≤ η)
    (hP : Pᵀ = P) (h2 : P*P = P) (hT : T.IsHermitian) (ht : ‖ofMat T‖ ≤ 1)
    (hPT : P*T = T) {S : Set (MatE d)} [Fintype S] (hS : S.Nonempty)
    (hs : ∀ B ∈ S, (toMat B).IsHermitian ∧ P * toMat B = 0)
    (hj : 0 < j) (hβ : 0 < β) (he : e ≤ η^6/16)
    (ha : log (Fintype.card S) ≤ j * (η^6/16) * β)
    (hg : ∀ z : Fin j → ℝ, adequate z η ‖ofMat T‖ →
      η^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂iid (stdGaussian (MatE d)) j)
    (hc : OneRowComparison S β e (stdGaussianPi d) feature) :
    (cloudLaw d j).real (lowTrue T S (j*(η^6/16))) ≤
      exp (-(j:ℝ)*η^2) + exp (-(j:ℝ)*η^12/512) := by
  have hp := mix_preserving j hP h2
  have hm := measurable_lowTrue (j := j) T S (j*(η^6/16))
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  refine sections_bound (hm.preimage hp.measurable) (Real.exp_pos _).le
    (inadequate_tail j hη hT ht) fun x hx => ?_
  have hz : adequate (offsets T x) η ‖ofMat T‖ := not_not.mp hx
  refine (measureReal_mono ?_).trans (oneRow_loss_tail hS hβ (measurable_feature _)
    hc (offsets T x) hj (hg _ hz) he ha)
  rintro y ⟨B,hB,h⟩
  refine ⟨B,hB,?_⟩
  rw [trueLoss_split hP hT hPT (x,y) (hs B hB).1 (hs B hB).2] at h
  exact h

open private pilot_sizes separated large_log from roadmap.ellipsoid_clt_offset_pilot
open Filter

/-- On the pilot schedule a single weighted one-row inequality suffices
for a uniform bound over all members of each finite remainder family.
Paper: From three fixed levels to an unrestricted upper bound, (S2), fixed frame. -/
theorem pilot_fixed_frame {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      ∀ (P T : Mat d), Pᵀ = P → P*P = P → T.IsHermitian → ‖ofMat T‖ ≤ 1 → P*T = T →
      ∀ (S : Set (MatE d)) [Fintype S], S.Nonempty →
      (∀ B ∈ S, atypical (ofMat T) B ∧ P * toMat B = 0) →
      ∀ β e : ℝ, 0 < β → e ≤ η d^6/16 →
      log (Fintype.card S) ≤ j * (η d^6/16) * β →
      OneRowComparison S β e (stdGaussianPi d) feature →
      (pilotLawMeasure d j).real (lowTrue T S (j*(η d^6/16))) ≤
        exp (-(j:ℝ)*η d^2) + exp (-(j:ℝ)*η d^12/512) := by
  filter_upwards [pilot_gaussian hm,pilot_sizes hm,large_log 8388608] with d hg hj hL
  have hpos := (separated hL).1
  dsimp only at hg ⊢
  generalize pilotCount d (m d) = j at hg hj ⊢
  generalize η d = x at hg hj hpos ⊢
  generalize ζ d = y at hg
  intro P T hP h2 hT ht hPT S _ hS hs β e hβ he ha hc
  exact fixed_frame_tail hpos hP h2 hT ht hPT hS
    (fun B hB => ⟨(hs B hB).1.1.isHermitian,(hs B hB).2⟩) hj.1 hβ he ha
    (fun z hz => (hg (ofMat T) z hz S hS (fun B hB => (hs B hB).1)).2) hc

end EllipsoidFitting.CriticalCLT.Offset
