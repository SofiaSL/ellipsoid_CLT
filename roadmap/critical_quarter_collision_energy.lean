import roadmap.critical_escape_uncentered_edge
import roadmap.critical_window_tasks

/-! # Collision energies on the calibrated Gram horizon

The fourth trace of each cost-localized collision controls its squared Frobenius
norm, with a square root of the dimension loss. The cost truncation errors use
one common event for every location in the horizontal Gram test. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalTasks CriticalGram Quantitative.polynomialWitness
open private initial_volume_of_cutoff from roadmap.critical_escape_uncentered_edge
open private suffix_fourth_le_bounded_add_volume from roadmap.critical_escape_localized_tail
open private suffix_low_le_volume_strata from roadmap.critical_escape_anchored_edge
open private young_pair from roadmap.critical_horizontal_pair
open private energy_integrable energy_three backtrack_budget from roadmap.critical_window_tasks

/-- The first positive location needs no cost localization. -/
noncomputable def gramLocalizedCollision {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if s = 1 then randomCollisionPart f 1 v else suffixCostCollision ε f (s-2) v

private theorem gramLocalizedCollision_poly {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => gramLocalizedCollision ε f s v i j) := by
  by_cases h : s = 1
  · simpa only [gramLocalizedCollision,h,ite_true] using random_poly (d:=d) (m:=m) f Nat.one_pos i j
  · simpa only [gramLocalizedCollision,h,ite_false] using suffixCostCollision_isPolyFn ε f (s-2) i j

/-- Uniform fourth moment on both calibrated families, including the first location. -/
theorem calibrated_localized_gram_fourth {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < p) (hp : p < 1/11) :
    ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s < levels ε d →
      (∫ v : Fin (m d) → Fin d → ℝ, let A := gramLocalizedCollision ε (retainedWith ε c (witness hε hu).size d) s v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d)) ≤ 6*(d:ℝ)^(-4*p) := by
  let S := (witness hε hu).size
  let f := retainedWith ε c S
  have hstr : ∀ᶠ d : ℕ in atTop, ∀ z ∈ Finset.Icc 2 6, ∀ n,
      volumeStratumFourth z d (m d) n (suffixVolumeCap ε d (S d)) (f d) ≤ (d:ℝ)^(-4*p) := by
    apply (eventually_all_finset _).mpr
    intro z hz
    obtain ⟨hz2,hz6⟩ := Finset.mem_Icc.mp hz
    by_cases htwo : z = 2
    · subst z
      exact calibrated_minimum_volume_fourteen hε hu fam hκ hp.le
    · apply calibrated_volume_stratum_fourth_with_boundary_neighbors hz2 hz6 hε hu fam hκ
      interval_cases z <;> norm_num at * <;> linarith
  filter_upwards [hstr,calibrated_higher_deficit_fourth hε hu fam hκ hp,
    calibrated_volume_large_fourth hε hu fam hκ (by linarith : p < 1/6),
    calibrated_profile_inputs hε hu fam] with d hsmall hhi htail ⟨hd,_,_,_,hcut,_,_⟩ s hpos hlevel
  change (∫ v, let A := gramLocalizedCollision ε (f d) s v
    ((A*A.transpose)^2).trace ∂gaussianSample d (m d)) ≤ _
  by_cases hone : s = 1
  · subst s
    simp only [gramLocalizedCollision,ite_true]
    rw [show 1 = 0+1 from rfl,collision_fourth_eq_wick_sum]
    apply (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun X _ => le_abs_self _).trans
    apply (native_fourth_le_minimum_add_higher hd (f d)).trans
    have he : (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput (f d) (4*(0+2)),
        if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d (m d) C X| else 0) =
        volumeStratumFourth 2 d (m d) 0 (suffixVolumeCap ε d (S d)) (f d) := by
      unfold volumeStratumFourth
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro X _
      have hv : everyGroupVolume (suffixVolumeCap ε d (S d)) (alternatingFlip 2) X.trees := initial_volume_of_cutoff hcut X.1
      by_cases h : (dimensionDeficit X.trees X.pattern).toNat=2 <;> simp [h,hv]
    rw [he]
    apply (add_le_add (hsmall 2 (by decide) 0) (hhi 0 hlevel)).trans
    linarith only [Real.rpow_nonneg (Nat.cast_nonneg d) (-4*p)]
  · simp only [gramLocalizedCollision,hone,ite_false]
    have hn : s-2+2 < levels ε d := by omega
    apply (suffix_fourth_le_bounded_add_volume hd (f d) hcut hn).trans
    have hsum := (suffix_low_le_volume_strata (f d) hcut hn).trans
      (Finset.sum_le_sum fun z hz => hsmall z hz (s-2+1))
    rw [Finset.sum_const,show (Finset.Icc 2 6).card=5 by decide,nsmul_eq_mul] at hsum
    exact (add_le_add hsum (htail (s-2+1))).trans_eq (by ring)

/-- A fourth trace estimate gives an energy estimate through the ambient dimension
and a free scalar. Both integrals are against the original Gaussian law. -/
private theorem energy_from_fourth {d m : ℕ} (A : (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ i j, IsPolyFn (fun v => A v i j)) {T : ℝ} (r : ℝ)
    (hT : (∫ v, (((A v)*(A v).transpose)^2).trace ∂gaussianSample d m) ≤ T) :
    2*r*(∫ v, frobInner (A v) (A v) ∂gaussianSample d m) ≤ r^2*d+T := by
  have hI := energy_integrable hA
  have hJ : Integrable (fun v => (((A v)*(A v).transpose)^2).trace) (gaussianSample d m) := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hA i k).mul (hA j k)
  have hpoint v : 2*r*frobInner (A v) (A v) ≤ r^2*d+(((A v)*(A v).transpose)^2).trace := by
    let B := (A v)*(A v).transpose
    have hs : B.transpose = B := by simp [B]
    have htr : B.trace = frobInner (A v) (A v) := Matrix.trace_mul_comm _ _
    have h := young_pair r (1:Mat d) B
    rw [frobInner_one_one,frobInner_one_left,htr,abs_of_nonneg (frobInner_self_nonneg _)] at h
    simpa only [frobInner,hs,pow_two,B] using h
  have hi := integral_mono (hI.const_mul (2*r)) ((integrable_const _).add hJ) hpoint
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hJ,
    integral_const,probReal_univ,one_smul] at hi
  exact hi.trans (add_le_add_right hT _)

/-- Each cost-localized collision has squared Frobenius energy at most four times
the cube root of the dimension on the full escape horizon. -/
theorem calibrated_localized_gram_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 1/11) :
    ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s < levels ε d →
      (∫ v : Fin (m d) → Fin d → ℝ, let A := gramLocalizedCollision ε (retainedWith ε c (witness hε hu).size d) s v
        frobInner A A ∂gaussianSample d (m d)) ≤ 4*(d:ℝ)^(1/3:ℝ) := by
  obtain ⟨p,hlo,hp⟩ := exists_between (max_lt hκ (by norm_num : (1/12:ℝ) < 1/11))
  filter_upwards [calibrated_localized_gram_fourth hε hu fam (max_lt_iff.mp hlo).1 hp,
    eventually_ge_atTop (1:ℕ)] with d hf hd s hs hJ
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hp0 := (max_lt_iff.mp hlo).2
  let A := gramLocalizedCollision (d:=d) (m:=m d) ε (retainedWith ε c (witness hε hu).size d) s
  let r := (d:ℝ)^(-(2/3:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have hc := energy_from_fourth A (gramLocalizedCollision_poly _ _ _) r (hf s hs hJ)
  have h₁ : r^2*d = (d:ℝ)^(-(1/3:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_mul hd0.le,←Real.rpow_add hd0]
    norm_num
  have h₂ : r*(d:ℝ)^(1/3:ℝ) = (d:ℝ)^(-(1/3:ℝ)) := by
    dsimp only [r]; rw [←Real.rpow_add hd0]; norm_num
  have he := Real.rpow_le_rpow_of_exponent_le hd1 (show -4*p ≤ -(1/3:ℝ) by linarith)
  rw [h₁,←h₂] at hc
  rw [←h₂] at he
  apply le_of_mul_le_mul_left (a:=2*r) _ (by positivity)
  nlinarith only [hc,he,mul_nonneg hr.le (Real.rpow_nonneg hd0.le (1/3:ℝ))]

private theorem gram_levels_lt (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, 2*(12*degree ε d+2) < levels ε d := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with d hlog hd
  have hl : 1 ≤ Real.log ((d:ℝ)+1) :=
    hlog.trans (Real.log_le_log (by exact_mod_cast hd) (by linarith))
  let D := 12*degree ε d+2
  have hD : 0 < D := by dsimp [D]; omega
  have hs : D < ⌈8*(12*(degree ε d:ℝ)+2)*Real.log ((d:ℝ)+1)⌉₊ := by
    apply Nat.cast_lt (α:=ℝ).mp
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    dsimp only [D]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*(12*(degree ε d:ℝ)+2) by positivity),
      Nat.cast_nonneg (α:=ℝ) (degree ε d)]
  change 2*D < D + _
  omega


/-- On a common high-probability event, every squared Frobenius collision energy
through twice the activation degree is at most the two-fifths power of the
dimension. This pays the inverse-cube margin when the degree exponent is below
one eleventh. -/
theorem calibrated_gated_collision_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hκ : exponent ε < 1/11) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ G : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ), (∀ d, MeasurableSet (G d)) ∧
      GaussianSampleGood (fun d v => v ∈ G d) ∧
      ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s ≤ 2*(12*degree ε d+2) →
        (∫ v in G d, let A := semicircleCollision (retainedWith ε c (witness hε hu).size d) s v
          frobInner A A ∂gaussianSample d (m d)) ≤ (d:ℝ)^(2/5:ℝ) := by
  let f := retainedWith ε c (witness hε hu).size
  let L d := gramLocalizedCollision (d:=d) (m:=m d) ε (f d)
  let U d s (v : Fin (m d) → Fin d → ℝ) := randomCollisionPart (f d) s v - L d s v
  let F d s v := frobInner (U d s v) (U d s v)
  let D d := Finset.Icc 1 (2*(12*degree ε d+2))
  let G d := {v | ∀ j : D d, F d j.val v ≤ 1}
  have hU d s (hs : 0 < s) i j : IsPolyFn (fun v => U d s v i j) := by
    simpa only [U,L,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,sub_eq_add_neg,neg_one_mul] using
      (random_poly (m:=m d) (f d) hs i j).add ((gramLocalizedCollision_poly (m:=m d) ε (f d) s i j).smul (-1))
  have hF d s (hs : 0 < s) : IsPolyFn (F d s) := by
    simp only [F,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hU d s hs i j).mul (hU d s hs i j)
  have hG d : MeasurableSet (G d) := by
    simp only [G,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (hF d j.val (Finset.mem_Icc.mp j.property).1).continuous.measurable measurable_const
  refine ⟨G,hG,?_,?_⟩
  · apply (calibrated_suffix_cost_sum hε hu hs fam).mono
    filter_upwards [gram_levels_lt ε,eventually_ge_atTop (3:ℕ)] with d hJ hd v hv
    intro j
    obtain ⟨h₁,hD⟩ := Finset.mem_Icc.mp j.property
    by_cases he : j.val = 1
    · simp [F,U,L,gramLocalizedCollision,he,frobInner]
    · have hm : j.val ∈ Finset.Ico 2 (levels ε d) := Finset.mem_Ico.mpr ⟨by omega,hD.trans_lt hJ⟩
      have hop : ‖U d j.val v‖ ≤ 3/(d:ℝ)^2 := by
        simpa only [U,L,gramLocalizedCollision,he,ite_false] using
          (Finset.single_le_sum (fun s _ => norm_nonneg (randomCollisionPart (f d) s v -
            suffixCostCollision ε (f d) (s-2) v)) hm).trans hv
      apply (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq (U d j.val v)).trans
      have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
      have hd0 : (0:ℝ) < d := by positivity
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop 2) hd0.le).trans
      rw [div_pow]
      rw [mul_div_assoc']
      apply (div_le_iff₀ (by positivity : 0 < ((d:ℝ)^2)^2)).mpr
      have hcube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hd3 3
      nlinarith only [mul_nonneg (by linarith : 0 ≤ (d:ℝ)^3-9) hd0.le]
  · let C : ℝ := 2*(1+12*300000000)^2*(1+300000000)
    have hlarge := ((tendsto_rpow_atTop (by norm_num : 0 < 2/5-(1/3:ℝ))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 18
    filter_upwards [calibrated_localized_gram_energy hε hu fam hκ,gram_levels_lt ε,
      calibrated_backtrack_energy hε hu hs fam,backtrack_budget hε hu C (by dsimp [C]; positivity),
      calibrated_profile_inputs hε hu fam,hlarge,eventually_ge_atTop (1:ℕ)]
      with d hL hJ hB hsmall ⟨hd,_,hm,_,_,_,_⟩ hlarge hd1 s h₁ hD
    let μ := gaussianSample d (m d)
    let B := backtrackNormCorrection (d:=d) (m:=m d) (f d) s
    let E := semicircleCollision (d:=d) (m:=m d) (f d) s
    let Q := fun (A : (Fin (m d) → Fin d → ℝ) → Mat d) v => frobInner (A v) (A v)
    have hcal : (m d:ℝ)/(d:ℝ)^2 = aspect d (m d)/2 := by unfold aspect; ring
    have hIu : Integrable (F d s) μ := (hF d s h₁).integrable
    have hIl : Integrable (Q (L d s)) μ := energy_integrable (gramLocalizedCollision_poly ε (f d) s)
    have hIb : Integrable (Q B) μ := energy_integrable (backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal (f d) h₁)
    have hIe : Integrable (Q E) μ := energy_integrable (semicircleCollision_isPolyFn (f d) s)
    have hb : (∫ v in G d,Q B v ∂μ) ≤ 1 := by
      apply (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => frobInner_self_nonneg _) hIb).trans
      have heq (v) : Q B v = ((B v)^2).trace := by
        have hsym := backtrackNormCorrection_isSymm hd (hd.trans_le hm) hcal (f d) h₁ v
        simp only [Q,frobInner,B,hsym.eq,pow_two]
      change (∫ v,Q B v ∂μ) ≤ 1
      simp_rw [heq]
      exact (hB s h₁).trans (hsmall s hD)
    have hl : (∫ v in G d,Q (L d s) v ∂μ) ≤ 4*(d:ℝ)^(1/3:ℝ) :=
      (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => frobInner_self_nonneg _) hIl).trans
        (hL s h₁ (hD.trans_lt hJ))
    have he : (∫ v in G d,F d s v ∂μ) ≤ 1 := by
      calc _ ≤ ∫ _ in G d, (1:ℝ) ∂μ := setIntegral_mono_on hIu.integrableOn (integrable_const _).integrableOn
              (hG d) (fun _ h => h ⟨s,Finset.mem_Icc.mpr ⟨h₁,hD⟩⟩)
           _ ≤ ∫ _, (1:ℝ) ∂μ := integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => zero_le_one) (integrable_const _)
           _ = 1 := by simp [μ]
    have hpoint v : Q E v ≤ 3*(F d s v+Q (L d s) v+Q B v) := by
      have hd' : E v = U d s v + L d s v + B v := by
        have h := semicircleCollision_eq_three_sectors (f d) h₁ v
        change E v = randomCollisionPart (f d) s v+B v at h
        simpa only [U,sub_add_cancel] using h
      change frobInner (E v) (E v) ≤ _
      rw [hd']
      exact energy_three _ _ _
    have hsum : (∫ v in G d,Q E v ∂μ) ≤ ∫ v in G d, 3*(F d s v+Q (L d s) v+Q B v) ∂μ :=
      integral_mono hIe.integrableOn (((hIu.integrableOn.add hIl.integrableOn).add hIb.integrableOn).const_mul _) hpoint
    have hIul : Integrable (fun v => F d s v+Q (L d s) v) (μ.restrict (G d)) :=
      hIu.integrableOn.add hIl.integrableOn
    rw [integral_const_mul,integral_add hIul hIb.integrableOn,
      integral_add hIu.integrableOn hIl.integrableOn] at hsum
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have hp := Real.one_le_rpow hd1' (by norm_num : 0 ≤ (1/3:ℝ))
    change 18 ≤ (d:ℝ)^(2/5-(1/3:ℝ)) at hlarge
    have ha := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hd0.le (1/3:ℝ))
    rw [←Real.rpow_add hd0,sub_add_cancel] at ha
    change (∫ v in G d,Q E v ∂μ) ≤ _
    linarith only [hsum,he,hl,hb,hp,ha]

end EllipsoidFitting.Roadmap.ProfileEscape
