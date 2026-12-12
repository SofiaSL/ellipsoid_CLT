import graph.vertical.finite.forcing
import graph.vertical.initial.derivative.source_moment
import graph.vertical.initial.derivative.terminal
import graph.vertical.used.boundary

/-!
# Terminal eventual

This module collects the following parts, each in its own section:

- `terminal_metadata`
- `terminal_source_gate`
- `terminal_eventual`
-/

/-! ## `terminal_metadata` -/

section

open Filter Asymptotics
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof Quantitative

theorem eventually_initialDerivativeTerminal_metadata :
    ∀ᶠ d : ℕ in atTop, ∀N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      4≤ d ∧ 128*(4096*(Dv+1 : ℝ)^2)^32≤(d : ℝ)^77 := by
  let C : ℝ := 128*(16384 : ℝ)^32
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=64)).const_mul_left C).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_ge_atTop (4 : ℕ)] with d hs hl hd N Dv hbudget
  have hdR : (0 : ℝ)< d := by exact_mod_cast (by omega : 0< d)
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (by omega : 1≤ d)
  have hmaster : C*Real.log (d : ℝ)^64≤(d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR.le] using hs)
  have hDv : (Dv : ℝ)≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget,Nat.cast_nonneg N (α:=ℝ)]
  have hDv1 : (Dv+1 : ℝ)≤2*Real.log (d : ℝ) := by linarith only [hDv,hl]
  refine ⟨hd,?_⟩
  calc
    _ ≤ 128*(4096*(2*Real.log (d : ℝ))^2)^32 := by gcongr
    _ = C*Real.log (d : ℝ)^64 := by dsimp [C]; ring
    _ ≤ (d : ℝ) := hmaster
    _ ≤ (d : ℝ)^77 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤77)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `terminal_source_gate` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof
variable {d m : ℕ}

/-- A deliberately coarse gate for the actual initial derivative vector.
Its dimension cost is paid only before the rapidly decaying terminal mode. -/
theorem sourceDerivativeInitialCoordinates_energy_failure_le
    (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    {C F : ℝ} (hF : 0< F)
    (hMoment : (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16
        ∂gaussianSample d m)≤(d : ℝ)^49*(C*F)^32)
    (hnumeric : 128*C^32≤(d : ℝ)^77) :
    gaussianSample d m {v | F^2*(d : ℝ)^8<
      sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v}≤
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  let R : ℝ := F^2*(d : ℝ)^8
  have hR : 0< R := by dsimp [R]; positivity
  have hi := (sourceDerivativeInitialCoordinates_energy_integrable (d:=d) (m:=m) H hH 16).div_const (R^16)
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : R< sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v) :
      1≤(sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16/R^16 := by
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hR.le hv.le 16
  have hm := hi.measure_le_integral (s := {v | R <
      sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v})
    (Filter.Eventually.of_forall (fun _ => div_nonneg (by positivity) (pow_nonneg hR.le 16))) hsub
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hMoment (pow_nonneg hR.le 16)).trans
  have he : (d : ℝ)^49*(C*F)^32/R^16=C^32/(d : ℝ)^79 := by
    dsimp [R]
    rw [mul_pow, mul_pow, ←pow_mul, ←pow_mul]
    field_simp [hF.ne',hdR.ne']
    ring
  rw [he]
  apply (div_le_div_iff₀ (pow_pos hdR _) (by positivity : 0<128*(d : ℝ)^2)).mpr
  have hh := mul_le_mul_of_nonneg_right hnumeric (sq_nonneg (d : ℝ))
  convert hh using 1 <;> ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `terminal_eventual` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof CompressedLiftGram VerticalCoarseEnvelope MPInverse
  VerticalLongFiniteCoefficients FreshBoundaryUsedRows

/-- The separate actual terminal term in the initial-prefix alignment is
small on the MP gate. Its zero spectral mode is excluded by the lift range,
not by an operator bound on the entire constraint space. -/
theorem eventually_initialDerivativeTerminal_failure_le (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0≤ A → 1≤ q →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialDerivativeTerminal H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hκ0 : 0≤κ := by linarith only [hκ]
  filter_upwards [eventually_usedRowsBoundary_metadata κ hκ0,
    eventually_initialDerivativeTerminal_metadata,
    eventually_sourceDerivativeInitial_terminal_frob_le κ hκ]
    with d hd hnum hspec H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos,_hdim,hsmall,_hcost⟩ := hd N Dv hbudget
  obtain ⟨hd4,hnumeric⟩ := hnum N Dv hbudget
  let F : ℝ := A*4^Dv
  have hradius : F*(d : ℝ)^(-3/8 : ℝ)≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail (d:=d) (q:=q)
      (N:=N) (Dv:=Dv) (A:=A) hA hq)
    dsimp only [F]
    gcongr
    norm_num
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hH.2.2)
    have hRad : 0≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N :=
      (show 0≤ F*(d : ℝ)^(-3/8 : ℝ) by dsimp [F]; positivity).trans hradius
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialDerivativeTerminal H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      have hz : initialDerivativeTerminal H v γ (mpLongInverseCap κ d N)=0 :=
        (congrArg (fun G => initialDerivativeTerminal G v γ (mpLongInverseCap κ d N)) hHz).trans
          (initialDerivativeTerminal_zero v γ (mpLongInverseCap κ d N))
      simpa only [hz] using (QFBound.zero (d:=d) hRad)
    rw [he,measure_empty]
    exact bot_le
  have hF : 0< F := by dsimp [F]; exact mul_pos (lt_of_le_of_ne hA (Ne.symm hAz)) (by positivity)
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdpos
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal,hγ1]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr |>.trans_eq (one_mul _)
  have hMoment := integral_sourceDerivativeInitialCoordinates_sixteen_le
    (d:=d) (m:=m) (Dv:=Dv) (T:=mpLongInverseCap κ d N) hdpos hm H hH.1 hH.2.1 hA hH.2.2
    (by linarith only [hγ] : 0≤γ) hγ1 hcal hsmall
  have hs := sourceDerivativeInitialCoordinates_energy_failure_le (d:=d) (m:=m)
    hdpos H hH.1 hF hMoment hnumeric
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans hs
  intro v hv
  by_contra hnot
  have hgood : sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v≤
      F^2*(d : ℝ)^8 := le_of_not_gt hnot
  have hb := hspec m N H v γ hγ hγ1 hv.1
  change frobInner (initialDerivativeTerminal H v γ (mpLongInverseCap κ d N))
    (initialDerivativeTerminal H v γ (mpLongInverseCap κ d N))≤_ at hb
  have hcoarse := hb.trans (terminal_energy_le_coarse_radius (by exact_mod_cast hd4) hgood)
  exact hv.2 ((QFBound_of_frobInner_self_le (initialDerivativeTerminal_isSymm H v γ _)
    (mul_nonneg hF.le (Real.rpow_nonneg hdR.le _)) hcoarse).mono hradius)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
