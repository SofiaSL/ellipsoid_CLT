import roadmap.ellipsoid_clt_goe_semicircle
import roadmap.ellipsoid_clt_goe_gradient

/-!
# Gaussian width away from the typical trace

Complete a square against twice the positive part of the symmetric Gaussian,
divided by the dimension. This bounds the width of every set of PSD
remainders whose full matrices have atypical trace. The discarded component
may depend on the remainder. Centering by the finite-dimensional mean avoids
requiring a rate of convergence in the semicircle law.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
open private haar_traceAxis_unit from roadmap.ellipsoid_clt_haar_energy
open private goePositive_residual from roadmap.ellipsoid_clt_goe_gradient

variable {d : ℕ}

/-- Normalized trace of a matrix in Gaussian coordinates. -/
def directionTrace (x : MatE d) := ⟪ofMat (traceAxis d),x⟫

theorem directionTrace_eq (x : MatE d) :
    directionTrace x = (toMat x).trace / Real.sqrt d := by
  rw [directionTrace,← ofMat_toMat x,inner_ofMat,toMat_ofMat,toMat_ofMat,
    traceAxis,frobInner_smul_left,frobInner_one_left,div_eq_inv_mul]

theorem directionTrace_sq_le (hd : 0 < d) (x : MatE d) :
    directionTrace x ^ 2 ≤ ‖x‖^2 := by
  have h := abs_real_inner_le_norm (ofMat (traceAxis d)) x
  have hu : ‖ofMat (traceAxis d)‖ ^ 2 = 1 := (norm_sq_ofMat _).trans (haar_traceAxis_unit hd)
  simpa only [directionTrace,sq_abs,mul_pow,hu,one_mul] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

theorem directionTrace_positive (x : MatE d) :
    directionTrace (goePositive d x) = traceSupport x := by
  rw [directionTrace_eq,goePositive,toMat_ofMat,TighterWindow.posPart,trace_specMat,
    traceSupport,positiveTrace_eq_eigenvalues (symPart_isHermitian _)]

/-- The trace center is common to all pilot levels. -/
def traceCenter (d : ℕ) := 2 * meanPositiveTrace d

theorem traceCenter_limit :
    Tendsto traceCenter atTop (𝓝 (4 * Real.sqrt 2 / (3 * Real.pi))) := by
  have he : 2 * (2 * Real.sqrt 2 / (3 * Real.pi)) = 4 * Real.sqrt 2 / (3 * Real.pi) := by ring
  rw [← he]
  exact meanPositiveTrace_tendsto.const_mul 2

def centeredTrace (g : MatE d) :=
  traceSupport g - ∫ x : MatE d, traceSupport x ∂stdGaussian (MatE d)

private lemma centeredTrace_sq_integrable (hd : 0 < d) :
    Integrable (fun g : MatE d => centeredTrace g ^ 2) (stdGaussian (MatE d)) := by
  have h := traceSupport_lipschitz hd
  have hp : MemLp (@traceSupport d) 2 (stdGaussian (MatE d)) :=
    (memLp_two_iff_integrable_sq h.continuous.aestronglyMeasurable).mpr
      (integrable_sq_of_lipschitz h)
  exact (hp.sub (memLp_const _)).integrable_sq

private lemma centeredTrace_identity (g : MatE d) :
    directionTrace (goeGradient d g) - traceCenter d = (2/(d:ℝ)) * centeredTrace g := by
  rw [goeGradient,directionTrace,real_inner_smul_right,← directionTrace,
    directionTrace_positive,traceCenter,meanPositiveTrace,centeredTrace]
  ring

private lemma trace_distance (hd : 0 < d) (g T B : MatE d) {ζ : ℝ}
    (hz : 0 ≤ ζ) (h : ζ ≤ |directionTrace (T+B) - traceCenter d|) :
    ζ^2 ≤ 3 * (‖T‖^2 + ‖B - goeGradient d g‖^2 +
      (2/(d:ℝ))^2 * centeredTrace g ^ 2) := by
  have he : directionTrace (T+B) - traceCenter d =
      directionTrace T + directionTrace (B - goeGradient d g) + 2 / d * centeredTrace g := by
    rw [← centeredTrace_identity]
    simp only [directionTrace,inner_add_right,inner_sub_right]
    ring
  have hs (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  have hh := pow_le_pow_left₀ hz h 2
  rw [sq_abs,he] at hh
  rw [← mul_pow]
  linarith only [hh,hs (directionTrace T) (directionTrace (B - goeGradient d g))
    (2 / d * centeredTrace g), directionTrace_sq_le hd T,
      directionTrace_sq_le hd (B - goeGradient d g)]

private lemma gaussian_square (hd : 0 < d) (g B : MatE d) (hb : (toMat B).PosSemidef) :
    ⟪g,B⟫ ≤ coneSup g ^ 2 / d + (d:ℝ)/4 * (‖B‖^2 - ‖B - goeGradient d g‖^2) := by
  have hr := (goePositive_residual g).2 B hb
  rw [inner_sub_left] at hr
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  refine (sub_nonpos.mp hr).trans_eq ?_
  rw [goeGradient,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ 2 / (d:ℝ)),goePositive_norm, real_inner_comm B]
  field_simp
  ring

def widthEnvelope (ζ ε : ℝ) (g : MatE d) :=
  coneSup g ^ 2 / d + centeredTrace g ^ 2 / d + (d:ℝ)/4 * (1+ε-ζ^2/3)

theorem atypical_trace_pointwise {ζ ε : ℝ} (hd : 0 < d) (hz : 0 ≤ ζ)
    (g T B : MatE d) (hb : (toMat B).PosSemidef)
    (hsize : ‖T‖^2 + ‖B‖^2 ≤ 1+ε)
    (htrace : ζ ≤ |directionTrace (T+B) - traceCenter d|) :
    ⟪g,B⟫ ≤ widthEnvelope ζ ε g := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hu := trace_distance hd g T B hz htrace
  have he : (d:ℝ)/4 * ((2/(d:ℝ))^2 * centeredTrace g ^ 2) = centeredTrace g ^ 2 / d := by
    field_simp; ring
  unfold widthEnvelope
  rw [← he]
  linarith only [gaussian_square hd g B hb, mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_left hsize hp.le]


/-! ## Expected width -/

def directionSupport (S : Set (MatE d)) (g : MatE d) :=
  sSup ((fun x => ⟪g,x⟫) '' S)

private lemma support_le {S : Set (MatE d)} (hS : S.Nonempty)
    {g : MatE d} {r : ℝ} (h : ∀ B ∈ S, ⟪g,B⟫ ≤ r) :
    directionSupport S g ≤ r :=
  csSup_le (hS.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

private lemma support_bdd {S : Set (MatE d)} (hb : ∀ B ∈ S, ‖B‖ ≤ 2) (g : MatE d) :
    BddAbove ((fun B => ⟪g,B⟫) '' S) := by
  refine ⟨‖g‖ * 2,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb _ hx) (norm_nonneg _))

theorem directionSupport_lipschitz {S : Set (MatE d)} (hS : S.Nonempty)
    (hb : ∀ B ∈ S, ‖B‖ ≤ 2) : LipschitzWith 2 (directionSupport S) := by
  refine LipschitzWith.of_le_add_mul 2 fun x y => support_le hS fun B hB => ?_
  have h : ⟪y,B⟫ ≤ directionSupport S y :=
    le_csSup (support_bdd hb y) ⟨B,hB,rfl⟩
  have h' := (real_inner_le_norm (x-y) B).trans
    (mul_le_mul_of_nonneg_left (hb B hB) (norm_nonneg _))
  rw [inner_sub_left] at h'
  rw [dist_eq_norm]
  norm_num
  linarith

theorem directionSupport_integrable {S : Set (MatE d)} (hS : S.Nonempty)
    (hb : ∀ B ∈ S, ‖B‖ ≤ 2) : Integrable (directionSupport S) (stdGaussian (MatE d)) := by
  have h := directionSupport_lipschitz hS hb
  have hh : Integrable (fun x : MatE d => directionSupport S x / 2) (stdGaussian (MatE d)) := by
    apply integrable_of_lipschitz
    refine LipschitzWith.of_le_add fun x y => ?_
    have hp := h.dist_le_mul x y
    rw [Real.dist_eq] at hp
    have hh := (le_abs_self _).trans hp
    norm_num at hh ⊢
    linarith
  simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh.mul_const 2

private lemma envelope_mean {ζ ε : ℝ} (hd : 0 < d) :
    (∫ g : MatE d, widthEnvelope ζ ε g ∂stdGaussian (MatE d)) ≤
      (d:ℝ)/2 + 1/4 + (5/2)/(d:ℝ) + (d:ℝ)/4 * ε - (d:ℝ)/12 * ζ^2 := by
  let c := (d:ℝ)/4 * (1+ε-ζ^2/3)
  have hi := (integrable_coneSup_sq (d := d)).div_const (d:ℝ)
  have hj := (centeredTrace_sq_integrable hd).div_const (d:ℝ)
  have hk : Integrable (fun g : MatE d => coneSup g ^ 2 / d + centeredTrace g ^ 2 / d)
      (stdGaussian (MatE d)) := hi.add hj
  unfold widthEnvelope
  rw [integral_add hk (integrable_const c),integral_add hi hj,integral_div,integral_div,
    integral_coneSup_sq,integral_const,probReal_univ,one_smul]
  have hl : (∫ g : MatE d, centeredTrace g ^ 2 ∂stdGaussian (MatE d)) ≤ 5/2 :=
    integral_sq_sub_le_matE (traceSupport_lipschitz hd)
  have he : muD (d:ℝ) / d = ((d:ℝ)+1)/4 := by
    have : (0:ℝ) < d := by exact_mod_cast hd
    unfold muD
    field_simp
  rw [he]
  unfold c
  linarith [div_le_div_of_nonneg_right hl (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

/-- Width gap uniform over sets of PSD remainders and their discarded parts.
Paper: From three fixed levels to an unrestricted upper bound, (S3). -/
theorem atypical_trace_width {ζ ε : ℝ} (hd : 0 < d) (hz : 0 ≤ ζ) (he : ε ≤ 1)
    {S : Set (MatE d)} (hS : S.Nonempty)
    (h : ∀ B ∈ S, (toMat B).PosSemidef ∧ ∃ T : MatE d,
      ‖T‖^2 + ‖B‖^2 ≤ 1+ε ∧ ζ ≤ |directionTrace (T+B) - traceCenter d|) :
    (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
      (d:ℝ)/2 + 1/4 + (5/2)/(d:ℝ) + (d:ℝ)/4 * ε - (d:ℝ)/12 * ζ^2 := by
  have hb : ∀ B ∈ S, ‖B‖ ≤ 2 := by
    intro B hB
    obtain ⟨T,ht,_⟩ := (h B hB).2
    nlinarith [sq_nonneg ‖T‖]
  have hi : Integrable (widthEnvelope ζ ε) (stdGaussian (MatE d)) :=
    (((integrable_coneSup_sq (d := d)).div_const (d:ℝ)).add
      ((centeredTrace_sq_integrable hd).div_const (d:ℝ))).add (integrable_const _)
  refine (integral_mono (directionSupport_integrable hS hb) hi ?_).trans (envelope_mean hd)
  intro g
  refine support_le hS fun B hB => ?_
  obtain ⟨hp,T,ht,ha⟩ := h B hB
  exact atypical_trace_pointwise hd hz g T B hp ht ha


/-- A fixed numerical gap once the separation dominates the order-one error. -/
theorem atypical_trace_width_gap {ζ ε : ℝ} (hd : 10 ≤ d) (hz : 0 ≤ ζ)
    (he : ε ≤ 1) (hsmall : ε ≤ ζ^2/24) (hbig : 64 ≤ (d:ℝ)*ζ^2)
    {S : Set (MatE d)} (hS : S.Nonempty)
    (h : ∀ B ∈ S, (toMat B).PosSemidef ∧ ∃ T : MatE d,
      ‖T‖^2 + ‖B‖^2 ≤ 1+ε ∧ ζ ≤ |directionTrace (T+B) - traceCenter d|) :
    (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
      (d:ℝ)/2 - (d:ℝ) * ζ^2 / 16 := by
  have hp : (10:ℝ) ≤ d := by exact_mod_cast hd
  have hu : (5/2)/(d:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < d)]
    linarith
  refine (atypical_trace_width (by omega) hz he hS h).trans ?_
  linarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

/-! ## Midpoint control of the diameter -/

/-- The normalized midpoint has higher trace when two directions are apart.
It suffices to control the two traces from below and the midpoint from above. -/
theorem trace_diameter {x y : MatE d} {τ ζ : ℝ} (ht : 0 < τ) (hz : 0 ≤ ζ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h1 : τ - ζ ≤ directionTrace x) (h2 : τ - ζ ≤ directionTrace y)
    (h3 : directionTrace (x+y) ≤ (τ+ζ) * ‖x+y‖) :
    ‖x-y‖^2 ≤ 16 * ζ / τ := by
  have hu : ‖x+y‖ ≤ 2 := by simpa [hx,hy,one_add_one_eq_two] using norm_add_le x y
  have h : 2 * (τ-ζ) ≤ (τ+ζ)*‖x+y‖ := by
    rw [directionTrace,inner_add_right] at h3
    unfold directionTrace at h1 h2
    linarith
  have h4 : τ * (2-‖x+y‖) ≤ 4*ζ := by nlinarith
  have h5 : ‖x-y‖^2 = (2-‖x+y‖)*(2+‖x+y‖) := by
    rw [mul_comm (2 - ‖x+y‖),← sq_sub_sq, norm_add_sq_real,norm_sub_sq_real,hx,hy]
    ring
  rw [h5,le_div_iff₀ ht]
  have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 + ‖x+y‖)
  nlinarith


/-- For every inverse logarithmic tolerance the gap is uniform over all
remainder sets. In (S3) take k = 8000. The center depends only on d and
works simultaneously for all levels of the pilot. -/
theorem log_trace_width_gap (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, let ζ := (Real.log (d:ℝ) ^ k)⁻¹
      ∀ S : Set (MatE d), S.Nonempty →
        (∀ B ∈ S, (toMat B).PosSemidef ∧ ∃ T : MatE d,
          ‖T‖^2 + ‖B‖^2 ≤ 1+((d:ℝ)^3)⁻¹ ∧ ζ/2 ≤ |directionTrace (T+B) - traceCenter d|) →
        (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ (d:ℝ)/2 - (d:ℝ)*ζ^2/64 := by
  have hl : Tendsto (fun d : ℕ => Real.log (d:ℝ) ^ (k*2) / (d:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((k*2:ℕ):ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (10:ℕ),
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/256))] with d hd hd'
  have hu : (10:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have h1 : (1:ℝ) < d := by linarith
  have hlog := Real.log_pos h1
  let ζ := (Real.log (d:ℝ) ^ k)⁻¹
  have hbig : 64 ≤ (d:ℝ) * (ζ/2)^2 := by
    field_simp at hd'
    unfold ζ
    field_simp
    rw [pow_mul] at hd'
    linarith
  have he : ((d:ℝ)^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)
  have hs : ((d:ℝ)^3)⁻¹ ≤ (ζ/2)^2/24 := by
    rw [← one_div]
    refine (one_div_le_one_div_of_le hp (le_self_pow₀ h1.le (by norm_num : (3:ℕ) ≠ 0))).trans ?_
    rw [div_le_iff₀ hp]
    linarith
  dsimp only
  intro S hS h
  refine (atypical_trace_width_gap hd (by unfold ζ; positivity : 0 ≤ ζ/2) he hs hbig hS h).trans_eq ?_
  change _ = (d:ℝ)/2 - (d:ℝ)*ζ^2/64
  ring

end EllipsoidFitting.CriticalCLT
