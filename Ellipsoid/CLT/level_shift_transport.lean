import Ellipsoid.CLT.level_shift_step

/-! # One-step transport of a shifted energy

Fix the history and the perturbation before the next row. On good probes
convexity at the preceding shift absorbs the quotient in the mean loss.
Average over the probes, then put back the centered loss of the actual row.
The centered loss has second moment of order log² d.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow
open PilotWidth.Shift (Pair law probe U D prev previous prev_control energy_int)
open private PilotWidth.Shift.transport from Ellipsoid.CLT.shift_scalar
open private PilotWidth.Shift.integrate_bounds from Ellipsoid.CLT.shift_step

variable {d : ℕ} {K : SectionCone (MatE d)} {i s : Bool} {a r q η C : ℝ}

def excess (K : SectionCone (MatE d)) (i s : Bool) (r q : ℝ) :=
  U K i s q - r*(1+q^2)

/-- The truncated loss Y is called J in the shifted energy process.
Paper: Lemma 5.9, equation (16). -/
def zeta (a : ℝ) (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :=
  (∫ w, J a K i s q w ∂standardPointLaw d) - J a K i s q g

def quotient (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (p : Pair d) :=
  K.energy (probe i s q p) / ⟪p.1,K.proj (probe i s q p)⟫

/-! ## The good probes and the exceptional contribution -/

/-- Squaring the deviation in (14) costs at most d/r for each of
the first two terms, provided d/r ≤ η².
Paper: Lemma 5.9. -/
lemma square_deviation {x y L D : ℝ} (hr : 0 < r) (hd : 0 < D) (hL : L^2 ≤ D)
    (hη : 0 < η) (hs : D/r ≤ η^2)
    (h : |x - y| ≤ C*(L / √r + D/(η*r) + q*η)) :
    (x-y)^2 ≤ 6*C^2*(D/r + q^2*η^2) := by
  have h₁ : (L / √r)^2 ≤ D/r := by
    rw [div_pow, sq_sqrt hr.le]
    exact div_le_div_of_nonneg_right hL hr.le
  have h₂ : (D / (η*r))^2 ≤ D/r := by
    rw [div_pow, mul_pow]
    field_simp
    exact (div_le_iff₀ hr).mp hs
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hh
  rw [show 6*C^2*(D/r+q^2*η^2) = C^2*(6*(D/r+q^2*η^2)) by ring]
  refine hh.trans (mul_le_mul_of_nonneg_left ((aux _ _ _).trans ?_) (sq_nonneg _))
  nlinarith only [h₁,h₂,sq_nonneg (q*η)]

private lemma outside (K : SectionCone (MatE d)) (i s : Bool) (p : Pair d)
    (hr : 1 ≤ r) (hq : q ∈ Icc (0:ℝ) 1) :
    -4*r ≤ (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hm : 1+q^2/r ≤ 2 := by
    linarith only [(div_le_self (sq_nonneg q) hr).trans (pow_le_one₀ hq.1 hq.2)]
  have ht := (prev_control hr hq).1
  have hu : 1+(prev r q)^2 ≤ 2 := by linarith only [pow_le_one₀ ht.1 ht.2 (n:=2)]
  have hb := mul_le_mul hm (mul_le_mul_of_nonneg_left hu hp.le) (by positivity) (by norm_num)
  linarith only [hb,mul_nonneg (show 0 ≤ 1+q^2/r by positivity)
    (K.energy_nonneg (probe i s (prev r q) p))]

/-- The event of (14), the integrated exceptional error and the
one-sided estimate of (15). Only these estimates use the old history.
Paper: Lemma 5.9. -/
structure BandInputs (a : ℝ) (K : SectionCone (MatE d)) (i s : Bool)
    (q r η C : ℝ) (S : Set (Pair d)) : Prop where
  measurable : MeasurableSet S
  pairing : ∀ p ∈ S, 0 < ⟪p.1,K.proj (probe i s q p)⟫
  energy : ∀ p ∈ S, K.energy (probe i s q p) ≤ 18*r
  deviation : ∀ p ∈ S,
    |‖K.proj (probe i s q p)‖ / √r - √(1+q^2)| ≤
      C*(log d / √r + d/(η*r) + q*η)
  exceptional : (∫ p in Sᶜ, K.energy (probe i s q p) + 4*r ∂law d) ≤ d/r
  integrable : IntegrableOn (quotient K i s q) S (law d)
  mean : (∫ p in S, quotient K i s q p ∂law d) - C*log d^10*(d/r) ≤
    ∫ g, J a K i s q g ∂standardPointLaw d

variable {S : Set (Pair d)}

private lemma averaged (hd : 1 ≤ (d:ℝ)) (hr : d ≤ r)
    (hL : log d^2 ≤ d) (hη : 0 < η) (hs : d/r ≤ η^2)
    (hq : q ∈ Icc (0:ℝ) 1) (h : BandInputs a K i s q r η C S) :
    U K i s q ≤ 19*r ∧
    excess K i s (r-1) q - (∫ g, J a K i s q g ∂standardPointLaw d) ≤
      (1+q^2/r)*excess K i s r (prev r q) + (d/r + (6*C^2*(d/r + q^2*η^2) + 40/r)) +
        C*log d^10*(d/r) := by
  let F := fun p : Pair d => K.energy (probe i s q p)
  have hp := zero_lt_one.trans_le (hd.trans hr)
  have hi : Integrable F (law d) := energy_int K i s q
  have hj := (integrable_indicator_iff h.measurable).mpr h.integrable
  have hk := (hi.fun_add (integrable_const (4*r))).indicator h.measurable.compl
  have hb := h.exceptional
  rw [← integral_indicator h.measurable.compl] at hb
  have hf : (d:ℝ)/r ≤ r := (div_le_self (by positivity) (hd.trans hr)).trans hr
  have hu := PilotWidth.Shift.integrate_bounds (a := (r-1)*(1+q^2)) (b := 1+q^2/r)
    (c := r*(1+(prev r q)^2)) (d := (d:ℝ)/r)
    (e := 6*C^2*(d/r + q^2*η^2) + 40/r) hi hj (energy_int K i s (prev r q)) hk hb hf
  have ht := hu (by
    intro p
    by_cases hS : p ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hS), indicator_of_mem hS, add_zero, add_zero]
      refine ⟨h.energy p hS, ?_⟩
      have hl := h.energy p hS
      rw [K.energy_eq] at hl
      have hv := PilotWidth.Shift.transport (hd.trans hr) hq (h.pairing p hS) hl (previous K i s p q r)
      have hw := square_deviation hp (zero_lt_one.trans_le hd) hL hη hs (h.deviation p hS)
      rw [show ‖K.proj (probe i s q p)‖ / √r - √(1+q^2) =
          (‖K.proj (probe i s q p)‖ - √(1+q^2)*√r) / √r by
            field_simp, div_pow, sq_sqrt hp.le] at hw
      unfold quotient F
      rw [K.energy_eq]
      linarith only [hv,hw]
    rw [indicator_of_notMem hS, indicator_of_mem (show p ∈ Sᶜ from hS)]
    have hz := mul_nonneg (sub_nonneg.mpr (hd.trans hr)) (show 0 ≤ 1+q^2 by positivity)
    have hx : 0 ≤ 6*C^2*(d/r + q^2*η^2) + 40/r := by positivity
    change F p ≤ 18*r + (F p + 4*r) ∧ _ ≤ _ + (F p + 4*r)
    constructor
    · linarith only [hp]
    linarith only [hz,hx,outside K i s p (hd.trans hr) hq])
  obtain ⟨h₁,h₂⟩ := ht
  rw [integral_indicator h.measurable] at h₂
  refine ⟨h₁, ?_⟩
  unfold excess U
  unfold F at h₂
  linarith only [h₂,h.mean]

/-! ## The fresh-row increment -/

private lemma center_loss {B : ℝ} (hi : Integrable (J a K i s q) (standardPointLaw d))
    (hj : Integrable (fun g => J a K i s q g ^ 2) (standardPointLaw d))
    (hb : (∫ g, J a K i s q g ^ 2 ∂standardPointLaw d) ≤ B) :
    (∫ g, zeta a K i s q g ∂standardPointLaw d) = 0 ∧
    Integrable (fun g => zeta a K i s q g ^ 2) (standardPointLaw d) ∧
    (∫ g, zeta a K i s q g ^ 2 ∂standardPointLaw d) ≤ B := by
  have hl := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hj
  refine ⟨?_, ((memLp_const _).sub hl).integrable_sq, ?_⟩
  · unfold zeta
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul, sub_self]
  have hv := variance_le_expectation_sq hi.aestronglyMeasurable
  rw [variance_eq_integral hi.aemeasurable] at hv
  unfold zeta
  simp_rw [sub_sq_comm (∫ w, J a K i s q w ∂standardPointLaw d)]
  exact hv.trans hb

private lemma collect_errors {D L : ℝ} (hd : 1 ≤ D) (hr : 0 < r) (hl : 1 ≤ L)
    (hC : 0 ≤ C) :
    D/r + (6*C^2*(D/r + q^2*η^2) + 40/r) + C*L^10*(D/r) ≤
      (41 + 6*C^2 + C)*L^10*(D/r + q^2*η^2) := by
  have ht := one_le_pow₀ (n := 10) hl
  have h₁ := div_le_div_of_nonneg_right hd hr.le
  have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ (41+6*C^2)*(D/r+q^2*η^2) by
    have := zero_lt_one.trans_le hd
    positivity)
  have h₃ : 0 ≤ C*L^10*(q^2*η^2) := by positivity
  rw [show 40/r = 40*(1/r) by ring]
  linarith only [h₁,h₂,h₃,sq_nonneg (q*η)]

private lemma log_second {L D δ V : ℝ} (hd : 0 < D) (ha : a^2 ≤ D)
    (hr : 0 < r) (hδ : r/2 ≤ δ) (hv : V ≤ 19*r) :
    4*((L/(√δ/D))^2*(1+a^2/(2*D))/D^2)*V ≤ 304*L^2 := by
  have hδ' : 0 < δ := by linarith only [hr,hδ]
  have hb : 1+a^2/(2*D) ≤ 2 := by
    have hu : a^2/(2*D) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  refine le_trans (b := 4*((L/(√δ/D))^2*2/D^2)*(19*(2*δ))) ?_ ?_
  · have : r ≤ 2*δ := by linarith
    gcongr
  rw [div_pow,div_pow,sq_sqrt hδ'.le]
  field_simp

  exact le_of_eq (by ring)

/-- Fix q before drawing g. The deterministic error is of order
log¹⁰ d (d/r + q²η²). The last term has mean zero and second moment
at most 304 log² d, with all expectations conditional on the old cone.
Paper: Lemma 5.9, equation (16). -/
theorem perturbation_transport (hd : 0 < d) (hl : 1 ≤ log d)
    (hL : log d^2 ≤ d) (hr : d ≤ r) (hη : 0 < η) (hs : d/r ≤ η^2)
    (ha : a^2 ≤ d) (hC : 0 ≤ C) (hq : q ∈ Icc (0:ℝ) 1)
    (hK : ∀ x ∈ K, (toMat x).IsHermitian) (hδ : r/2 ≤ K.dimension)
    (h : BandInputs a K i s q r η C S) :
    (∀ g, excess (K.cut (rowVector a g)) i s (r-1) q ≤
      (1+q^2/r)*excess K i s r (prev r q) +
      (41 + 6*C^2 + C)*log d^10*(d/r + q^2*η^2) + zeta a K i s q g) ∧
    (∫ g, zeta a K i s q g ∂standardPointLaw d) = 0 ∧
    Integrable (fun g => zeta a K i s q g ^ 2) (standardPointLaw d) ∧
    (∫ g, zeta a K i s q g ^ 2 ∂standardPointLaw d) ≤ 304*log d^2 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le (hd'.trans hr)
  obtain ⟨hv,hm⟩ := averaged hd' hr hL hη hs hq h
  obtain ⟨hj,hv'⟩ := loss_second a K i s q hd hK
  have hb := log_second (L := log d) (zero_lt_one.trans_le hd') ha hp hδ hv
  refine ⟨fun g => ?_, center_loss (J_integrable a K i s q hd hK) hj (hv'.trans hb)⟩
  have he := collect_errors (q := q) (η := η) hd' hp hl hC
  unfold excess at hm
  unfold excess zeta
  linarith only [hm,he,cut_bound a K i s q g]

end EllipsoidFitting.CriticalCLT.Level.Shift
