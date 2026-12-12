import proof.bounded_product_integration
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import graph.trace.free

/-! # Ordinary and distance-weighted angular averages

The mean comparison isolates the error made by replacing a squared Schur distance
by a fixed number. Independence of a Gaussian radius and direction then permits
an angular tail estimate to be recovered from a radially weighted one. -/

open MeasureTheory
namespace EllipsoidFitting

/-- Compare the ordinary mean increment with the mean of an exactly
weighted increment. The small-distance event is the only exceptional term. -/
theorem mean_increment_of_weighted_identity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D Z Q : Ω → ℝ} {a b M : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hba : 2*b ≤ a)
    (hD : Measurable D) (h0 : ∀ x, 0 ≤ D x) (h1 : ∀ x, D x ≤ 1)
    (hZ : Integrable Z P) (hQ : Integrable Q P) (hbound : ∀ x, |Z x| ≤ M)
    (hid : ∀ x, D x * Z x = -Q x) :
    |a * (∫ x, Z x ∂P) + ∫ x, Q x ∂P| ≤
      (2*b/a)*(∫ x, |Q x| ∂P) + M*P.real {x | b ≤ |D x-a|} := by
  let B := {x | b ≤ |D x-a|}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hD.sub_const a))
  have hr (x) : a*Z x + Q x = (a-D x)*Z x := by linarith only [hid x]
  have hm (x) : |a*Z x+Q x| ≤ (2*b/a)*|Q x| + B.indicator (fun _ => M) x := by
    rw [hr, abs_mul]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hdist : |a-D x| ≤ 1 := abs_le.mpr ⟨by linarith only [h1 x,ha], by linarith only [ha1,h0 x]⟩
      have he := mul_le_mul hdist (hbound x) (abs_nonneg _) zero_le_one
      linarith only [he, mul_nonneg (by positivity : 0 ≤ 2*b/a) (abs_nonneg (Q x))]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hdist : |a-D x| ≤ b := by
        rw [abs_sub_comm]
        exact (lt_of_not_ge (show ¬b ≤ |D x-a| from hx)).le
      have hstep := congrArg abs (hid x)
      rw [abs_mul, abs_neg, abs_of_nonneg (h0 x)] at hstep
      have hd : a ≤ 2 * D x := by
        have hl := (abs_le.mp hdist).2
        linarith only [hl, hba]
      have hmul := mul_le_mul_of_nonneg_right hd (abs_nonneg (Z x))
      calc
        |a-D x| * |Z x| ≤ b*|Z x| := mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
        _ ≤ (2*b/a)*|Q x| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          have h := mul_le_mul_of_nonneg_left hmul hb
          nlinarith only [h, congrArg (fun t : ℝ => 2*b*t) hstep]
  have hi := (integrable_const (μ := P) M).indicator hB
  have hleft := (hZ.const_mul a).add hQ
  have h := (abs_integral_le_integral_abs (f := fun x => a*Z x+Q x) (μ := P)).trans
    (integral_mono hleft.abs ((hQ.abs.const_mul (2*b/a)).add hi) hm)
  simp only [Pi.add_apply] at h
  rw [integral_add (hZ.const_mul a) hQ, integral_const_mul,
    integral_add (hQ.abs.const_mul (2*b/a)) hi, integral_const_mul, integral_indicator hB,
    setIntegral_const, smul_eq_mul, mul_comm (P.real B) M] at h
  exact h

end EllipsoidFitting

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting

/-- A radial weight bounded below on an independent event transfers a tail
bound to the unweighted angular variable. -/
theorem angular_tail_mul_radius_probability_le {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → A) (R : Ω → ℝ)
    (hUR : IndepFun U R P) (D : A → ℝ) (hD : Measurable D) (F : Ω → ℝ) (w : ℝ → ℝ)
    {μ t b c : ℝ} (hc : 0 ≤ c) (hw : ∀ r, b ≤ r → c ≤ w r)
    (hid : ∀ x, F x = (D (U x)-μ)*w (R x)) :
    P.real {x | t ≤ |D (U x)-μ|} * P.real {x | b ≤ R x} ≤
      P.real {x | t*c ≤ |F x|} := by
  let S := {θ | t ≤ |D θ-μ|}
  let T := Set.Ici b
  have hs : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hD.sub_const μ))
  have he := congrArg ENNReal.toReal (hUR.measure_inter_preimage_eq_mul S T hs measurableSet_Ici)
  rw [ENNReal.toReal_mul] at he
  change P.real (U ⁻¹' S ∩ R ⁻¹' T) =
    P.real {x | t ≤ |D (U x)-μ|} * P.real {x | b ≤ R x} at he
  rw [←he]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hrad := hw (R x) hx.2
  change t*c ≤ |F x|
  rw [hid, abs_mul, abs_of_nonneg (hc.trans hrad)]
  exact mul_le_mul (show t ≤ |D (U x)-μ| from hx.1) hrad hc (abs_nonneg _)

end EllipsoidFitting

open MeasureTheory Filter Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph
/-- A Gaussian vector with covariance I/d has squared radius at least one half
with probability at least one half as soon as d ≥ 16. -/
theorem gaussianPoint_radial_half_mass_of_sixteen_le {d : ℕ} (hD : 16 ≤ d) :
    1/2 ≤ (gaussianPoint d).real {x | (1/2 : ℝ) ≤ x ⬝ᵥ x} := by
  have hd : 0 < d := by omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let F (v : Fin 1 → Fin d → ℝ) := (v 0 ⬝ᵥ v 0-1)^2
  let B := {x : Fin d → ℝ | x ⬝ᵥ x < 1/2}
  have hB : MeasurableSet B := measurableSet_lt (continuous_id.dotProduct continuous_id).measurable measurable_const
  have hs (v : Fin 1 → Fin d → ℝ) : v 0 ⬝ᵥ v 0-1 =
      ∑ j, GramRankOne.centeredSquareCoordinate v (0,j) :=
    by
      simp only [GramRankOne.centeredSquareCoordinate, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct, pow_two]
      rw [mul_one_div_cancel hd'.ne']
  have hi : Integrable F (gaussianSample d 1) := by
    have hsum := IsPolyFn.sum (d:=d) Finset.univ (fun j _ =>
      GramRankOne.centeredSquareCoordinate_isPolyFn ((0:Fin 1), j))
    simp_rw [F, hs]
    exact hsum.pow 2 |>.integrable
  have hm : (∫ v, F v ∂gaussianSample d 1) = 2/(d:ℝ) := by
    have h := GramRankOne.integral_centeredSquare_linear_mul (0:Fin 1) 0
      (fun _ : Fin d => (1:ℝ)) (fun _ => 1)
    calc
      _ = ∫ v : Fin 1 → Fin d → ℝ, (∑ j, GramRankOne.centeredSquareCoordinate v (0,j)) *
          (∑ j, GramRankOne.centeredSquareCoordinate v (0,j)) ∂gaussianSample d 1 := by
            simp_rw [F, hs, pow_two]
      _ = 2*(1/(d:ℝ))^2*(d:ℝ) := by simpa using h
      _ = _ := by field_simp [hd'.ne']
  have hreal : (gaussianPoint d).real B ≤ 1/2 := by
    let H := measurePreserving_eval (fun _ : Fin 1 => gaussianPoint d) 0
    have hpre := congrArg ENNReal.toReal (H.measure_preimage hB.nullMeasurableSet)
    change (gaussianSample d 1).real ((fun v => v 0) ⁻¹' B) = (gaussianPoint d).real B at hpre
    rw [←hpre]
    have h := mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => (sq_nonneg _ : 0 ≤ F v)) hi (1/4:ℝ)
    have hsub : ((fun v : Fin 1 → Fin d → ℝ => v 0) ⁻¹' B) ⊆ {v | 1/4 ≤ F v} := by
      intro v hv
      change v 0 ⬝ᵥ v 0 < 1/2 at hv
      change 1/4 ≤ (v 0 ⬝ᵥ v 0-1)^2
      have he := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2)
        (show (1/2:ℝ) ≤ 1-v 0 ⬝ᵥ v 0 by linarith)
      nlinarith only [he]
    rw [hm] at h
    have h16 : (16:ℝ) ≤ d := by exact_mod_cast hD
    have he : 2/(d:ℝ) ≤ 1/8 := (div_le_iff₀ hd').mpr (by linarith only [h16])
    have hsub' := measureReal_mono (μ:=gaussianSample d 1) hsub
    linarith only [h, he, hsub']
  have hset : {x : Fin d → ℝ | (1/2 : ℝ) ≤ x ⬝ᵥ x} = Bᶜ := by ext x; simp [B]
  rw [hset, measureReal_compl hB, probReal_univ]
  linarith

end EllipsoidFitting.Roadmap.VerticalPolynomial

open Filter MeasureTheory
open scoped ENNReal Classical BigOperators

namespace EllipsoidFitting
open Graph.RemainingScaffold

/-- A uniform single fresh-row bound transfers to every leave-one-out
row of a product sample, at a linear cost in the sample size. -/
theorem deleted_row_union_probability_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (E : Set ((Fin n → Ω) × Ω))
    (hE : MeasurableSet E) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ᵐ w ∂Measure.pi (fun _ : Fin n => μ), μ.real {x | (w,x) ∈ E} ≤ C) :
    (Measure.pi (fun _ : Fin (n+1) => μ)).real
      {v | ∃ i : Fin (n+1), (i.removeNth v,v i) ∈ E} ≤ (n+1:ℕ)*C := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let ρ := Measure.pi (fun _ : Fin (n+1) => μ)
  let B (i : Fin (n+1)) := {v : Fin (n+1) → Ω | (i.removeNth v,v i) ∈ E}
  have hs (i : Fin (n+1)) : ρ.real (B i) ≤ C := by
    have hw : Measurable (fun v : Fin (n+1) → Ω => i.removeNth v) :=
      Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))
    have hB : MeasurableSet (B i) := hE.preimage (hw.prodMk (measurable_pi_apply i))
    let H := ProductVariance.insertNth_measurePreserving (μ := μ) i
    have hbound : ρ (B i) ≤ ENNReal.ofReal C := by
      change Measure.pi (fun _ : Fin (n+1) => μ) (B i) ≤ ENNReal.ofReal C
      rw [← H.measure_preimage hB.nullMeasurableSet, Measure.prod_apply_symm (hB.preimage H.measurable)]
      calc
        _ ≤ ∫⁻ _w : Fin n → Ω, ENNReal.ofReal C ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [hrow] with w hw
          have h := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hC).mpr hw
          simpa only [B,Set.preimage_ofPred_eq,Fin.removeNth_insertNth,Fin.insertNth_apply_same] using h
        _ = _ := by simp [ν]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hC).mp hbound
  have he : {v : Fin (n+1) → Ω | ∃ i : Fin (n+1), (i.removeNth v,v i) ∈ E} =
      ⋃ i, B i := by ext v; simp [B]
  change ρ.real _ ≤ _
  rw [he]
  calc
    _ ≤ ∑ i, ρ.real (B i) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _i : Fin (n+1), C := Finset.sum_le_sum (fun i _ => hs i)
    _ = _ := by simp

end EllipsoidFitting
