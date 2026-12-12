import proof.bounded_product_integration

/-!
# Pair refresh

This module collects the following parts, each in its own section:

- `pair_refresh_probability`
- `pair_refresh_integral_probability`
-/

/-! ## `pair_refresh_probability` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

/-- Refresh precisely the two specified coordinates of a finite product. -/
def refreshPair (w : Fin d→Ω) (a b : Fin d) (x y : Ω) : Fin d→Ω:=
  Function.update (Function.update w a x) b y

theorem measurable_refreshPair (w : Fin d→Ω) (a b : Fin d) :
    Measurable (fun p : Ω×Ω=>refreshPair w a b p.1 p.2) := by
  have hf : Measurable (fun p : Ω×Ω=>Function.update w a p.1):=
    (measurable_update_pair a).comp (measurable_const.prodMk measurable_fst)
  exact (measurable_update_pair b).comp (hf.prodMk measurable_snd)

/-- Two fresh product coordinates may be averaged into any bounded
measurable statistic, including a bad-event indicator. -/
theorem integral_pi_refreshPair (f : (Fin d→Ω)→ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀w,|f w|≤ B) (a b : Fin d) :
    (∫w,f w ∂Measure.pi (fun _ : Fin d=>μ))=
      ∫w,∫x,∫y,f (refreshPair w a b x y) ∂μ ∂μ ∂Measure.pi (fun _ : Fin d=>μ) := by
  let fm : (Fin d→Ω)→ℝ:=fun w=>∫y,f (Function.update w b y) ∂μ
  have hp : Measurable (fun p : (Fin d→Ω)×Ω=>f (Function.update p.1 b p.2)):=
    hf.comp (measurable_update_pair b)
  have hfm : Measurable fm:=hp.stronglyMeasurable.integral_prod_right'.measurable
  have hfmb (w : Fin d→Ω) : |fm w|≤ B:=
    integral_abs_le_bound (μ:=μ) (hp.comp (measurable_const.prodMk measurable_id)) (fun _=>hB _)
  calc
    _=∫w,fm w ∂Measure.pi (fun _ : Fin d=>μ):=integral_pi_refresh f hf hB b
    _=_:=integral_pi_refresh fm hfm hfmb a

/-- A uniform two-fresh-coordinate indicator bound controls the original
product probability. The rest of the coordinates are arbitrary. -/
theorem pi_probability_le_of_refreshPair_indicator {B : Set (Fin d→Ω)}
    (hB : MeasurableSet B) (a b : Fin d) {C : ℝ}
    (hfiber : ∀w,(∫x,∫y,B.indicator (fun _=>1) (refreshPair w a b x y) ∂μ ∂μ)≤ C) :
    (Measure.pi (fun _ : Fin d=>μ)) B≤ ENNReal.ofReal C := by
  let f : (Fin d→Ω)→ℝ:=B.indicator (fun _=>1)
  have hf : Measurable f:=measurable_const.indicator hB
  have hfb (w : Fin d→Ω) : |f w|≤1:=by
    by_cases hw : w∈B <;> simp [f,hw]
  have hfn (w : Fin d→Ω) : 0≤ f w:=by
    by_cases hw : w∈B <;> simp [f,hw]
  have hint : (∫w,f w ∂Measure.pi (fun _ : Fin d=>μ))≤ C := by
    rw [integral_pi_refreshPair f hf hfb a b]
    exact (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>integral_nonneg (fun _=>hfn _))))
      (integrable_const C) (Filter.Eventually.of_forall hfiber)).trans_eq (by simp)
  calc
    _≤ ENNReal.ofReal (∫w,f w ∂Measure.pi (fun _ : Fin d=>μ)):=
      (integrable_bounded hf hfb).measure_le_integral (Filter.Eventually.of_forall hfn)
        (fun w hw=>by simp [f,hw])
    _≤_:=ENNReal.ofReal_le_ofReal hint

/-- A conditional tail under the genuine two-column product law transfers
to the full sample, without an unbounded-function refresh theorem. -/
theorem pi_probability_le_of_refreshPair_fiber {B : Set (Fin d→Ω)}
    (hB : MeasurableSet B) (a b : Fin d) {C : ℝ} (hC : 0≤ C)
    (hfiber : ∀w,(μ.prod μ) {p : Ω×Ω|refreshPair w a b p.1 p.2∈B}≤ ENNReal.ofReal C) :
    (Measure.pi (fun _ : Fin d=>μ)) B≤ ENNReal.ofReal C := by
  apply pi_probability_le_of_refreshPair_indicator hB a b
  intro w
  let S : Set (Ω×Ω):={p|refreshPair w a b p.1 p.2∈B}
  let f : (Fin d→Ω)→ℝ:=B.indicator (fun _=>1)
  have hu:=measurable_refreshPair w a b
  have hS : MeasurableSet S:=hB.preimage hu
  have hf : Measurable f:=measurable_const.indicator hB
  have hfb (p : Ω×Ω) : |f (refreshPair w a b p.1 p.2)|≤1:=by
    by_cases hp : refreshPair w a b p.1 p.2∈B <;> simp [f,hp]
  have hint : Integrable (fun p : Ω×Ω=>f (refreshPair w a b p.1 p.2)) (μ.prod μ):=
    integrable_bounded (hf.comp hu) hfb
  have he (p : Ω×Ω) : f (refreshPair w a b p.1 p.2)=S.indicator 1 p:=by
    by_cases hp : refreshPair w a b p.1 p.2∈B <;> simp [f,S,hp]
  calc
    _=∫p : Ω×Ω,f (refreshPair w a b p.1 p.2) ∂μ.prod μ :=(integral_prod _ hint).symm
    _=(μ.prod μ).real S:=by simp_rw [he];exact integral_indicator_one hS
    _≤ C:=by
      have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfiber w)
      simpa only [Measure.real,S,ENNReal.toReal_ofReal hC] using hh

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `pair_refresh_integral_probability` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open RemainingScaffold.ProductVariance
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

/-- The bounded indicator of a refreshed event has exactly the conditional
two-coordinate event probability as its real integral. -/
theorem integral_refreshPair_indicator_eq_measure_real {B : Set (Fin d→Ω)}
    (hB : MeasurableSet B) (a b : Fin d) (w : Fin d→Ω) :
    (∫x,∫y,B.indicator (fun _=>1) (refreshPair w a b x y) ∂μ ∂μ)=
      (μ.prod μ).real {p : Ω×Ω|refreshPair w a b p.1 p.2∈B} := by
  let S : Set (Ω×Ω):={p|refreshPair w a b p.1 p.2∈B}
  let f : (Fin d→Ω)→ℝ:=B.indicator (fun _=>1)
  have hu:=measurable_refreshPair w a b
  have hS : MeasurableSet S:=hB.preimage hu
  have hf : Measurable f:=measurable_const.indicator hB
  have hfb (p : Ω×Ω) : |f (refreshPair w a b p.1 p.2)|≤1:=by
    by_cases hp : refreshPair w a b p.1 p.2∈B <;> simp [f,hp]
  have hint : Integrable (fun p : Ω×Ω=>f (refreshPair w a b p.1 p.2)) (μ.prod μ):=
    integrable_bounded (hf.comp hu) hfb
  have he (p : Ω×Ω) : f (refreshPair w a b p.1 p.2)=S.indicator 1 p:=by
    by_cases hp : refreshPair w a b p.1 p.2∈B <;> simp [f,S,hp]
  calc
    _=∫p : Ω×Ω,f (refreshPair w a b p.1 p.2) ∂μ.prod μ :=(integral_prod _ hint).symm
    _=(μ.prod μ).real S:=by simp_rw [he];exact integral_indicator_one hS

/-- Conditional indicator bounds may retain an integrable function of the
other coordinates; only its original product expectation is paid. -/
theorem pi_probability_le_integral_of_refreshPair_indicator {B : Set (Fin d→Ω)}
    (hB : MeasurableSet B) (a b : Fin d) (g : (Fin d→Ω)→ℝ)
    (hg : Integrable g (Measure.pi (fun _ : Fin d=>μ)))
    (hfiber : ∀w,(∫x,∫y,B.indicator (fun _=>1) (refreshPair w a b x y) ∂μ ∂μ)≤ g w) :
    (Measure.pi (fun _ : Fin d=>μ)) B≤
      ENNReal.ofReal (∫w,g w ∂Measure.pi (fun _ : Fin d=>μ)) := by
  let f : (Fin d→Ω)→ℝ:=B.indicator (fun _=>1)
  have hf : Measurable f:=measurable_const.indicator hB
  have hfb (w : Fin d→Ω) : |f w|≤1:=by
    by_cases hw : w∈B <;> simp [f,hw]
  have hfn (w : Fin d→Ω) : 0≤ f w:=by
    by_cases hw : w∈B <;> simp [f,hw]
  have hint : (∫w,f w ∂Measure.pi (fun _ : Fin d=>μ))≤
      ∫w,g w ∂Measure.pi (fun _ : Fin d=>μ) := by
    rw [integral_pi_refreshPair f hf hfb a b]
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>integral_nonneg (fun _=>hfn _))))
      hg (Filter.Eventually.of_forall hfiber)
  calc
    _≤ ENNReal.ofReal (∫w,f w ∂Measure.pi (fun _ : Fin d=>μ)):=
      (integrable_bounded hf hfb).measure_le_integral (Filter.Eventually.of_forall hfn)
        (fun w hw=>by simp [f,hw])
    _≤_:=ENNReal.ofReal_le_ofReal hint

theorem pi_probability_le_integral_of_refreshPair_fiber {B : Set (Fin d→Ω)}
    (hB : MeasurableSet B) (a b : Fin d) (g : (Fin d→Ω)→ℝ)
    (hg : Integrable g (Measure.pi (fun _ : Fin d=>μ))) (hgn : ∀w,0≤ g w)
    (hfiber : ∀w,(μ.prod μ) {p : Ω×Ω|refreshPair w a b p.1 p.2∈B}≤ ENNReal.ofReal (g w)) :
    (Measure.pi (fun _ : Fin d=>μ)) B≤
      ENNReal.ofReal (∫w,g w ∂Measure.pi (fun _ : Fin d=>μ)) := by
  apply pi_probability_le_integral_of_refreshPair_indicator hB a b g hg
  intro w
  rw [integral_refreshPair_indicator_eq_measure_real hB a b w]
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfiber w)
  simpa only [Measure.real,ENNReal.toReal_ofReal (hgn w)] using hh

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
