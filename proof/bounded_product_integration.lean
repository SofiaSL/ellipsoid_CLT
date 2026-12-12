import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Compact

/-!
# Bounded product integration

This module collects the following parts, each in its own section:

- `product_variance`: Finite-product Efron–Stein variance and integration after refreshing one coordinate.
- `bounded_product_integration`
-/

/-! ## `product_variance` -/

section

/-!
# Finite-product Efron–Stein variance and integration after refreshing one coordinate.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_bounded {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB x))

theorem integral_abs_le_bound {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  calc
    _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, B ∂μ := integral_mono (integrable_bounded hf hB).abs
      (integrable_const _) hB
    _ = _ := by simp

theorem integrable_bounded_sq {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable (fun x => (f x)^2) μ := by
  apply integrable_bounded (hf.pow_const 2)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

theorem memLp_bounded {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB x))

theorem mean_sq_le_integral_sq (f : Ω → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have h := variance_nonneg f μ
  rw [variance_eq_sub (memLp_bounded (μ:=μ) hf hB)] at h
  exact sub_nonneg.mp h

theorem integral_variance_le_sub_const (f : Ω → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (c : ℝ) :
    (∫ x, (f x)^2 ∂μ) - (∫ x,f x ∂μ)^2 ≤ ∫ x,(f x-c)^2 ∂μ := by
  have h := variance_le_expectation_sq (μ:=μ) ((hf.sub_const c).aestronglyMeasurable)
  rw [variance_sub_const hf.aestronglyMeasurable c,
    variance_eq_sub (memLp_bounded (μ:=μ) hf hB)] at h
  exact h

theorem cons_measurePreserving (n : ℕ) :
    MeasurePreserving (fun p : Ω × (Fin n → Ω) => Fin.cons p.1 p.2)
      (μ.prod (Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin (n+1) => μ)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Fin.zero_succAbove,Equiv.coe_fn_mk,cast_eq] using h

theorem integral_pi_succ {n : ℕ} (f : (Fin (n+1) → Ω) → ℝ)
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x,f x ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ t,∫ x,f (Fin.cons x t) ∂μ ∂Measure.pi (fun _ : Fin n => μ) := by
  have hmp := cons_measurePreserving (μ:=μ) n
  have hi := hmp.integrable_comp_of_integrable (integrable_bounded hf hB)
  calc
    _ = ∫ p : Ω × (Fin n → Ω), f (Fin.cons p.1 p.2)
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) :=
      by
        have he := integral_map (μ:=μ.prod (Measure.pi (fun _ : Fin n => μ)))
          hmp.measurable.aemeasurable hf.aestronglyMeasurable
        rw [hmp.map_eq] at he
        exact he
    _ = _ := integral_prod_symm _ hi

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem variance_pi_le_deleted (n : ℕ) :
    ∀ (f : (Fin n → Ω) → ℝ) (g : Fin n → (Fin n → Ω) → ℝ),
      Measurable f → (∀ i, Measurable (g i)) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, |f x| ≤ B) → (∀ i x, |g i x| ≤ B) →
      (∀ i x z, g i (Function.update x i z)=g i x) →
      (∫ x,(f x)^2 ∂Measure.pi (fun _ : Fin n => μ)) -
          (∫ x,f x ∂Measure.pi (fun _ : Fin n => μ))^2 ≤
        ∑ i, ∫ x,(f x-g i x)^2 ∂Measure.pi (fun _ : Fin n => μ) := by
  induction n with
  | zero =>
    intro f g hf hg B hB hfb hgb hdel
    let x0 : Fin 0 → Ω := fun i => Fin.elim0 i
    have he : f=fun _ => f x0 := funext (fun x => congrArg f (Subsingleton.elim x x0))
    rw [he]
    simp
  | succ n ih =>
    intro f g hf hg B hB hfb hgb hdel
    let ν := Measure.pi (fun _ : Fin n => μ)
    let η := Measure.pi (fun _ : Fin (n+1) => μ)
    let fm : (Fin n → Ω) → ℝ := fun t => ∫ x,f (Fin.cons x t) ∂μ
    let gm : Fin n → (Fin n → Ω) → ℝ := fun i t => ∫ x,g i.succ (Fin.cons x t) ∂μ
    let fs : (Fin n → Ω) → ℝ := fun t => ∫ x,(f (Fin.cons x t))^2 ∂μ
    have hcons := (cons_measurePreserving (μ:=μ) n).measurable
    have hfprod : Measurable (fun p : Ω × (Fin n → Ω) => f (Fin.cons p.1 p.2)) := hf.comp hcons
    have hgprod (i : Fin (n+1)) : Measurable
        (fun p : Ω × (Fin n → Ω) => g i (Fin.cons p.1 p.2)) := (hg i).comp hcons
    have hfsec (t : Fin n → Ω) : Measurable (fun x => f (Fin.cons x t)) :=
      hfprod.comp (measurable_id.prodMk measurable_const)
    have hgsec (i : Fin (n+1)) (t : Fin n → Ω) : Measurable
        (fun x => g i (Fin.cons x t)) :=
      (hgprod i).comp (measurable_id.prodMk measurable_const)
    have hfm : Measurable fm := hfprod.stronglyMeasurable.integral_prod_left'.measurable
    have hgm (i : Fin n) : Measurable (gm i) :=
      (hgprod i.succ).stronglyMeasurable.integral_prod_left'.measurable
    have hfs : Measurable fs := (hfprod.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
    have hfmb (t : Fin n → Ω) : |fm t| ≤ B :=
      integral_abs_le_bound (μ:=μ) (hfsec t) (fun x => hfb _)
    have hgmb (i : Fin n) (t : Fin n → Ω) : |gm i t| ≤ B :=
      integral_abs_le_bound (μ:=μ) (hgsec i.succ t) (fun x => hgb _ _)
    have hfsb (t : Fin n → Ω) : |fs t| ≤ B^2 := by
      apply integral_abs_le_bound (μ:=μ) ((hfsec t).pow_const 2)
      intro x
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfb (Fin.cons x t)) 2
    have hgm_del (i : Fin n) (t : Fin n → Ω) (z : Ω) :
        gm i (Function.update t i z)=gm i t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simpa only [Fin.cons_update] using hdel i.succ (Fin.cons x t) z)
    have htail := ih fm gm hfm hgm B hB hfmb hgmb hgm_del
    have hidf : (∫ x,f x ∂η)=(∫ t,fm t ∂ν) := integral_pi_succ f hf hfb
    have hidf2 : (∫ x,(f x)^2 ∂η)=(∫ t,fs t ∂ν) :=
      integral_pi_succ (fun x => (f x)^2) (hf.pow_const 2) (fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2)
    have hdiffb (i : Fin (n+1)) (x : Fin (n+1) → Ω) : |f x-g i x| ≤ 2*B := by
      exact (abs_sub _ _).trans ((add_le_add (hfb x) (hgb i x)).trans_eq (by ring))
    have hdiff2b (i : Fin (n+1)) (x : Fin (n+1) → Ω) :
        |(f x-g i x)^2| ≤ (2*B)^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdiffb i x) 2
    have hdi (i : Fin (n+1)) : Integrable
        (fun p : Ω × (Fin n → Ω) => (f (Fin.cons p.1 p.2)-g i (Fin.cons p.1 p.2))^2)
        (μ.prod ν) :=
      integrable_bounded_sq (μ:=μ.prod ν) (hfprod.sub (hgprod i))
        (fun p => hdiffb i (Fin.cons p.1 p.2))
    have hfirst : (∫ t, fs t-(fm t)^2 ∂ν) ≤ ∫ x,(f x-g 0 x)^2 ∂η := by
      let z0 : Ω := Classical.choice (inferInstance : Nonempty Ω)
      have hpoint (t : Fin n → Ω) : fs t-(fm t)^2 ≤
          ∫ x,(f (Fin.cons x t)-g 0 (Fin.cons x t))^2 ∂μ := by
        have he (x : Ω) : g 0 (Fin.cons x t)=g 0 (Fin.cons z0 t) := by
          simpa only [Fin.update_cons_zero] using hdel 0 (Fin.cons z0 t) x
        calc
          _ ≤ ∫ x,(f (Fin.cons x t)-g 0 (Fin.cons z0 t))^2 ∂μ :=
            integral_variance_le_sub_const _ (hfsec t) (fun x => hfb _) _
          _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun x => by rw [he x]))
      calc
        _ ≤ ∫ t,∫ x,(f (Fin.cons x t)-g 0 (Fin.cons x t))^2 ∂μ ∂ν :=
          integral_mono ((integrable_bounded (μ:=ν) hfs hfsb).sub
            (integrable_bounded_sq (μ:=ν) hfm hfmb)) (hdi 0).integral_prod_right hpoint
        _ = _ := (integral_pi_succ (fun x => (f x-g 0 x)^2)
          ((hf.sub (hg 0)).pow_const 2) (hdiff2b 0)).symm
    have hJ (i : Fin n) : (∫ t,(fm t-gm i t)^2 ∂ν) ≤
        ∫ x,(f x-g i.succ x)^2 ∂η := by
      have hmb (t : Fin n → Ω) : |fm t-gm i t| ≤ 2*B :=
        (abs_sub _ _).trans ((add_le_add (hfmb t) (hgmb i t)).trans_eq (by ring))
      have hpoint (t : Fin n → Ω) : (fm t-gm i t)^2 ≤
          ∫ x,(f (Fin.cons x t)-g i.succ (Fin.cons x t))^2 ∂μ := by
        have he : fm t-gm i t = ∫ x,
            (f (Fin.cons x t)-g i.succ (Fin.cons x t)) ∂μ :=
          (integral_sub (integrable_bounded (μ:=μ) (hfsec t) (fun x => hfb _))
            (integrable_bounded (μ:=μ) (hgsec i.succ t) (fun x => hgb _ _))).symm
        rw [he]
        exact mean_sq_le_integral_sq _ ((hfsec t).sub (hgsec i.succ t))
          (fun x => hdiffb i.succ _)
      calc
        _ ≤ ∫ t,∫ x,(f (Fin.cons x t)-g i.succ (Fin.cons x t))^2 ∂μ ∂ν :=
          integral_mono (integrable_bounded_sq (μ:=ν) (hfm.sub (hgm i)) hmb)
            (hdi i.succ).integral_prod_right hpoint
        _ = _ := (integral_pi_succ (fun x => (f x-g i.succ x)^2)
          ((hf.sub (hg i.succ)).pow_const 2) (hdiff2b i.succ)).symm
    change (∫ x,(f x)^2 ∂η)-(∫ x,f x ∂η)^2 ≤ _
    rw [hidf2,hidf,Fin.sum_univ_succ]
    have he : (∫ t,fs t ∂ν)-(∫ t,fm t ∂ν)^2 =
        (∫ t,fs t-(fm t)^2 ∂ν) +
          ((∫ t,(fm t)^2 ∂ν)-(∫ t,fm t ∂ν)^2) := by
      rw [integral_sub (integrable_bounded (μ:=ν) hfs hfsb)
        (integrable_bounded_sq (μ:=ν) hfm hfmb)]
      ring
    rw [he]
    exact add_le_add hfirst (htail.trans (Finset.sum_le_sum (fun i _ => hJ i)))

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem insertNth_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun p : Ω × (Fin n → Ω) => i.insertNth p.1 p.2)
      (μ.prod (Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin (n+1) => μ)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,cast_eq] using h

theorem integral_pi_insertNth {n : ℕ} (f : (Fin (n+1) → Ω) → ℝ)
    (hf : Measurable f) {B : ℝ} (hB : ∀ x,|f x| ≤ B) (i : Fin (n+1)) :
    (∫ x,f x ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ t,∫ z,f (i.insertNth z t) ∂μ ∂Measure.pi (fun _ : Fin n => μ) := by
  have hmp := insertNth_measurePreserving (μ:=μ) i
  have hi := hmp.integrable_comp_of_integrable (integrable_bounded hf hB)
  calc
    _ = ∫ p : Ω × (Fin n → Ω),f (i.insertNth p.1 p.2)
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
      have he := integral_map (μ:=μ.prod (Measure.pi (fun _ : Fin n => μ)))
        hmp.measurable.aemeasurable hf.aestronglyMeasurable
      rw [hmp.map_eq] at he
      exact he
    _ = _ := integral_prod_symm _ hi

theorem measurable_update_pair {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (fun p : (Fin n → Ω) × Ω => p.2))
  · simpa only [Function.update_of_ne hj,Function.comp_def] using
      ((measurable_pi_apply j).comp measurable_fst :
        Measurable (fun p : (Fin n → Ω) × Ω => p.1 j))

theorem integral_pi_refresh {n : ℕ} (f : (Fin n → Ω) → ℝ)
    (hf : Measurable f) {B : ℝ} (hB : ∀ x,|f x| ≤ B) (i : Fin n) :
    (∫ x,f x ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ x,∫ z,f (Function.update x i z) ∂μ ∂Measure.pi (fun _ : Fin n => μ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let fm := fun x : Fin (n+1) → Ω => ∫ z,f (Function.update x i z) ∂μ
    have hprod : Measurable (fun p : (Fin (n+1) → Ω) × Ω => f (Function.update p.1 i p.2)) :=
      hf.comp (measurable_update_pair i)
    have hfm : Measurable fm := hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hfmb (x : Fin (n+1) → Ω) : |fm x| ≤ B :=
      integral_abs_le_bound (μ:=μ) (hprod.comp (measurable_const.prodMk measurable_id))
        (fun z => hB _)
    change (∫ x,f x ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ x,fm x ∂Measure.pi (fun _ : Fin (n+1) => μ)
    rw [integral_pi_insertNth f hf hB i,integral_pi_insertNth fm hfm hfmb i]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by
      dsimp only [fm]
      simp only [Fin.update_insertNth,integral_const,probReal_univ,one_smul])

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

end

/-! ## `bounded_product_integration` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {Ω : Type*} {m : ℕ}

/-- A continuous statistic of finitely many bounded scalar coordinates
has a uniform bound, independently of the measure on the original sample. -/
theorem bounded_scalar_comp_exists_bound (ζ : Ω → ℝ) {B : ℝ}
    (hζ : ∀x,|ζ x|≤ B) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F) :
    ∃C : ℝ, 0≤ C ∧ ∀x : Fin m → Ω, |F (fun i=>ζ (x i))|≤ C := by
  let K : Set (Fin m → ℝ) := Set.Icc (fun _=>-B) (fun _=>B)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨C,hC⟩ := hK.bddAbove_image hF.abs.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x=>?_⟩
  apply le_trans _ (le_max_left _ _)
  apply hC
  refine ⟨fun i=>ζ (x i),?_,rfl⟩
  exact ⟨fun i=>(abs_le.mp (hζ (x i))).1,fun i=>(abs_le.mp (hζ (x i))).2⟩

theorem measurable_scalar_comp [MeasurableSpace Ω] {ζ : Ω → ℝ} (hζ : Measurable ζ)
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    Measurable (fun x : Fin m → Ω=>F (fun i=>ζ (x i))) :=
  hF.measurable.comp (measurable_pi_iff.mpr (fun i=>hζ.comp (measurable_pi_apply i)))

theorem integrable_bounded_scalar_comp [MeasurableSpace Ω] {ζ : Ω → ℝ} (hζ : Measurable ζ) {B : ℝ}
    (hB : ∀x,|ζ x|≤ B) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    (ν : Measure (Fin m → Ω)) [IsFiniteMeasure ν] :
    Integrable (fun x : Fin m → Ω=>F (fun i=>ζ (x i))) ν := by
  obtain ⟨C,-,hC⟩ := bounded_scalar_comp_exists_bound ζ hB F hF
  exact Integrable.of_bound (measurable_scalar_comp hζ hF).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hC x))

theorem bounded_weight_scalar_comp_exists_bound (ζ : Ω → ℝ) {B : ℝ}
    (hζ : ∀x,|ζ x|≤ B) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F)
    (η : (Fin m → Ω) → ℝ) {D : ℝ} (hη : ∀x,|η x|≤ D) :
    ∃C : ℝ, 0≤ C ∧ ∀x : Fin m → Ω, |η x*F (fun i=>ζ (x i))|≤ C := by
  obtain ⟨C,hC0,hC⟩ := bounded_scalar_comp_exists_bound ζ hζ F hF
  refine ⟨|D| * C,mul_nonneg (abs_nonneg _) hC0,fun x=>?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hη x).trans (le_abs_self _)) (hC x) (abs_nonneg _) (abs_nonneg _)

/-- The weight need only be measurable and bounded; it need not be a
continuous function of the scalar coordinates. -/
theorem integrable_bounded_weight_scalar_comp [MeasurableSpace Ω] {ζ : Ω → ℝ} (hζ : Measurable ζ) {B : ℝ}
    (hB : ∀x,|ζ x|≤ B) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    {η : (Fin m → Ω) → ℝ} (hη : Measurable η) {D : ℝ} (hD : ∀x,|η x|≤ D)
    (ν : Measure (Fin m → Ω)) [IsFiniteMeasure ν] :
    Integrable (fun x : Fin m → Ω=>η x*F (fun i=>ζ (x i))) ν := by
  obtain ⟨C,-,hC⟩ := bounded_weight_scalar_comp_exists_bound ζ hB F hF η hD
  exact Integrable.of_bound (hη.mul (measurable_scalar_comp hζ hF)).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hC x))

theorem scalar_comp_update (ζ : Ω → ℝ) (x : Fin m → Ω) (i : Fin m) (z : Ω) :
    (fun j=>ζ (Function.update x i z j))=Function.update (fun j=>ζ (x j)) i (ζ z) := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hji]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_bounded_scalar_comp_refresh {ζ : Ω → ℝ} (hζ : Measurable ζ) {B : ℝ}
    (hB : ∀x,|ζ x|≤ B) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) (i : Fin m) :
    (∫x : Fin m → Ω,F (fun j=>ζ (x j)) ∂Measure.pi (fun _ : Fin m=>μ))=
      ∫x : Fin m → Ω,∫z : Ω,F (Function.update (fun j=>ζ (x j)) i (ζ z))
        ∂μ ∂Measure.pi (fun _ : Fin m=>μ) := by
  obtain ⟨C,-,hC⟩ := bounded_scalar_comp_exists_bound ζ hB F hF
  have hh := ProductVariance.integral_pi_refresh (μ:=μ)
    (fun x : Fin m → Ω=>F (fun j=>ζ (x j))) (measurable_scalar_comp hζ hF) hC i
  simpa only [scalar_comp_update] using hh

theorem integral_bounded_coordinate_weight_scalar_comp_refresh
    {ζ η : Ω → ℝ} (hζ : Measurable ζ) (hη : Measurable η) {B D : ℝ}
    (hB : ∀x,|ζ x|≤ B) (hD : ∀x,|η x|≤ D)
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) (i : Fin m) :
    (∫x : Fin m → Ω,η (x i)*F (fun j=>ζ (x j)) ∂Measure.pi (fun _ : Fin m=>μ))=
      ∫x : Fin m → Ω,∫z : Ω,η z*F (Function.update (fun j=>ζ (x j)) i (ζ z))
        ∂μ ∂Measure.pi (fun _ : Fin m=>μ) := by
  obtain ⟨C,-,hC⟩ := bounded_weight_scalar_comp_exists_bound ζ hB F hF
    (fun x : Fin m → Ω=>η (x i)) (fun x=>hD (x i))
  have hm := (hη.comp (measurable_pi_apply i)).mul (measurable_scalar_comp hζ hF)
  have hh := ProductVariance.integral_pi_refresh (μ:=μ)
    (fun x : Fin m → Ω=>η (x i)*F (fun j=>ζ (x j))) hm hC i
  simpa only [scalar_comp_update,Function.update_self] using hh

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end
