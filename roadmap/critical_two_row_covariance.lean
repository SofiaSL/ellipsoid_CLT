import model.invariance
import proof.bounded_product_integration
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

/-- A row-centered function is orthogonal to any test insensitive to this
row. Integrability is assumed only of the actual product on the original law. -/
theorem integral_fresh_mul_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (r : Fin (n+1)) (F B : (Fin (n+1)→Ω)→ℝ)
    (hi : Integrable (fun v => F v*B v) (Measure.pi fun _ => μ))
    (hc : ∀w : Fin n→Ω, (∫x, F (r.insertNth x w) ∂μ)=0)
    (hb : ∀w : Fin n→Ω, ∃ b : ℝ, ∀x, B (r.insertNth x w)=b) :
    (∫v, F v*B v ∂Measure.pi (fun _=>μ))=0 := by
  have mp := Graph.RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=μ) r
  have he := integral_map (μ:=μ.prod (Measure.pi (fun _ : Fin n => μ)))
    mp.measurable.aemeasurable (mp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [mp.map_eq] at he
  apply he.trans
  apply (integral_prod_symm _ (mp.integrable_comp_of_integrable hi)).trans
  change (∫ w, ∫ x, F (r.insertNth x w)*B (r.insertNth x w) ∂μ ∂Measure.pi (fun _ : Fin n => μ))=0
  apply integral_eq_zero_of_ae
  filter_upwards with w
  obtain ⟨b,hb⟩ := hb w
  change (∫ x, F (r.insertNth x w)*B (r.insertNth x w) ∂μ)=0
  simp only [hb,integral_mul_const,hc,zero_mul]

/-- Two row-centered summands have precisely the covariance of their
interactions with the other row. The double-deleted approximation to each
summand is centered in its own row and insensitive to the other. -/
theorem double_deletion_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (i j : Fin (n+1)) (F G U V : (Fin (n+1)→Ω)→ℝ)
    (hF : MemLp F 2 (Measure.pi fun _=>μ)) (hG : MemLp G 2 (Measure.pi fun _=>μ))
    (hU : MemLp U 2 (Measure.pi fun _=>μ)) (hV : MemLp V 2 (Measure.pi fun _=>μ))
    (hcF : ∀w, (∫x, F (i.insertNth x w) ∂μ)=0) (hcG : ∀w, (∫x, G (j.insertNth x w) ∂μ)=0)
    (hcU : ∀w, (∫x, U (i.insertNth x w) ∂μ)=0)
    (hUi : ∀w, ∃u : ℝ, ∀x, U (j.insertNth x w)=u)
    (hVi : ∀w, ∃v : ℝ, ∀x, V (i.insertNth x w)=v) :
    (∫w, F w*G w ∂Measure.pi (fun _=>μ)) =
      ∫w, (F w-U w)*(G w-V w) ∂Measure.pi (fun _=>μ) := by
  let ν := Measure.pi (fun _ : Fin (n+1) => μ)
  have hFV := integral_fresh_mul_zero μ i F V (hF.integrable_mul hV) hcF hVi
  have hGU := integral_fresh_mul_zero μ j G U (hG.integrable_mul hU) hcG hUi
  have hUV := integral_fresh_mul_zero μ i U V (hU.integrable_mul hV) hcU hVi
  have he (w) : (F w-U w)*(G w-V w)=((F w*G w-F w*V w)-G w*U w)+U w*V w := by ring
  have h1 : Integrable (fun w => F w*G w) ν := hF.integrable_mul hG
  have h2 : Integrable (fun w => F w*V w) ν := hF.integrable_mul hV
  have h3 : Integrable (fun w => G w*U w) ν := hG.integrable_mul hU
  have h4 : Integrable (fun w => U w*V w) ν := hU.integrable_mul hV
  have h12 : Integrable (fun w => F w*G w-F w*V w) ν := h1.sub h2
  have h123 : Integrable (fun w => F w*G w-F w*V w-G w*U w) ν := h12.sub h3
  simp_rw [he]
  rw [integral_add h123 h4,integral_sub h12 h3,integral_sub h1 h2,hFV,hGU,hUV]
  ring

/-- Summing the centered row scores only charges their single-row variances
and their changes on deleting a second row. No independence of the original
summands is assumed. -/
theorem centered_sum_second_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} [Fintype ι]
    (F : ι → Ω→ℝ) (U : ι → ι → Ω→ℝ) {A B : ℝ} (hB : 0≤ B)
    (hF : ∀i, MemLp (F i) 2 μ) (hU : ∀i j, i≠j → MemLp (U i j) 2 μ)
    (hdiag : ∀i, (∫x, (F i x)^2 ∂μ)≤ A) (hinter : ∀i j, i≠j→(∫x, (F i x-U i j x)^2 ∂μ)≤ B)
    (hij : ∀i j, i≠j→(∫x,F i x*F j x ∂μ)=(∫x,(F i x-U i j x)*(F j x-U j i x) ∂μ)) :
    (∫x, (∑i, F i x)^2 ∂μ) ≤ (Fintype.card ι:ℝ)*A+(Fintype.card ι:ℝ)^2*B := by
  have hoff {i j : ι} (h : i≠j) : (∫x, F i x*F j x ∂μ)≤ B := by
    rw [hij i j h]
    let p := F i-U i j
    let q := F j-U j i
    have hp := (hF i).sub (hU i j h)
    have hq := (hF j).sub (hU j i h.symm)
    have hn : (∫x, p x*q x ∂μ) ≤ ∫x,(p x^2+q x^2)/2 ∂μ :=
      integral_mono (hp.integrable_mul hq) ((hp.integrable_sq.add hq.integrable_sq).div_const 2)
        (fun x => by nlinarith only [sq_nonneg (p x-q x)])
    rw [integral_div,integral_add hp.integrable_sq hq.integrable_sq] at hn
    change (∫x, p x*q x ∂μ)≤ B
    have h1 : (∫x,p x^2 ∂μ)≤ B := hinter i j h
    have h2 : (∫x,q x^2 ∂μ)≤ B := hinter j i h.symm
    linarith only [hn,h1,h2]
  have hterm (i j : ι) : (∫x,F i x*F j x ∂μ) ≤ (if j=i then A else 0)+B := by
    by_cases h : j=i
    · subst j; simpa only [ite_true,←pow_two] using (hdiag i).trans (le_add_of_nonneg_right hB)
    · simpa only [ite_eq_right h,zero_add] using hoff (Ne.symm h)
  have hprod (i j) : Integrable (fun x => F i x * F j x) μ := (hF i).integrable_mul (hF j)
  simp only [pow_two,Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j)]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => hterm i j).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
