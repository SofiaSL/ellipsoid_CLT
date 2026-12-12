import proof.seed.trace_bound
import graph.vertical.physical.feature_moments
import graph.trace.free
import graph.polynomial.vertical.column_influence
import graph.polynomial.vertical.column_bias_opening
import graph.polynomial.vertical.canonical_mask
import graph.polynomial.vertical.centered_pair_energy

/-!
# Masked coefficient bound

This module collects the following parts, each in its own section:

- `fresh_column_pin`: A physical-column pin on independent active Gaussian rows
- `masked_column_probe`: Testing a common quadratic tensor on all active Gaussian columns
- `masked_column_transfer`: Physical-column mask tests on the original normalized Gaussian sample
- `masked_coefficient_bound`: Uniform centered coefficient bound from the Gaussian exterior response
-/

/-! ## `fresh_column_pin` -/

section

/-! # A physical-column pin on independent active Gaussian rows -/
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne RemainingScaffold RemainingScaffold.GaussianRidgeMoments
  GaussianProductQuadratic PhysicalReceiverMoments
variable {d m : ℕ}

noncomputable def activePinRow (A : Mat d) (i : Fin d) (r : Fin m) (v : Fin m → Fin d → ℝ) :=
  centeredSquareCoordinate v (r,i)*(v r ⬝ᵥ (A *ᵥ v r))

private theorem activeQuadratic_poly (A : Mat d) (r : Fin m) : IsPolyFn (fun v => v r ⬝ᵥ (A *ᵥ v r)) := by
  simp only [Matrix.mulVec,dotProduct]
  exact IsPolyFn.sum _ fun i _ => (IsPolyFn.coord r i).mul (IsPolyFn.sum _ fun j _ =>
    (IsPolyFn.const _).mul (IsPolyFn.coord r j))

theorem activePinRow_poly (A : Mat d) (i : Fin d) (r : Fin m) : IsPolyFn (activePinRow A i r) :=
  (centeredSquareCoordinate_isPolyFn (r,i)).mul (activeQuadratic_poly A r)

/-- The pin and the active quadratic have zero covariance for every
individual column, including after conditioning on an off-diagonal source. -/
theorem activePinRow_mean (A : Mat d) (hA : ∀a,A a a=0) (i : Fin d) (r : Fin m) :
    (∫v,activePinRow A i r v ∂gaussianSample d m)=0 := by
  let μ := gaussianSample d m
  let f (a b : Fin d) (v : Fin m → Fin d → ℝ) := centeredSquareCoordinate v (r,i)*(v r a*v r b)
  have hi a b : Integrable (f a b) μ :=
    ((centeredSquareCoordinate_isPolyFn (r,i)).mul ((IsPolyFn.coord r a).mul (IsPolyFn.coord r b))).integrable
  have he (v : Fin m → Fin d → ℝ) : activePinRow A i r v=∑a,∑b,A a b*f a b v := by
    simp only [activePinRow,Matrix.mulVec,dotProduct,Finset.mul_sum,f]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (hi a b).const_mul (A a b))]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ (fun b _ => (hi a b).const_mul (A a b))]
  apply Finset.sum_eq_zero
  intro b _
  rw [integral_const_mul]
  by_cases hab : a=b
  · subst b;rw [hA,zero_mul]
  · rw [show (∫v,f a b v ∂μ)=0 from integral_centeredSquareCoordinate_mul_pair (r,i) (r,a) (r,b)
        (fun h => hab (congrArg Prod.snd h)),mul_zero]

private theorem activePinRow_even (A : Mat d) (hs : A.IsSymm) (ht : A.trace=0)
    (i : Fin d) (r : Fin m) (q : ℕ) :
    (∫v,(activePinRow A i r v)^(2*q) ∂gaussianSample d m) ≤
      (8*(q:ℝ))^(4*q)*((d:ℝ)⁻¹)^(4*q)*(frobInner A A)^q := by
  let J : Mat d := diagonal (Pi.single i (1:ℝ))
  let ν := (d:ℝ≥0)⁻¹
  let μ := gaussianSample d m
  let C := (8*(q:ℝ))^(4*q)*((d:ℝ)⁻¹)^(4*q)
  let u := fun v : Fin m → Fin d → ℝ => centeredSquareCoordinate v (r,i)
  let w := fun v : Fin m → Fin d → ℝ => v r ⬝ᵥ (A *ᵥ v r)
  have hJ (x : Fin d → ℝ) : centeredQuadraticVariance ν J x=x i^2-(d:ℝ)⁻¹ := by
    simp [J,centeredQuadraticVariance,Matrix.mulVec_diagonal,Matrix.trace_diagonal,dotProduct,
      Pi.single_apply,ν,ite_mul,mul_ite,pow_two]
  have hF : frobInner J J=1 := by simp [J,frobInner_eq_sum,Matrix.diagonal_apply,Pi.single_apply]
  have hsJ : J.IsSymm := Matrix.isSymm_diagonal _
  have hp (X : Mat d) (hX : X.IsSymm) :
      (∫v : Fin m → Fin d → ℝ,(centeredQuadraticVariance ν X (v r))^(4*q) ∂μ) ≤ C*(frobInner X X)^(2*q) := by
    let g := fun x : Fin d → ℝ => (centeredQuadraticVariance ν X x)^(4*q)
    have hmp : MeasurePreserving (fun v : Fin m → Fin d → ℝ => v r) (gaussianSample d m) (gaussianPoint d) :=
      measurePreserving_eval (fun _ : Fin m => gaussianPoint d) r
    have hg : Continuous g := by unfold g centeredQuadraticVariance;fun_prop
    change (∫v,g (v r) ∂gaussianSample d m)≤_
    have he := integral_map (μ:=gaussianSample d m) hmp.measurable.aemeasurable hg.aestronglyMeasurable
    rw [hmp.map_eq] at he
    rw [←he]
    rw [show gaussianPoint d=GaussianLinearHilbertMoment.iidGaussian (Fin d) (d:ℝ≥0)⁻¹ from rfl]
    have h := integral_abs_centeredQuadraticVariance_even_le ν X hX (2*q)
    simp only [pow_abs_two_mul] at h
    simpa only [C,g,ν,NNReal.coe_inv,NNReal.coe_natCast,
      ←Nat.mul_assoc,show 2*2=4 by decide,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,show (4:ℝ)*2=8 by norm_num] using h
  have hu4 : (∫v,u v^(4*q) ∂μ) ≤ C := by
    simpa only [u,centeredSquareCoordinate,one_div,hJ,hF,one_pow,mul_one] using hp J hsJ
  have hw4 : (∫v,w v^(4*q) ∂μ) ≤ C*(frobInner A A)^(2*q) := by
    simpa only [w,centeredQuadraticVariance,ht,mul_zero,sub_zero] using hp A hs
  have huP : IsPolyFn u := centeredSquareCoordinate_isPolyFn _
  have hwP : IsPolyFn w := activeQuadratic_poly A r
  have hq1 (a : ℝ) : (a^(2*q))^2=a^(4*q) := by rw [←pow_mul];congr 1;omega
  have hf1 := ((huP.pow (2*q)).pow 2).integrable
  have hf2 := ((hwP.pow (2*q)).pow 2).integrable
  have hcs := integral_mul_sq_le (fun v => u v^(2*q)) (fun v => w v^(2*q)) hf1 hf2
    ((huP.pow (2*q)).mul (hwP.pow (2*q))).integrable
  simp_rw [hq1] at hcs
  have hC : 0≤ C := by dsimp only [C];positivity
  have hz : 0≤∫v,w v^(4*q) ∂μ := integral_nonneg fun v => by rw [show 4*q=2*(2*q) by omega,pow_mul];positivity
  have H := hcs.trans (mul_le_mul hu4 hw4 hz hC)
  have he : C*(C*(frobInner A A)^(2*q))=(C*(frobInner A A)^q)^2 := by rw [Nat.mul_comm 2 q,pow_mul];ring
  rw [he] at H
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (mul_nonneg hC (pow_nonneg (frobInner_self_nonneg _) _))
  simpa only [activePinRow,u,w,mul_pow] using H

/-- Actual centered pin of a fixed off-diagonal matrix measured on a set
of independent Gaussian rows. The bound is uniform in the physical column. -/
theorem activePin_fourth (A : Mat d) (hs : A.IsSymm) (hA : ∀i,A i i=0) (i : Fin d) (U : Finset (Fin m)) :
    (∫v,(∑r∈U,activePinRow A i r v)^4 ∂gaussianSample d m) ≤
      16^8*((U.card:ℝ)*((d:ℝ)⁻¹)^4*frobInner A A)^2 := by
  have ht : A.trace=0 := Finset.sum_eq_zero fun j _ => hA j
  let Y := activePinRow A i (m:=m)
  let τ := ((d:ℝ)⁻¹)^4*frobInner A A
  have hτ : 0≤τ := mul_nonneg (by positivity) (frobInner_self_nonneg _)
  have hm (r : Fin m) : Measurable (Y r) := (activePinRow_poly A i r).continuous.measurable
  have hInd : iIndepFun Y (gaussianSample d m) := by
    let f := fun x : Fin d → ℝ => (x i^2-1/(d:ℝ))*(x ⬝ᵥ (A *ᵥ x))
    exact iIndepFun_pi (X:=fun _ : Fin m => f) (fun _ => (by dsimp only [f];fun_prop : Continuous f).aemeasurable)
  have hsums (s : Finset (Fin m)) (k : ℕ) :
      Integrable (fun v => (∑r∈s,Y r v)^k) (gaussianSample d m) :=
    ((IsPolyFn.sum s (fun r _ => activePinRow_poly A i r)).pow k).integrable
  have h2 (r : Fin m) : (∫v,(Y r v)^2 ∂gaussianSample d m)≤8^4*τ := by
    have he := activePinRow_even A hs ht i r 1
    simpa only [Y,τ,Nat.mul_one,Nat.cast_one,mul_one,pow_one,mul_assoc] using he
  have h4 (r : Fin m) : (∫v,(Y r v)^4 ∂gaussianSample d m)≤16^8*τ^2 := by
    apply (activePinRow_even A hs ht i r 2).trans_eq
    dsimp only [τ]
    norm_num
    ring
  have h := integral_finset_sum_moments_le hInd hm hsums
    (fun r k => ((activePinRow_poly A i r).pow k).integrable)
    (by norm_num : (0:ℝ)≤8^4) (by norm_num : 3*((8:ℝ)^4)^2≤16^8) (σ:=fun _ => τ)
    (fun _ => hτ) (activePinRow_mean A hA i) h2 h4 U
  simpa only [Finset.sum_const,nsmul_eq_mul,τ,mul_assoc] using h.2.2

/-- Fourth-moment budget for testing all physical columns on the same rows. -/
theorem activePin_all_columns (A : Mat d) (hs : A.IsSymm) (hA : ∀i,A i i=0) (U : Finset (Fin m)) :
    (∫v,∑i : Fin d,(∑r∈U,activePinRow A i r v)^4 ∂gaussianSample d m) ≤
      (d:ℝ)*16^8*((U.card:ℝ)*((d:ℝ)⁻¹)^4*frobInner A A)^2 := by
  rw [integral_finsetSum _ (fun i _ => ((IsPolyFn.sum U (fun r _ => activePinRow_poly A i r)).pow 4).integrable)]
  apply (Finset.sum_le_sum (fun i _ => activePin_fourth A hs hA i U)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

/-- The squared ℓ⁴ norm controls the square of each physical column pin. -/
noncomputable def activePinL4Sq (A : Mat d) (U : Finset (Fin m)) (v : Fin m → Fin d → ℝ) : ℝ :=
  Real.sqrt (∑i : Fin d,(∑r∈U,activePinRow A i r v)^4)

theorem activePinL4Sq_integrable (A : Mat d) (U : Finset (Fin m)) :
    Integrable (activePinL4Sq A U) (gaussianSample d m) := by
  let f := fun v : Fin m → Fin d → ℝ => ∑i : Fin d,(∑r∈U,activePinRow A i r v)^4
  have hp : IsPolyFn f := IsPolyFn.sum _ fun i _ => (IsPolyFn.sum U (fun r _ => activePinRow_poly A i r)).pow 4
  have h0 (v) : 0≤ f v := Finset.sum_nonneg fun _ _ => by positivity
  refine ((integrable_const (1:ℝ)).add hp.integrable).mono'
    ((Real.continuous_sqrt.comp hp.continuous).aestronglyMeasurable) (.of_forall fun v => ?_)
  change |Real.sqrt (f v)|≤1+f v
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith only [sq_nonneg (Real.sqrt (f v)-1),Real.sq_sqrt (h0 v)]

theorem activePinL4Sq_mean (A : Mat d) (hs : A.IsSymm) (hA : ∀i,A i i=0) (U : Finset (Fin m)) :
    (∫v,activePinL4Sq A U v ∂gaussianSample d m) ≤
      Real.sqrt d*16^4*(U.card:ℝ)*((d:ℝ)⁻¹)^4*frobInner A A := by
  let μ := gaussianSample d m
  let f := activePinL4Sq A U
  let P := fun v : Fin m → Fin d → ℝ => ∑i : Fin d,(∑r∈U,activePinRow A i r v)^4
  have hf (v) : (f v)^2=P v := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  have hp : IsPolyFn P := IsPolyFn.sum _ fun i _ => (IsPolyFn.sum U (fun r _ => activePinRow_poly A i r)).pow 4
  have hi : Integrable (fun v => (f v)^2) μ := by simp_rw [hf];exact hp.integrable
  have h1 : Integrable (fun v => f v*1) μ := by simp only [mul_one];exact activePinL4Sq_integrable A U
  have hcs := integral_mul_sq_le f (fun _ => 1) hi (integrable_const _) h1
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,hf] at hcs
  have hF := activePin_all_columns A hs hA U
  have hA0 := frobInner_self_nonneg A
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  apply hcs.trans (hF.trans_eq ?_)
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

/-- Independently sampled passive matrices require only their second
Frobenius moment. The bound tests all active rows and physical columns. -/
theorem passive_activePinL4Sq_mean {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SigmaFinite ν]
    (Y : Ω → Mat d) (hY : Measurable Y) (hs : ∀t,(Y t).IsSymm) (hdiag : ∀t i,Y t i i=0)
    (he : Integrable (fun t => frobInner (Y t) (Y t)) ν) (U : Finset (Fin m)) :
    let μ := gaussianSample d m
    let C := Real.sqrt d*16^4*(U.card:ℝ)*((d:ℝ)⁻¹)^4
    let X := fun x : Ω × (Fin m → Fin d → ℝ) => activePinL4Sq (Y x.1) U x.2
    Integrable X (ν.prod μ) ∧ (∫x,X x ∂ν.prod μ) ≤ C*∫t,frobInner (Y t) (Y t) ∂ν := by
  intro μ C X
  have hμ : SigmaFinite μ := by dsimp only [μ];infer_instance
  have hC : 0≤ C := by dsimp only [C];positivity
  have hx : Measurable X := by
    dsimp only [X,activePinL4Sq,activePinRow,centeredSquareCoordinate,Matrix.mulVec,dotProduct]
    apply Real.continuous_sqrt.measurable.comp
    apply Finset.measurable_sum
    intro i _
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro r _
    apply Measurable.fun_mul (by fun_prop)
    apply Finset.measurable_sum
    intro j _
    apply Measurable.fun_mul (by fun_prop)
    exact Finset.measurable_sum _ fun k _ =>
      ((hY.eval_matrix (i:=j) (j:=k)).comp measurable_fst).fun_mul (by fun_prop)
  have hb (t : Ω) : (∫v,X (t,v) ∂μ)≤ C*frobInner (Y t) (Y t) := activePinL4Sq_mean (Y t) (hs t) (hdiag t) U
  have h0 (x) : 0≤ X x := Real.sqrt_nonneg _
  have ht := (he.const_mul C).mono' hx.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg fun v => h0 (t,v))];exact hb t)
  have hi : Integrable X (ν.prod μ) := by
    apply (integrable_prod_iff hx.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (h0 _)] using
      And.intro (.of_forall (fun t => activePinL4Sq_integrable (Y t) U)) ht
  refine ⟨hi,?_⟩
  rw [integral_prod X hi]
  exact (integral_mono ht (he.const_mul C) hb).trans_eq (integral_const_mul _ _)

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `masked_column_probe` -/

section

/-! # Testing a common quadratic tensor on all active Gaussian columns -/

open Matrix MeasureTheory
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment GaussianCreationMoment GaussianProductQuadratic
  CompressedLiftGram.PolynomialDiagonal
variable {d m : ℕ} {J : Type} [Fintype J]

/-- The squared norm of each active response is bounded by this single statistic. -/
noncomputable def activeEnergyMajorant (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) :=
  Real.sqrt (∑i,e (w i)^2)

theorem le_activeEnergyMajorant (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) (i : J) :
    e (w i)≤ activeEnergyMajorant e w := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f:=fun j => e (w j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem activeEnergyMajorant_mean {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ]
    (e : (Fin m → ℝ) → ℝ) (he : Measurable e) (h2 : Integrable (fun x => e x^2) μ)
    (C B : ℝ) (hC : 0≤ C) (hB : 0≤ B) (h4 : (∫x,e x^2 ∂μ)≤ C^2*B^2) :
    let η := Measure.pi (fun _ : J => μ)
    Integrable (@activeEnergyMajorant m J _ e) η ∧
      (∫w,activeEnergyMajorant e w ∂η) ≤ Real.sqrt (Fintype.card J)*C*B := by
  intro η
  let f := @activeEnergyMajorant m J _ e
  let S := fun w : J → Fin m → ℝ => ∑i,e (w i)^2
  have hS : Integrable S η := integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : J => μ) i).integrable_comp_of_integrable h2
  have hSn (w) : 0≤ S w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf (w) : (f w)^2=S w := Real.sq_sqrt (hSn w)
  have hi : Integrable f η := by
    apply ((integrable_const (1:ℝ)).add hS).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hS.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro w
      change |Real.sqrt (S w)| ≤ 1+S w
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [sq_nonneg (Real.sqrt (S w)-1),Real.sq_sqrt (hSn w)]
  refine ⟨hi,?_⟩
  have hcs := RemainingScaffold.GaussianRidgeMoments.integral_mul_sq_le f (fun _=>1)
    (show Integrable (fun w=>f w^2) η by simpa only [hf] using hS) (integrable_const _)
    (by simpa only [mul_one] using hi)
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,hf] at hcs
  have hsum : (∫w,S w ∂η)=(Fintype.card J:ℝ)*∫x,e x^2 ∂μ := by
    simp only [S]
    rw [integral_finsetSum _ (fun i _ =>
      (by
        have h := (measurePreserving_eval (fun _ : J => μ) i).integrable_comp_of_integrable h2
        simpa only [Function.comp_def] using h))]
    have hmap (i : J) : (∫w : J → Fin m → ℝ,e (w i)^2 ∂η)=∫x,e x^2 ∂μ := by
      have hp := measurePreserving_eval (fun _ : J => μ) i
      calc _ = ∫x,e x^2 ∂Measure.map (Function.eval i) η :=
              (integral_map (μ:=η) (f:=fun x => e x^2) hp.measurable.aemeasurable ((he.pow_const 2).aestronglyMeasurable)).symm
           _ = _ := by rw [show Measure.map _ η=μ from hp.map_eq]
    simp only [hmap,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  apply hcs.trans
  rw [hsum,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Fintype.card J))).trans_eq (by ring)

/-- The random exterior only needs an integrable second-moment budget. -/
theorem passive_activeEnergyMajorant_mean {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SigmaFinite ν]
    {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ] (e : Ω → (Fin m → ℝ) → ℝ)
    (he : Measurable (Function.uncurry e)) (B : Ω → ℝ) (hB : Integrable B ν)
    (C : ℝ) (hC : 0≤ C) (hn : ∀t,0≤ B t)
    (hi : ∀t, Integrable (fun x=>e t x^2) μ) (hf : ∀t,(∫x,e t x^2 ∂μ)≤ C^2*(B t)^2) :
    let η := Measure.pi (fun _ : J => μ)
    let Z := fun z : Ω × (J → Fin m → ℝ) => activeEnergyMajorant (e z.1) z.2
    Integrable Z (ν.prod η) ∧ (∫z,Z z ∂ν.prod η) ≤ (Real.sqrt (Fintype.card J)*C)*∫t,B t ∂ν := by
  intro η Z
  have hm : Measurable Z := by
    apply Real.continuous_sqrt.measurable.comp
    apply Finset.measurable_sum
    intro i _
    exact (he.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).pow_const 2
  have hx (t : Ω) := activeEnergyMajorant_mean (J:=J) (e t) (he.comp (measurable_const.prodMk measurable_id))
    (hi t) C (B t) hC (hn t) (hf t)
  have h0 (z) : 0≤ Z z := Real.sqrt_nonneg _
  have hout := (hB.const_mul (Real.sqrt (Fintype.card J)*C)).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg fun w => h0 (t,w))];exact (hx t).2)
  have hZ : Integrable Z (ν.prod η) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (h0 _)] using And.intro (Filter.Eventually.of_forall fun t => (hx t).1) hout
  refine ⟨hZ,?_⟩
  rw [integral_prod Z hZ]
  exact (integral_mono hout (hB.const_mul _) fun t => (hx t).2).trans_eq (integral_const_mul _ _)

/-- Hilbert-valued centered quadratic probes have a dimension-independent
fourth-to-second moment bound, including for a matrix-valued response. -/
theorem column_quadratic_probe_moments {I : Type} [Fintype I] (hd : 0< d) (A : I → Mat m) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let e := fun x => ∑r,(centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A r) x)^2
    Integrable (fun x=>e x^2) μ ∧ (∫x,e x^2 ∂μ)≤256^2*(∫x,e x ∂μ)^2 := by
  intro μ e
  let P := fun r => centeredPoly d (A r)
  have hE (x) : e x=MvPolynomial.eval x (∑r,(P r)^2) := by simp [e,P,centeredPoly_eval]
  refine ⟨?_,?_⟩
  · apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((∑r,(P r)^2)^2)).congr
    exact .of_forall fun x => by change MvPolynomial.eval x _ = (e x)^2;rw [hE,map_pow]
  · simpa only [P,e,centeredPoly_eval] using GaussianFixedChaos.fourth hd 2 P (fun _ => centered_mem d _)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `masked_column_transfer` -/

section

/-! # Physical-column mask tests on the original normalized Gaussian sample -/

open Matrix MeasureTheory
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment
variable {d m : ℕ}

abbrev Exterior (M : Fin d → Bool) := {i : Fin d // M i=false}
abbrev Interior (M : Fin d → Bool) := {i : Fin d // ¬M i=false}

/-- Inside a physical mask all probes share the exterior sample, and each
interior column retains the original variance. -/
theorem mask_energy_mean (M : Fin d → Bool)
    (e : (Exterior M → Fin m → ℝ) → (Fin m → ℝ) → ℝ) (he : Measurable (Function.uncurry e))
    (B : (Exterior M → Fin m → ℝ) → ℝ) (C : ℝ) (hC : 0≤ C) (hB : ∀t,0≤ B t)
    (hi : Integrable B (Measure.pi fun _ : Exterior M => iidGaussian (Fin m) (d:ℝ≥0)⁻¹))
    (h2 : ∀t,Integrable (fun x=>e t x^2) (iidGaussian (Fin m) (d:ℝ≥0)⁻¹))
    (h4 : ∀t,(∫x,e t x^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)≤ C^2*(B t)^2) :
    let Z := fun v : Fin m → Fin d → ℝ => activeEnergyMajorant
      (e (fun i r => v r i)) (fun (i : Interior M) r => v r i)
    Integrable Z (gaussianSample d m) ∧ (∫v,Z v ∂gaussianSample d m) ≤
      Real.sqrt d*C*∫t,B t ∂(Measure.pi fun _ : Exterior M => iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
  intro Z
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let ν := Measure.pi (fun _ : Exterior M => μ)
  let η := Measure.pi (fun _ : Interior M => μ)
  let X := fun z : (Exterior M → Fin m → ℝ) × (Interior M → Fin m → ℝ) => activeEnergyMajorant (e z.1) z.2
  let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => Fin m → ℝ) (fun i => M i=false)
  let ψ := (sampleColumnTranspose d m).trans φ
  have hp : MeasurePreserving ψ (gaussianSample d m) (ν.prod η) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => μ) (fun i => M i=false)).comp
      (measurePreserving_sampleColumnTranspose d m)
  obtain ⟨hI,hbound⟩ := passive_activeEnergyMajorant_mean (J:=Interior M) ν e he B hi C hC hB h2 h4
  have hZ : Z = fun v => X (ψ v) := rfl
  rw [hZ]
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hI,?_⟩
  rw [hp.integral_comp']
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hB)
  apply mul_le_mul_of_nonneg_right _ hC
  apply Real.sqrt_le_sqrt
  exact_mod_cast (Fintype.card_subtype_le (fun i : Fin d => ¬M i=false)).trans_eq (Fintype.card_fin d)

private theorem weighted_energy {I A : Type} [Fintype I] [Fintype A]
    (w : I → ℝ) (hw : ∀i,0≤ w i) (hs : ∑i,w i=1) (X : I → A → ℝ) :
    (∑a,(∑i,w i*X i a)^2) ≤ ∑i,w i*(∑a,(X i a)^2) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i a=>w i*X i a^2)]
  apply Finset.sum_le_sum
  intro a _
  let z := ∑i,w i*X i a
  have h : 0≤∑i,w i*(X i a-z)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  simp_rw [show ∀i,w i*(X i a-z)^2=w i*(X i a)^2-(w i*X i a)*(2*z)+w i*z^2 by intro i;ring] at h
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,hs] at h
  change z^2≤_
  change 0≤_ - z*(2*z)+1*z^2 at h
  linarith only [h]

/-- Averaging the pair differences contracts the sum of squared coordinates.
This allows the coefficient tensor to be compared with the same, common
matrix for all physical labels. -/
theorem centered_energy_of_masked_pairs {A : Type} [Fintype A] (hd : 0< d)
    (p : ℝ) (hp : 0< p) (hu : p≤1) (C : Fin d → A → ℝ)
    (Q : (Fin d → Bool) → Fin d → A → ℝ) (W : (Fin d → Bool) → ℝ) (hW : ∀M,0≤ W M)
    (hQ : ∀M i, M i=true → (∑a,(Q M i a)^2)≤ W M)
    (hpair : ∀i j a,C i a-C j a=(p^2)⁻¹*(∑M,RadialRowDecoupling.maskMass p M*
      (if M i=true ∧ M j=true then Q M j a-Q M i a else 0))) (i : Fin d) :
    (∑a,(C i a-(∑j,C j a)/(d:ℝ))^2)≤4*(p^2)⁻¹^2*(∑M,RadialRowDecoupling.maskMass p M*W M) := by
  let s := fun _j : Fin d => (d:ℝ)⁻¹
  let w := @RadialRowDecoupling.maskMass (Fin d) _ p
  let R := fun j M a => if M i=true ∧ M j=true then Q M j a-Q M i a else 0
  have hss : ∑j,s j=1 := by simp [s,hd.ne']
  have hmean (a) : C i a-(∑j,C j a)/(d:ℝ)=∑j,s j*(C i a-C j a) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hss,one_mul,s,div_eq_mul_inv];ring
  have hbound (j M) : (∑a,(R j M a)^2)≤4*W M := by
    by_cases h : M i=true ∧ M j=true
    · simp only [R,h]
      apply (Finset.sum_le_sum fun a _ => (show (Q M j a-Q M i a)^2≤2*((Q M j a)^2+(Q M i a)^2) by nlinarith only [sq_nonneg (Q M j a+Q M i a)])).trans
      rw [←Finset.mul_sum,Finset.sum_add_distrib]
      linarith only [hQ M i h.1,hQ M j h.2]
    · simpa only [R,h,ite_false,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using mul_nonneg (by norm_num : 0≤(4:ℝ)) (hW M)
  have hw := RadialRowDecoupling.maskMass_nonneg (I:=Fin d) hp.le hu
  have hs := RadialRowDecoupling.maskMass_sum (I:=Fin d) p
  have h1 (j) : (∑a,(C i a-C j a)^2)≤4*(p^2)⁻¹^2*(∑M,w M*W M) := by
    simp_rw [hpair,mul_pow,←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (weighted_energy w hw hs (R j)) (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hbound j M) (hw M)) (sq_nonneg _)).trans_eq
    conv_lhs => rw [Finset.sum_congr rfl (fun M _ => show w M*(4*W M)=4*(w M*W M) by ring),←Finset.mul_sum]
    ring
  simp_rw [hmean]
  apply (weighted_energy s (fun _ => inv_nonneg.mpr (Nat.cast_nonneg d)) hss (fun j a => C i a-C j a)).trans
  apply (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (inv_nonneg.mpr (Nat.cast_nonneg d))).trans_eq
  rw [←Finset.sum_mul,hss,one_mul]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `masked_coefficient_bound` -/

section

/-! # Uniform centered coefficient bound from the Gaussian exterior response -/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment GaussianProductQuadratic RadialRowDecoupling ProperRecursion
variable {d m : ℕ}

/-- The L² budget is taken on the original environment and one fresh test
column. No high moment of the exterior environment is required. -/
theorem original_mask_response (hd : 0< d) (M : Fin d → Bool)
    (Q : (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m)
    (hm : ∀s r,Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q z.1 z.2 s r))
    (hlocal : ∀v w,(∀i,M i=false → ∀r,v r i=w r i) → Q v=Q w)
    (hq : ∀v,∃A : (Fin m × Fin m) → Mat m, ∀x r s,Q v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A (r,s)) x)
    (hi : Integrable (fun v => ∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) (gaussianSample d m)) :
    let Z := fun v : Fin m → Fin d → ℝ => activeEnergyMajorant (fun x => receiverMass (Q v x))
      (fun (i : Interior M) r => v r i)
    Integrable Z (gaussianSample d m) ∧ (∫v,Z v ∂gaussianSample d m) ≤
      Real.sqrt d*256*∫v,(∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m := by
  intro Z
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let ν := Measure.pi (fun _ : Exterior M => μ)
  let env := fun v : Fin m → Fin d → ℝ => fun (i : Exterior M) r => v r i
  let lift := fun t : Exterior M → Fin m → ℝ => fun r (i : Fin d) => if h : M i=false then t ⟨i,h⟩ r else 0
  have hmL : Measurable lift := by
    apply Measurable.of_eval;intro r
    apply Measurable.of_eval;intro i
    by_cases h : M i=false
    · have hz : (fun t => lift t r i)=(fun t : Exterior M → Fin m → ℝ => t ⟨i,h⟩ r) := funext fun t=>dite_eq_left h
      rw [hz]
      fun_prop
    · have hz : (fun t => lift t r i)=(fun _ : Exterior M → Fin m → ℝ => (0:ℝ)) := funext fun t=>dite_eq_right h
      rw [hz]
      exact measurable_const
  have hE : MeasurePreserving env (gaussianSample d m) ν := by
    let η := Measure.pi (fun _ : Interior M => μ)
    have ha := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => μ) (fun i => M i=false)
    exact (measurePreserving_fst (μ:=ν) (ν:=η)).comp (ha.comp (measurePreserving_sampleColumnTranspose d m))
  have heq v : Q (lift (env v))=Q v := by
    apply hlocal;intro i hi r;simp only [lift,env,hi,dite_true]
  let e := fun t x => receiverMass (Q (lift t) x)
  have hem : Measurable (Function.uncurry e) := by
    dsimp only [Function.uncurry,e,receiverMass]
    apply Finset.measurable_sum;intro r _
    apply Finset.measurable_sum;intro s _
    exact ((hm s r).comp ((hmL.comp measurable_fst).prodMk measurable_snd)).pow_const 2
  let B := fun t => ∫x,e t x ∂μ
  have hB : Measurable B := hem.stronglyMeasurable.integral_prod_right'.measurable
  have hBi : Integrable B ν := by
    apply (hE.integrable_comp hB.aestronglyMeasurable).mp
    simpa only [Function.comp_def,B,e,heq,μ] using hi
  have hmoment t : Integrable (fun x=>e t x^2) μ ∧ (∫x,e t x^2 ∂μ)≤256^2*(B t)^2 := by
    obtain ⟨A,hA⟩ := hq (lift t)
    have hh (x) : e t x=∑rs : Fin m × Fin m,centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A rs) x ^2 := by
      simp only [e,receiverMass,hA,Fintype.sum_prod_type]
    simpa only [B,hh] using column_quadratic_probe_moments hd A
  obtain ⟨hZ,hM⟩ := mask_energy_mean M e hem B 256 (by norm_num)
    (fun t => integral_nonneg fun x => by dsimp only [e,receiverMass];positivity) hBi
    (fun t => (hmoment t).1) (fun t => (hmoment t).2)
  have hsource : (∫t,B t ∂ν)=∫v,(∫x,receiverMass (Q v x) ∂μ) ∂gaussianSample d m := by
    have hB' : AEStronglyMeasurable B (Measure.map env (gaussianSample d m)) := by rw [hE.map_eq];exact hBi.aestronglyMeasurable
    rw [←hE.map_eq,integral_map hE.measurable.aemeasurable hB']
    simp only [B,e,heq]
  rw [hsource] at hM
  change Integrable (fun v => activeEnergyMajorant (e (env v)) (fun (i : Interior M) r=>v r i)) _ at hZ
  change (∫v,activeEnergyMajorant (e (env v)) (fun (i : Interior M) r=>v r i) ∂_)≤_ at hM
  simpa only [Z,e,heq] using And.intro hZ hM

/-- Common conditional quadratic responses that reconstruct every pair of
physical-column coefficient differences. The L² budget refers to one fresh
test column at a time. -/
structure MaskedCoefficientEstimate (H : FramedCombination) (p U : ℝ)
    (Q : (Fin d → Bool) → (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m) : Prop where
  measurable : ∀M s r,Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q M z.1 z.2 s r)
  exterior : ∀M v w,(∀i,M i=false → ∀r,v r i=w r i) → Q M v=Q M w
  quadratic : ∀M v,∃A : (Fin m × Fin m) → Mat m,∀x r s,
    Q M v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A (r,s)) x
  integrable : ∀M,Integrable (fun v => ∫x,receiverMass (Q M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) (gaussianSample d m)
  energy : ∀M,(∫v,(∫x,receiverMass (Q M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U
  reconstruct : ∀v i j,i≠j → ∀r s,sourceSquareCoefficient H v i s r-sourceSquareCoefficient H v j s r=
    (p^2)⁻¹*∑M,maskMass p M*(if M i=true ∧ M j=true then
      Q M v (fun a=>v a j) s r-Q M v (fun a=>v a i) s r else 0)

/-- Only the square root of the number of physical columns enters the
maximum. The ambient sample dimension is absent from the prefactor. -/
theorem masked_coefficient_failure (hd : 0< d) (H : FramedCombination) {p U : ℝ} (hp : 0< p) (hu : p≤1)
    (Q : (Fin d → Bool) → (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m)
    (h : MaskedCoefficientEstimate H p U Q) {ρ : ℝ} (hρ : 0<ρ) :
    gaussianSample d m {v | ¬∀i,receiverMass (sourceSquareCoefficient H v i-
      (d:ℝ)⁻¹ • ∑j,sourceSquareCoefficient H v j) ≤ ρ} ≤
        ENNReal.ofReal (4*(p^2)⁻¹^2*(Real.sqrt d*256*U)/ρ) := by
  let Z := fun M (v : Fin m → Fin d → ℝ) => activeEnergyMajorant (fun x => receiverMass (Q M v x))
    (fun (i : Interior M) r => v r i)
  let W := fun v => ∑M,maskMass p M*Z M v
  have hZ M : Integrable (Z M) (gaussianSample d m) ∧ (∫v,Z M v ∂gaussianSample d m) ≤ Real.sqrt d*256*U := by
    obtain ⟨hi,he⟩ := original_mask_response hd M (Q M) (h.measurable M) (h.exterior M) (h.quadratic M) (h.integrable M)
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left (h.energy M) (by positivity))⟩
  have hWi : Integrable W (gaussianSample d m) := integrable_finsetSum _ fun M _ => (hZ M).1.const_mul _
  have hW : (∫v,W v ∂gaussianSample d m)≤ Real.sqrt d*256*U := by
    rw [show (∫v,W v ∂gaussianSample d m)=_ from integral_finsetSum _ (fun M _ => (hZ M).1.const_mul (maskMass p M))]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hZ M).2 (maskMass_nonneg hp.le hu M)).trans_eq (by rw [←Finset.sum_mul,maskMass_sum,one_mul])
  have hpoint (v : Fin m → Fin d → ℝ) (i : Fin d) :
      receiverMass (sourceSquareCoefficient H v i-(d:ℝ)⁻¹ • ∑j,sourceSquareCoefficient H v j)≤4*(p^2)⁻¹^2*W v := by
    let Y := fun M (j : Fin d) (a : Fin m × Fin m) => Q M v (fun r=>v r j) a.2 a.1
    have hq M j (hj : M j=true) : (∑a,(Y M j a)^2) ≤ Z M v := by
      have hle := le_activeEnergyMajorant (fun x=>receiverMass (Q M v x))
        (fun (i : Interior M) r=>v r i) (⟨j,by simp [hj]⟩ : Interior M)
      simpa only [Y,Z,Fintype.sum_prod_type,receiverMass] using hle
    have hh := centered_energy_of_masked_pairs hd p hp hu
      (fun j (a : Fin m × Fin m) => sourceSquareCoefficient H v j a.2 a.1) Y (fun M=>Z M v)
      (fun _ => Real.sqrt_nonneg _) hq (by
        intro a b q
        by_cases hab : a=b
        · subst b;simp [Y]
        · exact h.reconstruct v a b hab q.1 q.2) i
    simpa only [receiverMass,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Fintype.sum_prod_type,
      div_eq_inv_mul,W] using hh
  have hw (v) : 0≤ W v := Finset.sum_nonneg fun M _ => mul_nonneg (maskMass_nonneg hp.le hu M) (Real.sqrt_nonneg _)
  apply (((hWi.const_mul (4*(p^2)⁻¹^2)).div_const ρ).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg (by positivity) (hw v)) hρ.le) (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hρ.le)
  · apply (one_le_div hρ).mpr
    by_contra! hx
    exact hv fun i => (hpoint v i).trans hx.le

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
