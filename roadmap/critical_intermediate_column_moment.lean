import proof.polynomial.vertical.endpoint

/-! On a fixed exterior column sample, the eighth moment of a quadratic
Gaussian probe controls its maximum over the active columns at a cost of
d^(1/4). The exterior sample needs only its original second-moment budget. -/

open MeasureTheory Matrix Filter Topology Polynomial
open scoped Classical BigOperators NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Graph.GaussianFixedChaos GaussianMehler GaussianLinearHilbertMoment GaussianCreationMoment
  GaussianProductQuadratic PhysicalColumnLeverage GaussianPolynomialEnergy HorizontalSpaceSupport
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients Quantitative.polynomialWitness
  RadialRowDecoupling CompressedLiftGram.PolynomialDiagonal
open private energy mean eigen derivative_energy from graph.gaussian.fixed_chaos_fourth

variable {d m : ℕ}

private theorem fixed_chaos_eighth (hd : 0< d) (n : ℕ) {I : Type} [Fintype I] (P : I → MvPolynomial (Fin m) ℝ) (hP : ∀a,P a∈chaosSubmodule d n) :
    (∫x,(∑a,(MvPolynomial.eval x (P a))^2)^4 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      ((32:ℝ)^4)^n*(∫x,∑a,(MvPolynomial.eval x (P a))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)^4 := by
  suffices h : energy d P 4≤((32:ℝ)^4)^n*energy d P 1^4 by
    change (∫x,MvPolynomial.eval x ((∑a,P a^2)^4) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)≤
      ((32:ℝ)^4)^n*(∫x,MvPolynomial.eval x ((∑a,P a^2)^1) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)^4 at h
    simpa only [map_pow,map_sum,pow_one] using h
  induction n generalizing I with
  | zero =>
    have hh (i : I) (x : Fin m → ℝ) : MvPolynomial.eval x (P i)=MvPolynomial.eval 0 (P i) := by
      rw [VerticalLongNormalOccupied.eq_C_eval_of_mem_chaos_zero d (P i) (hP i) 0,MvPolynomial.eval_C,MvPolynomial.eval_C]
    simp only [energy,mean,LinearMap.coe_mk,AddHom.coe_mk,map_pow,map_sum,pow_one,hh,integral_const,probReal_univ,one_smul,pow_zero,one_mul,le_refl]
  | succ n ih =>
    let N := (n+1:ℝ)
    let D := fun z : Fin m × I => MvPolynomial.pderiv z.1 (P z.2)
    let F := fun r a => MvPolynomial.pderiv r (P a)
    have hF r a : F r a∈chaosSubmodule d n := pderiv_mem_chaosSubmodule d (n+1) _ (hP a) r
    have hD := ih D (fun z => hF z.1 z.2)
    have he r : divergencePolynomial d F r=N • P r := by simpa only [N,Nat.cast_add,Nat.cast_one,divergencePolynomial,F] using eigen d (n+1) _ (hP r)
    have h := integral_divergenceEnergy_pow_le d n F hF 4
    have hleft (x : Fin m → ℝ) : MvPolynomial.eval x (divergenceEnergyPolynomial d F)^4=
        N^8*MvPolynomial.eval x ((∑a,P a^2)^4) := by
      simp only [eval_divergenceEnergyPolynomial,he,MvPolynomial.smul_eval,mul_pow,←Finset.mul_sum,map_pow,map_sum];ring
    have hright (x : Fin m → ℝ) : MvPolynomial.eval x (fieldEnergyPolynomial F)^4=
        MvPolynomial.eval x ((∑a,D a^2)^4) := by simp only [D,F,eval_fieldEnergyPolynomial,map_pow,map_sum,Fintype.sum_prod_type];rw [Finset.sum_comm]
    simp_rw [hleft,hright] at h
    rw [integral_const_mul] at h
    change N^8*energy d P 4≤(8*(4:ℝ)*N/d)^4*energy d D 4 at h
    have hG := derivative_energy hd (n+1) P hP
    simp only [Nat.cast_add,Nat.cast_one] at hG
    change (d:ℝ)⁻¹*energy d D 1=N*energy d P 1 at hG
    have hmul := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (8*(4:ℝ)*N/d)^4)
    have hmain := h.trans hmul
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have hN : 0< N := by dsimp [N];positivity
    have hEq : (8*(4:ℝ)*N/d)^4*(((32:ℝ)^4)^n*energy d D 1^4)=N^8*(((32:ℝ)^4)^(n+1)*energy d P 1^4) := by
      have ee : energy d D 1=d*(N*energy d P 1) := by rw [←hG];field_simp
      rw [ee,pow_succ];field_simp;ring
    exact le_of_mul_le_mul_left (hmain.trans_eq hEq) (pow_pos hN _)

/-- Eighth moments of quadratic forms give the fourth energy moment with
a dimension-independent constant for all matrices of output coordinates. -/
theorem column_quadratic_probe_eighth {I : Type} [Fintype I] (hd : 0< d) (A : I → Mat m) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let e := fun x => ∑r,(centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A r) x)^2
    Integrable (fun x=>e x^4) μ ∧ (∫x,e x^4 ∂μ)≤1024^4*(∫x,e x ∂μ)^4 := by
  intro μ e
  let P := fun r => centeredPoly d (A r)
  have hE (x) : e x=MvPolynomial.eval x (∑r,(P r)^2) := by simp [e,P,centeredPoly_eval]
  refine ⟨?_,?_⟩
  · apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((∑r,(P r)^2)^4)).congr
    exact .of_forall fun x => by change MvPolynomial.eval x _ = (e x)^4;rw [hE,map_pow]
  · have h := fixed_chaos_eighth hd 2 P (fun _ => centered_mem d _)
    rw [show ((32:ℝ)^4)^2 = 1024^4 by norm_num] at h
    simpa only [P,e,centeredPoly_eval] using h

private noncomputable def fourthMajorant {J : Type} [Fintype J] (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) :=
  Real.sqrt (activeEnergyMajorant (fun x => e x^2) w)

private theorem le_fourthMajorant {J : Type} [Fintype J] (e : (Fin m → ℝ) → ℝ) (w : J → Fin m → ℝ) (i : J) :
    e (w i) ≤ fourthMajorant e w :=
  Real.le_sqrt_of_sq_le (le_activeEnergyMajorant (fun x => e x^2) w i)

private theorem fourthMajorant_mean {J : Type} [Fintype J] {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ]
    (e : (Fin m → ℝ) → ℝ) (he : Measurable e) (h4 : Integrable (fun x => e x^4) μ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (h8 : (∫x,e x^4 ∂μ) ≤ C^4*B^4) :
    let η := Measure.pi (fun _ : J => μ)
    Integrable (@fourthMajorant m J _ e) η ∧
      (∫w,fourthMajorant e w ∂η) ≤ Real.sqrt (Real.sqrt (Fintype.card J))*C*B := by
  intro η
  let f := @fourthMajorant m J _ e
  let g := @activeEnergyMajorant m J _ (fun x => e x^2)
  have hh := activeEnergyMajorant_mean (J:=J) (fun x => e x^2) (he.pow_const 2)
    (by simpa only [← pow_mul] using h4) (C^2) (B^2) (sq_nonneg _) (sq_nonneg _)
    (by simpa only [← pow_mul] using h8)
  have hg0 (w) : 0 ≤ g w := Real.sqrt_nonneg _
  have hsq (w) : f w^2=g w := Real.sq_sqrt (hg0 w)
  have hi : Integrable f η := by
    apply ((integrable_const (1:ℝ)).add hh.1).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hh.1.aestronglyMeasurable
    · apply Eventually.of_forall
      intro w
      change |Real.sqrt (g w)| ≤ 1+g w
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [sq_nonneg (Real.sqrt (g w)-1),Real.sq_sqrt (hg0 w)]
  have hcs := RemainingScaffold.GaussianRidgeMoments.integral_mul_sq_le f (fun _=>1)
    (show Integrable (fun w => f w^2) η by simpa only [hsq] using hh.1)
    (integrable_const _) (by simpa only [mul_one] using hi)
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,hsq] at hcs
  refine ⟨hi,le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) (hcs.trans (hh.2.trans_eq ?_))⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]

private theorem passive_fourth_mean {J : Type} [Fintype J] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SigmaFinite ν]
    {μ : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ] (e : Ω → (Fin m → ℝ) → ℝ)
    (he : Measurable (Function.uncurry e)) (B : Ω → ℝ) (hB : Integrable B ν)
    (C : ℝ) (hC : 0≤ C) (hn : ∀t,0≤ B t)
    (hi : ∀t, Integrable (fun x=>e t x^4) μ) (hf : ∀t,(∫x,e t x^4 ∂μ)≤ C^4*(B t)^4) :
    let η := Measure.pi (fun _ : J => μ)
    let Z := fun z : Ω × (J → Fin m → ℝ) => fourthMajorant (e z.1) z.2
    Integrable Z (ν.prod η) ∧ (∫z,Z z ∂ν.prod η) ≤ (Real.sqrt (Real.sqrt (Fintype.card J))*C)*∫t,B t ∂ν := by
  intro η Z
  have hm : Measurable Z := by
    apply Real.continuous_sqrt.measurable.comp
    apply Real.continuous_sqrt.measurable.comp
    apply Finset.measurable_sum
    intro i _
    exact (he.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).pow_const 2 |>.pow_const 2
  have hx (t : Ω) := fourthMajorant_mean (J:=J) (e t) (he.comp (measurable_const.prodMk measurable_id))
    (hi t) C (B t) hC (hn t) (hf t)
  have h0 (z) : 0≤ Z z := Real.sqrt_nonneg _
  have hout := (hB.const_mul (Real.sqrt (Real.sqrt (Fintype.card J))*C)).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg fun w => h0 (t,w))];exact (hx t).2)
  have hZ : Integrable Z (ν.prod η) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (h0 _)] using And.intro (Filter.Eventually.of_forall fun t => (hx t).1) hout
  refine ⟨hZ,?_⟩
  rw [integral_prod Z hZ]
  exact (integral_mono hout (hB.const_mul _) fun t => (hx t).2).trans_eq (integral_const_mul _ _)

private theorem mask_fourth_mean (M : Fin d → Bool)
    (e : (Exterior M → Fin m → ℝ) → (Fin m → ℝ) → ℝ) (he : Measurable (Function.uncurry e))
    (B : (Exterior M → Fin m → ℝ) → ℝ) (C : ℝ) (hC : 0≤ C) (hB : ∀t,0≤ B t)
    (hi : Integrable B (Measure.pi fun _ : Exterior M => iidGaussian (Fin m) (d:ℝ≥0)⁻¹))
    (h2 : ∀t,Integrable (fun x=>e t x^4) (iidGaussian (Fin m) (d:ℝ≥0)⁻¹))
    (h4 : ∀t,(∫x,e t x^4 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)≤ C^4*(B t)^4) :
    let Z := fun v : Fin m → Fin d → ℝ => fourthMajorant
      (e (fun i r => v r i)) (fun (i : Interior M) r => v r i)
    Integrable Z (gaussianSample d m) ∧ (∫v,Z v ∂gaussianSample d m) ≤
      Real.sqrt (Real.sqrt d)*C*∫t,B t ∂(Measure.pi fun _ : Exterior M => iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
  intro Z
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let ν := Measure.pi (fun _ : Exterior M => μ)
  let η := Measure.pi (fun _ : Interior M => μ)
  let X := fun z : (Exterior M → Fin m → ℝ) × (Interior M → Fin m → ℝ) => fourthMajorant (e z.1) z.2
  let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => Fin m → ℝ) (fun i => M i=false)
  let ψ := (sampleColumnTranspose d m).trans φ
  have hp : MeasurePreserving ψ (gaussianSample d m) (ν.prod η) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => μ) (fun i => M i=false)).comp
      (measurePreserving_sampleColumnTranspose d m)
  obtain ⟨hI,hbound⟩ := passive_fourth_mean (J:=Interior M) ν e he B hi C hC hB h2 h4
  have hZ : Z = fun v => X (ψ v) := rfl
  rw [hZ]
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hI,?_⟩
  rw [hp.integral_comp']
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hB)
  apply mul_le_mul_of_nonneg_right _ hC
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  exact_mod_cast (Fintype.card_subtype_le (fun i : Fin d => ¬M i=false)).trans_eq (Fintype.card_fin d)

private theorem original_mask_fourth (hd : 0< d) (M : Fin d → Bool)
    (Q : (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m)
    (hm : ∀s r,Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q z.1 z.2 s r))
    (hlocal : ∀v w,(∀i,M i=false → ∀r,v r i=w r i) → Q v=Q w)
    (hq : ∀v,∃A : (Fin m × Fin m) → Mat m, ∀x r s,Q v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A (r,s)) x)
    (hi : Integrable (fun v => ∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) (gaussianSample d m)) :
    let Z := fun v : Fin m → Fin d → ℝ => fourthMajorant (fun x => receiverMass (Q v x))
      (fun (i : Interior M) r => v r i)
    Integrable Z (gaussianSample d m) ∧ (∫v,Z v ∂gaussianSample d m) ≤
      Real.sqrt (Real.sqrt d)*1024*∫v,(∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m := by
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
  have hmoment t : Integrable (fun x=>e t x^4) μ ∧ (∫x,e t x^4 ∂μ)≤1024^4*(B t)^4 := by
    obtain ⟨A,hA⟩ := hq (lift t)
    have hh (x) : e t x=∑rs : Fin m × Fin m,centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A rs) x ^2 := by
      simp only [e,receiverMass,hA,Fintype.sum_prod_type]
    simpa only [B,hh] using column_quadratic_probe_eighth hd A
  obtain ⟨hZ,hM⟩ := mask_fourth_mean M e hem B 1024 (by norm_num)
    (fun t => integral_nonneg fun x => by dsimp only [e,receiverMass];positivity) hBi
    (fun t => (hmoment t).1) (fun t => (hmoment t).2)
  have hsource : (∫t,B t ∂ν)=∫v,(∫x,receiverMass (Q v x) ∂μ) ∂gaussianSample d m := by
    have hB' : AEStronglyMeasurable B (Measure.map env (gaussianSample d m)) := by rw [hE.map_eq];exact hBi.aestronglyMeasurable
    rw [←hE.map_eq,integral_map hE.measurable.aemeasurable hB']
    simp only [B,e,heq]
  rw [hsource] at hM
  change Integrable (fun v => fourthMajorant (e (env v)) (fun (i : Interior M) r=>v r i)) _ at hZ
  change (∫v,fourthMajorant (e (env v)) (fun (i : Interior M) r=>v r i) ∂_)≤_ at hM
  simpa only [Z,e,heq] using And.intro hZ hM

/-- Taking conditional eighth moments of the quadratic probe costs only
the fourth root of the number of columns in the simultaneous coefficient estimate. -/
theorem masked_coefficient_fourth_failure (hd : 0< d) (H : FramedCombination) {p U : ℝ} (hp : 0< p) (hu : p≤1)
    (Q : (Fin d → Bool) → (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m)
    (h : MaskedCoefficientEstimate H p U Q) {ρ : ℝ} (hρ : 0<ρ) :
    gaussianSample d m {v | ¬∀i,receiverMass (sourceSquareCoefficient H v i-
      (d:ℝ)⁻¹ • ∑j,sourceSquareCoefficient H v j) ≤ ρ} ≤
        ENNReal.ofReal (4*(p^2)⁻¹^2*(Real.sqrt (Real.sqrt d)*1024*U)/ρ) := by
  let Z := fun M (v : Fin m → Fin d → ℝ) => fourthMajorant (fun x => receiverMass (Q M v x))
    (fun (i : Interior M) r => v r i)
  let W := fun v => ∑M,maskMass p M*Z M v
  have hZ M : Integrable (Z M) (gaussianSample d m) ∧ (∫v,Z M v ∂gaussianSample d m) ≤ Real.sqrt (Real.sqrt d)*1024*U := by
    obtain ⟨hi,he⟩ := original_mask_fourth hd M (Q M) (h.measurable M) (h.exterior M) (h.quadratic M) (h.integrable M)
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left (h.energy M) (by positivity))⟩
  have hWi : Integrable W (gaussianSample d m) := integrable_finsetSum _ fun M _ => (hZ M).1.const_mul _
  have hW : (∫v,W v ∂gaussianSample d m)≤ Real.sqrt (Real.sqrt d)*1024*U := by
    rw [show (∫v,W v ∂gaussianSample d m)=_ from integral_finsetSum _ (fun M _ => (hZ M).1.const_mul (maskMass p M))]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hZ M).2 (maskMass_nonneg hp.le hu M)).trans_eq (by rw [←Finset.sum_mul,maskMass_sum,one_mul])
  have hpoint (v : Fin m → Fin d → ℝ) (i : Fin d) :
      receiverMass (sourceSquareCoefficient H v i-(d:ℝ)⁻¹ • ∑j,sourceSquareCoefficient H v j)≤4*(p^2)⁻¹^2*W v := by
    let Y := fun M (j : Fin d) (a : Fin m × Fin m) => Q M v (fun r=>v r j) a.2 a.1
    have hq M j (hj : M j=true) : (∑a,(Y M j a)^2) ≤ Z M v := by
      have hle := le_fourthMajorant (fun x=>receiverMass (Q M v x))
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


end EllipsoidFitting.Roadmap.VerticalPolynomial
