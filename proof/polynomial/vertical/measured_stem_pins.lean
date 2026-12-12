import graph.vertical.used.boundary_words
import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.projected.centered_source
import proof.polynomial.vertical.projected.row_deletion
import proof.polynomial.vertical.fresh.pin
import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.column.pin_modes
import proof.vertical.long_single_initial_root_moment

/-!
# Measured stem pins

This module collects the following parts, each in its own section:

- `hessian_weighted_pin`: Fresh column pins with the exact predecessor Hessian coefficient
- `occupied_receiver`: The true inverse applied to the occupied part of double creation
- `hessian_pin_samples`: Uniform fresh column pins of all proper stems at polynomial degree
- `measured_stem_pins`: Exact decomposition of the measured pin of every unpropagated stem
-/

/-! ## `hessian_weighted_pin` -/

section

/-! # Fresh column pins with the exact predecessor Hessian coefficient -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne
  VerticalLongNormalOccupied VerticalRepeatedRowSplit FreshBoundaryCovariance MPInsertion.GaussianIBP
  VerticalRootPairWick HorizontalSourceMoments VerticalLongFiniteCoefficients VerticalTailVariance
variable {d m : ℕ}

noncomputable def hessianWeighted (d : ℕ) (H : FramedCombination) :=
  weightedSourceCombination (fun τ => rootPairCoefficient τ d) H

private theorem weighted_comp (p : ℝ) (H : FramedCombination) (v : Fin m→ Fin d→ℝ) :
    evaluateFramed v (compensatedFrame p (hessianWeighted d H)) =
      weightedHorizontalEvaluation v (fun τ=>sparseRootWeight p τ.squares*rootPairCoefficient τ d) H := by
  rw [compensatedFrame,hessianWeighted,weightedSourceCombination_compose,evaluate_weightedSourceCombination]

private theorem root_weight_le (d : ℕ) (τ : FramedShape) : |rootPairCoefficient τ d|≤1 := by
  rw [abs_of_nonneg (rootPairCoefficient_nonneg τ d)]
  by_cases h : τ.interior+3≤ d
  · exact rootPairCoefficient_le_one τ h
  · simp [rootPairCoefficient,Nat.sub_eq_zero_of_le (show d≤τ.interior+2 by omega)]

private theorem compensated_stem_symm (H : FramedCombination) (hH : H∈horizontalSpace)
    (p : ℝ) (t : Option ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (compensatedFrame p (hessianWeighted d (sourceMap H t)))).IsSymm := by
  rw [weighted_comp]
  cases t with
  | none =>
    rw [sourceMap_none]
    apply weightedHorizontalEvaluation_isSymm _ _ _ _ hH
    intro τ σ e
    have hh := Fintype.card_congr e.square
    simp only [Fintype.card_fin] at hh
    change τ.squares=σ.squares at hh
    have he := rootBoundaryWeight_transposeIso (d:=d) none τ σ e
    change rootPairCoefficient τ d=rootPairCoefficient σ d at he
    simp only [hh,he]
  | some n =>
    unfold weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sourceShape,Function.comp_def]
    change (∑τ∈H.support,H τ • ((sparseRootWeight p (FramedShape.stem n τ.wrap).squares*rootPairCoefficient (FramedShape.stem n τ.wrap) d) •
      (FramedShape.stem n τ.wrap).toShape.matrix v)).IsSymm
    show (∑τ∈H.support,_)ᵀ=_
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_smul]
    rw [(BipartiteShape.matrix_isSymm _ ((FramedShape.stem n τ.wrap).transposeIso
      (FramedShape.stem_boundarySymmetric n (FramedShape.wrap_boundarySymmetric τ))) v).eq]

theorem hessian_stem_pin_energy_failure {D S : ℕ} (hd : 0< d) {γ B ρ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (t : Option ℕ) (hr : 0<ρ) :
    let H := properHorizontalPolynomial b D f
    let N := D*S+sourceDepthCost t
    gaussianSample d m {v | ¬PinEnergyBound (hessianWeighted d (sourceMap H t)) v ρ} ≤
      ENNReal.ofReal (16^4*2*(D+1:ℝ)^2*B^2*(4*(N+1:ℝ))^2/(Real.sqrt d)/ρ^2) := by
  intro H N
  let p := sparseRootRate N
  let Z := hessianWeighted d (sourceMap H t)
  let M := 2*(D+1:ℝ)^2*B^2*d*(4*(N+1:ℝ))^2
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hsrc (n : ℕ) (hn : n ≤ m) :
      (∫v : Fin n → Fin d → ℝ,frobInner (evaluateFramed v (compensatedFrame p Z))
        (evaluateFramed v (compensatedFrame p Z)) ∂gaussianSample d n)≤ M := by
    have he (v : Fin n → Fin d → ℝ) : evaluateFramed v (compensatedFrame p Z)=
        weightedLevel v t (fun τ => sparseRootWeight p (frameOf t τ).squares*rootPairCoefficient (frameOf t τ) d) H := by
      dsimp only [Z]
      rw [weighted_comp]
      unfold weightedHorizontalEvaluation sourceMap
      rw [Finsupp.linearCombination_mapDomain]
      cases t <;> rfl
    simp_rw [he]
    have hn' := (div_le_div_of_nonneg_right (show (n:ℝ) ≤ (m:ℝ) by exact_mod_cast hn) (sq_nonneg (d:ℝ))).trans hcal
    apply weighted_level_energy hd hγ hu hn' f hf hm b hb t _ (by positivity)
    intro j _ a
    let τ := FramedShape.chain (List.ofFn fun i => Cactus.encode (a i).val)
    have hτ : τ.squares≤ D*S := calc
      _ = ∑i,(a i).val.cost := horizontalChain_squares f j.val a
      _ ≤ ∑_ : Fin j.val,S := Finset.sum_le_sum fun i _ => hs _ (a i).property
      _ = j.val*S := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    apply (le_of_eq (abs_mul ..)).trans
    apply (mul_le_mul_of_nonneg_left (root_weight_le d _) (abs_nonneg _)).trans
    rw [mul_one]
    apply sparseRootWeight_le
    change (frameOf t τ).squares≤ N
    cases t with
    | none => exact hτ
    | some j =>
      change (FramedShape.stem j τ.wrap).squares≤ D*S+(j+1)
      rw [FramedShape.stem_squares];change j+(τ.squares+1)≤ D*S+(j+1);omega
  obtain ⟨W,hi,hw,hfW,hE2,hEW⟩ := freshPin_majorants (d:=d) p hp hp' Z M
    (fun _ _ => compensated_stem_symm H hH p t) hsrc
  apply ((hi.div_const (ρ^2)).measure_le_integral (.of_forall fun v => div_nonneg (hw v) (sq_nonneg _)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg ρ)
    apply hEW.trans
    have hM : 0≤ M := by dsimp only [M];positivity
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (m:ℝ)≤(d:ℝ)^2 by exact_mod_cast hm') (by positivity : 0≤ Real.sqrt d*16^4)) (by positivity : 0≤((d:ℝ)⁻¹)^4)) hM
    apply hx.trans_eq
    dsimp only [M]
    generalize heq : Real.sqrt (d:ℝ)=x
    have hx0 : 0< x := heq ▸ Real.sqrt_pos.mpr hd0
    have heq' : (d:ℝ)=x^2 := by rw [←heq,Real.sq_sqrt hd0.le]
    rw [heq']
    field_simp
  · intro v hv
    apply (one_le_div (sq_pos_of_pos hr)).mpr
    by_contra! h
    apply hv
    exact ⟨fun i => (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by rw [sq_abs];exact (hfW v i).trans h.le),
      (hE2 v).trans (mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _))⟩

theorem hessian_stem_pin_failure {D S : ℕ} (hd : 0< d) {γ B ρ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (t : Option ℕ) (hr : 0<ρ) :
    let H := properHorizontalPolynomial b D f
    let N := D*S+sourceDepthCost t
    gaussianSample d m {v | ∃i,ρ < |freshPinVector (hessianWeighted d (sourceMap H t)) v i|} ≤
      ENNReal.ofReal (16^4*2*(D+1:ℝ)^2*B^2*(4*(N+1:ℝ))^2/(Real.sqrt d)/ρ^2) := by
  refine (measure_mono ?_).trans (hessian_stem_pin_energy_failure hd hγ hu hcal hm' f hf hs hm b hb t hr)
  intro v hv hp
  obtain ⟨i,hi⟩ := hv
  exact (not_lt_of_ge (hp.1 i)) hi


end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `occupied_receiver` -/

section

/-! # The true inverse applied to the occupied part of double creation -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment CompressedLiftGram DoubleHitMoments VerticalTailVariance

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def occupiedCreatedImage {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (N : ℕ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ fun r => MvPolynomial.eval (fun x => v x.1 x.2)
    (occupiedCreationMap (signedCreatedPolynomial H N) r))

theorem occupied_created_image_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (occupiedCreatedImage (horizontalSource c d) v (T d)) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := (2*C)^2*16384*(4*C+7)^6*(2:ℝ)^146*C^15*15^2*5^2
  let z (d : ℕ) (v : Fin (m d) → Fin d → ℝ) (r : Fin (m d)) := MvPolynomial.eval (fun x => v x.1 x.2)
    (occupiedCreationMap (signedCreatedPolynomial (horizontalSource c d) (T d)) r)
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hA : 0≤ A := by dsimp only [A]; positivity
  apply inverse_coordinate_probability ha z 50 (by norm_num) A hA
  · exact .of_forall fun d => integrable_finsetSum _ (fun r _ => (IsPolyFn.pow
      (show IsPolyFn (fun v => z d v r) from ⟨_,fun _ => rfl⟩) 2).integrable)
  filter_upwards [PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),hc,hv,ha.aspect_range,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hcap h1 hvar hg hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let N := T d
  let W := (V+N+2:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ⟨hD,hNc,hVc,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hNc
  change (V:ℝ)+1≤ C*k^2 at hVc
  change W≤ C*k^2 at hW
  have hW' : 4*W+7≤(4*C+7)*k^2 := by nlinarith only [hW,one_le_pow₀ hk1 (n:=2)]
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect;ring
  have hm' : m d≤ d^2 := by
    have h : (m d:ℝ)/(d:ℝ)^2≤1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp h
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hM := occupied_signed_energy («T»:=N) (D:=D) hd hm' (show 0≤γ by dsimp [γ,aspect];positivity)
    (show γ≤1 by linarith only [hg.2]) (show (m d:ℝ)/(d:ℝ)^2≤γ/2 by linarith only [hcal])
    f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
  let P := occupiedCreationMap (signedCreatedPolynomial (d:=d) (m:=m d) (horizontalSource c d) N)
  have hE : (∫v,∑r,(z d v r)^2 ∂gaussianSample d (m d))=fieldEnergy P := by
    change _=∫v : Fin (m d) → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2) (hilbertEnergyPolynomial P) ∂gaussianSample d (m d)
    simp only [hilbertEnergyPolynomial,map_sum,map_pow,z,P,N]
  rw [hE]
  apply hM.trans
  change ((N+1:ℝ)*(V+1:ℝ))^2*(16384*(4*W+7)^6/(d:ℝ)^2)*((2:ℝ)^146*W^15*(D+1:ℝ)^2*5^2) ≤ _
  have hw0 : 0≤ W := by dsimp [W];positivity
  calc
    _ ≤ ((2*k)*(C*k^2))^2*(16384*((4*C+7)*k^2)^6/(d:ℝ)^2)*((2:ℝ)^146*(C*k^2)^15*(15*k)^2*5^2) := by gcongr
    _ = A*k^50/(d:ℝ)^2 := by dsimp only [A]; ring
    _ ≤ _ := by
      have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
      exact div_le_div_of_nonneg_left (mul_nonneg hA (by positivity)) hd0 (by nlinarith only [hd1,sq_nonneg ((d:ℝ)-1)])

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `hessian_pin_samples` -/

section

/-! # Uniform fresh column pins of all proper stems at polynomial degree -/

open Matrix Filter Topology MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate FreshBoundaryCovariance VerticalLongNormalOccupied
  VerticalLongFiniteCoefficients VerticalRootPairWick VerticalTailVariance

local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- Every literal physical coordinate and every unpropagated proper stem,
including the horizontal base, satisfy the same forcing-radius bound on one event. -/
theorem hessian_stem_pin_energy_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d+1,PinEnergyBound (hessianWeighted d (sourceMap (horizontalSource c d) (boundarySourceDepth j))) v ((d:ℝ)^(-(1/5):ℝ))) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A : ℝ := 16^4*2*15^2*5^2*(4*C)^2
  have hl := (polynomialDegree.pow_div_dimension 7 (t:=1/10) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hr := hl.const_mul (3*A)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr)
  filter_upwards [ha.aspect_range,hc,hv,feedback_dimensions ha,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)] with d hg hc hv hm hk hcap hd
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let N := Horizon d
  let k : ℝ := K d
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let B (j : Fin (N+2)) := {v : Fin (m d) → Fin d → ℝ | ¬PinEnergyBound (hessianWeighted d (sourceMap (horizontalSource c d) (boundarySourceDepth j.val))) v ((d:ℝ)^(-(1/5):ℝ))}
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 : 0< k := zero_lt_one.trans_le hk1
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hr0 : 0<(d:ℝ)^(-(1/5):ℝ) := Real.rpow_pos_of_pos hd0 _
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have ⟨hD,hN,_,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hN
  change (V+N+2:ℝ)≤ C*k^2 at hW
  have hstep (j : Fin (N+2)) : μ (B j)≤ ENNReal.ofReal (A*k^6/(d:ℝ)^(1/10:ℝ)) := by
    have hj := hessian_stem_pin_energy_failure (D:=D) hd (γ:=γ) (by linarith only [hg.1])
      (by linarith only [hg.2]) (by unfold γ aspect;apply le_of_eq;ring) hm.2.1 f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv
      (activationCoefficients (K d)) (activationCoefficients_abs_le _) (boundarySourceDepth j.val) hr0
    apply hj.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : sourceDepthCost (boundarySourceDepth j.val)=j.val := by cases j.val <;> rfl
    rw [he]
    have hn : ((D*S+j.val:ℕ):ℝ)+1≤ C*k^2 := by
      have hj' : j.val≤ N+1 := by omega
      dsimp only [V] at hW
      push_cast at hW ⊢
      have hj'' : (j.val:ℝ)≤ N+1 := by exact_mod_cast hj'
      nlinarith only [hW,hj'',mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg (α:=ℝ) S)]
    have he : (Real.sqrt d)*((d:ℝ)^(-(1/5):ℝ))^2=(d:ℝ)^(1/10:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0]
      norm_num
    calc
      _ ≤ 16^4*2*(15*k)^2*5^2*(4*(C*k^2))^2/Real.sqrt d/((d:ℝ)^(-(1/5):ℝ))^2 := by gcongr
      _ = _ := by rw [div_div,he];unfold A;ring
  have hsub : {v | ¬∀j≤ N+1,PinEnergyBound (hessianWeighted d (sourceMap (horizontalSource c d) (boundarySourceDepth j))) v ((d:ℝ)^(-(1/5):ℝ))} ⊆ ⋃j,B j := by
    intro v h
    by_contra hn
    apply h
    intro j hj
    by_contra hbad
    exact hn (Set.mem_iUnion.mpr ⟨⟨j,by omega⟩,hbad⟩)
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hstep i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hn : (N:ℝ)+2≤3*k := by linarith only [hk1,hN]
  apply (mul_le_mul_of_nonneg_right hn (by dsimp only [A,C];positivity)).trans_eq
  ring

theorem hessian_stem_pins_dimension_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d+1,∀i,|freshPinVector (hessianWeighted d (sourceMap (horizontalSource c d) (boundarySourceDepth j))) v i| ≤ (d:ℝ)^(-(1/5):ℝ)) := by
  apply (hessian_stem_pin_energy_good c ha hc hv).mono
  exact .of_forall fun _ _ h j hj => (h j hj).1

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `measured_stem_pins` -/

section

/-! # Exact decomposition of the measured pin of every unpropagated stem -/
open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HorizontalSourceMoments
  VerticalLongNormalOccupied RemainingScaffold.FreshQuadraticGate VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening FreshBoundaryCovariance CompressedLiftGram
  MPInsertion.GaussianIBP PolynomialDiagonal VerticalLongFiniteCoefficients GramRankOne
variable {d m : ℕ}

private noncomputable def hessianRow (v : Fin m→ Fin d→ℝ) (r : Fin m) (τ : FramedShape) :=
  ((d:ℝ)⁻¹)^2*MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m))

private noncomputable def scalarFamily (g : FramedShape→ℝ) : FramedCombination →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ g

private theorem scalar_weight (w g : FramedShape→ℝ) (H : FramedCombination) :
    scalarFamily g (weightedSourceCombination w H)=scalarFamily (fun τ=>w τ*g τ) H := by
  unfold scalarFamily weightedSourceCombination
  rw [map_sum]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  change (Finsupp.single τ (w τ*H τ)).sum (fun s a=>a • g s)=_
  rw [Finsupp.sum_single_index (by simp)]
  simp only [smul_eq_mul]
  ring

private theorem scalar_map (g : FramedShape→ℝ) (H : FramedCombination) (t : Option ℕ) :
    scalarFamily g (sourceMap H t)=scalarFamily (g ∘ sourceShape t) H := by
  rw [scalarFamily,sourceMap,Finsupp.linearCombination_mapDomain]
  rfl

private theorem hessian_previous (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (r : Fin m) (j : ℕ) :
    scalarFamily (hessianRow v r) (sourceMap H (boundarySourceDepth (j+1))) =
      scalarFamily (fun τ=>rootPairFreshSampleWeight τ v r)
        (hessianWeighted d (sourceMap H (boundarySourceDepth j))) := by
  rw [hessianWeighted,scalar_weight,scalar_map,scalar_map]
  apply congrArg (fun g=>scalarFamily g H)
  funext τ
  have h (n : ℕ) : sourceShape (boundarySourceDepth (n+1)) τ=(sourceShape (boundarySourceDepth n) τ).wrap := by
    cases n <;> rfl
  change hessianRow v r (sourceShape (boundarySourceDepth (j+1)) τ)=_
  rw [h]
  exact wrapped_hessian_eq_fresh _ v r

private theorem hessian_initial (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    scalarFamily (hessianRow v r) (sourceMap H (boundarySourceDepth 0))=0 := by
  rw [show boundarySourceDepth 0=none from rfl,sourceMap_none]
  apply Finset.sum_eq_zero
  intro τ hτ
  change H τ * hessianRow v r τ=0
  simp only [hessianRow,proper_source_matrix_mixed_boundary_hessian_zero τ (horizontalSpace_support hH τ hτ),map_zero,mul_zero]

private theorem occupied_weight_split (H : FramedCombination) (t : Option ℕ) (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    let Z := sourceMap H t
    (∑τ∈Z.support,Z τ*sourceOccupiedSampleWeight τ v r)=normalSourceLinear v t H r+
      stemGradient H t v r+scalarFamily (hessianRow v r) Z := by
  intro Z
  have he (τ) := congrFun (sourceOccupiedWeight_eq_normal_add_derivatives τ v) r
  simp only [Pi.add_apply] at he
  simp only [he,mul_add,Finset.sum_add_distrib,sourceDerivativeWeight,mul_sub,Finset.sum_sub_distrib]
  rw [normalSourceLinear_map,signedNormalWeight_eq_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stemGradient,initialDerivativeCoordinatesPolynomial_eq_sourceRows,
    map_sub,MvPolynomial.smul_eval]
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,MvPolynomial.smul_eval]
  simp only [scalarFamily,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,hessianRow]
  dsimp only [Z]
  simp only [Finset.mul_sum]
  ring_nf
  simp only [←Finset.sum_mul]
  ring_nf

noncomputable def predecessorPin (H : FramedCombination) (v : Fin m→ Fin d→ℝ) : ℕ→ Fin d→ℝ
  | 0 => 0
  | j+1 => freshPinVector (hessianWeighted d (sourceMap H (boundarySourceDepth j))) v

theorem measured_stem_pin_split (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) (j : ℕ) :
    let t := boundarySourceDepth j
    let Z := sourceMap H t
    (fun i=>measuredColumnPin v i (evaluateFramed v Z)) =
      freshPinVector Z v + (centeredSquareCoordinates v)ᵀ *ᵥ (normalSourceLinear v t H+stemGradient H t v) +
        predecessorPin H v j := by
  intro t Z
  ext i
  change columnPin d (constraintMap v (evaluateFramed v Z)) (fun r=>v r i)=_
  rw [columnPin_eq,constraint_evaluateFramed_source_opening]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,freshPinVector,
    mulVec,dotProduct,Matrix.transpose_apply,centeredSquareCoordinates,centeredSquareCoordinate,one_div]
  have he r := occupied_weight_split H t v r
  change (∀r,(∑τ∈Z.support,Z τ*sourceOccupiedSampleWeight τ v r)=
    normalSourceLinear v t H r+stemGradient H t v r+scalarFamily (hessianRow v r) Z) at he
  change (∑r,_) + (∑r,(v r i^2-(d:ℝ)⁻¹)*(∑τ∈Z.support,Z τ*sourceOccupiedSampleWeight τ v r))=_
  simp_rw [he,mul_add,Finset.sum_add_distrib]
  have hh : ∑r,(v r i^2-(d:ℝ)⁻¹)*scalarFamily (hessianRow v r) Z=predecessorPin H v j i := by
    cases j with
    | zero => simp only [show Z=sourceMap H (boundarySourceDepth 0) from rfl,hessian_initial H hH,mul_zero,Finset.sum_const_zero];rfl
    | succ s =>
      change (∑r,(v r i^2-(d:ℝ)⁻¹)*scalarFamily (hessianRow v r) (sourceMap H (boundarySourceDepth (s+1))))=_
      simp_rw [hessian_previous H v _ s]
      simp only [predecessorPin,freshPinVector,centeredSquareCoordinate,one_div,scalarFamily,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  rw [hh]
  abel

end EllipsoidFitting.Quantitative.polynomialWitness

end
