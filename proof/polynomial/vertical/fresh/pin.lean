import proof.polynomial.vertical.fresh.pin_transfer
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback

/-!
# Pin

This module collects the following parts, each in its own section:

- `pin_probability`: All fresh proper-stem column measurements, at both polynomial samples
- `pin_samples`: Uniform fresh column pins of all proper stems at polynomial degree
-/

/-! ## `pin_probability` -/

section

/-! # All fresh proper-stem column measurements, at both polynomial samples -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne
  VerticalLongNormalOccupied VerticalRepeatedRowSplit FreshBoundaryCovariance MPInsertion.GaussianIBP
  VerticalRootPairWick HorizontalSourceMoments VerticalLongFiniteCoefficients VerticalTailVariance
variable {d m : ℕ}

private theorem compensated_stem_symm (H : FramedCombination) (hH : H∈horizontalSpace)
    (p : ℝ) (t : Option ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (compensatedFrame p (sourceMap H t))).IsSymm := by
  rw [compensatedFrame,evaluate_weightedSourceCombination]
  cases t with
  | none =>
    rw [sourceMap_none]
    apply weightedHorizontalEvaluation_isSymm _ _ _ _ hH
    intro τ σ e
    have hh := Fintype.card_congr e.square
    simp only [Fintype.card_fin] at hh
    exact congrArg _ hh
  | some n =>
    unfold weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sourceShape,Function.comp_def]
    change (∑τ∈H.support,H τ • (sparseRootWeight p (FramedShape.stem n τ.wrap).squares •
      (FramedShape.stem n τ.wrap).toShape.matrix v)).IsSymm
    show (∑τ∈H.support,_)ᵀ=_
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_smul]
    rw [(BipartiteShape.matrix_isSymm _ ((FramedShape.stem n τ.wrap).transposeIso
      (FramedShape.stem_boundarySymmetric n (FramedShape.wrap_boundarySymmetric τ))) v).eq]

theorem fresh_stem_pin_energy_failure {D S : ℕ} (hd : 0< d) {γ B ρ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (t : Option ℕ) (hr : 0<ρ) :
    let H := properHorizontalPolynomial b D f
    let N := D*S+sourceDepthCost t
    gaussianSample d m {v | ¬PinEnergyBound (sourceMap H t) v ρ} ≤
      ENNReal.ofReal (16^4*2*(D+1:ℝ)^2*B^2*(4*(N+1:ℝ))^2/(Real.sqrt d)/ρ^2) := by
  intro H N
  let p := sparseRootRate N
  let Z := sourceMap H t
  let M := 2*(D+1:ℝ)^2*B^2*d*(4*(N+1:ℝ))^2
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hsrc (n : ℕ) (hn : n ≤ m) :
      (∫v : Fin n → Fin d → ℝ,frobInner (evaluateFramed v (compensatedFrame p Z))
        (evaluateFramed v (compensatedFrame p Z)) ∂gaussianSample d n)≤ M := by
    have he (v : Fin n → Fin d → ℝ) : evaluateFramed v (compensatedFrame p Z)=
        weightedLevel v t (fun τ => sparseRootWeight p (frameOf t τ).squares) H := by
      rw [compensatedFrame,evaluate_weightedSourceCombination]
      unfold weightedHorizontalEvaluation Z sourceMap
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

theorem fresh_stem_pin_failure {D S : ℕ} (hd : 0< d) {γ B ρ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (t : Option ℕ) (hr : 0<ρ) :
    let H := properHorizontalPolynomial b D f
    let N := D*S+sourceDepthCost t
    gaussianSample d m {v | ∃i,ρ < |freshPinVector (sourceMap H t) v i|} ≤
      ENNReal.ofReal (16^4*2*(D+1:ℝ)^2*B^2*(4*(N+1:ℝ))^2/(Real.sqrt d)/ρ^2) := by
  refine (measure_mono ?_).trans (fresh_stem_pin_energy_failure hd hγ hu hcal hm' f hf hs hm b hb t hr)
  intro v hv hp
  obtain ⟨i,hi⟩ := hv
  exact (not_lt_of_ge (hp.1 i)) hi


end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `pin_samples` -/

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
theorem fresh_stem_pin_energy_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d+1,PinEnergyBound (sourceMap (horizontalSource c d) (boundarySourceDepth j)) v ((d:ℝ)^(-(1/5):ℝ))) := by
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
  let B (j : Fin (N+2)) := {v : Fin (m d) → Fin d → ℝ | ¬PinEnergyBound (sourceMap (horizontalSource c d) (boundarySourceDepth j.val)) v ((d:ℝ)^(-(1/5):ℝ))}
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
    have hj := fresh_stem_pin_energy_failure (D:=D) hd (γ:=γ) (by linarith only [hg.1])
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
  have hsub : {v | ¬∀j≤ N+1,PinEnergyBound (sourceMap (horizontalSource c d) (boundarySourceDepth j)) v ((d:ℝ)^(-(1/5):ℝ))} ⊆ ⋃j,B j := by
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

theorem fresh_stem_pins_dimension_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d+1,∀i,|freshPinVector (sourceMap (horizontalSource c d) (boundarySourceDepth j)) v i| ≤ (d:ℝ)^(-(1/5):ℝ)) := by
  apply (fresh_stem_pin_energy_good c ha hc hv).mono
  exact .of_forall fun _ _ h j hj => (h j hj).1

theorem fresh_stem_pins_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d+1,∀i,|freshPinVector (sourceMap (horizontalSource c d) (boundarySourceDepth j)) v i| ≤ finiteForcingRadius d) := by
  apply (fresh_stem_pins_dimension_good c ha hc hv).mono
  have hl := (polynomialDegree.pow_div_dimension 4 (t:=1/5) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [hl.eventually_le_const zero_lt_one,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d he hk hd v h j hj i
  apply (h j hj i).trans
  change (d:ℝ)^(-(1/5):ℝ) ≤ 1/(K d:ℝ)^4
  have hk0 : 0<(K d:ℝ) := Nat.cast_pos.mpr hk
  have hd0 : 0<(d:ℝ)^(1/5:ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  rw [Real.rpow_neg (Nat.cast_nonneg _),←one_div,one_div_le_one_div hd0 (pow_pos hk0 _)]
  simpa only [one_mul] using (div_le_iff₀ hd0).mp he

end EllipsoidFitting.Quantitative.polynomialWitness

end
