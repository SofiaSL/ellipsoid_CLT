import proof.polynomial.vertical.created.witness
import proof.vertical.long_double_source_transport
import proof.polynomial.vertical.feedback
import graph.polynomial.horizontal.variance_tail

/-!
# Critical fluctuation level roots

This module collects the following parts, each in its own section:

- `created_trace_rate`: The signed created-field moments as finite marked Wick sums of any positive order.
- `critical_fluctuation_level_band`: Squared high-arity mass in the localized activation
- `critical_fluctuation_level_roots`: Root arities in the retained ordered tree law
-/

/-! ## `created_trace_rate` -/

section

/-! The signed created-field moments as finite marked Wick sums of any positive order. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.CreatedTrace

open EllipsoidFitting.Graph ProperRecursion InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport
  InitialRootedWick InitialRootedWick.SourcePins InitialWrapHermite HorizontalChainMoments
  VerticalLongNormalOccupied FreshBoundaryCovariance RemainingScaffold.VerticalLong
  RemainingScaffold.VerticalLong.SingleHitDefect MPInsertion.GaussianIBP
  Quantitative.polynomialWitness

variable {d m n : ℕ}

noncomputable def pairingWeight (τ : Fin n → FramedShape) (t : RawInitialTraceData τ d m) : ℝ :=
  (Nat.card (InitialTracePairing τ (fun _ => false) t):ℝ)*(d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1))

noncomputable def freshHits (τ : Fin n → FramedShape) (t : RawInitialTraceData τ d m) : ℝ :=
  ∏ b, hitMultiplicity (t.2 b) (t.1 b).1 (t.1 b).2

private theorem hits_product (τ : Fin n → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows)
    (e : TraceEndpoints n d) :
    (∫ v : Fin m → Fin d → ℝ, (if CyclicTraceEndpoints e then ∏ b,freshCreatedEntry (τ b) v (e b).1 (e b).2 else 0)
      ∂gaussianSample d m) =
      ∑ x : ∀b, InitialAssignment (τ b) d m,
        if ValidInitialTraceData τ (fun _=>false) (e,x) then freshHits τ (e,x)*pairingWeight τ (e,x) else 0 := by
  classical
  by_cases hc : CyclicTraceEndpoints e
  · simp only [hc,ite_true,ValidInitialTraceData,true_and]
    simp only [freshCreatedEntry,Fintype.prod_sum,Finset.prod_mul_distrib]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_const_mul,assigned_wick τ hrow]
      simp only [sourceEntryLeft,sourceEntryRight,Bool.false_eq_true,ite_false]
      split <;> (simp_all only [freshHits,pairingWeight,InitialTracePairing,mul_zero]; first | rfl | done)
    · intro x _
      exact ((IsPolyFn.prod Finset.univ (fun b _ => assignmentTerm_poly (τ b) (x b) _ _)).smul _).integrable
  · simp [hc,ValidInitialTraceData]

private theorem fresh_trace_eq (hn : 0 < n) (τ : Fin n → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows) :
    (∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun b => freshCreatedEntry (τ b) v)).prod.trace ∂gaussianSample d m) =
      ∑ t : InitialTraceLabeling τ (fun _=>false) d m,freshHits τ t.val * pairingWeight τ t.val := by
  classical
  simp_rw [matrixProduct_trace_eq_cyclic_entries _ hn]
  rw [integral_finsetSum]
  · simp_rw [hits_product τ hrow]
    rw [←Fintype.sum_prod_type (fun t : RawInitialTraceData τ d m => if ValidInitialTraceData τ (fun _=>false) t then
      freshHits τ t*pairingWeight τ t else 0),←Finset.sum_filter]
    exact Finset.sum_subtype _ (p := ValidInitialTraceData τ (fun _=>false)) (F:=inferInstance) (by simp) _
  · intro e _
    by_cases h : CyclicTraceEndpoints e
    · simp only [h,ite_true]
      exact (IsPolyFn.prod Finset.univ (fun b _ => freshCreatedEntry_poly (τ b) _ _)).integrable
    · simp [h]

/-- The coefficient at a retained depth and shape, including the alternating stem sign. -/
abbrev StemIndex (H : FramedCombination) (L : ℕ) :=
  (l : Fin (L+1)) × (sourceMap H (boundarySourceDepth l.val)).support

noncomputable def coefficient (H : FramedCombination) (L : ℕ) (i : StemIndex H L) : ℝ :=
  -((-1:ℝ)^i.1.val) * (sourceMap H (boundarySourceDepth i.1.val)) i.2.val

private theorem signed_eq (H : FramedCombination) (hH : H ∈ horizontalSpace) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    signedCreatedField H v L =
      ∑i : StemIndex H L, coefficient H L i • freshCreatedEntry i.2.val v := by
  have hs := horizontalSpace_support hH
  rw [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,Fintype.sum_sigma,
    ←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  let F := sourceMap H (boundarySourceDepth l.val)
  have hh := freshCreatedLinear_eq_eval v F (sourceMap_degreeFourRows H hs _) (DoubleHit.sourceMap_regularColumns H hs _)
  rw [principalCreatedSource,stemSourcePolynomial_eq_sourceMap,map_neg,map_neg,←hh]
  simp only [coefficient, F, freshCreatedLinear,Finsupp.linearCombination_apply,Finsupp.sum,
    Finset.smul_sum,smul_neg,←Finset.sum_neg_distrib,smul_smul,neg_mul,neg_smul]
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

private theorem stem_profile (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (L : ℕ) (i : StemIndex H L) : ProfileShape i.2.val := by
  obtain ⟨τ, hτ, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support i.2.property)
  rw [←he]
  have h : ProfileShape τ := Or.inl (horizontalSpace_support hH _ hτ)
  cases boundarySourceDepth i.1.val with
  | none => exact h
  | some l =>
    change ProfileShape (FramedShape.stem l τ.wrap)
    induction l with
    | zero => exact Or.inr h.wrap_encoded
    | succ l ih => exact Or.inr ih.wrap_encoded

/-- Every nonzero summand in the signed trace spends at least half the trace order in
dimension deficit. This applies to the mixture of unwrapped and positive-depth sources. -/
theorem nonzero_term_deficit (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (L : ℕ) (w : Fin n → StemIndex H L) (hn : 1 < n)
    (t : InitialTraceLabeling (fun i => (w i).2.val) (fun _ => false) d m)
    (ht : freshHits _ t.val * pairingWeight _ t.val ≠ 0) :
    (n:ℤ) ≤ 2*dimensionDeficit (traceLabelingToRooted t).pattern := by
  have hh := left_ne_zero_of_mul ht
  have hw := right_ne_zero_of_mul ht
  have hsec (i : Fin n) : traceSector t i ≠ 0 := by
    intro h0
    apply hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hitMultiplicity_old _ _ _ (t.property.2 i) h0)
  unfold pairingWeight at hw
  rw [traceLabelingToRooted_pairing_card t] at hw
  have hcard : Nat.card (Pairing (traceLabelingToRooted t).pattern (traceSector t)) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul hw)
  obtain ⟨W⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard) |>.1
  exact fresh_dimensionDeficit _ _ W (fun i => stem_profile H hH L (w i))
    (traceLabelingToRooted_marked t) hsec hn

/-- The finite signed sum over all depth-shape words, cyclic labelings, and Gaussian pairings.
Each term uses the literal number of fresh boundary hits, which is zero on an old row. -/
noncomputable def markedSum (H : FramedCombination) (L n d m : ℕ) : ℝ :=
  ∑w : Fin n → StemIndex H L, (∏ i, coefficient H L (w i)) *
    ∑t : InitialTraceLabeling (fun i => (w i).2.val) (fun _ => false) d m,
      freshHits _ t.val * pairingWeight _ t.val

/-- Exact trace identity at every positive order. The source coefficients retain their signs. -/
theorem signed_moment_eq (H : FramedCombination) (hH : H ∈ horizontalSpace) (L : ℕ) (hn : 0 < n) :
    (∫v : Fin m → Fin d → ℝ, ((signedCreatedField H v L)^n).trace ∂gaussianSample d m) =
      markedSum H L n d m := by
  simp_rw [signed_eq H hH L]
  rw [integral_finite_sum_trace_pow_eq_words (coefficient H L)
    (fun i v => freshCreatedEntry i.2.val v) (fun i a b => freshCreatedEntry_poly i.2.val a b) n]
  exact Finset.sum_congr rfl fun w _ => congrArg ((∏ i, coefficient H L (w i))*·)
    (fresh_trace_eq hn _ fun i => sourceMap_degreeFourRows H (horizontalSpace_support hH) _ _ (w i).2.property)

/-- Every summand has zero diagonal, including the terminal stem. -/
theorem signed_trace_zero (H : FramedCombination) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    (signedCreatedField H v L).trace = 0 := by
  rw [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, principalCreatedSource_diag, smul_zero, Finset.sum_const_zero]

/-- A finite marked-pairing estimate implies an operator tail with the same constant as the
uncentered signed field. The scalar trace subtraction vanishes identically. -/
theorem failure_le {p : ℕ} (hp : 0 < p) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (L : ℕ) {R γ : ℝ} (hR : 0 < R) (hγ : γ ≤ 3/4) :
    gaussianSample d m {v | ¬QFBound (verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v L)) (4*R)} ≤
      ENNReal.ofReal (markedSum H L (2*p) d m / R^(2*p)) := by
  let μ := gaussianSample d m
  let tr := fun v : Fin m → Fin d → ℝ => ((signedCreatedField H v L)^(2*p)).trace
  have hT v : ‖signedCreatedField H v L‖^(2*p) ≤ tr v :=
    norm_even_le_symmetric_trace (signedCreated_symm H v L) hp
  have hInt : Integrable tr μ := by
    apply IsPolyFn.integrable
    apply IsPolyFn.trace_pow
    intro i j
    simp_rw [signed_eq H hH L, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => (freshCreatedEntry_poly a.2.val i j).smul _
  have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun v =>
    (pow_nonneg (norm_nonneg _) _).trans (hT v)) hInt (R^(2*p))
  have hb : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by linarith
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_comm₀ hpos (by norm_num : (0:ℝ)<4)).mpr (by linarith)
  rw [←signed_moment_eq H hH L (by omega : 0 < 2*p)]
  apply (measure_mono (t:={v | R^(2*p) ≤ tr v}) ?_).trans
  · rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (pow_pos hR _)).mpr (by linarith only [hmark]))
  intro v hv
  have hn : R < ‖signedCreatedField H v L‖ := by
    apply lt_of_not_ge
    intro hn
    apply hv
    simp only [verticalTraceFreePart, Matrix.trace_smul,signed_trace_zero,smul_zero,zero_div,zero_smul,sub_zero]
    exact ((RemainingScaffold.RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
      (signedCreated_symm H v L) hn).smul ((1-γ)⁻¹)).mono (mul_le_mul_of_nonneg_right hb hR.le)
  exact (pow_le_pow_left₀ hR.le hn.le _).trans (hT v)

/-- For a fixed even order, a dimension factor in the marked trace is absorbed when
the exponent margin times the order exceeds one. -/
theorem good_of_marked_sum {m : ℕ → ℕ} (H : ℕ → FramedCombination)
    (L : ℕ → ℕ) (hH : ∀ᶠ d : ℕ in atTop, H d ∈ horizontalSpace)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {a : ℝ}
    {p : ℕ} (hp : 0 < p) (hpa : 1 < a*(2*p:ℕ))
    (hm : ∀ᶠ d : ℕ in atTop, markedSum (H d) (L d) (2*p) d (m d) ≤
      (d:ℝ)*((d:ℝ)^(-1/2+a))^(2*p)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalTraceFreePart ((1-aspect d (m d))⁻¹ • signedCreatedField (H d) v (L d)))
        ((d:ℝ)^(-1/2+2*a))) := by
  let C : ℝ := 4^(2*p)
  have ht := ((tendsto_rpow_neg_atTop (show 0 < a*(2*p:ℕ)-1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at ht
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_ge_atTop (1:ℕ),hH,ha.aspect_range,hm] with d hd hH hg hm
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let R := (d:ℝ)^(-1/2+2*a)/4
  have hr : 0 < R := by dsimp [R]; positivity
  have hR : 4*R = (d:ℝ)^(-1/2+2*a) := by dsimp [R]; ring
  have he := failure_le (d:=d) (m:=m d) hp (H d) hH (L d) hr hg.2
  rw [hR] at he
  apply he.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hm (pow_nonneg hr.le _)).trans_eq ?_))
  change (d:ℝ)*((d:ℝ)^(-1/2+a))^(2*p)/R^(2*p) = C*(d:ℝ)^(-(a*(2*p:ℕ)-1))
  dsimp only [R,C]
  rw [div_pow,div_div_eq_mul_div,←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le]
  calc
    _ = 4^(2*p)*(((d:ℝ)^(1:ℝ)*(d:ℝ)^((-1/2+a)*(2*p:ℕ)))/(d:ℝ)^((-1/2+2*a)*(2*p:ℕ))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_sub hd0]; congr 2; ring

end EllipsoidFitting.Roadmap.CreatedTrace

end

/-! ## `critical_fluctuation_level_band` -/

section

/-! # Squared high-arity mass in the localized activation

Bessel's inequality charges the approximation error once across a full band
of Chebyshev modes. The inverse-cube tail of the limiting activation survives
at cost cutoffs up to a fixed fraction of the polynomial degree. -/

open MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative

private theorem band_relu_mode {T i : ℕ} (hi : i ≤ T) :
    1/(256*((T:ℝ)+1)^4) ≤ chebCoeff outerF (2*(T+i)+2)^2 := by
  rw [chebCoeff_outerF_even_sq]
  push_cast
  let r := (T:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hi' : (i:ℝ) ≤ T := by exact_mod_cast hi
  have ha : 2*((T:ℝ)+i)+1 ≤ 5*r := by dsimp [r]; linarith
  have hb : 2*((T:ℝ)+i)+5 ≤ 5*r := by dsimp [r]; linarith
  have hden : Real.pi^2*(2*((T:ℝ)+i)+1)^2*(2*((T:ℝ)+i)+5)^2 ≤
      (4:ℝ)^2*(5*r)^2*(5*r)^2 := by gcongr; exact Real.pi_lt_four.le
  change 1/(256*r^4) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hden, pow_nonneg hr.le 4]

/-- The squared error is charged once for every finite set of distinct nonlinear modes. -/
theorem band_squared_error {ι : Type*} [Fintype ι] {T K : ℕ} (hK : 10000*(T+1) ≤ K)
    (mode : ι → ℕ) (hinj : Function.Injective mode) (hmode : ∀ i, mode i ≠ 1) :
    (∑ i, (activationCoefficients K (mode i) - chebCoeff outerF (mode i))^2) ≤
      1/(1024*((T:ℝ)+1)^3) := by
  let p := positiveLocalizedActivation K
  have hF := continuous_outerF
  have he (i : ι) : chebCoeff (fun x => p.eval x - outerF x) (mode i) =
      activationCoefficients K (mode i) - chebCoeff outerF (mode i) := by
    simp only [activationCoefficients, ite_eq_right (hmode i), chebCoeff, sub_mul]
    exact integral_sub
      (integrable_mul_semicircleDensity (g := fun x => p.eval x * (Chebyshev.U ℝ (mode i)).eval (x/2))
        (by fun_prop))
      (integrable_mul_semicircleDensity (g := fun x => outerF x * (Chebyshev.U ℝ (mode i)).eval (x/2))
        (by fun_prop))
  have hb := sum_chebCoeff_sq_le_integral_sq (f:=fun x => p.eval x - outerF x) (by fun_prop)
    (Finset.univ.image mode)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hb
  simp only [he] at hb
  apply (hb.trans (positiveLocalizedActivation_squaredError_le K)).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hK' : 10000*((T:ℝ)+1) ≤ K := by exact_mod_cast hK
  have hbase : 20000*((T:ℝ)+1) ≤ 2*(K:ℝ)+1 := by linarith only [hK']
  have hc := pow_le_pow_left₀ (by positivity) hbase 3
  rw [mul_pow] at hc
  nlinarith only [hc, pow_nonneg (show 0 ≤ (T:ℝ)+1 by positivity) 3]

/-- Integrated error across the high even modes preserves an inverse-cube
squared coefficient tail for every cutoff below a fixed fraction of `K`.
The factor nine allows the scalar rescaling of the calibrated dual witness. -/
theorem high_arity_sum_linear {T K D : ℕ} (b : ℕ → ℝ) (hD : 4*T+2 ≤ D)
    (hK : 10000*(T+1) ≤ K)
    (hb : ∀ j, 2 ≤ j → (activationCoefficients K j)^2 ≤ 9*(b j)^2) :
    1/(9216*((T:ℝ)+1)^3) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2 := by
  let J (i : Fin (T+1)) := 2*(T+i.val)+2
  have hinj : Function.Injective J := fun i j h => Fin.ext (by dsimp only [J] at h; omega)
  let mode (i : Fin (T+1)) : Fin (D+1) := ⟨J i, by dsimp only [J]; have := i.isLt; omega⟩
  have hsub : Finset.univ.image mode ⊆ Finset.univ.filter (fun j : Fin (D+1) => T < j.val) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [mode,J]; omega⟩
  let r := (T:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  let f (i : Fin (T+1)) := activationCoefficients K (J i)
  let F (i : Fin (T+1)) := chebCoeff outerF (J i)
  have hF : 1/(256*r^3) ≤ ∑ i, (F i)^2 := by
    calc
      _ = ∑ _i : Fin (T+1), 1/(256*r^4) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        change 1/(256*r^3) = r*(1/(256*r^4))
        field_simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => band_relu_mode (by have := i.isLt; omega))
  have hE : (∑ i, (f i-F i)^2) ≤ 1/(1024*r^3) :=
    band_squared_error hK J hinj (fun i => by dsimp [J]; omega)
  have htriangle : (∑ i, (F i)^2) ≤ 2*(∑ i, (f i-F i)^2) + 2*∑ i, (f i)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith only [sq_nonneg (2*f i-F i)])
  have hscale : (∑ i, (f i)^2) ≤ 9*∑ i, (b (J i))^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hb (J i) (by dsimp [J]; omega))
  have hsum : 1/(9216*r^3) ≤ ∑ i, (b (J i))^2 := by
    have h₁ : 1/(256*r^3) = 36*(1/(9216*r^3)) := by field_simp; norm_num
    have h₂ : 1/(1024*r^3) = 9*(1/(9216*r^3)) := by field_simp; norm_num
    linarith only [hF,hE,htriangle,hscale,h₁,h₂]
  apply hsum.trans
  calc
    _ = ∑ j ∈ Finset.univ.image mode, (b j.val)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj (congrArg Fin.val h))]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_fluctuation_level_roots` -/

section

/-! # Root arities in the retained ordered tree law

The normalized arity law dominates the full retained squared mass of any
set of root arities. This records where the large cost arises in the tree. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion
open private nonneg_weight from graph.polynomial.horizontal.variance_tail

/-- Number of children of the root, independent of its vertical stem length. -/
def rootArity : DerivationTree → ℕ
  | .node _ ts => ts.length

theorem rootArity_le_cost (t : DerivationTree) : rootArity t ≤ t.cost := by
  cases t with
  | node l ts =>
    simp only [rootArity, DerivationTree.cost_node]
    suffices h : ts.length ≤ (ts.map DerivationTree.cost).sum by omega
    induction ts with
    | nil => simp
    | cons a ts ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := a.cost_pos
      omega

private theorem root_weight_le {D L : ℕ} (p : OffspringLaw D) {γ : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (n : ℕ) (P : ℕ → Prop) :
    (∑ t ∈ Finset.univ.filter (fun t : BoundedTree D L (n+1) => P (rootArity t.derivation)),
      BoundedTree.weight p γ t) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => P j.val), p.mass j := by
  let A := ∑ t : BoundedTree D L n, BoundedTree.weight p γ t
  have hA : A ≤ 1 := BoundedTree.sum_weight_le_one p hγ hu n
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun t _ => nonneg_weight p hγ hu t)
  let z := fun l : Fin (L+1) => (1-γ)*γ^l.val
  have hz (l : Fin (L+1)) : 0 ≤ z l := mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hγ _)
  have hz1 : ∑ l, z l ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (1-γ)*γ^l), ←Finset.mul_sum, mul_comm, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hγ _)
  let M := ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => P j.val), p.mass j
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => p.nonneg j)
  calc
    _ = ∑ l : Fin (L+1), z l * ∑ j : Fin (D+1), if P j.val then p.mass j*A^j.val else 0 := by
      rw [Finset.sum_filter]
      change (∑ t : Σ _l : Fin (L+1), Σ j : Fin (D+1), (Fin j.val → BoundedTree D L n), _) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [BoundedTree.derivation,rootArity,List.length_ofFn]
      by_cases hj : P j.val
      · simp only [hj,ite_true,BoundedTree.weight,←Finset.mul_sum,←Fintype.sum_pow]
        exact mul_assoc _ _ _
      · simp [hj]
    _ ≤ ∑ l : Fin (L+1), z l*M := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (hz l)
      dsimp only [M]
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> first | exact le_rfl | exact mul_le_of_le_one_right (p.nonneg _) (pow_le_one₀ hA0 hA)
    _ ≤ M := by rw [←Finset.sum_mul]; exact mul_le_of_le_one_left hM hz1

/-- Restricting the root arity bounds the retained squared mass by the
corresponding normalized mass of the original offspring coefficients. -/
theorem retained_root_mass_le {L D S T : ℕ} (b : ℕ → ℝ) {γ : ℝ}
    (hA : 0 < ∑ j : Fin (D+1), b j.val ^ 2) (hγ : 0 ≤ γ)
    (hc : γ * (∑ j : Fin (D+1), b j.val ^ 2) ≤ 1-γ) :
    let f := retained b L D S
    (∑ t ∈ f.support.filter (fun t => rootArity t ≤ T), γ^t.cost*(f t)^2)
      + (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2) /
        (∑ j : Fin (D+1), b j.val ^ 2) ≤ 1 := by
  let f := retained b L D S
  let s := f.support.filter (fun t => rootArity t ≤ T)
  let p := OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA
  have hs := finite_full_squared_mass_le_weight b L D hA hγ hc s (fun t => rootArity t ≤ T)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hle := hs.trans (root_weight_le p hγ (by nlinarith only [hc,mul_nonneg hγ hA.le]) _ (fun j => j ≤ T))
  have he : (∑ t ∈ s, γ^t.cost*(f t)^2) = ∑ t ∈ s, γ^t.cost*(fullCoefficient b L D t)^2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [show f t = fullCoefficient b L D t from ite_eq_left
      (retained_support_cost b L D S t (Finset.mem_filter.mp ht).1)]
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (D+1)))
    (fun j => j.val ≤ T) p.mass
  rw [p.total] at htot
  simp only [not_le] at htot
  change (∑ t ∈ s, _) + _ ≤ _
  rw [he,Finset.sum_div]
  apply (add_le_add_left hle _).trans_eq
  apply Eq.trans _ htot
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · rfl

end EllipsoidFitting.Roadmap.ShortCollision

end
