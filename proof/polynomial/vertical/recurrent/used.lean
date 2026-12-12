import graph.polynomial.vertical.canonical_mask
import graph.polynomial.vertical.recurrent_normal
import proof.vertical.long_single
import proof.vertical.fresh_split
import proof.jacobi_kernel_events
import proof.polynomial.vertical.derivative
import proof.vertical.initial_used_column

/-!
# Used

This module collects the following parts, each in its own section:

- `root`: Sparse root decoupling for vertically stemmed sources
- `quadratic`: Gaussian fresh-row moments relative to the passive Frobenius scale
- `used`: Squared energy of the old-column correction in a fresh root
-/

/-! ## `root` -/

section

/-! # Sparse root decoupling for vertically stemmed sources

The actual inverse-coordinate receiver is preserved by the split. At each
stem depth the passive source has squared Frobenius energy bounded by the
ordered tree mass with a polynomial degree factor. -/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP
  OriginalEstimatesProof VerticalTailVariance VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  VerticalRootPairWick HorizontalSourceMoments RadialGaussianStein

/-- Reparametrize the existing masked receiver so its built-in binary
compensation equals the exact sparse-mask compensation. -/
noncomputable def sparseReceiverSource (p : ℝ) (H : FramedCombination) : FramedCombination :=
  weightedSourceCombination (fun τ => sparseRootWeight p τ.squares/(2:ℝ)^(τ.squares+1)) H

private theorem sparseReceiverCoefficient {d m : ℕ} (p : ℝ) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient (sparseReceiverSource p H) v b r =
      (∑τ∈H.support,H τ*sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r) •
        inverseCoordinateReceiver v r := by
  unfold splitFreshInverseRootCoefficient
  congr 1
  let f := fun τ : FramedShape => (2:ℝ)^(τ.squares+1)*splitFreshSampleWeight τ v b r
  have he (G : FramedCombination) : (∑τ∈G.support,G τ*(2:ℝ)^(τ.squares+1)*splitFreshSampleWeight τ v b r)=
      Finsupp.linearCombination ℝ f G := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_assoc]
  rw [he]
  simp only [sparseReceiverSource,weightedSourceCombination,map_sum,Finsupp.linearCombination_single,
    f,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp

/-- Exact sparse mask average of the finite-exclusion-weighted inverse
response, for an arbitrary row multiplier and any stemmed or unstemmed source. -/
theorem initialFreshInverseRoot_sum_eq_sparse {d m : ℕ} {p : ℝ} (hp : 0< p) (hp' : p<1)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (∑r : Fin m,w r • initialFreshInverseRootCoefficient H v r)=
      ∑b : Fin m → Bool, maskMass p b • ∑r : Fin m,
        w r • splitFreshInverseRootCoefficient
          (sparseReceiverSource p (initialRootWeightedSource d H)) v b r := by
  simp only [initialFreshInverseRootCoefficient_eq_weighted,signedFreshInverseRootCoefficient,
    sparseReceiverCoefficient,smul_smul]
  exact signedFreshReceiver_eq_sparse_average hp hp' _ v w _

noncomputable def sparsePassiveWeight (p : ℝ) (d : ℕ) (τ : FramedShape) : ℝ :=
  initialRootExclusionWeight d τ*sparseRootWeight p τ.squares

/-- The exact Gaussian matrix tested by each active quadratic form on the
independent passive sample. -/
theorem sparseReceiver_eq_passive {d m n : ℕ} (p : ℝ) (H : FramedCombination)
    (e : Fin n ↪ Fin m) (b : Fin m → Bool) (he : ∀i,b i=false ↔ i∈Set.range e)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=true) :
    splitFreshInverseRootCoefficient (sparseReceiverSource p (initialRootWeightedSource d H)) v b r =
      (v r ⬝ᵥ (evaluateFramed (fun i=>v (e i)) (weightedSourceCombination (sparsePassiveWeight p d) H)
        *ᵥ v r)) • inverseCoordinateReceiver v r := by
  rw [sparseReceiverCoefficient]
  congr 1
  let f := fun τ : FramedShape => sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r
  have h (G : FramedCombination) : (∑τ∈G.support,G τ*sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r)=
      Finsupp.linearCombination ℝ f G := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_assoc]
  rw [h,initialRootWeightedSource,evaluate_weightedSourceCombination]
  simp only [weightedSourceCombination,map_sum,Finsupp.linearCombination_single]
  simp only [weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,Matrix.sum_mulVec,dotProduct_sum,
    Matrix.smul_mulVec,dotProduct_smul,f,sparsePassiveWeight,
    splitFreshSampleWeight_eq_passive_quadratic _ e b he v r hr]
  apply Finset.sum_congr rfl
  intro τ _
  ring

private theorem passive_level {d m : ℕ} (w : FramedShape → ℝ) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (p : Option ℕ) :
    evaluateFramed v (weightedSourceCombination w (sourceMap H p)) =
      weightedLevel v p (fun τ => w (frameOf p τ)) H := by
  rw [evaluate_weightedSourceCombination]
  unfold weightedHorizontalEvaluation sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  cases p <;> rfl

/-- At every stem depth the actual passive source pays an inverse selection
weight linear in its maximal square degree. The number of passive rows can
be any value below the calibrated sample size. -/
theorem sparsePassive_source_energy {d m D S : ℕ} (hd : 0< d) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B)
    (p : Option ℕ) :
    let N := D*S+sourceDepthCost p
    let H := sourceMap (properHorizontalPolynomial b D f) p
    let X := fun v : Fin m → Fin d → ℝ =>
      evaluateFramed v (weightedSourceCombination (sparsePassiveWeight (sparseRootRate N) d) H)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤
      2*(D+1:ℝ)^2*B^2*d*(8*((N:ℝ)+1))^2 := by
  intro N H X
  dsimp only [X,H]
  simp_rw [passive_level]
  apply weighted_level_energy hd hγ hu hcal f hf hm b hb p _ (by positivity)
  intro j _ a
  let τ := FramedShape.chain (List.ofFn fun i => Cactus.encode (a i).val)
  have hτ : τ.squares ≤ D*S := calc
    _ = ∑i,(a i).val.cost := horizontalChain_squares f j.val a
    _ ≤ ∑_ : Fin j.val,S := Finset.sum_le_sum fun i _ => hs _ (a i).property
    _ = j.val*S := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hN : (frameOf p τ).squares ≤ N := by
    cases p with
    | none => exact hτ
    | some n =>
      change (FramedShape.stem n τ.wrap).squares ≤ D*S+(n+1)
      rw [FramedShape.stem_squares]
      change n+(τ.squares+1) ≤ D*S+(n+1)
      omega
  change |sparsePassiveWeight (sparseRootRate N) d (frameOf p τ)| ≤ _
  rw [sparsePassiveWeight,abs_mul]
  exact (mul_le_mul (initialRootExclusionWeight_abs_le _ _) (sparseRootWeight_le hN)
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `quadratic` -/

section

/-! # Gaussian fresh-row moments relative to the passive Frobenius scale

The high moment is taken only in the selected fresh row. The passive
source needs just its ordinary squared Frobenius energy. -/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open GaussianRidgeMoments OriginalEstimatesProof
variable {d m n : ℕ}

theorem select_pair_preserving (e : Fin n ↪ Fin m) (r : Fin m) (hr : r∉Set.range e) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => (v r, fun i => v (e i)))
      (gaussianSample d m) ((gaussianPoint d).prod (gaussianSample d n)) := by
  let E : Fin (n+1) ↪ Fin m := Fin.Embedding.cons e hr
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianPoint d) 0).comp
    (gaussianSample_select_measurePreserving E)
  convert h using 1
  funext v
  apply Prod.ext
  · rfl
  · funext i
    change v (e i)=v (E ((0 : Fin (n+1)).succAbove i))
    simp [E, Fin.Embedding.cons]
  rfl

/-- A 2q-th moment of the actual selected quadratic, measured relative to
the passive Frobenius radius and integrated against passive energy. -/
theorem selected_quadratic_relative_energy (e : Fin n ↪ Fin m) (r : Fin m) (hr : r∉Set.range e)
    (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y) (hs : ∀v,(Y v).IsSymm)
    (ht : ∀v,(Y v).trace=0) (L : (Fin n → Fin d → ℝ) → ℝ) (hL : Measurable L)
    (hLp : ∀v,0< L v) (hF : ∀v,frobInner (Y v) (Y v) ≤ (L v)^2)
    (hI : Integrable (fun t => (L t)^2) (gaussianSample d n)) (q : ℕ) :
    let F := fun v : Fin m → Fin d → ℝ =>
      let t := fun i => v (e i)
      (L t)^2*(|v r ⬝ᵥ (Y t *ᵥ v r)|/L t)^(2*q)
    Integrable F (gaussianSample d m) ∧
      (∫v,F v ∂gaussianSample d m) ≤
        (2*((8*(q:ℝ)+2)/d)^(2*q)) * ∫t,(L t)^2 ∂gaussianSample d n := by
  intro F
  let μ := gaussianPoint d
  let ν := gaussianSample d n
  let c : ℝ := 2*((8*(q:ℝ)+2)/d)^(2*q)
  let f : (Fin d → ℝ) × (Fin n → Fin d → ℝ) → ℝ :=
    fun z => (L z.2)^2*(|z.1 ⬝ᵥ (Y z.2 *ᵥ z.1)|/L z.2)^(2*q)
  have hf : Measurable f := by
    dsimp only [f,dotProduct,Matrix.mulVec]
    apply (hL.comp measurable_snd).pow_const 2 |>.fun_mul
    apply Measurable.pow_const
    apply Measurable.fun_div _ (hL.comp measurable_snd)
    apply Measurable.abs
    apply Finset.measurable_sum
    intro i _
    apply Measurable.fun_mul ((measurable_pi_apply i).comp measurable_fst)
    apply Finset.measurable_sum
    intro j _
    exact ((hY.eval_matrix (i:=i) (j:=j)).comp measurable_snd).fun_mul
      ((measurable_pi_apply j).comp measurable_fst)
  have hfn (z) : 0≤ f z := by dsimp [f]; positivity [hLp z.2]
  have hform (z t) : f (z,t)=(L t)^2/(L t)^(2*q)*|z ⬝ᵥ (Y t *ᵥ z)|^(2*q) := by
    dsimp only [f]
    rw [div_pow]
    ring
  have hzi (t) : Integrable (fun z => f (z,t)) μ := by
    simp_rw [hform,pow_abs_two_mul]
    exact (integrable_gaussianPoint_quadratic_pow (Y t) _).const_mul _
  have hzb (t) : (∫z,f (z,t) ∂μ) ≤ c*(L t)^2 := by
    simp_rw [hform]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (integral_gaussianPoint_quadratic_even_le (Y t) (hs t)
      (hLp t).le (by rw [ht t,abs_zero]; exact (hLp t).le) (hF t) q)
      (by positivity [hLp t] : 0≤(L t)^2/(L t)^(2*q))).trans_eq
    dsimp only [c]
    rw [div_pow,div_pow,mul_pow]
    field_simp [(hLp t).ne']
  have hMi : Integrable (fun t => ∫z,f (z,t) ∂μ) ν :=
    (hI.const_mul c).mono' hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (.of_forall fun t => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun z => hfn (z,t)))]
        exact hzb t)
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (hfn _)] using And.intro (Eventually.of_forall hzi) hMi
  have hmp := select_pair_preserving (d:=d) e r hr
  refine ⟨hmp.integrable_comp_of_integrable hi,?_⟩
  change (∫v,f (v r, fun i => v (e i)) ∂gaussianSample d m) ≤ _
  have he := integral_map (μ:=gaussianSample d m) hmp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at he
  rw [←he]
  change (∫z,f z ∂μ.prod ν) ≤ _
  rw [integral_prod_symm _ hi]
  exact (integral_mono hMi (hI.const_mul c) hzb).trans_eq (integral_const_mul _ _)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `used` -/

section

/-! # Squared energy of the old-column correction in a fresh root -/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open DoubleHitMoments UsedBoundaryMoments GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP VerticalLong.SingleHitDefect
variable {d m : ℕ}

private theorem used_coefficient_energy {B : Type*} [Fintype B] (hd : 0< d) (D : ℕ) (hD : 1≤ D)
    (P : B → SamplePoly d m) (hP : ∀b,P b ∈ chaosSubmodule d D) :
    fieldEnergy (usedColumnCoefficientField P) ≤
      ((m:ℝ)*freshRowMomentConstant D*columnOccupancyMomentConstant D)*fieldEnergy P := by
  let Q := columnOccupancyField P
  have h1 := fresh_row_field_energy hd Prod.fst D (fun rb : Fin m × (Fin d × B) => Q rb.2)
    (fun rb => columnOccupancyField_mem D hD P hP rb.2)
  change fieldEnergy (usedColumnCoefficientField P) ≤ freshRowMomentConstant D *
    expectation d m (hilbertEnergyPolynomial (fun rb : Fin m × _ => Q rb.2)) at h1
  rw [hs_repeat_rows,map_smul,smul_eq_mul] at h1
  have h2 := column_field_energy hd D hD P hP
  change fieldEnergy Q ≤ _ at h2
  apply h1.trans
  calc
    _ = ((m:ℝ)*freshRowMomentConstant D)*fieldEnergy Q := by ring
    _ ≤ ((m:ℝ)*freshRowMomentConstant D)*(columnOccupancyMomentConstant D*fieldEnergy P) :=
      mul_le_mul_of_nonneg_left h2 (by unfold freshRowMomentConstant; positivity)
    _ = _ := by ring

/-- Only the squared energy of the input appears. Each occupied root
coordinate gains four inverse powers of d before summing its fresh row. -/
theorem used_column_normal_energy (hd : 0< d) (D : ℕ) (hD : 1≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀i j,K i j ∈ chaosSubmodule d D) :
    fieldEnergy (usedColumnNormalPolynomial K) ≤
      ((m:ℝ)*usedColumnMomentNumerator D/(d:ℝ)^4)*fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let F := usedColumnNativeCoefficient K
  let E := expectation d m (∑r : Fin m, ∑a : Fin d, ∑i : Fin d, ∑j : Fin d,F r a i j^2)
  let C2 := 64*(D+2:ℝ)^2/(d:ℝ)^2
  let C := (2:ℝ)^38*(D+4:ℝ)^4/(d:ℝ)^4
  let P4 := fun r : Fin m => divergencePolynomial d (usedFourthLastField F) (r,PUnit.unit)
  let PL := fun r : Fin m => divergencePolynomial d (usedSecondLastField (fun s a j=>F s a a j)) (r,PUnit.unit)
  let PR := fun r : Fin m => divergencePolynomial d (usedSecondLastField (fun s a i=>F s a i a)) (r,PUnit.unit)
  have hF := usedColumnNativeCoefficient_mem D hD K hK
  have hE : 0≤ E := by apply expectation_nonneg; intro v; simp only [map_sum,map_pow]; positivity
  have h4 : fieldEnergy P4 ≤ C*E := by
    have hh := usedFourthCreation_moment_le D F hF 1
    simp only [Nat.cast_one,one_pow,mul_one,pow_one] at hh
    apply le_trans (by simpa only [P4,fieldEnergy,hilbertEnergyPolynomial,divergenceEnergyPolynomial,
      Fintype.sum_prod_type,Fintype.sum_unique] using hh)
    dsimp only [C,E]
    apply mul_le_mul_of_nonneg_right _ hE
    gcongr
    norm_num
  have ht (P : Fin m → Fin d → Fin d → SamplePoly d m) (hP : ∀r a i, P r a i∈chaosSubmodule d D)
      (he : expectation d m (∑r,∑a,∑i,P r a i^2) ≤ E) :
      fieldEnergy (fun r => divergencePolynomial d (usedSecondLastField P) (r,PUnit.unit)) ≤ C2*E := by
    have hh := usedSecondCreation_moment_le D P hP 1
    simp only [Nat.cast_one,one_pow,mul_one,pow_one] at hh
    apply le_trans (by simpa only [fieldEnergy,hilbertEnergyPolynomial,divergenceEnergyPolynomial,
      Fintype.sum_prod_type,Fintype.sum_unique,C2] using hh)
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hl := ht (fun s a j=>F s a a j) (fun s a j => hF s a a j) (by
    simpa only [pow_one] using used_left_contact_energy_moment_le F 1)
  have hr := ht (fun s a i=>F s a i a) (fun s a i => hF s a i a) (by
    simpa only [pow_one] using used_right_contact_energy_moment_le F 1)
  have hLR : fieldEnergy (fun r=>PL r+PR r) ≤ 4*C2*E :=
    ((fieldEnergy_add PL PR).trans (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num))).trans_eq (by ring)
  have hscale : fieldEnergy (fun r => (2/(d:ℝ)) • (PL r+PR r)) ≤ C*E := by
    rw [fieldEnergy_smul]
    apply (mul_le_mul_of_nonneg_left hLR (sq_nonneg _)).trans
    have hn : (D+2:ℝ)^2 ≤ (D+4:ℝ)^4 := by
      calc
        _ ≤ ((D+4:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (D:ℝ)]) _
        _ = _ := by ring
    calc
      _ = ((1024:ℝ)*(D+2:ℝ)^2/(d:ℝ)^4)*E := by dsimp only [C2]; ring
      _ ≤ _ := by dsimp only [C]; gcongr; norm_num
  have hcoeff := used_coefficient_energy hd D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2)
  have heq : E = fieldEnergy (usedColumnCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) :=
    congrArg (expectation d m) (usedColumnNativeCoefficient_energy K)
  have h0 := fieldEnergy_add P4 (fun r => (2/(d:ℝ)) • (PL r+PR r))
  apply ((h0.trans (mul_le_mul_of_nonneg_left (add_le_add h4 hscale) (by norm_num))).trans_eq
    (by ring : 2*(C*E+C*E)=4*C*E)).trans
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hcoeff (by dsimp [C]; positivity : 0≤4*C)).trans_eq
    (by dsimp only [C,usedColumnMomentNumerator]; ring)

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end
