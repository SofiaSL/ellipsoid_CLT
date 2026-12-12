import graph.polynomial.vertical.radial_pin
import proof.polynomial.vertical.fresh.pin_transfer
import graph.mp.series_coefficient_support
import proof.polynomial.vertical.recurrent.radial
import proof.polynomial.vertical.recurrent.prefix_bounds
import graph.offdiag.tracefree.diagonal

/-!
# Radial pin

This module collects the following parts, each in its own section:

- `radial_pin_transfer`: Physical column tests of fresh coefficients multiplied by the centered row radius
- `radial_pin_source`: The Euclidean energy of the physical radial test at every proper stem
-/

/-! ## `radial_pin_transfer` -/

section

/-! # Physical column tests of fresh coefficients multiplied by the centered row radius -/

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne RadialGaussianStein
  VerticalLongNormalOccupied VerticalRepeatedRowSplit FreshBoundaryCovariance MPInsertion.GaussianIBP
  VerticalRootPairWick HorizontalSourceMoments VerticalLongFiniteCoefficients VerticalTailVariance
variable {d m n k : ℕ}

private theorem selected_radial_energy (hd : 0< d) (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (hef : ∀a b,e a≠f b) (Y : (Fin n → Fin d → ℝ) → Mat d)
    (hY : ∀i j,IsPolyFn (fun t=>Y t i j)) (hs : ∀t,(Y t).IsSymm) (hz : ∀t i,Y t i i=0) :
    let X := fun v : Fin m → Fin d → ℝ => ∑i : Fin d,(∑r : Fin k,
      radialPinRow (Y (fun a=>v (e a))) i r (fun b=>v (f b)))^2
    Integrable X (gaussianSample d m) ∧ (∫v,X v ∂gaussianSample d m) ≤
      (d:ℝ)*(k:ℝ)*64*16^4*((d:ℝ)⁻¹)^5*∫t,frobInner (Y t) (Y t) ∂gaussianSample d n := by
  intro X
  let μ := gaussianSample d m
  let ν := gaussianSample d n
  let η := gaussianSample d k
  let φ := fun v : Fin m → Fin d → ℝ => (fun a=>v (e a),fun b=>v (f b))
  let Z := fun z : (Fin n → Fin d → ℝ) × (Fin k → Fin d → ℝ) =>
    ∑i : Fin d,(∑r : Fin k,radialPinRow (Y z.1) i r z.2)^2
  let C := (d:ℝ)*(k:ℝ)*64*16^4*((d:ℝ)⁻¹)^5
  have hν : SigmaFinite ν := by dsimp only [ν]; infer_instance
  have hη : SigmaFinite η := by dsimp only [η]; infer_instance
  have he : Integrable (fun t=>frobInner (Y t) (Y t)) ν := by
    simpa only [pow_one] using frob_pow_integrable Y hY 1
  have h0 (z) : 0≤ Z z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have H (t) : (∫v,Z (t,v) ∂η)≤ C*frobInner (Y t) (Y t) := by
    simpa only [Finset.card_univ,Fintype.card_fin] using radialPin_energy hd (Y t) (hs t) (hz t) (Finset.univ : Finset (Fin k))
  have hcont (i j : Fin d) : Continuous (fun t=>Y t i j) := (hY i j).continuous
  have hzc : Continuous Z := by
    dsimp only [Z,radialPinRow,activePinRow,sqRadius,centeredSquareCoordinate,Matrix.mulVec,dotProduct]
    fun_prop
  have hsec (t) : Integrable (fun v=>Z (t,v)) η :=
    (IsPolyFn.sum _ fun i _ => (IsPolyFn.sum _ fun r _ => radialPinRow_poly (Y t) i r).pow 2).integrable
  have htot := (he.const_mul C).mono' hzc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t=>by rw [Real.norm_of_nonneg (integral_nonneg fun v=>h0 (t,v))];exact H t)
  have hI : Integrable Z (ν.prod η) := by
    apply (integrable_prod_iff hzc.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (h0 _)] using And.intro (.of_forall hsec) htot
  have hp := selected_blocks_preserving (d:=d) e f hef
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hI,?_⟩
  change (∫v,Z (φ v) ∂μ)≤_
  rw [←integral_map (f:=Z) hp.measurable.aemeasurable hzc.aestronglyMeasurable,
    show Measure.map φ μ=ν.prod η from hp.map_eq,integral_prod Z hI]
  exact (integral_mono htot (he.const_mul C) H).trans_eq (integral_const_mul _ _)

noncomputable def radialFreshPin (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,(sqRadius (v r)-1)*centeredSquareCoordinate v (r,i)*actualFreshCoefficient H v r

private noncomputable def radialMaskPin (p : ℝ) (H : FramedCombination) (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,(sqRadius (v r)-1)*centeredSquareCoordinate v (r,i)*(∑τ∈H.support,
    H τ*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r))

private theorem radialMaskPin_eval {p : ℝ} (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀r,b r=false ↔ r∈Set.range e)
    (f : Fin k ↪ Fin m) (hf : ∀r,b r=true ↔ r∈Set.range f)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    radialMaskPin p H b v i=∑r,radialPinRow (evaluateFramed (fun a=>v (e a)) (compensatedFrame p H)) i r
      (fun a=>v (f a)) := by
  let g := fun r=> (sqRadius (v r)-1)*centeredSquareCoordinate v (r,i)*(∑τ∈H.support,
    H τ*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r))
  let S := Finset.univ.image f
  have hfS (r : Fin m) : r∈S ↔ b r=true := by simp only [S,Finset.mem_image,Finset.mem_univ,true_and];exact (hf r).symm
  calc
    _ = ∑r∈S,g r := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro r _ hr
      have hpass : b r=false := by simpa only [hfS,Bool.not_eq_true] using hr
      simp only [splitFreshSampleWeight_eq_zero_of_passive _ v b r hpass,mul_zero,Finset.sum_const_zero]
    _ = _ := by
      rw [show S=Finset.univ.image f from rfl,Finset.sum_image f.injective.injOn]
      apply Finset.sum_congr rfl
      intro a _
      have ha := (hf _).mpr ⟨a,rfl⟩
      simp only [g,radialPinRow,activePinRow,compensatedFrame,evaluate_weightedSourceCombination,
        weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_mulVec,
        dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
        splitFreshSampleWeight_eq_passive_quadratic _ e b he v (f a) ha,mul_assoc]
      rfl

theorem radialFreshPin_energy (hd : 0< d) (p : ℝ) (hp : 0< p) (hu : p<1) (H : FramedCombination) (B : ℝ)
    (hs : ∀ n ≤ m,∀v : Fin n → Fin d → ℝ,(evaluateFramed v (compensatedFrame p H)).IsSymm)
    (hE : ∀ n ≤ m, let Y := fun v : Fin n → Fin d → ℝ => evaluateFramed v (compensatedFrame p H)
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ B) :
    (∫v,∑i : Fin d,(radialFreshPin H v i)^2 ∂gaussianSample d m)≤
      (d:ℝ)*(m:ℝ)*64*16^4*((d:ℝ)⁻¹)^5*B := by
  classical
  let μ := gaussianSample d m
  let C := (d:ℝ)*(m:ℝ)*64*16^4*((d:ℝ)⁻¹)^5*B
  have hblocks (b : Fin m → Bool) : ∃k,∃f : Fin k ↪ Fin m,∀r,b r=true ↔ r∈Set.range f := by
    obtain ⟨k,f,hf⟩ := exists_passiveSampleEmbedding (fun r => !(b r))
    exact ⟨k,f,fun r => by simpa only [Bool.not_eq_false'] using hf r⟩
  choose n e he using fun b : Fin m → Bool => exists_passiveSampleEmbedding b
  choose k f hf using hblocks
  let W (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) := ∑i : Fin d,(radialMaskPin p H b v i)^2
  have hb (b : Fin m → Bool) : Integrable (W b) μ ∧ (∫v,W b v ∂μ)≤ C := by
    have hn : n b ≤ m := by simpa using Fintype.card_le_of_embedding (e b)
    have hk : k b ≤ m := by simpa using Fintype.card_le_of_embedding (f b)
    have hdj (a j) : e b a≠f b j := by
      intro hh
      have h₁ := (he b _).mpr ⟨a,rfl⟩
      have h₂ := (hf b _).mpr ⟨j,hh.symm⟩
      rw [h₁] at h₂
      contradiction
    let Y := fun v : Fin (n b) → Fin d → ℝ => evaluateFramed v (compensatedFrame p H)
    have hz (t : Fin (n b) → Fin d → ℝ) (i : Fin d) : Y t i i=0 := by
      simp only [Y,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]
    obtain ⟨hI,hM⟩ := selected_radial_energy hd (e b) (f b) hdj Y (evaluateFramed_isPolyFn _) (hs _ hn) hz
    dsimp only [W]
    simp_rw [radialMaskPin_eval H b (e b) (he b) (f b) (hf b)]
    refine ⟨hI,hM.trans ?_⟩
    have hE0 : 0≤∫v,frobInner (Y v) (Y v) ∂gaussianSample d (n b) := integral_nonneg fun _=>frobInner_self_nonneg _
    dsimp only [C]
    gcongr
    exact hE _ hn
  let V := fun v=>∑b : Fin m → Bool,maskMass p b*W b v
  have hI : Integrable V μ := integrable_finsetSum _ fun b _ => (hb b).1.const_mul _
  have hpoint (v : Fin m → Fin d → ℝ) : ∑i,(radialFreshPin H v i)^2≤ V v := by
    have heq (i : Fin d) : radialFreshPin H v i=∑b : Fin m → Bool,maskMass p b*radialMaskPin p H b v i := by
      simp only [radialFreshPin,actualFreshCoefficient,rootPairFreshSampleWeight_eq_sparse_average hp hu,
        Finset.mul_sum,radialMaskPin]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_congr rfl fun τ _=> by ring
    dsimp only [V,W]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (b : Fin m → Bool) (i : Fin d)=>_)]
    apply Finset.sum_le_sum
    intro i _
    rw [heq]
    simpa only [mul_one,one_pow,maskMass_sum] using
      MPInverse.finite_weighted_pair_square_le Finset.univ (maskMass p) (fun b=>radialMaskPin p H b v i)
        (fun _=>1) (fun b _=>maskMass_nonneg hp.le hu.le b)
  apply (integral_mono_of_nonneg (ae_of_all _ fun v=>Finset.sum_nonneg fun _ _=>sq_nonneg _) hI
    (ae_of_all _ hpoint)).trans
  dsimp only [V]
  rw [integral_finsetSum _ (fun b _=>(hb b).1.const_mul _)]
  simp_rw [integral_const_mul]
  apply (Finset.sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (hb b).2 (maskMass_nonneg hp.le hu.le b)).trans_eq
  rw [←Finset.sum_mul,maskMass_sum,one_mul]

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `radial_pin_source` -/

section

/-! # The Euclidean energy of the physical radial test at every proper stem -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne RadialGaussianStein
  FreshBoundaryCovariance MPInsertion.GaussianIBP RemainingScaffold.FreshQuadraticGate
  RemainingScaffold.RadialCoefficientTransfer VerticalRootPairWick HorizontalSourceMoments
  VerticalLongFiniteCoefficients VerticalTailVariance VerticalRepeatedRowSplit
variable {d m : ℕ}

theorem radial_coordinates_pin (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    (centeredSquareCoordinates v)ᵀ *ᵥ rootRadialCoordinates H v=
      radialFreshPin (initialRootWeightedSource d H) v := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,centeredSquareCoordinates,
    rootRadialCoordinates,radialFreshPin]
  exact Finset.sum_congr rfl fun _ _=> by ring

theorem radial_coordinates_pin_energy {D S : ℕ} (hd : 0< d) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (t : Option ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) t
    let N := D*S+sourceDepthCost t
    (∫v : Fin m → Fin d → ℝ,∑i,(((centeredSquareCoordinates v)ᵀ *ᵥ rootRadialCoordinates H v) i)^2
      ∂gaussianSample d m) ≤ 64*16^4*2*(D+1:ℝ)^2*B^2*(8*(N+1:ℝ))^2/d := by
  intro H N
  let p := sparseRootRate N
  let Z := initialRootWeightedSource d H
  let M := 2*(D+1:ℝ)^2*B^2*d*(8*((N:ℝ)+1))^2
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have he : compensatedFrame p Z=weightedSourceCombination (sparsePassiveWeight p d) H := by
    rw [show Z=initialRootWeightedSource d H from rfl,compensatedFrame,initialRootWeightedSource,weightedSourceCombination_compose]
    congr 1
    funext τ
    exact mul_comm _ _
  have hsym (n : ℕ) (_ : n ≤ m) (v : Fin n → Fin d → ℝ) :
      (evaluateFramed v (compensatedFrame p Z)).IsSymm := by
    rw [he]
    exact sparsePassive_symm _ (properHorizontalPolynomial_mem_horizontalSpace b D f hf) p t v
  have hbudget (n : ℕ) (hn : n ≤ m) :
      (∫v : Fin n → Fin d → ℝ,frobInner (evaluateFramed v (compensatedFrame p Z))
        (evaluateFramed v (compensatedFrame p Z)) ∂gaussianSample d n)≤ M := by
    rw [he]
    exact sparsePassive_source_energy (D:=D) hd hγ hu
      ((div_le_div_of_nonneg_right (show (n:ℝ) ≤ (m:ℝ) by exact_mod_cast hn) (sq_nonneg _)).trans hcal)
      f hf hs hm b hb t
  simp_rw [radial_coordinates_pin]
  apply (radialFreshPin_energy hd p hp hp' Z M hsym hbudget).trans
  have hmR : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
  calc _ ≤ (d:ℝ)*(d:ℝ)^2*64*16^4*((d:ℝ)⁻¹)^5*M := by dsimp only [M];gcongr
       _ = _ := by dsimp only [M];field_simp

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
