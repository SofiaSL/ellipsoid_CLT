import proof.polynomial.vertical.shared
import proof.polynomial.vertical.single
import proof.polynomial.vertical.recurrent.prefix_probability
import proof.polynomial.vertical.double
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.recurrent.raw

/-!
# Raw

This module collects the following parts, each in its own section:

- `forcing`: Unpropagated graph errors at each Jacobi step
- `input_energy`: Squared energy of the raw Jacobi inputs before propagation
- `input_probability`: Simultaneous bounds for the original, unpropagated Jacobi errors
- `forcing_probability`: Frobenius control of every true forcing in the unrolled MP recurrence
-/

/-! ## `forcing` -/

section

/-! # Unpropagated graph errors at each Jacobi step -/
open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution HomogeneousSourceSlices
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied FreshBoundaryCovariance
  FreshBoundaryPairContractions VerticalRepeatedRowSplit InitialWrapHermite
  MPInsertion.GaussianIBP DoubleHit HorizontalSourceMoments HorizontalSpaceSupport

variable {d m : ℕ}

private theorem fresh_remainder_eq (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    boundaryPairRemainder τ v + otherFreshCoordinateCollision τ v =
      evalPolyMatrix (fun x => v x.1 x.2) (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) -
        nativeCenteredSource τ v := by
  rw [jointCreatedOperator_source_eval τ hrow hcol v]
  have h := freshSampleCoordinateCollision_eq_single_add_single_sub_double τ v
  rw [freshCoordinateCollision_eq_pair_add_other,boundaryPairCollision_eq] at h
  change (boundaryPairLeadingMatrix τ v+boundaryPairRemainder τ v)+_=_ at h
  unfold nativeCenteredSource
  convert congrArg (fun X : Mat d => X-boundaryPairLeadingMatrix τ v) h using 1 <;> abel

theorem otherForcing_raw_decomposition (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    otherForcing H v n = rootSingleCombinedForcing H v n +
      (principalCreatedSource H v (n+1)+principalCreatedSource H v n-centeredDefectSource H v n) -
        centeredForcing H v n := by
  have hG := horizontalSpace_support hH
  have hh : ∀τ∈H.support,∀n : ℕ,
      boundaryPairRemainder (FramedShape.stem n τ) v + otherFreshCoordinateCollision (FramedShape.stem n τ) v =
      evalPolyMatrix (fun x => v x.1 x.2) (jointCreatedOperator ((FramedShape.stem n τ).toShape.matrixPolynomial d m)) -
        nativeCenteredSource (FramedShape.stem n τ) v := fun τ hτ n =>
    fresh_remainder_eq _ (FramedShape.stem_degreeFourRows n (InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ)))
      (FramedShape.stem_regularColumns n (InitialRootedWick.horizontal_source_regularColumns (hG τ hτ))) v
  have hw : (principalCreatedSource H v (n+1)+principalCreatedSource H v n-centeredDefectSource H v n) =
      evalPolyMatrix (fun x => v x.1 x.2) (jointCreatedOperator (actualFreshSourceForcingPolynomial H n)) := by
    rw [actualFreshSourceForcingPolynomial_eq_stem_and_defect]
    simp only [map_sub,map_neg,principalCreatedSource,centeredDefectSource]
    module
  rw [otherForcing_eq_single_boundary_fresh,hw]
  suffices h : boundaryPairForcing H v n + otherFreshForcing H v n =
      evalPolyMatrix (fun x => v x.1 x.2) (jointCreatedOperator (actualFreshSourceForcingPolynomial H n)) -
        centeredForcing H v n by rw [add_assoc,h,add_sub_assoc]
  simp only [actualFreshSourceForcingPolynomial,map_neg,map_sum,map_smul,map_add]
  have hform (B : FramedShape → Mat d) :
      boundaryForcingOf H B n = -(∑τ∈H.support,H τ •
        (rootPairCoefficient (FramedShape.stem n τ) d • B (FramedShape.stem n τ) + B (FramedShape.stem n τ).wrap)) := by
    cases n with
    | zero => rfl
    | succ k => simp only [boundaryForcingOf,VerticalLongNormalOccupied.root_stem_succ]
  change boundaryForcingOf H _ n + boundaryForcingOf H _ n = _ - boundaryForcingOf H _ n
  have negsub (A B : Mat d) : -A- -B= -(A-B) := by abel
  simp only [hform,←neg_add,negsub,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←smul_add,←smul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  congr 1
  have combine (a : ℝ) (u v x y s t q r : Mat d) (h : u+v=x-y) (h' : s+t=q-r) :
      a • u+s+(a • v+t)=(a • x+q)-(a • y+r) := by
    calc
      _ = a • (u+v)+(s+t) := by module
      _ = _ := by rw [h,h'];module
  exact combine _ _ _ _ _ _ _ _ _ (hh τ hτ n) (hh τ hτ (n+1))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `input_energy` -/

section

/-! # Squared energy of the raw Jacobi inputs before propagation -/
open Filter Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport UsedBoundaryMoments
  HomogeneousSourceSlices MPInsertion.GaussianIBP VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  FreshBoundaryCovariance VerticalTailVariance DoubleHit CompressedLiftGram HorizontalSourceMoments

private theorem root_return_range {d : ℕ} (hd : 0< d) (n j : ℕ) : |rootReturnCoefficientAt d n j-1|≤1 := by
  have h0 : 0≤ rootReturnCoefficientAt d n j := by unfold rootReturnCoefficientAt; positivity
  have h1 : rootReturnCoefficientAt d n j≤1 := by
    apply (div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hd))).mpr
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left (Nat.sub_le d (2*(n+j)+1)) 2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The principal single-coordinate input and its finite root defect each
have polynomial squared energy before applying a single Gram factor. -/
theorem raw_created_depth_energy {d m D S L : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) (hj : j≤ L) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let M := (V+1:ℝ)^2*((2:ℝ)^146*(V+L+2:ℝ)^15*(D+1:ℝ)^2*B^2)
    (∫v : Fin m → Fin d → ℝ,frobInner (principalCreatedSource H v j) (principalCreatedSource H v j) ∂gaussianSample d m) ≤ M ∧
    (∫v : Fin m → Fin d → ℝ,frobInner (centeredDefectSource H v j) (centeredDefectSource H v j) ∂gaussianSample d m) ≤ M := by
  intro H V M
  have hM : 0≤ M := by dsimp [M]; positivity
  have hG := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  let X (w : ℕ → ℝ) (v : Fin m → Fin d → ℝ) := ∑n∈Finset.range (V+1),
    w n • principalCreatedStemSourceLinear v j (framedSquareSlice H n)
  have hbnd (w : ℕ → ℝ) (hw : ∀n≤ V,|w n|≤1) :
      (∫v,frobInner (X w v) (X w v) ∂gaussianSample d m) ≤ M := by
    apply (weighted_slice_sum_energy hd hm' hγ hcal f hf hm b hb j hj w hw).trans
    simp only [one_pow,mul_one]
    apply (le_of_eq (show _ = M*γ^j by dsimp only [M];ring)).trans
    exact mul_le_of_le_one_right hM (pow_le_one₀ hγ hu)
  constructor
  · have he (v : Fin m → Fin d → ℝ) : X (fun _ => 1) v = -principalCreatedSource H v j := by
      simp only [X,one_smul,←map_sum,sum_framedSquareSlice H V hV]
      simp only [principalCreatedStemSourceLinear_apply,principalCreatedSource,map_neg,neg_neg]
    have h := hbnd _ (fun _ _ => abs_one.le)
    simpa only [he,frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg] using h
  · let w := fun n => rootReturnCoefficientAt d n j-1
    have he (v : Fin m → Fin d → ℝ) : X w v=centeredDefectSource H v j := by
      have h := congrArg (centeredDefectSourceLinear v j) (sum_framedSquareSlice H V hV)
      rw [map_sum] at h
      change _=centeredDefectSourceLinear v j H
      rw [←h]
      apply Finset.sum_congr rfl
      intro n _
      rw [centeredDefectSourceLinear_apply,jointCreated_rootDefect_squareSlice H
        (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ))
        (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hG τ hτ)),map_smul]
      rfl
    simpa only [he] using hbnd w (fun n _ => root_return_range hd n j)

noncomputable def rawInputEntry {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (j : Fin (L+1)) : ℝ :=
  let f := finiteCoefficientComponent H v γ L j
  let u := normalComponent H v L j
  let z := centeredComponent H v L j
  let p := principalCreatedSource H v j
  let b := centeredDefectSource H v j
  frobInner f f + u ⬝ᵥ u + frobInner z z + frobInner p p + frobInner b b

theorem rawInputEntry_nonneg {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (L : ℕ) (j : Fin (L+1)) : 0≤ rawInputEntry H v γ L j := by
  unfold rawInputEntry
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (frobInner_self_nonneg _)
    (vector_energy_nonneg _)) (frobInner_self_nonneg _)) (frobInner_self_nonneg _)) (frobInner_self_nonneg _)

theorem rawInputEntry_integrable {d m : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace) (γ : ℝ) (L : ℕ) (j : Fin (L+1)) :
    Integrable (fun v => rawInputEntry H v γ L j) (gaussianSample d m) := by
  have integ (X : (Fin m → Fin d → ℝ) → Mat d) (hX : ∀i j,IsPolyFn (fun v => X v i j)) :
      Integrable (fun v => frobInner (X v) (X v)) (gaussianSample d m) := by
    simpa only [pow_one] using frob_pow_integrable X hX 1
  have hN := normalComponent_energy_pow_integrable (d:=d) (m:=m) H L j 1
  simp only [pow_one] at hN
  exact (((((integ _ (finiteCoefficientComponent_isPolyFn H hH γ L j)).add hN).add
    (integ _ (centeredComponent_isPolyFn H L j))).add (integ _ (principalCreatedSource_isPolyFn H j))).add
    (integ _ (centeredDefectSource_isPolyFn H j)))

theorem raw_input_total_energy {d m D S L : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hγ : 1/4≤γ) (hu : γ≤3/4) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B)
    (hdim : 3*D*S+1+3*(L+2)+1≤ d) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (3*D*S+1+3*(L+2):ℕ)
    (∫v,∑j,rawInputEntry H v γ L j ∂gaussianSample d m) ≤ (L+1:ℝ)*(
      8*(D+1:ℝ)^2*B^2*d*(8*(W:ℝ)/d)^2 +
      (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*B^2/d +
      4*((V+1:ℝ)^2*2^145*((V+L+3:ℕ):ℝ)^14*(D+1:ℝ)^2*B^2/d) +
      2*((V+1:ℝ)^2*((2:ℝ)^146*(V+L+2:ℝ)^15*(D+1:ℝ)^2*B^2))) := by
  intro H V W
  let μ := gaussianSample d m
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  let F (j : Fin (L+1)) (v : Fin m → Fin d → ℝ) := finiteCoefficientComponent H v γ L j
  let N (j : Fin (L+1)) (v : Fin m → Fin d → ℝ) := normalComponent H v L j
  let Z (j : Fin (L+1)) (v : Fin m → Fin d → ℝ) := centeredComponent H v L j
  let P (j : Fin (L+1)) (v : Fin m → Fin d → ℝ) := principalCreatedSource H v j
  let J (j : Fin (L+1)) (v : Fin m → Fin d → ℝ) := centeredDefectSource H v j
  let e (X : (Fin m → Fin d → ℝ) → Mat d) := fun v => frobInner (X v) (X v)
  let u := fun j v => N j v ⬝ᵥ N j v
  have integ (X : (Fin m → Fin d → ℝ) → Mat d) (hX : ∀i j,IsPolyFn fun v => X v i j) :
      Integrable (e X) μ := by simpa only [e,pow_one] using frob_pow_integrable X hX 1
  have hF j := integ (F j) (finiteCoefficientComponent_isPolyFn H hH γ L j)
  have hZ j := integ (Z j) (centeredComponent_isPolyFn H L j)
  have hP j := integ (P j) (principalCreatedSource_isPolyFn H j)
  have hJ j := integ (J j) (centeredDefectSource_isPolyFn H j)
  have hN j : Integrable (u j) μ := by simpa only [u,N,pow_one] using normalComponent_energy_pow_integrable (m:=m) H L j 1
  have h0 : 0≤γ := (by norm_num : (0:ℝ)≤1/4).trans hγ
  have h1 : γ≤1 := hu.trans (by norm_num)
  have hcent := centered_component_total_energy (T:=L) (D:=D) hd hm' hγ hu hcal f hf hs hm b hb
  change (∫v,∑j,e (Z j) v ∂μ) ≤ _ at hcent
  rw [integral_finsetSum _ (fun j _ => hZ j)] at hcent
  have hsum : (∫v,∑j,rawInputEntry H v γ L j ∂μ) =
      (∑j, ((∫v,e (F j) v ∂μ)+(∫v,u j v ∂μ)+(∫v,e (P j) v ∂μ)+(∫v,e (J j) v ∂μ)))+
        ∑j, ∫v,e (Z j) v ∂μ := by
    rw [integral_finsetSum _ (fun j _ => rawInputEntry_integrable H hH γ L j),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have rearrange {α : Type} [MeasurableSpace α] (μ : Measure α) (a b c e f : α → ℝ)
        (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (he : Integrable e μ) (hf : Integrable f μ) :
        (∫v,a v+b v+c v+e v+f v ∂μ)=(∫v,a v ∂μ)+(∫v,b v ∂μ)+(∫v,e v ∂μ)+(∫v,f v ∂μ)+(∫v,c v ∂μ) := by
      change (∫v,((a+b+c+e) v+f v) ∂μ)=_
      rw [integral_add (((ha.add hb).add hc).add he) hf]
      change (∫v,(a+b+c) v+e v ∂μ)+_=_
      rw [integral_add ((ha.add hb).add hc) he]
      change (∫v,(a+b) v+c v ∂μ)+_+_=_
      rw [integral_add (ha.add hb) hc]
      change (∫v,a v+b v ∂μ)+_+_+_=_
      rw [integral_add ha hb]
      ring
    exact rearrange μ _ _ _ _ _ (hF j) (hN j) (hZ j) (hP j) (hJ j)
  rw [hsum]
  have hreg (j : Fin (L+1)) := raw_created_depth_energy (L:=L) (D:=D) hd hm' h0 h1 hcal f hf hs hm b hb j (by omega)
  have hnorm (j : Fin (L+1)) :
      (∫v,u j v ∂μ) ≤ (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*B^2/d := by
    have hh (p : Option ℕ) (hp : sourceDepthCost p≤ L+1) :=
      normal_source_energy (D:=D) hd h0 h1 hcal f hf hs hm b hb p hp
    by_cases hj : j.val=0
    · simpa only [u,N,normalComponent,hj,ite_true,normalSourceLinear_none] using hh none (by simp [sourceDepthCost])
    · simpa only [u,N,normalComponent,hj,ite_false,normalSourceLinear_some] using hh (some (j.val-1))
        (by dsimp only [sourceDepthCost]; omega)
  let f₀ := 8*(D+1:ℝ)^2*B^2*d*(8*(W:ℝ)/d)^2
  let n₀ := (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*B^2/d
  let p₀ := (V+1:ℝ)^2*((2:ℝ)^146*(V+L+2:ℝ)^15*(D+1:ℝ)^2*B^2)
  let z₀ := 4*((V+1:ℝ)^2*2^145*((V+L+3:ℕ):ℝ)^14*(D+1:ℝ)^2*B^2/d)
  have hj (j : Fin (L+1)) : (∫v,e (F j) v ∂μ)+(∫v,u j v ∂μ)+(∫v,e (P j) v ∂μ)+(∫v,e (J j) v ∂μ) ≤ f₀+n₀+p₀+p₀ := by
    have hfE : (∫v,e (F j) v ∂μ)≤ f₀ := finiteCoefficientComponent_energy h0 h1 hcal f hf hs hm b hb hdim j
    exact add_le_add (add_le_add (add_le_add hfE (hnorm j)) (hreg j).1) (hreg j).2
  have hcE : (∑j, ∫v,e (Z j) v ∂μ)≤(L+1:ℝ)*z₀ := hcent
  apply (add_le_add (Finset.sum_le_sum (fun j _ => hj j)) hcE).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change (L+1:ℝ)*(f₀+n₀+p₀+p₀)+(L+1:ℝ)*z₀=(L+1:ℝ)*(f₀+n₀+z₀+2*p₀)
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `input_probability` -/

section

/-! # Simultaneous bounds for the original, unpropagated Jacobi errors -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied RemainingScaffold.VerticalLong
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.VerticalLong.DoubleHit
  HorizontalSourceMoments MPInsertion.GaussianIBP VerticalTailVariance CompressedLiftGram
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem raw_energy_rate {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ, 0≤ A ∧ ∀ᶠ d in atTop,
      (∫v,∑j,rawInputEntry (horizontalSource c d) v (aspect d (m d)) (T d+1) j ∂gaussianSample d (m d)) ≤
        A*(K d:ℝ)^37 := by
  let C₀ := 45*(polynomialSizeCutoff+1)+10
  let C := 5*C₀+30
  let a := 512*15^2*5^2*C^2
  let b := C^2*256*C^4*15^2*5^2
  let c₁ := 4*(C^2*2^145*C^14*15^2*5^2)
  let e := 2*(C^2*((2:ℝ)^146*C^15*15^2*5^2))
  have hC₀ : 0< C₀ := by norm_num [C₀,polynomialSizeCutoff]
  have hC : 0< C := by dsimp only [C];positivity
  refine ⟨3*(a+b+c₁+e),by dsimp [a,b,c₁,e];positivity,?_⟩
  have hlim := (polynomialDegree.pow_div_dimension 2 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hlim
  filter_upwards [ha.aspect_range,hc,hv,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    hlim.eventually_le_const (inv_pos.mpr hC),feedback_dimensions ha] with d hg h1 hvar hcap hk hd hroom hdims
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d+1
  let W := 3*D*S+1+3*(L+2)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hk2 : 1≤ k^2 := one_le_pow₀ hk1
  have hk12 : k≤ k^2 := by simpa using (pow_le_pow_right₀ hk1 (show 1≤2 by decide))
  obtain ⟨hD,hT,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (T d:ℝ)+1≤2*k at hT
  change (V:ℝ)+1≤ C₀*k^2 at hV
  change (V+T d+2:ℝ)≤ C₀*k^2 at hW
  have hL : (L:ℝ)+1≤3*k := by dsimp only [L]; push_cast;linarith only [hk1,hT]
  have hV' : (V:ℝ)+1≤ C*k^2 := by dsimp only [C];nlinarith only [hV,mul_nonneg hC₀.le (sq_nonneg k)]
  have hW' : (W:ℝ)+1≤ C*k^2 := by
    have he : W=V+3*(L+2) := by dsimp only [W,V];simp only [Nat.mul_assoc]
    rw [he]; push_cast;dsimp only [C]
    nlinarith only [hV,hL,hk12,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hgW : ((4*(V+L+1)+3:ℕ):ℝ)≤ C*k^2 := by
    push_cast;dsimp only [C,L];push_cast
    nlinarith only [hW,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hgZ : ((V+L+3:ℕ):ℝ)≤ C*k^2 := by
    push_cast;dsimp only [L,C];push_cast
    nlinarith only [hW,hk2,mul_nonneg hC₀.le (sq_nonneg k)]
  have hgP : (V+L+2:ℝ)≤ C*k^2 := by push_cast at hgZ;linarith only [hgZ]
  have hdim : W+1≤ d := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hroom) hC.le
    rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh
    exact_mod_cast hW'.trans hh
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];exact le_of_eq (by ring)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have he := raw_input_total_energy (D:=D) (L:=L) hd hdims.2.1 hg.1 hg.2 hcal
    f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d))
    (activationCoefficients_abs_le _) hdim
  apply he.trans
  have finite_scale : 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2 ≤ 512*(D+1:ℝ)^2*5^2*(W:ℝ)^2 := by
    rw [show 8*(D+1:ℝ)^2*5^2*d*(8*(W:ℝ)/d)^2=512*(D+1:ℝ)^2*5^2*(W:ℝ)^2/d by field_simp;ring]
    exact div_le_self (by positivity) hd1
  have Wcap : (W:ℝ)≤ C*k^2 := by linarith only [hW']
  have hF : 512*(D+1:ℝ)^2*5^2*(W:ℝ)^2 ≤ a*k^36 := calc
    _ ≤ 512*(15*k)^2*5^2*(C*k^2)^2 := by gcongr
    _ = a*k^6 := by dsimp only [a];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [a]; positivity)
  have hN : (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2/d≤ b*k^36 := calc
    _ ≤ (C*k^2)^2*256*(C*k^2)^4*(15*k)^2*5^2 := (div_le_self (by positivity) hd1).trans (by gcongr)
    _ = b*k^14 := by dsimp only [b];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [b]; positivity)
  have hZ : 4*((V+1:ℝ)^2*2^145*((V+L+3:ℕ):ℝ)^14*(D+1:ℝ)^2*5^2/d)≤ c₁*k^36 := calc
    _ ≤ 4*((C*k^2)^2*2^145*(C*k^2)^14*(15*k)^2*5^2) :=
      mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hd1).trans (by gcongr)) (by norm_num)
    _ = c₁*k^34 := by dsimp only [c₁];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [c₁]; positivity)
  have hP : 2*((V+1:ℝ)^2*((2:ℝ)^146*(V+L+2:ℝ)^15*(D+1:ℝ)^2*5^2))≤ e*k^36 := calc
    _ ≤ 2*((C*k^2)^2*(2^146*(C*k^2)^15*(15*k)^2*5^2)) := by gcongr
    _ = _ := by dsimp only [e];ring
  apply (mul_le_mul hL (add_le_add (add_le_add (add_le_add (finite_scale.trans hF) hN) hZ) hP)
    (by positivity) (by positivity)).trans_eq
  ring

theorem raw_input_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀j,
      rawInputEntry (horizontalSource c d) v (aspect d (m d)) (T d+1) j≤(d:ℝ)^(1/3:ℝ)) := by
  obtain ⟨A,_,hE⟩ := raw_energy_rate c ha hc hv
  have hlim := (polynomialDegree.pow_div_dimension 37 (t:=1/3) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hR := hlim.const_mul A
  rw [mul_zero] at hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hR) (.of_forall fun _ => zero_le)
  filter_upwards [hE,hc,eventually_ge_atTop (1:ℕ)] with d he h1 hd
  let f := fun (v : Fin (m d) → Fin d → ℝ) j => rawInputEntry (horizontalSource c d) v (aspect d (m d)) (T d+1) j
  let R := (d:ℝ)^(1/3:ℝ)
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0< R := Real.rpow_pos_of_pos hd0 _
  have hH : horizontalSource c d ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hi := integrable_finsetSum Finset.univ (fun j _ =>
    rawInputEntry_integrable (d:=d) (m:=m d) (horizontalSource c d) hH (aspect d (m d)) (T d+1) j)
  apply ((hi.div_const R).measure_le_integral (.of_forall fun v => div_nonneg
    (Finset.sum_nonneg fun i _ => rawInputEntry_nonneg _ _ _ _ i) hpos.le) ?_).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right he hpos.le).trans_eq (by ring))
  · intro v hv'
    change ¬∀j,f v j≤ R at hv'
    push Not at hv'
    obtain ⟨j,hj⟩ := hv'
    exact (one_le_div hpos).mpr (hj.le.trans (Finset.single_le_sum
      (fun i _ => rawInputEntry_nonneg _ _ _ _ i) (Finset.mem_univ j)))

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `forcing_probability` -/

section

/-! # Frobenius control of every true forcing in the unrolled MP recurrence -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied RemainingScaffold.VerticalLong
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.VerticalLong.DoubleHit
  HorizontalSourceMoments MPInsertion.GaussianIBP VerticalTailVariance CompressedLiftGram
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem component_le_entry {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (j : Fin (L+1)) {B : ℝ} (hj : rawInputEntry H v γ L j≤ B) :
    let E := fun X : Mat d => frobInner X X
    E (finiteCoefficientComponent H v γ L j)≤ B ∧
    normalComponent H v L j ⬝ᵥ normalComponent H v L j≤ B ∧ E (centeredComponent H v L j)≤ B ∧
    E (principalCreatedSource H v j)≤ B ∧ E (centeredDefectSource H v j)≤ B := by
  intro E
  unfold rawInputEntry at hj
  obtain ⟨hf,hn,hz,hp,hb⟩ := And.intro (frobInner_self_nonneg (finiteCoefficientComponent H v γ L j))
    (And.intro (vector_energy_nonneg (normalComponent H v L j)) (And.intro (frobInner_self_nonneg (centeredComponent H v L j))
    (And.intro (frobInner_self_nonneg (principalCreatedSource H v j)) (frobInner_self_nonneg (centeredDefectSource H v j)))))
  dsimp only [E]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem used_row_raw_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let M := usedRowCorrection v (horizontalSource c d)
      frobInner M M ≤ (d:ℝ)^(1/3:ℝ)) := by
  apply (raw_input_good c ha hc hv).mono
  exact .of_forall fun d v h => (component_le_entry _ v _ _ 0 (h 0)).1

/-- Simultaneous over the original logarithmic horizon, before multiplying
by either the outer MP polynomial or the sample measurement map. -/
theorem raw_forcing_frob_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀n≤ T d,
      let Z := horizontalMPError (horizontalSource c d) v (aspect d (m d)) n
      frobInner Z Z ≤ 256*((d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8)) := by
  apply (((raw_input_good c ha hc hv).and (raw_root_forcing_frob_good c ha hc hv)).and
    (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,hc,polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg h1 hk v h n hn
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let E := fun X : Mat d => frobInner X X
  let B := (d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8
  let j : Fin (T d+1+1) := ⟨n+1,by dsimp; omega⟩
  let i : Fin (T d+1+1) := ⟨n,by dsimp; omega⟩
  have hB : (d:ℝ)^(1/3:ℝ)≤ B := le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (one_le_pow₀ (by exact_mod_cast hk : 1≤(K d:ℝ)))
  obtain ⟨hF,hN,hZ,hP,_⟩ := component_le_entry H v γ _ j ((h.1.1 j).trans hB)
  obtain ⟨_,_,_,hP₀,hD⟩ := component_le_entry H v γ _ i ((h.1.1 i).trans hB)
  simp only [finiteCoefficientComponent,normalComponent,centeredComponent,j,Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel] at hF hN hZ
  have hNR : E (normalForcing H v n)≤4*B := by
    rw [normalForcing]
    exact (VerticalLongNormalOccupied.frob_neg_self _).le.trans ((offdiagLift_frob_le_of_mp_window v hg.1 hg.2
      h.2.1 _).trans (mul_le_mul_of_nonneg_left hN (by norm_num)))
  have hR := h.1.2 n hn
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  rw [actual_horizontalMPError_eq_finite_add_remainder H hH,collisionForcing_eq_normal_add_other,
    otherForcing_raw_decomposition H hH]
  let P := principalCreatedSource H v (n+1)+principalCreatedSource H v n
  let D := P-centeredDefectSource H v n
  let R := rootSingleCombinedForcing H v n+D
  let Z := R-centeredForcing H v n
  have hsub (X Y : Mat d) : E (X-Y)≤2*(E X+E Y) := by
    simpa only [sub_eq_add_neg,E,VerticalLongNormalOccupied.frob_neg_self] using frob_two_add_le X (-Y)
  have hP' : E P≤4*B := (frob_two_add_le _ _).trans (by linarith only [hP,hP₀])
  have hD' : E D≤10*B := (hsub _ _).trans (by linarith only [hP',hD])
  have hR' : E R≤22*B := (frob_two_add_le _ _).trans (by linarith only [hR,hD'])
  have hZ' : E Z≤46*B := (hsub _ _).trans (by linarith only [hR',hZ])
  have hN' : E (normalForcing H v n+Z)≤100*B := (frob_two_add_le _ _).trans (by linarith only [hNR,hZ'])
  have hB0 : 0≤ B := by dsimp only [B];positivity
  exact (frob_two_add_le _ _).trans (by linarith only [hF,hN',hB0])

end EllipsoidFitting.Quantitative.polynomialWitness

end
