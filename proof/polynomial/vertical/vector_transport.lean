import graph.polynomial.vertical.column_source_fluctuation
import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.scalar.mean
import graph.offdiag.tracefree.diagonal
import proof.polynomial.vertical.scalar.transport
import proof.offdiag_jacobi_series

/-!
# Vector transport

This module collects the following parts, each in its own section:

- `gradient_pin_source`: Squared physical-pin energy of a signed stem gradient, including the horizontal input
- `horizontal_jacobi`: Exact free Jacobi forcings of the measured proper horizontal stems
- `vector_transport`: Euclidean vector tests through the polynomial inverse
-/

/-! ## `gradient_pin_source` -/

section

/-! # Squared physical-pin energy of a signed stem gradient, including the horizontal input -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP FreshBoundaryUsedRows GramRankOne
  RemainingScaffold.VerticalLong.SingleHitDefect GaussianGraphEnergy HorizontalSpaceSupport
  HomogeneousSourceSlices DoubleHitMoments CompressedLiftGram VerticalTailVariance
  VerticalLongFiniteCoefficients FreshBoundaryCovariance
variable {d m : ℕ}

private noncomputable def physicalPinPolynomial (P : Fin m → SamplePoly d m) (i : Fin d) :=
  ∑r,boundaryH2Polynomial r i*P r

private theorem physicalPin_sum {I : Type*} [Fintype I] (P : I→ Fin m→ SamplePoly d m) (i : Fin d) :
    physicalPinPolynomial (fun r=>∑k,P k r) i=∑k,physicalPinPolynomial (P k) i := by
  simp only [physicalPinPolynomial,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem framed_gradient_row_degree (H : FramedCombination) (hr : ∀τ∈H.support,τ.DegreeFourRows) (r : Fin m) :
    let K := fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2
    rowNumberOperator r (initialDerivativeCoordinatesPolynomial K r)=(4:ℝ) • initialDerivativeCoordinatesPolynomial K r := by
  intro K
  have hdg (a b j : Fin d) : rowNumberOperator r (MvPolynomial.pderiv (r,j) (K (a,b)))=
      (3:ℝ) • MvPolynomial.pderiv (r,j) (K (a,b)) := by
    have hz := freshSourceLinear_framed_derivative_zero (d:=d) H hr r j a b
    rw [freshSourceLinear_framed_eq_source_sub_occupied H hr r,Matrix.sub_apply,map_sub] at hz
    dsimp only [K]
    rw [sub_eq_zero.mp hz]
    simpa only [show (4:ℝ)-1=3 by norm_num] using
      rowNumber_pderiv_eigenvector r _ 4 (signedOccupiedSourceMatrix_row_degree H hr r a b) j
  have hcreate (a b i j : Fin d) : rowNumberOperator r (creationOperator d (r,i) (MvPolynomial.pderiv (r,j) (K (a,b))))=
      (4:ℝ) • creationOperator d (r,i) (MvPolynomial.pderiv (r,j) (K (a,b))) := by
    change rowNumberOperator r (gaussianCreation (r,i) (MvPolynomial.pderiv (r,j) (K (a,b)))) = (4:ℝ) • gaussianCreation (r,i) (MvPolynomial.pderiv (r,j) (K (a,b)))
    simpa only [show (3:ℝ)+1=4 by norm_num] using rowNumber_creation_eigenvector r i _ 3 (hdg a b j)
  simp only [initialDerivativeCoordinatesPolynomial,rowNumberOperator_smul,rowNumberOperator_sum,
    rowNumberOperator_add,hcreate,Finset.smul_sum,smul_add,smul_smul,mul_comm (4:ℝ) (d:ℝ)⁻¹]

private theorem gradient_pin_slice (hd : 0< d) (H : FramedCombination) (hr : ∀τ∈H.support,τ.DegreeFourRows)
    (N : ℕ) (hK : ∀a b,framedPolynomial d m H a b∈chaosSubmodule d N) :
    let K := fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2
    let P := initialDerivativeCoordinatesPolynomial K
    fieldEnergy (physicalPinPolynomial P)≤(2^19*(N+4:ℝ)^3/(d:ℝ)^2)*fieldEnergy K := by
  intro K P
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hp (r) : P r∈chaosSubmodule d (N-1+1) := by
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro ij _
    exact Submodule.add_mem _ (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
      (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
  have he (i : Fin d) : expectation d m ((physicalPinPolynomial P i)^2)≤
      (4096*((N-1+1:ℕ)+3:ℝ)/(d:ℝ)^2)*fieldEnergy P := by
    simpa only [physicalPinPolynomial,occupiedPinSquareEnergy,fieldEnergy,hilbertEnergyPolynomial,map_sum] using
      occupied_pin_column_energy hd (N-1+1) P hp (framed_gradient_row_degree H hr) i
  have hE := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd N K (fun ij=>hK _ _) 1
  simp only [pow_one,mul_one,Nat.cast_one] at hE
  change fieldEnergy P≤128*(N+1:ℝ)^2/d*fieldEnergy K at hE
  have hpos := fieldEnergy_nonneg K
  have hn : ((N-1+1:ℕ):ℝ)+3≤ N+4 := by exact_mod_cast (show N-1+1+3≤ N+4 by omega)
  have hcoef : 4096*((N-1+1:ℕ)+3:ℝ)/(d:ℝ)^2≤4096*(N+4:ℝ)/(d:ℝ)^2 := by gcongr
  rw [show fieldEnergy (physicalPinPolynomial P)=∑i,expectation d m ((physicalPinPolynomial P i)^2) from map_sum ..]
  apply (Finset.sum_le_sum fun i _=>he i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (d:ℝ)*(_*fieldEnergy P)≤_
  calc _ ≤ (d:ℝ)*((4096*(N+4:ℝ)/(d:ℝ)^2)*(128*(N+4:ℝ)^2/d*fieldEnergy K)) := by
         apply mul_le_mul_of_nonneg_left _ hd0.le
         apply mul_le_mul hcoef (hE.trans ?_) (fieldEnergy_nonneg _) (by positivity)
         gcongr;linarith
       _ = _ := by field_simp;ring

theorem stem_gradient_pin_energy {D S : ℕ} (hd : 0 < d) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    (∫v : Fin m → Fin d → ℝ, ∑i,(((centeredSquareCoordinates v)ᵀ *ᵥ stemGradient H p v) i)^2 ∂gaussianSample d m) ≤
      2^20*(V+1:ℝ)^2*(4*(V+sourceDepthCost p)+4:ℝ)^3*(D+1:ℝ)^2*B^2/d := by
  intro H V
  let K := fun (X : FramedCombination) (ij : Fin d × Fin d) => framedPolynomial d m (sourceMap X p) ij.1 ij.2
  let P := fun X => initialDerivativeCoordinatesPolynomial (K X)
  let M := 2^20*(4*(V+sourceDepthCost p)+4:ℝ)^3*(D+1:ℝ)^2*B^2/d
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hg := horizontalSpace_support hH
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hslice (n : Fin (V+1)) : fieldEnergy (physicalPinPolynomial (P (framedSquareSlice H n))) ≤ M := by
    let X := framedSquareSlice H n
    let J := 4*(n.val+sourceDepthCost p)
    have hK (ij) : K X ij∈chaosSubmodule d J := sourceMap_squareSlice_chaos H hg n p ij.1 ij.2
    have hsource : fieldEnergy (K X) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he' := source_slice_energy (D:=D) hd hγ hu hcal f hf hm b hb n.val p
      change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (K X)) ∂gaussianSample d m) ≤ _
      simpa only [hilbertEnergyPolynomial,map_sum,map_pow,K,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,X,H] using he'
    have hr := sourceMap_degreeFourRows X (fun τ hτ=>hg τ (framedSquareSlice_support_subset H n hτ)) p
    have hh := gradient_pin_slice hd (sourceMap X p) hr J (fun a b=>hK (a,b))
    have hn : (n.val:ℝ)≤ V := by exact_mod_cast (by omega : n.val≤ V)
    have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    apply hh.trans
    calc _ ≤ (2^19*(4*(V+sourceDepthCost p)+4:ℝ)^3/(d:ℝ)^2)*(2*(D+1:ℝ)^2*B^2*d) := by
           apply mul_le_mul _ hsource (fieldEnergy_nonneg _) (by positivity)
           dsimp only [J];push_cast;gcongr
         _ = M := by dsimp only [M];field_simp
  have hsum : P H = fun r => ∑ n : Fin (V+1), P (framedSquareSlice H n) r := by
    have hsumK : K H = fun ij => ∑ n∈Finset.range (V+1), K (framedSquareSlice H n) ij := by
      funext ij
      simpa only [K,framedPolynomial,sourceMap,Finsupp.mapDomain_finsetSum,map_sum,Matrix.sum_apply] using
        (congrArg (fun X => framedPolynomial d m (sourceMap X p) ij.1 ij.2) (sum_framedSquareSlice H V hV)).symm
    funext r
    rw [Fin.sum_univ_eq_sum_range (fun n => P (framedSquareSlice H n) r)]
    exact (congrArg (fun x => initialDerivativeCoordinatesPolynomial x r) hsumK).trans
      (initialDerivativeCoordinatesPolynomial_sum _ _ _)
  have he : (∫v : Fin m → Fin d → ℝ, ∑i,(((centeredSquareCoordinates v)ᵀ *ᵥ stemGradient H p v) i)^2
      ∂gaussianSample d m)=fieldEnergy (physicalPinPolynomial (P H)) := by
    change _ = ∫v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (hilbertEnergyPolynomial (physicalPinPolynomial (P H))) ∂gaussianSample d m
    simp only [stemGradient,hilbertEnergyPolynomial,map_sum,map_pow,physicalPinPolynomial,boundaryH2Polynomial,map_mul,
      map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      centeredSquareCoordinates,centeredSquareCoordinate,one_div,P,K]
  rw [he,hsum]
  simp_rw [show physicalPinPolynomial (fun r => ∑n : Fin (V+1),P (framedSquareSlice H n) r)=
    fun i=>∑n : Fin (V+1),physicalPinPolynomial (P (framedSquareSlice H n)) i from funext (physicalPin_sum _)]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => physicalPinPolynomial (P (framedSquareSlice H n)))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hslice n) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `horizontal_jacobi` -/

section

/-! # Exact free Jacobi forcings of the measured proper horizontal stems -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion CompressedLiftGram WrapTelescope MPForcedRecurrence JacobiKernel
  VerticalLongFiniteCoefficients VerticalRepeatedRowSplit VerticalMPCollision FreshBoundaryCovariance VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def measuredHorizontalStem (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (j : ℕ) : Mat d :=
  evaluateFramed v (sourceMap H (boundarySourceDepth j))

@[simp] theorem measuredHorizontalStem_zero (H : FramedCombination) (v : Fin m→ Fin d→ℝ) :
    measuredHorizontalStem H v 0=evaluateFramed v H := by rw [measuredHorizontalStem,boundarySourceDepth,sourceMap_none]

@[simp] theorem measuredHorizontalStem_succ (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (j : ℕ) :
    measuredHorizontalStem H v (j+1)=horizontalStem H v j := evaluate_sourceMap_some H v j

theorem measuredHorizontalStem_symm (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) (j : ℕ) :
    (measuredHorizontalStem H v j).IsSymm := by
  cases j with
  | zero => rw [measuredHorizontalStem_zero];exact evaluateFramed_horizontalSpace_isSymm v H hH
  | succ j =>
    rw [measuredHorizontalStem_succ]
    change (∑q∈H.support,H q • actualStemMatrix q v j)ᵀ=_
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun q _=>by
      rw [Matrix.transpose_smul,actualStemMatrix,(FramedShape.matrix_isSymm (FramedShape.stem_boundarySymmetric j (FramedShape.wrap_boundarySymmetric q)) v).eq]

theorem measuredHorizontalStem_offdiag (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (j : ℕ) :
    offdiagProjection d (measuredHorizontalStem H v j)=measuredHorizontalStem H v j := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  simp only [measuredHorizontalStem,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
    Matrix.smul_apply,FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]

theorem measuredHorizontalStem_seedForcing (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hm : ∀τ∈H.support,τ.squares ≤ m) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) :
    seedForcing v γ (measuredHorizontalStem H v)= -horizontalInitialLiftError H v := by
  simp only [seedForcing,measuredHorizontalStem_zero,measuredHorizontalStem_succ,horizontalStem_zero H v γ hH hm hcal]
  abel

theorem measuredHorizontalStem_mpForcing (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (k L : ℕ)
    (hm : ∀τ∈H.support,τ.squares+L ≤ m) (hk : k < L) :
    mpForcing v γ (measuredHorizontalStem H v) k= -horizontalMPError H v γ k := by
  have h := horizontalStem_forcing_eq H v γ hH hcal L k hm hk
  cases k with
  | zero =>
    simp only [forcing,shiftedOperator,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,ite_true] at h
    simp only [mpForcing,measuredHorizontalStem_zero,measuredHorizontalStem_succ]
    rw [show horizontalMPError H v γ 0 = _ from eq_sub_of_add_eq' h.symm]
    module
  | succ k =>
    simp only [forcing,shiftedOperator,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      Nat.succ_ne_zero,ite_false] at h
    simp only [mpForcing,measuredHorizontalStem_succ]
    rw [←h]
    module

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `vector_transport` -/

section

/-! # Euclidean vector tests through the polynomial inverse -/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  HorizontalMPEvolution CompressedLiftGram PolynomialDiagonal MPInverse MPForcedRecurrence
  WrapTelescope VerticalLongFiniteCoefficients FreshBoundaryCovariance

variable {d m n : ℕ}

private theorem abs_dot_euclidean (x y : Fin n → ℝ) :
    |x ⬝ᵥ y|≤ euclidean x*euclidean y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidean_nonneg _) (euclidean_nonneg _))).mp
  simp only [sq_abs,mul_pow,euclidean_sq,dotProduct,←sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ x y

/-- A rectangular matrix of bounded operator norm may test every depth of
the true Gram-polynomial response on its original sample. -/
theorem inverse_vector_of_raw_inputs (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hB : ‖B‖≤2)
    (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hγ : 1/4≤γ) (hu : γ≤3/4)
    (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (T : ℕ) (hm : ∀ τ ∈ H.support, τ.squares+T≤ m) {U : ℝ} (hU : 0≤ U)
    (hs : ∀j≤ T,euclidean (B *ᵥ constraintMap v (evaluateFramed v (sourceMap H (boundarySourceDepth j))))≤ U)
    (hi : frobInner (horizontalInitialLiftError H v) (horizontalInitialLiftError H v)≤ U^2)
    (hE : ∀j< T,frobInner (horizontalMPError H v γ j) (horizontalMPError H v γ j)≤ U^2) :
    euclidean (B *ᵥ directSourceWeight H (mpInversePolynomial γ T) v)≤10*(T+2:ℝ)^4*U := by
  let u := B *ᵥ directSourceWeight H (mpInversePolynomial γ T) v
  let z := euclidean u
  have hz0 : 0≤ z := euclidean_nonneg _
  by_cases hz : z=0
  · change z≤_;rw [hz];positivity
  have hz' := lt_of_le_of_ne hz0 (Ne.symm hz)
  let ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun w => (u ⬝ᵥ (B *ᵥ w))/(2*z)
    map_add' := fun x y => by simp only [Matrix.mulVec_add,dotProduct_add,add_div]
    map_smul' := fun a x => by simp only [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc] }
  have ht (w : Fin m → ℝ) : |ℓ w|≤ euclidean (B *ᵥ w)/2 := by
    dsimp only [ℓ,LinearMap.coe_mk,AddHom.coe_mk]
    rw [abs_div,abs_of_pos (by positivity : 0<2*z),div_le_iff₀ (by positivity)]
    exact (abs_dot_euclidean _ _).trans_eq (by dsimp only [z];ring)
  have hb (w : Fin m → ℝ) : |ℓ w|≤ euclidean w := by
    apply (ht w).trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (euclidean_mulVec _ _).trans ((mul_le_mul_of_nonneg_right hB (euclidean_nonneg _)).trans_eq (mul_comm ..))
  have Ht := inverse_functional_of_raw_inputs H v γ ℓ hb hH hcal hγ hu hw T hm hU
    (fun j hj => (ht _).trans ((div_le_self (euclidean_nonneg _) (by norm_num)).trans (hs j hj))) hi hE
  change |(u ⬝ᵥ u)/(2*z)|≤_ at Ht
  rw [←euclidean_sq,show euclidean u=z from rfl,show z^2/(2*z)=z/2 by field_simp,abs_of_nonneg (by positivity)] at Ht
  change z≤_
  linarith only [Ht]

end EllipsoidFitting.Quantitative.polynomialWitness

end
