import graph.vertical.initial.derivative.terminal
import graph.vertical.actual.nonroot_comparison
import graph.vertical.used.boundary_words
import graph.vertical.used.boundary_source_transport

/-!
# Source moment

This module collects the following parts, each in its own section:

- `coordinate_moment`
- `source_moment`
-/

/-! ## `coordinate_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP UsedBoundaryMoments
variable {d m : ℕ}

noncomputable def initialDerivativeRepeatField (K : Fin d×Fin d→ SamplePoly d m) :
    RowBoundary (d:=d) (m:=m)→ SamplePoly d m :=fun b=>K b.2

noncomputable def initialDerivativeCoordinatesPolynomial
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) : SamplePoly d m :=
  (d : ℝ)⁻¹ • ∑ij : Fin d×Fin d,
    (creationOperator d (r,ij.1) (MvPolynomial.pderiv (r,ij.2) (K ij))+
      creationOperator d (r,ij.2) (MvPolynomial.pderiv (r,ij.1) (K ij)))

theorem initialDerivativeCoordinatesPolynomial_sum {I : Type*} (s : Finset I)
    (K : I→ Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial (fun ij=>∑i∈s,K i ij) r=
      ∑i∈s,initialDerivativeCoordinatesPolynomial (K i) r :=by
  simp only [initialDerivativeCoordinatesPolynomial,map_sum]
  simp_rw [←Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.smul_sum]

theorem initialDerivativeCoordinatesPolynomial_eq_sourceSingle
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m)
    (hz : sourceDoubleDerivativeRow r (fun i j=>K (i,j))=0) :
    initialDerivativeCoordinatesPolynomial K r=
      (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (fun i j=>K (i,j)) :=by
  let M : PolyMat (Fin m×Fin d) d :=fun i j=>K (i,j)
  change initialDerivativeCoordinatesPolynomial K r=(d : ℝ)⁻¹ • sourceSingleDerivativeRow r M
  rw [sourceSingleDerivativeRow_eq_creation r M,show sourceDoubleDerivativeRow r M=0 from hz,smul_zero,add_zero]
  simp only [initialDerivativeCoordinatesPolynomial,Fintype.sum_prod_type]
  rfl

/-- The polynomial field is the literal coordinate vector of the actual
signed initial; the original-source mixed Hessian vanishes exactly. -/
theorem sourceDerivativeInitialCoordinates_eq_creation_eval (H : FramedCombination)
    (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    sourceDerivativeInitialCoordinates H v r=
      -MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialDerivativeCoordinatesPolynomial (fun ij=>framedPolynomial d m H ij.1 ij.2) r) :=by
  have hz :=horizontalSource_mixed_boundary_hessian_zero H hH (d:=d) (m:=m) r
  have hp :=initialDerivativeCoordinatesPolynomial_eq_sourceSingle (d:=d) (m:=m)
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r hz
  rw [hp,MvPolynomial.smul_eval]
  have hs : MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceSingleDerivativeRow r (framedPolynomial d m H))=
      ∑τ∈H.support,H τ*MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)) :=by
    simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      MvPolynomial.smul_eval]
  rw [hs,Finset.mul_sum]
  simp only [sourceDerivativeInitialCoordinates,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro τ hτ
  have hτz :=proper_source_matrix_mixed_boundary_hessian_zero τ
    (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ) (d:=d) (m:=m) r
  simp only [sourceDerivativeWeight,hτz,map_zero,mul_zero,sub_zero]
  ring

private theorem hs_nonneg {A : Type*} [Fintype A] (K : A→ SamplePoly d m) (q : ℕ) :
    0≤ expectation d m (hilbertEnergyPolynomial K^q) :=by
  apply expectation_nonneg
  intro v
  simp only [map_pow,hilbertEnergyPolynomial,map_sum]
  positivity

theorem initialDerivativeRepeatField_energy (K : Fin d×Fin d→ SamplePoly d m) :
    hilbertEnergyPolynomial (initialDerivativeRepeatField K)=
      (m : ℝ) • hilbertEnergyPolynomial K :=by
  simp only [hilbertEnergyPolynomial,initialDerivativeRepeatField,Fintype.sum_prod_type,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp only [Nat.cast_smul_eq_nsmul]

private theorem repeat_moment (K : Fin d×Fin d→ SamplePoly d m) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeRepeatField K)^16)=
      (m : ℝ)^16*expectation d m (hilbertEnergyPolynomial K^16) :=by
  rw [initialDerivativeRepeatField_energy]
  simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,MvPolynomial.smul_eval,
    mul_pow,integral_const_mul]

private theorem selected_moment (hd : 0< d) (D : ℕ)
    (K : Fin d×Fin d→ SamplePoly d m) (hK : ∀ij,K ij∈chaosSubmodule d D)
    (a b : RowBoundary (d:=d) (m:=m)→ Fin m×Fin d) :
    expectation d m (hilbertEnergyPolynomial (selectedCreationField a
      (selectedDerivativeField b (initialDerivativeRepeatField K)))^16)≤
      (512*(D+1 : ℝ)^2)^16*(m : ℝ)^16*
        expectation d m (hilbertEnergyPolynomial K^16) :=by
  have hP : ∀rb,initialDerivativeRepeatField K rb∈chaosSubmodule d D :=fun rb=>hK rb.2
  have hD :=selectedDerivativeField_mem D b _ hP
  have hc :=selectedCreationField_moment_le (D-1) a _ hD 16
  have hg :=selectedDerivativeField_moment_le hd D b _ hP 16
  have hh :=hc.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [←mul_assoc,←mul_pow,repeat_moment] at hh
  have hdegree : ((D-1 : ℕ) : ℝ)+1≤(D : ℝ)+1 :=by exact_mod_cast (show D-1+1≤ D+1 by omega)
  have hd0 : (d : ℝ)≠0 :=Nat.cast_ne_zero.mpr hd.ne'
  have hs : (8*(16 : ℝ)*(D-1+1 : ℕ)/d)*(4*(d : ℝ)*(D+1 : ℝ))≤512*(D+1 : ℝ)^2 :=by
    calc
      _=512*(D-1+1 : ℕ)*(D+1 : ℝ) :=by field_simp [hd0];ring
      _≤_ :=by push_cast; nlinarith
  apply hh.trans
  have hb :=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 16)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 16) (hs_nonneg K 16))
  simpa only [mul_assoc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hb

noncomputable def initialDerivativeContractField
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) (r : Fin m) : SamplePoly d m :=
  ∑ij : Fin d×Fin d,P (r,ij)

private theorem contract_moment (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeContractField P)^16)≤
      ((d : ℝ)^2)^16*expectation d m (hilbertEnergyPolynomial P^16) :=by
  have hp : expectation d m (hilbertEnergyPolynomial (initialDerivativeContractField P)^16)≤
      expectation d m (((d : ℝ)^2)^16 • hilbertEnergyPolynomial P^16) :=by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [map_pow,MvPolynomial.smul_eval]
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by simp only [hilbertEnergyPolynomial,map_sum,map_pow];positivity)
    simp only [hilbertEnergyPolynomial,initialDerivativeContractField,map_sum,map_pow,Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hh :=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d×Fin d))
      (fun ij=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (r,ij))) (fun _=>(1 : ℝ))
    simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Fintype.sum_prod_type,pow_two,mul_comm,one_mul] using hh
  simpa only [map_smul,smul_eq_mul] using hp

private theorem add_moment (P Q : Fin m→ SamplePoly d m) :
    expectation d m (hilbertEnergyPolynomial (fun r=>P r+Q r)^16)≤
      (2 : ℝ)^31*(expectation d m (hilbertEnergyPolynomial P^16)+
        expectation d m (hilbertEnergyPolynomial Q^16)) :=by
  have hp : expectation d m (hilbertEnergyPolynomial (fun r=>P r+Q r)^16)≤
      expectation d m ((2 : ℝ)^31 • (hilbertEnergyPolynomial P^16+hilbertEnergyPolynomial Q^16)) :=by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    have hpoint : MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun r=>P r+Q r))≤
        2*(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial P)+
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial Q)) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow,map_add]
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      nlinarith [sq_nonneg (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P r)-
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (Q r))]
    have hP : 0≤ MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial P) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow];positivity
    have hQ : 0≤ MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial Q) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow];positivity
    have hh :=pow_le_pow_left₀ (by simp only [hilbertEnergyPolynomial,map_sum,map_pow];positivity) hpoint 16
    rw [mul_pow] at hh
    have hj :=hh.trans (mul_le_mul_of_nonneg_left (add_pow_le hP hQ 16) (by norm_num : (0 : ℝ)≤2^16))
    norm_num only [show (16 : ℕ)-1=15 by omega,←mul_assoc,
      show (2 : ℝ)^16*2^15=2^31 by norm_num] at hj
    simpa only [map_pow,map_add,MvPolynomial.smul_eval,
      show (2 : ℝ)^31=2147483648 by norm_num] using hj
  simpa only [map_smul,map_add,smul_eq_mul] using hp

/-- A deliberately coarse homogeneous bound pays the receiver-row repeat
and every source-index contraction explicitly. -/
theorem initialDerivativeCoordinatesPolynomial_moment_sixteen_le
    (hd : 0< d) (D : ℕ) (K : Fin d×Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial K)^16)≤
      (4096*(m : ℝ)*(D+1 : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial K^16) :=by
  let a : RowBoundary (d:=d) (m:=m)→ Fin m×Fin d :=fun rb=>(rb.1,rb.2.1)
  let b : RowBoundary (d:=d) (m:=m)→ Fin m×Fin d :=fun rb=>(rb.1,rb.2.2)
  let P :=selectedCreationField a (selectedDerivativeField b (initialDerivativeRepeatField K))
  let Q :=selectedCreationField b (selectedDerivativeField a (initialDerivativeRepeatField K))
  have he : initialDerivativeCoordinatesPolynomial K=fun r=>(d : ℝ)⁻¹ •
      (initialDerivativeContractField P r+initialDerivativeContractField Q r) :=by
    funext r
    simp only [initialDerivativeCoordinatesPolynomial,initialDerivativeContractField,Finset.sum_add_distrib]
    rfl
  rw [he,expectation_hs_smul]
  have hp :=(contract_moment P).trans (mul_le_mul_of_nonneg_left (selected_moment hd D K hK a b) (by positivity))
  have hq :=(contract_moment Q).trans (mul_le_mul_of_nonneg_left (selected_moment hd D K hK b a) (by positivity))
  have hh :=(add_moment (initialDerivativeContractField P) (initialDerivativeContractField Q)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hp hq) (by norm_num : (0 : ℝ)≤2^31))
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ)≤(((d : ℝ)⁻¹)^2)^16)).trans
  have hd0 : (d : ℝ)≠0 :=Nat.cast_ne_zero.mpr hd.ne'
  have hf : (((d : ℝ)⁻¹)^2)^16*((d : ℝ)^2)^16=1 :=by rw [←mul_pow,←mul_pow,inv_mul_cancel₀ hd0];norm_num
  have hscalar : (((d : ℝ)⁻¹)^2)^16*(2^31 *
      (((d : ℝ)^2)^16*((512*(D+1 : ℝ)^2)^16*(m : ℝ)^16*expectation d m (hilbertEnergyPolynomial K^16))+
      ((d : ℝ)^2)^16*((512*(D+1 : ℝ)^2)^16*(m : ℝ)^16*expectation d m (hilbertEnergyPolynomial K^16))))=
      (2048*(m : ℝ)*(D+1 : ℝ)^2)^16*expectation d m (hilbertEnergyPolynomial K^16) :=by
    calc
      _=((((d : ℝ)⁻¹)^2)^16*((d : ℝ)^2)^16)*
        ((2048*(m : ℝ)*(D+1 : ℝ)^2)^16*expectation d m (hilbertEnergyPolynomial K^16)) :=by ring
      _=_ :=by rw [hf,one_mul]
  rw [hscalar]
  apply mul_le_mul_of_nonneg_right _ (hs_nonneg K 16)
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  norm_num

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `source_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

theorem sourceDerivativeInitialCoordinates_isPolyFn
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>sourceDerivativeInitialCoordinates H v r) := by
  refine ⟨-initialDerivativeCoordinatesPolynomial
    (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2) r,?_⟩
  intro v
  simpa only [map_neg] using sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r

theorem sourceDerivativeInitialCoordinates_energy_integrable
    (H : FramedCombination) (hH : H∈horizontalSpace) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^q)
        (gaussianSample d m) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v) := by
    unfold dotProduct
    exact IsPolyFn.sum Finset.univ (fun r _=>
      (sourceDerivativeInitialCoordinates_isPolyFn H hH r).mul
        (sourceDerivativeInitialCoordinates_isPolyFn H hH r))
  exact (hh.pow q).integrable

/-- The finite original-source slice uses only its original graph degree;
there is no long-cap degree or exponential stem cost. -/
theorem expectation_initialDerivativeCoordinates_squareSlice_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m (framedSquareSlice H n) ij.1 ij.2))^16)≤
      (d : ℝ)^49*(4096*(Dv+1 : ℝ)*(A*4^Dv))^32 := by
  let G:=framedSquareSlice H n
  let K : Fin d×Fin d→ SamplePoly d m:=fun ij=>framedPolynomial d m G ij.1 ij.2
  have hgrammar : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ=>horizontalSpace_support hH τ (framedSquareSlice_support_subset H n hτ)
  have hK (ij : Fin d×Fin d) : K ij∈chaosSubmodule d (4*n) := by
    simpa only [K,G,sourceMap_none,sourceDepthCost,Nat.add_zero] using
      sourceMap_squareSlice_chaos H (horizontalSpace_support hH) n none ij.1 ij.2
  have hs:=integral_sourceMap_frob16_of_support_le (T:=T) hd G hgrammar
    (fun v=>evaluate_framedSquareSlice_isSymm v H hH n)
    (fun τ hτ=>hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall none (by simp)
  have hs' : expectation d m (hilbertEnergyPolynomial K^16)≤
      (d : ℝ)^17*(4*(A*4^Dv))^32 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,sourceMap_none,K,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul] using hs
  have hh:=initialDerivativeCoordinatesPolynomial_moment_sixteen_le hd (4*n) K hK
  push_cast at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hdegree : (4*n+1 : ℝ)≤4*(Dv+1 : ℝ) := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    linarith only [hnR]
  have hcoeff : (4096*(m : ℝ)*(4*n+1 : ℝ)^2)^16≤
      (4096*(d : ℝ)^2*(4*(Dv+1 : ℝ))^2)^16 := by gcongr
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(d : ℝ)^17*(4*(A*4^Dv))^32)).trans
  calc
    _=(d : ℝ)^49*(1024*(Dv+1 : ℝ)*(A*4^Dv))^32 := by ring
    _≤_ := by gcongr; norm_num

/-- Whole signed original-source coordinate moment. Homogeneous slices
are summed only after preserving each slice's complete source polynomial. -/
theorem integral_sourceDerivativeInitialCoordinates_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16
        ∂gaussianSample d m)≤
      (d : ℝ)^49*(4096*(Dv+1 : ℝ)^2*(A*4^Dv))^32 := by
  let K (G : FramedCombination) : Fin d×Fin d→ SamplePoly d m :=
    fun ij=>framedPolynomial d m G ij.1 ij.2
  let P (G : FramedCombination) : Fin m→ SamplePoly d m :=initialDerivativeCoordinatesPolynomial (K G)
  let R : ℝ:=4096*(Dv+1 : ℝ)*(A*4^Dv)
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv:=hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hKsum : K H=∑n∈Finset.range (Dv+1),K (framedSquareSlice H n) := by
    have hh:=congrArg (fun G : FramedCombination=>framedPolynomial d m G)
      (sum_framedSquareSlice H Dv hS)
    funext ij
    simpa only [K,framedPolynomial,map_sum,Matrix.sum_apply,Finset.sum_apply] using
      (congrArg (fun M=>M ij.1 ij.2) hh).symm
  have hPsum : P H=∑n∈Finset.range (Dv+1),P (framedSquareSlice H n) := by
    dsimp only [P]
    rw [hKsum]
    funext r
    have he : (∑n∈Finset.range (Dv+1),K (framedSquareSlice H n))=
        (fun ij=>∑n∈Finset.range (Dv+1),K (framedSquareSlice H n) ij) := by
      funext ij
      simp only [Finset.sum_apply]
    rw [he]
    simpa only [Finset.sum_apply] using initialDerivativeCoordinatesPolynomial_sum
      (Finset.range (Dv+1)) (fun n=>K (framedSquareSlice H n)) r
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ=>
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16)
        (gaussianSample d m) := by
    apply (integrable_eval (hilbertEnergyPolynomial (P (framedSquareSlice H n))^16)).congr
    exact Filter.Eventually.of_forall (fun v=>by
      simp only [map_pow,hilbertEnergyPolynomial,map_sum])
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16
          ∂gaussianSample d m)≤(d : ℝ)^49*R^32 := by
    have hh:=expectation_initialDerivativeCoordinates_squareSlice_sixteen_le hd hm H hH hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn':=Finset.mem_range.mp hn;omega)
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,
      map_sum,P,K,R] using hh
  have hh:=integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (r : Fin m)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))
    ((d : ℝ)^49) R hi hMom
  have hEval (v : Fin m → Fin d → ℝ) (r : Fin m) :
      sourceDerivativeInitialCoordinates H v r=
        -(∑n∈Finset.range (Dv+1),
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r)) := by
    rw [sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r]
    change -(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H r))=_
    rw [hPsum]
    simp only [Finset.sum_apply,map_sum]
  have he (v : Fin m → Fin d → ℝ) :
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16=
      (∑r : Fin m,(∑n∈Finset.range (Dv+1),
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16 := by
    simp only [dotProduct,hEval,neg_mul_neg,pow_two]
  simp_rw [←he] at hh
  simpa only [Finset.card_range,Nat.cast_add,Nat.cast_one,R,pow_two,mul_assoc,mul_left_comm,mul_comm]
    using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
