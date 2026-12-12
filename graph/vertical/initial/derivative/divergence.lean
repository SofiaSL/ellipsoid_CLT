import graph.vertical.initial.derivative.source_moment
import graph.horizontal.initial_collision_decomposition

/-!
# Divergence

This module collects the following parts, each in its own section:

- `divergence_moment`
- `divergence_source`
- `divergence_source_high`
-/

/-! ## `divergence_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  HomogeneousSourceSlices HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

/-- Contract the complete source gradient before applying the row divergence.
The two original matrix-boundary orientations both remain. -/
noncomputable def initialBoundaryGradient
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) (i : Fin d) : SamplePoly d m :=
  ∑j : Fin d, (MvPolynomial.pderiv (r,j) (K (i,j))+
    MvPolynomial.pderiv (r,j) (K (j,i)))

noncomputable def initialDerivativeDivergenceField (K : Fin d×Fin d→ SamplePoly d m) :
    (Fin m×Fin d) → (Fin m×PUnit.{1}) → SamplePoly d m :=
  rowField (fun r i _ => initialBoundaryGradient K r i)

theorem initialDerivativeCoordinatesPolynomial_eq_divergence
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial K r =
      (d : ℝ)⁻¹ • divergencePolynomial d (initialDerivativeDivergenceField K) (r,PUnit.unit) := by
  simp only [initialDerivativeCoordinatesPolynomial,initialDerivativeDivergenceField,
    rowField_divergence,initialBoundaryGradient,map_sum,map_add,Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j : Fin d =>
    creationOperator d (r,i) (MvPolynomial.pderiv (r,j) (K (j,i))))]

private theorem selected_gradient_energy_le (K : Fin d×Fin d→ SamplePoly d m)
    (pick : Fin d×Fin d→ Fin d) (v : Fin m→ Fin d→ℝ) :
    (∑r : Fin m,∑i : Fin d,∑j : Fin d,
      (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,pick (i,j)) (K (i,j))))^2) ≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
  calc
    _ = ∑i : Fin d,∑j : Fin d,∑r : Fin m,
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,pick (i,j)) (K (i,j))))^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑i : Fin d,∑j : Fin d,∑r : Fin m,∑a : Fin d,
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,a) (K (i,j))))^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro r _
      exact Finset.single_le_sum (fun a _ => sq_nonneg
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,a) (K (i,j)))))
        (Finset.mem_univ (pick (i,j)))
    _ = _ := by simp only [gradientEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type]

/-- A single physical-index contraction costs d. No copy of the source
is introduced for every receiver row. -/
theorem initialDerivativeDivergenceField_energy_le
    (K : Fin d×Fin d→ SamplePoly d m) (v : Fin m→ Fin d→ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (fieldEnergyPolynomial (initialDerivativeDivergenceField K)) ≤
      4*(d : ℝ)*MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
  let a (r : Fin m) (i j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,j) (K (i,j)))
  let b (r : Fin m) (i j : Fin d) : ℝ :=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,j) (K (j,i)))
  have hpoint (r : Fin m) (i : Fin d) :
      (∑j : Fin d,(a r i j+b r i j))^2 ≤
        2*(d : ℝ)*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j => a r i j+b r i j) (fun _ => (1 : ℝ))
    have hh : (∑j : Fin d,(a r i j+b r i j)^2) ≤
        2*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (a r i j-b r i j)]
    have hc' : (∑j : Fin d,(a r i j+b r i j))^2 ≤
        (d : ℝ)*(∑j : Fin d,(a r i j+b r i j)^2) := by
      simpa only [mul_one,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_comm] using hc
    exact hc'.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans_eq (by ring))
  have ha := selected_gradient_energy_le K Prod.snd v
  have hb := selected_gradient_energy_le K Prod.fst v
  have hb' : (∑r : Fin m,∑i : Fin d,∑j : Fin d,(b r i j)^2) ≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K) := by
    calc
      _ = ∑r : Fin m,∑i : Fin d,∑j : Fin d,
          (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (r,i) (K (i,j))))^2 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ ≤ _ := hb
  simp only [initialDerivativeDivergenceField,rowField_energy,map_sum,map_pow,
    Fintype.sum_unique,initialBoundaryGradient,map_add]
  change (∑r : Fin m,∑i : Fin d,(∑j : Fin d,(a r i j+b r i j))^2) ≤ _
  calc
    _ ≤ ∑r : Fin m,∑i : Fin d,2*(d : ℝ)*(∑j : Fin d,((a r i j)^2+(b r i j)^2)) :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => hpoint r i))
    _ = 2*(d : ℝ)*((∑r : Fin m,∑i : Fin d,∑j : Fin d,(a r i j)^2)+
        (∑r : Fin m,∑i : Fin d,∑j : Fin d,(b r i j)^2)) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ 2*(d : ℝ)*(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K)+
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial K)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb') (by positivity)
    _ = _ := by ring

/-- The actual derivative-coordinate vector is a row divergence. Its
moment loses one inverse dimension relative to the source Hilbert moment,
with no factor in the number of sample rows. -/
theorem initialDerivativeCoordinatesPolynomial_moment_le_divergence
    (hd : 0< d) (D : ℕ) (K : Fin d×Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial K)^q) ≤
      (128*(q : ℝ)*(D+1 : ℝ)^2/d)^q *
        expectation d m (hilbertEnergyPolynomial K^q) := by
  let F := initialDerivativeDivergenceField K
  have hF : ∀p rb,F p rb∈chaosSubmodule d (D-1) := by
    apply rowField_mem_chaos
    intro r i u
    apply Submodule.sum_mem
    intro j _
    exact Submodule.add_mem _ (pderiv_mem_chaosSubmodule d D _ (hK (i,j)) _)
      (pderiv_mem_chaosSubmodule d D _ (hK (j,i)) _)
  have he : expectation d m (fieldEnergyPolynomial F^q) ≤
      (4*(d : ℝ))^q*expectation d m (gradientEnergyPolynomial K^q) := by
    calc
      _ ≤ expectation d m ((4*(d : ℝ))^q • (gradientEnergyPolynomial K^q)) := by
        apply integral_mono (integrable_eval _) (integrable_eval _)
        intro v
        simp only [map_pow,MvPolynomial.smul_eval,←mul_pow]
        exact pow_le_pow_left₀ (by simp only [fieldEnergyPolynomial,map_sum,map_pow]; positivity)
          (initialDerivativeDivergenceField_energy_le K v) q
      _ = _ := by rw [map_smul]; rfl
  have hg := he.trans (mul_le_mul_of_nonneg_left
    (gradient_chaos_moment_le hd D K hK q) (by positivity))
  have hc := divergence_chaos_moment_le (D-1) F hF q
  have hdegree : (D-1+1 : ℕ) ≤ D+1 := by omega
  have hn : 0≤ expectation d m (fieldEnergyPolynomial F^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,fieldEnergyPolynomial,map_sum,map_pow]
    positivity
  have hc' : expectation d m (divergenceEnergyPolynomial d F^q) ≤
      (8*(q : ℝ)*(D+1 : ℝ)/d)^q*expectation d m (fieldEnergyPolynomial F^q) := by
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ hn
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree) (by positivity)
  have hh := hc'.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hidentity : hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial K)=
      ((d : ℝ)⁻¹)^2 • divergenceEnergyPolynomial d F := by
    simp only [hilbertEnergyPolynomial,initialDerivativeCoordinatesPolynomial_eq_divergence,
      divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,
      ←Finset.smul_sum,_root_.smul_pow]
    rfl
  rw [hidentity]
  have hscale : expectation d m ((((d : ℝ)⁻¹)^2 • divergenceEnergyPolynomial d F)^q)=
      (((d : ℝ)⁻¹)^2)^q*expectation d m (divergenceEnergyPolynomial d F^q) := by
    simp only [_root_.smul_pow,map_smul,smul_eq_mul]
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,←mul_pow]
  congr 2
  field_simp [hdR]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `divergence_source` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

private theorem divergence_source_coefficient (x y z : ℝ) (hz : z≠0) :
    (4096*(4*x)^2/z)^16*(z^17*(4*y)^32)=z*(1024*x*y)^32 := by
  field_simp [hz]
  ring

/-- The finite original-source slice uses only its original graph degree;
there is no long-cap degree or exponential stem cost. -/
theorem expectation_initialDerivativeCoordinates_squareSlice_sixteen_le_divergence
    (hd : 0< d) (_hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m (framedSquareSlice H n) ij.1 ij.2))^16)≤
      (d : ℝ)*(4096*(Dv+1 : ℝ)*(A*4^Dv))^32 := by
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
  have hh:=initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (4*n) K hK 16
  push_cast at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hdegree : (4*n+1 : ℝ)≤4*(Dv+1 : ℝ) := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    linarith only [hnR]
  have hcoeff : (128*(16 : ℝ)*(4*n+1 : ℝ)^2/d)^16≤
      (4096*(4*(Dv+1 : ℝ))^2/d)^16 := by gcongr; norm_num
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(d : ℝ)^17*(4*(A*4^Dv))^32)).trans
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    _=(d : ℝ)*(1024*(Dv+1 : ℝ)*(A*4^Dv))^32 := by
      exact divergence_source_coefficient _ _ _ hdR
    _≤_ := by gcongr; norm_num

/-- Whole signed original-source coordinate moment. Homogeneous slices
are summed only after preserving each slice's complete source polynomial. -/
theorem integral_sourceDerivativeInitialCoordinates_sixteen_le_divergence
    (hd : 0< d) (_hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16
        ∂gaussianSample d m)≤
      (d : ℝ)*(4096*(Dv+1 : ℝ)^2*(A*4^Dv))^32 := by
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
          ∂gaussianSample d m)≤(d : ℝ)*R^32 := by
    have hh:=expectation_initialDerivativeCoordinates_squareSlice_sixteen_le_divergence hd _hm H hH hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn':=Finset.mem_range.mp hn;omega)
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,
      map_sum,P,K,R] using hh
  have hs:=integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (r : Fin m)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))
    ((d : ℝ)) R
  have hh:=hs (by intro n hn; exact hi n hn) (by intro n hn; exact hMom n hn)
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
  have hfun : (fun v : Fin m→ Fin d→ℝ=>
      (∑r : Fin m,(∑n∈Finset.range (Dv+1),
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16)=
      (fun v=> (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^16) :=
    funext (fun v=>(he v).symm)
  rw [hfun] at hh
  have hR : ((Finset.range (Dv+1)).card : ℝ)*R=
      4096*(Dv+1 : ℝ)^2*(A*4^Dv) := by
    rw [Finset.card_range]
    push_cast
    dsimp only [R]
    ring
  rw [hR] at hh
  exact hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `divergence_source_high` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 10000
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

theorem integral_sourceMap_frob64_of_support_le (hd : 0< d)
    (H : FramedCombination)
    (hgrammar : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ,(evaluateFramed v H).IsSymm)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v H) (evaluateFramed v H)^64 ∂gaussianSample d m)≤
      (d : ℝ)^65*(4*(A*4^Dv))^128 := by
  have hsm : (fixedWordCoreBase (128*Dv) : ℝ)/d≤1/2 := by
    apply le_trans _ hsmall
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    have hm:=fixedWordCoreBase_mono (Nat.mul_le_mul_left 128 (show Dv≤ Dv+T+2 by omega))
    have hmR : (fixedWordCoreBase (128*Dv) : ℝ)≤ fixedWordCoreBase (128*(Dv+T+2)) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (fixedWordCoreBase (128*(Dv+T+2))) (α:=ℝ)]
  have ht:=HorizontalSourceMoments.abs_integral_horizontal_trace_pow_le H
    (by decide : 0<128) hd hgrammar hsize hcal hγ (by linarith : γ≤1) hsm
  have hn : (∫v : Fin m → Fin d → ℝ,‖evaluateFramed v H‖^128 ∂gaussianSample d m)≤
      (d : ℝ)*(A*4^Dv)^128 := by
    apply ((integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>by positivity))
      (IsPolyFn.trace_pow (evaluateFramed_isPolyFn H) 128).integrable
      (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
        (hsymm v) (by decide : 0<64)))).trans (le_abs_self _)).trans
    apply ht.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (finiteCoefficientL1_nonneg H) (by positivity))
      (mul_le_mul_of_nonneg_right hL1 (by positivity)) 128) (Nat.cast_nonneg d)
  have hp (v : Fin m → Fin d → ℝ) :
      frobInner (evaluateFramed v H) (evaluateFramed v H)^64≤
        (d : ℝ)^64*‖evaluateFramed v H‖^128 := by
    simpa only [mul_pow, ←pow_mul] using pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (evaluateFramed v H)) 64
  have hi:=(integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ=>evaluateFramed v H) (evaluateFramed_isPolyFn H) 128).const_mul ((d : ℝ)^64)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>by positivity))
    hi (Filter.Eventually.of_forall hp)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0≤(d : ℝ)^64)).trans
  calc
    _=(d : ℝ)^65*(A*4^Dv)^128 := by ring
    _≤_ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ)≤4) Dv)]

theorem finite_hilbert_sum_sixtyfour_le {I A : Type*} [Fintype A]
    (s : Finset I) (w : I→ A→ℝ) :
    (∑a,(∑i∈s,w i a)^2)^64≤(s.card : ℝ)^127*∑i∈s,(∑a,(w i a)^2)^64 := by
  have he : (∑a,(∑i∈s,w i a)^2)≤(s.card : ℝ)*∑i∈s,∑a,(w i a)^2 := by
    calc
      _≤∑a,(s.card : ℝ)*∑i∈s,(w i a)^2 := by
        apply Finset.sum_le_sum
        intro a _
        have hh:=Finset.sum_mul_sq_le_sq_mul_sq s (fun i=>w i a) (fun _=>(1 : ℝ))
        simpa only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm] using hh
      _=_ := by rw [←Finset.mul_sum,Finset.sum_comm]
  have hp:=pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) he 64
  have hj:=Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s:=s) (f:=fun i=>∑a : A,(w i a)^2) (p:=(64 : ℝ))
    (by norm_num) (fun i _=>Finset.sum_nonneg (fun a _=>sq_nonneg (w i a)))
  norm_num only [show (64 : ℝ)-1=63 by norm_num,Real.rpow_ofNat] at hj
  apply hp.trans
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hj (pow_nonneg (Nat.cast_nonneg s.card) 64))
  rw [←mul_assoc,←pow_add]

theorem integral_hilbert_sum_sixtyfour_le {Ω I A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (s : Finset I) (w : I→Ω→ A→ℝ) (M R : ℝ)
    (hI : ∀i∈s,Integrable (fun x=>(∑a : A,(w i x a)^2)^64) μ)
    (hMom : ∀i∈s,(∫x,(∑a : A,(w i x a)^2)^64 ∂μ)≤ M*R^128) :
    (∫x,(∑a : A,(∑i∈s,w i x a)^2)^64 ∂μ)≤ M*((s.card : ℝ)*R)^128 := by
  have hh:=integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x=>pow_nonneg (Finset.sum_nonneg (fun a _=>sq_nonneg _)) 64))
    ((integrable_finsetSum s hI).const_mul ((s.card : ℝ)^127))
    (Filter.Eventually.of_forall (fun x=>finite_hilbert_sum_sixtyfour_le s (fun i=>w i x)))
  rw [integral_const_mul,integral_finsetSum s hI] at hh
  have hs:=Finset.sum_le_sum (s:=s) hMom
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  have hmul:=mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg s.card) 127)
  apply hh.trans (hmul.trans_eq _)
  rw [mul_pow,pow_succ]
  ring!

private theorem source64_scale_identity (x y z : ℝ) (hz : z≠0) :
    (16384*(4*x)^2/z)^64*(z^65*(4*y)^128)=z*(2048*x*y)^128 := by
  rw [show (16384 : ℝ)*(4*x)^2=(512*x)^2 by ring]
  rw [div_pow,←pow_mul]
  calc
    _=z*((512*x)^128*(4*y)^128) := by field_simp; ring
    _=z*((512*x)*(4*y))^128 := by simp only [mul_pow]
    _=z*(2048*x*y)^128 := by congr 2; ring

/-- The finite original-source slice uses only its original graph degree;
there is no long-cap degree or exponential stem cost. -/
theorem expectation_initialDerivativeCoordinates_squareSlice_sixtyfour_le_divergence
    (hd : 0< d) (_hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m (framedSquareSlice H n) ij.1 ij.2))^64)≤
      (d : ℝ)*(4096*(Dv+1 : ℝ)*(A*4^Dv))^128 := by
  let G:=framedSquareSlice H n
  let K : Fin d×Fin d→ SamplePoly d m:=fun ij=>framedPolynomial d m G ij.1 ij.2
  have hgrammar : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ=>horizontalSpace_support hH τ (framedSquareSlice_support_subset H n hτ)
  have hK (ij : Fin d×Fin d) : K ij∈chaosSubmodule d (4*n) := by
    simpa only [K,G,sourceMap_none,sourceDepthCost,Nat.add_zero] using
      sourceMap_squareSlice_chaos H (horizontalSpace_support hH) n none ij.1 ij.2
  have hs:=integral_sourceMap_frob64_of_support_le (T:=T) hd G hgrammar
    (fun v=>evaluate_framedSquareSlice_isSymm v H hH n)
    (fun τ hτ=>hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall
  have hs' : expectation d m (hilbertEnergyPolynomial K^64)≤
      (d : ℝ)^65*(4*(A*4^Dv))^128 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,sourceMap_none,K,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul] using hs
  have hh:=initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (4*n) K hK 64
  push_cast at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hdegree : (4*n+1 : ℝ)≤4*(Dv+1 : ℝ) := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    linarith only [hnR]
  have hcoeff : (128*(64 : ℝ)*(4*n+1 : ℝ)^2/d)^64≤
      (16384*(4*(Dv+1 : ℝ))^2/d)^64 := by gcongr; norm_num
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(d : ℝ)^65*(4*(A*4^Dv))^128)).trans
  calc
    _=(d : ℝ)*(2048*(Dv+1 : ℝ)*(A*4^Dv))^128 := by
      exact source64_scale_identity (Dv+1) (A*4^Dv) d (Nat.cast_ne_zero.mpr hd.ne')
    _≤_ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      norm_num

/-- Whole signed original-source coordinate moment. Homogeneous slices
are summed only after preserving each slice's complete source polynomial. -/
theorem integral_sourceDerivativeInitialCoordinates_sixtyfour_le_divergence
    (hd : 0< d) (_hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^64
        ∂gaussianSample d m)≤
      (d : ℝ)*(4096*(Dv+1 : ℝ)^2*(A*4^Dv))^128 := by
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
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^64)
        (gaussianSample d m) := by
    apply (integrable_eval (hilbertEnergyPolynomial (P (framedSquareSlice H n))^64)).congr
    exact Filter.Eventually.of_forall (fun v=>by
      simp only [map_pow,hilbertEnergyPolynomial,map_sum])
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^64
          ∂gaussianSample d m)≤(d : ℝ)*R^128 := by
    have hh:=expectation_initialDerivativeCoordinates_squareSlice_sixtyfour_le_divergence hd _hm H hH hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn':=Finset.mem_range.mp hn;omega)
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,
      map_sum,P,K,R] using hh
  have hs:=integral_hilbert_sum_sixtyfour_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (r : Fin m)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))
    ((d : ℝ)) R
  have hh:=hs (by
      intro n hn
      exact hi n hn) (by
      intro n hn
      exact hMom n hn)
  have hEval (v : Fin m → Fin d → ℝ) (r : Fin m) :
      sourceDerivativeInitialCoordinates H v r=
        -(∑n∈Finset.range (Dv+1),
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r)) := by
    rw [sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r]
    change -(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H r))=_
    rw [hPsum]
    simp only [Finset.sum_apply,map_sum]
  have he (v : Fin m → Fin d → ℝ) :
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^64=
      (∑r : Fin m,(∑n∈Finset.range (Dv+1),
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^64 := by
    simp only [dotProduct,hEval,neg_mul_neg,pow_two]
  have hfun : (fun v : Fin m→ Fin d→ℝ=>
      (∑r : Fin m,(∑n∈Finset.range (Dv+1),
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^64)=
      (fun v=> (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^64) :=
    funext (fun v=>(he v).symm)
  rw [hfun] at hh
  have hR : ((Finset.range (Dv+1)).card : ℝ)*R=
      4096*(Dv+1 : ℝ)^2*(A*4^Dv) := by
    rw [Finset.card_range]
    push_cast
    dsimp only [R]
    ring
  rw [hR] at hh
  exact hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
