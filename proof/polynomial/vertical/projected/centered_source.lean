import proof.polynomial.vertical.projected.hessian_energy
import proof.vertical.long_single_ward
import graph.vertical.constraint_collision_bridge
import proof.polynomial.vertical.projected.row_deletion
import proof.polynomial.vertical.double

/-!
# Centered source

This module collects the following parts, each in its own section:

- `source`: The actual mixed contraction of the projected finite signed stem sum
- `occupied_source`: Occupied double creation of the complete signed field
- `centered`: The centered double correction to the occupied and mixed coordinates
- `centered_source`: Centered corrections across all signed depth and square slices
-/

/-! ## `source` -/

section

/-! # The actual mixed contraction of the projected finite signed stem sum -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
set_option maxRecDepth 2048
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative FreshBoundaryCovariance ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongNormalOccupied DoubleHitMoments SingleHitMoments DoubleHit UsedBoundaryMoments
  HorizontalSpaceSupport HomogeneousSourceSlices VerticalLongFiniteCoefficients VerticalTailVariance

variable {d m : ℕ}

noncomputable def signedCreatedPolynomial (H : FramedCombination) (T : ℕ) : PolyMat (Fin m × Fin d) d :=
  jointCreatedOperator (-finiteSignedActualStemPolynomial H T)

private theorem mixed_smul (c : ℝ) (P : PolyMat (Fin m × Fin d) d) :
    mixedCoordinates (c • P)=c • mixedCoordinates P := by
  funext r
  exact initialDerivativeCoordinatesPolynomial_smul c _ r

noncomputable def mixedCoordinateMap : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (Fin m → SamplePoly d m) where
  toFun := mixedCoordinates
  map_add' := mixed_add
  map_smul' := mixed_smul

theorem energy_linear_signed {I B : Type*} [Fintype I] [Fintype B]
    (A : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (B → SamplePoly d m))
    (F : I → PolyMat (Fin m × Fin d) d) (w : I → ℝ) (hw : ∀i,|w i|=1)
    {M : ℝ} (hM : ∀i,fieldEnergy (A (F i))≤ M) :
    fieldEnergy (A (∑i,w i • F i)) ≤ (Fintype.card I:ℝ)^2*M := by
  have he : A (∑i,w i • F i)=(fun b => ∑i,w i • A (F i) b) := by
    rw [map_sum]
    funext b
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply]
  rw [he]
  have h (i : I) : fieldEnergy (fun b => w i • A (F i) b)≤ M := by
    rw [fieldEnergy_smul,←sq_abs (w i),hw i,one_pow,one_mul]
    exact hM i
  apply ((fieldEnergy_sum _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc]

theorem negative_signed_stem_eq_sum (H : FramedCombination) (T V : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ V) :
    -finiteSignedActualStemPolynomial (d:=d) (m:=m) H T=
      ∑x : Fin (T+1) × Fin (V+1),(-(-1:ℝ)^x.1.val) • stemSourcePolynomial (framedSquareSlice H x.2.val) x.1.val := by
  simp only [finiteSignedActualStemPolynomial,Fintype.sum_prod_type,neg_smul,Finset.sum_neg_distrib,neg_inj]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.smul_sum]
  congr 1
  let lin := Finsupp.linearCombination ℝ (fun τ : FramedShape => (FramedShape.stem j.val τ).toShape.matrixPolynomial d m)
  change lin H=∑n : Fin (V+1),lin (framedSquareSlice H n.val)
  rw [←map_sum,Fin.sum_univ_eq_sum_range,sum_framedSquareSlice H V hS]

/-- The coordinate-energy gain persists after summing every horizontal degree
and every actual stem with its original sign. -/
theorem signed_created_energy_transfer {β : Type*} [Fintype β] {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B)
    (A : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (β → SamplePoly d m))
    (R : ℝ) (hR : 0≤ R)
    (hA : ∀N,1≤ N → N≤4*(3*(D*S)+1+T) → ∀ X : PolyMat (Fin m × Fin d) d,
      (∀i j,X i j∈chaosSubmodule d N) →
      fieldEnergy (A (jointCreatedOperator X))≤ R*fieldEnergy (fun ij : Fin d × Fin d => jointCreatedOperator X ij.1 ij.2)) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    fieldEnergy (A (signedCreatedPolynomial H T)) ≤
      ((T+1:ℝ)*(V+1:ℝ))^2*R*((2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2) := by
  intro H V W
  let I := Fin (T+1) × Fin (V+1)
  let F (x : I) := jointCreatedOperator (stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H x.2.val) x.1.val)
  let w (x : I) := -((-1:ℝ)^x.1.val)
  let E := (2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2
  let M := R*E
  have hS (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsource : signedCreatedPolynomial (d:=d) (m:=m) H T=∑x : I,w x • F x := by
    rw [signedCreatedPolynomial,negative_signed_stem_eq_sum H T V hS,map_sum]
    simp only [map_smul,I,F,w]
  have hE (x : I) : fieldEnergy (fun ij : Fin d × Fin d => F x ij.1 ij.2) ≤ E := by
    have h := principal_slice_energy (D:=D) hd hm' hg hcal f hf hm b hb x.2.val x.1.val (by omega : x.2.val≤ V) (by omega : x.1.val≤ T)
    have h' : fieldEnergy (fun ij : Fin d × Fin d => F x ij.1 ij.2) ≤ E*γ^x.1.val := by
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2) (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => F x ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [F,E,W,
        principalCreatedStemSourceLinear_apply,hilbertEnergyPolynomial,map_sum,map_pow,
        evalPolyMatrix_apply,Fintype.sum_prod_type,frobInner_eq_sum,pow_two,map_mul] using h
    have hnon : 0≤ E := by dsimp only [E,W]; positivity
    exact h'.trans (mul_le_of_le_one_right hnon (pow_le_one₀ hg hu))
  have hM (x : I) : fieldEnergy (A (F x)) ≤ M := by
    by_cases hz : x.2.val=0
    · have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
      have hF : F x=0 := by
        dsimp only [F]
        rw [hz,framedSquareSlice_zero_of_horizontal_support H hH]
        simp only [stemSourcePolynomial,Finsupp.support_zero,Finset.sum_empty,map_zero]
      rw [hF,map_zero]
      change fieldEnergy (fun _ : β => (0:SamplePoly d m)) ≤ M
      simp only [fieldEnergy,hilbertEnergyPolynomial,zero_pow (by decide : 2≠0),Finset.sum_const_zero,map_zero]
      dsimp only [M,E,W]
      positivity
    let N := 4*(x.2.val+x.1.val)
    have hp : sourceDepthCost (boundarySourceDepth x.1.val)=x.1.val := by cases x.1.val <;> rfl
    have hK := sourceMap_squareSlice_chaos (d:=d) (m:=m) H (horizontalSpace_support
      (properHorizontalPolynomial_mem_horizontalSpace b D f hf)) x.2.val (boundarySourceDepth x.1.val)
    have hK' (a b : Fin d) : stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H x.2.val) x.1.val a b∈chaosSubmodule d N := by
      rw [stemSourcePolynomial_eq_sourceMap]
      simpa only [hp,N] using hK a b
    have h := hA N (by dsimp only [N];omega) (by change N≤4*(V+T);dsimp only [N];omega) _ hK'
    exact h.trans (mul_le_mul_of_nonneg_left (hE x) hR)
  rw [hsource]
  exact (energy_linear_signed A F w (by intro x;simp [w]) hM).trans_eq (by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,M,E,mul_assoc])

theorem mixed_signed_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    fieldEnergy (mixedCoordinates (signedCreatedPolynomial (d:=d) (m:=m) H T)) ≤
      ((T+1:ℝ)*(V+1:ℝ))^2*(256*(4*W+5)^2/d)*((2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2) := by
  intro H V W
  apply signed_created_energy_transfer hd hm' hg hu hcal f hf hs hm b hb mixedCoordinateMap _ (by dsimp [W];positivity)
  intro N hN hn X hX
  apply (mixed_created_energy hd hN X hX).trans
  apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _)
  have hN' : (N:ℝ) ≤ 4*W := by dsimp only [W];exact_mod_cast (show N≤4*(V+T+2) by change N≤4*(V+T) at hn;omega)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hN']) _) (by norm_num)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `occupied_source` -/

section

/-! # Occupied double creation of the complete signed field -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments SingleHitMoments UsedBoundaryMoments ProperRecursion VerticalTailVariance

variable {d m : ℕ}

noncomputable def occupiedCreationMap :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] (Fin m → SamplePoly d m) where
  toFun := occupiedCreation
  map_add' _ _ := funext fun _ => by simp only [occupiedCreation,map_add,Pi.add_apply]
  map_smul' _ _ := funext fun _ => by simp only [occupiedCreation,map_smul,Pi.smul_apply,RingHom.id_apply]

set_option maxHeartbeats 900000 in
/-- The two Hermite degrees of the marked field are orthogonal before the second measurement. -/
theorem occupied_joint_energy {N : ℕ} (hd : 0< d) (hN : 1≤ N) (X : PolyMat (Fin m × Fin d) d)
    (hX : ∀i j,X i j∈chaosSubmodule d N) :
    fieldEnergy (occupiedCreationMap (jointCreatedOperator X)) ≤
      (16384*(N+7:ℝ)^6/(d:ℝ)^2)*fieldEnergy (fun ij : Fin d × Fin d => jointCreatedOperator X ij.1 ij.2) := by
  let A := singleFourthPolynomial X+(singleFourthPolynomial X)ᵀ
  let B := singleSecondPolynomial X+(singleSecondPolynomial X)ᵀ
  have hsum : jointCreatedOperator X=A+B := by
    rw [jointCreatedOperator_eq_single_add_transpose]
    simp only [singleCreatedPolynomial,Matrix.transpose_add,A,B]
    abel
  have hA (i j) : A i j∈chaosSubmodule d (N+4) :=
    Submodule.add_mem _ (created_sector_mem hN X hX i j).1 (created_sector_mem hN X hX j i).1
  have hB (i j) : B i j∈chaosSubmodule d (N+2) :=
    Submodule.add_mem _ (created_sector_mem hN X hX i j).2 (created_sector_mem hN X hX j i).2
  let R := 8192*(N+7:ℝ)^6/(d:ℝ)^2
  have hbound {k : ℕ} (hk : 1≤ k) (hu : (k:ℝ)+3≤ N+7) (P : PolyMat (Fin m × Fin d) d)
      (hp : ∀i j,P i j∈chaosSubmodule d k) :
      fieldEnergy (occupiedCreationMap P) ≤ R*fieldEnergy (fun ij : Fin d × Fin d => P ij.1 ij.2) := by
    apply (occupied_creation_energy hd hk P hp).trans
    apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _)
    dsimp only [R]
    gcongr
  have ha := hbound (k:=N+4) (by omega) (by push_cast; linarith) A hA
  have hb := hbound (k:=N+2) (by omega) (by push_cast; linarith) B hB
  rw [hsum,map_add]
  change fieldEnergy (fun r => occupiedCreationMap A r+occupiedCreationMap B r) ≤
    _*fieldEnergy (fun ij : Fin d × Fin d => A ij.1 ij.2+B ij.1 ij.2)
  rw [energy_add_orthogonal (P:=fun ij : Fin d × Fin d => A ij.1 ij.2)
    (Q:=fun ij : Fin d × Fin d => B ij.1 ij.2) (by omega : N+4≠N+2)
    (fun ij => hA ij.1 ij.2) (fun ij => hB ij.1 ij.2)]
  apply (fieldEnergy_add _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)).trans_eq ?_)
  dsimp only [R]
  ring

theorem occupied_signed_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    fieldEnergy (occupiedCreationMap (signedCreatedPolynomial (d:=d) (m:=m) H T)) ≤
      ((T+1:ℝ)*(V+1:ℝ))^2*(16384*(4*W+7)^6/(d:ℝ)^2)*((2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2) := by
  intro H V W
  apply signed_created_energy_transfer hd hm' hg hu hcal f hf hs hm b hb occupiedCreationMap _ (by dsimp [W]; positivity)
  intro N hN hu X hX
  apply (occupied_joint_energy hd hN X hX).trans
  apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _)
  have h : (N:ℝ) ≤ 4*W := by
    dsimp only [W,V]
    exact_mod_cast (show N≤4*(3*(D*S)+1+T+2) by omega)
  gcongr

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `centered` -/

section

/-! # The centered double correction to the occupied and mixed coordinates -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments DoubleHit ProperRecursion VerticalLongNormalOccupied
  HomogeneousSourceSlices HorizontalSpaceSupport VerticalLongFiniteCoefficients VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

noncomputable def centeredFieldMap : PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d where
  toFun := centeredFieldPolynomial
  map_add' K L := by ext i j; simp only [centeredFieldPolynomial,fourthFieldPolynomial,secondFieldPolynomial,
    Matrix.add_apply,map_add];abel_nf
  map_smul' c K := by ext i j; simp only [centeredFieldPolynomial,fourthFieldPolynomial,secondFieldPolynomial,
    Matrix.add_apply,Matrix.smul_apply,map_smul,smul_add,RingHom.id_apply]

theorem centered_sector_mem {N : ℕ} (hN : 1≤ N) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) (a b : Fin d) :
    fourthFieldPolynomial K a b∈chaosSubmodule d (N+4) ∧
    secondFieldPolynomial K a b∈chaosSubmodule d (N+2) := by
  have hmask (r : Fin m) (u w : Fin d) : doubleMaskLinear r a b (K u w)∈chaosSubmodule d N := by
    rw [←nativeDoubleCoefficient_apply]
    exact nativeDoubleCoefficient_mem N hN K hK _ _ _ _ _
  simp only [fourthFieldPolynomial,secondFieldPolynomial,fourthFull,secondFull,LinearMap.smul_apply]
  by_cases hab : a=b
  · simp only [hab,ite_true,LinearMap.zero_apply,smul_zero]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  simp only [ite_eq_right hab,LinearMap.sum_apply]
  constructor
  · apply Submodule.sum_mem
    intro r _
    change (∑u : Fin d,∑w : Fin d,_)∈_
    apply Submodule.sum_mem
    intro u _
    apply Submodule.sum_mem
    intro w _
    exact creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _
      (creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _ (hmask _ _ _) _) _) _) _
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro r _
    simp only [secondRow,LinearMap.coe_mk,AddHom.coe_mk]
    repeat' apply Submodule.add_mem
    all_goals apply Submodule.sum_mem; intro u _
    all_goals exact creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _ (hmask _ _ _) _) _

noncomputable def centeredCorrectionMap :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] (Fin m → SamplePoly d m) :=
  mixedCoordinateMap+occupiedCreationMap

/-- The correction produced by changing the mixed and occupied branches from
the joint source to the exclusive source costs a polynomial in chaos degree. -/
theorem correction_centered_energy {N : ℕ} (hd : 0< d) (hN : 1≤ N) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) :
    fieldEnergy (centeredCorrectionMap (centeredFieldMap K)) ≤
      (65536*(N+7:ℝ)^6)*fieldEnergy (fun ij : Fin d × Fin d => centeredFieldMap K ij.1 ij.2) := by
  let A := fourthFieldPolynomial K
  let B := secondFieldPolynomial K
  let R := 8192*(N+7:ℝ)^6
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hbound (n : ℕ) (hn : 1≤ n) (hn' : n≤ N+4) (X : PolyMat (Fin m × Fin d) d) (hX : ∀i j,X i j∈chaosSubmodule d n) :
      fieldEnergy (centeredCorrectionMap X) ≤ 4*R*fieldEnergy (fun ij : Fin d × Fin d => X ij.1 ij.2) := by
    have hmix := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd n _ (fun ij : Fin d × Fin d => hX ij.1 ij.2) 1
    have hocc := occupied_creation_energy hd hn X hX
    simp only [Nat.cast_one,pow_one,mul_one] at hmix
    have hng : (n:ℝ)+3≤ N+7 := by exact_mod_cast (show n+3≤ N+7 by omega)
    have hcoef1 : 128*(n+1:ℝ)^2/d≤ R := by
      apply (div_le_self (by positivity) hd1).trans
      exact mul_le_mul (by norm_num) ((pow_le_pow_left₀ (by positivity) (by linarith only [hng] : (n:ℝ)+1≤ N+7) 2).trans
        (pow_le_pow_right₀ (by have := Nat.cast_nonneg (α:=ℝ) N; linarith) (by decide : 2≤6))) (by positivity) (by norm_num)
    have hcoef2 : 8192*(n+3:ℝ)^6/(d:ℝ)^2≤ R := by
      apply (div_le_self (by positivity) (one_le_pow₀ hd1)).trans
      exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hng _) (by positivity) (by norm_num)
    apply (fieldEnergy_add (mixedCoordinateMap X) (occupiedCreationMap X)).trans
    have hl : fieldEnergy (mixedCoordinateMap X)≤ R*fieldEnergy (fun ij : Fin d × Fin d => X ij.1 ij.2) :=
      hmix.trans (mul_le_mul_of_nonneg_right hcoef1 (fieldEnergy_nonneg _))
    have hr : fieldEnergy (occupiedCreationMap X)≤ R*fieldEnergy (fun ij : Fin d × Fin d => X ij.1 ij.2) := hocc.trans (mul_le_mul_of_nonneg_right hcoef2 (fieldEnergy_nonneg _))
    apply (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num : (0:ℝ)≤2)).trans_eq
    ring
  have ha := hbound (N+4) (by omega) (by omega) A (fun i j => (centered_sector_mem hN K hK i j).1)
  have hb := hbound (N+2) (by omega) (by omega) B (fun i j => (centered_sector_mem hN K hK i j).2)
  have he : centeredFieldMap K=A+B := rfl
  rw [he,map_add]
  change fieldEnergy (fun r => centeredCorrectionMap A r+centeredCorrectionMap B r) ≤
    _*fieldEnergy (fun ij : Fin d × Fin d => A ij.1 ij.2+B ij.1 ij.2)
  rw [energy_add_orthogonal (P:=fun ij : Fin d × Fin d => A ij.1 ij.2)
    (Q:=fun ij : Fin d × Fin d => B ij.1 ij.2) (by omega : N+4≠N+2)
    (fun ij => (centered_sector_mem hN K hK ij.1 ij.2).1) (fun ij => (centered_sector_mem hN K hK ij.1 ij.2).2)]
  apply (fieldEnergy_add _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)).trans_eq ?_)
  dsimp only [R]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `centered_source` -/

section

/-! # Centered corrections across all signed depth and square slices -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments DoubleHit ProperRecursion VerticalLongNormalOccupied
  HomogeneousSourceSlices HorizontalSpaceSupport VerticalLongFiniteCoefficients VerticalTailVariance FreshBoundaryCovariance
  OriginalEstimatesProof
variable {d m : ℕ}

noncomputable def signedCenteredPolynomial (H : FramedCombination) (T : ℕ) : PolyMat (Fin m × Fin d) d :=
  centeredFieldMap (-finiteSignedActualStemPolynomial H T)

theorem signed_centered_energy_transfer {β : Type*} [Fintype β] {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B)
    (A : PolyMat (Fin m × Fin d) d →ₗ[ℝ] (β → SamplePoly d m))
    (R : ℝ) (hR : 0≤ R)
    (hA : ∀N,1≤ N → N≤4*(3*(D*S)+1+T) → ∀ X : PolyMat (Fin m × Fin d) d,
      (∀i j,X i j∈chaosSubmodule d N) →
      fieldEnergy (A (centeredFieldMap X))≤ R*fieldEnergy (fun ij : Fin d × Fin d => centeredFieldMap X ij.1 ij.2)) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    fieldEnergy (A (signedCenteredPolynomial H T)) ≤
      ((T+1:ℝ)*(V+1:ℝ))^2*R*((2:ℝ)^145*W^14*(D+1:ℝ)^2*B^2/d) := by
  intro H V W
  let I := Fin (T+1) × Fin (V+1)
  let F (x : I) := centeredFieldMap (stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H x.2.val) x.1.val)
  let w (x : I) := -((-1:ℝ)^x.1.val)
  let E := (2:ℝ)^145*W^14*(D+1:ℝ)^2*B^2/d
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hW : (1:ℝ)≤ W := by dsimp [W]; linarith only [Nat.cast_nonneg (α:=ℝ) V,Nat.cast_nonneg (α:=ℝ) T]
  have hS (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsource : signedCenteredPolynomial (d:=d) (m:=m) H T=∑x : I,w x • F x := by
    rw [signedCenteredPolynomial,negative_signed_stem_eq_sum H T V hS,map_sum]
    simp only [map_smul,I,F,w]
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hM (x : I) : fieldEnergy (A (F x))≤ R*E := by
    by_cases hz : x.2.val=0
    · have hF : F x=0 := by
        dsimp only [F]
        rw [hz,framedSquareSlice_zero_of_horizontal_support H hH]
        simp only [stemSourcePolynomial,Finsupp.support_zero,Finset.sum_empty,map_zero]
      rw [hF,map_zero]
      change fieldEnergy (fun _ : β => (0:SamplePoly d m)) ≤ _
      simp only [fieldEnergy,hilbertEnergyPolynomial,zero_pow (by decide : 2≠0),Finset.sum_const_zero,map_zero]
      dsimp only [E];positivity
    let n := x.2.val
    let j := x.1.val
    let s := 4*(n+j)
    let p := boundarySourceDepth j
    let K₀ := stemSourcePolynomial (d:=d) (m:=m) (framedSquareSlice H n) j
    have hN : 1 ≤ s := by dsimp only [s,n,j];omega
    have hn : s≤4*(V+T) := by dsimp only [s,n,j];omega
    have hp : sourceDepthCost p=j := by dsimp only [p]; cases j <;> rfl
    have hX (a b : Fin d) : K₀ a b∈chaosSubmodule d s := by
      dsimp only [K₀]
      rw [stemSourcePolynomial_eq_sourceMap]
      simpa only [hp] using sourceMap_squareSlice_chaos (d:=d) (m:=m) H hH n p a b
    have hE : fieldEnergy (fun ij : Fin d × Fin d => K₀ ij.1 ij.2)≤2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p (fun τ => if τ.squares=n then (1:ℝ) else 0)
        (by norm_num : (0:ℝ)≤1) (by intro i hi a; split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun x => v x.1 x.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K₀ ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K₀,stemSourcePolynomial_eq_sourceMap,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,
        framedPolynomial_eval,frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hD : (s+4:ℝ)≤4*W := by
      dsimp only [W];exact_mod_cast (show s+4 ≤ 4*(V+T+2) by omega)
    have hbig := doubleHit_source_constant_le (D:=s) hW hD
    change 4*(doubleHitMomentNumerator s+1)≤_ at hbig
    have hpos : 0≤ doubleHitMomentNumerator s := by
      dsimp [doubleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant];positivity
    have hcoef : (m:ℝ)*doubleHitMomentNumerator s/(d:ℝ)^4≤(2:ℝ)^144*W^14/(d:ℝ)^2 := by
      calc
        _ ≤ (d:ℝ)^2*((2:ℝ)^144*W^14)/(d:ℝ)^4 := by
          gcongr
          · exact_mod_cast hm'
          · linarith only [hbig,hpos]
        _ = _ := by field_simp
    apply (hA s hN hn K₀ hX).trans
    apply mul_le_mul_of_nonneg_left _ hR
    apply (centered_field_energy hd s hN K₀ hX).trans
    apply (mul_le_mul hcoef hE (fieldEnergy_nonneg _) (by positivity)).trans_eq
    dsimp only [E]
    field_simp
  rw [hsource]
  exact (energy_linear_signed A F w (by intro x;simp [w]) hM).trans_eq (by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,E,mul_assoc])

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
