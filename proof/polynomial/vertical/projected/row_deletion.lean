import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import proof.polynomial.vertical.derivative
import graph.vertical.signed_normal_occupied_high_moment

/-!
# Row deletion

This module collects the following parts, each in its own section:

- `hessian`: Closing the two exterior slots on an exactly single-occupied root
- `exclusive`: Exactly one occupied exterior column of the actual created source
- `occupied`: Measuring a created field at an already occupied row
- `row_deletion`: Deleting the measured row from an exactly single-coordinate collision
-/

/-! ## `hessian` -/

section

/-! # Closing the two exterior slots on an exactly single-occupied root -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy MPInsertion.GaussianIBP GaussianMehler
variable {d m : ℕ}

private theorem pderiv_outside_column (τ : FramedShape) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) {j : Fin d} (hj : j∉Set.range c) :
    MvPolynomial.pderiv (r,j) (sourceLabelPolynomial τ s c)=0 := by
  unfold sourceLabelPolynomial
  apply pderiv_prod_eq_zero
  intro t _
  apply pderiv_prod_eq_zero
  intro e _
  have hh : (r,j)≠(s t,c e) := fun h => hj ⟨_,(congrArg Prod.snd h).symm⟩
  simp only [GaussianMehler.pderiv_aeval_X,ite_eq_right hh]

/-- One orientation before summing over the labels of the original source.
The new row is q, the occupied exterior column is i and the free column is j. -/
noncomputable def exclusiveCreatedLabel (τ : FramedShape) (q : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : PolyMat (Fin m × Fin d) d := fun i j =>
  if q∉Set.range s ∧ i∈Set.range c ∧ j∉Set.range c then
    MvPolynomial.X (q,i)*MvPolynomial.X (q,j)*MvPolynomial.X (q,c 0)*MvPolynomial.X (q,c 1)*sourceLabelPolynomial τ s c else 0

private theorem exclusive_hessian_entry (τ : FramedShape) (q r : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,j) (exclusiveCreatedLabel τ q s c i j)) =
      if r=q ∧ q∉Set.range s ∧ i∈Set.range c ∧ j∉Set.range c then
        (1+(if i=c 0 then 1 else 0)+(if i=c 1 then 1 else 0):ℝ) •
          (MvPolynomial.X (q,c 0)*MvPolynomial.X (q,c 1)*sourceLabelPolynomial τ s c) else 0 := by
  unfold exclusiveCreatedLabel
  by_cases h : q∉Set.range s ∧ i∈Set.range c ∧ j∉Set.range c
  · rw [ite_eq_left h]
    obtain ⟨hq,hi,hj⟩ := h
    by_cases hr : r=q
    · subst r
      rw [ite_eq_left ⟨rfl,hq,hi,hj⟩]
      have hji : j≠i := fun he => hj (he ▸ hi)
      have hj0 : j≠c 0 := fun he => hj ⟨_,he.symm⟩
      have hj1 : j≠c 1 := fun he => hj ⟨_,he.symm⟩
      have hdj : MvPolynomial.pderiv (q,j) (MvPolynomial.X (q,i)*MvPolynomial.X (q,j)*
          MvPolynomial.X (q,c 0)*MvPolynomial.X (q,c 1)*sourceLabelPolynomial τ s c) =
          MvPolynomial.X (q,i)*MvPolynomial.X (q,c 0)*MvPolynomial.X (q,c 1)*sourceLabelPolynomial τ s c := by
        simp [MvPolynomial.pderiv_X,Ne.symm hji,Ne.symm hj0,Ne.symm hj1,pderiv_outside_column τ s c q hj]
        ring
      rw [hdj]
      by_cases h0 : i=c 0 <;> by_cases h1 : i=c 1 <;>
        simp [MvPolynomial.pderiv_X,h0,h1,Ne.symm,
          sourceLabelPolynomial_pderiv_fresh τ s c q i hq,MvPolynomial.smul_eq_C_mul] <;>
        simp_all [sourceLabelPolynomial_pderiv_fresh] <;> ring
    · rw [ite_eq_right (fun h => hr h.1)]
      simp [MvPolynomial.pderiv_X,Ne.symm hr,
        pderiv_outside_column τ s c r hj]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h hh.2),map_zero,map_zero]

/-- The exact mixed Hessian of one labelled source has (d-c)(c+2) ways to
erase its exterior slots. Every surviving term retains the original row q. -/
theorem exclusive_hessian_label (τ : FramedShape) (q r : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) :
    sourceDoubleDerivativeRow r (exclusiveCreatedLabel τ q s c) =
      if r=q ∧ q∉Set.range s then (((d-(τ.interior+2):ℕ):ℝ)*(τ.interior+2+2:ℝ)) •
        (MvPolynomial.X (q,c 0)*MvPolynomial.X (q,c 1)*sourceLabelPolynomial τ s c) else 0 := by
  simp only [sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,exclusive_hessian_entry]
  by_cases hh : r=q ∧ q∉Set.range s
  · obtain ⟨rfl,hq⟩ := hh
    simp only [true_and,eq_self,hq,not_false_eq_true,ite_true]
    let U := Finset.univ.map c
    have hU (i : Fin d) : i∈Set.range c ↔ i∈U := by simp [U,Finset.mem_map]
    simp_rw [hU]
    have hUc : U.card=τ.interior+2 := by simp [U]
    have h0 : c 0∈U := (hU _).mp ⟨_,rfl⟩
    have h1 : c 1∈U := (hU _).mp ⟨_,rfl⟩
    have hj (i : Fin d) (a : ℝ) (P : SamplePoly d m) :
        (∑j : Fin d,if i∈U ∧ j∉U then a • P else 0) =
          if i∈U then ((d-(τ.interior+2):ℕ):ℝ) • (a • P) else 0 := by
      by_cases hi : i∈U
      · simp only [hi,true_and,ite_true,←Finset.sum_filter,Finset.sum_const]
        rw [show Finset.univ.filter (fun j : Fin d => j∉U)=Uᶜ by ext; simp]
        rw [Finset.card_compl,Fintype.card_fin,hUc,Nat.cast_smul_eq_nsmul]
      · simp [hi]
    change (∑i : Fin d,∑j : Fin d,if i∈U ∧ j∉U then _ else 0)=_
    simp_rw [hj]
    rw [←Finset.sum_filter,show Finset.univ.filter (fun i : Fin d => i∈U)=U by ext;simp]
    simp_rw [←Finset.smul_sum,←Finset.sum_smul]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',h0,h1,ite_true,hUc,smul_smul,Nat.cast_add,Nat.cast_ofNat]
    congr 2
    ring
  · rw [ite_eq_right hh]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun h => hh ⟨h.1,h.2.1⟩)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `exclusive` -/

section

/-! # Exactly one occupied exterior column of the actual created source -/
open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy MPInsertion.GaussianIBP GaussianMehler
  DoubleHit FreshBoundaryCovariance WrapProductBridge
variable {d m : ℕ}

noncomputable def exclusiveOrientation (τ : FramedShape) : PolyMat (Fin m × Fin d) d :=
  ∑q : Fin m,∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,exclusiveCreatedLabel τ q s c

noncomputable def exclusiveSource (τ : FramedShape) : PolyMat (Fin m × Fin d) d :=
  exclusiveOrientation τ+(exclusiveOrientation τ)ᵀ

theorem exclusive_orientation_hessian (τ : FramedShape) (r : Fin m) :
    sourceDoubleDerivativeRow r (exclusiveOrientation (d:=d) τ)=
      (((d-(τ.interior+2):ℕ):ℝ)*(τ.interior+2+2:ℝ)) • freshConstraintPolynomial τ r := by
  unfold exclusiveOrientation freshConstraintPolynomial
  simp only [map_sum,exclusive_hessian_label,Finset.smul_sum]
  rw [Finset.sum_eq_single r]
  · simp only [eq_self,true_and]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split <;> simp_all
  · intro q _ h
    simp [Ne.symm h]
  · simp

private theorem hessian_transpose (K : PolyMat (Fin m × Fin d) d) (r : Fin m) :
    sourceDoubleDerivativeRow r Kᵀ=sourceDoubleDerivativeRow r K := by
  simp only [sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact GaussianPolynomialEnergy.pderiv_comm _ _ _

theorem exclusive_source_hessian (τ : FramedShape) (r : Fin m) :
    sourceDoubleDerivativeRow r (exclusiveSource (d:=d) τ)=
      (2*((d-(τ.interior+2):ℕ):ℝ)*(τ.interior+2+2:ℝ)) • freshConstraintPolynomial τ r := by
  rw [exclusiveSource,map_add,hessian_transpose,exclusive_orientation_hessian,←add_smul]
  congr 1
  ring

theorem exclusive_orientation_eval (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun x => v x.1 x.2) (exclusiveOrientation τ)=
      freshSingleACollision τ v-freshDoubleCollision τ v := by
  ext i j
  simp only [evalPolyMatrix_apply,exclusiveOrientation,Matrix.sum_apply,map_sum,exclusiveCreatedLabel,Matrix.sub_apply]
  by_cases hij : i=j
  · subst j
    simp only [freshSingleACollision,freshDoubleCollision,ite_true,sub_zero,and_not_self,and_false,ite_false,map_zero,Finset.sum_const_zero]
  · simp only [freshSingleACollision,freshDoubleCollision,ite_eq_right hij,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hq : q∈Set.range s <;> by_cases hi : i∈Set.range c <;> by_cases hj : j∈Set.range c <;>
      simp [hq,hi,hj,interaction,sourceLabelPolynomial_eval]
    exact Or.inl rfl

/-- Subtracting two centered double hits leaves the exclusive signed polynomial.
The two-copy subtraction cancels precisely the two leading pair counterterms. -/
theorem exclusive_source_eval (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun x => v x.1 x.2) (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) =
      evalPolyMatrix (fun x => v x.1 x.2) (exclusiveSource τ)+2 • nativeCenteredSource τ v := by
  rw [exclusiveSource,map_add,jointCreatedOperator_source_eval τ hrow hcol,exclusive_orientation_eval]
  have ht : evalPolyMatrix (fun x => v x.1 x.2) (exclusiveOrientation τ)ᵀ =
      (evalPolyMatrix (fun x => v x.1 x.2) (exclusiveOrientation τ))ᵀ := rfl
  rw [ht,exclusive_orientation_eval,Matrix.transpose_sub,(freshDoubleCollision_isSymm τ v).eq,
    ←freshSingleBCollision_eq_transpose_singleA]
  unfold nativeCenteredSource
  module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `occupied` -/

section

/-! # Measuring a created field at an already occupied row

The first collision gives a new row of Hermite degree two or four.
The original occupied rows have degree four. On these three possible
degrees the polynomial 3N/4 − N²/8 is exactly the occupied-row indicator.
-/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments

variable {d m : ℕ}

noncomputable def createdOccupiedRowMask (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] PolyMat (Fin m × Fin d) d :=
  (3/4:ℝ) • rowNumberPolyMatrix r - (1/8:ℝ) • (rowNumberPolyMatrix r).comp (rowNumberPolyMatrix r)

theorem createdOccupiedRowMask_entry {r : Fin m} {i j : Fin d} {K : PolyMat (Fin m × Fin d) d}
    {n : ℕ} (h : rowNumberOperator r (K i j)=(n:ℝ) • K i j) (hn : n=0 ∨ n=2 ∨ n=4) :
    createdOccupiedRowMask r K i j=if n=0 then 0 else K i j := by
  simp only [createdOccupiedRowMask,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Matrix.sub_apply,Matrix.smul_apply,rowNumberPolyMatrix_apply,h,rowNumberOperator_smul,smul_smul]
  rcases hn with rfl | rfl | rfl <;> norm_num <;> module

noncomputable def occupiedCreation (K : PolyMat (Fin m × Fin d) d) (r : Fin m) : SamplePoly d m :=
  doubleCreationRow r (createdOccupiedRowMask r K)

private theorem number_double (r : Fin m) (K : PolyMat (Fin m × Fin d) d) :
    rowNumberOperator r (doubleCreationRow r K) =
      doubleCreationRow r (rowNumberPolyMatrix r K)+(2:ℝ) • doubleCreationRow r K := by
  simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,rowNumberOperator_creation,
    gaussianCreation_add,Finset.sum_add_distrib,rowNumberPolyMatrix_apply]
  module

private theorem triple_eq (r : Fin m) (K : PolyMat (Fin m × Fin d) d) :
    doubleCreationRow r (rowNumberPolyMatrix r K)=
      tripleRowGradient r (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  simp only [tripleRowGradient,LinearMap.coe_mk,AddHom.coe_mk,rowThirdField_divergence,
    doubleCreationRow,rowNumberPolyMatrix_apply,rowNumberOperator_eq_creation_sum,gaussianCreation_sum]
  rfl

theorem occupiedCreation_eq (r : Fin m) (K : PolyMat (Fin m × Fin d) d) :
    occupiedCreation K r =
      tripleRowGradient r (fun ij : Fin d × Fin d => K ij.1 ij.2) -
      (1/8:ℝ) • rowNumberOperator r (tripleRowGradient r (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  simp only [occupiedCreation,createdOccupiedRowMask,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,map_sub,map_smul,←triple_eq,number_double]
  module

/-- For a homogeneous matrix, measuring the occupied component by two Gaussian
creations gains two inverse powers of the dimension in squared row energy. -/
theorem occupied_creation_energy {N : ℕ} (hd : 0< d) (hN : 1≤ N) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀i j,K i j∈chaosSubmodule d N) :
    fieldEnergy (occupiedCreation K) ≤ (8192*(N+3:ℝ)^6/(d:ℝ)^2)*
      fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let F := fun ij : Fin d × Fin d => K ij.1 ij.2
  let U := fun r : Fin m => tripleRowGradient r F
  let Z := fun r : Fin m => rowNumberOperator r (U r)
  let M := 2048*(N+3:ℝ)^4/(d:ℝ)^2
  have hU : fieldEnergy U ≤ M*fieldEnergy F := by
    have h := rowTripleCreation_gradient_moment_le hd N F (fun ij => hK ij.1 ij.2) 1
    simpa only [M,U,tripleRowGradient,LinearMap.coe_mk,AddHom.coe_mk,divergenceEnergyPolynomial,
      fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,one_pow,pow_one,Nat.cast_one,mul_one] using h
  have hmem (r : Fin m) : U r∈chaosSubmodule d ((N+1)+1) := by
    change tripleRowGradient r (fun ij : Fin d × Fin d => K ij.1 ij.2) ∈ _
    rw [←triple_eq]
    simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply creation_mem_chaosSubmodule
    apply creation_mem_chaosSubmodule
    simpa only [rowNumberField_apply,rowNumberPolyMatrix_apply,F] using
      rowNumberField_mem N hN F (fun ij => hK ij.1 ij.2) (r,(i,j))
  have hZ : fieldEnergy Z ≤ (32*(N+3:ℝ)^2)*fieldEnergy U := by
    have h := selectedBlockNumberField_moment_le hd Prod.fst id ((N+1)+1) U hmem 1
    have hz : selectedBlockNumberField Prod.fst id U=Z := funext (fun r => blockNumberField_row U r r)
    simpa only [hz,fieldEnergy,Nat.cast_one,pow_one,mul_one,
      Nat.cast_add,show (N:ℝ)+1+1+1=N+3 by ring] using h
  have he : occupiedCreation K=fun r => U r+(-1/8:ℝ) • Z r := by
    funext r
    rw [occupiedCreation_eq]
    dsimp only [U,Z,F]
    module
  rw [he]
  apply (fieldEnergy_add U (fun r => (-1/8:ℝ) • Z r)).trans
  rw [fieldEnergy_smul]
  have hc : 2*(1+(-1/8:ℝ)^2*(32*(N+3:ℝ)^2)) ≤ 4*(N+3:ℝ)^2 := by
    nlinarith only [sq_nonneg (N:ℝ),Nat.cast_nonneg N (α:=ℝ)]
  calc
    _ ≤ 2*(fieldEnergy U+(-1/8:ℝ)^2*((32*(N+3:ℝ)^2)*fieldEnergy U)) := by gcongr
    _ = (2*(1+(-1/8:ℝ)^2*(32*(N+3:ℝ)^2)))*fieldEnergy U := by ring
    _ ≤ (4*(N+3:ℝ)^2)*(M*fieldEnergy F) := mul_le_mul hc hU (fieldEnergy_nonneg _) (by positivity)
    _ = _ := by dsimp only [M,F]; ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `row_deletion` -/

section

/-! # Deleting the measured row from an exactly single-coordinate collision -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy MPInsertion.GaussianIBP GaussianMehler
variable {d m : ℕ}

private theorem number_other_X (q r : Fin m) (h : q≠r) (i : Fin d) (P : SamplePoly d m) :
    rowNumberOperator r (MvPolynomial.X (q,i)*P)=MvPolynomial.X (q,i)*rowNumberOperator r P := by
  have hx : rowNumberOperator r (MvPolynomial.X (q,i) : SamplePoly d m)=0 := by
    simpa only [sampleHermite_one,aeval_X,ite_eq_right h,zero_smul] using
      rowNumberOperator_sampleHermite (d:=d) r q i 1
  rw [rowNumberOperator_mul_of_disjoint r _ _ (fun a => ?_),hx,zero_mul,zero_add]
  rw [MvPolynomial.pderiv_X_of_ne (fun he => h (congrArg Prod.fst he)),zero_mul]

private theorem number_fresh_X (q : Fin m) (i : Fin d) {P : SamplePoly d m} {n : ℝ}
    (h : rowNumberOperator q P=n • P) (hz : MvPolynomial.pderiv (q,i) P=0) :
    rowNumberOperator q (MvPolynomial.X (q,i)*P)=(n+1) • (MvPolynomial.X (q,i)*P) := by
  rw [rowNumberOperator_X_mul,h,hz,smul_zero,sub_zero,mul_smul_comm,add_smul,one_smul]

private theorem mask_X_degree_three (q : Fin m) (i : Fin d) (B : SamplePoly d m)
    (h : rowNumberOperator q B=(3:ℝ) • B) :
    let P := MvPolynomial.X (q,i)*B
    (3/4:ℝ) • rowNumberOperator q P-(1/8:ℝ) • rowNumberOperator q (rowNumberOperator q P)=P := by
  intro P
  let D := MvPolynomial.pderiv (q,i) B
  have hP : rowNumberOperator q P = (4:ℝ) • P-(2*(d:ℝ)⁻¹) • D := by
    dsimp only [P,D]
    rw [rowNumberOperator_X_mul,h,mul_smul_comm]
    module
  have hD : rowNumberOperator q D=(2:ℝ) • D := by
    simpa only [show (3:ℝ)-1=2 by norm_num,D] using rowNumber_pderiv_eigenvector q B 3 h i
  have hsub (A C : SamplePoly d m) : rowNumberOperator q (A-C)=rowNumberOperator q A-rowNumberOperator q C :=
    (rowNumberLinear q).map_sub _ _
  rw [hP,hsub,rowNumberOperator_smul,rowNumberOperator_smul,hP,hD]
  module

/-- The occupied projection keeps precisely the labels for which the queried
row is the fresh root or is in the original source. -/
theorem occupied_exclusive_label (τ : FramedShape) (hr : τ.DegreeFourRows)
    (q r : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    createdOccupiedRowMask r (exclusiveCreatedLabel (d:=d) τ q s c)=
      if r=q ∨ r∈Set.range s then exclusiveCreatedLabel τ q s c else 0 := by
  funext i j
  let X := fun a : Fin d => (MvPolynomial.X (q,a) : SamplePoly d m)
  let H := sourceLabelPolynomial τ s c
  let B := X j*(X (c 0)*(X (c 1)*H))
  let P := exclusiveCreatedLabel τ q s c
  have hz (a : Fin d) (hq : q∉Set.range s) : MvPolynomial.pderiv (q,a) H=0 :=
    sourceLabelPolynomial_pderiv_fresh τ s c q a hq
  by_cases hgate : q∉Set.range s ∧ i∈Set.range c ∧ j∉Set.range c
  · have hentry : P i j=X i*B := by simp [P,B,X,H,exclusiveCreatedLabel,hgate,mul_assoc]
    by_cases hrq : r=q
    · subst r
      rw [ite_eq_left (Or.inl rfl)]
      change (3/4:ℝ) • rowNumberOperator q (P i j)-
        (1/8:ℝ) • rowNumberOperator q (rowNumberOperator q (P i j))=P i j
      rw [hentry]
      apply mask_X_degree_three
      have hx0 : rowNumberOperator q H=(0:ℝ) • H := by
        simpa only [ite_eq_right hgate.1] using rowNumberOperator_sourceLabel_degreeFour q τ hr s c
      have h10 : c 1≠c 0 := by
        intro he
        have hh := congrArg Fin.val (c.injective he)
        change 1%(τ.interior+2)=0 at hh
        rw [Nat.mod_eq_of_lt (show 1<τ.interior+2 by omega)] at hh
        contradiction
      have h1 := number_fresh_X q (c 1) hx0 (hz _ hgate.1)
      have hi0 : MvPolynomial.pderiv (q,c 0) (X (c 1)*H)=0 := by
        simp [X,MvPolynomial.pderiv_X,h10,hz _ hgate.1]
      have h2 := number_fresh_X q (c 0) h1 hi0
      have hj (a : Fin (τ.interior+2)) : c a≠j := fun he => hgate.2.2 ⟨a,he⟩
      have hij : MvPolynomial.pderiv (q,j) (X (c 0)*(X (c 1)*H))=0 := by
        simp [X,MvPolynomial.pderiv_X,hj,hz _ hgate.1]
      simpa only [show (0:ℝ)+1+1+1=3 by norm_num] using number_fresh_X q j h2 hij
    · have hdeg : rowNumberOperator r (P i j)=
          (if r∈Set.range s then (4:ℝ) else 0) • P i j := by
        rw [hentry]
        dsimp only [X,B,H]
        simp only [number_other_X q r (Ne.symm hrq),rowNumberOperator_sourceLabel_degreeFour r τ hr s c,mul_smul_comm]
      by_cases hs : r∈Set.range s
      · rw [ite_eq_left (Or.inr hs)]
        exact (createdOccupiedRowMask_entry (n:=4) (by simpa only [hs,ite_true,Nat.cast_ofNat] using hdeg)
          (Or.inr (Or.inr rfl))).trans (ite_eq_right (by decide))
      · rw [ite_eq_right (not_or.mpr ⟨hrq,hs⟩)]
        exact (createdOccupiedRowMask_entry (n:=0) (by simpa only [ite_eq_right hs,Nat.cast_zero] using hdeg)
          (Or.inl rfl)).trans (ite_eq_left rfl)
  · have hp : P i j=0 := ite_eq_right hgate
    have hn : rowNumberOperator r (0 : SamplePoly d m)=0 := (rowNumberLinear r).map_zero
    change (3/4:ℝ) • rowNumberOperator r (P i j)-
      (1/8:ℝ) • rowNumberOperator r (rowNumberOperator r (P i j))=_
    simp only [hp,hn,smul_zero,sub_zero]
    split <;> simp_all only [P,Matrix.zero_apply]

/-- Both the first collision root and the original tree omit the queried row. -/
noncomputable def deletedExclusiveOrientation (τ : FramedShape) (r : Fin m) : PolyMat (Fin m × Fin d) d :=
  ∑q : Fin m,∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
    if r=q ∨ r∈Set.range s then 0 else exclusiveCreatedLabel τ q s c

noncomputable def deletedExclusiveSource (τ : FramedShape) (r : Fin m) : PolyMat (Fin m × Fin d) d :=
  deletedExclusiveOrientation τ r + (deletedExclusiveOrientation τ r)ᵀ

theorem exclusive_sub_occupied (τ : FramedShape) (hr : τ.DegreeFourRows) (r : Fin m) :
    exclusiveSource (d:=d) τ-createdOccupiedRowMask r (exclusiveSource τ)=deletedExclusiveSource τ r := by
  have hA : exclusiveOrientation (d:=d) (m:=m) τ-createdOccupiedRowMask r (exclusiveOrientation τ)=
      deletedExclusiveOrientation τ r := by
    simp only [exclusiveOrientation,deletedExclusiveOrientation,map_sum,occupied_exclusive_label τ hr,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split <;> simp_all
  have ht (X : PolyMat (Fin m × Fin d) d) : createdOccupiedRowMask r Xᵀ=(createdOccupiedRowMask r X)ᵀ := by
    funext i j
    simp only [createdOccupiedRowMask,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      Matrix.sub_apply,Matrix.smul_apply,rowNumberPolyMatrix_apply,Matrix.transpose_apply]
  simp only [exclusiveSource,deletedExclusiveSource,map_add,ht,←hA,Matrix.transpose_sub]
  abel

private theorem deleted_entry_fresh (τ : FramedShape) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (deletedExclusiveOrientation τ r i j)=0 := by
  simp only [deletedExclusiveOrientation,Matrix.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  by_cases h : r=q ∨ r∈Set.range s
  · rw [ite_eq_left h]; exact map_zero _
  · rw [ite_eq_right h]
    have hr := not_or.mp h
    unfold exclusiveCreatedLabel
    split
    · have hx (b : Fin d) : MvPolynomial.pderiv (r,a) (MvPolynomial.X (q,b) : SamplePoly d m)=0 :=
        MvPolynomial.pderiv_X_of_ne (fun he => hr.1 (congrArg Prod.fst he).symm)
      simp [hx,sourceLabelPolynomial_pderiv_fresh τ s c r a hr.2]
    · exact map_zero _

theorem deleted_exclusive_row_fresh (τ : FramedShape) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (deletedExclusiveSource τ r i j)=0 := by
  simp only [deletedExclusiveSource,Matrix.add_apply,Matrix.transpose_apply,map_add,deleted_entry_fresh,add_zero]

private theorem deleted_diag (τ : FramedShape) (r : Fin m) (i : Fin d) : deletedExclusiveSource τ r i i=0 := by
  simp only [deletedExclusiveSource,Matrix.add_apply,Matrix.transpose_apply]
  suffices h : deletedExclusiveOrientation τ r i i=0 by rw [h,add_zero]
  simp only [deletedExclusiveOrientation,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  split <;> simp [exclusiveCreatedLabel]

/-- The remaining double creation is literally an ordinary measurement of a
source independent of the measured row. This holds for the original sample. -/
theorem exclusive_creation_sub_occupied (τ : FramedShape) (hr : τ.DegreeFourRows) (r : Fin m) :
    doubleCreationRow r (exclusiveSource (d:=d) τ)-occupiedCreation (exclusiveSource τ) r =
      sourceConstraintRow r (deletedExclusiveSource τ r) := by
  rw [occupiedCreation,←map_sub,exclusive_sub_occupied τ hr]
  simp only [doubleCreationRow,sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    simp [deleted_diag,gaussianCreation_zero]
  · simp [gaussianCreation,deleted_exclusive_row_fresh,MvPolynomial.pderiv_X,Ne.symm h]
    ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
