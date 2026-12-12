import proof.polynomial.vertical.projected.row_deletion
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.deleted.measurement
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.deleted.weighted
import graph.polynomial.horizontal.direct_replacement

/-!
# Zeroth energy

This module collects the following parts, each in its own section:

- `source`: The measured polynomial on the literal sample with one observation removed
- `coordinates`: Quadratic measurements of the exclusive part of the signed field
- `zeroth_energy`: Finite energy of the zeroth Gram term after retaining its signed principal source
-/

/-! ## `source` -/

section

/-! # The measured polynomial on the literal sample with one observation removed -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy MPInsertion.GaussianIBP GaussianMehler
  FreshQuadraticGate ProperRecursion

variable {d n : ℕ}

private theorem exclusive_label_on_other_rows (τ : FramedShape) (r : Fin (n+1)) (q : Fin n)
    (s : Fin τ.squares ↪ Fin n) (c : Fin (τ.interior+2) ↪ Fin d)
    (v : Fin (n+1) → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun x => v x.1 x.2)
      (exclusiveCreatedLabel τ (r.succAbove q) (s.trans r.succAboveEmb) c i j)=
    MvPolynomial.eval (fun x => Fin.removeNth r v x.1 x.2) (exclusiveCreatedLabel τ q s c i j) := by
  have hu : r.succAbove q ∈ Set.range (s.trans r.succAboveEmb) ↔ q∈Set.range s := by
    simp only [Set.mem_range,Function.Embedding.trans_apply,Fin.coe_succAboveEmb,Fin.succAbove_right_inj]
  unfold exclusiveCreatedLabel
  simp only [hu]
  split
  · simp only [map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval]
    rfl
  · rfl

theorem deleted_exclusive_eval (τ : FramedShape) (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) :
    evalPolyMatrix (fun x => v x.1 x.2) (deletedExclusiveSource τ r)=
      evalPolyMatrix (fun x => Fin.removeNth r v x.1 x.2) (exclusiveSource τ) := by
  have hA (i j : Fin d) : MvPolynomial.eval (fun x => v x.1 x.2) (deletedExclusiveOrientation τ r i j)=
      MvPolynomial.eval (fun x => Fin.removeNth r v x.1 x.2) (exclusiveOrientation τ i j) := by
    simp only [deletedExclusiveOrientation,exclusiveOrientation,Matrix.sum_apply,map_sum]
    rw [Fin.sum_univ_succAbove _ r]
    simp only [eq_self,true_or,ite_true,Matrix.zero_apply,map_zero,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro q _
    let F := fun (s : Fin τ.squares ↪ Fin (n+1)) =>
      ∑c : Fin (τ.interior+2) ↪ Fin d,MvPolynomial.eval (fun x => v x.1 x.2)
        (exclusiveCreatedLabel τ (r.succAbove q) s c i j)
    have hsum (s : Fin τ.squares ↪ Fin (n+1)) :
        (∑c : Fin (τ.interior+2) ↪ Fin d,MvPolynomial.eval (fun x => v x.1 x.2)
          ((if r=r.succAbove q ∨ r∈Set.range s then (0:PolyMat (Fin (n+1) × Fin d) d)
            else exclusiveCreatedLabel τ (r.succAbove q) s c) i j))=if r∉Set.range s then F s else 0 := by
      by_cases h : r∈Set.range s <;> simp only [h,r.ne_succAbove q,false_or,ite_true,ite_false,
        not_true_eq_false,not_false_eq_true,Matrix.zero_apply,map_zero,Finset.sum_const_zero,F]
    simp_rw [hsum]
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p:=fun s : Fin τ.squares ↪ Fin (n+1) => r∉Set.range s) (by intro s;simp) F]
    symm
    apply Fintype.sum_equiv (freshEmbeddingEquiv (k:=τ.squares) r)
    intro s
    exact Finset.sum_congr rfl (fun c _ => (exclusive_label_on_other_rows τ r q s c v i j).symm)
  funext i j
  simp only [evalPolyMatrix_apply,deletedExclusiveSource,exclusiveSource,Matrix.add_apply,
    Matrix.transpose_apply,map_add,hA]

/-- After removing occupied double creation, the measured vector is exactly
the quadratic form built on the remaining m−1 observations. -/
theorem exclusive_fresh_measured (τ : FramedShape) (hr : τ.DegreeFourRows) (r : Fin (n+1))
    (v : Fin (n+1) → Fin d → ℝ) :
    MvPolynomial.eval (fun x => v x.1 x.2)
      (doubleCreationRow r (exclusiveSource τ)-occupiedCreation (exclusiveSource τ) r) =
      v r ⬝ᵥ (evalPolyMatrix (fun x => Fin.removeNth r v x.1 x.2) (exclusiveSource τ) *ᵥ v r) := by
  rw [exclusive_creation_sub_occupied τ hr,sourceConstraintRow_eval,deleted_exclusive_eval]
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `coordinates` -/

section

/-! # Quadratic measurements of the exclusive part of the signed field -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion MPInsertion.GaussianIBP GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment DoubleHitMoments DoubleHit FreshQuadraticGate CompressedLiftGram
  VerticalTailVariance OriginalEstimatesProof Quantitative.polynomialWitness
variable {d m n : ℕ}

/-- Every coordinate sent into the remaining inverse uses the signed source
evaluated on precisely the sample with that coordinate's row removed. -/
theorem signed_deleted_eval (H : FramedCombination) (L : ℕ) (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H L r)=
      v r ⬝ᵥ (evalPolyMatrix (fun x => Fin.removeNth r v x.1 x.2) (signedExclusivePolynomial H L) *ᵥ v r) := by
  simp only [signedDeletedCoordinates,signedExclusivePolynomial,exclusiveStemPolynomial,map_sum,map_smul,
    sourceConstraintRow_eval,deleted_exclusive_eval,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,
    dotProduct_smul,MvPolynomial.smul_eval,smul_eq_mul,constraintMap_apply]

private noncomputable def flattenField : PolyMat (Fin m × Fin d) d →ₗ[ℝ] ((Fin d × Fin d) → SamplePoly d m) where
  toFun X := fun ij => X ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem flattenField_apply (X : PolyMat (Fin m × Fin d) d) (ij : Fin d × Fin d) :
    flattenField X ij=X ij.1 ij.2 := rfl

noncomputable def signedCenteredMatrix (H : FramedCombination) (L : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  evalPolyMatrix (fun x => v x.1 x.2) (signedCenteredPolynomial H L)

theorem signed_centered_matrix_energy {D S L : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    (∫v : Fin m → Fin d → ℝ,frobInner (signedCenteredMatrix H L v) (signedCenteredMatrix H L v) ∂gaussianSample d m) ≤
      ((L+1:ℝ)*(V+1:ℝ))^2*((2:ℝ)^145*(V+L+2:ℝ)^14*(D+1:ℝ)^2*B^2/d) := by
  intro H V
  have h := signed_centered_energy_transfer (T:=L) (D:=D) hd hm' hg hu hcal f hf hs hm b hb
    (flattenField (d:=d) (m:=m)) 1 zero_le_one (fun N _ _ X _ => by rw [one_mul];exact le_rfl)
  change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (hilbertEnergyPolynomial (flattenField (signedCenteredPolynomial H L))) ∂gaussianSample d m) ≤ _ at h
  simpa only [V,hilbertEnergyPolynomial,flattenField_apply,Fintype.sum_prod_type,
    map_sum,map_pow,map_mul,signedCenteredMatrix,frobInner_eq_sum,evalPolyMatrix_apply,pow_two,mul_one] using h

private theorem signed_centered_symm_trace (H : FramedCombination) (hH : H∈horizontalSpace)
    (L : ℕ) (v : Fin m → Fin d → ℝ) :
    (signedCenteredMatrix H L v).IsSymm ∧ (signedCenteredMatrix H L v).trace=0 := by
  let X := signedCreatedField H v L
  let Y := evalPolyMatrix (fun x => v x.1 x.2) (signedExclusivePolynomial H L)
  let Z := signedCenteredMatrix H L v
  have hx : X=Y+(2:ℝ) • Z := by
    have h := congrArg (evalPolyMatrix (fun x => v x.1 x.2)) (signed_created_eq_exclusive_add_centered H hH L)
    simpa only [X,Y,Z,signedCreatedField,signedCreatedPolynomial,signedCenteredMatrix,map_add,map_smul] using h
  have hY : Y.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Y,evalPolyMatrix_apply,signedExclusivePolynomial,exclusiveStemPolynomial,exclusiveSource,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,map_sum,map_add,
      MvPolynomial.smul_eval]
    simp only [add_comm]
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    have hh := (signedCreated_symm H v L).apply i j
    change X j i=X i j at hh
    rw [hx] at hh
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh
    exact (show Z j i=Z i j by linarith only [hh,hY.apply i j])
  · apply Finset.sum_eq_zero
    intro i _
    change Z i i=0
    have he := congrFun (congrFun hx i) i
    have hy : Y i i=0 := by simp only [Y,evalPolyMatrix_apply,signed_exclusive_diag H hH L,map_zero]
    have hx0 : X i i=0 := by
      change MvPolynomial.eval _ (signedCreatedPolynomial H L i i)=0
      rw [signed_created_diag,map_zero]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hy,hx0,zero_add] at he
    linarith only [he]

theorem fresh_centered_isPolyFn (H : FramedCombination) (L : ℕ) (r : Fin (n+1)) :
    IsPolyFn (fun v => freshQuadratic (signedCenteredMatrix (d:=d) H L) r v) := by
  let Y := signedCenteredMatrix (d:=d) (m:=n) H L
  have hY (i j : Fin d) : IsPolyFn (fun w => Y w i j) := ⟨_,fun _ => rfl⟩
  simp only [freshQuadratic,Matrix.mulVec,dotProduct]
  apply IsPolyFn.sum
  intro i _
  apply (IsPolyFn.coord r i).mul
  apply IsPolyFn.sum
  intro j _
  apply IsPolyFn.mul _ (IsPolyFn.coord r j)
  obtain ⟨P,hP⟩ := hY i j
  refine ⟨MvPolynomial.rename (fun x : Fin n × Fin d => (r.succAbove x.1,x.2)) P, fun v => ?_⟩
  rw [MvPolynomial.eval_rename]
  exact hP (deleteRow r v)

/-- Squared energy of the entire vector of deleted centered-double tests.
Each coordinate costs 2/d²; summing m≤ d² coordinates costs at most two. -/
theorem deleted_centered_measurement_energy (hd : 0< d) (hn : n+1≤ d^2)
    (H : FramedCombination) (hH : H∈horizontalSpace) (L : ℕ) :
    let Y := signedCenteredMatrix (d:=d) (m:=n) H L
    (∫v : Fin (n+1) → Fin d → ℝ,∑r,(freshQuadratic Y r v)^2 ∂gaussianSample d (n+1)) ≤
      2*∫w,frobInner (Y w) (Y w) ∂gaussianSample d n := by
  intro Y
  have hY (i j : Fin d) : IsPolyFn (fun w => Y w i j) := ⟨_,fun _ => rfl⟩
  have hYm : Measurable Y := Measurable.of_eval fun i => Measurable.of_eval fun j => (hY i j).continuous.measurable
  have hi (r : Fin (n+1)) : Integrable (fun v => (freshQuadratic Y r v)^2) (gaussianSample d (n+1)) := ((fresh_centered_isPolyFn (d:=d) H L r).pow 2).integrable
  rw [integral_finsetSum _ (fun r _ => hi r)]
  simp_rw [deleted_quadratic_energy Y hYm (fun w => (signed_centered_symm_trace H hH L w).1)
    (fun w => (signed_centered_symm_trace H hH L w).2) _ (hi _)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => frobInner_self_nonneg _)
  have hdim : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hn' : ((n+1:ℕ):ℝ)≤(d:ℝ)^2 := by exact_mod_cast hn
  rw [mul_div_assoc',div_le_iff₀ (sq_pos_of_pos hdim)]
  linarith only [hn']

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `zeroth_energy` -/

section

/-! # Finite energy of the zeroth Gram term after retaining its signed principal source -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling GaussianMehler
  MPInsertion.GaussianIBP HorizontalJoin.ShortTrees Quantitative.polynomialWitness
variable {d m : ℕ}

noncomputable def zerothDifference (H : FramedCombination) (T : ℕ) (v : RowStat d m) : Mat d :=
  rawDeletedLift H T v-(2*(m:ℝ)/(d:ℝ)^2) • signedCreatedField H v T

noncomputable def occupiedExclusiveEval (H : FramedCombination) (T : ℕ) (v : RowStat d m) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial (fun j n => -(-1:ℝ)^j*(min m (j+n+1):ℕ)) H T)

private theorem raw_poly (H : FramedCombination) (T : ℕ) : polyEntries (d:=d) (n:=m) (rawDeletedLift H T) := by
  intro i j
  simp only [rawDeletedLift,CompressedLiftGram.offdiagLift_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply IsPolyFn.sum _
  intro r _
  apply (show IsPolyFn (fun v : RowStat d m => MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H T r)) from ⟨_,fun _ => rfl⟩).mul
  unfold CompressedLiftGram.offdiagFeature
  simp only [CompressedLiftGram.offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.vecMulVec_apply]
  split <;> first | exact IsPolyFn.const _ | exact (IsPolyFn.coord r i).mul (IsPolyFn.coord r j)

theorem difference_poly (H : FramedCombination) (T : ℕ) : polyEntries (d:=d) (n:=m) (zerothDifference H T) := by
  intro i j
  simp only [zerothDifference,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_eq_add_neg,←neg_mul]
  exact (raw_poly H T i j).add ((show IsPolyFn (fun v : RowStat d m => signedCreatedField H v T i j) from ⟨_,fun _ => rfl⟩).smul _)

theorem zeroth_algebra (H : FramedCombination) (hH : H∈horizontalSpace) (T : ℕ) (v : RowStat d m) :
    zerothDifference H T v=(rawDeletedLift H T v-(2/(d:ℝ)^2) • availableExclusiveEval H T v)
      -(2/(d:ℝ)^2) • occupiedExclusiveEval H T v-(4*(m:ℝ)/(d:ℝ)^2) • signedCenteredMatrix H T v := by
  have h := congrArg (evalPolyMatrix (fun rc : Fin m × Fin d => v rc.1 rc.2)) (signed_created_eq_exclusive_add_centered H hH T)
  change signedCreatedField H v T=_ at h
  simp only [map_add,map_smul] at h
  rw [zerothDifference,h,availableExclusiveEval,available_as_weighted,map_sub,map_smul]
  unfold occupiedExclusiveEval signedCenteredMatrix
  module

private theorem norm_sub_three (A B C : Mat d) :
    ‖A-B-C‖^2 ≤ 3*(‖A‖^2+‖B‖^2+‖C‖^2) := by
  have h := (norm_sub_le (A-B) C).trans (add_le_add (norm_sub_le A B) le_rfl)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h',sq_nonneg (‖A‖-‖B‖),sq_nonneg (‖B‖-‖C‖),sq_nonneg (‖C‖-‖A‖)]

theorem zeroth_difference_energy (hd : 0< d) (hm : m≤ d^2) {p : ℝ} (hp : 0< p) (hu : p<1)
    (H : FramedCombination) (hH : H∈horizontalSpace) (T : ℕ) {E Z : ℝ}
    (hE : ∀ n ≤ m,(∫v : RowStat d n,frobInner (compensatedExclusiveMatrix p H T v) (compensatedExclusiveMatrix p H T v) ∂gaussianSample d n)≤ E)
    (hO : (∫v : RowStat d m,frobInner (occupiedExclusiveEval H T v) (occupiedExclusiveEval H T v) ∂gaussianSample d m)≤ E)
    (hZ : (∫v : RowStat d m,frobInner (signedCenteredMatrix H T v) (signedCenteredMatrix H T v) ∂gaussianSample d m)≤ Z) :
    (∫v : RowStat d m,‖zerothDifference H T v‖^2 ∂gaussianSample d m)≤
      3*(Real.sqrt (2^45/(d:ℝ))*E+(2/(d:ℝ)^2)^2*E+(4*(m:ℝ)/(d:ℝ)^2)^2*Z) := by
  let F := fun v : RowStat d m => rawDeletedLift H T v-(2/(d:ℝ)^2) • availableExclusiveEval H T v
  let c := 2/(d:ℝ)^2
  let scale := 4*(m:ℝ)/(d:ℝ)^2
  have pF : polyEntries F := by
    intro i j
    change IsPolyFn (fun v => rawDeletedLift H T v i j-(2/(d:ℝ)^2)*availableExclusiveEval H T v i j)
    simp only [sub_eq_add_neg,←neg_mul]
    exact (raw_poly H T i j).add ((show IsPolyFn (fun v : RowStat d m => availableExclusiveEval H T v i j) from ⟨_,fun _ => rfl⟩).smul _)
  have po : polyEntries (d:=d) (n:=m) (occupiedExclusiveEval H T) := fun _ _ => ⟨_,fun _ => rfl⟩
  have pz : polyEntries (d:=d) (n:=m) (signedCenteredMatrix H T) := fun _ _ => ⟨_,fun _ => rfl⟩
  have iF := integrable_polynomial_matrix_norm_pow F pF 2
  have iO := (poly_frob po po).integrable.const_mul (c^2)
  have iZ := (poly_frob pz pz).integrable.const_mul (scale^2)
  have h (v : RowStat d m) : ‖zerothDifference H T v‖^2≤3*(‖F v‖^2+
      c^2*frobInner (occupiedExclusiveEval H T v) (occupiedExclusiveEval H T v)+scale^2*frobInner (signedCenteredMatrix H T v) (signedCenteredMatrix H T v)) := by
    rw [zeroth_algebra H hH T]
    apply (norm_sub_three _ _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (opNorm_sq_le_frobInner _) (sq_nonneg c)))
      (mul_le_mul_of_nonneg_left (opNorm_sq_le_frobInner _) (sq_nonneg scale))) (by norm_num)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((iF.add iO).add iZ).const_mul 3) (Filter.Eventually.of_forall h)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (f:=fun v => ‖F v‖^2+c^2*frobInner (occupiedExclusiveEval H T v) (occupiedExclusiveEval H T v)) (g:=fun v => scale^2*frobInner (signedCenteredMatrix H T v) (signedCenteredMatrix H T v)) (iF.fun_add iO) iZ,integral_add iF iO,integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (deleted_raw_fluctuation_energy hd hm hp hu H T hE)
    (mul_le_mul_of_nonneg_left hO (sq_nonneg c))) (mul_le_mul_of_nonneg_left hZ (sq_nonneg scale))) (by norm_num)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
