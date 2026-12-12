import graph.vertical.used.boundary
import graph.vertical.initial.derivative.divergence
import graph.polynomial.vertical.column_quadratic_score

/-!
# Column source fluctuation

This module collects the following parts, each in its own section:

- `occupied_pin`: Physical column pins of row fields with four occupied Hermite indices
- `column_source_fluctuation`: Conditional pin fluctuation of the measured graph source
-/

/-! ## `occupied_pin` -/

section

/-! # Physical column pins of row fields with four occupied Hermite indices -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP FreshBoundaryUsedRows
variable {d m : ℕ}

noncomputable abbrev occupiedPinSquareEnergy (P : SamplePoly d m) := expectation d m (P^2)

/-- A sum of row eigenvectors of positive row degree is a Gaussian divergence.
The global chaos degree bounds its energy with no sample-count factor. -/
theorem sum_occupied_row_energy (hd : 0< d) (N : ℕ) (P : Fin m → SamplePoly d m)
    (hP : ∀r,P r∈chaosSubmodule d N) (k : ℝ) (hk : 1≤ k)
    (hrow : ∀r,rowNumberOperator r (P r)=k • P r) :
    occupiedPinSquareEnergy (∑r,P r) ≤ 8*(N+1:ℝ)*∑r,occupiedPinSquareEnergy (P r) := by
  let F := fun (ri : Fin m×Fin d) (_ : PUnit.{1})=>MvPolynomial.pderiv ri (P ri.1)
  have hF (ri : Fin m×Fin d) (u : PUnit.{1}) : F ri u∈chaosSubmodule d (N-1) :=
    pderiv_mem_chaosSubmodule d N _ (hP ri.1) ri
  have hdiv (u : PUnit.{1}) : divergencePolynomial d F u=k • ∑r,P r := by
    simp only [divergencePolynomial,F,Fintype.sum_prod_type]
    change ∑r,rowNumberOperator r (P r)=_
    simp only [hrow,Finset.smul_sum]
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hgrad (r : Fin m) : ∑i,occupiedPinSquareEnergy (MvPolynomial.pderiv (r,i) (P r))=(d:ℝ)*k*occupiedPinSquareEnergy (P r) := by
    have hh := row_gradient_energy r (P r) k (hrow r)
    dsimp only [occupiedPinSquareEnergy]
    field_simp at hh
    linarith only [hh]
  have hh := divergence_chaos_moment_le (N-1) F hF 1
  simp only [Nat.cast_one,mul_one,pow_one,divergenceEnergyPolynomial,hdiv,Fintype.sum_unique,
    fieldEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,F,map_sum] at hh
  change occupiedPinSquareEnergy (k • ∑r,P r) ≤ _ at hh
  have he (a : ℝ) (Q : SamplePoly d m) : occupiedPinSquareEnergy (a • Q)=a^2*occupiedPinSquareEnergy Q := by
    simp only [occupiedPinSquareEnergy,_root_.smul_pow,map_smul,smul_eq_mul]
  rw [he] at hh
  change _ ≤ _*(∑r,∑i,occupiedPinSquareEnergy (MvPolynomial.pderiv (r,i) (P r))) at hh
  simp_rw [hgrad] at hh
  rw [←Finset.mul_sum] at hh
  have hE : 0≤∑r,occupiedPinSquareEnergy (P r) := Finset.sum_nonneg fun _ _=>expectation_square_nonneg _
  have hN : (((N-1:ℕ):ℝ)+1)≤ N+1 := by exact_mod_cast (show N-1+1≤ N+1 by omega)
  have hk0 : 0< k := zero_lt_one.trans_le hk
  have H : k^2*occupiedPinSquareEnergy (∑r,P r) ≤ k*(8*(N+1:ℝ)*∑r,occupiedPinSquareEnergy (P r)) := hh.trans (by
    calc _ ≤ (8*(N+1:ℝ)/d)*(d*k*∑r,occupiedPinSquareEnergy (P r)) := by gcongr
         _ = _ := by field_simp)
  apply (le_of_mul_le_mul_left (a:=k) (by
    calc k*occupiedPinSquareEnergy (∑r,P r) ≤ k^2*occupiedPinSquareEnergy (∑r,P r) :=
           mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hk0.le (sub_nonneg.mpr hk)]) (expectation_square_nonneg _)
         _ ≤ _ := H) hk0)

private theorem derivative_sq_energy (hd : 0< d) (r : Fin m) (i : Fin d) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) :
    occupiedPinSquareEnergy (MvPolynomial.pderiv (r,i) P)≤(d:ℝ)*k*occupiedPinSquareEnergy P := by
  have H := row_gradient_energy r P k hP
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  field_simp at H
  apply (Finset.single_le_sum (f:=fun a=>occupiedPinSquareEnergy (MvPolynomial.pderiv (r,a) P))
    (fun _ _=>expectation_square_nonneg _) (Finset.mem_univ i)).trans_eq
  dsimp only [occupiedPinSquareEnergy]
  linarith only [H]

private theorem creation_sq_energy (hd : 0< d) (r : Fin m) (i : Fin d) (P : SamplePoly d m) (k : ℝ)
    (hP : rowNumberOperator r P=k • P) :
    occupiedPinSquareEnergy (gaussianCreation (r,i) P)≤((k+1)/d)*occupiedPinSquareEnergy P := by
  let x := (r,i)
  have hder : MvPolynomial.pderiv x (gaussianCreation x P)=P+gaussianCreation x (MvPolynomial.pderiv x P) := by
    simp only [gaussianCreation,map_sub,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_self,one_mul,Derivation.map_smul]
    abel
  have h := expectation_creation_mul x P (gaussianCreation x P)
  rw [hder,mul_add,map_add,mul_comm P (gaussianCreation x _),expectation_creation_mul x (MvPolynomial.pderiv x P) P] at h
  have HD := derivative_sq_energy hd r i P k hP
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  dsimp only [occupiedPinSquareEnergy] at HD ⊢
  simp_rw [←pow_two] at h
  rw [h]
  calc _ ≤ (d:ℝ)⁻¹*(expectation d m (P^2)+(d:ℝ)⁻¹*((d:ℝ)*k*expectation d m (P^2))) := by gcongr
       _ = _ := by field_simp;ring

private theorem energy_three (P Q R : SamplePoly d m) :
    occupiedPinSquareEnergy (P+Q+R) ≤ 4*(occupiedPinSquareEnergy P+occupiedPinSquareEnergy Q+occupiedPinSquareEnergy R) := by
  have h := expectation_nonneg (d:=d) (m:=m) ((4:ℝ) • (P^2+Q^2+R^2)-(P+Q+R)^2) (fun v=>by
    let e := MvPolynomial.eval (fun rc : Fin m×Fin d=>v rc.1 rc.2)
    change 0≤ e ((4:ℝ) • (P^2+Q^2+R^2)-(P+Q+R)^2)
    dsimp only [e]
    simp only [map_sub,MvPolynomial.smul_eval,map_add,map_pow]
    nlinarith only [sq_nonneg (e P-e Q),sq_nonneg (e Q-e R),sq_nonneg (e P-e R),
      sq_nonneg (e P),sq_nonneg (e Q),sq_nonneg (e R)])
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at h
  dsimp only [occupiedPinSquareEnergy]
  linarith

theorem occupied_pin_column_energy (hd : 0< d) (N : ℕ) (P : Fin m → SamplePoly d m)
    (hP : ∀r,P r∈chaosSubmodule d N) (hrow : ∀r,rowNumberOperator r (P r)=(4:ℝ) • P r) (i : Fin d) :
    occupiedPinSquareEnergy (∑r,boundaryH2Polynomial r i*P r) ≤
      (4096*(N+3:ℝ)/(d:ℝ)^2)*∑r,occupiedPinSquareEnergy (P r) := by
  let ν := (d:ℝ)⁻¹
  let A := fun r : Fin m=>gaussianCreation (r,i) (gaussianCreation (r,i) (P r))
  let B := fun r : Fin m=>gaussianCreation (r,i) (MvPolynomial.pderiv (r,i) (P r))
  let C := fun r : Fin m=>MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) (P r))
  have ha (r : Fin m) : rowNumberOperator r (gaussianCreation (r,i) (P r))=(5:ℝ) • gaussianCreation (r,i) (P r) := by
    simpa only [show (4:ℝ)+1=5 by norm_num] using rowNumber_creation_eigenvector r i (P r) 4 (hrow r)
  have hb (r : Fin m) : rowNumberOperator r (MvPolynomial.pderiv (r,i) (P r))=(3:ℝ) • MvPolynomial.pderiv (r,i) (P r) := by
    simpa only [show (4:ℝ)-1=3 by norm_num] using rowNumber_pderiv_eigenvector r (P r) 4 (hrow r) i
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hae (r) : occupiedPinSquareEnergy (A r)≤30*ν^2*occupiedPinSquareEnergy (P r) := by
    apply (creation_sq_energy hd r i _ 5 (ha r)).trans
    apply (mul_le_mul_of_nonneg_left (creation_sq_energy hd r i _ 4 (hrow r)) (by positivity)).trans_eq
    dsimp only [ν];ring
  have hbe (r) : occupiedPinSquareEnergy (B r)≤16*occupiedPinSquareEnergy (P r) := by
    apply (creation_sq_energy hd r i _ 3 (hb r)).trans
    apply (mul_le_mul_of_nonneg_left (derivative_sq_energy hd r i _ 4 (hrow r)) (by positivity)).trans_eq
    field_simp;ring
  have hce (r) : occupiedPinSquareEnergy (C r)≤12*(d:ℝ)^2*occupiedPinSquareEnergy (P r) := by
    apply (derivative_sq_energy hd r i _ 3 (hb r)).trans
    apply (mul_le_mul_of_nonneg_left (derivative_sq_energy hd r i _ 4 (hrow r)) (by positivity)).trans_eq
    ring
  have hA := sum_occupied_row_energy hd (N+2) A (fun r=>creation_mem_chaosSubmodule d (N+1) _
      (creation_mem_chaosSubmodule d N _ (hP r) _) _) 6 (by norm_num)
    (fun r=>by simpa only [show (5:ℝ)+1=6 by norm_num] using rowNumber_creation_eigenvector r i _ 5 (ha r))
  have hB := sum_occupied_row_energy hd (N-1+1) B (fun r=>creation_mem_chaosSubmodule d (N-1) _
      (pderiv_mem_chaosSubmodule d N _ (hP r) _) _) 4 (by norm_num)
    (fun r=>by simpa only [show (3:ℝ)+1=4 by norm_num] using rowNumber_creation_eigenvector r i _ 3 (hb r))
  have hC := sum_occupied_row_energy hd (N-1-1) C (fun r=>pderiv_mem_chaosSubmodule d (N-1) _
      (pderiv_mem_chaosSubmodule d N _ (hP r) _) _) 2 (by norm_num)
    (fun r=>by simpa only [show (3:ℝ)-1=2 by norm_num] using rowNumber_pderiv_eigenvector r _ 3 (hb r) i)
  let E := ∑r,occupiedPinSquareEnergy (P r)
  have hu {L : ℕ} (hL : L≤ N+2) (X : Fin m→ SamplePoly d m) (Z : ℝ) (hZ : 0≤ Z)
      (hX : occupiedPinSquareEnergy (∑r,X r) ≤ 8*(L+1:ℝ)*∑r,occupiedPinSquareEnergy (X r)) (hx : ∀r,occupiedPinSquareEnergy (X r)≤ Z*occupiedPinSquareEnergy (P r)) :
      occupiedPinSquareEnergy (∑r,X r)≤8*(N+3:ℝ)*(Z*E) := by
    apply hX.trans
    rw [show Z*E=∑r,Z*occupiedPinSquareEnergy (P r) from Finset.mul_sum ..]
    apply mul_le_mul _ (Finset.sum_le_sum fun r _=>hx r) (Finset.sum_nonneg fun _ _=>expectation_square_nonneg _) (by positivity)
    have hh : (L:ℝ)≤ N+2 := by exact_mod_cast hL
    linarith only [hh]
  have HA := hu (L:=N+2) (by omega) A _ (by dsimp only [ν];positivity) hA hae
  have HB := hu (L:=N-1+1) (by omega) B _ (by norm_num) hB hbe
  have HC := hu (L:=N-1-1) (by omega) C _ (by positivity) hC hce
  have he (a : ℝ) (Q : SamplePoly d m) : occupiedPinSquareEnergy (a • Q)=a^2*occupiedPinSquareEnergy Q := by
    simp only [occupiedPinSquareEnergy,_root_.smul_pow,map_smul,smul_eq_mul]
  simp only [boundaryH2_mul_normal,Finset.sum_add_distrib,←Finset.smul_sum]
  apply (energy_three _ _ _).trans
  rw [he,he]
  change 4*(occupiedPinSquareEnergy (∑r,A r)+(2*ν)^2*occupiedPinSquareEnergy (∑r,B r)+(ν^2)^2*occupiedPinSquareEnergy (∑r,C r))≤_
  calc _ ≤ 4*(8*(N+3:ℝ)*(30*ν^2*E)+(2*ν)^2*(8*(N+3:ℝ)*(16*E))+
      (ν^2)^2*(8*(N+3:ℝ)*(12*(d:ℝ)^2*E))) := by gcongr
       _ = (3392*(N+3:ℝ)/(d:ℝ)^2)*E := by dsimp only [ν];field_simp;ring
       _ ≤ _ := by
         have hE : 0≤ E := Finset.sum_nonneg fun _ _=>expectation_square_nonneg _
         gcongr;norm_num

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `column_source_fluctuation` -/

section

/-! # Conditional pin fluctuation of the measured graph source -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianQuadratic GaussianProductQuadratic GaussianLinearHilbertMoment
variable {m d : ℕ}

theorem response_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    ∃K : Fin m → Mat m, (∀r,(K r).IsSymm) ∧ ∀r x,
      (A *ᵥ (restoredMeasurement H Z i x-restoredMeasurement H Z i 0)) r=x ⬝ᵥ (K r *ᵥ x) := by
  obtain ⟨B,hB⟩ := restored_measurement_quadratic H hH Z i
  let M := fun r => ∑s,A r s • B s
  let K := fun r => (1/2:ℝ) • (M r+(M r)ᵀ)
  refine ⟨K,fun r => ?_,fun r x => ?_⟩
  · change ((1/2:ℝ) • (M r+(M r)ᵀ))ᵀ=_
    simp [K,add_comm]
  · simp only [K,smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,dotProduct_transpose_mulVec,smul_eq_mul]
    rw [show (1/2:ℝ)*(x ⬝ᵥ (M r *ᵥ x)+x ⬝ᵥ (M r *ᵥ x))=x ⬝ᵥ (M r *ᵥ x) by ring]
    simp only [M,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    change (∑s,A r s*(restoredMeasurement H Z i x s-restoredMeasurement H Z i 0 s))=_
    exact Finset.sum_congr rfl (fun s _ => congrArg (A r s*·) (hB s x))

theorem square_score_constant (d : ℕ) (c : Fin m → ℝ) :
    (∫x,(centeredColumnSquare d x ⬝ᵥ c)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      =2*(d:ℝ)⁻¹^2*∑r,c r^2 := by
  let ν := (d:ℝ≥0)⁻¹
  have he (x : Fin m → ℝ) : centeredColumnSquare d x ⬝ᵥ c=centeredQuadraticVariance ν (diagonal c) x := by
    simp only [centeredColumnSquare,dotProduct,sub_mul,Finset.sum_sub_distrib,centeredQuadraticVariance,
      mulVec_diagonal,trace_diagonal,ν,NNReal.coe_inv,NNReal.coe_natCast,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [he]
  rw [PhysicalReceiverMoments.integral_centeredQuadraticVariance_sq ν _ (isSymm_diagonal _),frobInner_eq_sum]
  simp [diagonal_apply,ν,sq]

private theorem score_integrable (d : ℕ) (K : Fin m → Mat m) (c : ℝ) :
    let ν := (d:ℝ≥0)⁻¹
    Integrable (fun x => (centeredColumnSquare d x ⬝ᵥ (fun r => centeredQuadraticVariance ν (K r) x)-c)^2)
      (iidGaussian (Fin m) ν) := by
  intro ν
  let P : MvPolynomial (Fin m) ℝ :=
    ∑r,(MvPolynomial.X r^2-MvPolynomial.C ((d:ℝ)⁻¹))*
      (centeredQuadraticPolynomial (K r)+MvPolynomial.C ((1-(ν:ℝ))*(K r).trace))
  apply (integrable_iid_polynomial_eval ν ((P-MvPolynomial.C c)^2)).congr
  apply Filter.Eventually.of_forall
  intro x
  simp only [P,map_pow,map_sub,map_sum,map_mul,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,
    eval_centeredQuadraticPolynomial,centeredQuadratic,centeredColumnSquare,dotProduct,centeredQuadraticVariance]
  congr 2
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem quadratic_raw_energy (d : ℕ) (K : Fin m → Mat m) :
    let ν := (d:ℝ≥0)⁻¹
    let μ := iidGaussian (Fin m) ν
    let q := fun x r => centeredQuadraticVariance ν (K r) x
    let c := fun r => (ν:ℝ)*(K r).trace
    (∫x,∑r,(x ⬝ᵥ (K r *ᵥ x))^2 ∂μ)=(∫x,∑r,q x r^2 ∂μ)+∑r,c r^2 := by
  intro ν μ q c
  have h1 (r : Fin m) : Integrable (fun x => q x r) μ := by
    simpa only [pow_one] using integrable_centeredQuadraticVariance_pow ν (K r) 1
  have h2 (r : Fin m) : Integrable (fun x => q x r^2) μ := integrable_centeredQuadraticVariance_pow ν (K r) 2
  have e (r : Fin m) (x : Fin m → ℝ) : (x ⬝ᵥ (K r *ᵥ x))^2=q x r^2+(2*c r)*q x r+c r^2 := by
    dsimp only [q,c,centeredQuadraticVariance];ring
  simp_rw [e]
  have hi (r : Fin m) : Integrable (fun x => q x r^2+(2*c r)*q x r+c r^2) μ :=
    ((h2 r).add ((h1 r).const_mul (2*c r))).add (integrable_const (c r^2))
  rw [integral_finsetSum _ (fun r _ => hi r),
    integral_finsetSum _ (fun r _ => h2 r),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_add (f:=fun x => q x r^2+(2*c r)*q x r) (g:=fun _ => c r^2) ((h2 r).fun_add ((h1 r).const_mul (2*c r))) (integrable_const (c r^2)),
    integral_add (h2 r) ((h1 r).const_mul (2*c r)),integral_const_mul,integral_const,probReal_univ,one_smul]
  simp only [q,μ,ν,centered_quadratic_mean_zero,mul_zero,add_zero]

/-- Conditional on the other physical columns, the variance of the actual
restored-source pin costs at most 4096/d² times its measured response energy.
Any deleted-environment linear response is permitted, including its inverse Gram.
The scalar subtracted on the left is its exact conditional mean. -/
theorem deleted_inverse_source_pin_fluctuation (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    let b := restoredMeasurement H Z i
    let u := fun x => A *ᵥ (b x-b 0)
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let k := (2*(d:ℝ)⁻¹^2)*∑r,u (Pi.single r 1) r
    (∫x,(centeredColumnSquare d x ⬝ᵥ u x-k)^2 ∂μ) ≤
      4096*(d:ℝ)⁻¹^2*(∫x,∑r,(u x r)^2 ∂μ) := by
  intro b u μ k
  obtain ⟨K,hK,hu⟩ := response_quadratic H hH Z i A
  change ∀r x,u x r=x ⬝ᵥ (K r *ᵥ x) at hu
  let ν := (d:ℝ≥0)⁻¹
  let q := fun x r => centeredQuadraticVariance ν (K r) x
  let c := fun r => (ν:ℝ)*(K r).trace
  have he (x : Fin m → ℝ) : u x=q x+c := by
    ext r;rw [hu];simp [q,c,centeredQuadraticVariance]
  have hk : k=(2*(d:ℝ)⁻¹^2)*∑r,K r r r := by
    simp [k,hu,single_dotProduct]
  let t := fun x => centeredColumnSquare d x ⬝ᵥ q x-k
  let s := fun x => centeredColumnSquare d x ⬝ᵥ c
  have ht : Integrable (fun x => t x^2) μ := score_integrable d K k
  have hs : Integrable (fun x => s x^2) μ := by
    let P : MvPolynomial (Fin m) ℝ := ∑r,(MvPolynomial.X r^2-MvPolynomial.C ((d:ℝ)⁻¹))*MvPolynomial.C (c r)
    apply (integrable_iid_polynomial_eval ν (P^2)).congr
    apply Filter.Eventually.of_forall
    intro x
    change MvPolynomial.eval x (P^2)=_
    simp only [P,map_pow,map_sum,map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,s,dotProduct,centeredColumnSquare]
  have hb (x : Fin m → ℝ) : (centeredColumnSquare d x ⬝ᵥ u x-k)^2≤2*(t x^2+s x^2) := by
    rw [he,dotProduct_add]
    dsimp only [s,t]
    nlinarith only [sq_nonneg (centeredColumnSquare d x ⬝ᵥ q x-k-centeredColumnSquare d x ⬝ᵥ c)]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((ht.add hs).const_mul 2)
    (Filter.Eventually.of_forall hb)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add ht hs]
  have hq := quadratic_vector_score_fluctuation (d:=d) K hK
  change (∫x,(centeredColumnSquare d x ⬝ᵥ q x-(2*(d:ℝ)⁻¹^2)*∑r,K r r r)^2 ∂μ)≤_ at hq
  rw [←hk] at hq
  have hc := square_score_constant d c
  change (∫x,s x^2 ∂μ)=_ at hc
  rw [hc]
  simp_rw [hu]
  rw [quadratic_raw_energy d K]
  change (∫x,t x^2 ∂μ)≤2048*(d:ℝ)⁻¹^2*(∫x,∑r,q x r^2 ∂μ) at hq
  change 2*((∫x,t x^2 ∂μ)+2*(d:ℝ)⁻¹^2*∑r,c r^2)≤4096*(d:ℝ)⁻¹^2*((∫x,∑r,q x r^2 ∂μ)+∑r,c r^2)
  have hn : 0≤(d:ℝ)⁻¹^2*∑r,c r^2 := by positivity
  linarith only [hq,hn]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
