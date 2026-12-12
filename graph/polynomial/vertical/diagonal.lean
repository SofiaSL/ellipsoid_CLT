import graph.offdiag.schur.padded_fixed_center_inverse_probability
import graph.offdiag.schur.tracefree_lift_energy
import graph.offdiag.schur.complete_polynomial_source_transfer
import graph.lifted_inverse_energy_event
import graph.offdiag.schur.source.coordinate
import graph.graph.isotropy
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.physical.feature_moments

/-!
# Diagonal

This module collects the following parts, each in its own section:

- `diagonal_schur`: Residual bounds for a finite polynomial diagonal Schur solve
- `diagonal_trial`: Two steps of the centered diagonal Schur equation
- `diagonal_pinned`: A single pinned fourth moment for both diagonal Schur terms
- `diagonal_column`: A fresh physical column in the polynomial Schur diagonal
-/

/-! ## `diagonal_schur` -/

section

/-! # Residual bounds for a finite polynomial diagonal Schur solve

A trial coordinate vector and a trial sample weight give a simultaneous
approximation to the projected diagonal. The two errors are the actual
coordinate and sample equations. A second Richardson step at the MP center
squares the centered kernel error in the coordinate equation. -/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

private theorem projected_diagonal_qf (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (e : Fin d → ℝ) {b : ℝ} (hb : 0≤ b)
    (he : e ⬝ᵥ e ≤ b^2) : QFBound (projPerp v (Matrix.diagonal e)) b := by
  have hp := frobInner_pythagoras v hM (Matrix.diagonal e)
  have hdiag : frobInner (Matrix.diagonal e) (Matrix.diagonal e) = e ⬝ᵥ e := by
    simp only [frobInner_eq_sum,Matrix.diagonal_apply,ite_mul,mul_ite,zero_mul,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,dotProduct]
  apply QFBound_of_frobInner_self_le (by
    rw [projPerp_apply]; exact (Matrix.isSymm_diagonal _).sub (projS_isSymm ..)) hb
  rw [hdiag] at hp
  linarith only [hp,he,frobInner_self_nonneg (projS v (Matrix.diagonal e))]

private theorem projected_source_qf (v : Fin m → Fin d → ℝ) (M : Mat d)
    (hG : IsUnit (gramMatrix v).det) (hInv : ‖(gramMatrix v)⁻¹‖ ≤ 100)
    {b : ℝ} (hb : 0≤ b) (he : constraintMap v M ⬝ᵥ constraintMap v M ≤ b^2) :
    QFBound (projS v M) (10*b) := by
  let x := constraintMap v M
  let B := (gramMatrix v)⁻¹
  have hpos : 0≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have hcs : (x ⬝ᵥ (B *ᵥ x))^2 ≤ (x ⬝ᵥ x)*((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (B *ᵥ x)
  have hsq := hcs.trans (mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_l2_opNorm B x) hpos)
  have hquad : x ⬝ᵥ (B *ᵥ x) ≤ ‖B‖*(x ⬝ᵥ x) := by
    apply (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hpos)).mp ?_)
    rw [sq_abs]
    nlinarith only [hsq]
  apply QFBound_of_frobInner_self_le (projS_isSymm ..) (by positivity)
  rw [←frobInner_self_projS v hG,projS_apply,frobInner_liftMap_right]
  change x ⬝ᵥ (B *ᵥ x) ≤ _
  exact hquad.trans ((mul_le_mul hInv he hpos (by norm_num)).trans_eq (by ring))

/-- The finite polynomial lift and its literal scalar projected-identity channel. -/
noncomputable def trialResponse (v : Fin m → Fin d → ℝ) (w t : Fin m → ℝ) (q : Fin d → ℝ) : Mat d :=
  Matrix.diagonal q - offdiagLift v t + (sourceScalar v w-sourceScalar v t) • projPerp v (1 : Mat d)

/-- A posteriori residual estimate on the original sample. Both residuals are
polynomials when the source, trial coordinates and weights are polynomial. -/
theorem trialResponse_error (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (w t : Fin m → ℝ) (q : Fin d → ℝ) (hq : ∑ a,q a=0)
    {a b : ℝ} (ha : 0≤ a) (hb : 0≤ b)
    (hc : let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w - q - (traceFreeDiagonalCoordinates v)ᵀ *ᵥ t
          u ⬝ᵥ u ≤ a^2)
    (hs : let x := traceFreeDiagonalCoordinates v *ᵥ q - offdiagGram v *ᵥ t
          x ⬝ᵥ x ≤ b^2) :
    QFBound (projPerp v (diagonalPart (liftMap v w)) - trialResponse v w t q) (a+10*b) := by
  let C := traceFreeDiagonalCoordinates v
  let e := Cᵀ *ᵥ w - q - Cᵀ *ᵥ t
  let X := Matrix.diagonal q - offdiagLift v t
  have hM := gramMatrix_inverse_of_offdiag_window v hγ hγ' hG
  have hkill : projPerp v (liftMap v t) = 0 := by rw [projPerp_apply,projS_liftMap v hM.1,sub_self]
  have ht : Matrix.diagonal (Cᵀ *ᵥ t) = liftMap v t-offdiagLift v t-sourceScalar v t • (1 : Mat d) := by
    have hh := diagonalPart_liftMap_eq_traceFree v t
    rw [traceFreeDiagonalLift_eq_diagonal_transpose] at hh
    change liftMap v t-offdiagLift v t=Matrix.diagonal (Cᵀ *ᵥ t)+sourceScalar v t • (1 : Mat d) at hh
    linear_combination (norm := module) -hh
  have hleft : diagonalPart (liftMap v w) = X+Matrix.diagonal e+liftMap v t+
      (sourceScalar v w-sourceScalar v t) • (1 : Mat d) := by
    rw [diagonalPart_liftMap_eq_traceFree, traceFreeDiagonalLift_eq_diagonal_transpose]
    dsimp only [e,X]
    have hsub (x y : Fin d → ℝ) : Matrix.diagonal (x-y) = Matrix.diagonal x - Matrix.diagonal y :=
      map_sub (Matrix.diagonalLinearMap (Fin d) ℝ ℝ) x y
    rw [hsub,hsub,ht,sub_smul]
    change _ + sourceScalar v w • _ = _
    abel
  have hX : constraintMap v X = C *ᵥ q - offdiagGram v *ᵥ t := by
    rw [show X=Matrix.diagonal q-offdiagLift v t from rfl,map_sub,constraintMap_diagonal_eq_features,
        constraintMap_offdiagLift]
    congr 1
    ext i
    simp only [C,Matrix.mulVec,dotProduct,diagonalFeatureCoordinates,traceFreeDiagonalCoordinates,
      traceFreeDiagonalCoordinate,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hq,mul_zero,sub_zero]
  have hident : projPerp v (diagonalPart (liftMap v w)) - trialResponse v w t q =
      projPerp v (Matrix.diagonal e) - projS v X := by
    rw [hleft, map_add,map_add,map_add,map_smul,hkill,add_zero]
    unfold trialResponse
    change projPerp v X + projPerp v _ + _ - (X+_) = _
    rw [projPerp_apply v X]
    abel
  rw [hident]
  exact (projected_diagonal_qf v hM.1 e ha hc).sub (projected_source_qf v X hM.1 hM.2 hb (hX ▸ hs))

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_trial` -/

section

/-! # Two steps of the centered diagonal Schur equation -/

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne MPInverse
variable {d m : ℕ}

noncomputable def euclidean {n : ℕ} (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

theorem euclidean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0≤ euclidean x := norm_nonneg _

theorem euclidean_sq {n : ℕ} (x : Fin n → ℝ) : euclidean x ^2=x ⬝ᵥ x := by
  rw [euclidean,←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem euclidean_mulVec {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (x : Fin k → ℝ) :
    euclidean (A *ᵥ x) ≤ ‖A‖*euclidean x := by
  apply (sq_le_sq₀ (euclidean_nonneg _) (mul_nonneg (norm_nonneg _) (euclidean_nonneg _))).mp
  rw [mul_pow,euclidean_sq,euclidean_sq]
  exact rectangular_mulVec_energy_le_l2_opNorm _ _

theorem euclidean_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    euclidean (a • x) = |a| * euclidean x := by
  change ‖a • (WithLp.toLp 2 x)‖ = _
  exact norm_smul _ _

theorem euclidean_sub {n : ℕ} (x y : Fin n → ℝ) :
    euclidean (x-y) ≤ euclidean x+euclidean y := norm_sub_le ..

noncomputable def centeredPolynomialKernel (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) :=
  traceFreeDiagonalSchurPolynomialKernel v p - (γ/(1-γ)) • diagonalCoordinateProjector d

noncomputable def trialCoordinates (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :=
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  (1-γ) • u - (1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ u)

noncomputable def trialWeights (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :=
  aeval (offdiagGram v) p *ᵥ (traceFreeDiagonalCoordinates v *ᵥ trialCoordinates v γ p w)

private theorem centered_action (_hd : d≠0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (x : Fin d → ℝ)
    (hx : ∑i,x i=0) :
    traceFreeDiagonalSchurPolynomialKernel v p *ᵥ x =
      centeredPolynomialKernel v γ p *ᵥ x + (γ/(1-γ)) • x := by
  rw [centeredPolynomialKernel, Matrix.sub_mulVec,Matrix.smul_mulVec,
    diagonalCoordinateProjector_mulVec_of_sum_zero x hx,sub_add_cancel]

private theorem sum_centered_action (hd : d≠0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (x : Fin d → ℝ)
    (hx : ∑i,x i=0) : ∑ i,(centeredPolynomialKernel v γ p *ᵥ x) i = 0 := by
  rw [centeredPolynomialKernel,Matrix.sub_mulVec,Matrix.smul_mulVec,
    diagonalCoordinateProjector_mulVec_of_sum_zero x hx]
  simp only [traceFreeDiagonalSchurPolynomialKernel,←Matrix.mulVec_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,←Finset.mul_sum,sum_traceFreeDiagonalCoordinates_transpose_mulVec hd,hx,mul_zero,sub_zero]

private theorem trial_sum (hd : d≠0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :
    ∑ i,trialCoordinates v γ p w i=0 := by
  have h := sum_traceFreeDiagonalCoordinates_transpose_mulVec hd v w
  simp only [trialCoordinates,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
    sum_centered_action hd v γ p _ h,h,mul_zero,sub_zero]

theorem trial_coordinate_equation (hd : d≠0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (hγ : γ≠1)
    (p : ℝ[X]) (w : Fin m → ℝ) :
    let C := traceFreeDiagonalCoordinates v
    let u := Cᵀ *ᵥ w
    let D := centeredPolynomialKernel v γ p
    u-trialCoordinates v γ p w-Cᵀ *ᵥ trialWeights v γ p w =
      (1-γ)^2 • (D *ᵥ (D *ᵥ u)) := by
  intro C u D
  have hu := sum_traceFreeDiagonalCoordinates_transpose_mulVec hd v w
  have hdu := sum_centered_action hd v γ p _ hu
  have hk : Cᵀ *ᵥ trialWeights v γ p w =
      traceFreeDiagonalSchurPolynomialKernel v p *ᵥ trialCoordinates v γ p w := by
    dsimp only [trialWeights,traceFreeDiagonalSchurPolynomialKernel,C]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [hk]
  change u-((1-γ) • u-(1-γ)^2 • (D *ᵥ u)) -
    traceFreeDiagonalSchurPolynomialKernel v p *ᵥ ((1-γ) • u-(1-γ)^2 • (D *ᵥ u)) = _
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,centered_action hd v γ p u hu,
    centered_action hd v γ p (D *ᵥ u) hdu]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  dsimp only [D]
  field_simp [sub_ne_zero.mpr hγ.symm]
  ring

theorem trial_sample_equation (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :
    let y := traceFreeDiagonalCoordinates v *ᵥ trialCoordinates v γ p w
    y-offdiagGram v *ᵥ trialWeights v γ p w = (1-offdiagGram v*aeval (offdiagGram v) p) *ᵥ y := by
  simp only [trialWeights, Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec]

/-- On the true MP window the finite approximation of the whole projected
diagonal has a quadratic dependence on the centered kernel norm. -/
theorem second_order_error (hd : d≠0) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (p : ℝ[X]) (w : Fin m → ℝ) {b η U : ℝ} (hb : ‖centeredPolynomialKernel v γ p‖ ≤ b) (hb1 : b ≤ 1)
    (hη : ‖1-offdiagGram v*aeval (offdiagGram v) p‖ ≤ η)
    (hC : ‖traceFreeDiagonalCoordinates v‖ ≤ 2) (hU : euclidean ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ≤ U) :
    QFBound (projPerp v (diagonalPart (liftMap v w)) -
      trialResponse v w (trialWeights v γ p w) (trialCoordinates v γ p w))
      ((b^2+40*η)*U) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let D := centeredPolynomialKernel v γ p
  let q := trialCoordinates v γ p w
  have hr : 0 ≤ 1-γ := by linarith
  have hr1 : 1-γ ≤ 1 := by linarith
  have hr2 : (1-γ)^2 ≤ 1 := pow_le_one₀ hr hr1
  have hU0 := (euclidean_nonneg _).trans hU
  have hb0 := (norm_nonneg _).trans hb
  have hη0 := (norm_nonneg _).trans hη
  have hz := (euclidean_mulVec D u).trans (mul_le_mul hb hU (euclidean_nonneg _) hb0)
  have hq : euclidean q ≤ 2*U := by
    apply (euclidean_sub ((1-γ) • u) ((1-γ)^2 • (D *ᵥ u))).trans
    rw [euclidean_smul,euclidean_smul,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg _)]
    have h1 := mul_le_mul hr1 hU (euclidean_nonneg _) zero_le_one
    have h2 := mul_le_mul hr2 (hz.trans (mul_le_of_le_one_left hU0 hb1)) (euclidean_nonneg _) zero_le_one
    linarith only [h1,h2]
  have hcoord : euclidean ((1-γ)^2 • (D *ᵥ (D *ᵥ u))) ≤ b^2*U := by
    rw [euclidean_smul,abs_of_nonneg (sq_nonneg _)]
    have hh := (euclidean_mulVec D (D *ᵥ u)).trans (mul_le_mul hb hz (euclidean_nonneg _) hb0)
    simpa only [one_mul,←mul_assoc,←pow_two] using mul_le_mul hr2 hh (euclidean_nonneg _) zero_le_one
  have hsample : euclidean ((1-offdiagGram v*aeval (offdiagGram v) p) *ᵥ (traceFreeDiagonalCoordinates v *ᵥ q)) ≤ 4*η*U := by
    have hh := (euclidean_mulVec (traceFreeDiagonalCoordinates v) q).trans (mul_le_mul hC hq (euclidean_nonneg _) (by norm_num))
    have he := (euclidean_mulVec _ _).trans (mul_le_mul hη hh (euclidean_nonneg _) hη0)
    apply he.trans_eq; ring
  have h := trialResponse_error v hγ hγ' hG w (trialWeights v γ p w) q (trial_sum hd v γ p w)
    (a:=b^2*U) (b:=4*η*U) (by positivity) (by positivity) (by
      dsimp only
      rw [trial_coordinate_equation hd v γ (by linarith)]
      exact (euclidean_sq _).symm.trans_le (pow_le_pow_left₀ (euclidean_nonneg _) hcoord 2)) (by
      dsimp only
      rw [trial_sample_equation v γ p w]
      exact (euclidean_sq _).symm.trans_le (pow_le_pow_left₀ (euclidean_nonneg _) hsample 2))
  exact h.mono (by ring_nf; rfl)

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_pinned` -/

section

/-! # A single pinned fourth moment for both diagonal Schur terms -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne ProperRecursion SourceEnergy.Combination SourceCoordinate.Combination
variable {d m : ℕ}

theorem abs_coord_le_euclidean (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ euclidean u := by
  apply (sq_le_sq₀ (abs_nonneg _) (euclidean_nonneg _)).mp
  rw [sq_abs,euclidean_sq]
  change _ ≤ ∑j,u j*u j
  rw [pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)

theorem diagonal_qf_of_coords (u : Fin d → ℝ) {r : ℝ} (hr : ∀i,|u i|≤ r) :
    QFBound (Matrix.diagonal u) r := by
  refine ⟨Matrix.isSymm_diagonal _,fun x => ?_⟩
  simp only [Matrix.mulVec_diagonal,dotProduct]
  calc
    _ ≤ ∑ i,|x i*(u i*x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,|u i| * (x i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x i*(u i*x i)=u i*(x i)^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (x i))]
    _ ≤ ∑ i,r*(x i)^2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
    _ = _ := by simp only [Finset.mul_sum,pow_two]

/-- Uniform control of the trial diagonal from the *original* coordinate vector.
The second Schur correction needs no separate fourth moment. -/
theorem trial_diagonal_of_fourth (hd : 0< d) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 0≤γ) (hγ' : γ≤1)
    (p : ℝ[X]) (w : Fin m → ℝ) {R : ℝ} (hR : 0≤ R)
    (hD : ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-(1/4:ℝ)))
    (h4 : ∑i,((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) i ^4 ≤ R^4) :
    QFBound (Matrix.diagonal (trialCoordinates v γ p w)) (2*R) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let D := centeredPolynomialKernel v γ p
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hf (i : Fin d) : |u i| ≤ R :=
    le_of_pow_le_pow_left₀ (by norm_num : 4≠0) hR (by
      rw [Even.pow_abs (by decide : Even 4)]
      exact (Finset.single_le_sum (fun j _ => (by positivity : 0≤ u j^4)) (Finset.mem_univ i)).trans h4)
  have hcs : (∑i,u i^2)^2 ≤ (d:ℝ)*∑i,u i^4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => u i^2) (fun _ => (1:ℝ))
    simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←pow_mul,
      show 2*2=4 by decide,mul_comm (∑ i,u i^4)] using h
  have hu : euclidean u ≤ (d:ℝ)^(1/4:ℝ)*R := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4≠0) (by positivity)
    rw [show euclidean u^4=(euclidean u^2)^2 by ring,euclidean_sq,mul_pow,
      ←Real.rpow_ofNat ((d:ℝ)^(1/4:ℝ)),←Real.rpow_mul hd0.le,show (1/4:ℝ)*4=1 by norm_num,Real.rpow_one]
    simpa only [dotProduct,pow_two] using hcs.trans (mul_le_mul_of_nonneg_left h4 hd0.le)
  have he : euclidean (D *ᵥ u) ≤ R := by
    apply (euclidean_mulVec D u).trans ((mul_le_mul hD hu (euclidean_nonneg _) (by positivity)).trans_eq ?_)
    rw [←mul_assoc,←Real.rpow_add hd0,neg_add_cancel,Real.rpow_zero,one_mul]
  have hr : 0≤1-γ := sub_nonneg.mpr hγ'
  have hr1 : 1-γ≤1 := by linarith
  apply diagonal_qf_of_coords
  intro i
  change |(1-γ)*u i-(1-γ)^2*(D *ᵥ u) i|≤_
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg (1-γ))]
  have h₁ := mul_le_mul hr1 (hf i) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (pow_le_one₀ hr hr1 (n:=2)) ((abs_coord_le_euclidean _ i).trans he) (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂]

/-- Markov's inequality on the sum of the actual degree-four pinned moments.
No independence of the source and the Gaussian sample is assumed. -/
theorem trial_diagonal_failure_le_pinned_fourth (hd : 0< d) (H : FramedCombination) {γ : ℝ}
    (hγ : 0≤γ) (hγ' : γ≤1) (p : ℝ[X]) {R : ℝ} (hR : 0< R) :
    gaussianSample d m {v |
      ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-(1/4:ℝ)) ∧
      ¬QFBound (Matrix.diagonal (trialCoordinates v γ p
        (aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)))) (2*R)} ≤
      ENNReal.ofReal ((∑i : Fin d,∫v : Fin m → Fin d → ℝ, (combinationVector H p v i)^4 ∂gaussianSample d m)/R^4) := by
  let μ := gaussianSample d m
  let E := fun v : Fin m → Fin d → ℝ => ∑i,(combinationVector H p v i)^4
  have hI (i : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ => (combinationVector H p v i)^4) μ :=
    ((combinationCoordinate_isPolyFn H p (by omega) i).pow 4).integrable
  have hE : Integrable E μ := integrable_finsetSum _ (fun i _ => hI i)
  apply (measure_mono (t := {v | R^4 < E v}) ?_).trans
  · have hh := (hE.div_const (R^4)).measure_le_integral
      (Filter.Eventually.of_forall fun v => div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
      (s := {v | R^4 < E v}) (fun _ h => (le_div_iff₀ (pow_pos hR 4)).mpr (by simpa only [one_mul] using h.le))
    simpa only [E,integral_div,integral_finsetSum _ (fun i _ => hI i)] using hh
  · rintro v ⟨hD,h⟩
    by_contra hn
    apply h
    apply trial_diagonal_of_fourth hd _ hγ hγ' _ _ hR.le hD
    exact le_of_not_gt hn

/-- Permuting the physical coordinates reindexes the original Schur source vector. -/
theorem combinationVector_coordinate_permutation (H : FramedCombination) (p : ℝ[X])
    (e : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    combinationVector H p (fun r j => v r (e j)) i=combinationVector H p v (e i) := by
  let V := fun r j => v r (e j)
  have hh (i j : Fin d) : evaluateFramed V H i j=evaluateFramed v H (e i) (e j) := by
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro τ _
    rw [BipartiteShape.matrix_coordinate_permutation]
  have hg : offdiagGram V=offdiagGram v := by
    ext r s
    simp only [offdiagGram_apply]
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp only [V,e.injective.eq_iff]
  have hc : constraintMap V (evaluateFramed V H)=constraintMap v (evaluateFramed v H) := by
    ext r
    simp only [constraintMap_apply,Matrix.mulVec,dotProduct,hh]
    apply Fintype.sum_equiv e
    intro i
    apply congrArg (v r (e i)*·)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hC (r : Fin m) (a : Fin d) : traceFreeDiagonalCoordinates V r a=traceFreeDiagonalCoordinates v r (e a) := by
    change (v r (e a))^2-(∑j,v r (e j)*v r (e j))/(d:ℝ)=(v r (e a))^2-(∑j,v r j*v r j)/(d:ℝ)
    rw [show (∑j,v r (e j)*v r (e j))=∑j,v r j*v r j from Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [combinationVector,NonrootSourceSurrogate.sourceCoordinates_apply]
  change ((traceFreeDiagonalCoordinates V)ᵀ *ᵥ (aeval (offdiagGram V) p *ᵥ constraintMap V (evaluateFramed V H))) i=_
  rw [hg,hc]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,hC]

/-- Every pinned moment of the actual source is the same at every coordinate. -/
theorem integral_combinationCoordinate_pow_eq (H : FramedCombination) (p : ℝ[X]) (k : ℕ) (i j : Fin d) :
    (∫v : Fin m → Fin d → ℝ,(combinationVector H p v i)^k ∂gaussianSample d m) =
      ∫v : Fin m → Fin d → ℝ,(combinationVector H p v j)^k ∂gaussianSample d m := by
  let e := Equiv.swap i j
  have hp := measurePreserving_permuteSample d m e
  have hi := ((combinationCoordinate_isPolyFn H p (Fin.pos i).ne' i).pow k).integrable (m:=m)
  have hmap := integral_map (μ:=gaussianSample d m) hp.measurable.aemeasurable
    (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  simpa only [combinationVector_coordinate_permutation,e,Equiv.swap_apply_left] using hmap

/-- The centering at each coordinate is exact, even for a source depending on the same sample. -/
theorem integral_combinationCoordinate_zero (H : FramedCombination) (p : ℝ[X]) (i : Fin d) :
    ∫v : Fin m → Fin d → ℝ,combinationVector H p v i ∂gaussianSample d m = 0 := by
  let μ := gaussianSample d m
  have hsum (v : Fin m → Fin d → ℝ) : ∑j,combinationVector H p v j=0 :=
    sum_traceFreeDiagonalCoordinates_transpose_mulVec (Fin.pos i).ne' v _
  have hs : (∑j,∫v : Fin m → Fin d → ℝ,combinationVector H p v j ∂μ)=0 := by
    rw [←integral_finsetSum _ (fun j _ => (combinationCoordinate_isPolyFn H p (Fin.pos i).ne' j).integrable)]
    simp only [hsum,integral_zero]
  have he (j : Fin d) : (∫v : Fin m → Fin d → ℝ,combinationVector H p v j ∂μ)=
      ∫v : Fin m → Fin d → ℝ,combinationVector H p v i ∂μ := by
    simpa only [pow_one] using integral_combinationCoordinate_pow_eq (m:=m) H p 1 j i
  rw [Finset.sum_congr rfl (fun j _ => he j),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (Fin.pos i).ne')

/-- The two diagonal terms in the finite Schur response are controlled by a single
coordinate at fourth order. The original source and the inverse cutoff are held fixed. -/
theorem trial_diagonal_failure_le_single_coordinate (H : FramedCombination) {γ : ℝ}
    (hγ : 0≤γ) (hγ' : γ≤1) (p : ℝ[X]) (i : Fin d) {R : ℝ} (hR : 0< R) :
    gaussianSample d m {v |
      ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-(1/4:ℝ)) ∧
      ¬QFBound (Matrix.diagonal (trialCoordinates v γ p
        (aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)))) (2*R)} ≤
      ENNReal.ofReal ((d:ℝ)*(∫v : Fin m → Fin d → ℝ,(combinationVector H p v i)^4 ∂gaussianSample d m)/R^4) := by
  apply (trial_diagonal_failure_le_pinned_fourth (Fin.pos i) H hγ hγ' p hR).trans_eq
  rw [Finset.sum_congr rfl (fun j _ => integral_combinationCoordinate_pow_eq (m:=m) H p 4 j i)]
  simp

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end

/-! ## `diagonal_column` -/

section

/-! # A fresh physical column in the polynomial Schur diagonal -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open PhysicalColumnLeverage GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

/-- A centered diagonal quadratic form applied to one physical column. -/
noncomputable def columnPin (d : ℕ) (w x : Fin m → ℝ) : ℝ :=
  centeredQuadraticVariance (d:ℝ≥0)⁻¹ (diagonal w) x

theorem columnPin_eq (w x : Fin m → ℝ) :
    columnPin d w x = ∑ r, ((x r)^2-(d:ℝ)⁻¹)*w r := by
  simp only [columnPin,centeredQuadraticVariance,Matrix.mulVec_diagonal,
    Matrix.trace_diagonal,dotProduct,NNReal.coe_inv,NNReal.coe_natCast,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun r _ => by ring)

private theorem diagonal_energy (w : Fin m → ℝ) : frobInner (diagonal w) (diagonal w)=w ⬝ᵥ w := by
  simp [frobInner_eq_sum,Matrix.diagonal_apply,dotProduct]

theorem columnPin_tail (w : Fin m → ℝ) {U R : ℝ} (hw : w ⬝ᵥ w ≤ U^2) (hR : 0< R) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹ {x | R < |columnPin d w x|} ≤
      ENNReal.ofReal (16^8*((d:ℝ)⁻¹)^8*U^8/R^8) := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hi := integrable_centeredQuadraticVariance_pow (d:ℝ≥0)⁻¹ (diagonal w) 8
  have hm := integral_abs_centeredQuadraticVariance_even_le (d:ℝ≥0)⁻¹ (diagonal w) (Matrix.isSymm_diagonal _) 4
  simp only [Nat.reduceMul,Nat.cast_ofNat,NNReal.coe_inv,NNReal.coe_natCast,diagonal_energy,
    show (4*(4:ℝ))=16 by norm_num] at hm
  have he : ∀ x, |columnPin d w x|^8=(columnPin d w x)^8 := fun _ => (even_two.mul_right 4).pow_abs _
  change (∫x,|columnPin d w x|^8 ∂μ)≤_ at hm
  simp_rw [he] at hm
  have hpow : (w ⬝ᵥ w)^4 ≤ U^8 := (pow_le_pow_left₀ (by rw [←euclidean_sq];positivity) hw 4).trans_eq (by ring)
  apply ((hi.div_const (R^8)).measure_le_integral (.of_forall fun _ => by positivity) (fun x hx => ?_)).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity))
  · apply (one_le_div (pow_pos hR _)).mpr
    change _ ≤ (columnPin d w x)^8
    rw [←he]
    exact pow_le_pow_left₀ hR.le (le_of_lt hx) _

/-- Cap the energy after deleting the tested physical column. The weight map may
use all coordinates of its input and may itself depend on the Gaussian sample. -/
noncomputable def erasedColumnWeight (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (U : ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Fin m → ℝ :=
  let y := W (erasePhysicalPair v i i)
  if y ⬝ᵥ y ≤ U^2 then y else 0

theorem erasedWeight_energy (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (U : ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    erasedColumnWeight W U v i ⬝ᵥ erasedColumnWeight W U v i ≤ U^2 := by
  dsimp only [erasedColumnWeight]
  split_ifs with h
  · exact h
  · simpa using sq_nonneg U

theorem erasedWeight_measurable (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    (U : ℝ) (i : Fin d) : Measurable (fun v => erasedColumnWeight W U v i) := by
  have h0 : Measurable (fun v : Fin m → Fin d → ℝ => erasePhysicalPair v i i) := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro j
    by_cases hj : j=i <;> simp [erasePhysicalPair,hj]
    fun_prop
  have h := hW.comp h0
  have h' : Measurable fun v => W (erasePhysicalPair v i i) ⬝ᵥ W (erasePhysicalPair v i i) := by
    unfold dotProduct;fun_prop (disch := assumption)
  exact Measurable.ite (measurableSet_le h' measurable_const) h measurable_const

noncomputable def erasedPin (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (U : ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ := columnPin d (erasedColumnWeight W U v i) (fun r => v r i)

theorem erasedPin_tail (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    {U R : ℝ} (hR : 0< R) (i : Fin d) :
    gaussianSample d m {v | R < |erasedPin W U v i|} ≤
      ENNReal.ofReal (16^8*((d:ℝ)⁻¹)^8*U^8/R^8) := by
  have hs := erasedWeight_measurable W hW U i
  have hB : MeasurableSet {v | R < |erasedPin W U v i|} := by
    simp only [erasedPin,columnPin_eq]
    apply measurableSet_lt measurable_const
    fun_prop (disch := assumption)
  apply gaussianSample_probability_le_of_columnPair_fiber hB i i (by positivity)
  intro z
  let v := (sampleColumnTranspose d m).symm z
  let y := erasedColumnWeight W U v i
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hy := columnPin_tail (d:=d) y (erasedWeight_energy W U v i) hR
  have he (x t : Fin m → ℝ) : erasedPin W U (refreshPhysicalPair v i i x t) i=columnPin d y t := by
    simp only [erasedPin,erasedColumnWeight,erasePhysicalPair_refresh,refreshPhysicalPair,Function.update_self,y]
  change (μ.prod μ) {z | R < |erasedPin W U (refreshPhysicalPair v i i z.1 z.2) i|}≤_
  simp_rw [he]
  have hmeas : MeasurableSet {x | R < |columnPin d y x|} := by simp only [columnPin_eq];apply measurableSet_lt measurable_const;fun_prop
  exact (measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage hmeas.nullMeasurableSet |>.le.trans hy

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end
