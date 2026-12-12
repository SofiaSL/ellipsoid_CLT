import graph.offdiag.inverse_projection_energy
import graph.trace.free
import graph.mp.long_cap_label_room

/-!
# Diagonal

This module collects the following parts, each in its own section:

- `diagonal_reduction`: Actual centered diagonal channel and inverse approximation
- `diagonal_eventual`: A negligible actual projected-diagonal inverse approximation error
-/

/-! ## `diagonal_reduction` -/

section

/-! # Actual centered diagonal channel and inverse approximation

The projected inverse diagonal has a genuine centered second-Hermite part
and a scalar multiple of the projected identity.  The scalar channel is
retained.  The comparison below spends a coarse sample-energy factor only
on an inverse approximation error; it does not estimate the main channel.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse VerticalInverse CenteredGramLift

variable {d m : ℕ}

noncomputable def centeredDiagonalLift (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : Mat d :=
  Matrix.diagonal (fun a => ∑ i,w i*centeredSquareCoordinate v (i,a))

theorem diagonalPart_sub (X Y : Mat d) :
    diagonalPart (X-Y)=diagonalPart X-diagonalPart Y := by
  ext a b
  simp only [diagonalPart_apply,Matrix.sub_apply]
  split_ifs <;> ring

/-- The constant coordinate omitted by Hermite centering remains an actual
scalar identity term, even for data-dependent sample coefficients. -/
theorem diagonalPart_liftMap_eq_centered (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    diagonalPart (liftMap v w)=centeredDiagonalLift v w+
      ((∑ i,w i)/(d : ℝ)) • (1 : Mat d) := by
  ext a b
  rw [diagonalPart_apply]
  by_cases hab : a=b
  · subst b
    simp only [ite_true,centeredDiagonalLift,Matrix.diagonal_apply_eq,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,
      liftMap_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,centeredSquareCoordinate,
      mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    simp only [div_eq_mul_inv,pow_two,one_mul]
    ring
  · simp [hab,centeredDiagonalLift]

/-- The same exact split after the genuine Frobenius-orthogonal projection. -/
theorem projPerp_diagonalPart_liftMap_eq_centered
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    projPerp v (diagonalPart (liftMap v w))=
      projPerp v (centeredDiagonalLift v w)+
        ((∑ i,w i)/(d : ℝ)) • projPerp v (1 : Mat d) := by
  rw [diagonalPart_liftMap_eq_centered,map_add,map_smul]

/-- In particular, no scalar channel is dropped in the actual inverse. -/
theorem projectedOffdiagInverseDiagonal_eq_centered
    (v : Fin m → Fin d → ℝ) (H : Mat d) :
    projPerp v (offdiagInverseLiftDiagonal v H)=
      projPerp v (centeredDiagonalLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))+
        ((∑ i,((offdiagGram v)⁻¹*ᵥconstraintMap v H) i)/(d : ℝ)) •
          projPerp v (1 : Mat d) :=
  projPerp_diagonalPart_liftMap_eq_centered v _

/-- Diagonal extraction itself preserves a quadratic-form radius. -/
theorem qfBound_diagonalPart {H : Mat d} {R : ℝ} (hH : QFBound H R) :
    QFBound (diagonalPart H) R := by
  have hentry (a : Fin d) : |H a a|≤ R := by
    have hh:=hH.2 (Pi.single a 1)
    simpa only [Matrix.mulVec_single_one,dotProduct,Pi.single_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      mul_one,Matrix.col_apply] using hh
  have heq : diagonalPart H=Matrix.diagonal (fun a=>H a a) := by
    ext a b
    rw [diagonalPart_apply,Matrix.diagonal_apply]
  rw [heq]
  refine ⟨Matrix.isSymm_diagonal _,fun x=>?_⟩
  simp only [Matrix.mulVec_diagonal,dotProduct]
  calc
    _ ≤ ∑ a,|x a*(H a a*x a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a,|H a a| *(x a)^2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show x a*(H a a*x a)=H a a*(x a)^2 by ring,abs_mul,
        show |(x a)^2|=(x a)^2 from abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ a,R*(x a)^2 := Finset.sum_le_sum
      (fun a _=>mul_le_mul_of_nonneg_right (hentry a) (sq_nonneg _))
    _ = _ := by simp only [Finset.mul_sum,pow_two]

/-- This coarse bound is used only after inverse polynomial decay is paid.
It is not an operator-norm contraction assertion for the projection. -/
theorem qfBound_projPerp_of_inverse_entries (v : Fin m → Fin d → ℝ)
    {H : Mat d} {R B : ℝ} (hH : QFBound H R) (hR : 0≤ R) (hB : 0≤ B)
    (hM : ∀i j,|((gramMatrix v)⁻¹) i j|≤ B) :
    QFBound (projPerp v H) (R*(1+B*(sampleSquaredNormSum v)^2)) := by
  rw [projPerp_apply,projS_apply]
  convert hH.sub (lifted_matrix_error_qfBound v hH hR hB _ hM) using 1
  ring

/-- A genuine offdiagonal lower edge suffices for the coarse projection
comparison; no upper spectral window for the full Gram is required. -/
theorem qfBound_projPerp_of_offdiag_window (v : Fin m → Fin d → ℝ)
    {γ R : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    {H : Mat d} (hH : QFBound H R) (hR : 0≤ R) :
    QFBound (projPerp v H) (R*(1+100*(sampleSquaredNormSum v)^2)) := by
  apply qfBound_projPerp_of_inverse_entries v hH hR (by norm_num)
  intro i j
  exact (abs_entry_le_l2_opNorm _ i j).trans
    (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).2

noncomputable def offdiagPolynomialLiftDiagonal (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (H : Mat d) : Mat d :=
  diagonalPart (liftMap v ((aeval (offdiagGram v) p)*ᵥconstraintMap v H))

/-- Exact error identity before any bounds or Gaussian averaging. -/
theorem offdiagPolynomialLiftDiagonal_sub_inverse
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) (H : Mat d) :
    offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H-
      offdiagInverseLiftDiagonal v H=
        diagonalPart (mpLiftedInverseError v γ L (offdiagGram v) H) := by
  rw [mpLiftedInverseError,diagonalPart_sub]
  rfl

/-- A sample inverse approximation remains controlled after the literal
diagonal extraction and the actual full orthogonal projection. -/
theorem projectedOffdiagPolynomialDiagonal_error_qfBound
    (v : Fin m → Fin d → ℝ) {γ R η : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) {H : Mat d} (hH : QFBound H R) (hR : 0≤ R) (hη : 0≤η)
    (hE : ∀i j,|(aeval (offdiagGram v) (mpInversePolynomial γ L)-
      (offdiagGram v)⁻¹) i j|≤η) :
    QFBound (projPerp v (offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H)-
      projPerp v (offdiagInverseLiftDiagonal v H))
      ((η*R*(sampleSquaredNormSum v)^2)*(1+100*(sampleSquaredNormSum v)^2)) := by
  rw [←map_sub,offdiagPolynomialLiftDiagonal_sub_inverse]
  apply qfBound_projPerp_of_offdiag_window v hγ hγ1 hG
  · apply qfBound_diagonalPart
    have heq : mpLiftedInverseError v γ L (offdiagGram v) H=
        liftMap v ((aeval (offdiagGram v) (mpInversePolynomial γ L)-
          (offdiagGram v)⁻¹)*ᵥconstraintMap v H) := by
      simp only [mpLiftedInverseError,Matrix.sub_mulVec,map_sub]
    rw [heq]
    exact lifted_matrix_error_qfBound v hH hR hη _ hE
  · positivity

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `diagonal_eventual` -/

section

/-! # A negligible actual projected-diagonal inverse approximation error

Doubling the logarithmic inverse cap pays the coarse projection loss.
The main projected polynomial diagonal remains explicit; only its inverse
replacement error is bounded here.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse
open VerticalInverse

/-- The existing tenth-power tail at the squared dimension gives genuine
twentieth-power accuracy at a doubled logarithmic cap. -/
theorem eventually_mp_inverse_tail_le_dimension_twentieth
    (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop,∀L : ℕ,κ*Real.log (d : ℝ)≤ L →
      200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤1/(d : ℝ)^20 := by
  have hk : 640≤κ/2 := by linarith
  have ht : Tendsto (fun d : ℕ=>d^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_mp_inverse_tail_le_dimension_tenth (κ/2) hk)]
    with d hd L hL
  have hlog : Real.log ((d^2 : ℕ) : ℝ)=2*Real.log (d : ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hbound : (κ/2)*Real.log ((d^2 : ℕ) : ℝ)≤ L := by
    rw [hlog]
    nlinarith only [hL]
  have hh:=hd L hbound
  rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg (d^2))] at hh
  convert hh using 1
  simp only [Nat.cast_pow,Real.rpow_ofNat,one_div,←pow_mul]

end EllipsoidFitting.Graph.MPInverse
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse VerticalInverse

variable {d m : ℕ}

/-- Deterministic dimension accounting for the true projection loss. -/
theorem projectedOffdiagPolynomialDiagonal_error_on_energy_event
    (v : Fin m → Fin d → ℝ) (hd : 1≤ d) {γ R : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) {H : Mat d} (hH : QFBound H R) (hR : 0≤ R)
    (hE : ∀i j,|(aeval (offdiagGram v) (mpInversePolynomial γ L)-
      (offdiagGram v)⁻¹) i j|≤1/(d : ℝ)^20)
    (henergy : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
    QFBound (projPerp v (offdiagPolynomialLiftDiagonal v (mpInversePolynomial γ L) H)-
      projPerp v (offdiagInverseLiftDiagonal v H))
      (25616*(1+R)/(d : ℝ)^4) := by
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := zero_lt_one.trans_le hdR
  have hd0 : (d : ℝ)≠0 := hdpos.ne'
  have hη : (0 : ℝ)≤1/(d : ℝ)^20 := by positivity
  have hsq:=pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) henergy 2
  apply (projectedOffdiagPolynomialDiagonal_error_qfBound v hγ hγ1 hG L hH hR hη hE).mono
  calc
    _ ≤ ((1/(d : ℝ)^20)*R*(4*(d : ℝ)^4)^2)*
        (1+100*(4*(d : ℝ)^4)^2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hη hR)
      · nlinarith only [hsq]
      · positivity
      · positivity
    _ = 16*R/(d : ℝ)^12+25600*R/(d : ℝ)^4 := by
      field_simp [hd0]
      <;> ring
    _ ≤ 16*R/(d : ℝ)^4+25600*R/(d : ℝ)^4 := by
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hdR (by norm_num : (4 : ℕ)≤12))
    _ = 25616*R/(d : ℝ)^4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The actual inverse replacement fails only on the genuine offdiagonal
window failure or the already established Gaussian sample-energy event. -/
theorem eventually_projectedOffdiagPolynomialDiagonal_failure_le
    (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m → Fin d → ℝ) → Mat d),
      1/4≤γ → γ≤3/4 → 0≤ R → (m : ℝ)≤(d : ℝ)^2/2 →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (projPerp v (offdiagPolynomialLiftDiagonal v
          (mpInversePolynomial γ (mpLongInverseCap κ d N)) (H v))-
          projPerp v (offdiagInverseLiftDiagonal v (H v)))
        (25616*(1+R)/(d : ℝ)^4)} ≤
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_mp_inverse_tail_le_dimension_twentieth κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d htail hd
  intro m N γ R H hγ hγ1 hR hm
  have hcap : κ*Real.log (d : ℝ)≤ mpLongInverseCap κ d N :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_max_right N (Nat.ceil (κ*Real.log (d : ℝ))))
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
      QFBound (projPerp v (offdiagPolynomialLiftDiagonal v
        (mpInversePolynomial γ (mpLongInverseCap κ d N)) (H v))-
        projPerp v (offdiagInverseLiftDiagonal v (H v)))
        (25616*(1+R)/(d : ℝ)^4) := by
    have hn:=(mpInversePolynomial_matrix_error hγ hγ1 hG
      (mpLongInverseCap κ d N)).2.trans (htail _ hcap)
    exact projectedOffdiagPolynomialDiagonal_error_on_energy_event v hd hγ hγ1 hG
      _ hH hR (fun i j=>(abs_entry_le_l2_opNorm _ i j).trans hn) he
  have hs : {v | QFBound (H v) R ∧ ¬QFBound
      (projPerp v (offdiagPolynomialLiftDiagonal v
        (mpInversePolynomial γ (mpLongInverseCap κ d N)) (H v))-
        projPerp v (offdiagInverseLiftDiagonal v (H v)))
      (25616*(1+R)/(d : ℝ)^4)} ⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
      {v | 4*(d : ℝ)^4< sampleSquaredNormSum v} := by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he : 4*(d : ℝ)^4< sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hG (le_of_not_gt he)))
    · exact Or.inl hG
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four (by omega) hm)))

end EllipsoidFitting.Graph.CompressedLiftGram

end
