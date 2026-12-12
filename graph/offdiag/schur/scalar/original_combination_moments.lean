import graph.offdiag.schur.scalar.original_source_budget
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.offdiag.schur.source.coordinate

/-!
# Original combination moments

This module collects the following parts, each in its own section:

- `dimension_room`
- `original_combination_moments`
-/

/-! ## `dimension_room` -/

section

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar
open InitialWrapHermite MPInverse EllipsoidFitting.Quantitative

noncomputable def ownExcessCap (S j q M : ℕ) : ℕ := 2*(S+j*M+j)+q
noncomputable def rowLogConstant (C0 : ℝ) : ℝ := 25000+10000*C0
noncomputable def addressLogConstant (C0 : ℝ) : ℝ := (rowLogConstant C0)^5580
noncomputable def ratioLogConstant (C0 : ℝ) : ℝ :=
  (17 : ℝ)^153*Real.exp 62*addressLogConstant C0*(8 : ℝ)^34

/-- The actual finite own-excess cap includes its real +q. All source
and degree growth remains a fixed logarithmic degree in the address ratio. -/
theorem addressBase_at_degree_cap_le_log_power {L C0 : ℝ}
    (hL : 1  ≤  L) (hC0 : 0  ≤  C0) {S j q M Dv : ℕ}
    (hM : (M : ℝ)  ≤  C0*L) (hDv : (Dv : ℝ)  ≤  L)
    (hj : (j : ℝ)  ≤  2*L^3) (hq : q  ≤  j) (hS : S  ≤  j*Dv) :
    addressBase S j (ownExcessCap S j q M)  ≤  addressLogConstant C0*L^22320 := by
  have hL0 : 0  ≤  L := by linarith
  have h34 : L^3  ≤  L^4 := pow_le_pow_right₀ hL (by decide : 3  ≤  4)
  have h14 : 1  ≤  L^4 := one_le_pow₀ hL
  have hj4 : (j : ℝ)  ≤  2*L^4 := hj.trans (mul_le_mul_of_nonneg_left h34 (by norm_num))
  have hq4 : (q : ℝ)  ≤  2*L^4 :=
    (show (q : ℝ)  ≤  (j : ℝ) by exact_mod_cast hq).trans hj4
  have hSj : (S : ℝ)  ≤  (j : ℝ)*(Dv : ℝ) := by exact_mod_cast hS
  have hsprod := mul_le_mul hj hDv (Nat.cast_nonneg Dv) (by positivity : (0 : ℝ)  ≤  2*L^3)
  have hSlog : (S : ℝ)  ≤  2*L^4 := hSj.trans (hsprod.trans_eq (by ring))
  have hmprod := mul_le_mul hj hM (Nat.cast_nonneg M) (by positivity : (0 : ℝ)  ≤  2*L^3)
  have hjM : (j : ℝ)*(M : ℝ)  ≤  2*C0*L^4 := hmprod.trans_eq (by ring)
  have hCL : 0  ≤  C0*L^4 := mul_nonneg hC0 (pow_nonneg hL0 4)
  have hrow : ((4*rowPool S j (ownExcessCap S j q M)+1 : ℕ) : ℝ)  ≤ 
      rowLogConstant C0*L^4 := by
    unfold rowPool ownExcessCap rowLogConstant
    push_cast
    nlinarith only [hSlog,hj4,hq4,hjM,h14,hCL]
  unfold addressBase addressLogConstant
  calc
    _  ≤  (rowLogConstant C0*L^4)^5580 := pow_le_pow_left₀ (by positivity) hrow _
    _ = _ := by rw [mul_pow,←pow_mul]

theorem ratio_mono_excess (S j E F d : ℕ) (hEF : E  ≤  F) :
    ratio S j E d  ≤  ratio S j F d := by
  have hr : rowPool S j E  ≤  rowPool S j F := by unfold rowPool;omega
  have h4 : ((4*rowPool S j E+1 : ℕ) : ℝ)  ≤  ((4*rowPool S j F+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4*rowPool S j E+1  ≤  4*rowPool S j F+1 by omega)
  have ha : addressBase S j E  ≤  addressBase S j F := by
    unfold addressBase
    exact pow_le_pow_left₀ (by positivity) h4 _
  unfold ratio
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)

/-- Uniform true-cap room for every actual source count and original
budget. The exponential per excess is independent of the growing count j. -/
theorem eventually_scalar_ratio_small (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv j q S M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      j  ≤  2*sharpenedTraceOrder ε d → q  ≤  j → S  ≤  j*Dv → M  ≤  mpLongInverseCap κ d N →
      ratio S j (ownExcessCap S j q M) d  ≤  1/2 := by
  let C0 : ℝ := κ+2
  let c : ℝ := ratioLogConstant C0
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=22320)).const_mul_left (2*c)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)]
    with d hs hl hq hd N Dv j q S M hbudget hj hqj hS hM
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd0 : (0 : ℝ)  ≤  d := hdpos.le
  have hL0 : 0  ≤  Real.log (d : ℝ) := by linarith
  have hdim : 2*c*Real.log (d : ℝ)^22320  ≤  (d : ℝ) :=
    by
      rw [Function.comp_apply, Function.comp_apply, id_eq, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hd0] at hs
      exact (le_abs_self _).trans hs
  have hqb : (sharpenedTraceOrder ε d : ℝ)  ≤  Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hL0 3),one_mul] using hq
  have hjR : (j : ℝ)  ≤  2*Real.log (d : ℝ)^3 := by
    have hh : (j : ℝ)  ≤  2*(sharpenedTraceOrder ε d : ℝ) := by exact_mod_cast hj
    linarith only [hh,hqb]
  have hDvR : (Dv : ℝ)  ≤  Real.log (d : ℝ) := by
    push_cast at hbudget
    linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hMR : (M : ℝ)  ≤  C0*Real.log (d : ℝ) :=
    (show (M : ℝ)  ≤  (mpLongInverseCap κ d N : ℝ) by exact_mod_cast hM).trans hcap
  have ha := addressBase_at_degree_cap_le_log_power (C0:=C0) hl
    (by dsimp only [C0];linarith) hMR hDvR hjR hqj hS
  let k : ℝ := (17 : ℝ)^153*Real.exp 62*addressBase S j (ownExcessCap S j q M)*(8 : ℝ)^34
  have hk : k  ≤  c*Real.log (d : ℝ)^22320 := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity : 0  ≤  (17 : ℝ)^153*Real.exp 62))
      (by positivity : 0  ≤  (8 : ℝ)^34)
    dsimp only [k,c,ratioLogConstant] at *
    nlinarith only [hh]
  have hr : ratio S j (ownExcessCap S j q M) d  ≤  c*Real.log (d : ℝ)^22320/(d : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hd0)
    dsimp only [ratio,k] at *
    convert hh using 1 <;> (try rw [div_eq_mul_inv]) <;> ring
  have hp : c*Real.log (d : ℝ)^22320/(d : ℝ)  ≤  (1 : ℝ)/2 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith only [hdim]
  exact hr.trans hp

/-- The actual 2q-copy specialization, with the genuine +q terminal cap. -/
theorem eventually_none_scalar_ratio_small (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv S M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      S  ≤  2*sharpenedTraceOrder ε d*Dv → M  ≤  mpLongInverseCap κ d N →
      ratio S (2*sharpenedTraceOrder ε d)
        (ownExcessCap S (2*sharpenedTraceOrder ε d) (sharpenedTraceOrder ε d) M) d  ≤  1/2 := by
  filter_upwards [eventually_scalar_ratio_small ε κ hκ] with d hd N Dv S M hbudget hS hM
  exact hd N Dv (2*sharpenedTraceOrder ε d) (sharpenedTraceOrder ε d) S M
    hbudget (Nat.le_refl _) (by omega) hS hM

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar

end

/-! ## `original_combination_moments` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Combination
open GramRankOne ProperRecursion HorizontalSpaceSupport MPInverse
open SourceEnergy
open SourceScalar.TerminalSupport
variable {d m : ℕ}

/-- The actual sample-norm inverse channel, divided ONCE by d. -/
noncomputable def normalizedNoneScalar (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (d : ℝ)⁻¹*(diagonalRootColumn v none ⬝ᵥ
    ((aeval (offdiagGram v) p)*ᵥconstraintMap v (evaluateFramed v H)))

noncomputable def normalizedNoneAtom (τ : FramedShape) (p : Polynomial ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (d : ℝ)⁻¹*diagonalSchurSourcePolynomial v p none τ

theorem normalizedNoneScalar_eq_sampleNorm (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m → Fin d → ℝ) :
    normalizedNoneScalar H p v=(d : ℝ)⁻¹*(sampleNormVector v ⬝ᵥ
      ((aeval (offdiagGram v) p)*ᵥconstraintMap v (evaluateFramed v H))) := rfl

private theorem scalar88_evaluate_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    evaluateFramed v H=∑τ : H.support,H τ.val • τ.val.toShape.matrix v := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum]
  symm
  simpa only [Finset.univ_eq_attach] using H.support.sum_attach
    (fun τ=>H τ • τ.toShape.matrix v)

/-- The same original H coefficients are used, before any absolute value. -/
theorem normalizedNoneScalar_eq_original_source_sum (H : FramedCombination)
    (p : Polynomial ℝ) (v : Fin m → Fin d → ℝ) :
    normalizedNoneScalar H p v=∑τ : H.support,H τ.val*normalizedNoneAtom τ.val p v := by
  unfold normalizedNoneScalar
  rw [scalar88_evaluate_sum,map_sum,Matrix.mulVec_sum,dotProduct_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  simp only [map_smul,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,
    normalizedNoneAtom,diagonalSchurSourcePolynomial]
  ring

private theorem scalar88_copy_card (q : ℕ) : Fintype.card (Copy (Fin q))=2*q := by
  simp only [Copy,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem scalar88_source_product_poly {I : Type} [Fintype I]
    (τ : I → FramedShape) (p : I → Polynomial ℝ) (hd : d  ≠  0) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => ∏i : I,normalizedNoneAtom (τ i) (p i) v) := by
  simp only [normalizedNoneAtom,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  exact (diagonalSchurSourcePolynomialProduct_isPolyFn (m:=m) hd τ p (fun _=>none)).smul _

/-- Exact scalar moment expansion over the ORIGINAL supported H sources. -/
theorem integral_normalizedNoneScalar_pow_eq_original_words
    (H : FramedCombination) (p : Polynomial ℝ) (hd : d   ≠   0) (q : ℕ) :
    (∫v : Fin m  →  Fin d  →  ℝ,(normalizedNoneScalar H p v)^(2*q) ∂gaussianSample d m)=
      ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),H (word i).val)*
        ∫v : Fin m  →  Fin d  →  ℝ,
          (∏i : Copy (Fin q),normalizedNoneAtom (word i).val p v) ∂gaussianSample d m := by
  have he (v : Fin m  →  Fin d  →  ℝ) :
      (normalizedNoneScalar H p v)^(2*q)=
        ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),H (word i).val)*
          ∏i : Copy (Fin q),normalizedNoneAtom (word i).val p v := by
    rw [normalizedNoneScalar_eq_original_source_sum]
    calc
      _=∏_i : Copy (Fin q),∑τ : H.support,H τ.val*normalizedNoneAtom τ.val p v := by
        simp only [Finset.prod_const,Finset.card_univ,scalar88_copy_card]
      _=_ := by rw [Fintype.prod_sum];simp only [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro word hword
    exact ((scalar88_source_product_poly (fun i : Copy (Fin q)=>(word i).val)
      (fun _=>p) hd).smul _).integrable

/-- A genuine even normalized NONE scalar moment for the original H and literal
inverse polynomial, with the original source budget and q^2 scale. -/
theorem integral_normalizedNoneScalar_even_le
    (H : FramedCombination) (q Dv d m M : ℕ) (A γ : ℝ) (hq : 0 < q)
    (hproper : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount   ≤   Dv)
    (hL1 : finiteCoefficientL1 H   ≤   A) (hd : 2000   ≤   d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4   ≤   γ) (hγ1 : γ   ≤   3/4)
    (hroom : ∀S  ≤  2*q*Dv,Scalar.ratio S (2*q) (2*(S+2*q*M+2*q)+q) d   ≤   1/2)
    :
    (∫v : Fin m  →  Fin d  →  ℝ,(normalizedNoneScalar H (mpInversePolynomial γ M) v)^(2*q)
      ∂gaussianSample d m)   ≤  
      (d : ℝ)^(-(q : ℤ))*(SourceCoordinate.Scalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*
        ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  let p := mpInversePolynomial γ M
  let radius := SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2
  let mass := (d : ℝ)^(-(q : ℤ))*radius^(2*q)
  have hA : 0   ≤   A := (finiteCoefficientL1_nonneg H).trans hL1
  have hmass : 0   ≤   mass := by
    dsimp only [mass,radius,SourceCoordinate.Scalar.sourceRadiusConstant,SourceCoordinate.Scalar.perSourceRadiusConstant]
    positivity
  have hword (word : Copy (Fin q)  →  H.support) :
      |∫v : Fin m  →  Fin d  →  ℝ,
        (∏i : Copy (Fin q),normalizedNoneAtom (word i).val p v) ∂gaussianSample d m|   ≤   mass := by
    let τ : Copy (Fin q)  →  FramedShape := fun i=>(word i).val
    have hshape : ∀i,ProperHorizontalShape (τ i) := fun i=>hproper _ (word i).property
    have hDv : ∀i,(τ i).toShape.vertexCount   ≤   Dv := fun i=>hsize _ (word i).property
    let S := ∑i : Copy (Fin q),(τ i).squares
    have hs : S   ≤   2*q*Dv := by
      have hb := SourceCoordinate.Scalar.actual_source_square_vertex_budget τ hshape Dv hDv
      rw [scalar88_copy_card] at hb
      change 3*S+2*q   ≤   (2*q)*Dv at hb
      omega
    have hcap : scalarTerminalOwnExcessCap τ q M=2*(S+2*q*M+2*q)+q := by
      simp only [scalarTerminalOwnExcessCap,
        scalar88_copy_card,S]
    have hr : Scalar.ratio (∑i : Copy (Fin q),(τ i).squares)
        (Fintype.card (Copy (Fin q))) (scalarTerminalOwnExcessCap τ q M) d   ≤   1/2 := by
      rw [scalar88_copy_card,hcap]
      exact hroom S hs
    have hi := Profile.integral_normalized_noneInverseProduct_abs_le_original_budget
      τ hshape q Dv d m hq (scalar88_copy_card q) hDv hd hm hcal hγ0 hγ1
      (fun _=>M) M (fun _=>Nat.le_refl M) hr
    simpa only [normalizedNoneAtom,p] using hi
  change (∫v : Fin m  →  Fin d  →  ℝ,(normalizedNoneScalar H p v)^(2*q)
    ∂gaussianSample d m)   ≤   _
  rw [integral_normalizedNoneScalar_pow_eq_original_words H p (by omega) q]
  calc
    _   ≤   ∑word : Copy (Fin q)  →  H.support,
        |(∏i : Copy (Fin q),H (word i).val)*
          ∫v : Fin m  →  Fin d  →  ℝ,
            (∏i : Copy (Fin q),normalizedNoneAtom (word i).val p v) ∂gaussianSample d m| :=
      Finset.sum_le_sum (fun word _=>le_abs_self _)
    _ = ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),|H (word i).val|)*
        |∫v : Fin m  →  Fin d  →  ℝ,
          (∏i : Copy (Fin q),normalizedNoneAtom (word i).val p v) ∂gaussianSample d m| := by
      simp only [abs_mul,Finset.abs_prod]
    _   ≤   ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),|H (word i).val|)*mass :=
      Finset.sum_le_sum (fun word _=>mul_le_mul_of_nonneg_left (hword word)
        (Finset.prod_nonneg (fun i _=>abs_nonneg _)))
    _ = (∑word : Copy (Fin q)  →  H.support,∏i : Copy (Fin q),|H (word i).val|)*mass := by
      rw [Finset.sum_mul]
    _ = (finiteCoefficientL1 H)^(2*q)*mass := by rw [SourceCoordinate.Combination.sum_abs_original_source_word_coefficients]
    _   ≤   A^(2*q)*mass := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg H) hL1 _) hmass
    _ = _ := by dsimp only [mass,radius];simp only [mul_pow];ring


/-- Polynomial measurability/integrability of the actual normalized channel. -/
theorem normalizedNoneScalar_isPolyFn (H : FramedCombination) (p : Polynomial ℝ)
    (hd : d  ≠  0) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>normalizedNoneScalar H p v) := by
  simp_rw [normalizedNoneScalar_eq_original_source_sum]
  apply IsPolyFn.sum
  intro τ hτ
  have hp : IsPolyFn (fun v : Fin m → Fin d → ℝ=>normalizedNoneAtom τ.val p v) := by
    simpa only [Fin.prod_univ_one] using scalar88_source_product_poly
      (fun _ : Fin 1=>τ.val) (fun _=>p) hd
  exact hp.smul (H τ.val)

noncomputable def scalarMomentRadius (d q Dv : ℕ) (A : ℝ) : ℝ :=
  SourceCoordinate.Scalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2*
    (d : ℝ)^(-1/2 : ℝ)

theorem scalarMomentRadius_nonneg (d q Dv : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    0  ≤  scalarMomentRadius d q Dv A := by
  unfold scalarMomentRadius SourceCoordinate.Scalar.sourceRadiusConstant SourceCoordinate.Scalar.perSourceRadiusConstant
  positivity

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Combination

end
