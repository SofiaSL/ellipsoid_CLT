import graph.offdiag.schur.source.ordinary_source_budget
import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.offdiag.schur.scalar.all_profile_inverse_mass

/-!
# Original source budget

This module collects the following parts, each in its own section:

- `ordinary_envelope`
- `original_source_budget`
-/

/-! ## `ordinary_envelope` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar
open MPForcedRecurrence

noncomputable def profilePool (S j u : ℕ) : ℕ := 8*S+10*j+612*u
noncomputable def rowPool (S j u : ℕ) : ℕ := 9*S+10*j+612*u
noncomputable def addressBase (S j E : ℕ) : ℝ :=
  ((4*rowPool S j E+1 : ℕ) : ℝ)^5580
noncomputable def baseline (S j : ℕ) : ℝ :=
  SourceCoordinate.Scalar.baseline S j
noncomputable def ratio (S j E d : ℕ) : ℝ :=
  (d : ℝ)⁻¹*(17 : ℝ)^153*Real.exp 62*addressBase S j E*(8 : ℝ)^34
noncomputable def envelope (S j q u d : ℕ) : ℝ :=
  (d : ℝ)^((q : ℤ)-(u : ℤ))*(1922 : ℝ)^j*
    (17 : ℝ)^(2*S+3*j+153*u)*((profilePool S j u : ℕ) : ℝ)^j*
    ((4*rowPool S j u+1 : ℕ) : ℝ)^(5580*u)*
    ((1024*S+512*j+1 : ℕ) : ℝ)^j*(8 : ℝ)^(33*u)*(2 : ℝ)^(S+j+3*u)

/-- Uniform in the actual number j of original sources: profile growth
costs a fixed exponential per OWN surplus, rather than an exponential in j*u. -/
theorem profile_pool_power_le_baseline_exp (S j u : ℕ) (hj : 0 < j) :
    ((profilePool S j u : ℕ) : ℝ)^j   ≤  
      ((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 62)^u := by
  let v : ℝ := (profilePool S j 0 : ℕ)
  let x : ℝ := 612*(u : ℝ)/v
  have hv : 0 < v := by dsimp [v,profilePool];positivity
  have hx : 0   ≤   x := by dsimp [x];positivity
  have hp : ((profilePool S j u : ℕ) : ℝ)=v*(1+x) := by
    have he : ((profilePool S j u : ℕ) : ℝ)=v+612*(u : ℝ) := by
      dsimp [v,profilePool]
      push_cast
      ring
    rw [he]
    change v+612*(u : ℝ)=v*(1+612*(u : ℝ)/v)
    field_simp [hv.ne']
  have hc : 612*(j : ℝ)   ≤   62*v := by
    dsimp [v,profilePool]
    push_cast
    nlinarith [(Nat.cast_nonneg S : (0 : ℝ)   ≤   S),(Nat.cast_nonneg j : (0 : ℝ)   ≤   j)]
  have hscale : (j : ℝ)*x   ≤   62*(u : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg u)
    dsimp [x]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    nlinarith only [hh]
  have he : (1+x)^j   ≤   (Real.exp 62)^u := by
    calc
      _   ≤   (Real.exp x)^j := pow_le_pow_left₀ (show (0 : ℝ)  ≤  1+x by linarith)
        (by simpa only [add_comm] using Real.add_one_le_exp x) j
      _ = Real.exp ((j : ℝ)*x) := (Real.exp_nat_mul x j).symm
      _   ≤   Real.exp (62*(u : ℝ)) := Real.exp_le_exp.mpr hscale
      _ = _ := by rw [show (62 : ℝ)*(u : ℝ)=(u : ℝ)*62 by ring,Real.exp_nat_mul]
  rw [hp,mul_pow]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hv.le j)

private theorem scalar87_address_pow_le (S j E u : ℕ) (hu : u  ≤  E) :
    ((4*rowPool S j u+1 : ℕ) : ℝ)^(5580*u)  ≤  (addressBase S j E)^u := by
  have hr : rowPool S j u  ≤  rowPool S j E := by unfold rowPool;omega
  have h4 : ((4*rowPool S j u+1 : ℕ) : ℝ)  ≤  ((4*rowPool S j E+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4*rowPool S j u+1  ≤  4*rowPool S j E+1 by omega)
  calc
    _  ≤  ((4*rowPool S j E+1 : ℕ) : ℝ)^(5580*u) :=
      pow_le_pow_left₀ (by positivity) h4 _
    _ = _ := by unfold addressBase;rw [pow_mul]

/-- Maximal finite addresses occur only to the surplus power u. The
zero-surplus j-profile and bad-record bases remain outside the ratio. -/
theorem envelope_le_baseline_geometric (S j q E u d : ℕ)
    (hj : 0 < j) (hd : 0 < d) (hu : u   ≤   E) :
    envelope S j q u d   ≤   (d : ℝ)^(q : ℤ)*baseline S j*(ratio S j E d)^u := by
  have hdR : (d : ℝ)   ≠   0 := by exact_mod_cast hd.ne'
  have hpow : (d : ℝ)^(-(u : ℤ))=((d : ℝ)⁻¹)^u := by
    rw [zpow_neg,zpow_natCast,inv_pow]
  have hdim : (d : ℝ)^((q : ℤ)-(u : ℤ))=
      (d : ℝ)^(q : ℤ)*((d : ℝ)⁻¹)^u := by
    rw [show (q : ℤ)-(u : ℤ)=(q : ℤ)+-(u : ℤ) by ring,zpow_add₀ hdR,hpow]
  have hp := profile_pool_power_le_baseline_exp S j u hj
  have ha := scalar87_address_pow_le S j E u hu
  have hprod : ((profilePool S j u : ℕ) : ℝ)^j*
      ((4*rowPool S j u+1 : ℕ) : ℝ)^(5580*u)   ≤  
      (((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 62)^u)*(addressBase S j E)^u :=
    mul_le_mul hp ha (by positivity) (by positivity)
  let c : ℝ := (d : ℝ)^(q : ℤ)*((d : ℝ)⁻¹)^u*(1922 : ℝ)^j*
    (17 : ℝ)^(2*S+3*j+153*u)*((1024*S+512*j+1 : ℕ) : ℝ)^j*
      (8 : ℝ)^(33*u)*(2 : ℝ)^(S+j+3*u)
  have hc : 0   ≤   c := by dsimp [c];positivity
  calc
    _ = c*(((profilePool S j u : ℕ) : ℝ)^j*
        ((4*rowPool S j u+1 : ℕ) : ℝ)^(5580*u)) := by
      unfold envelope
      rw [hdim]
      dsimp only [c]
      ring
    _   ≤   c*((((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 62)^u)*(addressBase S j E)^u) :=
      mul_le_mul_of_nonneg_left hprod hc
    _ = _ := by
      dsimp only [c,baseline,SourceCoordinate.Scalar.baseline,SourceCoordinate.Scalar.profilePool,profilePool,ratio]
      rw [pow_add (17 : ℝ) (2*S+3*j) (153*u),pow_mul (17 : ℝ) 153 u,
        pow_mul (8 : ℝ) 33 u,pow_add (2 : ℝ) (S+j) (3*u),pow_mul (2 : ℝ) 3 u]
      rw [show (8 : ℝ)^34=(8 : ℝ)^33*(2 : ℝ)^3 by norm_num]
      simp only [mul_pow]
      ring

/-- The complete finite surplus sum has no E+1 multiplicity. Its only
room premise is the explicit fixed-degree address ratio divided by d. -/
theorem finite_envelope_sum_le_two_baseline (S j q E d : ℕ)
    (hj : 0 < j) (hd : 0 < d) (hroom : ratio S j E d   ≤   1/2) :
    (∑u : Fin (E+1),envelope S j q u.val d)   ≤  
      2*(d : ℝ)^(q : ℤ)*baseline S j := by
  have hr : 0   ≤   ratio S j E d := by unfold ratio addressBase;positivity
  have hg : (∑u : Fin (E+1),(ratio S j E d)^u.val)   ≤   2 := by
    rw [Fin.sum_univ_eq_sum_range]
    generalize ratio S j E d = r at hr hroom ⊢
    have h := finite_geometric_mass_le hr (lt_of_le_of_lt hroom (by norm_num)) (Finset.range (E+1))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2)
      (show (1/2 : ℝ)   ≤   1-r by linarith)
    norm_num at hi
    exact h.trans hi
  calc
    _   ≤   ∑u : Fin (E+1),(d : ℝ)^(q : ℤ)*baseline S j*(ratio S j E d)^u.val :=
      Finset.sum_le_sum (fun u _=>envelope_le_baseline_geometric S j q E u.val d hj hd
        (Nat.le_of_lt_succ u.isLt))
    _ = (d : ℝ)^(q : ℤ)*baseline S j*(∑u : Fin (E+1),(ratio S j E d)^u.val) := by
      rw [Finset.mul_sum]
    _   ≤   (d : ℝ)^(q : ℤ)*baseline S j*2 :=
      mul_le_mul_of_nonneg_left hg (by unfold baseline SourceCoordinate.Scalar.baseline SourceCoordinate.Scalar.profilePool;positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar

end

/-! ## `original_source_budget` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar
open InitialWrapHermite HorizontalSpaceSupport

/-- The mixed NONE scalar uses the SAME original proper-source baseline. -/
theorem twice_baseline_le_original_budget (S j Dv : ℕ) (hj : 0 < j)
    (hb : 3*S+j  ≤  j*Dv) :
    2*baseline S j  ≤ 
      (SourceCoordinate.Scalar.perSourceRadiusConstant*(27 : ℝ)^Dv*
        ((j*Dv : ℕ) : ℝ)^2)^j :=
  SourceCoordinate.Scalar.twice_baseline_le_original_budget S j Dv hj hb

/-- A true original-source budget funds the finite own-excess sum before
scalar division by d. No moment bound or finite-family oracle is assumed. -/
theorem actual_even_source_finite_envelope_bound {I : Type} [Fintype I]
    (q : ℕ) (hq : 0 < q) (τ : I → FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d : ℕ) (hcopies : Fintype.card I=2*q)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) (hd : 0 < d)
    (hroom : ratio (∑i : I,(τ i).squares) (Fintype.card I) E d  ≤  1/2) :
    (∑v : Fin (E+1),envelope (∑i : I,(τ i).squares) (Fintype.card I) q v.val d)  ≤ 
      (d : ℝ)^(q : ℤ)*
        (SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
          ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  have hj : 0 < Fintype.card I := by omega
  have h := finite_envelope_sum_le_two_baseline (∑i : I,(τ i).squares)
    (Fintype.card I) q E d hj hd hroom
  have hb := twice_baseline_le_original_budget (∑i : I,(τ i).squares)
    (Fintype.card I) Dv hj
    (SourceCoordinate.Scalar.actual_source_square_vertex_budget τ hshape Dv hDv)
  have hf : 2*baseline (∑i : I,(τ i).squares) (Fintype.card I)  ≤ 
      (SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
        ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
    apply hb.trans_eq
    rw [hcopies]
    congr 1
    unfold SourceCoordinate.Scalar.sourceRadiusConstant
    push_cast
    ring
  have hdim : 0  ≤  (d : ℝ)^(q : ℤ) := zpow_nonneg (Nat.cast_nonneg d) _
  calc
    _  ≤  2*(d : ℝ)^(q : ℤ)*baseline (∑i : I,(τ i).squares) (Fintype.card I) := h
    _ = (d : ℝ)^(q : ℤ)*(2*baseline (∑i : I,(τ i).squares) (Fintype.card I)) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left hf hdim

/-- The scalar's single final division by d restores the same d^-q gain
as the coordinate channel, without charging a d inverse per inactive root. -/
theorem normalized_actual_even_source_finite_envelope_bound {I : Type} [Fintype I]
    (q : ℕ) (hq : 0 < q) (τ : I → FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d : ℕ) (hcopies : Fintype.card I=2*q)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) (hd : 0 < d)
    (hroom : ratio (∑i : I,(τ i).squares) (Fintype.card I) E d  ≤  1/2) :
    (d : ℝ)⁻¹^(2*q)*
      (∑v : Fin (E+1),envelope (∑i : I,(τ i).squares) (Fintype.card I) q v.val d)  ≤ 
      (d : ℝ)^(-(q : ℤ))*
        (SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
          ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  have h := mul_le_mul_of_nonneg_left
    (actual_even_source_finite_envelope_bound q hq τ hshape Dv E d hcopies hDv hd hroom)
    (show 0  ≤  (d : ℝ)⁻¹^(2*q) by positivity)
  have hd0 : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have hp : (d : ℝ)⁻¹^(2*q)*(d : ℝ)^(q : ℤ)=(d : ℝ)^(-(q : ℤ)) := by
    have hi : (d : ℝ)⁻¹^(2*q)=(d : ℝ)^(-((2*q : ℕ) : ℤ)) := by
      rw [_root_.zpow_neg,_root_.zpow_natCast,inv_pow]
    rw [hi,←zpow_add₀ hd0]
    congr 1
    push_cast
    omega
  simpa only [←mul_assoc,hp] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Scalar

open MeasureTheory Polynomial
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Profile
open InitialWrapHermite HorizontalSpaceSupport GramRankOne MPInverse
open SchurSourcePhysical SourceScalar.TerminalSupport
variable {I : Type} [Fintype I]

/-- A direct join of the SAME actual signed Gaussian family to its funded
finite envelope. This supplies no family or moment estimate as a premise. -/
theorem integral_noneInverseProduct_abs_le_finite_envelope
    (τ : I → FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q d m : ℕ) (hcopies : Fintype.card I=2*q) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M) :
    |∫v : Fin m → Fin d → ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff b)) none (τ b))
      ∂gaussianSample d m|  ≤ 
      ∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        Scalar.envelope (∑b : I,(τ b).squares) (Fintype.card I) q v.val d := by
  apply (integral_noneInverseProduct_abs_le_own_profiles
    τ hshape q d m (by omega : 0 < d) hcal cutoff M hcutoff hcopies).trans
  apply Finset.sum_le_sum
  intro v hv
  have h:=scalarOwnProfileInverseMass_le_scalar_formula
    τ hshape q v.val d m (Fintype.card I*M) hcopies hd hm hcal hγ0 hγ1 cutoff M
  simpa only [Scalar.envelope,Scalar.profilePool,Scalar.rowPool] using h

/-- A genuine mixed-NONE Gaussian source moment at the ORIGINAL proper
source budget. All numerical coincidences and inactive sectors are included. -/
theorem integral_noneInverseProduct_abs_le_original_budget
    (τ : I → FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q Dv d m : ℕ) (hq : 0 < q) (hcopies : Fintype.card I=2*q)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M)
    (hroom : Scalar.ratio (∑b : I,(τ b).squares) (Fintype.card I)
      (scalarTerminalOwnExcessCap τ q M) d  ≤  1/2) :
    |∫v : Fin m → Fin d → ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff b)) none (τ b))
      ∂gaussianSample d m|  ≤ 
      (d : ℝ)^(q : ℤ)*(SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
        ((q*Dv : ℕ) : ℝ)^2)^(2*q) :=
  (integral_noneInverseProduct_abs_le_finite_envelope
    τ hshape q d m hcopies hd hm hcal hγ0 hγ1 cutoff M hcutoff).trans
    (Scalar.actual_even_source_finite_envelope_bound q hq τ hshape Dv
      (scalarTerminalOwnExcessCap τ q M) d hcopies hDv (by omega) hroom)

/-- The single final division by d gives the expected d^-q normalized
scalar moment, with one original-source radius per original factor. -/
theorem integral_normalized_noneInverseProduct_abs_le_original_budget
    (τ : I → FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q Dv d m : ℕ) (hq : 0 < q) (hcopies : Fintype.card I=2*q)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M)
    (hroom : Scalar.ratio (∑b : I,(τ b).squares) (Fintype.card I)
      (scalarTerminalOwnExcessCap τ q M) d  ≤  1/2) :
    |∫v : Fin m → Fin d → ℝ,
      (∏b : I,(d : ℝ)⁻¹*
        diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff b)) none (τ b))
      ∂gaussianSample d m|  ≤ 
      (d : ℝ)^(-(q : ℤ))*(SourceCoordinate.Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
        ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hcopies]
  rw [integral_const_mul,abs_mul,
    abs_of_nonneg (show 0  ≤  (d : ℝ)⁻¹^(2*q) by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (integral_noneInverseProduct_abs_le_finite_envelope
      τ hshape q d m hcopies hd hm hcal hγ0 hγ1 cutoff M hcutoff)
    (show 0  ≤  (d : ℝ)⁻¹^(2*q) by positivity)).trans
  exact Scalar.normalized_actual_even_source_finite_envelope_bound q hq τ hshape Dv
    (scalarTerminalOwnExcessCap τ q M) d hcopies hDv (by omega) hroom

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Profile

end
