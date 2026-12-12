import proof.polynomial.vertical.scalar.mean
import graph.horizontal.mp_signed_graph_telescope
import graph.offdiag.graph_terminal_decay

/-!
# Transport

This module collects the following parts, each in its own section:

- `stem`: The terminal sample mean of actual wrapped graph levels
- `stem_gates`: Simultaneous terminal sample means through the MP horizon
- `transport`: The inverse scalar measured in the finite graph basis
-/

/-! ## `stem` -/

section

/-! # The terminal sample mean of actual wrapped graph levels -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP DoubleHitMoments VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn HomogeneousSourceSlices HorizontalSpaceSupport
  VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

private theorem scalar_energy_smul (c : ℝ) (P : SamplePoly d m) :
    expectation d m ((c • P)^2)=c^2*expectation d m (P^2) := by
  simpa only [fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique] using
    fieldEnergy_smul c (fun _ : PUnit.{1} => P)

private theorem scalar_energy_add (P Q : SamplePoly d m) :
    expectation d m ((P+Q)^2) ≤ 2*(expectation d m (P^2)+expectation d m (Q^2)) := by
  simpa only [fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique] using
    fieldEnergy_add (fun _ : PUnit.{1} => P) (fun _ : PUnit.{1} => Q)

noncomputable def measuredTerminal (H : FramedCombination) : SamplePoly d m :=
  (d:ℝ)⁻¹ • ∑r,sourceConstraintRow r (framedPolynomial d m H)

theorem measured_terminal_slice_energy (hd : 0< d) (hm : m≤ d^2) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ)
    (hk : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d N) :
    expectation d m ((measuredTerminal H)^2) ≤
      (1024*(N+2:ℝ)^2/d)*fieldEnergy (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) := by
  let K := framedPolynomial d m H
  let F := fun ij : Fin d × Fin d => K ij.1 ij.2
  let X := unweightedDoubleCreation K
  let Y := ∑ r,sourceDoubleDerivativeRow r K
  let Z := ∑ r,mixedCoordinates K r
  let e := fieldEnergy F
  let a := (N+2:ℝ)^2
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have he : 0≤ e := fieldEnergy_nonneg _
  have ha : 0≤ a := sq_nonneg _
  have hN : (N+1:ℝ)^2≤ a := by dsimp only [a];gcongr;linarith
  have hx : expectation d m (X^2) ≤ (64*a/(d:ℝ)^2)*(m:ℝ)*e := unweightedDoubleCreation_energy hd N K hk
  have hy : expectation d m (Y^2) ≤ (d:ℝ)^2*(4*(d:ℝ)*(N+1:ℝ))^2*e :=
    framed_hessian_energy_le hd H hr N hk
  have hz : expectation d m (Z^2) ≤ (m:ℝ)*(128*(N+1:ℝ)^2/d*e) := by
    have hs := fieldEnergy_sum (fun r (_ : PUnit.{1}) => mixedCoordinates K r)
    simp only [fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique,Fintype.card_fin] at hs
    have hv := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd N F (fun ij => hk _ _) 1
    simp only [Nat.cast_one,pow_one,mul_one] at hv
    rw [hilbertEnergyPolynomial,map_sum] at hv
    exact hs.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  let G := a/(d:ℝ)*e
  have hx' : expectation d m (((d:ℝ)⁻¹ • X)^2) ≤ 64*G := by
    rw [scalar_energy_smul]
    apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    calc _ ≤ ((d:ℝ)⁻¹)^2*((64*a/(d:ℝ)^2)*(d:ℝ)^2*e) := by gcongr
         _ = (64*a/(d:ℝ)^2)*e := by field_simp
         _ ≤ (64*a/(d:ℝ))*e := by gcongr; nlinarith only [mul_le_mul_of_nonneg_left hd1 hd0.le]
         _ = _ := by dsimp only [G];ring
  have hy' : expectation d m ((((d:ℝ)⁻¹)^3 • Y)^2) ≤ 16*G := by
    rw [scalar_energy_smul]
    apply (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans
    calc _ = 16*(N+1:ℝ)^2/(d:ℝ)^2*e := by field_simp;ring
         _ ≤ (16*a/(d:ℝ))*e := by gcongr; nlinarith only [mul_le_mul_of_nonneg_left hd1 hd0.le]
         _ = _ := by dsimp only [G];ring
  have hz' : expectation d m (((d:ℝ)⁻¹ • Z)^2) ≤ 128*G := by
    rw [scalar_energy_smul]
    apply (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans
    calc _ ≤ ((d:ℝ)⁻¹)^2*((d:ℝ)^2*(128*a/(d:ℝ)*e)) := by gcongr
         _ = _ := by dsimp only [G];field_simp
  have hEq : measuredTerminal (d:=d) (m:=m) H=
      ((d:ℝ)⁻¹ • X+((d:ℝ)⁻¹)^3 • Y)+(d:ℝ)⁻¹ • Z := by
    simp only [measuredTerminal,constraint_row_eq_pure_add_mixed _ (framedPolynomial_diagonal_zero H),
      pureCoordinates,Finset.sum_add_distrib,←Finset.smul_sum,smul_add,smul_smul,
      unweightedDoubleCreation,X,Y,Z,K,show ((d:ℝ)⁻¹)^3=(d:ℝ)⁻¹*((d:ℝ)⁻¹)^2 by ring]
  rw [hEq]
  apply (scalar_energy_add _ _).trans
  have hxy := scalar_energy_add ((d:ℝ)⁻¹ • X) (((d:ℝ)⁻¹)^3 • Y)
  have hg : 0≤ G := by dsimp only [G];positivity
  change _≤1024*a/(d:ℝ)*e
  rw [show 1024*a/(d:ℝ)*e=1024*G by dsimp only [G];ring]
  linarith only [hxy,hx',hy',hz',hg]

/-- The estimate holds for the empty depth and every positive stem depth, without
an independence assumption between the graph and its terminal sample. -/
theorem measured_terminal_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    expectation d m ((measuredTerminal (sourceMap H p))^2) ≤
      (V+1:ℝ)^2*(2048*(4*(V+T+2:ℝ))^2*(D+1:ℝ)^2*B^2) := by
  intro H V
  let M := 2048*(4*(V+T+2:ℝ))^2*(D+1:ℝ)^2*B^2
  let A (X : FramedCombination) (_ : PUnit.{1}) := measuredTerminal (d:=d) (m:=m) (sourceMap X p)
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsli (n : Fin (V+1)) : fieldEnergy (A (framedSquareSlice H n.val))≤ M := by
    let X := framedSquareSlice H n.val
    let Y := sourceMap X p
    let K := framedPolynomial d m Y
    let N := 4*(n.val+sourceDepthCost p)
    have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro i hi a;split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K,X,Y,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hr := sourceMap_degreeFourRows X (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
    have hh := measured_terminal_slice_energy hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)
    simp only [fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique,A]
    apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
    have hn : (N+2:ℝ)≤4*(V+T+2:ℝ) := by
      exact_mod_cast (show N+2≤4*(V+T+2) by dsimp only [N];omega)
    calc _ ≤ (1024*(4*(V+T+2:ℝ))^2/d)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
         _ = M := by dsimp only [M];field_simp;ring
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V hV
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,measuredTerminal,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum,Finset.smul_sum]
    rw [Finset.sum_comm]
  have he : expectation d m ((measuredTerminal (sourceMap H p))^2)=fieldEnergy (A H) := by
    simp only [A,fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique]
  rw [he,hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => A (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsli n)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `stem_gates` -/

section

/-! # Simultaneous terminal sample means through the MP horizon -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  GaussianPolynomialEnergy MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect
  FreshBoundaryCovariance HorizontalMPEvolution HorizontalSpaceSupport

local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem measuredTerminal_eval {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (measuredTerminal H)=
      sampleAverage (d:=d) (constraintMap v (evaluateFramed v H)) := by
  have he : evalPolyMatrix (fun rc : Fin m × Fin d => v rc.1 rc.2) (framedPolynomial d m H)=evaluateFramed v H := by
    ext i j
    exact framedPolynomial_eval H v i j
  simp only [measuredTerminal,MvPolynomial.smul_eval,map_sum,sourceConstraintRow_eval,he,sampleAverage,
    dotProduct,Pi.one_apply,one_mul,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 750000 in
/-- The same sample measures each proper stem, including the original depth-zero graph. -/
theorem measured_stem_gates {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ Horizon d, |sampleAverage (d:=d) (constraintMap v
        (evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j))))|≤(K d:ℝ)^6) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A : ℝ := C^2*(2048*(4*C)^2*15^2*5^2)
  have hlim := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp
    polynomialDegree.tendsto_degree).const_mul (2*A)
  simp only [Function.comp_def,mul_zero] at hlim
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)] with d hg hc hv hk hcap hd
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let k : ℝ := K d
  let N := Horizon d
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let E (j : ℕ) (v : Fin (m d) → Fin d → ℝ) :=
    (MvPolynomial.eval (fun rc => v rc.1 rc.2) (measuredTerminal (sourceMap H (boundarySourceDepth j))))^2
  let μ := gaussianSample d (m d)
  have hcap' : N≤ K d := hcap.2.2
  obtain ⟨hD,hN,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap'
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
  have hm : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hI (j : ℕ) : Integrable (E j) μ := by
    convert integrable_eval (d:=d) (m:=m d) ((measuredTerminal (sourceMap H (boundarySourceDepth j)))^2) using 1
    funext v;exact (map_pow _ _ _).symm
  have hE (j : Fin (N+1)) : (∫v,E j.val v ∂μ)≤ A*k^10 := by
    have hp : sourceDepthCost (boundarySourceDepth j.val)≤ N+1 := by
      have he : sourceDepthCost (boundarySourceDepth j.val)=j.val := by cases j.val <;> rfl
      rw [he];omega
    have hh := measured_terminal_energy (T:=N) (D:=D) hd hm (γ:=aspect d (m d)) (by linarith only [hg.1])
      (by linarith only [hg.2]) (by unfold aspect;apply le_of_eq;ring) f (retained_support_proper _ _ _ _ hc)
      (retained_support_cost _ _ _ _) hv (activationCoefficients (K d)) (activationCoefficients_abs_le _) (boundarySourceDepth j.val) hp
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow] at hh
    apply hh.trans
    change (V+1:ℝ)^2*(2048*(4*(V+N+2:ℝ))^2*(D+1:ℝ)^2*5^2)≤_
    calc _ ≤ (C*k^2)^2*(2048*(4*(C*k^2))^2*(15*k)^2*5^2) := by gcongr
         _ = _ := by dsimp only [A];ring
  let U := fun v : Fin (m d) → Fin d → ℝ => ∑j : Fin (N+1),E j.val v
  have huI : Integrable U μ := integrable_finsetSum _ (fun j _ => hI j.val)
  have hM : (∫v,U v ∂μ)≤(2*k)*(A*k^10) := by
    rw [show (∫v,U v ∂μ)=_ from integral_finsetSum _ (fun (j : Fin (N+1)) _ => hI j.val)]
    apply (Finset.sum_le_sum (fun j _ => hE j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hN (by dsimp only [A];positivity)
  have htail := (huI.div_const (k^12)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (pow_nonneg hk0.le _))
    (s:={v | k^12< U v}) (fun _ h => (one_le_div (pow_pos hk0 _)).mpr (le_of_lt h))
  apply (measure_mono (t:={v | k^12< U v}) (fun v hv => ?_)).trans (htail.trans ?_)
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hM (by positivity)).trans_eq
    change _=2*A*k⁻¹
    field_simp

  · exact lt_of_not_ge (fun h => hv fun j hj => by
      change j≤ N at hj
      let z : Fin (N+1) := ⟨j,by omega⟩
      have hh := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (N+1) => E j.val v)
        (fun i _ => sq_nonneg _) (Finset.mem_univ z)).trans h
      apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hk0.le 6)).mp
      simpa only [sq_abs,←pow_mul,←measuredTerminal_eval] using hh)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `transport` -/

section

/-! # The inverse scalar measured in the finite graph basis -/

open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  HorizontalMPEvolution CompressedLiftGram PolynomialDiagonal MPInverse MPForcedRecurrence
  WrapTelescope VerticalLongFiniteCoefficients FreshBoundaryCovariance

variable {d m : ℕ}

private noncomputable def modeFunctional (v : Fin m → Fin d → ℝ) (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (X : Mat d) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (ℓ.comp (constraintMap v)) (aeval (offdiagLiftConstraint v) p X)
  map_add' p q := by simp only [map_add,LinearMap.add_apply]
  map_smul' c p := by simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]

private theorem inverse_of_graph_modes (γ : ℝ) (L : ℕ) (F : ℝ[X] →ₗ[ℝ] ℝ) {U : ℝ}
    (hU : 0≤ U) (hf : ∀n≤ L,|F (mpGraphPolynomial γ n)|≤ U) :
    |F (mpInversePolynomial γ L)|≤(L+1:ℝ)^2*U := by
  have hs (j : ℕ) (hj : j≤ L) : |F (signedOrthogonalMode γ j)|≤(L+1:ℝ)*U := by
    rw [←sum_signedGraphMode_eq_signedOrthogonal,map_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine le_trans (b:=∑_n∈Finset.range (j+1),U) (Finset.sum_le_sum (fun n hn => ?_)) ?_
    · simp only [signedGraphMode,map_smul,smul_eq_mul,abs_mul,abs_neg_one_pow,one_mul]
      exact hf n (by have h := Finset.mem_range.mp hn;omega)
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      gcongr
  rw [mpInversePolynomial,map_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑_j∈Finset.range (L+1),(L+1:ℝ)*U) (Finset.sum_le_sum (fun j hj => ?_)) ?_
  · rw [←signedOrthogonalMode_eq_polynomial_sign]
    exact hs j (by have h := Finset.mem_range.mp hj;omega)
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

private theorem framed_offdiag (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (evaluateFramed v H)=evaluateFramed v H := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
    Matrix.smul_apply,FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]

private theorem error_offdiag (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (T : ℕ)
    (hm : ∀ τ ∈ H.support, τ.squares + T ≤ m) :
    offdiagProjection d (horizontalInitialLiftError H v)=horizontalInitialLiftError H v ∧
      ∀j< T,offdiagProjection d (horizontalMPError H v γ j)=horizontalMPError H v γ j := by
  let O := offdiagProjection d
  let L := offdiagLiftConstraint v
  let X := evaluateFramed v H
  let g := horizontalStem H v
  have hx : O X=X := framed_offdiag H v
  have hg (n : ℕ) : O (g n)=g n := by
    dsimp only [g];rw [←evaluate_sourceMap_some];exact framed_offdiag _ v
  have hl (M : Mat d) : O (L M)=L M := JacobiKernel.offdiagLiftConstraint_offDiag v M
  have h₀ := horizontalStem_zero H v γ hH (fun τ hτ => (Nat.le_add_right ..).trans (hm τ hτ)) hcal
  change g 0=L X-γ • X+horizontalInitialLiftError H v at h₀
  have hi := congrArg O h₀
  simp only [hg,map_add,map_sub,map_smul,hl,hx] at hi
  refine ⟨add_left_cancel (hi.symm.trans h₀),?_⟩
  intro j hj
  have hstep := horizontalStem_forcing_eq H v γ hH hcal T j hm hj
  have hF : O (forcing γ L g j)=forcing γ L g j := by
    cases j <;> simp only [forcing,shiftedOperator,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_add,map_smul,hg,hl]
  change forcing γ L g j=if j=0 then -γ • X+horizontalMPError H v γ j else horizontalMPError H v γ j at hstep
  rw [hstep] at hF
  split_ifs at hF
  · simp only [map_add,map_smul,hx] at hF
    exact add_left_cancel hF
  · exact hF

/-- A scalar test bounded by the Euclidean norm can be transported through the
whole finite inverse using the actual stem measurements and forcing energies. -/
theorem inverse_functional_of_raw_inputs (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hℓ : ∀w,|ℓ w|≤ euclidean w) (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (hγ : 1/4≤γ) (hu : γ≤3/4)
    (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (T : ℕ) (hm : ∀ τ ∈ H.support, τ.squares + T ≤ m) {U : ℝ} (hU : 0≤ U)
    (hs : ∀j≤ T,|ℓ (constraintMap v (evaluateFramed v (sourceMap H (boundarySourceDepth j))))|≤ U)
    (hi : frobInner (horizontalInitialLiftError H v) (horizontalInitialLiftError H v)≤ U^2)
    (hE : ∀j< T,frobInner (horizontalMPError H v γ j) (horizontalMPError H v γ j)≤ U^2) :
    |ℓ (directSourceWeight H (mpInversePolynomial γ T) v)| ≤
      5*(T+2:ℝ)^4*U := by
  let X := evaluateFramed v H
  let L := offdiagLiftConstraint v
  let A := ℓ.comp (constraintMap v)
  let F := modeFunctional v ℓ X
  let Q := (T+1:ℝ)
  have hQ : 1≤ Q := by dsimp only [Q];linarith only [Nat.cast_nonneg (α:=ℝ) T]
  have h0 : 0≤ Q := zero_le_one.trans hQ
  obtain ⟨hio,heo⟩ := error_offdiag H v γ hH hcal T hm
  have hprop (n : ℕ) (hn : n≤ T) (Y : Mat d) (hYo : offdiagProjection d Y=Y)
      (hY : frobInner Y Y≤ U^2) : |A (propagator γ L n Y)|≤2*Q*U := by
    have hR := constraintMap_energy_le_frob_of_mp_window v hγ hu hw Y hYo
    have hY' : euclidean (constraintMap v Y)≤2*U := by
      apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
      rw [euclidean_sq]
      linarith only [hR,hY]
    have hP : ‖aeval (offdiagGram v) (mpOrthogonal γ n)‖≤ Q := by
      apply (MPInsertion.norm_aeval_mpOrthogonal_le_of_mp_window hγ hu hw n).trans
      apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by norm_num : (0:ℝ)≤15/16) (by norm_num))).trans
      dsimp only [Q];exact_mod_cast (show n+1≤ T+1 by omega)
    rw [propagator_eq_aeval]
    change |ℓ (constraintMap v (aeval (offdiagLiftConstraint v) (mpOrthogonal γ n) Y))|≤_
    rw [constraintMap_matrix_polynomial_intertwine]
    apply (hℓ _).trans ((euclidean_mulVec _ _).trans ?_)
    exact (mul_le_mul hP hY' (euclidean_nonneg _) h0).trans_eq (by ring)
  have hmode (n : ℕ) (hn : n≤ T) : |F (mpGraphPolynomial γ n)|≤(1+2*Q^2)*U := by
    cases n with
    | zero =>
      have hb := hs 0 (by omega)
      simp only [boundarySourceDepth,sourceMap_none] at hb
      change |A (X)|≤_ at hb
      simp only [F,mpGraphPolynomial_zero,modeFunctional,LinearMap.coe_mk,AddHom.coe_mk,map_one,Module.End.one_apply]
      change |A X|≤_
      exact hb.trans (by nlinarith only [mul_nonneg (sq_nonneg Q) hU])
    | succ j =>
      have hstem := hs (j+1) hn
      change |ℓ (constraintMap v (evaluateFramed v (sourceMap H (some j))))|≤ U at hstem
      rw [evaluate_sourceMap_some] at hstem
      change |A (horizontalStem H v j)|≤ U at hstem
      have hgraph := horizontalStem_eq_graphPolynomial_add_response H v γ hH hcal j (fun τ hτ => (by have h := hm τ hτ;omega))
      have heq := congrArg A hgraph
      simp only [map_add] at heq
      have hres : |A (response γ L (horizontalMPError H v γ) j)|≤(j:ℝ)*(2*Q*U) := by
        rw [response,map_sum]
        apply (Finset.abs_sum_le_sum_abs ..).trans
        refine le_trans (b:=∑_r∈Finset.range j,2*Q*U) (Finset.sum_le_sum (fun r hr => ?_)) (by simp)
        have hrj := Finset.mem_range.mp hr
        rw [show j-r=(j-r-1)+1 by omega,impulse_succ]
        exact hprop _ (by omega) _ (heo _ (by omega)) (hE _ (by omega))
      have hi' := hprop j (by omega) _ hio hi
      change A (horizontalStem H v j)=F (mpGraphPolynomial γ (j+1))+A (propagator γ L j (horizontalInitialLiftError H v))+A (response γ L (horizontalMPError H v γ) j) at heq
      rw [show F (mpGraphPolynomial γ (j+1))=A (horizontalStem H v j)-A (response γ L (horizontalMPError H v γ) j)-A (propagator γ L j (horizontalInitialLiftError H v)) by linarith only [heq]]
      have h1 := abs_sub (A (horizontalStem H v j)-A (response γ L (horizontalMPError H v γ) j)) (A (propagator γ L j (horizontalInitialLiftError H v)))
      have h2 := abs_sub (A (horizontalStem H v j)) (A (response γ L (horizontalMPError H v γ) j))
      have hj : (j:ℝ)+1≤ Q := by dsimp only [Q];exact_mod_cast (show j+1≤ T+1 by omega)
      nlinarith only [h1,h2,hstem,hres,hi',mul_le_mul_of_nonneg_right hj (show 0≤2*Q*U by positivity)]
  have h := inverse_of_graph_modes γ T F (by positivity : 0≤(1+2*Q^2)*U) hmode
  change |ℓ ((aeval (offdiagGram v) (mpInversePolynomial γ T))*ᵥconstraintMap v X)|≤_
  rw [←constraintMap_matrix_polynomial_intertwine]
  apply h.trans
  change Q^2*((1+2*Q^2)*U)≤_
  have h2 : Q^2≤ Q^4 := by simpa using pow_le_pow_right₀ hQ (by decide : 2≤4)
  have h4 : Q^4≤(T+2:ℝ)^4 := by dsimp only [Q];gcongr;linarith
  nlinarith only [mul_le_mul_of_nonneg_right h2 hU,mul_le_mul_of_nonneg_right h4 hU,
    mul_nonneg (pow_nonneg h0 4) hU]


/-- The complete finite inverse scalar is controlled by the sample means of the
actual proper stems and the Frobenius energies of the true recurrence errors. -/
theorem inverse_scalar_of_raw_inputs (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hd : 0< d) (hm' : m≤ d^2) (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (hγ : 1/4≤γ) (hu : γ≤3/4)
    (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (T : ℕ) (hm : ∀ τ ∈ H.support, τ.squares + T ≤ m) {U : ℝ} (hU : 0≤ U)
    (hs : ∀j≤ T,|sampleAverage (d:=d) (constraintMap v (evaluateFramed v (sourceMap H (boundarySourceDepth j))))|≤ U)
    (hi : frobInner (horizontalInitialLiftError H v) (horizontalInitialLiftError H v)≤ U^2)
    (hE : ∀j< T,frobInner (horizontalMPError H v γ j) (horizontalMPError H v γ j)≤ U^2) :
    |sampleAverage (d:=d) (directSourceWeight H (mpInversePolynomial γ T) v)| ≤
      5*(T+2:ℝ)^4*U := by
  let ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ := {
    toFun := sampleAverage (d:=d)
    map_add' := fun x y => by simp [sampleAverage,dotProduct_add,add_div]
    map_smul' := fun a x => by simp [sampleAverage,dotProduct_smul,smul_eq_mul,mul_div_assoc] }
  exact inverse_functional_of_raw_inputs H v γ ℓ (mean_abs_le_energy hd hm') hH hcal hγ hu hw T hm hU hs hi hE

end EllipsoidFitting.Quantitative.polynomialWitness

end
