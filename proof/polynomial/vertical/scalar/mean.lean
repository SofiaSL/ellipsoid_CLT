import graph.polynomial.vertical.wrap_hessian
import proof.polynomial.vertical.derivative
import graph.vertical.initial.boundary.gradient
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.column.response

/-!
# Mean

This module collects the following parts, each in its own section:

- `terminal`: The terminal quadratic sample tested against the proper horizontal source
- `hessian`: Orthogonality of the terminal row Hessians of quartic graph fields
- `terminal_gates`: Energy gates for the constant sample receiver
- `mean`: The nonconstant MP part of the direct scalar receiver
-/

/-! ## `terminal` -/

section

/-! # The terminal quadratic sample tested against the proper horizontal source -/

open Matrix MeasureTheory Polynomial Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalTailVariance VerticalLongFiniteCoefficients MPInsertion.GaussianIBP GaussianCreationMoment
  GaussianPolynomialEnergy GaussianMehler DoubleHitMoments FreshBoundaryCovariance
  CompressedLiftGram HorizontalMPEvolution MPInverse WrapTelescope

noncomputable def normalizedCreationTerminal {d m : ℕ} (H : FramedCombination) : SamplePoly d m :=
  (d:ℝ)⁻¹ • unweightedDoubleCreation (framedPolynomial d m H)

private theorem normalizedTerminal_sum {d m : ℕ} {ι : Type*} (s : Finset ι) (H : ι → FramedCombination) :
    normalizedCreationTerminal (d:=d) (m:=m) (∑i∈s,H i)=∑i∈s,normalizedCreationTerminal (d:=d) (m:=m) (H i) := by
  simp only [normalizedCreationTerminal,unweightedDoubleCreation,framedPolynomial,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Its normalized squared moment has a full inverse dimension after summing
both boundary creations over the actual terminal row. -/
theorem normalizedCreationTerminal_energy {d m D S : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    expectation d m ((normalizedCreationTerminal H)^2) ≤
      128*(V+1:ℝ)^2*(4*V+2:ℝ)^2*(D+1:ℝ)^2*B^2/(d:ℝ) := by
  intro H V
  let K := fun (X : FramedCombination) (ij : Fin d × Fin d) => framedPolynomial d m X ij.1 ij.2
  let P := fun X (_ : PUnit.{1}) => normalizedCreationTerminal (d:=d) (m:=m) X
  let M := 128*(4*V+2:ℝ)^2*(D+1:ℝ)^2*B^2/(d:ℝ)
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hg := horizontalSpace_support hH
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hslice (n : Fin (V+1)) : fieldEnergy (P (framedSquareSlice H n)) ≤ M := by
    let X := framedSquareSlice H n
    have hK (i j : Fin d) : framedPolynomial d m X i j ∈ chaosSubmodule d (4*n.val) := by
      simpa only [X,sourceMap_none,sourceDepthCost,Nat.add_zero] using
        sourceMap_squareSlice_chaos (d:=d) (m:=m) H hg n none i j
    have hsource : fieldEnergy (K X) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy_decay (D:=D) hd hγ hcal f hf hm b hb none
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro j hj a; split <;> norm_num)
      have he' : (∫ v : Fin m → Fin d → ℝ, frobInner (evaluateFramed v (sourceMap X none))
          (evaluateFramed v (sourceMap X none)) ∂gaussianSample d m) ≤ 2*(D+1:ℝ)^2*B^2*d := by
        dsimp only [X,H];simp_rw [source_slice_level];simpa using he
      change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (K X)) ∂gaussianSample d m) ≤ _
      simpa only [hilbertEnergyPolynomial,map_sum,map_pow,K,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,sourceMap_none] using he'
    have hh := unweightedDoubleCreation_energy hd (4*n.val) (framedPolynomial d m X) hK
    have hn : (n.val:ℝ)≤ V := by exact_mod_cast (by omega : n.val≤ V)
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    have hm'' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
    have hc : (4*n.val+2:ℝ)^2 ≤ (4*V+2:ℝ)^2 := by gcongr
    have hsrc := fieldEnergy_nonneg (K X)
    change fieldEnergy (fun _ : PUnit.{1} => (d:ℝ)⁻¹ • unweightedDoubleCreation (framedPolynomial d m X))≤ M
    rw [fieldEnergy_smul]
    simp only [fieldEnergy,hilbertEnergyPolynomial,Fintype.sum_unique]
    dsimp only [M]
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    push_cast
    calc
      _ ≤ ((d:ℝ)⁻¹)^2*(64*(4*V+2:ℝ)^2/(d:ℝ)^2*(d:ℝ)^2*(2*(D+1:ℝ)^2*B^2*d)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul _ hsource hsrc (by positivity)
        exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)) hm'' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp;ring
  have hsum : P H=fun x => ∑ n : Fin (V+1),P (framedSquareSlice H n) x := by
    funext x
    rw [Fin.sum_univ_eq_sum_range (fun n => P (framedSquareSlice H n) x)]
    change normalizedCreationTerminal H = _
    rw [←normalizedTerminal_sum,sum_framedSquareSlice H V hV]
  change expectation d m ((normalizedCreationTerminal H)^2)≤_
  have he : expectation d m ((normalizedCreationTerminal H)^2)=fieldEnergy (P H) := by simp [fieldEnergy,hilbertEnergyPolynomial,P]
  rw [he,hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => P (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hslice n) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `hessian` -/

section

/-! # Orthogonality of the terminal row Hessians of quartic graph fields -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- A derivative in another sample row commutes with the row number operator. -/
theorem pderiv_other_rowNumber (r s : Fin m) (hrs : r≠s) (a : Fin d) (P : SamplePoly d m) :
    MvPolynomial.pderiv (s,a) (rowNumberOperator r P)=
      rowNumberOperator r (MvPolynomial.pderiv (s,a) P) := by
  unfold rowNumberOperator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hba : (r,b)≠(s,a) := fun h => hrs (congrArg Prod.fst h)
  rw [map_sub,Derivation.map_smul,MvPolynomial.pderiv_mul,
    pderiv_comm (s,a) (r,b) P,pderiv_comm (s,a) (r,b) (MvPolynomial.pderiv (r,b) P),
    pderiv_comm (s,a) (r,b) P,MvPolynomial.pderiv_X]
  simp [hba]

private theorem framed_rowNumber_twice (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (r : Fin m) (a b : Fin d) :
    rowNumberOperator r (rowNumberOperator r (framedPolynomial d m H a b))=
      (4:ℝ) • rowNumberOperator r (framedPolynomial d m H a b) := by
  have h := signedOccupiedSourceMatrix_row_degree H hrow r a b
  rw [signedOccupiedSourceMatrix_eq_quarter_rowNumber H hrow r] at h
  simp only [Matrix.smul_apply,rowNumberPolyMatrix_apply,rowNumberOperator_smul] at h
  linear_combination (norm:=module) (4:ℝ) • h

private theorem framed_self_hessian_degree (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r : Fin m) :
    rowNumberOperator r (sourceDoubleDerivativeRow r (framedPolynomial d m H))=
      (2:ℝ) • sourceDoubleDerivativeRow r (framedPolynomial d m H) := by
  have ha (a b : Fin d) :
      rowNumberOperator r (MvPolynomial.pderiv (r,b) (framedPolynomial d m H a b))=
        (3:ℝ) • MvPolynomial.pderiv (r,b) (framedPolynomial d m H a b) := by
    have hz := freshSourceLinear_framed_derivative_zero (d:=d) H hrow r b a b
    rw [freshSourceLinear_framed_eq_source_sub_occupied H hrow r,Matrix.sub_apply,map_sub] at hz
    rw [sub_eq_zero.mp hz]
    simpa only [show (4:ℝ)-1=3 by norm_num] using
      rowNumber_pderiv_eigenvector r _ 4 (signedOccupiedSourceMatrix_row_degree H hrow r a b) b
  simp only [sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simpa only [show (3:ℝ)-1=2 by norm_num] using
    rowNumber_pderiv_eigenvector r _ 3 (ha a b) a

private theorem framed_other_hessian_degrees (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r s : Fin m) (hrs : r≠s) :
    let Y := sourceDoubleDerivativeRow s (framedPolynomial d m H)
    rowNumberOperator r (rowNumberOperator r Y)=(4:ℝ) • rowNumberOperator r Y := by
  intro Y
  simp only [Y,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,rowNumberOperator_sum,
    ←pderiv_other_rowNumber r s hrs,framed_rowNumber_twice H hrow,Derivation.map_smul,Finset.smul_sum]

/-- Different terminal Hessians have Gaussian inner product zero. In the
first receiver row the first field has degree two and the second has degrees zero and four. -/
theorem framed_hessian_orthogonal (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (r s : Fin m) (hrs : r≠s) :
    expectation d m (sourceDoubleDerivativeRow r (framedPolynomial d m H)*
      sourceDoubleDerivativeRow s (framedPolynomial d m H))=0 := by
  let X := sourceDoubleDerivativeRow r (framedPolynomial d m H)
  let Y := sourceDoubleDerivativeRow s (framedPolynomial d m H)
  have hx : rowNumberOperator r X=(2:ℝ) • X := framed_self_hessian_degree H hrow r
  have hy : rowNumberOperator r (rowNumberOperator r Y)=(4:ℝ) • rowNumberOperator r Y :=
    framed_other_hessian_degrees H hrow r s hrs
  have h1 := expectation_rowNumber_mul r X Y
  have h2 := expectation_rowNumber_mul r X (rowNumberOperator r Y)
  rw [hx,smul_mul_assoc,map_smul] at h1
  rw [hx,smul_mul_assoc,map_smul,hy,mul_smul_comm,map_smul] at h2
  simp only [smul_eq_mul] at h1 h2
  change expectation d m (X*Y)=0
  linarith only [h1,h2]

theorem framed_hessian_sum_energy (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows) :
    expectation d m ((∑r,sourceDoubleDerivativeRow r (framedPolynomial d m H))^2)=
      ∑r,expectation d m ((sourceDoubleDerivativeRow r (framedPolynomial d m H))^2) := by
  let X (r : Fin m) := sourceDoubleDerivativeRow r (framedPolynomial d m H)
  change expectation d m ((∑r,X r)^2)=∑r,expectation d m ((X r)^2)
  rw [pow_two,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum,map_sum,pow_two]
  exact Finset.sum_eq_single r (fun s _ hsr => framed_hessian_orthogonal H hrow r s hsr.symm) (by simp)

private theorem compressed_hessians_le (K : PolyMat (Fin m × Fin d) d) (v : Fin m → Fin d → ℝ) :
    let F := fun ij : Fin d × Fin d => K ij.1 ij.2
    let ev := MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2)
    (∑r, (ev (sourceDoubleDerivativeRow r K))^2) ≤
      (d:ℝ)^2*ev (hilbertEnergyPolynomial (gradientFamily (gradientFamily F))) := by
  intro F ev
  let g (z : Fin m × (Fin d × Fin d)) := ev (MvPolynomial.pderiv (z.1,z.2.1)
    (MvPolynomial.pderiv (z.1,z.2.2) (F z.2)))
  have hcs (r : Fin m) : (ev (sourceDoubleDerivativeRow r K))^2 ≤
      (d:ℝ)^2*∑ij : Fin d × Fin d,(g (r,ij))^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) (fun ij => g (r,ij)) (fun _ => (1:ℝ))
    rw [mul_comm ((d:ℝ)^2)]
    simpa only [g,F,ev,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
      mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,mul_one,pow_two,Fintype.sum_prod_type] using h
  let emb : (Fin m × (Fin d × Fin d)) ↪ ((Fin m × Fin d) × ((Fin m × Fin d) × (Fin d × Fin d))) :=
    ⟨fun z => ((z.1,z.2.1),((z.1,z.2.2),z.2)),fun _ _ h => by
      exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.2) h)⟩
  let f := fun z => (ev (gradientFamily (gradientFamily F) z))^2
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map emb))
    (f:=f) (fun z _ _ => sq_nonneg _)
  rw [Finset.sum_map] at hh
  change (∑z : Fin m × (Fin d × Fin d),g z ^ 2) ≤ ∑z, f z at hh
  apply (Finset.sum_le_sum (fun r _ => hcs r)).trans
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [f,ev,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type] using hh

/-- Summed terminal Hessians cost two global gradients and the two physical
coordinate sums. Orthogonality removes the otherwise spurious sample-count factor. -/
theorem framed_hessian_energy_le (hd : 0< d) (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (D : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d D) :
    let K := framedPolynomial d m H
    let F := fun ij : Fin d × Fin d => K ij.1 ij.2
    expectation d m ((∑r,sourceDoubleDerivativeRow r K)^2) ≤
      (d:ℝ)^2*(4*(d:ℝ)*(D+1:ℝ))^2*expectation d m (hilbertEnergyPolynomial F) := by
  intro K F
  let G := gradientFamily F
  have hF (ij : Fin d × Fin d) : F ij∈chaosSubmodule d D := hK _ _
  have hG := gradientFamily_mem_chaos D F hF
  have hg := gradient_chaos_moment_le hd D F hF 1
  have hh := gradient_chaos_moment_le hd (D-1) G hG 1
  simp only [pow_one] at hg hh
  rw [←hilbertEnergy_gradientFamily] at hg hh
  have he : ∑r : Fin m,expectation d m ((sourceDoubleDerivativeRow r K)^2) ≤
      (d:ℝ)^2*expectation d m (hilbertEnergyPolynomial (gradientFamily G)) := by
    rw [←map_sum,←smul_eq_mul,←map_smul]
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simpa only [map_sum,map_pow,MvPolynomial.smul_eval,smul_eq_mul] using compressed_hessians_le K v
  have hi : 0≤ expectation d m (hilbertEnergyPolynomial G) := by
    apply expectation_nonneg
    intro v
    simp only [hilbertEnergyPolynomial,map_sum,map_pow]
    positivity
  have hc : 4*(d:ℝ)*((D-1:ℕ)+1:ℝ) ≤ 4*(d:ℝ)*(D+1:ℝ) := by gcongr;omega
  have hgg : expectation d m (hilbertEnergyPolynomial (gradientFamily G)) ≤
      (4*(d:ℝ)*(D+1:ℝ))^2*expectation d m (hilbertEnergyPolynomial F) := by
    apply (hh.trans (mul_le_mul_of_nonneg_right hc hi)).trans
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
  change expectation d m ((∑r,sourceDoubleDerivativeRow r (framedPolynomial d m H))^2) ≤ _
  rw [framed_hessian_sum_energy H hrow]
  exact he.trans ((mul_le_mul_of_nonneg_left hgg (sq_nonneg _)).trans_eq (by ring))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `terminal_gates` -/

section

/-! # Energy gates for the constant sample receiver -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  CompressedLiftGram PolynomialDiagonal GaussianPolynomialEnergy HorizontalSpaceSupport MPInsertion.GaussianIBP

local notation "K" => polynomialDegree

noncomputable def terminalValue {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℝ :=
  MvPolynomial.eval (fun rc => v rc.1 rc.2) (normalizedCreationTerminal H)

set_option maxHeartbeats 650000 in
/-- These gates compare the true terminal creation and derivative before or after the
MP polynomial with the same polynomial degree budget on either Gaussian sample. -/
theorem scalar_terminal_gates {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |terminalValue (horizontalSource c d) v|≤(K d:ℝ)^6 ∧
        euclidean (sourceDerivativeInitialCoordinates (horizontalSource c d) v)≤(K d:ℝ)^6) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+2
  let A : ℝ := 256*C^2*(4*C)^2*15^2*5^2
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp polynomialDegree.tendsto_degree)).const_mul (2*A)
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le)
  filter_upwards [ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg h1 hvar hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let E := fun v : Fin (m d) → Fin d → ℝ => (terminalValue H v)^2 + ∑r,(sourceDerivativeInitialCoordinates H v r)^2
  have hk' : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
  have hm' : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k];push_cast;linarith
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ)≤ polynomialSizeCutoff*k+1 at hS
  have hV : (V:ℝ)+1≤ C*k^2 := by
    have h₁ : (D:ℝ)≤15*k := by linarith
    have h₂ : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
    dsimp only [V,C];push_cast
    nlinarith only [mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity : 0≤15*k),one_le_pow₀ hk' (n:=2)]
  have hz : 4*(V:ℝ)+2≤(4*C)*k^2 := by linarith only [hV]
  have hz' : 4*(V:ℝ)+1≤(4*C)*k^2 := by linarith only [hV]
  have hf := retained_support_proper (c d) (K d) D S h1
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (K d)) D f hf
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hγ : 0≤γ := by dsimp [γ,aspect];positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];apply le_of_eq;ring
  have ht : (∫v,(terminalValue H v)^2 ∂μ)≤ A*k^10 := by
    have hterm := normalizedCreationTerminal_energy (D:=D) hd hm' hγ hcal f hf (retained_support_cost _ _ _ _) hvar
      (activationCoefficients (K d)) (activationCoefficients_abs_le _)
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow] at hterm
    apply hterm.trans
    change 128*(V+1:ℝ)^2*(4*V+2:ℝ)^2*(D+1:ℝ)^2*5^2/(d:ℝ)≤_
    apply (div_le_self (by positivity) hd1).trans
    calc
      _ ≤ 128*(C*k^2)^2*((4*C)*k^2)^2*(15*k)^2*5^2 := by gcongr
      _ ≤ 256*(C*k^2)^2*((4*C)*k^2)^2*(15*k)^2*5^2 := by gcongr; norm_num
      _ = _ := by dsimp only [A];ring
  have hs : (∫v, ∑r,(sourceDerivativeInitialCoordinates H v r)^2 ∂μ)≤ A*k^10 := by
    apply (derivative_coordinates_energy hd hγ hcal f hf (retained_support_cost _ _ _ _) hvar
      (activationCoefficients (K d)) (activationCoefficients_abs_le _)).trans
    change 256*(V+1:ℝ)^2*(4*V+1:ℝ)^2*(D+1:ℝ)^2*5^2≤_
    calc
      _ ≤ 256*(C*k^2)^2*((4*C)*k^2)^2*(15*k)^2*5^2 := by gcongr
      _ = _ := by dsimp only [A];ring
  have hi : Integrable (fun v => (terminalValue H v)^2) μ := by
    convert integrable_eval (d:=d) (m:=m d) ((normalizedCreationTerminal H)^2) using 1
    funext v;exact (map_pow _ _ _).symm
  have hj : Integrable (fun v => ∑r,(sourceDerivativeInitialCoordinates H v r)^2) μ :=
    integrable_finsetSum _ fun r _ => ((sourceDerivativeInitialCoordinates_isPolyFn H hH r).pow 2).integrable
  have hmass : (∫v,E v ∂μ)≤ 2*A*k^10 := by
    rw [show (∫v,E v ∂μ)=_ from integral_add hi hj];linarith only [ht,hs]
  have htail : μ {v | k^12< E v} ≤ ENNReal.ofReal (2*A*k^10/k^12) := by
    apply (((hi.add hj).div_const (k^12)).measure_le_integral (.of_forall fun v => by
      change 0≤((terminalValue H v)^2+(∑r,(sourceDerivativeInitialCoordinates H v r)^2))/k^12;positivity)
      (fun v h => (one_le_div (pow_pos hk0 _)).mpr (le_of_lt h))).trans
    rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmass (by positivity))
  apply (measure_mono (t:={v | k^12< E v}) (fun v hbad => ?_)).trans (htail.trans_eq ?_)
  · congr 1
    change 2*A*k^10/k^12=2*A*(k^2)⁻¹
    field_simp
  · change k^12< E v
    apply lt_of_not_ge
    intro he
    apply hbad
    have hj0 : 0≤∑r,(sourceDerivativeInitialCoordinates H v r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he' : (terminalValue H v)^2+(∑r,(sourceDerivativeInitialCoordinates H v r)^2)≤(k^6)^2 := by simpa only [E,←pow_mul] using he
    constructor
    · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤ k^6)).mp
      rw [sq_abs];linarith only [he',hj0]
    · apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity : 0≤ k^6)).mp
      rw [euclidean_sq];simp only [dotProduct,←sq]
      linarith only [he',sq_nonneg (terminalValue H v)]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `mean` -/

section

/-! # The nonconstant MP part of the direct scalar receiver -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram PolynomialDiagonal
  VerticalLongNormalOccupied HorizontalSpaceSupport GaussianPolynomialEnergy MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn GaussianCreationMoment
  GramRankOne ProjectedIdentityRotation RemainingScaffold MPInverse

local notation "K" => polynomialDegree

noncomputable def terminalCreationCoordinates {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => MvPolynomial.eval (fun rc => v rc.1 rc.2) (doubleCreationRow r (framedPolynomial d m H))

/-- The signed source has zero mixed boundary Hessian. Its measurement is the
quadratic creation minus the exact initial-derivative coordinate. -/
theorem measurement_eq_terminal_sub_derivative {d m : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) : constraintMap v (evaluateFramed v H)=terminalCreationCoordinates H v-sourceDerivativeInitialCoordinates H v := by
  ext r
  have heq := constraint_row_eq_pure_add_mixed (framedPolynomial d m H) (framedPolynomial_diagonal_zero H) r
  rw [pureCoordinates,horizontalSource_mixed_boundary_hessian_zero H hH r,smul_zero,add_zero] at heq
  let ev := MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2)
  have he := congrArg ev heq
  have hM : evalPolyMatrix (fun rc : Fin m × Fin d => v rc.1 rc.2) (framedPolynomial d m H)=evaluateFramed v H := by
    ext i j;exact framedPolynomial_eval H v i j
  simpa only [ev,sourceConstraintRow_eval,hM,map_add,mixedCoordinates,Pi.sub_apply,
    sourceDerivativeInitialCoordinates_eq_creation_eval H hH,sub_neg_eq_add,terminalCreationCoordinates] using he

noncomputable def sampleAverage {d m : ℕ} (w : Fin m → ℝ) : ℝ := ((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)

/-- Remove the order-zero MP mode from the pure creation direction. -/
noncomputable def propagatedCreationMean {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (p : ℝ[X]) : ℝ :=
  sampleAverage (d:=d) ((aeval (offdiagGram v) p-1) *ᵥ terminalCreationCoordinates H v)

theorem direct_mean_sub_propagated {d m : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    sampleAverage (d:=d) (directSourceWeight H p v)-propagatedCreationMean H v p=
      terminalValue H v - sampleAverage (d:=d) (aeval (offdiagGram v) p *ᵥ sourceDerivativeInitialCoordinates H v) := by
  have heq : sampleAverage (d:=d) (terminalCreationCoordinates H v)=terminalValue H v := by
    simp only [sampleAverage,dotProduct,Pi.one_apply,one_mul,terminalCreationCoordinates,terminalValue,
      normalizedCreationTerminal,unweightedDoubleCreation,MvPolynomial.smul_eval,map_sum,div_eq_mul_inv,mul_comm]
  rw [←heq]
  simp only [directSourceWeight,propagatedCreationMean,measurement_eq_terminal_sub_derivative H hH,
    Matrix.mulVec_sub,Matrix.sub_mulVec,Matrix.one_mulVec,sampleAverage,dotProduct_sub,sub_div]
  ring

theorem mean_abs_le_energy {d m : ℕ} (hd : 0< d) (hm : m≤ d^2) (x : Fin m → ℝ) :
    |sampleAverage (d:=d) x|≤ euclidean x := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hcs : ((1 : Fin m → ℝ) ⬝ᵥ x)^2≤(m:ℝ)*(x ⬝ᵥ x) := by
    simpa only [dotProduct,Pi.one_apply,one_mul,mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (1 : Fin m → ℝ) x
  have hx : 0≤ x ⬝ᵥ x := by rw [←euclidean_sq];positivity
  apply (sq_le_sq₀ (abs_nonneg _) (euclidean_nonneg _)).mp
  rw [sq_abs,sampleAverage,div_pow,euclidean_sq,div_le_iff₀ (sq_pos_of_pos hd0),mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_right hm' hx)

noncomputable def scalarMeanErrorRadius (d : ℕ) : ℝ :=
  (4*102*1286)*((K d:ℝ)^6/(d:ℝ)^(1/14:ℝ))

theorem scalarMeanErrorRadius_small : scalarMeanErrorRadius =o[atTop] inverseDegreeCube K :=
  (polynomialDegree.pow_div_dimension 6 (t:=1/14) (by norm_num)).const_mul_left _

theorem direct_mean_sub_propagated_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      let H := horizontalSource c d
      QFBound (((1-γ)⁻¹*(sampleAverage (d:=d) (directSourceWeight H p v)-propagatedCreationMean H v p)) • traceFreeIdentity v)
        (scalarMeanErrorRadius d)) := by
  apply ((scalar_terminal_gates c ha hc hv).and ((feedback_source_gates c ha hc hv).and (feedback_identity_gate ha))).mono
  filter_upwards [hc,ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d h1 hg hp hd v h
  let γ := aspect d (m d)
  let G := offdiagGram v
  let p := verticalDiagonalPolynomial (d:=d) γ
  let P := aeval G p
  let H := horizontalSource c d
  let u := sourceDerivativeInitialCoordinates H v
  let k : ℝ := K d
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
  have hm : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hw := h.2.1.1
  have hY := h.2.2 hw
  have hG : ‖G⁻¹‖≤100 := norm_inverse_le_of_mp_window hg.1 hg.2 hw
  have he : ‖G⁻¹-P‖≤((d:ℝ)⁻¹)^2 := by
    simpa only [G,P,p,γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 hw
  have hP : ‖P‖≤101 := by
    have hδ : ((d:ℝ)⁻¹)^2≤1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
    calc
      _=‖(P-G⁻¹)+G⁻¹‖ := by rw [sub_add_cancel]
      _≤‖P-G⁻¹‖+‖G⁻¹‖ := norm_add_le _ _
      _≤1+100 := add_le_add (by rw [norm_sub_rev];exact he.trans hδ) hG
      _=_ := by norm_num
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hdiff : |sampleAverage (d:=d) (directSourceWeight H p v)-propagatedCreationMean H v p|≤102*k^6 := by
    rw [direct_mean_sub_propagated H hH]
    have hb := (mean_abs_le_energy hd hm (P *ᵥ u)).trans ((euclidean_mulVec P u).trans (mul_le_mul hP h.1.2 (euclidean_nonneg _) (by norm_num)))
    exact (abs_sub _ _).trans ((add_le_add h.1.1 hb).trans_eq (by ring))
  have ht : 0<1-γ := by dsimp only [γ];linarith only [hg.2]
  have ha' : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr ht)]
    exact (inv_le_comm₀ ht (by norm_num : (0:ℝ)<4)).mpr (by dsimp only [γ];linarith only [hg.2])
  apply (hY.smul ((1-γ)⁻¹*(sampleAverage (d:=d) (directSourceWeight H p v)-propagatedCreationMean H v p))).mono
  rw [abs_mul]
  apply (mul_le_mul (mul_le_mul ha' hdiff (abs_nonneg _) (by norm_num)) (feedback_ridge_radius hd)
    (ridgeGapRadius_nonneg _) (by positivity)).trans_eq
  dsimp only [scalarMeanErrorRadius,k]
  rw [Real.rpow_neg hd0.le,div_eq_mul_inv ((K d:ℝ)^6)]
  ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
