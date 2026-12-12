import proof.vertical.long_double_source_transport
import graph.polynomial.vertical.recurrent_normal
import graph.vertical.initial.derivative.divergence
import graph.polynomial.vertical.wrap_hessian
import proof.vertical.long_single_initial_inverse_reduction

/-!
# Derivative

This module collects the following parts, each in its own section:

- `creation_energy`: Second moments of fields with one fresh row and two occupied columns
- `stem_gradient`: The pure creation part of a measured graph stem at arbitrary depth
- `derivative`: The initial derivative at polynomial degree
-/

/-! ## `creation_energy` -/

section

/-! # Second moments of fields with one fresh row and two occupied columns

Keeping the squared energy throughout allows a retained horizontal word to be
estimated by its ordered squared coefficients, including at polynomial degree. -/

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  UsedBoundaryMoments RemainingScaffold.VerticalLong.DoubleHit

variable {d m : ℕ} {B : Type*} [Fintype B]

noncomputable abbrev fieldEnergy (P : B → SamplePoly d m) : ℝ :=
  expectation d m (hilbertEnergyPolynomial P)

theorem fieldEnergy_nonneg (P : B → SamplePoly d m) : 0 ≤ fieldEnergy P := by
  apply expectation_nonneg
  intro v
  simp only [hilbertEnergyPolynomial,map_sum,map_pow]
  positivity

theorem fieldEnergy_smul (c : ℝ) (P : B → SamplePoly d m) :
    fieldEnergy (fun b => c • P b) = c^2*fieldEnergy P := by
  simpa only [pow_one] using expectation_hs_smul (q:=1) c P

theorem fieldEnergy_add (P Q : B → SamplePoly d m) :
    fieldEnergy (fun b => P b+Q b) ≤ 2*(fieldEnergy P+fieldEnergy Q) := by
  have h : fieldEnergy (fun b => P b+Q b) ≤ expectation d m ((2:ℝ) •
      (hilbertEnergyPolynomial P+hilbertEnergyPolynomial Q)) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [hilbertEnergyPolynomial,map_sum,map_add,map_pow,MvPolynomial.smul_eval,
      mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    nlinarith only [sq_nonneg (MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2) (P b)-
        MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2) (Q b))]
  simpa only [map_smul,map_add,smul_eq_mul] using h

theorem fieldEnergy_sum {I : Type*} [Fintype I] (P : I → B → SamplePoly d m) :
    fieldEnergy (fun b => ∑ i, P i b) ≤ (Fintype.card I:ℝ)*∑ i, fieldEnergy (P i) := by
  have h : fieldEnergy (fun b => ∑ i, P i b) ≤ expectation d m ((Fintype.card I:ℝ) •
      ∑ i, hilbertEnergyPolynomial (P i)) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [hilbertEnergyPolynomial,map_sum,map_pow,MvPolynomial.smul_eval]
    rw [Finset.sum_comm (s:=Finset.univ (α:=I)),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i =>
        MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2) (P i b)))
  simpa only [fieldEnergy,map_smul,map_sum,smul_eq_mul] using h

theorem column_field_energy (hd : 0< d) (D : ℕ) (hD : 1≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    fieldEnergy (columnOccupancyField P) ≤ columnOccupancyMomentConstant D * fieldEnergy P := by
  let A := blockNumberField Prod.snd P
  let A₂ := selectedBlockNumberField Prod.snd Prod.fst A
  let s := 32*(D+1:ℝ)^2
  have hA : fieldEnergy A ≤ s*fieldEnergy P := by
    simpa only [A,s,Nat.cast_one,pow_one,mul_one] using blockNumberField_moment_le hd Prod.snd D P hP 1
  have hA₂ : fieldEnergy A₂ ≤ s*fieldEnergy A := by
    simpa only [A₂,s,Nat.cast_one,pow_one,mul_one] using selectedBlockNumberField_moment_le hd Prod.snd
      Prod.fst D A (blockNumberField_mem Prod.snd D hD P hP) 1
  have heq : columnOccupancyField P = fun b => (3/2:ℝ) • A b+(-1/2:ℝ) • A₂ b :=
    funext (columnOccupancyField_eq P)
  rw [heq]
  apply (fieldEnergy_add _ _).trans
  rw [fieldEnergy_smul,fieldEnergy_smul]
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have h : 2*((3/2:ℝ)^2*s+(-1/2:ℝ)^2*(s*s)) ≤ columnOccupancyMomentConstant D := by
    dsimp only [columnOccupancyMomentConstant,s]
    nlinarith [sq_nonneg ((D+1:ℝ)^2)]
  calc
    _ ≤ 2*((3/2:ℝ)^2*(s*fieldEnergy P)+(-1/2:ℝ)^2*(s*(s*fieldEnergy P))) := by
      gcongr
      exact hA₂.trans (mul_le_mul_of_nonneg_left hA hs)
    _ = (2*((3/2:ℝ)^2*s+(-1/2:ℝ)^2*(s*s)))*fieldEnergy P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (fieldEnergy_nonneg _)

theorem fresh_row_field_energy (hd : 0< d) (pick : B→ Fin m) (D : ℕ)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    fieldEnergy (freshRowField pick P) ≤ freshRowMomentConstant D * fieldEnergy P := by
  let A := selectedBlockNumberField Prod.fst pick P
  have hA : fieldEnergy A ≤ (32*(D+1:ℝ)^2)*fieldEnergy P := by
    simpa only [A,Nat.cast_one,pow_one,mul_one] using selectedBlockNumberField_moment_le hd Prod.fst pick D P hP 1
  have heq : freshRowField pick P = fun b => P b+(-1/4:ℝ) • A b := funext (freshRowField_eq pick P)
  rw [heq]
  apply (fieldEnergy_add _ _).trans
  rw [fieldEnergy_smul]
  calc
    _ ≤ 2*(fieldEnergy P+(-1/4:ℝ)^2*((32*(D+1:ℝ)^2)*fieldEnergy P)) := by gcongr
    _ = (2*(1+(-1/4:ℝ)^2*(32*(D+1:ℝ)^2)))*fieldEnergy P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold freshRowMomentConstant; nlinarith [sq_nonneg (D+1:ℝ)]) (fieldEnergy_nonneg _)

theorem double_coefficient_energy (hd : 0< d) (D : ℕ) (hD : 1≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    fieldEnergy (doubleHitCoefficientField P) ≤
      ((m:ℝ)*freshRowMomentConstant D*(columnOccupancyMomentConstant D)^2)*fieldEnergy P := by
  let Q := columnOccupancyField (columnOccupancyField P)
  have hcol := columnOccupancyField_mem D hD P hP
  have hrow := fresh_row_field_energy hd Prod.fst D (fun rb : Fin m × _ => Q rb.2)
    (fun rb => columnOccupancyField_mem D hD _ hcol rb.2)
  change fieldEnergy (doubleHitCoefficientField P) ≤ _ at hrow
  change fieldEnergy (doubleHitCoefficientField P) ≤ freshRowMomentConstant D * expectation d m (hilbertEnergyPolynomial (fun rb : Fin m × _ => Q rb.2)) at hrow
  rw [hs_repeat_rows,map_smul,smul_eq_mul] at hrow
  have hq := (column_field_energy hd D hD _ hcol).trans (mul_le_mul_of_nonneg_left
    (column_field_energy hd D hD P hP) (by unfold columnOccupancyMomentConstant; positivity))
  apply hrow.trans
  calc
    _ ≤ freshRowMomentConstant D*((m:ℝ)*(columnOccupancyMomentConstant D*(columnOccupancyMomentConstant D*fieldEnergy P))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)) (by unfold freshRowMomentConstant; positivity)
    _ = _ := by ring

/-- Squared energy for the two off-diagonal Hermite branches, with a common
same-row tensor and four possible second-order contacts. -/
theorem offdiag_creation_energy (D : ℕ) (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀ r a b u v, F r a b u v ∈ chaosSubmodule d D)
    (L : Fin 4 → Fin d × Fin d → SamplePoly d m)
    (hc : ∀ k, fieldEnergy (L k) ≤ (64*(D+2:ℝ)^2/(d:ℝ)^2)*
      expectation d m (∑ r, ∑ a, ∑ b, ∑ u, ∑ v, F r a b u v^2))
    (X Y : Fin d × Fin d → SamplePoly d m)
    (hX : ∀ ij, X ij=if ij.1=ij.2 then 0 else divergencePolynomial d (sameRowFourthLastField F) ij)
    (hY : ∀ ij, Y ij=if ij.1=ij.2 then 0 else (d:ℝ)⁻¹ • ∑ k, L k ij) :
    fieldEnergy (fun ij => X ij+Y ij) ≤ ((2:ℝ)^40*(D+4:ℝ)^4/(d:ℝ)^4)*
      expectation d m (∑ r, ∑ a, ∑ b, ∑ u, ∑ v, F r a b u v^2) := by
  let E := expectation d m (∑ r : Fin m, ∑ a : Fin d, ∑ b : Fin d,
    ∑ u : Fin d, ∑ v : Fin d, F r a b u v^2)
  let C := (2:ℝ)^38*(D+4:ℝ)^4/(d:ℝ)^4
  have hE : 0≤ E := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,map_sum]; positivity
  have hC : 0≤ C := by dsimp [C]; positivity
  have h4 : fieldEnergy X ≤ C*E := by
    have hx := hs_offdiag_moment_le
      (divergencePolynomial d (sameRowFourthLastField F)) 1
    simp only [pow_one] at hx
    rw [funext hX]
    apply hx.trans
    have hh := sameRowFourthCreation_moment_le D F hF 1
    simp only [Nat.cast_one,one_pow,mul_one,pow_one] at hh
    apply hh.trans (mul_le_mul_of_nonneg_right _ hE)
    dsimp only [C]
    gcongr
    norm_num
  have h2 : fieldEnergy Y ≤ C*E := by
    have hx := hs_offdiag_moment_le (fun ij => (d:ℝ)⁻¹ • ∑ k : Fin 4,L k ij) 1
    simp only [pow_one] at hx
    rw [funext hY]
    apply hx.trans
    change fieldEnergy (fun ij => (d:ℝ)⁻¹ • ∑ k : Fin 4,L k ij) ≤ _
    rw [fieldEnergy_smul]
    have hsum := (fieldEnergy_sum (L)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hc k)) (Nat.cast_nonneg _))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
    apply (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans
    have hpow : (D+2:ℝ)^2 ≤ (D+4:ℝ)^4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg (D:ℝ),Nat.cast_nonneg (α:=ℝ) D]
    calc
      _ = (1024*(D+2:ℝ)^2/(d:ℝ)^4)*E := by dsimp [E]; ring
      _ ≤ C*E := by dsimp only [C]; gcongr; norm_num
  exact ((fieldEnergy_add X Y).trans (mul_le_mul_of_nonneg_left (add_le_add h4 h2) (by norm_num))).trans_eq
    (by dsimp only [C,E]; ring)

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `stem_gradient` -/

section

/-! # The pure creation part of a measured graph stem at arbitrary depth -/
open Matrix MeasureTheory Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalTailVariance VerticalLongFiniteCoefficients MPInsertion.GaussianIBP
  GaussianPolynomialEnergy GaussianMehler DoubleHitMoments FreshBoundaryCovariance
  CompressedLiftGram HorizontalMPEvolution MPInverse WrapTelescope

noncomputable def stemGradient {d m : ℕ} (H : FramedCombination) (p : Option ℕ)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) :=
  MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    (initialDerivativeCoordinatesPolynomial (fun ij=>framedPolynomial d m (sourceMap H p) ij.1 ij.2) r)

theorem stemGradient_integrable {d m : ℕ} (H : FramedCombination) (p : Option ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => ∑r,(stemGradient H p v r)^2) (gaussianSample d m) := by
  apply integrable_finsetSum;intro r _;apply IsPolyFn.integrable;apply IsPolyFn.pow;exact ⟨_,fun _=>rfl⟩

theorem stem_gradient_energy {d m D S : ℕ} (hd : 0 < d) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    (∫v : Fin m → Fin d → ℝ, ∑r,(stemGradient H p v r)^2 ∂gaussianSample d m) ≤
      256*(V+1:ℝ)^2*(4*(V+sourceDepthCost p)+1:ℝ)^2*(D+1:ℝ)^2*B^2 := by
  intro H V
  let K := fun (X : FramedCombination) (ij : Fin d × Fin d) => framedPolynomial d m (sourceMap X p) ij.1 ij.2
  let P := fun X => initialDerivativeCoordinatesPolynomial (K X)
  let M := 256*(4*(V+sourceDepthCost p)+1:ℝ)^2*(D+1:ℝ)^2*B^2
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hg := horizontalSpace_support hH
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hslice (n : Fin (V+1)) : fieldEnergy (P (framedSquareSlice H n)) ≤ M := by
    let X := framedSquareSlice H n
    have hK (ij) : K X ij∈chaosSubmodule d (4*(n.val+sourceDepthCost p)) := by
      exact sourceMap_squareSlice_chaos H hg n p ij.1 ij.2
    have hsource : fieldEnergy (K X) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he' := source_slice_energy (D:=D) hd hγ hu hcal f hf hm b hb n.val p
      change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (K X)) ∂gaussianSample d m) ≤ _
      simpa only [hilbertEnergyPolynomial,map_sum,map_pow,K,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,X,H] using he'
    have hh := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (4*(n.val+sourceDepthCost p)) (K X) hK 1
    simp only [Nat.cast_one,pow_one,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hh
    have hn : (n.val:ℝ)≤ V := by exact_mod_cast (by omega : n.val≤ V)
    have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    apply hh.trans
    calc
      _ ≤ (128*(4*(V+sourceDepthCost p)+1:ℝ)^2/d)*(2*(D+1:ℝ)^2*B^2*d) := by
        apply mul_le_mul _ hsource (fieldEnergy_nonneg _) (by positivity)
        gcongr
      _ = M := by dsimp only [M]; field_simp; ring
  have hsum : P H = fun r => ∑ n : Fin (V+1), P (framedSquareSlice H n) r := by
    have hsumK : K H = fun ij => ∑ n∈Finset.range (V+1), K (framedSquareSlice H n) ij := by
      funext ij
      simpa only [K,framedPolynomial,sourceMap,Finsupp.mapDomain_finsetSum,map_sum,Matrix.sum_apply] using
        (congrArg (fun X => framedPolynomial d m (sourceMap X p) ij.1 ij.2) (sum_framedSquareSlice H V hV)).symm
    funext r
    rw [Fin.sum_univ_eq_sum_range (fun n => P (framedSquareSlice H n) r)]
    exact (congrArg (fun x => initialDerivativeCoordinatesPolynomial x r) hsumK).trans
      (initialDerivativeCoordinatesPolynomial_sum _ _ _)
  have he : (∫v : Fin m → Fin d → ℝ, ∑r,(stemGradient H p v r)^2 ∂gaussianSample d m)=fieldEnergy (P H) := by
    change _ = ∫v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (hilbertEnergyPolynomial (P H)) ∂gaussianSample d m
    simp only [stemGradient,hilbertEnergyPolynomial,map_sum,map_pow,P,K]
  rw [he,hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => P (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hslice n) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `derivative` -/

section

/-! # The initial derivative at polynomial degree

Its coordinates form a row divergence. The inverse dimension in its
squared energy cancels the dimension of the horizontal source, including
after summation over the retained horizontal words.
-/

open Matrix MeasureTheory Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalTailVariance VerticalLongFiniteCoefficients MPInsertion.GaussianIBP
  GaussianPolynomialEnergy GaussianMehler DoubleHitMoments FreshBoundaryCovariance
  CompressedLiftGram HorizontalMPEvolution MPInverse WrapTelescope

theorem derivative_coordinates_energy {d m D S : ℕ} (hd : 0 < d) {γ B : ℝ}
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    (∫v : Fin m → Fin d → ℝ, ∑r,(sourceDerivativeInitialCoordinates H v r)^2 ∂gaussianSample d m) ≤
      256*(V+1:ℝ)^2*(4*V+1:ℝ)^2*(D+1:ℝ)^2*B^2 := by
  intro H V
  let K := fun (X : FramedCombination) (ij : Fin d × Fin d) => framedPolynomial d m X ij.1 ij.2
  let P := fun X => initialDerivativeCoordinatesPolynomial (K X)
  let M := 256*(4*V+1:ℝ)^2*(D+1:ℝ)^2*B^2
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hg := horizontalSpace_support hH
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hslice (n : Fin (V+1)) : fieldEnergy (P (framedSquareSlice H n)) ≤ M := by
    let X := framedSquareSlice H n
    have hK (ij) : K X ij∈chaosSubmodule d (4*n.val) := by
      simpa only [K,X,sourceMap_none,sourceDepthCost,Nat.add_zero] using
        sourceMap_squareSlice_chaos (d:=d) (m:=m) H hg n none ij.1 ij.2
    have hsource : fieldEnergy (K X) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy_decay (D:=D) hd hγ hcal f hf hm b hb none
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro j hj a; split <;> norm_num)
      have he' : (∫ v : Fin m → Fin d → ℝ, frobInner (evaluateFramed v (sourceMap X none))
          (evaluateFramed v (sourceMap X none)) ∂gaussianSample d m) ≤ 2*(D+1:ℝ)^2*B^2*d := by
        dsimp only [X,H]
        simp_rw [source_slice_level]
        simpa using he
      change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (K X)) ∂gaussianSample d m) ≤ _
      simpa only [hilbertEnergyPolynomial,map_sum,map_pow,K,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,sourceMap_none] using he'
    have hh := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (4*n.val) (K X) hK 1
    simp only [Nat.cast_one,pow_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hh
    have hn : (n.val:ℝ)≤ V := by exact_mod_cast (by omega : n.val≤ V)
    have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    apply hh.trans
    calc
      _ ≤ (128*(4*V+1:ℝ)^2/d)*(2*(D+1:ℝ)^2*B^2*d) := by
        apply mul_le_mul _ hsource (fieldEnergy_nonneg _) (by positivity)
        gcongr
      _ = M := by dsimp only [M]; field_simp; ring
  have hsum : P H = fun r => ∑ n : Fin (V+1), P (framedSquareSlice H n) r := by
    have hsumK : K H = fun ij => ∑ n∈Finset.range (V+1), K (framedSquareSlice H n) ij := by
      funext ij
      simpa only [K,framedPolynomial,map_sum,Matrix.sum_apply] using
        (congrArg (fun X => framedPolynomial d m X ij.1 ij.2) (sum_framedSquareSlice H V hV)).symm
    funext r
    rw [Fin.sum_univ_eq_sum_range (fun n => P (framedSquareSlice H n) r)]
    exact (congrArg (fun x => initialDerivativeCoordinatesPolynomial x r) hsumK).trans
      (initialDerivativeCoordinatesPolynomial_sum _ _ _)
  have he : (∫v : Fin m → Fin d → ℝ, ∑r,(sourceDerivativeInitialCoordinates H v r)^2 ∂gaussianSample d m)=fieldEnergy (P H) := by
    change _ = ∫v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (hilbertEnergyPolynomial (P H)) ∂gaussianSample d m
    simp only [sourceDerivativeInitialCoordinates_eq_creation_eval H hH, even_two.neg_pow,hilbertEnergyPolynomial,map_sum,map_pow,P,K]
  rw [he,hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => P (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hslice n) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
