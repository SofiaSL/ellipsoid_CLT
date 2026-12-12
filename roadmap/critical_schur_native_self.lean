import roadmap.critical_schur_boundary_polynomial
import graph.gaussian.quadratic_double_derivative
import model.invariance
import graph.semicircle.recurrence

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph ProperRecursion Quantitative GaussianMehler GaussianPolynomialEnergy
  RemainingScaffold.FreshQuadraticGate

/-- Missing one of the two exterior Hermite coordinates saves one inverse
power of dimension in the second moment of the actual Gaussian self-measurement.
The fresh row also enters the native matrix being measured. -/
theorem native_self_quadratic_second {d m : ℕ} (hd : 0< d) (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ (g : Fin d → ℝ) := evaluateFramed (r.insertNth g v) H-evaluateFramed v H
    (d:ℝ)*(∫ g,(g ⬝ᵥ (Δ g *ᵥ g))^2 ∂gaussianPoint d) ≤
      252*(∫ g,frobInner (Δ g) (Δ g) ∂gaussianPoint d) := by
  intro H Δ
  have he (i j : Fin 1 × Fin d) : ∃P : SamplePoly d 1, P∈chaosSubmodule d 4 ∧
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) = 0 ∧
      ∀w : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun q => w q.1 q.2) P = Δ (w 0) i.2 j.2 := by
    rcases i with ⟨u,i⟩
    rcases j with ⟨z,j⟩
    have hu : u=0 := Subsingleton.elim .. 
    have hz : z=0 := Subsingleton.elim ..
    subst u
    subst z
    exact physical_boundary_polynomial r v f K i j
  choose P hP hZ hEval using he
  have hz : quadraticDoubleDerivative P=0 := by simp only [quadraticDoubleDerivative,hZ,Finset.sum_const_zero]
  have hb := compensated_quadratic_second_le hd P hP
  dsimp only at hb
  rw [hz,smul_zero,sub_zero] at hb
  let T := ∑i,∑j,MvPolynomial.X i*(MvPolynomial.X j*P i j)
  have hT (w : Fin 1 → Fin d → ℝ) : MvPolynomial.eval (fun q => w q.1 q.2) T =
      w 0 ⬝ᵥ (Δ (w 0) *ᵥ w 0) := by
    simp only [T,map_sum,map_mul,hEval,MvPolynomial.eval_X,Fintype.sum_prod_type,Fin.sum_univ_one,
      dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have htL : expectation d 1 (T^2) = ∫g,(g ⬝ᵥ (Δ g *ᵥ g))^2 ∂gaussianPoint d := by
    change (∫w : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun q => w q.1 q.2) (T^2) ∂gaussianSample d 1) = _
    simp only [map_pow,hT]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp'
      (fun g : Fin d → ℝ => (g ⬝ᵥ (Δ g *ᵥ g))^2)
  let Z : SamplePoly d 1 := ∑i,∑j,(P i j)^2
  have hZ (w : Fin 1 → Fin d → ℝ) :
      MvPolynomial.eval (fun q => w q.1 q.2) Z = frobInner (Δ (w 0)) (Δ (w 0)) := by
    simp only [Z,map_sum,map_mul,hEval,Fintype.sum_prod_type,Fin.sum_univ_one,frobInner_eq_sum,pow_two]
  have heR : expectation d 1 Z = ∫g,frobInner (Δ g) (Δ g) ∂gaussianPoint d := by
    change (∫w : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun q => w q.1 q.2) Z ∂gaussianSample d 1) = _
    simp only [hZ]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp'
      (fun g : Fin d → ℝ => frobInner (Δ g) (Δ g))
  change (d:ℝ)*expectation d 1 (T^2) ≤ _ at hb
  rw [←htL,←heR]
  simpa only [Z,map_sum] using hb

end EllipsoidFitting.Roadmap.ChainEnergy

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph ProperRecursion Quantitative OriginalEstimatesProof RemainingScaffold.FreshQuadraticGate


/-- Fubini over the deleted row at its original index, keeping the exact
Gaussian product law on the other rows. -/
theorem integral_insertNth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → Ω) → ℝ)
    (hf : Integrable F (Measure.pi (fun _ => μ))) :
    (∫v, F v ∂Measure.pi (fun _ => μ)) =
      ∫w : Fin n → Ω, ∫g, F (i.insertNth g w) ∂μ ∂Measure.pi (fun _ => μ) := by
  let M := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  rw [← M.integral_comp' F]
  exact integral_prod_symm _ (M.integrable_comp_of_integrable hf)

/-- The second-moment gain under a single deletion holds on the original
joint law, where the test vector is the very same row that occurs in the
matrix increment. -/
theorem native_self_quadratic_joint {d n : ℕ} (hd : 0< d) (i : Fin (n+1)) (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ (v : Fin (n+1) → Fin d → ℝ) := evaluateFramed v H-evaluateFramed (deleteRow i v) H
    (d:ℝ)*(∫ v,(v i ⬝ᵥ (Δ v *ᵥ v i))^2 ∂gaussianSample d (n+1)) ≤
      252*(∫v,frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) := by
  intro H Δ
  let T (v : Fin (n+1) → Fin d → ℝ) := (v i ⬝ᵥ (Δ v *ᵥ v i))^2
  let V (v : Fin (n+1) → Fin d → ℝ) := frobInner (Δ v) (Δ v)
  have he (j k : Fin d) : IsPolyFn (fun v => Δ v j k) := by
    obtain ⟨p,hp⟩ := evaluateFramed_isPolyFn (d:=d) (m:=n) H j k
    have hz : IsPolyFn fun v : Fin (n+1)→ Fin d→ℝ => evaluateFramed (deleteRow i v) H j k := by
      refine ⟨MvPolynomial.rename (fun z : Fin n × Fin d => (i.succAbove z.1,z.2)) p,fun v => ?_⟩
      rw [hp,MvPolynomial.eval_rename];rfl
    change IsPolyFn (fun v => evaluateFramed v H j k - evaluateFramed (deleteRow i v) H j k)
    simpa only [neg_one_mul,sub_eq_add_neg] using (evaluateFramed_isPolyFn H j k).add (hz.smul (-1))
  have hT : IsPolyFn T := by
    dsimp only [T,dotProduct,Matrix.mulVec]
    exact (IsPolyFn.sum _ fun j _ => (IsPolyFn.coord i j).mul
      (IsPolyFn.sum _ fun k _ => (he j k).mul (IsPolyFn.coord i k))).pow 2
  have hV : IsPolyFn V := by
    simp only [V,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun j _ => IsPolyFn.sum _ fun k _ => (he j k).mul (he j k)
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianPoint d) i).symm
  have hTi : Integrable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => T (i.insertNth p.1 p.2))
      ((gaussianPoint d).prod (gaussianSample d n)) := hm.integrable_comp_of_integrable hT.integrable
  have hVi : Integrable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => V (i.insertNth p.1 p.2))
      ((gaussianPoint d).prod (gaussianSample d n)) := hm.integrable_comp_of_integrable hV.integrable
  change (d:ℝ)*(∫v,T v ∂Measure.pi (fun _ : Fin (n+1) => gaussianPoint d)) ≤
    252*(∫v,V v ∂Measure.pi (fun _ : Fin (n+1) => gaussianPoint d))
  rw [integral_insertNth (gaussianPoint d) i T hT.integrable,
    integral_insertNth (gaussianPoint d) i V hV.integrable,←integral_const_mul,←integral_const_mul]
  apply integral_mono ((hTi.integral_prod_right).const_mul _) ((hVi.integral_prod_right).const_mul _)
  intro w
  have hw (g : Fin d → ℝ) : deleteRow i (i.insertNth g w) = w := by
    funext j
    exact Fin.insertNth_apply_succAbove i _ _ j
  simpa only [T,V,Δ,H,hw,Fin.insertNth_apply_same] using native_self_quadratic_second hd i w f K

end EllipsoidFitting.Roadmap.ChainEnergy
