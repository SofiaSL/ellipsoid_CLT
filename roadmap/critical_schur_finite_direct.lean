import roadmap.critical_schur_raw_q_joint
import roadmap.critical_schur_joint_direct_l1

open MeasureTheory Matrix
open scoped Classical BigOperators ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold.FreshQuadraticGate

/-- The contribution where the deleted source and the test quadratic form both use the same row.
All matrices are evaluated on the original sample or its indicated row deletion. -/
noncomputable def directDeletedSchur {d n : ℕ} (H : FramedCombination) (v : Fin (n+1) → Fin d → ℝ) : ℝ :=
  ∑ i, |(v i ⬝ᵥ (projPerp (deleteRow i v) (1 : Mat d) *ᵥ v i)) *
    (v i ⬝ᵥ ((evaluateFramed v H - evaluateFramed (deleteRow i v) H) *ᵥ v i))|

/-- At finite size, the direct Schur term has uniformly bounded first moment under a
mean-square deletion bound. No independence between the two tested matrices is required. -/
theorem directDeletedSchur_l1 {d n : ℕ} (hd : 16≤ d) (hl : (d:ℝ)^2/8≤ n) (hu : n≤ d*(d+1)/2)
    (hm : n+1≤ d^2) (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ (i : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) := evaluateFramed v H - evaluateFramed (deleteRow i v) H
    (∀i,(∫v, frobInner (Δ i v) (Δ i v) ∂gaussianSample d (n+1)) ≤4800000000*d/((n+1:ℕ):ℝ)) →
    Integrable (directDeletedSchur (d:=d) (n:=n) H) (gaussianSample d (n+1)) ∧
      (∫v, directDeletedSchur H v ∂gaussianSample d (n+1)) ≤ 50000000 := by
  intro H Δ hcost
  let q (i : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) := v i ⬝ᵥ (projPerp (deleteRow i v) (1:Mat d) *ᵥ v i)
  let F (i : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) := v i ⬝ᵥ (Δ i v *ᵥ v i)
  have hd0 : 0< d := by omega
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd0
  have hiF (i : Fin (n+1)) : MemLp (F i) 2 (gaussianSample d (n+1)) := by
    have he (j k : Fin d) : IsPolyFn (fun v => Δ i v j k) := by
      obtain ⟨p,hp⟩ := evaluateFramed_isPolyFn (d:=d) (m:=n) H j k
      have hz : IsPolyFn fun v : Fin (n+1)→ Fin d→ℝ => evaluateFramed (deleteRow i v) H j k := by
        refine ⟨MvPolynomial.rename (fun z : Fin n × Fin d => (i.succAbove z.1,z.2)) p,fun v => ?_⟩
        rw [hp,MvPolynomial.eval_rename];rfl
      change IsPolyFn (fun v => evaluateFramed v H j k - evaluateFramed (deleteRow i v) H j k)
      simpa only [neg_one_mul,sub_eq_add_neg] using (evaluateFramed_isPolyFn H j k).add (hz.smul (-1))
    have hFp : IsPolyFn (F i) := by
      dsimp only [F,dotProduct,Matrix.mulVec]
      exact IsPolyFn.sum Finset.univ fun j _ => (IsPolyFn.coord i j).mul
        (IsPolyFn.sum Finset.univ fun k _ => (he j k).mul (IsPolyFn.coord i k))
    exact (memLp_two_iff_integrable_sq hFp.continuous.aestronglyMeasurable).mpr (hFp.pow 2).integrable
  refine ⟨integrable_finsetSum _ (fun i _ => ((projected_raw_memLp i).integrable_mul (hiF i)).abs),?_⟩
  apply summed_joint_quadratic_l1 (gaussianSample d (n+1)) hd0 hm q F (fun i => projected_raw_memLp i) hiF
    (fun i => (deleted_raw_projected_identity_second hd hl hu i).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
  intro i
  have h1 := ChainEnergy.native_self_quadratic_joint hd0 i f K
  change (d:ℝ)*(∫v,(F i v)^2 ∂gaussianSample d (n+1)) ≤ 252*(∫v,frobInner (Δ i v) (Δ i v) ∂gaussianSample d (n+1)) at h1
  apply (mul_le_mul_iff_right₀ hd').mp
  calc _ ≤ 252*(4800000000*(d:ℝ)/((n+1:ℕ):ℝ)) := h1.trans (mul_le_mul_of_nonneg_left (hcost i) (by norm_num))
       _ = _ := by ring

/-- The finite exceptional probability at a positive scalar radius. -/
theorem directDeletedSchur_tail {d n : ℕ} (hd : 16≤ d) (hl : (d:ℝ)^2/8≤ n) (hu : n≤ d*(d+1)/2)
    (hm : n+1≤ d^2) (f : DerivationTree →₀ ℝ) (K : ℕ) {t : ℝ} (ht : 0< t) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ (i : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) := evaluateFramed v H - evaluateFramed (deleteRow i v) H
    (∀i,(∫v, frobInner (Δ i v) (Δ i v) ∂gaussianSample d (n+1)) ≤4800000000*d/((n+1:ℕ):ℝ)) →
    (gaussianSample d (n+1)) {v | t ≤ directDeletedSchur H v} ≤ ENNReal.ofReal (50000000/t) := by
  intro H Δ hcost
  obtain ⟨hi,hM⟩ := directDeletedSchur_l1 hd hl hu hm f K hcost
  have hb := (mul_meas_ge_le_integral_of_nonneg (μ:=gaussianSample d (n+1))
    (.of_forall (fun v => show 0≤ directDeletedSchur H v from Finset.sum_nonneg fun _ _ => abs_nonneg _)) hi t).trans hM
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hb)

end EllipsoidFitting.Roadmap.VerticalPolynomial
