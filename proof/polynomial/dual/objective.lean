import proof.mixed_seed
import graph.cyclic_bool_cut_count
import quantitative.polynomial

/-!
# Objective

This module collects the following parts, each in its own section:

- `energy`: Exact mixed mean of the step and its seed at finite dimension
- `objective`: The signed dual objective from three Frobenius energies
-/

/-! ## `energy` -/

section

/-! # Exact mixed mean of the step and its seed at finite dimension

Only the two padded seed levels survive after centering the step by its seed.
The cancellation includes the injective-label factors at every level. -/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

private theorem integral_frob_entries {d m : ℕ} (A B : (Fin m → Fin d → ℝ) → Mat d)
    (ha : ∀ i j, IsPolyFn (fun v => A v i j)) (hb : ∀ i j, IsPolyFn (fun v => B v i j)) :
    ∫ v, frobInner (A v) (B v) ∂gaussianSample d m =
      ∑ i, ∑ j, ∫ v, A v i j * B v i j ∂gaussianSample d m := by
  simp_rw [frobInner_eq_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((ha i j).mul (hb i j)).integrable))
  · exact fun i _ => integrable_finsetSum _ (fun j _ => ((ha i j).mul (hb i j)).integrable)

private theorem coeff_sum_frob {α : Type*} {d : ℕ} (s : Finset α)
    (w : α → ℝ) (A : α → Mat d) (B : Mat d) :
    frobInner (∑ a ∈ s, w a • A a) B = ∑ a ∈ s, w a * frobInner (A a) B := by
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, frobInner_add_left,
      frobInner_smul_left, ih]

private theorem normalized_pair_sum {α : Type*} {d m : ℕ} (s : Finset α)
    (w : α → ℝ) (A : α → (Fin m → Fin d → ℝ) → Mat d)
    (B : (Fin m → Fin d → ℝ) → Mat d)
    (ha : ∀ a i j, IsPolyFn (fun v => A a v i j))
    (hb : ∀ i j, IsPolyFn (fun v => B v i j)) :
    (∫ v, frobInner (∑ a ∈ s, w a • A a v) (B v) ∂gaussianSample d m) / d =
      ∑ a ∈ s, w a * ((∫ v, frobInner (A a v) (B v) ∂gaussianSample d m) / d) := by
  simp_rw [coeff_sum_frob]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, Finset.sum_div, mul_div_assoc]
  · intro a _
    apply Integrable.const_mul
    simp_rw [frobInner_eq_sum]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => ((ha a i j).mul (hb i j)).integrable))

/-- Exact contribution of a single raw seed level to its normalized Gaussian energy. -/
noncomputable def seedLeafEnergy (d m : ℕ) (γ : ℝ) (N l : ℕ) : ℝ :=
  (rawPathCutMultiplier γ N l)^2 * γ^(l+1) * finiteLabelFactor d m (2*(1+l)+1) (1+l)

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `objective` -/

section

/-! # The signed dual objective from three Frobenius energies

The corrected matrix plus the horizontal source lies in the sample span.
Pairing this sum with the affine seed removes both the seed energy and the
mixed objective from the six-term certificate. -/

open Matrix
namespace EllipsoidFitting.Graph.RemainingScaffold

/-- Express the sum of the seed and mixed dual objectives entirely through the
corrected matrix, the horizontal source, and their scalar product. -/
theorem dual_objective_energy_identity {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (H : Mat d) {γ C c : ℝ} (hγ : γ ≠ 0) (hC : C ≠ 0) :
    let R := calR v
    let T := (C*c) • R + corrDual v γ H
    C^2*c * (c*frobInner R R + frobInner (dualZ v γ C H) R) =
      frobInner T T - dualRatio γ*frobInner H H + ((2*γ-1)/γ)*frobInner T H := by
  let R := calR v
  let P := projS v H
  let T := (C*c) • R + corrDual v γ H
  have hsm (X Y : Mat d) (x : ℝ) : frobInner X (x • Y) = x*frobInner X Y := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm X]
  have hTH : T + H = (C*c) • R + γ⁻¹ • P := by
    dsimp only [T]
    rw [add_assoc, corrDual_add_self v hγ]
  have hPH : frobInner (T+H) P = frobInner (T+H) H := by
    have hmem : T+H ∈ rankOneSpan v := by
      rw [hTH]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (calR_mem v)) (Submodule.smul_mem _ _ (projS_mem v H))
    change frobInner (T+H) (projS v H) = frobInner (T+H) H
    rw [←frobInner_projS_comm v hM, projS_of_mem v hM hmem]
  have hR : (C*c) • R = (T+H)-γ⁻¹ • P := by rw [hTH, add_sub_cancel_right]
  have hid : C^2*c * (c*frobInner R R + frobInner (dualZ v γ C H) R) =
      frobInner (T+H) ((C*c) • R) := by
    rw [hTH,hsm,frobInner_add_left,frobInner_smul_left,frobInner_smul_left,dualZ,frobInner_smul_left]
    change _ = C*c*(C*c*frobInner R R + γ⁻¹*frobInner (projS v H) R)
    field_simp
  change _ = frobInner T T-dualRatio γ*frobInner H H+((2*γ-1)/γ)*frobInner T H
  rw [hid, hR, frobInner_sub_right (T+H) (T+H) _, hsm (T+H) P, hPH,
    frobInner_add_right (T+H) T H, frobInner_add_left T H T, frobInner_add_left T H H,
    frobInner_comm H T, dualRatio]
  field_simp; ring

private theorem energy_step_lower {d : ℕ} (W T : Mat d) {t : ℝ}
    (ht : 0 ≤ t) (hW : QFBound W 3) (hE : QFBound (W-T) t) :
    frobInner W W - 6*(d:ℝ)*t ≤ frobInner T T := by
  let E := W - T
  have hn := frobInner_self_nonneg E
  have he : T = W-E := by dsimp [E]; abel
  have hw := MiddleTailSourceVariance.frob_le_dim_of_qfBound hW (by norm_num)
  have hE' := MiddleTailSourceVariance.frob_le_dim_of_qfBound hE ht
  have hcs := CompressedLiftGram.frobInner_sq_le_self_mul_self W E
  have hsq := hcs.trans (mul_le_mul hw hE' (frobInner_self_nonneg E)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have hab : |frobInner W E| ≤ 3*(d:ℝ)*t := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    simpa only [sq_abs] using hsq.trans_eq (by ring)
  have hTT : frobInner T T = frobInner W W-frobInner W E-(frobInner E W-frobInner E E) := by
    calc
      _ = frobInner (W-E) (W-E) := congrArg₂ frobInner he he
      _ = _ := by rw [mixed_frob_sub_left]; exact congrArg₂ (· - ·) (frobInner_sub_right W W E) (frobInner_sub_right E W E)
  rw [hTT,frobInner_comm E W]
  linarith only [le_abs_self (frobInner W E), hab, hn]

/-- The original signed certificate closes from empirical horizontal energies. -/
theorem dual_refutes_of_energy {d m : ℕ} (v : Fin m → Fin d → ℝ) (hd : 0 < d)
    (hM : IsUnit (gramMatrix v).det) (H W : Mat d) {γ C c A θ e t : ℝ}
    (hγ : 1/2 ≤ γ) (hγ1 : γ < 1) (hC : 0 < C) (hc : 0 < c) (hc1 : |c-1| ≤ 1)
    (ht : 0 ≤ t)
    (hpsd : (projS v 1 + c • calR v + dualZ v γ C H).PosSemidef)
    (htrR : |(calR v).trace| ≤ θ*d) (htrZ : |(dualZ v γ C H).trace| ≤ θ*d)
    (hW : QFBound W 3) (hstep : QFBound (W - ((C*c) • calR v + corrDual v γ H)) t)
    (hWW : (1-e)*d ≤ frobInner W W) (hHH : frobInner H H ≤ (A-C^2+e)*d)
    (hH4 : frobInner H H ≤ 4*d) (hWH : |frobInner W H| ≤ e*d)
    (hscalar : C^2*c*(1+2*θ) < 1-dualRatio γ*(A-C^2)-3*e-8*t) :
    ¬ HasEllipsoidFit v := by
  let R := calR v
  let Z := dualZ v γ C H
  let T := (C*c) • R + corrDual v γ H
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg : 0 < γ := by linarith
  have hid := dual_objective_energy_identity v hM H (c:=c) hg.ne' hC.ne'
  change C^2*c*(c*frobInner R R+frobInner Z R) = frobInner T T - dualRatio γ*frobInner H H +
    ((2*γ-1)/γ)*frobInner T H at hid
  have hTT := energy_step_lower W T ht hW hstep
  have hρ : 0 ≤ dualRatio γ := div_nonneg (by linarith) hg.le
  have hρ1 : dualRatio γ ≤ 1 := (div_le_one hg).mpr (by linarith)
  have hz : 0 ≤ (2*γ-1)/γ := div_nonneg (by linarith) hg.le
  have hz1 : (2*γ-1)/γ ≤ 1 := (div_le_one hg).mpr (by linarith)
  have hE : frobInner (W-T) (W-T) ≤ (d:ℝ)*t^2 := MiddleTailSourceVariance.frob_le_dim_of_qfBound hstep ht
  have hsq := (CompressedLiftGram.frobInner_sq_le_self_mul_self (W-T) H).trans
    (mul_le_mul hE hH4 (frobInner_self_nonneg H) (by positivity))
  have hab : |frobInner (W-T) H| ≤ 2*(d:ℝ)*t := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact hsq.trans_eq (by ring)
  rw [mixed_frob_sub_left] at hab
  have hTH : -(e*d+2*(d:ℝ)*t) ≤ frobInner T H := by
    linarith only [le_abs_self (frobInner W H - frobInner T H), hab, neg_abs_le (frobInner W H), hWH]
  have heden : 0 ≤ e*d := (abs_nonneg _).trans hWH
  have htden : 0 ≤ 2*(d:ℝ)*t := by positivity
  have hlow := mul_le_mul_of_nonneg_left hTH hz
  have hcost := mul_le_of_le_one_left (add_nonneg heden htden) hz1
  have hHcost := mul_le_mul_of_nonneg_left hHH hρ
  have hecost := mul_le_of_le_one_left heden hρ1
  have hnum := mul_lt_mul_of_pos_right hscalar hd'
  have htarget : (1+2*θ)*d < c*frobInner R R + frobInner Z R := by
    apply (mul_lt_mul_iff_right₀ (show 0< C^2*c by positivity)).mp
    rw [hid]
    linarith only [hnum,hTT,hWW,hlow,hcost,hHcost,hecost]
  refine not_hasEllipsoidFit_of_dual v _ (1-R) ?_ hpsd (constraintMap_one_sub_calR v hM) ?_
  · exact Submodule.add_mem _ (Submodule.add_mem _ (projS_mem v 1)
      (Submodule.smul_mem _ c (calR_mem v))) (dualZ_mem v γ C H)
  · rw [sixTerm v hM c Z]
    have hprod := (le_abs_self ((c-1)*(calR v).trace)).trans
      ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans
        ((one_mul _).le.trans htrR)))
    change (1+2*θ)*d < c*frobInner (calR v) (calR v) + frobInner Z (calR v) at htarget
    linarith only [hprod, (le_abs_self Z.trace).trans htrZ, htarget, frobInner_self_nonneg (projPerp v 1)]

end EllipsoidFitting.Graph.RemainingScaffold

end
