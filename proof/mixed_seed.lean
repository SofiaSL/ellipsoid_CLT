import proof.seed.energy
import graph.construction.moments
import quantitative.witness_calibration
import quantitative.endpoint
import graph.size_witness
import graph.offdiag.graph_terminal_decay
import linalg.psd

/-!
# The mixed dual objective from the proper recursion

Polarizing arity-two semicircle energy bounds controls the actual step/seed
pairing. The step has an exact untruncated seed coefficient at every retained
MP level. Its covariance defect therefore consists only of the two padded
endpoint terms. The actual dual recursion transfers this scalar estimate to
the mixed objective without an additional Gaussian graph count.
-/

open Matrix Polynomial MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

/-- The actual leading covariance kernel, extended bilinearly to finite
signed proper expansions. -/
noncomputable def scaffoldLeadingPair (γ : ℝ) :
    (DerivationTree →₀ ℝ) →ₗ[ℝ] (DerivationTree →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun t=>
    Finsupp.linearCombination ℝ (fun u=>Cactus.leadingCovariance γ t u))








private theorem mixed_frob_smul_right {d : ℕ} (c : ℝ) (S T : Mat d) :
    frobInner S (c • T)=c*frobInner S T := by
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm T S]

private theorem mixed_frob_polarization {d : ℕ} (S T : Mat d) :
    frobInner (S+(16 : ℝ) • T) (S+(16 : ℝ) • T)-
      frobInner (S+(-16 : ℝ) • T) (S+(-16 : ℝ) • T)=64*frobInner S T := by
  simp only [frobInner_add_left,frobInner_add_right,frobInner_smul_left,mixed_frob_smul_right]
  rw [frobInner_comm T S]
  ring

private theorem mixed_frob_parallelogram {d : ℕ} (S T : Mat d) :
    frobInner (S+(16 : ℝ) • T) (S+(16 : ℝ) • T)+
      frobInner (S+(-16 : ℝ) • T) (S+(-16 : ℝ) • T)=
        2*frobInner S S+512*frobInner T T := by
  simp only [frobInner_add_left,frobInner_add_right,frobInner_smul_left,mixed_frob_smul_right]
  ring

theorem scaffold_seed_self_covariance (γ : ℝ) (l : ℕ) :
    Cactus.leadingCovariance γ (.node l []) (.node l [])=γ^(l+1) := by
  have h:=Cactus.leadingCovariance_row_eq γ (.node l []) {.node l []}
    (by intro u hu;have he:=Finset.mem_singleton.mp hu;rw [he];exact .leaf l)
    (by
      intro u hu he
      obtain ⟨e⟩:=he
      rw [scaffold_seedTree_iso_unique l u hu e]
      simp)
  simpa only [Finset.sum_singleton,DerivationTree.cost_node,List.map_nil,List.sum_nil,
    add_zero,Nat.add_comm 1 l] using h







open Quantitative ProperRecursion

theorem mixed_frob_sub_left {d : ℕ} (X Y Z : Mat d) :
    frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]


private theorem mixed_pair_qf_error {d : ℕ} {X Y : Mat d} {r : ℝ}
    (hX : QFBound X r) (hr : 0≤ r)
    (hY : frobInner Y Y≤3000000*(d : ℝ)) :
    |frobInner X Y|≤2000*(d : ℝ)*r := by
  have hcs:=CompressedLiftGram.frobInner_sq_le_self_mul_self X Y
  have hf:=MiddleTailSourceVariance.frob_le_dim_of_qfBound hX hr
  have hh:=(mul_le_mul hf hY (frobInner_self_nonneg Y) (by positivity))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith only [hcs,hh,sq_nonneg ((d : ℝ)*r)]

open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation VerticalTailVariance

variable {ε : ℝ}

theorem calibrated_dual_step_error_control {slack margin : ℕ → ℝ}
    (P : CalibratedWitness ε slack margin)
    (CD : ConstructionControl ε P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients slack margin) :
    ∃u : ℕ→ℝ,(∀d,0≤ u d) ∧ u =o[atTop] slack ∧
      Tendsto (fun d=>gaussianSample d (P.samplePlus d) {v | ¬QFBound
        (dualStepError v (P.aspectPlus d) (P.constant d) (P.dualFactor d)
          (dualHorizontalMatrix v (P.coefficients d) (P.dualCoefficients d)
            (P.degree d) (P.arity d) (P.size d))
          (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)) (u d)})
        atTop (𝓝 0) := by
  let r : ℕ→ℝ:=fun d=>|P.constant d*P.dualFactor d| *CD.seedRadius d+
    |dualRatio (P.aspectPlus d)| *CD.verticalRadius d
  let u : ℕ→ℝ:=fun d=>|r d|
  have hr : r =o[atTop] slack :=
    dualStepRadius_isLittleO slack P.eventually_dual_constant_abs
      P.eventually_dualRatio_abs CD.seed_small CD.vertical_small
  have hu : u =o[atTop] slack := by
    simpa only [Real.norm_eq_abs] using hr.norm_left
  have hstep:=dualStepError_failure_tendsto_zero P.samplePlus P.degree P.arity P.size
    P.aspectPlus P.constant P.dualFactor CD.seedRadius CD.verticalRadius
    P.coefficients P.dualCoefficients P.eventually_dual_step_parameters CD.seed CD.vertical
  refine ⟨u,fun d=>abs_nonneg (r d),hu,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hstep
    (Eventually.of_forall (fun _=>zero_le))
  exact Eventually.of_forall (fun d=>measure_mono (fun v hv hg=>
    hv (hg.mono (le_abs_self (r d)))))



open Quantitative ProperRecursion VerticalRawEvaluation


end EllipsoidFitting.Graph.RemainingScaffold
