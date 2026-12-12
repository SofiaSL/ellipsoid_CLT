import roadmap.ellipsoid_clt_separator_concentration
import roadmap.ellipsoid_clt_separator_primal_width

/-!
# Finite approximation of the Gaussian min-max

With an inner net of radius δ, the pointwise loss is at most δ times the
sum of the row norms. A polynomially fine net makes the expectation of
this loss bounded, while the logarithm of the cardinality stays small.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset TighterWindow
open private smooth_le le_smooth from roadmap.ellipsoid_clt_offset_smoothing
open private norm_crude from roadmap.ellipsoid_clt_separator_primal_width
open private integral_pull from roadmap.ellipsoid_clt_offset_rank_one
open private integrable_pull from roadmap.ellipsoid_clt_separator_transfer

variable {d m : ℕ}

def normSum (b : Fin m → MatE d) := ∑ r, ‖b r‖

theorem normSum_estimate (hd : 0 < d) (m : ℕ) :
    Integrable (normSum (d:=d) (m:=m)) (iid (stdGaussian (MatE d)) m) ∧
    (∫ b, normSum b ∂iid (stdGaussian (MatE d)) m) ≤ m * (2*(d:ℝ)) := by
  let μ := stdGaussian (MatE d)
  have hi : Integrable (fun g => ‖g‖) μ := IsGaussian.integrable_id.norm
  have hp (r : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) r
  have hv (r : Fin m) : Integrable (fun b => ‖b r‖) (iid μ m) := integrable_pull (hp r) hi
  refine ⟨integrable_finsetSum _ fun r _ => hv r, ?_⟩
  have hu : (∫ g, ‖g‖ ∂μ) ≤ 2*d := by
    have hw := integral_mono hi ((integrable_norm_sq_matE.div_const d).add (integrable_const (d:ℝ)))
      (fun _ => norm_crude (by positivity))
    simp only [Pi.add_apply] at hw
    unfold μ at *
    rw [integral_add (integrable_norm_sq_matE.div_const _) (integrable_const _),integral_div,
      integral_norm_sq_matE,integral_const,probReal_univ,one_smul] at hw
    exact hw.trans_eq (by field_simp; ring)
  unfold normSum
  rw [integral_finsetSum _ (fun r _ => hv r)]
  refine (Finset.sum_le_sum fun r _ => (integral_pull (hp r) (h:=fun g => ‖g‖)
    (by fun_prop)).le.trans hu).trans_eq ?_
  simp

variable {U : Set (Fin m → ℝ)} [Fintype U] [Nonempty U]
  {S : Set (MatE d)} [Fintype S] [Nonempty S] {T : Set (MatE d)}
  {β δ : ℝ}

def netGame (U : Set (Fin m → ℝ)) [Fintype U] (S : Set (MatE d)) [Fintype S] (β : ℝ) :=
  game (fun i : U => i.val) S β

private theorem netGame_int (hd : 0 < d) (hβ : 0 < β) (hU : U ⊆ unitSphere m)
    (hS : ∀ B ∈ S, ‖B‖ ≤ 1) :
    Integrable (netGame U S β) (iid (stdGaussian (MatE d)) m) := by
  have hi := (normSum_estimate hd m).1
  refine ((hi.add (integrable_const (log (Fintype.card S) / β))).add
    (integrable_const (log (Fintype.card U) / β))).mono'
    (game_cont (S:=S) (fun i : U => i.val) β).aestronglyMeasurable (.of_forall fun b => ?_)
  rw [Real.norm_eq_abs]
  refine full_abs (z:=fun i : U => i.val) (fun i => abs_le_one_of_mem_unitSphere (hU i.property))
    hβ (fun r (B : S) => ⟪b r,B.val⟫) |>.trans ?_
  exact add_le_add (add_le_add (Finset.sum_le_sum fun r _ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun B =>
      (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hS _ B.property))) le_rfl) le_rfl

omit [Fintype S] [Nonempty S] [Fintype U] [Nonempty U] in
private theorem bil_design (y : Fin m × Fin (Module.finrank ℝ (MatE d)) → ℝ)
    (z : Fin m → ℝ) (B : MatE d) :
    bil y z (fun a => ⟪stdOrthonormalBasis ℝ (MatE d) a,B⟫) =
      ∑ r, z r * ⟪designEquiv (MatE d) m y r,B⟫ := by
  unfold bil
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [designEquiv_apply,sum_inner,Finset.mul_sum]
  simp only [real_inner_smul_left,mul_assoc]

omit [Fintype S] [Nonempty S] [Fintype U] [Nonempty U] in
theorem row_net_bound {z : Fin m → ℝ} (hz : z ∈ unitSphere m)
    (b : Fin m → MatE d) {B C : MatE d} (h : ‖B-C‖ ≤ δ) :
    (∑ r, z r * ⟪b r,B⟫) ≤ (∑ r, z r * ⟪b r,C⟫) + δ * normSum b := by
  rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib,normSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_sub,← inner_sub_right,mul_comm δ]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_of_mem_unitSphere hz r)).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

private theorem phi_le_netGame (hβ : 0 < β) (hU : U ⊆ unitSphere m) (ht : T.Nonempty)
    (hnet : ∀ B ∈ T, ∃ C ∈ S, ‖B-C‖ ≤ δ)
    (y : Fin m × Fin (Module.finrank ℝ (MatE d)) → ℝ) :
    TighterWindow.Phi U (coordSet (MatE d) T) y ≤
      netGame U S β (designEquiv (MatE d) m y) +
        δ * normSum (designEquiv (MatE d) m y) + log (Fintype.card U) / β := by
  let b := designEquiv (MatE d) m y
  let X (i : U) (B : S) := ∑ r, i.val r * ⟪b r,B.val⟫
  suffices hh : TighterWindow.Phi U (coordSet (MatE d) T) y - δ * normSum b -
      log (Fintype.card U) / β ≤ smooth β (fun i : U => smooth (-β) (X i)) by
    rw [sub_le_iff_le_add,sub_le_iff_le_add,add_right_comm] at hh
    exact hh
  apply le_smooth hβ
  intro i
  rw [sub_le_iff_le_add]
  refine le_trans (csInf_le (Set.toFinite U |>.image _).bddBelow
    (Set.mem_image_of_mem _ i.property)) ?_
  refine csSup_le ((ht.image _).image _) ?_
  rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
  obtain ⟨C,hC,hBC⟩ := hnet B hB
  dsimp only
  rw [bil_design]
  refine (row_net_bound (hU i.property) b hBC).trans (add_le_add ?_ le_rfl)
  rw [neg_beta]
  exact le_neg.mpr (smooth_le hβ (fun B => -X i B) ⟨C,hC⟩)

/-- A lower bound for Gordon's min-max transfers to a lower bound for
the smooth Gaussian game on the chosen finite nets. -/
theorem netGame_mean (hd : 0 < d) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hU : U ⊆ unitSphere m) (hS : S ⊆ T) (ht : T.Nonempty) (hT : ∀ B ∈ T, ‖B‖ = 1)
    (hnet : ∀ B ∈ T, ∃ C ∈ S, ‖B-C‖ ≤ δ) :
    (∫ y, TighterWindow.Phi U (coordSet (MatE d) T) y
      ∂stdGaussianOn (Fin m × Fin (Module.finrank ℝ (MatE d)))) ≤
    (∫ b, netGame U S β b ∂iid (stdGaussian (MatE d)) m) +
      δ * ((m:ℝ) * (2*d)) + log (Fintype.card U) / β := by
  let μ := iid (stdGaussian (MatE d)) m
  let ν := stdGaussianOn (Fin m × Fin (Module.finrank ℝ (MatE d)))
  have hp : MeasurePreserving (designEquiv (MatE d) m) ν μ :=
    ⟨(designEquiv _ _).measurable,(designMeasure_eq_map m).symm⟩
  have hi := netGame_int hd hβ hU (S:=S) (fun B h => (hT _ (hS h)).le)
  obtain ⟨hj,hu⟩ := normSum_estimate hd m
  have hk := (hi.add (hj.const_mul δ)).add (integrable_const (log (Fintype.card U) / β))
  have hl := integrable_Phi (Set.nonempty_coe_sort.mp inferInstance) (ht.image _) hU
    (coordSet_subset_unitSphere hT)
  refine (integral_mono hl (integrable_pull hp hk) (phi_le_netGame hβ hU ht hnet)).trans ?_
  rw [hp.integral_comp']
  simp only [Pi.add_apply]
  rw [integral_add (hi.fun_add (hj.const_mul _)) (integrable_const _),
    integral_add hi (hj.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hδ)) le_rfl

end EllipsoidFitting.CriticalCLT.Separator.Soft
