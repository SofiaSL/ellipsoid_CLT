import roadmap.critical_schur_path_cost
import roadmap.critical_schur_tree_deletion
import roadmap.critical_horizontal_pair
import graph.vertical.normal.vector_moment_tools

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion HorizontalMPEvolution VerticalTailVariance
  VerticalLongNormalOccupied RemainingScaffold.FreshQuadraticGate OriginalEstimatesProof

private noncomputable def nonlinearModes (K j : ℕ) : ℝ := if 2≤ j then activationCoefficients K j else 0

private theorem trimmed_stem_polynomial (K : ℕ) (f : DerivationTree →₀ ℝ) :
    properHorizontalPolynomial (nonlinearModes K) (12*K+2) f =
      properHorizontalPolynomial (activationCoefficients K) (12*K+2) f := by
  unfold properHorizontalPolynomial
  exact Finset.sum_congr rfl fun _ hi => by rw [nonlinearModes,if_pos (Finset.mem_filter.mp hi).2]

private theorem activated_path_cost {γ : ℝ} (hg : 0≤γ) (K : ℕ) (f : DerivationTree →₀ ℝ)
    (hv : orderedMass γ f≤1) (n : ℕ) :
    let g := pathLevel (nonlinearModes K) (12*K+2) f n
    (∑t∈g.support, (t.cost:ℝ)*(γ^t.cost*(g t)^2)) ≤
      γ^(n+1)*16*((n+1:ℝ)+FiniteForcing.costMoment γ f) := by
  intro g
  let M := FiniteForcing.costMoment γ f
  let s := CriticalGram.modes K
  have hm : 0≤ M := Finset.sum_nonneg fun t _ => by positivity
  apply (path_first_cost_le hg (nonlinearModes K) (12*K+2) f hv n).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hg _)
  calc
    _ = ∑j∈s, (activationCoefficients K j.val)^2*((n+1:ℝ)+(j.val:ℝ)^2*M) := by
      rw [show s=Finset.univ.filter (fun j : Fin (12*K+2+1) => 2≤ j.val) from rfl, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : 2≤ j.val <;> simp [nonlinearModes,h,M]
    _ ≤ ∑j∈s, ((j.val:ℝ)^2*(activationCoefficients K j.val)^2)*((n+1:ℝ)+M) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 : 2≤ j.val := (Finset.mem_filter.mp hj).2
      have hdj : (1:ℝ)≤ j.val := by exact_mod_cast (by omega : 1≤ j.val)
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hdj (n:=2))
        (show 0≤(activationCoefficients K j.val)^2*((n:ℝ)+1) by positivity)
      linarith only [h]
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (ChainEnergy.activation_square_mass K) (by positivity)

/-- Deletion of one row from every signed stem matrix together costs only the
first total square count and the bounded second child moment. -/
theorem activated_stem_deletion {d m : ℕ} (hd : 0< d) (r : Fin (m+1)) {γ : ℝ}
    (hg : 0≤γ) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2) (K : ℕ) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f≤1) (n : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let D (v : Fin (m+1)→ Fin d→ℝ) := evaluateFramed v (sourceMap H (some n))-evaluateFramed (deleteRow r v) (sourceMap H (some n))
    ((m+1:ℕ):ℝ)*(∫v, frobInner (D v) (D v) ∂gaussianSample d (m+1)) ≤
      d*(γ^(n+1)*16*((n+1:ℝ)+FiniteForcing.costMoment γ f)) := by
  intro H D
  let b := nonlinearModes K
  let g := pathLevel b (12*K+2) f n
  have hb : b 1=0 := by simp [b,nonlinearModes]
  have h0 : b 0=0 := by simp [b,nonlinearModes]
  have hx {l : ℕ} (v : Fin l→ Fin d→ℝ) : evaluate v g=(-1:ℝ)^n • evaluateFramed v (sourceMap H (some n)) := by
    rw [show g=pathLevel b (12*K+2) f n from rfl,evaluate_pathLevel v b hb,h0,zero_smul,zero_add,
      verticalLevel_eq_signed_horizontalStem,trimmed_stem_polynomial,evaluate_sourceMap_some]
  have hdel := tree_deletion_first_cost hd r hg hcal g (pathLevel_support_proper b hb _ f hf n)
  have hsgn : (-1:ℝ)^n*(-1)^n=1 := by rw [←mul_pow];norm_num
  simp only [hx,←smul_sub,frobInner_smul_left] at hdel
  have hpair (v : Fin (m+1)→ Fin d→ℝ) : frobInner ((-1:ℝ)^n • D v) ((-1:ℝ)^n • D v) = frobInner (D v) (D v) := by
    rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,←mul_assoc,hsgn,one_mul]
  change ((m+1:ℕ):ℝ)*(∫ v, frobInner (D v) (D v) ∂gaussianSample d (m+1))≤_
  apply le_trans _ (mul_le_mul_of_nonneg_left (activated_path_cost hg K f hv n) (Nat.cast_nonneg d))
  convert hdel using 2
  apply integral_congr_ae
  exact .of_forall fun v => by simpa only [frobInner_smul_left] using (hpair v).symm

end EllipsoidFitting.Roadmap.VerticalPolynomial
