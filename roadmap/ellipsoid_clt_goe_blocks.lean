import roadmap.ellipsoid_clt_goe_words
import roadmap.ellipsoid_clt_goe_semicircle
import roadmap.ellipsoid_clt_gaussian_path

/-!
# Mixed moments under Gaussian rotation

Transport two-block word moments from a product of scalar Gaussian measures
to the pair of standard matrix Gaussians used in the interpolation.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix MvPolynomial
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Pair
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment
open TighterWindow GaussianPath

variable {d : ℕ}

private def split : Index d ≃ Idx d ⊕ Idx d where
  toFun p := if p.1 then .inr p.2 else .inl p.2
  invFun p := Sum.elim (fun i => (false,i)) (fun i => (true,i)) p
  left_inv := by rintro ⟨a,i⟩; cases a <;> rfl
  right_inv := by rintro (i|i) <;> rfl

private def pair (z : Index d → ℝ) : MatE d × MatE d :=
  (WithLp.toLp 2 (fun i => z (false,i)), WithLp.toLp 2 (fun i => z (true,i)))

private theorem preserving (d : ℕ) :
    MeasurePreserving pair (stdGaussianOn (Index d)) (pairLaw (MatE d)) := by
  let γ := gaussianReal 0 1
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : Idx d ⊕ Idx d => γ)).comp
    (measurePreserving_piCongrLeft (fun _ : Idx d ⊕ Idx d => γ) split)
  have ht : MeasurePreserving (WithLp.toLp 2) (stdGaussianOn (Idx d)) (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hs : MeasurePreserving (fun z : Index d → ℝ =>
      ((fun i : Idx d => z (false,i)), (fun i : Idx d => z (true,i))))
      (stdGaussianOn (Index d)) ((stdGaussianOn (Idx d)).prod (stdGaussianOn (Idx d))) := by
    refine h.congr (by fun_prop) (.of_forall fun z => ?_)
    apply Prod.ext <;> funext i
    · exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) split z (false,i)
    · exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) split z (true,i)
  exact (ht.prod ht).comp hs

private lemma H_first (t : ℝ) (z : Index d → ℝ) :
    evalPolyMatrix z (H (Real.cos t) (Real.sin t) d false) = normalized (pair z).1 := by
  rw [show (pair z).1 = WithLp.toLp 2 (fun i => z (false,i)) by rfl, ← eval_H]
  ext i j
  simp [H,u,v,Z,GOE.H]

private lemma H_second (t : ℝ) (z : Index d → ℝ) :
    evalPolyMatrix z (H (Real.cos t) (Real.sin t) d true) = normalized (pos t (pair z)) := by
  ext i j
  simp [H,u,v,Z,normalized,toMat,symPart,coeff,pos,pair]
  ring

private lemma eval_blocks (t : ℝ) (n m : ℕ) (z : Index d → ℝ) :
    eval z (T (Real.cos t) (Real.sin t) d (blocks n m)) =
      (normalized (pair z).1 ^ n * normalized (pos t (pair z)) ^ m).trace / (d:ℝ) := by
  have he : evalPolyMatrix z (W (Real.cos t) (Real.sin t) d (blocks n m)) =
      normalized (pair z).1 ^ n * normalized (pos t (pair z)) ^ m := by
    rw [blocks,W_append]
    simp only [W,List.map_replicate,List.prod_replicate,map_mul,map_pow,H_first,H_second]
  rw [T,map_mul,eval_C,← he,div_eq_inv_mul]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,evalPolyMatrix_apply]

theorem monomial_integrable (t : ℝ) (n m d : ℕ) :
    Integrable (fun p => (normalized p.1 ^ n * normalized (pos t p) ^ m).trace / (d:ℝ))
      (pairLaw (MatE d)) := by
  apply ((preserving d).integrable_comp (by
    apply Continuous.aestronglyMeasurable
    unfold normalized symPart toMat pos
    fun_prop)).mp
  simp only [Function.comp_def,← eval_blocks]
  exact integrable_iid_polynomial_eval 1 _

theorem monomial_limit (t : ℝ) (n m : ℕ) :
    Tendsto (fun d : ℕ => ∫ p, |(normalized p.1 ^ n * normalized (pos t p) ^ m).trace /
        (d:ℝ) - mixed (Real.cos t) n m| ∂pairLaw (MatE d)) atTop (𝓝 0) := by
  refine (abs_limit _ _ (Real.cos_sq_add_sin_sq t) (blocks n m)).congr'
    (.of_forall fun d => ?_)
  have h := ((monomial_integrable t n m d).sub (integrable_const (mixed (Real.cos t) n m))).abs
  dsimp only
  rw [← (preserving d).map_eq,integral_map (preserving d).measurable.aemeasurable
    (by rw [(preserving d).map_eq]; exact h.aestronglyMeasurable)]
  simp only [mixed,eval_blocks]

end EllipsoidFitting.CriticalCLT.GOE.Pair
