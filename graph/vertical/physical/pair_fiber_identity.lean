import graph.vertical.angular.leverage_decomposition
import graph.positive.rank_one_inverse_error
import graph.offdiag.inverse_projection_energy
import Mathlib.LinearAlgebra.Matrix.Rank
import graph.vertical.gaussian.gradient_moment
import graph.vertical.gaussian.linear_hilbert_moment
import Mathlib.Probability.ProductMeasure
import graph.vertical.pair_refresh
import graph.vertical.gaussian.cubic_hilbert_moment
import graph.vertical.gaussian.pair_collision_probability

/-!
# Pair fiber identity

This module collects the following parts, each in its own section:

- `column_pair_gram`
- `column_sample_bridge`
- `column_conditional_probability`
- `pair_fiber_identity`
-/

/-! ## `column_pair_gram` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def erasePhysicalPair (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    Fin m → Fin d → ℝ :=fun r c=>if c=a ∨ c=b then 0 else v r c

noncomputable def pairCrossFeature (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    Matrix (Fin m) (Fin d × Fin 2) ℝ :=fun r cu=>
  if cu.1=a ∨ cu.1=b then 0 else
    if cu.2=0 then v r a*v r cu.1 else v r b*v r cu.1

noncomputable def pairFeature (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    Matrix (Fin m) ((Fin d × Fin 2) ⊕ Unit) ℝ :=fun r=>
  Sum.elim (fun cu=>pairCrossFeature v a b r cu) (fun _=>v r a*v r b)

noncomputable def gramWithoutPair (v : Fin m → Fin d → ℝ) (a b : Fin d) : Mat m :=
  offdiagGram (erasePhysicalPair v a b)

noncomputable def gramAfterCross (v : Fin m → Fin d → ℝ) (a b : Fin d) : Mat m :=
  gramWithoutPair v a b+(2 : ℝ) • (pairCrossFeature v a b*(pairCrossFeature v a b)ᵀ)

private theorem sum_erase_pair (a b : Fin d) (hab : a≠b) (f : Fin d → ℝ) :
    (∑c : Fin d,if c=a ∨ c=b then 0 else f c)=(∑c : Fin d,f c)-f a-f b := by
  have hp (c : Fin d) : f c=(if c=a then f a else 0)+(if c=b then f b else 0)+
      (if c=a ∨ c=b then 0 else f c) := by
    by_cases hca : c=a <;> by_cases hcb : c=b <;> simp_all
  have h:=Finset.sum_congr rfl (fun c (_ : c∈(Finset.univ : Finset (Fin d)))=>hp c)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  linarith only [h]

 theorem offdiagGram_entry_inner_square (v : Fin m → Fin d → ℝ) (r s : Fin m) :
    offdiagGram v r s=(v r ⬝ᵥ v s)^2-∑c : Fin d,(v r c*v s c)^2 := by
  have h:=congrArg (MvPolynomial.eval (fun rc=>v rc.1 rc.2))
    (offdiagGramPolynomial_eq_inner_sq_sub_diagonal (d:=d) r s)
  have he:=congrArg (fun K : Mat m=>K r s) (offdiagGramPolynomial_eval v)
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2) (offdiagGramPolynomial d m r s)=offdiagGram v r s at he
  rw [he] at h
  simp only [map_sub,map_pow,innerProductPolynomial,map_sum,map_mul,MvPolynomial.eval_X,
    diagonalGramPolynomial,squareCoordinatePolynomial] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

 theorem erasePhysicalPair_inner (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b)
    (r s : Fin m) :
    erasePhysicalPair v a b r ⬝ᵥ erasePhysicalPair v a b s=
      v r ⬝ᵥv s-v r a*v s a-v r b*v s b := by
  have hterm (c : Fin d) : erasePhysicalPair v a b r c*erasePhysicalPair v a b s c=
      if c=a ∨ c=b then 0 else v r c*v s c := by
    by_cases hc : c=a ∨ c=b <;> simp [erasePhysicalPair,hc]
  simp only [dotProduct,hterm]
  exact sum_erase_pair a b hab _

 theorem erasePhysicalPair_fourth (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b)
    (r s : Fin m) :
    (∑c : Fin d,(erasePhysicalPair v a b r c*erasePhysicalPair v a b s c)^2)=
      (∑c : Fin d,(v r c*v s c)^2)-(v r a*v s a)^2-(v r b*v s b)^2 := by
  have hterm (c : Fin d) : (erasePhysicalPair v a b r c*erasePhysicalPair v a b s c)^2=
      if c=a ∨ c=b then 0 else (v r c*v s c)^2 := by
    by_cases hc : c=a ∨ c=b <;> simp [erasePhysicalPair,hc]
  simp only [hterm]
  exact sum_erase_pair a b hab _

 theorem pairCrossFeature_gram_entry (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b)
    (r s : Fin m) :
    (pairCrossFeature v a b*(pairCrossFeature v a b)ᵀ) r s=
      (v r a*v s a+v r b*v s b)*(v r ⬝ᵥv s-v r a*v s a-v r b*v s b) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  have hterm (c : Fin d) :
      pairCrossFeature v a b r (c,0)*pairCrossFeature v a b s (c,0)+
        pairCrossFeature v a b r (c,1)*pairCrossFeature v a b s (c,1)=
      if c=a ∨ c=b then 0 else (v r a*v s a+v r b*v s b)*(v r c*v s c) := by
    by_cases hc : c=a ∨ c=b
    · simp [pairCrossFeature,hc]
    · simp [pairCrossFeature,hc]
      ring
  simp only [hterm]
  rw [sum_erase_pair a b hab,←Finset.mul_sum]
  simp only [dotProduct]
  ring

/-- The actual Gram decomposes into the retained physical columns,
two cross-column feature blocks, and the single pair feature. -/
 theorem offdiagGram_eq_leavePair_update (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b) :
    offdiagGram v=gramAfterCross v a b+
      (2 : ℝ) • vecMulVec (angularOffdiagColumn v a b) (angularOffdiagColumn v a b) := by
  apply Matrix.ext
  intro r s
  simp only [gramAfterCross,gramWithoutPair,Matrix.add_apply,Matrix.smul_apply,
    vecMulVec_apply,angularOffdiagColumn,smul_eq_mul]
  rw [offdiagGram_entry_inner_square,offdiagGram_entry_inner_square,
    erasePhysicalPair_inner v a b hab,erasePhysicalPair_fourth v a b hab,
    pairCrossFeature_gram_entry v a b hab]
  ring

 theorem pairFeature_gram (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    pairFeature v a b*(pairFeature v a b)ᵀ=
      pairCrossFeature v a b*(pairCrossFeature v a b)ᵀ+
        vecMulVec (angularOffdiagColumn v a b) (angularOffdiagColumn v a b) := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,pairFeature,
    Sum.elim_inl,Sum.elim_inr,Matrix.add_apply,vecMulVec_apply,angularOffdiagColumn]
  simp

 theorem offdiagGram_sub_leavePair_eq_featureGram (v : Fin m → Fin d → ℝ)
    (a b : Fin d) (hab : a≠b) :
    offdiagGram v-gramWithoutPair v a b=
      (2 : ℝ) • (pairFeature v a b*(pairFeature v a b)ᵀ) := by
  rw [offdiagGram_eq_leavePair_update v a b hab,gramAfterCross,pairFeature_gram,smul_add]
  abel

 theorem leavePair_update_rank_le (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b) :
    (offdiagGram v-gramWithoutPair v a b).rank≤2*d+1 := by
  rw [offdiagGram_sub_leavePair_eq_featureGram v a b hab,←Matrix.smul_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have h:=Matrix.rank_le_card_width ((2 : ℝ) • pairFeature v a b)
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unique,mul_comm] using h

 theorem gramWithoutPair_posSemidef (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    (gramWithoutPair v a b).PosSemidef := offdiagGram_posSemidef _

 theorem gramAfterCross_posSemidef (v : Fin m → Fin d → ℝ) (a b : Fin d) :
    (gramAfterCross v a b).PosSemidef := by
  apply (gramWithoutPair_posSemidef v a b).add
  apply Matrix.PosSemidef.smul _ (by norm_num : (0 : ℝ)≤2)
  have h:=Matrix.posSemidef_self_mul_conjTranspose (pairCrossFeature v a b)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_sample_bridge` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment

noncomputable def gaussianColumnSample (d m : ℕ) : Measure (Fin d→ Fin m→ℝ) :=
  Measure.pi (fun _ : Fin d=>iidGaussian (Fin m) (d : ℝ≥0)⁻¹)

instance gaussianColumnSample_probability (d m : ℕ) : IsProbabilityMeasure (gaussianColumnSample d m) := by
  unfold gaussianColumnSample
  infer_instance

/-- The actual physical columns, with sample labels as their coordinates. -/
def sampleColumnTranspose (d m : ℕ) : (Fin m→ Fin d→ℝ) ≃ᵐ (Fin d→ Fin m→ℝ) where
  toFun v a r:=v r a
  invFun w r a:=w a r
  left_inv _:=rfl
  right_inv _:=rfl
  measurable_toFun:=by
    change Measurable (fun v : Fin m→ Fin d→ℝ=>fun a r=>v r a)
    fun_prop
  measurable_invFun:=by
    change Measurable (fun w : Fin d→ Fin m→ℝ=>fun r a=>w a r)
    fun_prop

/-- Transposing the actual normalized Gaussian sample gives independent
physical columns, each with the unchanged coordinate variance 1/d. -/
theorem measurePreserving_sampleColumnTranspose (d m : ℕ) :
    MeasurePreserving (sampleColumnTranspose d m) (gaussianSample d m) (gaussianColumnSample d m) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin m) ℝ)
      (iidGaussian (Fin d×Fin m) (d : ℝ≥0)⁻¹) (gaussianColumnSample d m) := by
    refine ⟨(MeasurableEquiv.curry (Fin d) (Fin m) ℝ).measurable,?_⟩
    have hh:=Measure.infinitePi_map_curry
      (fun (_ : Fin d) (_ : Fin m)=>gaussianReal 0 (d : ℝ≥0)⁻¹)
    simpa only [Measure.infinitePi_eq_pi,iidGaussian,gaussianColumnSample,iidGaussian] using hh
  have hs:=measurePreserving_piCongrLeft
    (fun _ : Fin d×Fin m=>gaussianReal 0 (d : ℝ≥0)⁻¹) (Equiv.prodComm (Fin m) (Fin d))
  change MeasurePreserving _ (iidGaussian (Fin m×Fin d) (d : ℝ≥0)⁻¹)
    (iidGaussian (Fin d×Fin m) (d : ℝ≥0)⁻¹) at hs
  convert hc.comp (hs.comp (measurePreserving_uncurry d m)) using 1
  rfl

theorem integral_sample_eq_physicalColumns (d m : ℕ) (f : (Fin m→ Fin d→ℝ)→ℝ) :
    (∫v,f v ∂gaussianSample d m)=
      ∫w,f ((sampleColumnTranspose d m).symm w) ∂gaussianColumnSample d m :=
  ((measurePreserving_sampleColumnTranspose d m).symm.integral_comp' f).symm

theorem integral_physicalColumns_eq_sample (d m : ℕ) (f : (Fin d→ Fin m→ℝ)→ℝ) :
    (∫w,f w ∂gaussianColumnSample d m)=
      ∫v,f (sampleColumnTranspose d m v) ∂gaussianSample d m :=
  ((measurePreserving_sampleColumnTranspose d m).integral_comp' f).symm

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_conditional_probability` -/

section

open MeasureTheory
open scoped Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment
variable {d m : ℕ}

/-- Refresh the two literal coordinate columns of the original sample. -/
def refreshPhysicalPair (v : Fin m→ Fin d→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    Fin m→ Fin d→ℝ:=fun r=>Function.update (Function.update (v r) a (x r)) b (y r)

 theorem transpose_refreshPair (w : Fin d→ Fin m→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    (sampleColumnTranspose d m).symm (refreshPair w a b x y)=
      refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b x y := by
  funext r c
  change (Function.update (Function.update w a x) b y c) r=
    Function.update (Function.update (fun c=>w c r) a (x r)) b (y r) c
  by_cases hb : c=b
  · subst c
    simp only [Function.update_self]
  · by_cases ha : c=a
    · subst c
      simp only [Function.update_of_ne hb,Function.update_self]
    · simp only [Function.update_of_ne hb,Function.update_of_ne ha]

 theorem erasePhysicalPair_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    erasePhysicalPair (refreshPhysicalPair v a b x y) a b=erasePhysicalPair v a b := by
  funext r c
  by_cases hb : c=b <;> by_cases ha : c=a <;>
    simp [erasePhysicalPair,refreshPhysicalPair,ha,hb]

 theorem gramWithoutPair_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    gramWithoutPair (refreshPhysicalPair v a b x y) a b=gramWithoutPair v a b := by
  unfold gramWithoutPair
  rw [erasePhysicalPair_refresh]

 theorem gramWithoutPair_transpose_refresh (w : Fin d→ Fin m→ℝ) (a b : Fin d) (x y : Fin m→ℝ) :
    gramWithoutPair ((sampleColumnTranspose d m).symm (refreshPair w a b x y)) a b=
      gramWithoutPair ((sampleColumnTranspose d m).symm w) a b := by
  rw [transpose_refreshPair,gramWithoutPair_refresh]

/-- A conditional two-fresh-physical-column tail transfers to the original
sample, paying the expectation of its retained-column bound. -/
theorem gaussianSample_probability_le_integral_of_columnPair_fiber
    {B : Set (Fin m→ Fin d→ℝ)} (hB : MeasurableSet B) (a b : Fin d)
    (g : (Fin d→ Fin m→ℝ)→ℝ) (hg : Integrable g (gaussianColumnSample d m))
    (hgn : ∀w,0≤ g w)
    (hfiber : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|
          refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b p.1 p.2∈B}≤
            ENNReal.ofReal (g w)) :
    gaussianSample d m B≤ ENNReal.ofReal (∫w,g w ∂gaussianColumnSample d m) := by
  let S : Set (Fin d→ Fin m→ℝ):=(sampleColumnTranspose d m).symm ⁻¹' B
  have hS : MeasurableSet S:=hB.preimage (sampleColumnTranspose d m).symm.measurable
  have hp : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|refreshPair w a b p.1 p.2∈S}≤ ENNReal.ofReal (g w) := by
    intro w
    simpa only [S,Set.mem_preimage,transpose_refreshPair] using hfiber w
  have hh:=pi_probability_le_integral_of_refreshPair_fiber hS a b g hg hgn hp
  have he : gaussianColumnSample d m S=gaussianSample d m B:=
    (measurePreserving_sampleColumnTranspose d m).symm.measure_preimage_equiv B
  change gaussianColumnSample d m S≤ ENNReal.ofReal (∫w,g w ∂gaussianColumnSample d m) at hh
  rw [he] at hh
  exact hh

/-- Constant conditional tail bounds require no integration of unbounded
statistics and no additional aspect or spectral event. -/
theorem gaussianSample_probability_le_of_columnPair_fiber
    {B : Set (Fin m→ Fin d→ℝ)} (hB : MeasurableSet B) (a b : Fin d)
    {C : ℝ} (hC : 0≤ C)
    (hfiber : ∀w,
      ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
        {p : (Fin m→ℝ)×(Fin m→ℝ)|
          refreshPhysicalPair ((sampleColumnTranspose d m).symm w) a b p.1 p.2∈B}≤
            ENNReal.ofReal C) :
    gaussianSample d m B≤ ENNReal.ofReal C := by
  simpa only [integral_const,probReal_univ,one_smul] using
    gaussianSample_probability_le_integral_of_columnPair_fiber hB a b (fun _=>C)
      (integrable_const _) (fun _=>hC) hfiber

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `pair_fiber_identity` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open MPInsertion.GaussianIBP GaussianProductQuadratic GaussianConditionalCubicMoment
  GaussianLinearHilbertMoment
variable {d m : ℕ}

 theorem refreshPhysicalPair_apply_left (v : Fin m→ Fin d→ℝ) (a b : Fin d) (hab : a≠b)
    (x y : Fin m→ℝ) (r : Fin m) : refreshPhysicalPair v a b x y r a=x r := by
  simp only [refreshPhysicalPair,Function.update_of_ne hab,Function.update_self]

 theorem refreshPhysicalPair_apply_right (v : Fin m→ Fin d→ℝ) (a b : Fin d)
    (x y : Fin m→ℝ) (r : Fin m) : refreshPhysicalPair v a b x y r b=y r := by
  simp only [refreshPhysicalPair,Function.update_self]

 theorem refreshPhysicalPair_apply_retained (v : Fin m→ Fin d→ℝ) (a b c : Fin d)
    (hca : c≠a) (hcb : c≠b) (x y : Fin m→ℝ) (r : Fin m) :
    refreshPhysicalPair v a b x y r c=v r c := by
  simp only [refreshPhysicalPair,Function.update_of_ne hca,Function.update_of_ne hcb]

/-- The pair feature in a refreshed fiber is exactly the coordinatewise
product of the two independent Gaussian columns. -/
 theorem angularOffdiagColumn_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (hab : a≠b)
    (x y : Fin m→ℝ) : angularOffdiagColumn (refreshPhysicalPair v a b x y) a b=coordinateProduct x y := by
  funext r
  simp only [angularOffdiagColumn,refreshPhysicalPair_apply_left v a b hab,
    refreshPhysicalPair_apply_right,coordinateProduct]

/-- The retained column is identical in both cubic blocks, while the
fresh factor is exactly the corresponding original physical column. -/
 theorem pairCrossFeature_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (hab : a≠b)
    (x y : Fin m→ℝ) (r : Fin m) (c : Fin d) (k : Fin 2) :
    pairCrossFeature (refreshPhysicalPair v a b x y) a b r (c,k)=
      if k=0 then x r*erasePhysicalPair v a b r c else y r*erasePhysicalPair v a b r c := by
  by_cases hc : c=a ∨ c=b
  · simp only [pairCrossFeature,hc,ite_true,erasePhysicalPair,mul_zero,ite_self]
  · have hca : c≠a:=fun h=>hc (Or.inl h)
    have hcb : c≠b:=fun h=>hc (Or.inr h)
    simp only [pairCrossFeature,hc,ite_false,refreshPhysicalPair_apply_left v a b hab,
      refreshPhysicalPair_apply_right,refreshPhysicalPair_apply_retained v a b c hca hcb,
      erasePhysicalPair]

/-- Symmetry identifies the literal cross-feature cubic with the exact
polynomial used by the dimension-free Gaussian cubic moment theorem. -/
 theorem coordinateProduct_cross_quadratic_eq_cubic (A : Mat m) (hA : A.IsSymm)
    (z x y : Fin m→ℝ) :
    (fun r=>x r*z r) ⬝ᵥ (A*ᵥcoordinateProduct x y)=cubicForm A z x y := by
  simp only [dotProduct,Matrix.mulVec,coordinateProduct,cubicForm,linearForm,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.apply j i]
  ring

 theorem coordinateProduct_cross_quadratic_eq_cubic_swap (A : Mat m) (hA : A.IsSymm)
    (z x y : Fin m→ℝ) :
    (fun r=>y r*z r) ⬝ᵥ (A*ᵥcoordinateProduct x y)=cubicForm A z y x := by
  have hxy : coordinateProduct x y=coordinateProduct y x:=by
    funext i
    exact mul_comm _ _
  rw [hxy]
  exact coordinateProduct_cross_quadratic_eq_cubic A hA z y x

/-- The complete actual two-block cross energy in a refreshed fiber is
exactly the sum of the two Gaussian cubic Hilbert energies. -/
 theorem pairCrossEnergy_refresh (v : Fin m→ Fin d→ℝ) (a b : Fin d) (hab : a≠b)
    (A : Mat m) (hA : A.IsSymm) (x y : Fin m→ℝ) :
    (∑c : Fin d×Fin 2,
      ((fun r=>pairCrossFeature (refreshPhysicalPair v a b x y) a b r c) ⬝ᵥ
        (A*ᵥangularOffdiagColumn (refreshPhysicalPair v a b x y) a b))^2)=
      cubicHilbertEnergy A (fun c r=>erasePhysicalPair v a b r c) x y+
        cubicHilbertEnergy A (fun c r=>erasePhysicalPair v a b r c) y x := by
  have h0 (c : Fin d) :
      (fun r=>pairCrossFeature (refreshPhysicalPair v a b x y) a b r (c,0))=
        fun r=>x r*erasePhysicalPair v a b r c := by
    funext r
    simp only [pairCrossFeature_refresh v a b hab,ite_true]
  have h1 (c : Fin d) :
      (fun r=>pairCrossFeature (refreshPhysicalPair v a b x y) a b r (c,1))=
        fun r=>y r*erasePhysicalPair v a b r c := by
    funext r
    simp only [pairCrossFeature_refresh v a b hab,show (1 : Fin 2)≠0 by decide,ite_false]
  rw [angularOffdiagColumn_refresh v a b hab]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp_rw [h0,h1,coordinateProduct_cross_quadratic_eq_cubic A hA,
    coordinateProduct_cross_quadratic_eq_cubic_swap A hA]
  rw [Finset.sum_add_distrib]
  rfl

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
