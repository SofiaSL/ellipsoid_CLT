import graph.vertical.tail_variance
import proof.progress.initial_insertion_defs
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.lifted_inverse_energy_event
import graph.vertical.gaussian.linear_hilbert_moment
import graph.offdiag.lift

/-!
# Ridge

This module collects the following parts, each in its own section:

- `ridge_moment_transfer`
- `ridge_polynomial`
- `ridge_integrability`
- `ridge_creation_ibp`
- `ridge_global_growth`
-/

/-! ## `ridge_moment_transfer` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialRidgeMomentTransfer
open ProperRecursion OriginalEstimatesProof Quantitative MPInverse
  VerticalCoarseEnvelope Progress.InitialInsertion

/-- A fixed polynomial in source size and the auxiliary logarithmic ridge
length is eventually smaller than one dimension power, uniformly in the
original budgets. -/
theorem eventually_ridge_degree_cost_le_dimension (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      C * ((Dv : ℝ) + ridgeLength d + 2)^k ≤ (d : ℝ) := by
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := k)).const_mul_left
    (C*1285^k)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hb
    push_cast at hb
    linarith only [hb, Nat.cast_nonneg N (α := ℝ)]
  have hb0 : (rawVertexBudget 0 Dv : ℝ) ≤ Real.log (d : ℝ) := by
    apply le_trans _ hb
    exact_mod_cast (show rawVertexBudget 0 Dv ≤ rawVertexBudget N Dv by
      unfold rawVertexBudget; omega)
  have hcap := mpLongInverseCap_le_log_multiple_of_budget (d := d) (N := 0) (Dv := Dv)
    (by norm_num : (0 : ℝ) ≤ 1280) hl hb0
  have hL : (ridgeLength d : ℝ) ≤ mpLongInverseCap 1280 d 0 := by
    exact_mod_cast (Nat.sub_le (mpLongInverseCap 1280 d 0) 2)
  have hW : (Dv : ℝ) + ridgeLength d + 2 ≤ 1285*Real.log (d : ℝ) := by
    norm_num at hcap
    linarith only [hcap, hL, hDv, hl]
  calc
    _ ≤ C*(1285*Real.log (d : ℝ))^k := by gcongr
    _ = (C*1285^k)*Real.log (d : ℝ)^k := by rw [mul_pow]; ring
    _ ≤ (d : ℝ) := (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hs)

theorem eventually_quarter_moment_le_original_radius (K : ℝ) (p : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (N Dv q : ℕ) (A RH : ℝ),
      0 ≤ A → 0 ≤ RH → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      (K*((Dv : ℝ)+ridgeLength d+2)^p*(A*4^Dv))^32/(d : ℝ)^11 ≤
        (rawGraphNoise d q N Dv A+(1+RH)*tailEnvelope (1/16 : ℝ) N)^32 /
          (1024*(d : ℝ)^2) := by
  filter_upwards [eventually_ridge_degree_cost_le_dimension
    (1024*K^32) (p*32) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with d hcost hd N Dv q A RH hA hRH hq hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let F : ℝ := A*4^Dv
  let W : ℝ := (Dv : ℝ)+ridgeLength d+2
  let B : ℝ := rawGraphNoise d q N Dv A+(1+RH)*tailEnvelope (1/16 : ℝ) N
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hnum : 1024*(K*W^p)^32 ≤ (d : ℝ) := by
    convert hcost N Dv hb using 1
    dsimp [W]
    rw [mul_pow, ←pow_mul]
    ring
  have hr : F*(d : ℝ)^(-1/4 : ℝ) ≤ B := by
    apply (quarter_radius_le_original_noise_add_tail hA hq).trans
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left (by unfold tailEnvelope; positivity)
      (by linarith only [hRH])
  have hp : ((d : ℝ)^(-1/4 : ℝ))^32 = ((d : ℝ)^8)⁻¹ := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num only [show (-1/4 : ℝ)*(32 : ℕ) = -(8 : ℕ) by norm_num]
    simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]
  have hrpow := pow_le_pow_left₀ (mul_nonneg hF (Real.rpow_nonneg hdR.le _)) hr 32
  rw [mul_pow, hp, ←div_eq_mul_inv] at hrpow
  have hcoef : (K*W^p)^32/(d : ℝ)^11 ≤ 1/(1024*(d : ℝ)^10) := by
    apply (div_le_div_iff₀ (pow_pos hdR _) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hnum (pow_nonneg hdR.le 10)
    convert hh using 1 <;> ring
  change (K*W^p*F)^32/(d : ℝ)^11 ≤ B^32/(1024*(d : ℝ)^2)
  calc
    _ = ((K*W^p)^32/(d : ℝ)^11)*F^32 := by ring
    _ ≤ (1/(1024*(d : ℝ)^10))*F^32 :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hF _)
    _ = (F^32/(d : ℝ)^8)/(1024*(d : ℝ)^2) := by
      field_simp [hdR.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hrpow (by positivity)

/-- An actual gated joint moment with d^-11 decay suffices for the unchanged
original-radius target. This adapter supplies no stochastic moment estimate. -/
theorem jointRidgeMomentEstimate_of_quarter_moment
    {ε K : ℝ} {p : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hmoment : ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination)
      (N Dv : ℕ) (A RH : ℝ), HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      Integrable (gatedRidgeMoment H (γ d) RH) (gaussianSample d (m d)) ∧
      (∫ v, gatedRidgeMoment H (γ d) RH v ∂gaussianSample d (m d)) ≤
        (K*((Dv : ℝ)+ridgeLength d+2)^p*(A*4^Dv))^32/(d : ℝ)^11) :
    JointRidgeMomentEstimate ε m γ 1 (1/16) := by
  unfold JointRidgeMomentEstimate
  filter_upwards [hmoment,eventually_quarter_moment_le_original_radius K p,
    eventually_sharpenedTraceOrder ε]
    with d hm hn hq H N Dv A RH hH hA hRH hb
  obtain ⟨hi,hm⟩ := hm H N Dv A RH hH hA hRH hb
  refine ⟨hi, hm.trans ?_⟩
  unfold pairRadius
  simpa only [one_mul] using
    hn N Dv (sharpenedTraceOrder ε d) A RH hA hRH hq.2.1 hb

end EllipsoidFitting.Graph.RemainingScaffold.InitialRidgeMomentTransfer

end

/-! ## `ridge_polynomial` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  RadialCoefficientTransfer
variable {d m : ℕ}

/-- Membership in the actual augmented polynomial class used by 01c. -/
def IsRidgePolynomial (f : (Fin m → Fin d → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial ((Fin m × Fin d) ⊕ (Fin m × Fin m)) ℝ,
    ∀ v, f v = ridgePolynomialTest p v

namespace IsRidgePolynomial

theorem of_isPolyFn {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) :
    IsRidgePolynomial f := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨MvPolynomial.rename Sum.inl p,fun v => ?_⟩
  simpa [ridgePolynomialTest,MvPolynomial.eval_rename] using hp v

theorem const (c : ℝ) : IsRidgePolynomial (fun _ : Fin m → Fin d → ℝ => c) :=
  of_isPolyFn (IsPolyFn.const c)

theorem coord (r : Fin m) (a : Fin d) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => v r a) :=
  of_isPolyFn (IsPolyFn.coord r a)

theorem ridge_entry (r s : Fin m) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ =>
      (ridgeMatrix (offdiagGram v) 1)⁻¹ r s) := by
  exact ⟨MvPolynomial.X (Sum.inr (r,s)),fun _ => by simp [ridgePolynomialTest]⟩

theorem add {f g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsRidgePolynomial f) (hg : IsRidgePolynomial g) :
    IsRidgePolynomial (fun v => f v + g v) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun v => by simp [ridgePolynomialTest, hp v,hq v]⟩

theorem mul {f g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsRidgePolynomial f) (hg : IsRidgePolynomial g) :
    IsRidgePolynomial (fun v => f v * g v) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun v => by simp [ridgePolynomialTest, hp v,hq v]⟩

theorem neg {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsRidgePolynomial f) :
    IsRidgePolynomial (fun v => -f v) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p,fun v => by simp [ridgePolynomialTest,hp v]⟩

theorem sub {f g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsRidgePolynomial f) (hg : IsRidgePolynomial g) :
    IsRidgePolynomial (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsRidgePolynomial f) (k : ℕ) :
    IsRidgePolynomial (fun v => f v^k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k,fun v => by simp [ridgePolynomialTest,hp v]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (Fin m → Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsRidgePolynomial (f i)) :
    IsRidgePolynomial (fun v => ∑ i ∈ s, f i v) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem matrix_mul {n k l : ℕ}
    {A : (Fin m → Fin d → ℝ) → Matrix (Fin n) (Fin k) ℝ}
    {B : (Fin m → Fin d → ℝ) → Matrix (Fin k) (Fin l) ℝ}
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j))
    (hB : ∀ i j, IsRidgePolynomial (fun v => B v i j)) (i : Fin n) (j : Fin l) :
    IsRidgePolynomial (fun v => (A v*B v) i j) := by
  simp only [Matrix.mul_apply]
  exact sum _ (fun k _ => (hA i k).mul (hB k j))

theorem matrix_pow {n : ℕ} {A : (Fin m → Fin d → ℝ) → Mat n}
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j)) (k : ℕ) (i j : Fin n) :
    IsRidgePolynomial (fun v => (A v^k) i j) := by
  induction k generalizing i j with
  | zero => simpa only [pow_zero,Matrix.one_apply] using const (if i=j then 1 else 0)
  | succ k ih =>
    simp only [pow_succ]
    exact matrix_mul ih hA i j

theorem trace_pow {n : ℕ} {A : (Fin m → Fin d → ℝ) → Mat n}
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j)) (k : ℕ) :
    IsRidgePolynomial (fun v => (A v^k).trace) := by
  simp only [Matrix.trace,Matrix.diag]
  exact sum _ (fun i _ => matrix_pow hA k i i)

theorem mulVec {n k : ℕ}
    {A : (Fin m → Fin d → ℝ) → Matrix (Fin n) (Fin k) ℝ}
    {w : (Fin m → Fin d → ℝ) → Fin k → ℝ}
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j))
    (hw : ∀ i, IsRidgePolynomial (fun v => w v i)) (i : Fin n) :
    IsRidgePolynomial (fun v => (A v*ᵥw v) i) := by
  simp only [Matrix.mulVec,dotProduct]
  exact sum _ (fun j _ => (hA i j).mul (hw j))

theorem offdiagLift {w : (Fin m → Fin d → ℝ) → Fin m → ℝ}
    (hw : ∀ i, IsRidgePolynomial (fun v => w v i)) (a b : Fin d) :
    IsRidgePolynomial (fun v => CompressedLiftGram.offdiagLift v (w v) a b) := by
  simp only [offdiagLift_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum
  intro r _
  apply (hw r).mul
  simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
  split_ifs
  · exact const 0
  · exact (coord r a).mul (coord r b)

end IsRidgePolynomial

theorem ridgeNeumannInverse_isRidgePolynomial (L : ℕ) (i j : Fin m) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ =>
      ridgeNeumannInverse (offdiagGram v) L i j) := by
  simp only [ridgeNeumannInverse,Matrix.sum_apply]
  exact IsRidgePolynomial.sum _ (fun k _ =>
    IsRidgePolynomial.matrix_pow IsRidgePolynomial.ridge_entry (k+1) i j)

theorem ridgeNeumannDerivative_isRidgePolynomial
    {D : (Fin m → Fin d → ℝ) → Mat m}
    (hD : ∀ i j, IsRidgePolynomial (fun v => D v i j)) (L : ℕ) (i j : Fin m) :
    IsRidgePolynomial (fun v => ridgeNeumannDerivative (offdiagGram v) (D v) L i j) := by
  unfold ridgeNeumannDerivative
  simp only [Matrix.sum_apply]
  apply IsRidgePolynomial.sum
  intro k _
  apply IsRidgePolynomial.sum
  intro l _
  apply IsRidgePolynomial.matrix_mul
  · apply IsRidgePolynomial.matrix_mul
    · exact IsRidgePolynomial.matrix_pow IsRidgePolynomial.ridge_entry (k-l)
    · apply IsRidgePolynomial.matrix_mul
      · apply IsRidgePolynomial.matrix_mul
        · exact fun i j => (IsRidgePolynomial.ridge_entry i j).neg
        · exact hD
      · exact IsRidgePolynomial.ridge_entry
  · exact IsRidgePolynomial.matrix_pow IsRidgePolynomial.ridge_entry l

theorem traceFreeDiagonalCoordinates_isRidgePolynomial (i : Fin m) (a : Fin d) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => traceFreeDiagonalCoordinates v i a) := by
  simp only [traceFreeDiagonalCoordinates,GramRankOne.traceFreeDiagonalCoordinate,
    dotProduct,div_eq_mul_inv]
  exact ((IsRidgePolynomial.coord i a).pow 2).sub
    ((IsRidgePolynomial.sum _ (fun b _ =>
      (IsRidgePolynomial.coord i b).mul (IsRidgePolynomial.coord i b))).mul
        (IsRidgePolynomial.const _))

theorem constraint_evaluateFramed_isRidgePolynomial (H : FramedCombination) (i : Fin m) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => constraintMap v (evaluateFramed v H) i) := by
  change IsRidgePolynomial (fun v => ∑ a, v i a * ∑ b, evaluateFramed v H a b * v i b)
  exact IsRidgePolynomial.sum _ (fun a _ => (IsRidgePolynomial.coord i a).mul
    (IsRidgePolynomial.sum _ (fun b _ =>
      (IsRidgePolynomial.of_isPolyFn (evaluateFramed_isPolyFn H a b)).mul
        (IsRidgePolynomial.coord i b))))

/-- The literal joint field, with every finite derivative tail retained,
belongs entrywise to the rational test class required by 01c. -/
theorem ridgeDerivativeInsertion_isRidgePolynomial (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (a b : Fin d) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => ridgeDerivativeInsertion H v a b) := by
  apply IsRidgePolynomial.sub
  · apply IsRidgePolynomial.offdiagLift
    exact IsRidgePolynomial.mulVec (ridgeNeumannInverse_isRidgePolynomial (ridgeLength d))
      (fun r => IsRidgePolynomial.of_isPolyFn (sourceDerivativeInitialCoordinates_isPolyFn H hH r))
  · apply IsRidgePolynomial.offdiagLift
    apply IsRidgePolynomial.mulVec
    · apply ridgeNeumannDerivative_isRidgePolynomial
      exact IsRidgePolynomial.matrix_mul traceFreeDiagonalCoordinates_isRidgePolynomial
        (fun i j => traceFreeDiagonalCoordinates_isRidgePolynomial j i)
    · exact constraint_evaluateFramed_isRidgePolynomial H

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_integrability` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  RadialCoefficientTransfer
variable {d m : ℕ}

theorem measurable_ridgePolynomialTest
    (p : MvPolynomial ((Fin m × Fin d) ⊕ (Fin m × Fin m)) ℝ) :
    Measurable (ridgePolynomialTest p) := by
  have hc : Continuous (fun v : Fin m → Fin d → ℝ => ridgeMatrix (offdiagGram v) 1) :=
    RadialRowDecoupling.continuous_split_offdiagGram.add continuous_const
  have hr (i j : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ =>
      (ridgeMatrix (offdiagGram v) 1)⁻¹ i j) := by
    simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
      hc.matrix_det.measurable.fun_inv.fun_mul
        (hc.matrix_adjugate.measurable.eval_matrix (i:=i) (j:=j))
  apply p.continuous_eval.measurable.comp
  apply measurable_pi_iff.mpr
  intro q
  cases q with
  | inl ra => exact (measurable_pi_apply ra.2).comp (measurable_pi_apply ra.1)
  | inr rs => exact hr rs.1 rs.2

theorem IsRidgePolynomial.measurable {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsRidgePolynomial f) : Measurable f := by
  obtain ⟨p,hp⟩ := hf
  have hh : f = ridgePolynomialTest p := funext hp
  rw [hh]
  exact measurable_ridgePolynomialTest p

/-- The regularity contract implies integrability of every actual augmented
polynomial test. Empty dimensions are handled without choosing coordinates. -/
theorem IsRidgePolynomial.integrable
    {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsRidgePolynomial f)
    (hReg : RidgePolynomialRegularity) :
    Integrable f (gaussianSample d m) := by
  by_cases hd : d=0
  · subst d
    have hh : f = fun _ => f 0 := by
      funext v
      congr 1
      ext r a
      exact Fin.elim0 a
    rw [hh]
    exact integrable_const _
  by_cases hm : m=0
  · subst m
    have hh : f = fun _ => f 0 := by
      funext v
      congr 1
      ext r
      exact Fin.elim0 r
    rw [hh]
    exact integrable_const _
  obtain ⟨p,hp⟩ := hf
  have hh : f = ridgePolynomialTest p := funext hp
  rw [hh]
  exact (hReg d m p ⟨0,Nat.pos_of_ne_zero hm⟩ ⟨0,Nat.pos_of_ne_zero hd⟩).2.1

/-- The explicit derivative closure in 01c keeps repeated IBP inside the
same augmented polynomial class. -/
theorem IsRidgePolynomial.samplePartial
    {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsRidgePolynomial f)
    (hReg : RidgePolynomialRegularity) (r : Fin m) (a : Fin d) :
    IsRidgePolynomial (samplePartial f r a) := by
  obtain ⟨p,hp⟩ := hf
  have hh : f = ridgePolynomialTest p := funext hp
  rw [hh]
  obtain ⟨p',hp'⟩ := (hReg d m p r a).2.2.2.2
  exact ⟨p',fun v => congrFun hp' v⟩

theorem IsRidgePolynomial.hasDerivAt
    {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsRidgePolynomial f)
    (hReg : RidgePolynomialRegularity) (r : Fin m) (a : Fin d)
    (v : Fin m → Fin d → ℝ) :
    HasDerivAt (fun t => f (perturbSampleRow v r (Pi.single a 1) t))
      (InitialInsertion.samplePartial f r a v) 0 := by
  obtain ⟨p,hp⟩ := hf
  have hh : f = ridgePolynomialTest p := funext hp
  simpa only [hh] using (hReg d m p r a).1 v

theorem measurable_ridge_polynomial_matrix {n : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j)) : Measurable A := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (hA i j).measurable

/-- The full norm moment is dominated by an augmented-polynomial trace.
No spectral gate is introduced into any differentiable test. -/
theorem integrable_ridge_polynomial_matrix_norm_four_mul
    (hReg : RidgePolynomialRegularity) {n q : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i j, IsRidgePolynomial (fun v => A v i j)) (hq : 0< q) :
    Integrable (fun v => ‖A v‖^(4*q)) (gaussianSample d m) := by
  have hprod (i j : Fin n) : IsRidgePolynomial (fun v => (A v*(A v)ᵀ) i j) :=
    IsRidgePolynomial.matrix_mul hA (fun i j => hA j i) i j
  have htrace := (IsRidgePolynomial.trace_pow hprod (2*q)).integrable hReg
  apply htrace.mono' ((measurable_ridge_polynomial_matrix A hA).norm.pow_const _).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => by
    change ‖‖A v‖^(4*q)‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact norm_four_mul_le_trace_mul_transpose (A v) hq)

theorem integrable_ridgeDerivativeInsertion_norm32 (hReg : RidgePolynomialRegularity)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    Integrable (fun v : Fin m → Fin d → ℝ => ‖ridgeDerivativeInsertion H v‖^32)
      (gaussianSample d m) := by
  have h := integrable_ridge_polynomial_matrix_norm_four_mul (d := d) (m := m) (q := 8) hReg _
    (ridgeDerivativeInsertion_isRidgePolynomial H hH) (by decide : 0<8)
  rwa [show 4 * 8 = 32 by norm_num] at h

theorem measurableSet_originalGates (H : FramedCombination) (γ RH : ℝ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | originalGates H γ RH v} := by
  simp only [originalGates, Set.setOf_and]
  apply MeasurableSet.inter
  · exact measurableSet_qfBound _
      (continuous_polynomial_matrix _ (evaluateFramed_isPolyFn H)).measurable RH
  · apply measurableSet_qfBound
    exact RadialRowDecoupling.continuous_split_offdiagGram.measurable.sub measurable_const

/-- The integrability conjunct in 01d follows from 01c alone, with the
actual signed source and finite ridge derivative. The quantitative inequality
is deliberately separate. -/
theorem integrable_gatedRidgeMoment (hReg : RidgePolynomialRegularity)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (γ RH : ℝ) :
    Integrable (gatedRidgeMoment H γ RH : (Fin m → Fin d → ℝ) → ℝ)
      (gaussianSample d m) := by
  exact (integrable_ridgeDerivativeInsertion_norm32 hReg H hH).indicator
    (measurableSet_originalGates H γ RH)

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_creation_ibp` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  GaussianPolynomialEnergy GaussianMehler
variable {d m : ℕ}

theorem hasDerivAt_samplePolynomial_eval (p : SamplePoly d m)
    (r : Fin m) (a : Fin d) (v : Fin m → Fin d → ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval
      (fun rc => perturbSampleRow v r (Pi.single a 1) t rc.1 rc.2) p)
      (MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,a) p)) 0 := by
  have hx (rc : Fin m × Fin d) : HasDerivAt
      (fun t => perturbSampleRow v r (Pi.single a 1) t rc.1 rc.2)
      (if (r,a)=rc then (1 : ℝ) else 0) 0 := by
    rcases rc with ⟨s,b⟩
    by_cases hs : s=r
    · subst s
      by_cases hb : b=a
      · subst b
        simpa [perturbSampleRow,Pi.single_apply] using (hasDerivAt_id (0 : ℝ)).const_add (v r a)
      · simpa [perturbSampleRow,Pi.single_apply,hb,Ne.symm hb] using
          hasDerivAt_const (0 : ℝ) (v r b)
    · simpa [perturbSampleRow,Pi.single_apply,hs,Ne.symm hs] using
        hasDerivAt_const (0 : ℝ) (v s b)
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℝ) c
  | add p q hp hq => convert! hp.add hq using 1 <;> simp only [map_add,Pi.add_def]
  | mul_X p rc hp =>
    have he : MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (MvPolynomial.pderiv (r,a) (p*MvPolynomial.X rc)) =
        MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,a) p) * v rc.1 rc.2 +
          MvPolynomial.eval (fun rc => v rc.1 rc.2) p * (if (r,a)=rc then 1 else 0) := by
      rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,MvPolynomial.eval_X,
        MvPolynomial.pderiv_X]
      by_cases hrc : rc=(r,a)
      · subst rc
        simp
      · simp [hrc,Ne.symm hrc]
    rw [he]
    convert! hp.mul (hx rc) using 1
    · funext t
      simp only [map_mul,MvPolynomial.eval_X,Pi.mul_apply]
    · simp only [perturbSampleRow_zero]

theorem samplePartial_samplePolynomial_eval (p : SamplePoly d m)
    (r : Fin m) (a : Fin d) :
    samplePartial (fun v : Fin m → Fin d → ℝ => MvPolynomial.eval (fun rc => v rc.1 rc.2) p) r a =
      fun v => MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,a) p) := by
  funext v
  exact (hasDerivAt_samplePolynomial_eval p r a v).deriv

theorem integral_ridge_coordinate_mul (hIBP : GaussianCoordinateIBP)
    (hReg : RidgePolynomialRegularity) (hd : 0< d) (r : Fin m) (a : Fin d)
    {F : (Fin m → Fin d → ℝ) → ℝ} (hF : IsRidgePolynomial F) :
    (∫ v, v r a * F v ∂gaussianSample d m) =
      (d : ℝ)⁻¹ * (∫ v, samplePartial F r a v ∂gaussianSample d m) := by
  exact hIBP d m hd r a F (samplePartial F r a)
    (hF.hasDerivAt hReg r a) (hF.integrable hReg)
    (((IsRidgePolynomial.coord r a).mul hF).integrable hReg)
    ((hF.samplePartial hReg r a).integrable hReg)

theorem samplePartial_ridge_mul (hReg : RidgePolynomialRegularity)
    {F Q : (Fin m → Fin d → ℝ) → ℝ}
    (hF : IsRidgePolynomial F) (hQ : IsRidgePolynomial Q) (r : Fin m) (a : Fin d) :
    samplePartial (fun v => F v * Q v) r a =
      fun v => samplePartial F r a v * Q v + F v * samplePartial Q r a v := by
  funext v
  simpa only [samplePartial,Pi.mul_def,perturbSampleRow_zero] using
    ((hF.hasDerivAt hReg r a v).mul (hQ.hasDerivAt hReg r a v)).deriv

/-- Gaussian creation transfers onto the complete rational test, retaining
every derivative of the receiver and every other moment copy. -/
theorem integral_creation_mul_ridge (hIBP : GaussianCoordinateIBP)
    (hReg : RidgePolynomialRegularity) (hd : 0< d) (r : Fin m) (a : Fin d)
    {F Q : (Fin m → Fin d → ℝ) → ℝ}
    (hF : IsRidgePolynomial F) (hQ : IsRidgePolynomial Q) :
    (∫ v, (v r a * F v - (d : ℝ)⁻¹ * samplePartial F r a v) * Q v
      ∂gaussianSample d m) =
    (d : ℝ)⁻¹ * (∫ v, F v * samplePartial Q r a v ∂gaussianSample d m) := by
  have hx := integral_ridge_coordinate_mul hIBP hReg hd r a (hF.mul hQ)
  rw [samplePartial_ridge_mul hReg hF hQ] at hx
  have h1 := (((IsRidgePolynomial.coord r a).mul hF).mul hQ).integrable hReg
  have h2 := ((hF.samplePartial hReg r a).mul hQ).integrable hReg
  have h3 := (hF.mul (hQ.samplePartial hReg r a)).integrable hReg
  simp_rw [sub_mul,mul_assoc ((d : ℝ)⁻¹)]
  rw [integral_sub h1 (h2.const_mul _),integral_const_mul]
  rw [integral_add h2 h3] at hx
  have hx' : (∫ v, v r a * F v * Q v ∂gaussianSample d m) =
      (d : ℝ)⁻¹ * ((∫ v, samplePartial F r a v * Q v ∂gaussianSample d m) +
        ∫ v, F v * samplePartial Q r a v ∂gaussianSample d m) := by
    simpa only [mul_assoc] using hx
  rw [hx']
  ring

theorem integral_polynomial_creation_mul_ridge (hIBP : GaussianCoordinateIBP)
    (hReg : RidgePolynomialRegularity) (hd : 0< d) (r : Fin m) (a : Fin d)
    (p : SamplePoly d m) {Q : (Fin m → Fin d → ℝ) → ℝ} (hQ : IsRidgePolynomial Q) :
    (∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2) (creationOperator d (r,a) p) * Q v
      ∂gaussianSample d m) =
    (d : ℝ)⁻¹ * (∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2) p *
      samplePartial Q r a v ∂gaussianSample d m) := by
  have hP : IsRidgePolynomial (fun v : Fin m → Fin d → ℝ =>
      MvPolynomial.eval (fun rc => v rc.1 rc.2) p) :=
    IsRidgePolynomial.of_isPolyFn ⟨p,fun _ => rfl⟩
  have hh := integral_creation_mul_ridge hIBP hReg hd r a hP hQ
  rw [samplePartial_samplePolynomial_eval] at hh
  simpa only [creationOperator_eval] using hh

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_global_growth` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  VerticalInverse GaussianLinearHilbertMoment MiddleTailSourceVariance
variable {d m : ℕ}

theorem integral_sampleSquaredNormSum_pow_le (hd : 0< d) (q : ℕ) :
    (∫v : Fin m → Fin d → ℝ, sampleSquaredNormSum v^q ∂gaussianSample d m)≤
      (2*(q : ℝ)*(m : ℝ))^q := by
  let H : Fin m→ Fin d→(Fin m×Fin d)→ℝ := fun r a z=>if (r,a)=z then 1 else 0
  have hh:=integral_gaussianSample_hilbert_even_le H q
  have he (v : Fin m → Fin d → ℝ) :
      (∑z : Fin m×Fin d,(∑r,∑a,v r a*H r a z)^2)=sampleSquaredNormSum v := by
    simp [H,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,Fintype.sum_prod_type,sampleSquaredNormSum,dotProduct,pow_two]
  have hc : (∑z : Fin m×Fin d,∑r : Fin m,∑a : Fin d,(H r a z)^2)=(m : ℝ)*(d : ℝ) := by
    have hz (z : Fin m×Fin d) : (∑r : Fin m,∑a : Fin d,(H r a z)^2)=1 := by
      rw [←Fintype.sum_prod_type (fun p : Fin m×Fin d=>H p.1 p.2 z^2)]
      simp only [H,ite_pow,one_pow,zero_pow (by decide : (2 : ℕ)≠0)]
      simp
    simp_rw [hz]
    simp
  simp_rw [he] at hh
  rw [hc] at hh
  apply hh.trans_eq
  rw [←mul_pow,←mul_pow]
  congr 1
  field_simp [(Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ)≠0)]

theorem vector_abs_le_sqrt_energy (w : Fin m→ℝ) (r : Fin m) :
    |w r|≤ Real.sqrt (w ⬝ᵥ w) := by
  apply (Real.le_sqrt (abs_nonneg _) (by simpa using dotProduct_star_self_nonneg w)).mpr
  rw [sq_abs]
  simpa only [dotProduct,←pow_two] using Finset.single_le_sum (fun i _=>sq_nonneg (w i)) (Finset.mem_univ r)

theorem offdiagLift_norm_le_sampleEnergy (v : Fin m→ Fin d→ℝ) (w : Fin m→ℝ) :
    ‖offdiagLift v w‖≤2*sampleSquaredNormSum v*Real.sqrt (w ⬝ᵥ w) := by
  have hb:=liftMap_qfBound_of_abs_le v w (fun r=>vector_abs_le_sqrt_energy w r)
  have ho:=qfBound_seedOffDiag hb
  have hS:=sampleSquaredNormSum_nonneg v
  have hn:=norm_le_of_qfBound ho (by positivity)
  change ‖offdiagLift v w‖≤_ at hn
  convert hn using 1
  ring

theorem norm_mulVec_energy_sqrt_le (B : Mat m) (w : Fin m→ℝ) :
    Real.sqrt ((B*ᵥw) ⬝ᵥ (B*ᵥw))≤‖B‖*Real.sqrt (w ⬝ᵥ w) := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · rw [mul_pow,Real.sq_sqrt (by simpa using dotProduct_star_self_nonneg w)]
    exact dotProduct_mulVec_self_le_l2_opNorm B w

theorem traceFreeFeatureGram_norm_le_sampleEnergy (hd : 0< d)
    (v : Fin m→ Fin d→ℝ) :
    ‖traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ‖≤
      (d : ℝ)*(sampleSquaredNormSum v)^2 := by
  let C:=traceFreeDiagonalCoordinates v
  have hrow (r : Fin m) : 0≤ v r ⬝ᵥ v r := by simpa using dotProduct_star_self_nonneg (v r)
  have hc (r : Fin m) (a : Fin d) : |C r a|≤ v r ⬝ᵥ v r := by
    have hx : (v r a)^2≤ v r ⬝ᵥ v r := by
      simpa only [dotProduct,←pow_two] using
        Finset.single_le_sum (fun b _=>sq_nonneg (v r b)) (Finset.mem_univ a)
    have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
    have hm0 : 0≤(v r ⬝ᵥ v r)/(d : ℝ) := div_nonneg (hrow r) (by positivity)
    have hm1 : (v r ⬝ᵥ v r)/(d : ℝ)≤ v r ⬝ᵥ v r :=
      div_le_self (hrow r) hd1
    change |(v r a)^2-(v r ⬝ᵥ v r)/(d : ℝ)|≤_
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v r a)],by linarith⟩
  have henergy : (∑r : Fin m,(v r ⬝ᵥ v r)^2)≤(sampleSquaredNormSum v)^2 := by
    simpa only [sampleSquaredNormSum] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (fun r _=>hrow r)
  have he : C*Cᵀ=∑a : Fin d,vecMulVec (fun r=>C r a) (fun r=>C r a) := by
    ext r s
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply]
  calc
    _=‖∑a : Fin d,vecMulVec (fun r=>C r a) (fun r=>C r a)‖ := by rw [←he]
    _≤∑a : Fin d,‖vecMulVec (fun r=>C r a) (fun r=>C r a)‖ := norm_sum_le _ _
    _≤∑a : Fin d,(sampleSquaredNormSum v)^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply (GramRankOne.norm_outer_self_le (fun r=>C r a)).trans
      apply le_trans _ henergy
      change (∑r : Fin m,C r a*C r a)≤_
      apply Finset.sum_le_sum
      intro r _
      have hh:=pow_le_pow_left₀ (abs_nonneg _) (hc r a) 2
      rw [sq_abs] at hh
      simpa only [pow_two] using hh
    _=_ := by simp

theorem ridgeDerivativeInsertion_norm_le_global (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m→ Fin d→ℝ) :
    ‖ridgeDerivativeInsertion H v‖≤
      2*(ridgeLength d : ℝ)*sampleSquaredNormSum v*
        Real.sqrt (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)+
      2*(d : ℝ)*(ridgeLength d : ℝ)^2*(sampleSquaredNormSum v)^4*‖evaluateFramed v H‖ := by
  let L : ℝ:=ridgeLength d
  let S:=sampleSquaredNormSum v
  let K:=evaluateFramed v H
  have hS : 0≤ S:=sampleSquaredNormSum_nonneg v
  have hK : K.IsSymm:=VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH
  have hKq : QFBound K ‖K‖ := by
    let _ : Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    have hs : IsSelfAdjoint K:=(Matrix.isHermitian_iff_isSymm.mpr hK).isSelfAdjoint
    have hh : QFBound (cfc (id : ℝ→ℝ) K) ‖K‖:=QFBound_cfc hK fun x hx=>by
      simpa only [id_eq,Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
    simpa only [cfc_id ℝ K hs] using hh
  have hfirst:= (offdiagLift_norm_le_sampleEnergy v
    (ridgeNeumannInverse (offdiagGram v) (ridgeLength d)*ᵥsourceDerivativeInitialCoordinates H v)).trans
    (mul_le_mul_of_nonneg_left (norm_mulVec_energy_sqrt_le _ _) (by positivity : 0≤2*S))
  have hri:=norm_ridgeNeumannInverse_le (offdiagGram v) (offdiagGram_posSemidef v) (ridgeLength d)
  have hsecond:=lifted_matrix_error_qfBound v hKq (norm_nonneg _) (by positivity : 0≤ L^2*((d : ℝ)*S^2))
    (ridgeNeumannDerivative (offdiagGram v)
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ) (ridgeLength d))
    (fun i j=>(abs_entry_le_l2_opNorm _ i j).trans
      ((norm_ridgeNeumannDerivative_le _ _ (offdiagGram_posSemidef v) (ridgeLength d)).trans
        (mul_le_mul_of_nonneg_left (traceFreeFeatureGram_norm_le_sampleEnergy hd v) (sq_nonneg L))))
  have hsecond':=norm_le_of_qfBound (qfBound_seedOffDiag hsecond) (by positivity)
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply hfirst.trans
    calc
      _≤2*S*((ridgeLength d : ℝ)*Real.sqrt
          (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)) := by gcongr
      _=_ := by ring
  · convert hsecond' using 1 <;> dsimp [L,S,K] <;> first | rfl | ring

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end
