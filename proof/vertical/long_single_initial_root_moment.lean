import proof.vertical.long_masked_creation_moment
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.vertical.mp_collision_recurrence
import graph.vertical.fresh.boundary_eventual
import graph.vertical.initial.joint.receiver_ward
import graph.vertical.finite.forcing
import graph.vertical.root.initial_fresh_laplacian
import graph.vertical.initial.derivative.source_moment
import graph.vertical.normal.vector_moment_tools

/-!
# Long single initial root moment

This module collects the following parts, each in its own section:

- `long_single_initial_fresh_quadratic`
- `long_single_initial_fresh_quadratic_probability`
- `long_single_initial_image`
- `long_single_initial_prefix_metadata`
- `long_single_initial_root_coordinates`
- `long_single_initial_root_moment`
-/

/-! ## `long_single_initial_fresh_quadratic` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof WrapProductBridge
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
variable {d n k : ℕ}

noncomputable def freshEmbeddingEquiv (r : Fin (n+1)) :
    (Fin k ↪ Fin n) ≃ {s : Fin k ↪ Fin (n+1) // r∉Set.range s} where
  toFun s := ⟨s.trans r.succAboveEmb, by
    rintro ⟨j,hj⟩
    exact r.succAbove_ne (s j) hj⟩
  invFun s := ⟨fun j => (finSuccAboveEquiv r).symm
    ⟨s.val j,by intro hh;exact s.property ⟨j,hh⟩⟩, by
      intro i j hij
      have hh := congrArg (fun t => ((finSuccAboveEquiv r) t).val) hij
      apply s.val.injective
      simpa only [Equiv.apply_symm_apply] using hh⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro j
    change (finSuccAboveEquiv r).symm ((finSuccAboveEquiv r) (s j))=s j
    exact (finSuccAboveEquiv r).symm_apply_apply (s j)
  right_inv s := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    exact congrArg Subtype.val ((finSuccAboveEquiv r).apply_symm_apply _)

theorem quadratic_graph_labeling_sum (τ : BipartiteShape)
    (v : Fin n → Fin d → ℝ) (z : Fin d → ℝ) :
    z ⬝ᵥ (τ.matrix v *ᵥ z)=
      ∑s : Fin τ.squares ↪ Fin n,∑c : Fin τ.circles ↪ Fin d,
        z (c τ.left)*z (c τ.right)*τ.labelingWeight v s c := by
  rw [graph_matrix_eq_sum_units]
  simp only [Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,
    Fintype.sum_prod_type,Matrix.single_mulVec_eq,one_mul,dotProduct_single_one,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The actual fresh source coefficient is exactly a quadratic form whose
matrix is evaluated on the sample with that row deleted. -/
theorem rootPairFreshSampleWeight_eq_deleted_quadratic (τ : FramedShape)
    (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    rootPairFreshSampleWeight τ v r=
      freshQuadratic (fun w : Fin n → Fin d → ℝ=>τ.toShape.matrix w) r v := by
  rw [rootPairFreshSampleWeight_eq_sourceFresh]
  unfold sourceFreshSampleWeight freshQuadratic
  rw [quadratic_graph_labeling_sum]
  calc
    _ = ∑s : {s : Fin τ.squares ↪ Fin (n+1) // r∉Set.range s},
        ∑c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v r s.val c := by
      calc
        _ = ∑s∈Finset.univ.filter (fun s : Fin τ.squares ↪ Fin (n+1) => r∉Set.range s),
            ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s c := by
          rw [Finset.sum_filter]
        _ = _ := Finset.sum_subtype _ (by intro s;simp) _
    _ = _ := by
      symm
      apply Fintype.sum_equiv (freshEmbeddingEquiv (k:=τ.squares) r)
      intro s
      apply Finset.sum_congr rfl
      intro c _
      rfl

/-- The same identity for the original signed source combination. -/
theorem signedRootPairFresh_eq_deleted_quadratic (H : FramedCombination)
    (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    (∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)=
      freshQuadratic (fun w : Fin n → Fin d → ℝ=>evaluateFramed w H) r v := by
  simp_rw [rootPairFreshSampleWeight_eq_deleted_quadratic]
  simp only [freshQuadratic,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem evaluateFramed_measurable (H : FramedCombination) :
    Measurable (fun v : Fin n → Fin d → ℝ=>evaluateFramed v H) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (evaluateFramed_isPolyFn H i j).continuous.measurable

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_fresh_quadratic_probability` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  VerticalMPCollision VerticalLongFiniteCoefficients FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalRootPairWick FreshBoundaryMetadata MPInverse
variable {d n Dv T : ℕ}

/-- The signed actual fresh source coefficient, before any inverse receiver. -/
noncomputable def actualFreshCoefficient (H : FramedCombination)
    {m : ℕ} (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  ∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r

theorem actualFreshCoefficient_max_failure_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ1 : γ≤3/4) (hcal : (n+1 : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2) :
    gaussianSample d (n+1) {v | ∃r,
      8192*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ) < |actualFreshCoefficient H v r|} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz,hAz,actualFreshCoefficient]
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  let γ' : ℝ := 2*((n : ℝ)/(d : ℝ)^2)
  have hγ' : 0≤γ' := by dsimp [γ'];positivity
  have hγ'1 : γ'≤3/4 := by
    have hn : (n : ℝ)/(d : ℝ)^2≤(n+1 : ℝ)/(d : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hcal] at hn
    dsimp [γ']
    linarith only [hn,hγ1]
  have hcal' : (n : ℝ)/(d : ℝ)^2=γ'/2 := by dsimp [γ'];ring
  have hm : (n+1 : ℝ)≤(d : ℝ)^2 := by
    have hh : (n+1 : ℝ)/(d : ℝ)^2≤1 := by rw [hcal];linarith only [hγ1]
    exact (div_le_one (sq_pos_of_pos hdR)).mp hh
  have hmoment := integral_sourceMap_norm128_le (m:=n) hd H hH hsize hA hL1
    hγ' hγ'1 hcal' hsmall none (by simp)
  rw [sourceMap_none] at hmoment
  have hgood := freshQuadratic_max_failure_le hd
    (fun v : Fin n → Fin d → ℝ=>evaluateFramed v H) (evaluateFramed_measurable H)
    (fun v => evaluateFramed_horizontalSpace_isSymm v H hH)
    (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v H)
    (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn H) 128)
    (show 0< A*4^Dv by positivity) hmoment hm
  simpa only [actualFreshCoefficient,signedRootPairFresh_eq_deleted_quadratic] using hgood

/-- Original horizontal source and coefficient/vertex budgets. Every fresh
coefficient is small simultaneously, with any fixed inverse-square share.
This is unconditional; no extra spectral or norm gate is assumed. -/
theorem eventually_actualFreshCoefficient_max_failure_le (b : ℕ) (hb : 0< b) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount≤ Dv) →
      finiteCoefficientL1 H≤ A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → γ≤3/4 →
      gaussianSample d m {v | ∃r,
        8192*(A*4^Dv)*(d : ℝ)^(-7/16 : ℝ) < |actualFreshCoefficient H v r|} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ge_atTop (max 1 b)] with d hmeta hd H N Dv A hH hsize hL1 hA hbudget
  intro m γ hcal hγ1
  obtain ⟨hdpos,-,hsmall,-,-⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  have hbR : (0 : ℝ)< b := Nat.cast_pos.mpr hb
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hbD : (b : ℝ)≤ d := by exact_mod_cast (show b≤ d by omega)
  have hshare : 1/(d : ℝ)^5≤1/((b : ℝ)*(d : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hp : (d : ℝ)≤(d : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤3)
    nlinarith only [mul_le_mul_of_nonneg_right (hbD.trans hp) (sq_nonneg (d : ℝ))]
  cases m with
  | zero => simp
  | succ n =>
    have hc : (n+1 : ℝ)/(d : ℝ)^2=γ/2 := by simpa only [Nat.cast_add,Nat.cast_one] using hcal
    exact (actualFreshCoefficient_max_failure_le hdpos H hH hsize hA hL1 hγ1 hc hsmall).trans
      (ENNReal.ofReal_le_ofReal hshare)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_single_initial_image` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInsertion.GaussianIBP
  GaussianPolynomialEnergy HorizontalMPEvolution WrapTelescope
variable {d m : ℕ}

private theorem offdiagLift_pi_single (v : Fin m → Fin d → ℝ) (r : Fin m) (c : ℝ) :
    offdiagLift v (Pi.single r c) = c • offdiagFeature v r := by
  rw [offdiagLift_eq_sum]
  simp [Pi.single_apply]

/-- Literal sample coordinates of the initial newest-root single collision.
The two marked fresh columns remain inside their original finite sum. -/
noncomputable def rootSingleInitialCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
    Pi.single (S 0) (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (rootSingleMarkPolynomial τ S C))

theorem rootSingleBoundaryCollision_eq_offdiagLift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootSingleBoundaryCollision τ v = offdiagLift v (rootSingleInitialCoordinates τ v) := by
  rw [rootSingleInitialCoordinates,map_sum]
  simp only [map_sum,offdiagLift_pi_single]
  apply Matrix.ext
  intro i j
  rw [←rootSingleInitialPolynomial_eval]
  by_cases hij : i=j
  · subst j
    simp only [rootSingleInitialPolynomial,ite_true,map_zero,Matrix.sum_apply,Matrix.smul_apply,
      offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_true,smul_eq_mul,
      mul_zero,Finset.sum_const_zero]
  · simp only [rootSingleInitialPolynomial,map_sum,map_mul,MvPolynomial.eval_X,
      Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    ring

noncomputable def rootSingleCombinedInitialCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  ∑τ∈H.support,H τ • rootSingleInitialCoordinates τ v

theorem rootSingleCombinedInitial_eq_offdiagLift (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    rootSingleCombinedInitial H v = offdiagLift v (rootSingleCombinedInitialCoordinates H v) := by
  simp only [rootSingleCombinedInitial,rootSingleCombinedInitialCoordinates,map_sum,map_smul,
    rootSingleBoundaryCollision_eq_offdiagLift]

/-- Both actual initial terms lie in the physical constraint image before any
spectral estimate. Consequently their common polynomial receiver does too. -/
theorem initialJointPrefix_eq_offdiagLift (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
        (sourceDerivativeInitialCoordinates H v+rootSingleCombinedInitialCoordinates H v)) := by
  rw [sourceDerivativeInitial_eq_offdiagLift,rootSingleCombinedInitial_eq_offdiagLift,←map_add]
  exact offdiagLift_matrix_polynomial_intertwine v p _

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_prefix_metadata` -/

section

open Filter Asymptotics
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof Quantitative MPInverse
  OriginalEstimatesProof.CorePhysical VerticalLongFiniteCoefficients

/-- Every fixed polynomial source-degree cost fits the deliberately coarse
initial-coordinate energy gate, with any prescribed inverse-square reserve. -/
theorem eventually_initialPrefix_source_metadata (c : ℝ) (k b : ℕ) (hc : 0 ≤ c) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      4 ≤ d ∧ Dv+3*(mpLongInverseCap 0 d N+2)+1 ≤ d ∧
      (2*(fixedWordCoreBase (32*(Dv+mpLongInverseCap 0 d N+2)) : ℝ))/d ≤ 1/2 ∧
      (b : ℝ)*(c*(Dv+2 : ℝ)^k)^32 ≤ (d : ℝ)^77 := by
  let C : ℝ := (b : ℝ)*(c*3^k)^32
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=32*k)).const_mul_left C).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_ge_atTop (4 : ℕ),
    eventually_finiteCoefficient_metadata 0 (by norm_num)]
    with d hs hl hd hmeta N Dv hbudget
  obtain ⟨hdpos,hdim,hsmall,_⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hmaster : C*Real.log (d : ℝ)^(32*k) ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR.le] using hs)
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget,Nat.cast_nonneg N (α:=ℝ)]
  have hDv2 : (Dv+2 : ℝ) ≤ 3*Real.log (d : ℝ) := by linarith only [hDv,hl]
  refine ⟨hd,hdim,hsmall,?_⟩
  calc
    _ ≤ (b : ℝ)*(c*(3*Real.log (d : ℝ))^k)^32 := by gcongr
    _ = C*Real.log (d : ℝ)^(32*k) := by
      rw [mul_pow (3 : ℝ) (Real.log (d : ℝ)) k,
        show c*(3^k*Real.log (d : ℝ)^k)=(c*3^k)*Real.log (d : ℝ)^k by ring,
        mul_pow,←pow_mul,show k*32=32*k by omega]
      dsimp only [C]
      ring
    _ ≤ (d : ℝ) := hmaster
    _ ≤ (d : ℝ)^77 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1 ≤ 77)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_root_coordinates` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  MPInsertion.GaussianIBP GaussianPolynomialEnergy
variable {d m : ℕ}

/-- The actual old source with its fresh row and its two original boundary
coordinates, before the two new H₂ marks are attached. -/
noncomputable def rootInitialOldBase (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootInitialOldBasePolynomial τ S c)

/-- Exact summation of the two distinct new marks in the literal root
initial. The finite excluded-column factor is retained, including empty
label pools; no dimensional approximation is made. -/
theorem sum_rootSingleMarkPolynomial_eval_eq_fresh_hermite
    (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin (τ.squares+1) ↪ Fin m) :
    (∑C : Fin (τ.interior+4) ↪ Fin d,
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C))=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (v (S 0) a.val))*
            rootInitialOldBase τ v S c := by
  let F : (Fin (τ.interior+2) ↪ Fin d) → Fin d → ℝ := fun c a =>
    (sampleHermite d 2).eval (v (S 0) a)*rootInitialOldBase τ v S c
  have he (C : Fin (τ.interior+4) ↪ Fin d) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C)=
        (d : ℝ)⁻¹*(F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 0)+
          F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 1)) := by
    have hb := congrArg (MvPolynomial.eval (fun rc => v rc.1 rc.2))
      (rootSingleBasePolynomial_eq_old_base τ S C)
    change MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleBasePolynomial τ S C)=
      rootInitialOldBase τ v S (Fin.Embedding.tail (Fin.Embedding.tail C)) at hb
    simp only [rootSingleBasePolynomial,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval] at hb
    rw [rootSingleMarkPolynomial_eval]
    dsimp only [F]
    rw [←hb]
    ring_nf
    ac_rfl
  simp_rw [he]
  rw [←Finset.mul_sum]
  have hs := sum_root_two_fresh_marks (τ.interior+2) d F
  have hs' : (∑C : Fin (τ.interior+4) ↪ Fin d,
      (F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 0)+
        F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 1)))=
      2*((d-(τ.interior+2)-1 : ℕ) : ℝ)*
        ∑c : Fin (τ.interior+2) ↪ Fin d,∑a : ↥(Set.range c)ᶜ,F c a.val := by
    simpa only [Nat.add_assoc,show 2+2=4 by omega] using hs
  rw [hs']
  simp only [F,←Finset.sum_mul]
  ring

/-- Sample coordinates of the actual root initial after the two new
marks are summed out. Only unused columns are centered here. -/
noncomputable def rootInitialFreshHermiteCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑S : Fin (τ.squares+1) ↪ Fin m, if S 0=r then
    (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (v (S 0) a.val))*
          rootInitialOldBase τ v S c
    else 0

theorem rootSingleInitialCoordinates_eq_fresh_hermite
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    rootSingleInitialCoordinates τ v=rootInitialFreshHermiteCoordinates τ v := by
  funext r
  simp only [rootSingleInitialCoordinates,rootInitialFreshHermiteCoordinates,Finset.sum_apply,
    Pi.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hr : S 0=r
  · simp only [ite_eq_left hr,ite_eq_left hr.symm]
    exact sum_rootSingleMarkPolynomial_eval_eq_fresh_hermite τ v S
  · simp only [ite_eq_right hr,ite_eq_right (Ne.symm hr),Finset.sum_const_zero]

/-- This is the literal physical root matrix, with all signed source
coefficients kept inside the lift and every finite exclusion explicit. -/
theorem rootSingleCombinedInitial_eq_fresh_hermite_lift
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rootSingleCombinedInitial H v=
      CompressedLiftGram.offdiagLift v
        (∑τ∈H.support,H τ • rootInitialFreshHermiteCoordinates τ v) := by
  rw [rootSingleCombinedInitial_eq_offdiagLift]
  simp only [rootSingleCombinedInitialCoordinates,rootSingleInitialCoordinates_eq_fresh_hermite]

/-- The unused-column Hermite sum is the full row fluctuation minus the
literal old-column contribution. Injectivity counts each old column once. -/
theorem sum_unused_hermite_eq_full_sub_used {n : ℕ}
    (c : Fin n ↪ Fin d) (x : Fin d → ℝ) :
    (∑a : ↥(Set.range c)ᶜ,(sampleHermite d 2).eval (x a.val))=
      (∑a : Fin d,(sampleHermite d 2).eval (x a))-
        ∑a : Fin n,(sampleHermite d 2).eval (x (c a)) := by
  let : Fintype (Set.range c) := Subtype.fintype (fun a => a ∈ Set.range c)
  let f : Fin d → ℝ := fun a => (sampleHermite d 2).eval (x a)
  have hu : (∑a : Fin n,f (c a))=∑a : Set.range c,f a.val := by
    apply Fintype.sum_equiv (Equiv.ofInjective c c.injective)
    intro a
    rfl
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ Set.range c) f
  change (∑a : Set.range c,f a.val)+(∑a : ↥(Set.range c)ᶜ,f a.val)=∑a : Fin d,f a at hs
  change (∑a : ↥(Set.range c)ᶜ,f a.val)=(∑a : Fin d,f a)-∑a : Fin n,f (c a)
  rw [hu]
  linarith only [hs]

theorem sum_full_hermite_eq_row_fluctuation (hd : d ≠ 0) (x : Fin d → ℝ) :
    (∑a : Fin d,(sampleHermite d 2).eval (x a))=(∑a : Fin d,(x a)^2)-1 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,one_div,mul_inv_cancel₀ hdR]

/-- The exact root initial now separates a full radial fluctuation from
the excluded old columns, with the same finite source-dependent factor. -/
theorem sum_rootSingleMarkPolynomial_eval_eq_radial_sub_used
    (hd : d ≠ 0) (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin (τ.squares+1) ↪ Fin m) :
    (∑C : Fin (τ.interior+4) ↪ Fin d,
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C))=
      (2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
        (((∑a : Fin d,(v (S 0) a)^2)-1)*
          (∑c : Fin (τ.interior+2) ↪ Fin d,rootInitialOldBase τ v S c)-
          ∑c : Fin (τ.interior+2) ↪ Fin d,
            (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v (S 0) (c a)))*
              rootInitialOldBase τ v S c) := by
  rw [sum_rootSingleMarkPolynomial_eval_eq_fresh_hermite]
  simp_rw [sum_unused_hermite_eq_full_sub_used,sum_full_hermite_eq_row_fluctuation hd]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_root_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP HomogeneousSourceSlices
  HorizontalSpaceSupport UsedBoundaryMoments CompressedLiftGram
variable {d m Dv T : ℕ}

theorem initialDerivativeCoordinatesPolynomial_eq_sourceRows
    (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial K r=
      (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (fun i j=>K (i,j))-
      (2*((d : ℝ)⁻¹)^2) • sourceDoubleDerivativeRow r (fun i j=>K (i,j)) := by
  let M : PolyMat (Fin m×Fin d) d :=fun i j=>K (i,j)
  change initialDerivativeCoordinatesPolynomial K r=
    (d : ℝ)⁻¹ • sourceSingleDerivativeRow r M-
    (2*((d : ℝ)⁻¹)^2) • sourceDoubleDerivativeRow r M
  rw [sourceSingleDerivativeRow_eq_creation r M]
  simp only [smul_add,smul_smul]
  rw [show (d : ℝ)⁻¹*(2*(d : ℝ)⁻¹)=2*((d : ℝ)⁻¹)^2 by ring,
    add_sub_cancel_right]
  simp only [initialDerivativeCoordinatesPolynomial,Fintype.sum_prod_type]
  rfl

theorem initialDerivativeCoordinatesPolynomial_smul
    (a : ℝ) (K : Fin d×Fin d→ SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial (fun ij=>a • K ij) r=
      a • initialDerivativeCoordinatesPolynomial K r := by
  unfold initialDerivativeCoordinatesPolynomial
  rw [smul_comm a (d : ℝ)⁻¹]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [Derivation.map_smul,map_smul,smul_add]

/-- The two actual single-Hermite marks are the creation derivative coordinates
of the once-wrapped source. Both mixed-Hessian contributions are retained. -/
theorem rootSingleInitialCoordinates_eq_creation_eval (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    rootSingleInitialCoordinates τ v r=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialDerivativeCoordinatesPolynomial
          (fun ij=>τ.wrap.toShape.matrixPolynomial d m ij.1 ij.2) r) := by
  symm
  rw [initialDerivativeCoordinatesPolynomial_eq_sourceRows]
  simp only [map_sub,MvPolynomial.smul_eval]
  rw [←sourceSingleContraction_eq_actual_source_derivative,
    ←sourceDoubleContraction_eq_actual_source_hessian]
  simp only [sourceSingleContractionPolynomial,sourceDoubleContractionPolynomial,
    map_sum,Finset.mul_sum,rootSingleInitialCoordinates,Finset.sum_apply,Pi.single_apply]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro C _
  change Fin (τ.squares+1) ↪ Fin m at S
  change Fin (τ.interior+4) ↪ Fin d at C
  by_cases hr : r=S 0
  · subst r
    erw [wrapped_boundary_double_pderiv_root τ S C,wrapped_boundary_pderiv_root_zero τ S C,
      wrapped_boundary_pderiv_root_one τ S C]
    rw [rootSingleMarkPolynomial_eval]
    simp only [ite_true,map_add,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval,
      sampleHermite_two,eval_sub,eval_pow,eval_X,eval_C,one_div]
    let x0 := v (S 0) (C 0)
    let x1 := v (S 0) (C 1)
    let x2 := v (S 0) (C 2)
    let x3 := v (S 0) (C 3)
    let w := τ.toShape.labelingWeight v (Fin.Embedding.tail S)
      (Fin.Embedding.tail (Fin.Embedding.tail C))
    change (d : ℝ)⁻¹*(x0*(x0*x2*x3*w)+x1*(x1*x2*x3*w))-
      (2*((d : ℝ)⁻¹)^2)*(x2*x3*w) =
      (d : ℝ)⁻¹*((x0^2-(d : ℝ)⁻¹)+(x1^2-(d : ℝ)⁻¹))*x2*x3*w
    ring
  · have h0 : (0 : Fin (τ.interior+4)).val < 2 := by rw [Fin.val_zero]; omega
    have h1 : (1 : Fin (τ.interior+4)).val < 2 := by rw [Fin.val_one]; omega
    have hz0 : MvPolynomial.pderiv (r, C (0 : Fin (τ.wrap.interior+2)))
        (sourceLabelPolynomial τ.wrap S C) = 0 :=
      wrapped_boundary_pderiv_zero_of_ne_root τ S C r hr 0 h0
    have hz1 : MvPolynomial.pderiv (r, C (1 : Fin (τ.wrap.interior+2)))
        (sourceLabelPolynomial τ.wrap S C) = 0 :=
      wrapped_boundary_pderiv_zero_of_ne_root τ S C r hr 1 h1
    erw [hz0, hz1]
    simp only [hr,ite_false,map_zero,mul_zero,zero_add,sub_zero]

theorem framedPolynomial_sourceMap_zero (H : FramedCombination) :
    framedPolynomial d m (sourceMap H (some 0))=
      ∑τ∈H.support,H τ • τ.wrap.toShape.matrixPolynomial d m := by
  rw [framedPolynomial,sourceMap,Finsupp.linearCombination_mapDomain]
  rfl

theorem rootSingleCombinedInitialCoordinates_eq_creation_eval (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (r : Fin m) :
    rootSingleCombinedInitialCoordinates H v r=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (initialDerivativeCoordinatesPolynomial
          (fun ij=>framedPolynomial d m (sourceMap H (some 0)) ij.1 ij.2) r) := by
  rw [framedPolynomial_sourceMap_zero]
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  rw [initialDerivativeCoordinatesPolynomial_sum]
  simp only [map_sum,initialDerivativeCoordinatesPolynomial_smul,MvPolynomial.smul_eval,
    rootSingleCombinedInitialCoordinates,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    rootSingleInitialCoordinates_eq_creation_eval]

theorem rootSingleCombinedInitialCoordinates_isPolyFn
    (H : FramedCombination) (r : Fin m) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>rootSingleCombinedInitialCoordinates H v r) := by
  exact ⟨initialDerivativeCoordinatesPolynomial
    (fun ij=>framedPolynomial d m (sourceMap H (some 0)) ij.1 ij.2) r,
    fun v=>rootSingleCombinedInitialCoordinates_eq_creation_eval H v r⟩

theorem rootSingleCombinedInitialCoordinates_energy_integrable
    (H : FramedCombination) (q : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ=>
      (rootSingleCombinedInitialCoordinates H v ⬝ᵥ rootSingleCombinedInitialCoordinates H v)^q)
        (gaussianSample d m) := by
  have hh : IsPolyFn (fun v : Fin m→ Fin d→ℝ=>
      rootSingleCombinedInitialCoordinates H v ⬝ᵥ rootSingleCombinedInitialCoordinates H v) := by
    unfold dotProduct
    exact IsPolyFn.sum Finset.univ (fun r _=>
      (rootSingleCombinedInitialCoordinates_isPolyFn H r).mul
        (rootSingleCombinedInitialCoordinates_isPolyFn H r))
  exact (hh.pow q).integrable

/-- The finite original-source slice uses only its original graph degree;
there is no long-cap degree or exponential stem cost. -/
theorem expectation_rootSingleCoordinates_squareSlice_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    expectation d m (hilbertEnergyPolynomial (initialDerivativeCoordinatesPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m (sourceMap (framedSquareSlice H n) (some 0)) ij.1 ij.2))^16)≤
      (d : ℝ)^49*(4096*(Dv+2 : ℝ)*(A*4^Dv))^32 := by
  let G:=framedSquareSlice H n
  let K : Fin d×Fin d→ SamplePoly d m:=fun ij=>framedPolynomial d m (sourceMap G (some 0)) ij.1 ij.2
  have hK (ij : Fin d×Fin d) : K ij∈chaosSubmodule d (4*(n+1)) := by
    simpa only [K,G,sourceDepthCost,Nat.zero_add,Nat.add_zero] using
      sourceMap_squareSlice_chaos H (horizontalSpace_support hH) n (some 0) ij.1 ij.2
  have hs:=integral_sourceMap_squareSlice_frob16_le (d:=d) (m:=m) (Dv:=Dv) (T:=T)
    hd H hH hsize hA hL1 hγ hγ1 hcal hsmall n (some 0)
    (by intro r hr; cases hr; omega)
  have hs' : expectation d m (hilbertEnergyPolynomial K^16)≤
      (d : ℝ)^17*(4*(A*4^Dv))^32 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,K,G,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul] using hs
  have hh:=initialDerivativeCoordinatesPolynomial_moment_sixteen_le hd (4*(n+1)) K hK
  push_cast at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hdegree : (4*(n+1)+1 : ℝ)≤4*(Dv+2 : ℝ) := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    linarith only [hnR]
  have hcoeff : (4096*(m : ℝ)*(4*(n+1)+1 : ℝ)^2)^16≤
      (4096*(d : ℝ)^2*(4*(Dv+2 : ℝ))^2)^16 := by gcongr
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤(d : ℝ)^17*(4*(A*4^Dv))^32)).trans
  have hscale (x y z : ℝ) :
      (4096*x^2*(4*y)^2)^16*(x^17*(4*z)^32)=x^49*(1024*y*z)^32 := by ring
  calc
    _=(d : ℝ)^49*(1024*(Dv+2 : ℝ)*(A*4^Dv))^32 := hscale _ _ _
    _≤_ := by gcongr; norm_num

/-- Whole signed original-source coordinate moment. Homogeneous slices
are summed only after preserving each slice's complete source polynomial. -/
theorem integral_rootSingleCombinedInitialCoordinates_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (rootSingleCombinedInitialCoordinates H v ⬝ᵥ rootSingleCombinedInitialCoordinates H v)^16
        ∂gaussianSample d m)≤
      (d : ℝ)^49*(4096*(Dv+2 : ℝ)^2*(A*4^Dv))^32 := by
  let K (G : FramedCombination) : Fin d×Fin d→ SamplePoly d m :=
    fun ij=>framedPolynomial d m (sourceMap G (some 0)) ij.1 ij.2
  let P (G : FramedCombination) : Fin m→ SamplePoly d m :=initialDerivativeCoordinatesPolynomial (K G)
  let R : ℝ:=4096*(Dv+2 : ℝ)*(A*4^Dv)
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv:=hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hKsum : K H=∑n∈Finset.range (Dv+1),K (framedSquareSlice H n) := by
    have hh:=congrArg (fun G : FramedCombination=>framedPolynomial d m (sourceMap G (some 0)))
      (sum_framedSquareSlice H Dv hS)
    funext ij
    simpa only [K,framedPolynomial,sourceMap,Finsupp.mapDomain_finsetSum,map_sum,Matrix.sum_apply,Finset.sum_apply] using
      (congrArg (fun M=>M ij.1 ij.2) hh).symm
  have hPsum : P H=∑n∈Finset.range (Dv+1),P (framedSquareSlice H n) := by
    dsimp only [P]
    rw [hKsum]
    funext r
    have he : (∑n∈Finset.range (Dv+1),K (framedSquareSlice H n))=
        (fun ij=>∑n∈Finset.range (Dv+1),K (framedSquareSlice H n) ij) := by
      funext ij
      simp only [Finset.sum_apply]
    rw [he]
    simpa only [Finset.sum_apply] using initialDerivativeCoordinatesPolynomial_sum
      (Finset.range (Dv+1)) (fun n=>K (framedSquareSlice H n)) r
  have hi (n : ℕ) (_hn : n∈Finset.range (Dv+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ=>
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16)
        (gaussianSample d m) := by
    apply (integrable_eval (hilbertEnergyPolynomial (P (framedSquareSlice H n))^16)).congr
    exact Filter.Eventually.of_forall (fun v=>by
      simp only [map_pow,hilbertEnergyPolynomial,map_sum])
  have hMom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16
          ∂gaussianSample d m)≤(d : ℝ)^49*R^32 := by
    have hh:=expectation_rootSingleCoordinates_squareSlice_sixteen_le (d:=d) (m:=m) (Dv:=Dv) (T:=T) hd hm H hH hsize
      hA hL1 hγ hγ1 hcal hsmall n (by have hn':=Finset.mem_range.mp hn;omega)
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hilbertEnergyPolynomial,
      map_sum,P,K,R] using hh
  have hh:=integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (r : Fin m)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))
    ((d : ℝ)^49) R hi hMom
  have hEval (v : Fin m → Fin d → ℝ) (r : Fin m) :
      rootSingleCombinedInitialCoordinates H v r=
        (∑n∈Finset.range (Dv+1),
          MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r)) := by
    rw [rootSingleCombinedInitialCoordinates_eq_creation_eval H v r]
    change MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H r)=_
    rw [hPsum]
    simp only [Finset.sum_apply,map_sum]
  have he (v : Fin m → Fin d → ℝ) :
      (rootSingleCombinedInitialCoordinates H v ⬝ᵥ rootSingleCombinedInitialCoordinates H v)^16=
      (∑r : Fin m,(∑n∈Finset.range (Dv+1),
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))^2)^16 := by
    simp only [dotProduct,hEval,pow_two]
  simp_rw [←he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by dsimp [R]; positivity)
  have hcard : ((Finset.range (Dv+1)).card : ℝ)≤ Dv+2 := by
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only
  calc
    _≤(Dv+2 : ℝ)*R := mul_le_mul_of_nonneg_right hcard (by dsimp [R]; positivity)
    _=_ := by dsimp [R]; ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
