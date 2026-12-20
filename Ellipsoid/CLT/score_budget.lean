import Ellipsoid.CLT.score_moment

/-!
# Expected cost of replacing the dependent weights

Each pair contributes an independent matrix of mean `-cos t • S`.
Taking the second moment of the sum separates this deterministic shift
from fluctuations of order `√(m*d)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d}

theorem pull {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ω' → E}
    (hf : MeasurePreserving f μ ν) (hF : Integrable F ν) :
    (∫ x, F (f x) ∂μ) = ∫ y, F y ∂ν := by
  rw [← hf.map_eq] at hF ⊢
  exact (integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable).symm

/-- The off-diagonal terms of the second moment reduce to the squared norm
of one mean. The remaining contribution is linear in the sample size. -/
theorem iid_norm_sum {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → E} {B K : ℝ}
    (m : ℕ) (hF : MemLp F 2 μ) (hm : ‖∫ x, F x ∂μ‖ ≤ K)
    (hB : (∫ x, ‖F x‖^2 ∂μ) ≤ B) :
    let ν := Measure.pi (fun _ : Fin m => μ)
    Integrable (fun z => ‖∑ i, F (z i)‖) ν ∧
    (∫ z, ‖∑ i, F (z i)‖ ∂ν)^2 ≤ m * (B + m*K^2) := by
  intro ν
  let f (i : Fin m) (z : Fin m → Ω) := F (z i)
  have hp (i : Fin m) : MeasurePreserving (fun z : Fin m → Ω => z i) ν μ :=
    measurePreserving_eval _ i
  have hi (i) : Integrable (f i) ν :=
    (hp i).integrable_comp_of_integrable (hF.integrable (by norm_num))
  have hind : iIndepFun f ν :=
    iIndepFun_pi (μ := fun _ : Fin m => μ) (X := fun _ => F) (fun _ => hF.aemeasurable)
  have hij (i j) : Integrable (fun z => ⟪f i z, f j z⟫) ν ∧
      (∫ z, ⟪f i z, f j z⟫ ∂ν) ≤ (if i = j then B else 0) + K^2 := by
    by_cases h : i = j
    · subst j
      simp only [real_inner_self_eq_norm_sq, ite_true]
      exact ⟨(hp i).integrable_comp_of_integrable hF.norm.integrable_sq,
        (pull (hp i) hF.norm.integrable_sq).le.trans (hB.trans (le_add_of_nonneg_right (sq_nonneg _)))⟩
    · have he := hind.indepFun h
      refine ⟨he.integrable_bilin (hi i) (hi j) (innerSL ℝ), ?_⟩
      have hm' (i) : (∫ z, f i z ∂ν) = ∫ x, F x ∂μ :=
        pull (hp i) (hF.integrable (by norm_num))
      have ha := he.integral_bilin (hi i) (hi j) (innerSL ℝ)
      change (∫ z, ⟪f i z, f j z⟫ ∂ν) = ⟪∫ z, f i z ∂ν, ∫ z, f j z ∂ν⟫ at ha
      simp only [hm', real_inner_self_eq_norm_sq] at ha
      rw [ha,ite_eq_right h,zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hl : MemLp (fun z => ‖∑ i, f i z‖) 2 ν :=
    (memLp_finsetSum univ (f:=f) (fun i _ => hF.comp_measurePreserving (hp i))).norm
  refine ⟨hl.integrable (by norm_num), ?_⟩
  have hv := variance_nonneg _ _ |>.trans_eq (variance_eq_sub hl)
  refine (sub_nonneg.mp hv).trans ?_
  simp only [Pi.pow_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij i j).1]
  refine (sum_le_sum fun i _ => ?_).trans_eq (show (∑ _i : Fin m, (B + m*K^2)) = _ by simp [mul_add])
  rw [integral_finsetSum _ fun j _ => (hij i j).1]
  simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun j _ => (hij i j).2)

/-! ## The deterministic part of the drift -/

private theorem mean_cross (h : Reference S) (A : MatE d) :
    (∫ x, ⟪A,cross S x⟫ ∂stdGaussianPi d) = 2*⟪A,S⟫ := by
  let T := toMat S * toMat A + toMat A * toMat S
  have ht : (toMat S)ᵀ = toMat S := by rw [← conjTranspose_eq_transpose_of_trivial,h.sym.eq]
  have he (x : Point d) : ⟪A,cross S x⟫ = x ⬝ᵥ (symPart T *ᵥ x) := by
    rw [symPart,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,dotProduct_add,
      mulVec_transpose,dotProduct_comm x (x ᵥ* T),← dotProduct_mulVec]
    unfold T
    rw [cross,inner_add_right,rank_inner,rank_inner,add_mulVec,dotProduct_add,
      ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x (toMat S),← mulVec_transpose,ht]
    ring
  have hp : ⟪A,S⟫ = (toMat S * toMat A).trace := by
    rw [real_inner_comm,← ofMat_toMat A,inner_ofMat,toMat_ofMat,frobInner,ht]
  simp_rw [he]
  rw [KS216.integral_quadForm_std (symPart_isHermitian _),trace_symPart]
  unfold T
  rw [trace_add,trace_mul_comm (toMat A),hp,two_mul]

/-- Averaging the auxiliary Gaussian removes both odd terms, and the
Gaussian second moment of the row leaves exactly the reference matrix. -/
theorem rowDrift_mean (h : Reference S) (t : ℝ)
    (hi : Integrable (rowDrift S t) (noiseLaw d)) :
    (∫ p, rowDrift S t p ∂noiseLaw d) = (-cos t) • S := by
  have hu : Integrable (fun u : ℝ => u) (gaussianReal 0 1) := by
    simpa using Graph.gaussian_pow_integrable 1 1
  have hu2 : (∫ u, u^2 ∂gaussianReal 0 1) = 1 := by
    simpa using integral_sq_pow_gaussian 1
  have hw (x : Point d) : (∫ u, rowDrift S t (u,x) ∂gaussianReal 0 1) =
      (-cos t/2) • cross S x := by
    let L := (sin t * (1-slopeSq S x) / √2) • row x + (-sin t * test S x / 2) • cross S x
    let Q := (-cos t/2) • cross S x
    have he (u : ℝ) : rowDrift S t (u,x) = u • L + u^2 • Q := by
      simp only [rowDrift,shift,stretch,L,Q]
      module
    simp_rw [he]
    rw [integral_add (hu.smul_const L) ((Graph.gaussian_pow_integrable 1 2).smul_const Q),
      integral_smul_const,integral_smul_const,integral_id_gaussianReal,hu2,zero_smul,
      zero_add,one_smul]
  rw [integral_prod_symm _ hi]
  refine ext_inner_left ℝ fun A => ?_
  rw [← integral_inner hi.integral_prod_right]
  simp_rw [hw,real_inner_smul_right]
  rw [integral_const_mul,mean_cross h]
  ring

/-- The expected drift costs at most `√(m*(12000000*d+m))` for every sample size.
Paper: Corollary 6.7 (alternative interpolation estimate). -/
theorem drift_cost_all_sizes (hd : 0 < d) (h : Reference S) :
    Cost X (Y (m:=m) S) (fieldSum S) √(m*(12000000*d+m)) := by
  intro t
  let ν := Measure.pi (fun _ : Fin m => noiseLaw d)
  have he : MeasurePreserving (fun x : H d m => fun i => (w x i,g x i)) (stdGaussian (H d m)) ν :=
    ((measurePreserving_arrowProdEquivProdArrow ℝ (Point d) (Fin m)
      (fun _ => gaussianReal 0 1) (fun _ => stdGaussianPi d)).symm _).comp (pair_law d m)
  obtain ⟨hl,hb⟩ := rowDrift_moment hd h t
  have ha : ‖∫ p, rowDrift S t p ∂noiseLaw d‖ ≤ 1 := by
    rw [rowDrift_mean h t (hl.integrable (by norm_num)),norm_smul,h.unit,mul_one,norm_neg,
      Real.norm_eq_abs]
    exact abs_cos_le_one t
  obtain ⟨hi,hj⟩ := iid_norm_sum m hl ha hb
  refine ⟨_, he.integrable_comp_of_integrable hi,fun x => ?_,(pull he hi).le.trans ?_⟩
  · rw [residual_eq S t h.sym,drift,← sum_add_distrib]
    exact le_rfl
  · simpa using Real.le_sqrt_of_sq_le hj

theorem drift_cost (hd : 0 < d) (hm : 20*d ≤ m) (h : Reference S) :
    Cost X (Y (m:=m) S) (fieldSum S) (13000000*m) := by
  intro t
  obtain ⟨R,hi,hr,hb⟩ := drift_cost_all_sizes (m:=m) hd h t
  refine ⟨R,hi,hr,hb.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  have hm' : (d:ℝ) ≤ m := by exact_mod_cast (show d ≤ m by omega)
  nlinarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m),sq_nonneg (m:ℝ)]

end EllipsoidFitting.CriticalCLT.Offset.Score
