import graph.norm.correction
import model.invariance
import roadmap.critical_glue_block_sampling
import graph.centered.semicircle_trace_copies

/-!
# Critical

This module collects the following parts, each in its own section:

- `critical_backtrack_escape`: Cumulative finite backtracking corrections up to the escape level.
- `critical_collision_sum`: Collision propagation grouped by location
-/

/-! ## `critical_backtrack_escape` -/

section

/-! Cumulative finite backtracking corrections up to the escape level. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.BacktrackEscape

open EllipsoidFitting.Graph Quantitative HorizontalJoin OriginalEstimatesProof ProperRecursion

/-- A second trace estimate growing quadratically in the level costs four powers of the
escape length after summation and a single Markov bound. -/
theorem failure_le {d m J : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ s ∈ Finset.Ico 1 J,
      (∫v : Fin m → Fin d → ℝ, ((backtrackNormCorrection f s v)^2).trace ∂gaussianSample d m) ≤
        C*(s:ℝ)^2/d) :
    gaussianSample d m {v | ¬∑ s ∈ Finset.Ico 1 J, ‖backtrackNormCorrection f s v‖ ≤ 1/4} ≤
      ENNReal.ofReal (16*C*(J:ℝ)^4/d) := by
  classical
  let I := Finset.Ico 1 J
  let A := fun s (v : Fin m → Fin d → ℝ) => backtrackNormCorrection f s v
  let Y := fun v => (J:ℝ) * ∑s ∈ I, ((A s v)^2).trace
  let μ := gaussianSample d m
  let γ := (2:ℝ)*m/(d:ℝ)^2
  have hg : (m:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ]; ring
  have hn (s : ℕ) (hs : s ∈ I) (v) : ‖A s v‖^2 ≤ ((A s v)^2).trace :=
    norm_even_le_symmetric_trace (backtrackNormCorrection_isSymm hd hm hg f (Finset.mem_Ico.mp hs).1 v) (by decide : 0 < 1)
  have hi (s : ℕ) (hs : s ∈ I) : Integrable (fun v => ((A s v)^2).trace) μ :=
    (IsPolyFn.trace_pow (backtrackNormCorrection_isPolyFn hd hm hg f (Finset.mem_Ico.mp hs).1) 2).integrable
  have hc : (I.card:ℝ) ≤ J := by
    exact_mod_cast (show I.card ≤ J by simp [I])
  have hsq (v) : (∑s ∈ I, ‖A s v‖)^2 ≤ Y v := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun s => ‖A s v‖)
    simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at hh
    apply hh.trans
    exact mul_le_mul hc (Finset.sum_le_sum fun s hs => hn s hs v)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hY : Integrable Y μ := (integrable_finsetSum I hi).const_mul _
  have hsum : (∫v,Y v ∂μ) ≤ C*(J:ℝ)^4/d := by
    simp only [Y,integral_const_mul,integral_finsetSum I hi]
    calc
      _ ≤ (J:ℝ)* ∑_s ∈ I, C*(J:ℝ)^2/d := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
        intro s hs
        apply (hE s hs).trans
        have hle : (s:ℝ) ≤ J := by exact_mod_cast (Finset.mem_Ico.mp hs).2.le
        gcongr
      _ = (J:ℝ)*((I.card:ℝ)*(C*(J:ℝ)^2/d)) := by simp
      _ ≤ (J:ℝ)*((J:ℝ)*(C*(J:ℝ)^2/d)) := by gcongr
      _ = _ := by ring
  apply (measure_mono (t:={v | 1/16 ≤ Y v}) ?_).trans
  · have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => (sq_nonneg _).trans (hsq v)) hY (1/16)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 16*(C*(J:ℝ)^4/d) := by linarith only [hmark,hsum]
      _ = _ := by ring
  intro v hv
  have hbad : 1/4 < ∑s ∈ I, ‖A s v‖ := lt_of_not_ge hv
  exact (by nlinarith only [sq_nonneg ((∑s ∈ I, ‖A s v‖)-1/4),hbad] :
    (1/16:ℝ) ≤ (∑s ∈ I, ‖A s v‖)^2) |>.trans (hsq v)

/-- Uniform per-level trace bounds give a cumulative escape error at most a quarter with
probability tending to one whenever the fourth power of the horizon is sublinear. -/
theorem aggregate_good {m J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ)
    (hm : ∀ᶠ d : ℕ in atTop, 0 < m d) {C : ℝ} (hC : 0 ≤ C)
    (hJ : Tendsto (fun d : ℕ => (J d:ℝ)^4/d) atTop (𝓝 0))
    (hE : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 1 (J d),
      (∫v : Fin (m d) → Fin d → ℝ, ((backtrackNormCorrection (f d) s v)^2).trace
        ∂gaussianSample d (m d)) ≤ C*(s:ℝ)^2/d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (J d), ‖backtrackNormCorrection (f d) s v‖ ≤ 1/4) := by
  have hlim := ENNReal.tendsto_ofReal (hJ.const_mul (16*C))
  simp only [mul_zero,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le)
  filter_upwards [eventually_ge_atTop (1:ℕ),hm,hE] with d hd hm hE
  simpa only [mul_div_assoc] using failure_le hd hm (f d) hC hE

end EllipsoidFitting.Roadmap.BacktrackEscape

end

/-! ## `critical_collision_sum` -/

section

/-! # Collision propagation grouped by location -/
open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof

/-- Signed propagation from collision levels two and above. The weights are applied
before taking the operator norm. -/
noncomputable def laterCollisionSum {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val),
    activationCoefficients K j.val •
      ∑ s ∈ Finset.Ico 2 j.val, collisionConvolutionTerm f j.val s v

/-- Regroup the signed double sum before taking norms. The polynomial factor stays
on the left, so no commutativity of the random matrices is required. -/
theorem laterCollisionSum_by_location {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    laterCollisionSum K f v = ∑ s ∈ Finset.Ico 2 (12*K+2),
      aeval (evaluate v f) (collisionPropagator K s) * semicircleCollision f s v := by
  let D := 12*K+2
  let term := fun j s => activationCoefficients K j • collisionConvolutionTerm f j s v
  have hswap : (∑ j ∈ Finset.Ico 2 (D+1), ∑ s ∈ Finset.Ico 2 j, term j s) =
      ∑ s ∈ Finset.Ico 2 D, ∑ j ∈ Finset.Ico (s+1) (D+1), term j s :=
    Finset.sum_comm' (fun j s => by simp only [Finset.mem_Ico]; omega)
  unfold laterCollisionSum
  simp only [Finset.smul_sum,Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => if 2 ≤ j then ∑ s ∈ Finset.Ico 2 j, term j s else 0),
      ← Finset.sum_filter]
  have hset : (Finset.range (D+1)).filter (fun j => 2 ≤ j) = Finset.Ico 2 (D+1) := by
    ext j; simp [Finset.mem_Ico, and_comm]
  rw [hset,hswap]
  apply Finset.sum_congr rfl
  intro s _
  simp only [collisionPropagator,map_sum,Finset.sum_mul,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,term,collisionConvolutionTerm,D]

/-- Block matrix Cauchy–Schwarz for a signed sum of noncommuting products. -/
theorem norm_sum_products_sq_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → Mat d) :
    ‖∑ i, A i * B i‖^2 ≤ ‖∑ i, A i * (A i)ᵀ‖ * ‖∑ i, (B i)ᵀ * B i‖ := by
  let L : Matrix (Fin d) (ι × Fin d) ℝ := fun a i => A i.1 a i.2
  let R : Matrix (ι × Fin d) (Fin d) ℝ := fun i b => B i.1 i.2 b
  have hprod : L * R = ∑ i, A i * B i := by
    ext a b
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.sum_apply,Matrix.mul_apply,L,R]
  have hLt (i : ι × Fin d) (b : Fin d) : Lᴴ i b = A i.1 b i.2 := rfl
  have hRt (a : Fin d) (i : ι × Fin d) : Rᴴ a i = B i.1 i.2 a := rfl
  have hL : L*Lᴴ = ∑ i, A i*(A i)ᵀ := by
    ext a b
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.sum_apply,Matrix.mul_apply,hLt,Matrix.transpose_apply,L]
  have hR : Rᴴ*R = ∑ i, (B i)ᵀ*B i := by
    ext a b
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.sum_apply,Matrix.mul_apply,hRt,Matrix.transpose_apply,R]
  have hl := Matrix.l2_opNorm_conjTranspose_mul_self Lᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hl
  rw [←hprod,←hL,←hR,hl,Matrix.l2_opNorm_conjTranspose_mul_self]
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mul L R) 2
  calc _ ≤ _ := h
       _ = _ := by ring

private theorem mode_natDegree (n : ℕ) : (varianceChebyshev 1 n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [varianceChebyshev_add_two]
    apply (natDegree_sub_le _ _).trans (max_le _ _)
    · apply (natDegree_mul_le ..).trans
      rw [natDegree_X]
      omega
    · exact (natDegree_C_mul_le ..).trans (by omega)

/-- The location polynomials have at most the degree of the activation. -/
theorem collisionPropagator_degree_le (K s : ℕ) : (collisionPropagator K s).natDegree ≤ 12*K+2 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  exact (natDegree_C_mul_le ..).trans ((mode_natDegree _).trans (by omega))

/-- The pointwise squared location gains have bounded sum on the enlarged
spectral interval. Extending their sum as a single polynomial keeps the
bound independent of the number of collision locations. -/
theorem collisionPropagator_square_edge (K : ℕ) (S : Finset ℕ) {τ x : ℝ}
    (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1)
    (hx : |x| ≤ 2+τ) : ∑ s ∈ S, ((collisionPropagator K s).eval x)^2 ≤ Real.exp 4 := by
  let D := 12*K+2
  let p := ∑ s ∈ S, collisionPropagator K s ^ 2
  have hp : p.natDegree ≤ 2*D := by
    apply natDegree_sum_le_of_forall_le
    intro s _
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (collisionPropagator_degree_le _ _)
  have hscale' : ((2*D:ℕ):ℝ)*Real.sqrt τ ≤ 2 := by
    have h : (D:ℝ)*Real.sqrt τ ≤ 1 := by
      have hh : ((D:ℝ)*Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow,Real.sq_sqrt hτ]
      exact (sq_le_one_iff_abs_le_one _).mp hh |>.trans' (le_abs_self _)
    push_cast
    linarith only [h]
  have hpos (y : ℝ) : 0 ≤ ∑ s ∈ S, ((collisionPropagator K s).eval y)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := polynomial_bound_critical_edge_of_scale p (2*D) hp (by norm_num : (0:ℝ)≤2)
    zero_lt_one hτ hu hscale' (fun y hy => by
      simp only [p,eval_finsetSum,eval_pow,abs_of_nonneg (hpos y)]
      exact collisionPropagator_sum_sq_le K S (abs_le.mp hy)) hx
  simpa only [p,eval_finsetSum,eval_pow,abs_of_nonneg (hpos x),
    one_mul,show (2:ℝ)*2=4 by norm_num] using h

/-- Only the random collision square function remains in this deterministic bound
on the signed horizon tail. Its summands need not commute or be symmetric. -/
theorem laterCollisionSum_square_bound {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hW : QFBound (evaluate v f) (2+τ)) :
    ‖laterCollisionSum K f v‖^2 ≤ Real.exp 4 *
      ‖∑ s ∈ Finset.Ico 2 (12*K+2), (semicircleCollision f s v)ᵀ * semicircleCollision f s v‖ := by
  let S := Finset.Ico 2 (12*K+2)
  let W := evaluate v f
  let P := fun s => collisionPropagator K s
  let A := fun s : S => aeval W (P s.val)
  let E := fun s : S => semicircleCollision f s.val v
  have hA (s : S) : (A s).IsSymm := matrix_aeval_isSymm hW.1 _
  have hsum : ∑ s : S, A s * (A s)ᵀ = aeval W (∑ s ∈ S, P s^2) := by
    simp only [map_sum,map_pow,fun s => (hA s).eq,←sq,A]
    exact Finset.sum_attach S (fun s => (aeval W (P s))^2)
  have he := norm_aeval_le_of_QFBound hW (∑ s ∈ S,P s^2) (Real.exp_nonneg 4) (fun x hx => by
    have hpos : 0 ≤ ∑ s ∈ S, (eval x (P s))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [eval_finsetSum,eval_pow,abs_of_nonneg hpos]
    exact collisionPropagator_square_edge K S hτ hu hscale (abs_le.mpr hx))
  have h := norm_sum_products_sq_le A E
  rw [hsum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [laterCollisionSum_by_location]
  change ‖∑ s ∈ S, aeval W (P s) * semicircleCollision f s v‖^2 ≤
    Real.exp 4 * ‖∑ s ∈ S, (semicircleCollision f s v)ᵀ * semicircleCollision f s v‖
  simpa only [A,E,←Finset.attach_eq_univ,
    Finset.sum_attach S (fun s => aeval W (P s) * semicircleCollision f s v),
    Finset.sum_attach S (fun s => (semicircleCollision f s v)ᵀ * semicircleCollision f s v)] using h'

end EllipsoidFitting.Roadmap

end
