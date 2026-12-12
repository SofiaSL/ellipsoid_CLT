import roadmap.ridge
import proof.ridge.high_moment
import graph.polynomial.vertical.haar
import Mathlib.Analysis.MeanInequalities
import graph.polynomial.horizontal.direct
import graph.centered.semicircle_trace_copies
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.gaussian.pair_collision_probability

/-!
# Critical fresh diagonal

This module collects the following parts, each in its own section:

- `ridge_diag_moment`: All fixed moments for the spread diagonal ridge target
- `ridge_moment`: Uniform fixed-order trace moments of the capped ridge residual
- `ridge_trace_sum`: Dyadic trace moments of a signed sum
- `critical_fresh_diagonal`: High-probability fresh-column fluctuations in the horizontal collision
-/

/-! ## `ridge_diag_moment` -/

section

/-! # All fixed moments for the spread diagonal ridge target -/
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.RidgeMoment
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.RemainingScaffold.ProductVariance
  Graph.ProjectedIdentityRotation Graph.GramRankOne
open private u4_entry_abs_le from proof.ridge.diagonal_target

private theorem diag_second {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1) :
    (∫ v, (scaledDiag v lam (twoValuedPattern d)^2).trace ∂gaussianSample d m) ≤ d := by
  calc _ ≤ ∫ _v : Fin m → Fin d → ℝ, (d:ℝ) ∂gaussianSample d m := by
         apply integral_mono_of_nonneg
         · refine Filter.Eventually.of_forall (fun v => ?_)
           change (0:ℝ) ≤ (scaledDiag v lam (twoValuedPattern d)^2).trace
           simpa only [scaledDiag, mul_one] using trace_pow_two_mul_nonneg
             ((cappedDiagResidual_isSymm v lam (twoValuedPattern d)).smul (lam*Real.sqrt d)) 1
         · exact integrable_const _
         · refine .of_forall fun v => ?_
           have h := cappedDiagResidual_frob_le v hl (twoValuedPattern d)
           rw [twoValuedPattern_dotProduct hd, frobInner, (cappedDiagResidual_isSymm _ _ _).eq, ←sq] at h
           simp only [scaledDiag, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow,
             Real.sq_sqrt (Nat.cast_nonneg d)]
           exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
             rw [mul_one]; exact mul_le_of_le_one_left (Nat.cast_nonneg d) (pow_le_one₀ hl.le hu))
       _ = _ := by simp

/-- For the trace-free, two-valued unit diagonal, the normalized trace moments
of the rescaled residual are uniformly bounded at every fixed order. -/
theorem integral_scaled_diag_even (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 2 ≤ d → (m:ℝ) ≤ (d:ℝ)^2 → ∀ {lam : ℝ},
    0 < lam → lam ≤ 1 → (∫ v, (scaledDiag v lam (twoValuedPattern d)^(2*p)).trace
        ∂gaussianSample d m) ≤ C*d := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, ?_⟩
    intro d m hd _ lam hl hu
    simpa using diag_second (m:=m) hd hl hu
  | succ p hp ih =>
    obtain ⟨A,hA,hprev⟩ := ih
    obtain ⟨B,hB,hrow⟩ := diag_row_bound (p+1) (by omega)
    let C := 3*(A^2+1)+B*(1+A)
    have hA0 := zero_le_one.trans hA
    have hC : 1 ≤ C := by
      dsimp [C]
      nlinarith only [sq_nonneg A, mul_nonneg hB (by linarith : 0 ≤ 1+A)]
    refine ⟨C,hC,?_⟩
    intro d m hd hm lam hl hu
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1≤ d)
    have hd0 := zero_lt_one.trans_le hd1
    let X := twoValuedPattern d
    let F := fun {k : ℕ} (v : Fin k → Fin d → ℝ) => scaledDiag v lam X
    let K := lam*Real.sqrt (d:ℝ)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hx : X ⬝ᵥ X ≤ 1 := (twoValuedPattern_dotProduct hd).le
    have hs {k : ℕ} (v : Fin k → Fin d → ℝ) : (F v).IsSymm := (cappedDiagResidual_isSymm v lam X).smul _
    have hmeas {k : ℕ} (a b : Fin d) : Measurable (fun v : Fin k → Fin d → ℝ => F v a b) :=
      (measurable_cappedDiagResidual_entry lam X a b).const_mul _
    have hb {k : ℕ} (v : Fin k → Fin d → ℝ) (a b : Fin d) : |F v a b| ≤ K := by
      change |K*cappedDiagResidual v lam X a b| ≤ K
      rw [abs_mul,abs_of_nonneg hK]
      exact mul_le_of_le_one_right hK (u4_entry_abs_le v hl X hx a b)
    have hdel (i : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ => ridgeDeleteRow v i) := by
      unfold ridgeDeleteRow
      fun_prop
    have hes := variance_power_le_mean (p+1) F (fun i v => F (ridgeDeleteRow v i)) hs hmeas
      (fun i a b => (hmeas a b).comp (hdel i)) K hK hb (fun i v => hb (ridgeDeleteRow v i))
      (fun _ _ _ => by rw [ridgeDeleteRow_update])
    have hmean := pattern_mean_bound (m:=m) hd p F hs hmeas hK hb (fun U hU v => by
      simp only [F, scaledDiag, cappedDiagResidual_rotate U v lam X hU, conjugate_smul])
    have hI (k q : ℕ) : 0 ≤ ∫ v, (F v^(2*q)).trace ∂gaussianSample d k :=
      integral_nonneg (fun v => trace_pow_two_mul_nonneg (hs v) q)
    have h1 := pow_le_pow_left₀ (hI m p) (hprev hd hm hl hu) 2
    have h2 := pow_le_pow_left₀ (hI m 1) (diag_second (m:=m) hd hl hu) 2
    have htop : 3/(d:ℝ)*((∫ v, (F v^(2*p)).trace ∂gaussianSample d m)^2 +
        (∫ v, (F v^2).trace ∂gaussianSample d m)^2) ≤ 3*(A^2+1)*d := by
      apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 3/(d:ℝ))).trans_eq
      field_simp
    let V := fun k (i : Fin k) => ∫ v, frobInner (F v^(p+1) - F (ridgeDeleteRow v i)^(p+1))
        (F v^(p+1) - F (ridgeDeleteRow v i)^(p+1)) ∂gaussianSample d k
    have hsum : (∑ i, V m i) ≤ B*(1+A)*d := by
      cases m with
      | zero => simpa using (mul_nonneg (mul_nonneg hB (by linarith : 0 ≤ 1+A)) hd0.le)
      | succ k =>
        have hk : (k:ℝ) ≤ (d:ℝ)^2 := by push_cast at hm; linarith
        have hh := hprev hd hk hl hu
        have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow (by omega : 0< d) hl X hx (i : Fin (k+1)))
        simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        apply h.trans
        calc _ ≤ (d:ℝ)^2 * (B/(d:ℝ)^2 * ((1+A)*d)) := by
                  exact mul_le_mul hm (mul_le_mul_of_nonneg_left (by linarith only [hh,hd1]) (by positivity))
                    (mul_nonneg (by positivity) (by linarith only [hI k p])) (by positivity)
             _ = _ := by field_simp
    exact hes.trans ((add_le_add (hmean.trans htop) hsum).trans_eq (by dsimp [C]; ring))

end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_moment` -/

section

/-! # Uniform fixed-order trace moments of the capped ridge residual -/
open Matrix MeasureTheory
namespace EllipsoidFitting.Roadmap.RidgeMoment
open Graph.RemainingScaffold

/-- For every fixed positive order, the rescaled residual has bounded normalized
trace moment uniformly for all sample counts up to the squared dimension. -/
theorem integral_scaled_even (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 0 < d → (m:ℝ) ≤ (d:ℝ)^2 → ∀ {lam : ℝ},
    0 < lam → lam ≤ 1 →
    (∫ v, (((lam*Real.sqrt (d:ℝ)) • cappedRidgeResidual v lam)^(2*p)).trace
      ∂gaussianSample d m) ≤ C*d :=
  scaled_even_of_rows row_bound p hp

end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_trace_sum` -/

section

/-! # Dyadic trace moments of a signed sum

In an eigenbasis of the sum, scalar Hölder bounds each diagonal entry.
Repeated Cauchy–Schwarz on the diagonal of each summand keeps the trace
factor uniform in the matrix dimension.
-/
open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.RidgeExtrapolation
open EllipsoidFitting.Graph Graph.ProjectedIdentityRotation Graph.RemainingScaffold Graph.SchurRotation

private theorem diagonal_square_le {d : ℕ} {B : Mat d} (hB : B.IsSymm) (i : Fin d) :
    (B i i)^2 ≤ (B^2) i i := by
  rw [pow_two B, Matrix.mul_apply]
  have hh (j : Fin d) : B i j*B j i = (B i j)^2 := by rw [hB.apply j i, sq]
  simp_rw [hh]
  exact Finset.single_le_sum (f := fun j => (B i j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- The positive even dyadic orders, beginning at two. -/
def dyadic (k : ℕ) : ℕ := 2^(k+1)

theorem dyadic_eq_two_mul (k : ℕ) : dyadic k = 2*2^k := by simp [dyadic,pow_succ']

theorem dyadic_even (k : ℕ) : Even (dyadic k) := by rw [dyadic_eq_two_mul]; exact even_two_mul _

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity

private theorem diagonal_dyadic_le {d : ℕ} {B : Mat d} (hB : B.IsSymm) (i : Fin d) (k : ℕ) :
    (B i i)^(dyadic k) ≤ (B^(dyadic k)) i i := by
  induction k with
  | zero => exact diagonal_square_le hB i
  | succ k ih =>
    rw [show dyadic (k+1) = dyadic k * 2 by unfold dyadic; rw [pow_succ _ (k+1)],
      pow_mul,pow_mul]
    exact (pow_le_pow_left₀ ((dyadic_even k).pow_nonneg _) ih 2).trans (diagonal_square_le (hB.pow _) i)

private theorem abs_sum_even {q n : ℕ} (hq : Even q) (hpos : 0 < q) (f : Fin n → ℝ) :
    (∑ i, f i)^q ≤ (n:ℝ)^(q-1) * ∑ i, (f i)^q := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ f (p := (q:ℝ)) (by exact_mod_cast hpos)
  have hcast : (q:ℝ)-1 = ((q-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  simp only [Finset.card_univ,Fintype.card_fin,hcast,Real.rpow_natCast,hq.pow_abs] at hh
  calc _ = |∑ j, f j|^q := (hq.pow_abs _).symm
       _ ≤ (∑ j, |f j|)^q := pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
       _ ≤ _ := hh

private theorem diagonalization {d : ℕ} (q : ℕ) (W : Mat d) (hs : W.IsSymm) :
    ∃ (U : Rotation d) (b : Fin d → ℝ), conjugate U W = diagonal b ∧
      (W^q).trace = ∑ i, (b i)^q := by
  let H := Matrix.isHermitian_iff_isSymm.mpr hs
  let V : Rotation d := H.eigenvectorUnitary
  let b : Fin d → ℝ := H.eigenvalues
  have hw : W = conjugate V (diagonal b) := by
    have he := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  refine ⟨V⁻¹,b,?_,trace_pow_eq_sum_eigenvalues H q⟩
  calc conjugate V⁻¹ W = conjugate V⁻¹ (conjugate V (diagonal b)) := congrArg _ hw
       _ = _ := by rw [conjugate_comp,inv_mul_cancel]; simp [conjugate]

private theorem sum_diagonal {d n : ℕ} (U : Rotation d) (A : Fin n → Mat d) (b : Fin d → ℝ)
    (hd : conjugate U (∑ j, A j) = diagonal b) (i : Fin d) :
    b i = ∑ j, conjugate U (A j) i i := by
  have ht := congrArg (fun X : Mat d => X i i) hd.symm
  simpa only [conjugate, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.sum_apply, Matrix.diagonal_apply_eq] using ht

/-- No independence of the finitely many summands is required. -/
theorem trace_dyadic_sum_le {d n : ℕ} (k : ℕ) (A : Fin n → Mat d) (h : ∀ j, (A j).IsSymm) :
    ((∑ j, A j)^(dyadic k)).trace ≤ (n:ℝ)^(dyadic k-1) * ∑ j, ((A j)^(dyadic k)).trace := by
  have hs : (∑ j, A j).IsSymm := by
    change (∑ j, A j)ᵀ = _
    simp only [Matrix.transpose_sum, fun j => (h j).eq]
  obtain ⟨U,b,hd,ht⟩ := diagonalization (dyadic k) _ hs
  let B := fun j => conjugate U (A j)
  have hB (j) : (B j).IsSymm := by
    change (conjugate U (A j))ᵀ = _
    rw [conjugate_transpose, (h j).eq]
  have hp (i : Fin d) : (b i)^(dyadic k) ≤ (n:ℝ)^(dyadic k-1) * ∑ j, ((B j)^(dyadic k)) i i := by
    rw [sum_diagonal U A b hd i]
    apply (abs_sum_even (dyadic_even k) (dyadic_pos k) _).trans
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _ => diagonal_dyadic_le (hB j) i k)) (by positivity)
  have htrace (j : Fin n) : ((B j)^(dyadic k)).trace = ((A j)^(dyadic k)).trace := by
    change ((conjugate U (A j))^(dyadic k)).trace = _
    rw [←t5_conjugate_pow, trace_conjugate]
  have hsums : (∑ i, ∑ j, ((B j)^(dyadic k)) i i) = ∑ j, ((B j)^(dyadic k)).trace :=
    Finset.sum_comm
  calc
    _ = _ := ht
    _ ≤ ∑ i, (n:ℝ)^(dyadic k-1) * ∑ j, ((B j)^(dyadic k)) i i := Finset.sum_le_sum fun i _ => hp i
    _ = (n:ℝ)^(dyadic k-1) * ∑ j, ((B j)^(dyadic k)).trace := by rw [←Finset.mul_sum, hsums]
    _ = _ := congrArg (fun y : ℝ => (n:ℝ)^(dyadic k-1)*y) (Finset.sum_congr rfl fun j _ => htrace j)

theorem trace_sixteen_sum_le {d n : ℕ} (A : Fin n → Mat d) (h : ∀ j, (A j).IsSymm) :
    ((∑ j, A j)^16).trace ≤ (n:ℝ)^15 * ∑ j, ((A j)^16).trace :=
  trace_dyadic_sum_le 3 A h

end EllipsoidFitting.Roadmap.RidgeExtrapolation

end

/-! ## `critical_fresh_diagonal` -/

section

/-! # High-probability fresh-column fluctuations in the horizontal collision

After conditioning on the other columns, the centered diagonal entry is a
Gaussian quadratic form. The estimate below uses its actual random coefficient
energy and permits every fixed moment order, independently of the tree degrees.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.FreshDiagonal
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.GaussianLinearHilbertMoment
  Graph.GaussianProductQuadratic Graph.PhysicalColumnLeverage

/-- The part of the diagonal collision with zero conditional mean given the
other physical columns. -/
noncomputable def fluctuation {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  centeredQuadraticVariance (d:ℝ≥0)⁻¹ (diagonalCoefficient f s v i) (fun r => v r i)

/-- Exact decomposition into a fresh-column fluctuation and an explicit
conditional trace defect. -/
theorem collision_diagonal_eq {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 0 < s)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    randomCollisionPart f s v i i = fluctuation f s v i +
      ((d:ℝ)⁻¹*(diagonalCoefficient f s v i).trace -
        (if s=1 then normTerminalCoefficient (aspect d m) f d m else 0)) := by
  have h := diagonal_refresh hd hm hs f v i (fun r => v r i)
  have he : PhysicalColumnLeverage.restoreColumn v i (fun r => v r i) = v := by
    funext r j; by_cases hj : j=i <;> simp [PhysicalColumnLeverage.restoreColumn,hj]
  rw [he] at h
  rw [h]
  simp only [fluctuation,centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast]
  ring

private theorem coeff_measurable {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ) (i : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => diagonalCoefficient f s v i) := by
  have hr (t : ℕ) (a : Fin d) (b : Fin m) :
      Measurable (fun v : Fin m → Fin d → ℝ => rowCoefficients f t v i a b) := by
    apply (horizontalRecurrenceLevel_isPolyFn f t i a).continuous.measurable.comp
    apply Measurable.of_eval_matrix
    intro r j; by_cases hj : j=i <;> simp [PhysicalColumnLeverage.restoreColumn,hj]; fun_prop
  apply Measurable.of_eval_matrix
  intro a b
  simp only [diagonalCoefficient,Matrix.smul_apply,Matrix.add_apply,transpose_apply,Matrix.mul_apply,smul_eq_mul]
  exact measurable_const.fun_mul
    ((Finset.measurable_fun_sum _ fun j _ => (hr 1 j a).fun_mul (hr s j b)).fun_add
      (Finset.measurable_fun_sum _ fun j _ => (hr 1 j b).fun_mul (hr s j a)))

private def bad {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ) (u : ℝ) (i : Fin d) :
    Set (Fin m → Fin d → ℝ) :=
  {v | let P := diagonalCoefficient f s v i
       (d:ℝ)⁻¹*u*Real.sqrt (1+frobInner P P) < |fluctuation f s v i|}

private theorem measurable_bad {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ) (u : ℝ) (i : Fin d) :
    MeasurableSet (bad (m:=m) f s u i) := by
  have hm := coeff_measurable (m:=m) f s i
  have he (a b : Fin m) : Measurable (fun v => diagonalCoefficient f s v i a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hm)
  unfold bad fluctuation centeredQuadraticVariance
  simp only [frobInner_eq_sum,Matrix.trace,Matrix.diag,Matrix.mulVec,dotProduct]
  apply measurableSet_lt <;> fun_prop (disch := exact he _ _)

private theorem conditional_tail {d m : ℕ} (hd : 0 < d) (P : Mat m) (hP : P.IsSymm)
    {u : ℝ} (hu : 0 < u) (q : ℕ) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹
      {x | (d:ℝ)⁻¹*u*Real.sqrt (1+frobInner P P) < |centeredQuadraticVariance (d:ℝ≥0)⁻¹ P x|} ≤
      ENNReal.ofReal ((4*(q:ℝ)/u)^(2*q)) := by
  let ν := (d:ℝ≥0)⁻¹
  let R := (d:ℝ)⁻¹*u*Real.sqrt (1+frobInner P P)
  have hE := frobInner_self_nonneg P
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hE1 : 0<1+frobInner P P := by linarith
  have hR : 0< R := by dsimp only [R]; positivity
  have hi : Integrable (fun x => |centeredQuadraticVariance ν P x|^(2*q)) (iidGaussian (Fin m) ν) := by
    simpa only [Real.norm_eq_abs,abs_pow] using (integrable_centeredQuadraticVariance_pow ν P (2*q)).norm
  have h := GaussianPairCollisionProbability.nonnegative_moment_tail_le (iidGaussian (Fin m) ν)
    (fun x => |centeredQuadraticVariance ν P x|) (fun _ => abs_nonneg _) (2*q) hi R _ hR
    (integral_abs_centeredQuadraticVariance_even_le ν P hP q)
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hR _)]
  simp only [ν,NNReal.coe_inv,NNReal.coe_natCast,R,mul_pow,div_pow,
    pow_mul,Real.sq_sqrt hE1.le]
  have hpow := pow_le_pow_left₀ hE (by linarith : frobInner P P ≤ 1+frobInner P P) q
  field_simp [ne_of_gt hu, ne_of_gt hd']
  gcongr

/-- Uniformly over every physical column at level `s`, the fluctuation divided
by its own coefficient size has Gaussian quadratic tails. All finite signed
expansions and all moment orders are allowed. -/
theorem fluctuation_max_tail {d m : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ) (s : ℕ)
    {u : ℝ} (hu : 0 < u) (q : ℕ) :
    gaussianSample d m {v | ∃ i, let P := diagonalCoefficient f s v i
      (d:ℝ)⁻¹*u*Real.sqrt (1+frobInner P P) < |fluctuation f s v i|} ≤
      ENNReal.ofReal ((d:ℝ)*(4*(q:ℝ)/u)^(2*q)) := by
  let B := bad (d:=d) (m:=m) f s u
  have hb (i : Fin d) : gaussianSample d m (B i) ≤ ENNReal.ofReal ((4*(q:ℝ)/u)^(2*q)) := by
    apply gaussianSample_probability_le_of_columnPair_fiber (measurable_bad f s u i) i i (by positivity)
    intro w
    let v := (sampleColumnTranspose d m).symm w
    let ν := (d:ℝ≥0)⁻¹
    let μ := iidGaussian (Fin m) ν
    let P := diagonalCoefficient f s v i
    let F := {x | (d:ℝ)⁻¹*u*Real.sqrt (1+frobInner P P) < |centeredQuadraticVariance ν P x|}
    have he (x y : Fin m → ℝ) : refreshPhysicalPair v i i x y ∈ B i ↔ y ∈ F := by
      have heq : refreshPhysicalPair v i i x y = PhysicalColumnLeverage.restoreColumn v i y := by
        funext r j; by_cases hj : j=i <;> simp [refreshPhysicalPair,PhysicalColumnLeverage.restoreColumn,hj]
      rw [heq]
      have hc : diagonalCoefficient f s (PhysicalColumnLeverage.restoreColumn v i y) i = P := by
        simp only [P,diagonalCoefficient,rowCoefficients_refresh]
      simp only [B,bad,Set.mem_ofPred_eq,fluctuation,hc,F,PhysicalColumnLeverage.restoreColumn,ite_true,ν]
    change (μ.prod μ) {p | refreshPhysicalPair v i i p.1 p.2 ∈ B i} ≤ _
    simp only [he]
    exact ((measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage_le F).trans
      (conditional_tail hd P (diagonalCoefficient_isSymm _ _ _ _) hu q)
  apply (measure_mono (fun _ h => Set.mem_iUnion.mpr h)).trans ((measure_iUnion_fintype_le _ B).trans ?_)
  apply (Finset.sum_le_sum (fun i _ => hb i)).trans_eq
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- At every fixed subpower slack `η`, the simultaneous diagonal fluctuation
bound has any prescribed polynomial failure rate, uniformly over the level
and the signed expansion. -/
theorem fluctuation_max_subpower {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ (m : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ),
    gaussianSample d m {v | ∃ i, let P := diagonalCoefficient f s v i
      (d:ℝ)^(-1+η)*Real.sqrt (1+frobInner P P) < |fluctuation f s v i|} ≤
      ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (((A:ℝ)+2)/(2*η))
  have hq' := (div_lt_iff₀ (by positivity : 0<2*η)).mp hq
  let C := (4*(q:ℝ))^(2*q)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C] with d hd hC
  intro m f s
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h := fluctuation_max_tail (by omega : 0< d) f s (m:=m)
    (Real.rpow_pos_of_pos hd0 η) q
  rw [Real.rpow_add hd0,Real.rpow_neg_one]
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_pow,←Real.rpow_mul_natCast hd0.le]
  calc
    _ ≤ (d:ℝ)*((d:ℝ)/(d:ℝ)^(η*(2*q:ℕ))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (by positivity)) hd0.le
    _ = (d:ℝ)^(2-η*(2*q:ℕ)) := by
      rw [Real.rpow_sub hd0,Real.rpow_two]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith only [hq'])

end EllipsoidFitting.Roadmap.FreshDiagonal

end
