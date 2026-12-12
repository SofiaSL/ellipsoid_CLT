import proof.seed.trace_bound
import proof.ridge.high_moment
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import proof.bounded_product_integration

/-!
# Matrix stein moment bound

This module collects the following parts, each in its own section:

- `active_passive_independence`
- `frozen_sample`
- `matrix_trace_derivative`
- `matrix_trace_sandwich`
- `matrix_series`
- `matrix_stein_moment`
- `matrix_stein_moment_bound`
-/

/-! ## `active_passive_independence` -/

section

open Matrix MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

variable {d m : ℕ}

noncomputable def activeSqNorms (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun i => if b i then sqNorms v i else 0

noncomputable def passiveSqNorms (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun i => if b i then 0 else sqNorms v i

noncomputable def frozenRadialData (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) : (Fin m → Fin d → ℝ) × (Fin m → ℝ) :=
  (unitRows v, passiveSqNorms b v)

@[fun_prop] theorem measurable_activeSqNorms (b : Fin m → Bool) :
    Measurable (activeSqNorms (d := d) b) := by
  apply Measurable.of_eval
  intro i
  cases hb : b i <;> simp only [activeSqNorms, hb, Bool.false_eq_true,
    ↓reduceIte, sqNorms] <;> fun_prop

@[fun_prop] theorem measurable_passiveSqNorms (b : Fin m → Bool) :
    Measurable (passiveSqNorms (d := d) b) := by
  apply Measurable.of_eval
  intro i
  cases hb : b i <;> simp only [passiveSqNorms, hb, Bool.false_eq_true,
    ↓reduceIte, sqNorms] <;> fun_prop

@[fun_prop] theorem measurable_frozenRadialData (b : Fin m → Bool) :
    Measurable (frozenRadialData (d := d) b) := by
  apply Measurable.prodMk _ (measurable_passiveSqNorms b)
  exact Measurable.of_eval fun i => measurable_unitDir.comp (measurable_pi_apply i)

private theorem indepFun_pi_of_rowwise
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → α) (Y : Fin m → Ω → β)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXY : ∀ i, IndepFun (X i) (Y i) μ) :
    IndepFun (fun v : Fin m → Ω => fun i => X i (v i))
      (fun v : Fin m → Ω => fun i => Y i (v i)) (Measure.pi fun _ : Fin m => μ) := by
  have hXM : Measurable (fun v : Fin m → Ω => fun i => X i (v i)) :=
    Measurable.of_eval fun i => (hX i).comp (measurable_pi_apply i)
  have hYM : Measurable (fun v : Fin m → Ω => fun i => Y i (v i)) :=
    Measurable.of_eval fun i => (hY i).comp (measurable_pi_apply i)
  have hpair : Measurable (fun v : Fin m → Ω => fun i => (X i (v i), Y i (v i))) :=
    Measurable.of_eval fun i => ((hX i).prodMk (hY i)).comp (measurable_pi_apply i)
  have hjoint (i : Fin m) : μ.map (fun x => (X i x, Y i x)) =
      (μ.map (X i)).prod (μ.map (Y i)) :=
    (hXY i).map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hXM.aemeasurable hYM.aemeasurable]
  rw [Measure.pi_map_pi (fun i => (hX i).aemeasurable),
    Measure.pi_map_pi (fun i => (hY i).aemeasurable)]
  have hcomp : (fun v : Fin m → Ω => ((fun i => X i (v i)), fun i => Y i (v i))) =
      MeasurableEquiv.arrowProdEquivProdArrow α β (Fin m) ∘
        (fun v i => (X i (v i), Y i (v i))) := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hpair,
    Measure.pi_map_pi (fun i => ((hX i).prodMk (hY i)).aemeasurable)]
  simp_rw [hjoint]
  exact (measurePreserving_arrowProdEquivProdArrow α β (Fin m) _ _).map_eq

/-- Joint independence from all active radii, after retaining every direction
and every passive squared norm. The mask is fixed. -/
theorem indepFun_frozenRadialData_activeSqNorms (hd : 0 < d) (b : Fin m → Bool) :
    IndepFun (frozenRadialData (d := d) b) (activeSqNorms b) (gaussianSample d m) := by
  let X (i : Fin m) (x : Fin d → ℝ) := (unitDir x, if b i then 0 else x ⬝ᵥ x)
  let Y (i : Fin m) (x : Fin d → ℝ) := if b i then x ⬝ᵥ x else 0
  have : IsProbabilityMeasure (gaussianPoint d) := by unfold gaussianPoint; infer_instance
  have hX (i : Fin m) : Measurable (X i) := by
    apply Measurable.prodMk measurable_unitDir
    cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hY (i : Fin m) : Measurable (Y i) := by
    dsimp only [Y]
    cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hXY (i : Fin m) : IndepFun (X i) (Y i) (gaussianPoint d) := by
    cases hb : b i
    · simpa only [X, Y, hb, Bool.false_eq_true, ↓reduceIte] using
        (indepFun_const_right (fun x : Fin d → ℝ => (unitDir x, x ⬝ᵥ x)) (0 : ℝ)
          (μ := gaussianPoint d))
    · simpa only [X, Y, hb, ↓reduceIte, Function.comp_def, id_eq] using
        ((indepFun_unitDir_sqNorm hd).comp
          (show Measurable (fun x : Fin d → ℝ => (x, (0 : ℝ))) from
            measurable_id.prodMk measurable_const) measurable_id)
  have h := indepFun_pi_of_rowwise (gaussianPoint d) X Y hX hY hXY
  have h' := h.comp
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin m)).measurable
    measurable_id
  exact h'

/-- The active squared norms retain their original product marginal. Passive
coordinates are deterministic zeros; no conditioning or cutoff changes this law. -/
theorem map_activeSqNorms_eq_pi (b : Fin m → Bool) :
    (gaussianSample d m).map (activeSqNorms b) =
      Measure.pi (fun i : Fin m => if b i then
        (gaussianPoint d).map (fun x : Fin d → ℝ => x ⬝ᵥ x) else Measure.dirac 0) := by
  have : IsProbabilityMeasure (gaussianPoint d) := by unfold gaussianPoint; infer_instance
  unfold gaussianSample activeSqNorms sqNorms
  rw [Measure.pi_map_pi (fun i => (show Measurable
    (fun x : Fin d → ℝ => if b i then x ⬝ᵥ x else 0) from by
      cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop).aemeasurable)]
  congr 1
  funext i
  cases b i <;> simp

/-- The exact joint law used to freeze directions and passive radii before
applying a fresh independent Gaussian-radius estimate to the active block. -/
theorem map_frozenRadialData_activeSqNorms (hd : 0 < d) (b : Fin m → Bool) :
    (gaussianSample d m).map (fun v => (frozenRadialData b v, activeSqNorms b v)) =
      ((gaussianSample d m).map (frozenRadialData b)).prod
        (Measure.pi (fun i : Fin m => if b i then
          (gaussianPoint d).map (fun x : Fin d → ℝ => x ⬝ᵥ x) else Measure.dirac 0)) := by
  have : IsProbabilityMeasure (gaussianSample d m) := by unfold gaussianSample; infer_instance
  rw [(indepFun_frozenRadialData_activeSqNorms hd b).map_prod_eq_prod_map_map
    (measurable_frozenRadialData b).aemeasurable (measurable_activeSqNorms b).aemeasurable,
    map_activeSqNorms_eq_pi]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `frozen_sample` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
variable {d m : ℕ}

theorem sqrt_sqNorm_smul_unitDir (x : Fin d → ℝ) :
    Real.sqrt (x ⬝ᵥ x) • unitDir x=x := by
  by_cases hx : x=0
  · simp [hx,unitDir]
  · have hnonneg : 0≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _=>mul_self_nonneg (x i))
    have hne : x ⬝ᵥ x≠0 := fun he=>hx (dotProduct_self_eq_zero.mp he)
    have hpos : 0< x ⬝ᵥ x := lt_of_le_of_ne hnonneg hne.symm
    rw [unitDir,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',one_smul]

/-- Restore passive rows from their directions and squared norms, while
keeping active rows at unit length. Arbitrary frozen inputs are permitted. -/
noncomputable def rebuildFrozenSample (b : Fin m → Bool)
    (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) : Fin m → Fin d → ℝ :=
  fun i=>if b i then z.1 i else Real.sqrt (z.2 i) • z.1 i

@[fun_prop] theorem measurable_rebuildFrozenSample (b : Fin m → Bool) :
    Measurable (rebuildFrozenSample (d:=d) b) := by
  apply Measurable.of_eval
  intro i
  cases hi : b i
  · simp only [rebuildFrozenSample,hi,Bool.false_eq_true,ite_false]
    exact (((measurable_pi_apply i).comp measurable_snd).sqrt).smul
      ((measurable_pi_apply i).comp measurable_fst)
  · simp only [rebuildFrozenSample,hi,ite_true]
    exact (measurable_pi_apply i).comp measurable_fst

theorem rebuildFrozenSample_frozenRadialData (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) :
    rebuildFrozenSample b (frozenRadialData b v)=
      fun i=>if b i then unitDir (v i) else v i := by
  funext i
  cases hi : b i
  · simpa only [rebuildFrozenSample,frozenRadialData,passiveSqNorms,hi,
      Bool.false_eq_true,ite_false,unitRows_eq_unitDir,sqNorms] using
      sqrt_sqNorm_smul_unitDir (v i)
  · simp only [rebuildFrozenSample,frozenRadialData,hi,ite_true,unitRows_eq_unitDir]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `matrix_trace_derivative` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d : ℕ}

theorem hasDerivAt_matrix_trace {F : ℝ → Mat d} {D : Mat d} {t : ℝ}
    (hF : HasDerivAt F D t) :
    HasDerivAt (fun s => (F s).trace) D.trace t := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hF

@[fun_prop] theorem contDiff_matrix_trace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {F : E → Mat d} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x => (F x).trace) := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.contDiff.comp hF

@[fun_prop] theorem continuous_matrix_trace {E : Type*} [TopologicalSpace E]
    {F : E → Mat d} (hF : Continuous F) : Continuous (fun x => (F x).trace) := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.continuous.comp hF

/-- Derivative of the actual matrix trace test used in a rowwise Stein
step. All ordered sandwich terms are retained. -/
theorem hasDerivAt_trace_matrix_power_test (A B : Mat d)
    {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (n : ℕ) :
    HasDerivAt (fun s => (A*(B+g s • A)^n).trace)
      (g' * ∑ j ∈ Finset.range n,
        (A*(B+g t • A)^(n-1-j)*A*(B+g t • A)^j).trace) t := by
  have hf := (hasDerivAt_const t B).add (hg.smul_const A)
  have hp := hasDerivAt_matrix_trace ((hasDerivAt_const t A).mul (hf.fun_pow' n))
  convert hp using 1
  simp only [zero_add,zero_mul,Matrix.trace_sum,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Finset.mul_sum,
    Nat.pred_eq_sub_one,Matrix.mul_assoc,Pi.add_apply,smul_eq_mul]

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `matrix_trace_sandwich` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RadialMatrixMoment
open CompressedLiftGram RemainingScaffold
variable {d : ℕ}

theorem frobInner_symmetric_sandwich {S A : Mat d}
    (hS : S.IsSymm) (hA : A.IsSymm) (a b c e : ℕ) :
    frobInner (S^a*A*S^b) (S^c*A*S^e)=
      (S^(a+c)*A*S^(b+e)*A).trace := by
  have ht (k : ℕ) : (S^k)ᵀ=S^k := by rw [Matrix.transpose_pow,hS.eq]
  calc
    _ = (S^b*(A*S^a*S^c*A*S^e)).trace := by
      rw [frobInner,Matrix.transpose_mul,Matrix.transpose_mul,ht,ht,hA.eq]
      simp only [Matrix.mul_assoc]
    _ = (A*S^a*S^c*A*S^e*S^b).trace := Matrix.trace_mul_comm _ _
    _ = (A*(S^(a+c)*A*S^(b+e))).trace := by
      rw [pow_add S a c,add_comm b e,pow_add S e b]
      simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

theorem trace_square_mul_even_nonneg {S A : Mat d}
    (hS : S.IsSymm) (hA : A.IsSymm) (p : ℕ) :
    0 ≤ (A^2*S^(2*p)).trace := by
  have he : frobInner (S^p*A) (S^p*A)=(A^2*S^(2*p)).trace := by
    have hh := frobInner_symmetric_sandwich hS hA p 0 p 0
    simp only [pow_zero,Matrix.mul_one,zero_add,show p+p=2*p by omega] at hh
    apply hh.trans
    rw [pow_two,Matrix.trace_mul_comm (A*A) (S^(2*p))]
    simp only [Matrix.mul_assoc]
  rw [←he]
  exact frobInner_self_nonneg _

theorem even_sandwich_frob_le {S A : Mat d} (hS : S.IsSymm) (hA : A.IsSymm)
    {a p : ℕ} (ha : a≤ p) :
    frobInner (S^(p-a)*A*S^a) (S^(p-a)*A*S^a) ≤ (A^2*S^(2*p)).trace := by
  rw [frobInner_symmetric_sandwich hS hA,
    show p-a+(p-a)=2*(p-a) by omega,show a+a=2*a by omega]
  exact (trace_sandwich_le hS hA ha).trans_eq (Matrix.trace_mul_comm _ _)

/-- Every ordered sandwich in the derivative of an even trace is bounded
by the same variance contraction, including the odd intermediate powers. -/
theorem abs_trace_sandwich_le {S A : Mat d} (hS : S.IsSymm) (hA : A.IsSymm)
    {j p : ℕ} (hj : j≤2*p) :
    |(A*S^j*A*S^(2*p-j)).trace| ≤ (A^2*S^(2*p)).trace := by
  let a := j/2
  have ha : a≤ p := by dsimp [a]; omega
  have hT := trace_square_mul_even_nonneg hS hA p
  have hcyc : (A*S^j*A*S^(2*p-j)).trace=(S^(2*p-j)*A*S^j*A).trace := by
    rw [Matrix.trace_mul_comm (A*S^j*A) (S^(2*p-j))]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  rcases Nat.mod_two_eq_zero_or_one j with heven|hodd
  · have hj' : j=2*a := by dsimp [a]; omega
    have he : (S^(2*p-j)*A*S^j*A).trace=
        frobInner (S^(p-a)*A*S^a) (S^(p-a)*A*S^a) := by
      rw [frobInner_symmetric_sandwich hS hA,
        show 2*p-j=(p-a)+(p-a) by omega,show j=a+a by omega]
    rw [he,abs_of_nonneg (frobInner_self_nonneg _)]
    exact even_sandwich_frob_le hS hA ha
  · have hj' : j=2*a+1 := by dsimp [a]; omega
    have ha' : a+1≤ p := by omega
    let X := S^(p-a)*A*S^a
    let Y := S^(p-(a+1))*A*S^(a+1)
    have he : (S^(2*p-j)*A*S^j*A).trace=frobInner X Y := by
      dsimp only [X,Y]
      rw [frobInner_symmetric_sandwich hS hA,
        show 2*p-j=(p-a)+(p-(a+1)) by omega,show j=a+(a+1) by omega]
    have hX : frobInner X X ≤ (A^2*S^(2*p)).trace := even_sandwich_frob_le hS hA ha
    have hY : frobInner Y Y ≤ (A^2*S^(2*p)).trace := even_sandwich_frob_le hS hA ha'
    rw [he]
    apply (sq_le_sq₀ (abs_nonneg _) hT).mp
    rw [sq_abs]
    exact (frobInner_sq_le_self_mul_self X Y).trans
      (by simpa only [pow_two] using mul_le_mul hX hY (frobInner_self_nonneg Y) hT)

theorem trace_transpose_sandwich_eq_sum (X B : Mat d) :
    (Xᵀ*B*X).trace=∑i : Fin d,(fun j=>X j i) ⬝ᵥ (B*ᵥfun j=>X j i) := by
  have he : (Xᵀ*B*X).trace=frobInner X (B*X) := by
    simp only [frobInner,Matrix.mul_assoc]
  rw [he,frobInner_eq_sum,Finset.sum_comm]
  rfl

/-- A quadratic-form variance gate contracts against every even power.
This proof tests the gate on the literal columns of S^p. -/
theorem trace_mul_even_le_of_qfBound {S B : Mat d} (hS : S.IsSymm)
    {ν : ℝ} (hB : QFBound B ν) (p : ℕ) :
    (B*S^(2*p)).trace ≤ ν*(S^(2*p)).trace := by
  have ht : (S^p)ᵀ=S^p := by rw [Matrix.transpose_pow,hS.eq]
  have he : (B*S^(2*p)).trace=((S^p)ᵀ*B*S^p).trace := by
    rw [ht,show 2*p=p+p by omega,pow_add,←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  have hi : (S^(2*p)).trace=∑i : Fin d,(fun j=>(S^p) j i) ⬝ᵥ (fun j=>(S^p) j i) := by
    have hh := trace_transpose_sandwich_eq_sum (S^p) (1 : Mat d)
    simpa only [ht,Matrix.mul_one,Matrix.one_mulVec,←pow_add,show p+p=2*p by omega] using hh
  rw [he,trace_transpose_sandwich_eq_sum,hi,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>(le_abs_self _).trans (hB.2 (fun j=>(S^p) j i)))

theorem sum_trace_square_mul_even_le {I : Type*} [Fintype I]
    (A : I → Mat d) {S : Mat d} (hS : S.IsSymm) {ν : ℝ}
    (hVariance : QFBound (∑r : I,(A r)^2) ν) (p : ℕ) :
    (∑r : I,((A r)^2*S^(2*p)).trace) ≤ ν*(S^(2*p)).trace := by
  rw [←Matrix.trace_sum,←Matrix.sum_mul]
  exact trace_mul_even_le_of_qfBound hS hVariance p

theorem sum_abs_trace_sandwich_le {I : Type*} [Fintype I]
    (A : I → Mat d) (hA : ∀r,(A r).IsSymm) {S : Mat d} (hS : S.IsSymm)
    {ν : ℝ} (hVariance : QFBound (∑r : I,(A r)^2) ν) {j p : ℕ} (hj : j≤2*p) :
    (∑r : I,|((A r)*S^j*(A r)*S^(2*p-j)).trace|) ≤ ν*(S^(2*p)).trace :=
  (Finset.sum_le_sum (fun r _=>abs_trace_sandwich_le hS (hA r) hj)).trans
    (sum_trace_square_mul_even_le A hS hVariance p)

/-- The complete ordered derivative sum costs exactly its number of
insertion positions. Odd powers are included by the absolute sandwich bound. -/
theorem sum_positions_abs_trace_sandwich_le {I : Type*} [Fintype I]
    (A : I → Mat d) (hA : ∀r,(A r).IsSymm) {S : Mat d} (hS : S.IsSymm)
    {ν : ℝ} (hVariance : QFBound (∑r : I,(A r)^2) ν) (p : ℕ) :
    (∑j∈Finset.range (2*p+1),∑r : I,
      |((A r)*S^j*(A r)*S^(2*p-j)).trace|) ≤
      ((2*p+1 : ℕ) : ℝ)*ν*(S^(2*p)).trace := by
  have hh := Finset.sum_le_sum (s:=Finset.range (2*p+1))
    (fun j hj=>sum_abs_trace_sandwich_le A hA hS hVariance
      (show j≤2*p by have := Finset.mem_range.mp hj; omega))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using hh

end EllipsoidFitting.Graph.RadialMatrixMoment

end

/-! ## `matrix_series` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d m : ℕ}

noncomputable def matrixSeries (A : Fin m → Mat d) (u : Fin m → ℝ) : Mat d :=
  ∑ i, u i • A i

@[fun_prop] theorem contDiff_matrixSeries (A : Fin m → Mat d) (n : ℕ∞) :
    ContDiff ℝ n (matrixSeries A) := by
  unfold matrixSeries
  fun_prop

@[fun_prop] theorem continuous_matrixSeries (A : Fin m → Mat d) :
    Continuous (matrixSeries A) := (contDiff_matrixSeries A 0).continuous

theorem matrixSeries_isSymm (A : Fin m → Mat d) (hA : ∀ i,(A i).IsSymm)
    (u : Fin m → ℝ) : (matrixSeries A u).IsSymm := by
  change (∑i,u i • A i)ᵀ=∑i,u i • A i
  simp only [Matrix.transpose_sum,Matrix.transpose_smul,(hA _).eq]

theorem matrixSeries_update (A : Fin m → Mat d) (u : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    matrixSeries A (Function.update u i t) =
      matrixSeries A (Function.update u i 0) + t • A i := by
  have he : Function.update u i t =
      fun j => Function.update u i 0 j + if j=i then t else 0 := by
    funext j
    by_cases hj : j=i <;> simp [hj]
  rw [he]
  simp [matrixSeries,add_smul,Finset.sum_add_distrib,ite_smul]

theorem matrixSeries_trace_power (A : Fin m → Mat d) (u : Fin m → ℝ) (n : ℕ) :
    ((matrixSeries A u)^(n+1)).trace =
      ∑i,u i * (A i*(matrixSeries A u)^n).trace := by
  rw [pow_succ']
  conv_lhs => arg 1; lhs; unfold matrixSeries
  simp [Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_smul]

theorem weighted_trace_derivative_le (A : Fin m → Mat d) (hA : ∀ i,(A i).IsSymm)
    {S : Mat d} (hS : S.IsSymm) {ν κ : ℝ}
    (hVariance : QFBound (∑i,(A i)^2) ν)
    (hκ : 0≤κ) (w : Fin m → ℝ) (hw : ∀i,|w i|≤κ) (p : ℕ) :
    (∑i,w i * ∑j∈Finset.range (2*p+1),
      (A i*S^(2*p-j)*A i*S^j).trace) ≤
      κ*((2*p+1 : ℕ) : ℝ)*ν*(S^(2*p)).trace := by
  have hpoint (i : Fin m) (j : ℕ) (hj : j∈Finset.range (2*p+1)) :
      w i*(A i*S^(2*p-j)*A i*S^j).trace ≤
        κ*((A i)^2*S^(2*p)).trace := by
    have hj' : j≤2*p := by have := Finset.mem_range.mp hj; omega
    have hb := Graph.RadialMatrixMoment.abs_trace_sandwich_le hS (hA i)
      (show 2*p-j≤2*p by omega)
    rw [show 2*p-(2*p-j)=j by omega] at hb
    calc
      _ ≤ |w i*(A i*S^(2*p-j)*A i*S^j).trace| := le_abs_self _
      _ = |w i| * |(A i*S^(2*p-j)*A i*S^j).trace| := abs_mul _ _
      _ ≤ κ*((A i)^2*S^(2*p)).trace := mul_le_mul (hw i) hb (abs_nonneg _) hκ
  calc
    _ = ∑j∈Finset.range (2*p+1),∑i,w i*(A i*S^(2*p-j)*A i*S^j).trace := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑j∈Finset.range (2*p+1),κ*ν*(S^(2*p)).trace := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑i,κ*((A i)^2*S^(2*p)).trace := Finset.sum_le_sum (fun i _=>hpoint i j hj)
        _ = κ*∑i,((A i)^2*S^(2*p)).trace := (Finset.mul_sum ..).symm
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
            (Graph.RadialMatrixMoment.sum_trace_square_mul_even_le A hS hVariance p) hκ
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `matrix_stein_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}

/-- A bounded scalar Stein pair. The weight may have either sign. -/
structure BoundedSteinPair (μ : Measure Ω) where
  value : Ω → ℝ
  weight : Ω → ℝ
  measurable_value : Measurable value
  measurable_weight : Measurable weight
  bound : ℝ
  value_bound : ∀x,|value x|≤ bound
  variance : ℝ
  variance_nonneg : 0≤ variance
  weight_bound : ∀x,|weight x|≤ variance
  identity : ∀f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∫x,value x*f (value x) ∂μ) = ∫x,weight x*deriv f (value x) ∂μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def traceTest (A : Fin m → Mat d) (i : Fin m) (n : ℕ)
    (u : Fin m → ℝ) : ℝ := (A i*(matrixSeries A u)^n).trace

noncomputable def traceDerivativeTest (A : Fin m → Mat d) (i : Fin m) (n : ℕ)
    (u : Fin m → ℝ) : ℝ :=
  ∑j∈Finset.range n,(A i*(matrixSeries A u)^(n-1-j)*A i*(matrixSeries A u)^j).trace

@[fun_prop] theorem continuous_traceTest (A : Fin m → Mat d) (i : Fin m) (n : ℕ) :
    Continuous (traceTest A i n) := by unfold traceTest; fun_prop

@[fun_prop] theorem continuous_traceDerivativeTest (A : Fin m → Mat d) (i : Fin m) (n : ℕ) :
    Continuous (traceDerivativeTest A i n) := by unfold traceDerivativeTest; fun_prop

theorem integral_stein_traceTest (s : BoundedSteinPair μ)
    (A : Fin m → Mat d) (i : Fin m) (n : ℕ) :
    (∫x : Fin m → Ω,s.value (x i)*traceTest A i n (fun j=>s.value (x j))
        ∂Measure.pi (fun _ : Fin m=>μ)) =
      ∫x : Fin m → Ω,s.weight (x i)*traceDerivativeTest A i n (fun j=>s.value (x j))
        ∂Measure.pi (fun _ : Fin m=>μ) := by
  rw [integral_bounded_coordinate_weight_scalar_comp_refresh
      s.measurable_value s.measurable_value s.value_bound s.value_bound
      (continuous_traceTest A i n) i,
    integral_bounded_coordinate_weight_scalar_comp_refresh
      s.measurable_value s.measurable_weight s.value_bound s.weight_bound
      (continuous_traceDerivativeTest A i n) i]
  apply integral_congr_ae
  filter_upwards [] with x
  let u : Fin m → ℝ := fun j=>s.value (x j)
  let B := matrixSeries A (Function.update u i 0)
  let f : ℝ → ℝ := fun t=>(A i*(B+t • A i)^n).trace
  have hf : ContDiff ℝ 1 f := by dsimp only [f]; fun_prop
  have hd (t : ℝ) : deriv f t =
      ∑j∈Finset.range n,(A i*(B+t • A i)^(n-1-j)*A i*(B+t • A i)^j).trace := by
    simpa only [one_mul,id_eq,f] using
      (hasDerivAt_trace_matrix_power_test (A i) B (hasDerivAt_id t) n).deriv
  convert s.identity f hf using 1
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [traceTest,matrixSeries_update]
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [hd]
    rw [traceDerivativeTest,matrixSeries_update]

theorem integrable_trace_power (s : BoundedSteinPair μ) (A : Fin m → Mat d) (n : ℕ) :
    Integrable (fun x : Fin m → Ω=>((matrixSeries A (fun i=>s.value (x i)))^n).trace)
      (Measure.pi (fun _ : Fin m=>μ)) :=
  integrable_bounded_scalar_comp s.measurable_value s.value_bound
    (F:=fun u=>((matrixSeries A u)^n).trace) (by fun_prop) _

theorem integral_trace_power_eq_stein_derivative (s : BoundedSteinPair μ)
    (A : Fin m → Mat d) (n : ℕ) :
    (∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(n+1)).trace
      ∂Measure.pi (fun _ : Fin m=>μ)) =
    ∫x : Fin m → Ω,∑i,s.weight (x i)*traceDerivativeTest A i n (fun j=>s.value (x j))
      ∂Measure.pi (fun _ : Fin m=>μ) := by
  have hi (i : Fin m) : Integrable
      (fun x : Fin m → Ω=>s.value (x i)*traceTest A i n (fun j=>s.value (x j)))
      (Measure.pi (fun _ : Fin m=>μ)) :=
    integrable_bounded_weight_scalar_comp s.measurable_value s.value_bound
      (continuous_traceTest A i n) (s.measurable_value.comp (measurable_pi_apply i))
      (fun x=>s.value_bound (x i)) _
  have hj (i : Fin m) : Integrable
      (fun x : Fin m → Ω=>s.weight (x i)*traceDerivativeTest A i n (fun j=>s.value (x j)))
      (Measure.pi (fun _ : Fin m=>μ)) :=
    integrable_bounded_weight_scalar_comp s.measurable_value s.value_bound
      (continuous_traceDerivativeTest A i n) (s.measurable_weight.comp (measurable_pi_apply i))
      (fun x=>s.weight_bound (x i)) _
  simp_rw [matrixSeries_trace_power]
  change (∫x : Fin m → Ω,∑i,s.value (x i)*traceTest A i n (fun j=>s.value (x j))
      ∂Measure.pi (fun _ : Fin m=>μ)) = _
  rw [integral_finsetSum _ (fun i _=>hi i),integral_finsetSum _ (fun i _=>hj i)]
  exact Finset.sum_congr rfl (fun i _=>integral_stein_traceTest s A i n)

theorem integral_trace_even_succ_le (s : BoundedSteinPair μ)
    (A : Fin m → Mat d) (hA : ∀i,(A i).IsSymm) {ν : ℝ}
    (hVariance : QFBound (∑i,(A i)^2) ν) (p : ℕ) :
    (∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(2*(p+1))).trace
      ∂Measure.pi (fun _ : Fin m=>μ)) ≤
      s.variance*((2*p+1 : ℕ) : ℝ)*ν*
      ∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(2*p)).trace
        ∂Measure.pi (fun _ : Fin m=>μ) := by
  rw [show 2*(p+1)=(2*p+1)+1 by omega,integral_trace_power_eq_stein_derivative]
  have hi (i : Fin m) : Integrable
      (fun x : Fin m → Ω=>s.weight (x i)*traceDerivativeTest A i (2*p+1) (fun j=>s.value (x j)))
      (Measure.pi (fun _ : Fin m=>μ)) :=
    integrable_bounded_weight_scalar_comp s.measurable_value s.value_bound
      (continuous_traceDerivativeTest A i (2*p+1))
      (s.measurable_weight.comp (measurable_pi_apply i)) (fun x=>s.weight_bound (x i)) _
  calc
    _ ≤ ∫x : Fin m → Ω,s.variance*((2*p+1 : ℕ) : ℝ)*ν*
        ((matrixSeries A (fun i=>s.value (x i)))^(2*p)).trace
        ∂Measure.pi (fun _ : Fin m=>μ) := by
      apply integral_mono (integrable_finsetSum _ (fun i _=>hi i))
        ((integrable_trace_power s A (2*p)).const_mul _)
      intro x
      simpa only [traceDerivativeTest,Nat.add_sub_cancel] using
        weighted_trace_derivative_le A hA (matrixSeries_isSymm A hA _) hVariance
          s.variance_nonneg (fun i=>s.weight (x i)) (fun i=>s.weight_bound (x i)) p
    _ = _ := integral_const_mul _ _

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end

/-! ## `matrix_stein_moment_bound` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The full even-moment bound obtained from the genuine scalar Stein law. -/
theorem integral_trace_even_le_product (s : BoundedSteinPair μ)
    (A : Fin m → Mat d) (hA : ∀i,(A i).IsSymm) {ν : ℝ} (hν : 0≤ν)
    (hVariance : QFBound (∑i,(A i)^2) ν) (q : ℕ) :
    (∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(2*q)).trace
      ∂Measure.pi (fun _ : Fin m=>μ)) ≤
      (d : ℝ)*(s.variance*ν)^q*∏p∈Finset.range q,((2*p+1 : ℕ) : ℝ) := by
  have hκ := s.variance_nonneg
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ ≤ s.variance*((2*q+1 : ℕ) : ℝ)*ν*
          ∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(2*q)).trace
            ∂Measure.pi (fun _ : Fin m=>μ) := integral_trace_even_succ_le s A hA hVariance q
      _ ≤ s.variance*((2*q+1 : ℕ) : ℝ)*ν*
          ((d : ℝ)*(s.variance*ν)^q*∏p∈Finset.range q,((2*p+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ,Finset.prod_range_succ]; ring

theorem odd_product_le_even_power (q : ℕ) :
    (∏p∈Finset.range q,((2*p+1 : ℕ) : ℝ)) ≤ ((2*q : ℕ) : ℝ)^q := by
  calc
    _ ≤ ∏_p∈Finset.range q,((2*q : ℕ) : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp; positivity
      · intro p hp
        apply Nat.cast_le.mpr
        have := Finset.mem_range.mp hp
        omega
    _ = _ := by simp

theorem integral_trace_even_le (s : BoundedSteinPair μ)
    (A : Fin m → Mat d) (hA : ∀i,(A i).IsSymm) {ν : ℝ} (hν : 0≤ν)
    (hVariance : QFBound (∑i,(A i)^2) ν) (q : ℕ) :
    (∫x : Fin m → Ω,((matrixSeries A (fun i=>s.value (x i)))^(2*q)).trace
      ∂Measure.pi (fun _ : Fin m=>μ)) ≤
      (d : ℝ)*(((2*q : ℕ) : ℝ)*s.variance*ν)^q := by
  have hκ := s.variance_nonneg
  apply (integral_trace_even_le_product s A hA hν hVariance q).trans
  calc
    _ ≤ (d : ℝ)*(s.variance*ν)^q*((2*q : ℕ) : ℝ)^q :=
      mul_le_mul_of_nonneg_left (odd_product_le_even_power q) (by positivity)
    _ = _ := by simp only [mul_pow]; ring

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end
