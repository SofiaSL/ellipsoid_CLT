import proof.vertical.long_single
import proof.vertical.fresh_split
import proof.seed.trace_bound
import proof.family_events

/-!
# Jacobi kernel events

This module collects the following parts, each in its own section:

- `finite_average_moment_tail`
- `selected_gaussian_quadratic_moment`
- `measurable_qf_gate`
- `jacobi_kernel_events`
-/

/-! ## `finite_average_moment_tail` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {n : ℕ}

noncomputable def finiteMatrixAverage (A : ι → Mat n) : Mat n :=
  (Fintype.card ι : ℝ)⁻¹ • ∑i, A i

omit [Nonempty ι] in
theorem measurable_finiteMatrixAverage (A : ι → Ω → Mat n)
    (hA : ∀i, Measurable (A i)) :
    Measurable (fun v => finiteMatrixAverage (fun i => A i v)) := by
  exact (Finset.measurable_sum Finset.univ (fun i _ => hA i)).const_smul ((Fintype.card ι : ℝ)⁻¹)

omit [Nonempty ι] in
theorem integrable_finiteScalarAverage (μ : Measure Ω) (a : ι → Ω → ℝ)
    (ha : ∀i, Integrable (a i) μ) :
    Integrable (fun v => FiniteUniformAverage.uniformAverage (fun i => a i v)) μ :=
  (integrable_finsetSum Finset.univ (fun i _ => ha i)).const_mul _

theorem integral_finiteScalarAverage_le (μ : Measure Ω) (a : ι → Ω → ℝ)
    (ha : ∀i, Integrable (a i) μ) {M : ℝ}
    (hm : ∀i, (∫v, a i v ∂μ) ≤ M) :
    (∫v, FiniteUniformAverage.uniformAverage (fun i => a i v) ∂μ) ≤ M := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [FiniteUniformAverage.uniformAverage]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => ha i)]
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑_i : ι, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hm i)) (by positivity)
    _ = M := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Uniform Jensen preserves both integrability and the common norm-moment
bound. In particular it introduces no number-of-masks loss. -/
theorem finiteMatrixAverage_norm_moment (μ : Measure Ω) (A : ι → Ω → Mat n)
    (hA : ∀i, Measurable (A i)) (p : ℕ)
    (hi : ∀i, Integrable (fun v => ‖A i v‖^p) μ) {M : ℝ}
    (hm : ∀i, (∫v, ‖A i v‖^p ∂μ) ≤ M) :
    Integrable (fun v => ‖finiteMatrixAverage (fun i => A i v)‖^p) μ ∧
    (∫v, ‖finiteMatrixAverage (fun i => A i v)‖^p ∂μ) ≤ M := by
  have hmajor := integrable_finiteScalarAverage μ (fun i v => ‖A i v‖^p) hi
  have hpoint (v : Ω) : ‖finiteMatrixAverage (fun i => A i v)‖^p ≤
      FiniteUniformAverage.uniformAverage (fun i => ‖A i v‖^p) :=
    norm_uniform_average_pow_le (fun i => A i v) p
  have hint : Integrable (fun v => ‖finiteMatrixAverage (fun i => A i v)‖^p) μ := by
    apply hmajor.mono' ((measurable_finiteMatrixAverage A hA).norm.pow_const p).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun v => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)] using hpoint v)
  exact ⟨hint,(integral_mono hint hmajor hpoint).trans
    (integral_finiteScalarAverage_le μ (fun i v => ‖A i v‖^p) hi hm)⟩

theorem measure_norm_gt_le_of_norm_moment (μ : Measure Ω) (A : Ω → Mat n)
    (p : ℕ) {r M : ℝ} (hr : 0 < r)
    (hi : Integrable (fun v => ‖A v‖^p) μ)
    (hm : (∫v, ‖A v‖^p ∂μ) ≤ M) :
    μ {v | r < ‖A v‖} ≤ ENNReal.ofReal (M/r^p) := by
  have ht := (hi.div_const (r^p)).measure_le_integral (s := {v | r < ‖A v‖})
    (Filter.Eventually.of_forall (fun v => div_nonneg (pow_nonneg (norm_nonneg _) _) (by positivity)))
    (fun v (hv : r < ‖A v‖) => by
      apply (le_div_iff₀ (pow_pos hr p)).mpr
      simpa only [one_mul] using pow_le_pow_left₀ hr.le hv.le p)
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

/-- Split an averaged field into a part with a uniform high moment and a
remainder dominated on E by nonnegative scalar majorants. Only the two
averaged tails are combined, never the individual mask failure events. -/
theorem finiteAverage_good_remainder_tail_le (μ : Measure Ω) (E : Set Ω)
    (Y G : ι → Ω → Mat n) (f : ι → Ω → ℝ)
    (hG : ∀i, Measurable (G i)) (p : ℕ)
    (hGI : ∀i, Integrable (fun v => ‖G i v‖^p) μ) {M L r : ℝ}
    (hGM : ∀i, (∫v, ‖G i v‖^p ∂μ) ≤ M)
    (hf : ∀i v, 0 ≤ f i v) (hfI : ∀i, Integrable (f i) μ)
    (hfM : ∀i, (∫v, f i v ∂μ) ≤ L)
    (hrem : ∀v ∈ E, ∀i, ‖Y i v-G i v‖ ≤ f i v) (hr : 0 < r) :
    μ {v | v ∈ E ∧ r+r < ‖finiteMatrixAverage (fun i => Y i v)‖} ≤
      ENNReal.ofReal (M/r^p)+ENNReal.ofReal (L/r) := by
  have hg := finiteMatrixAverage_norm_moment μ G hG p hGI hGM
  have hgood := measure_norm_gt_le_of_norm_moment μ _ p hr hg.1 hg.2
  have hfi := integrable_finiteScalarAverage μ f hfI
  have hfnon (v : Ω) : 0 ≤ FiniteUniformAverage.uniformAverage (fun i => f i v) := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hf i v))
  have ht := (hfi.div_const r).measure_le_integral (s := {v | r < FiniteUniformAverage.uniformAverage (fun i => f i v)})
    (Filter.Eventually.of_forall (fun v => div_nonneg (hfnon v) hr.le))
    (fun v (hv : r < FiniteUniformAverage.uniformAverage (fun i => f i v)) => by
      apply (le_div_iff₀ hr).mpr
      simpa only [one_mul] using hv.le)
  have hbad : μ {v | r < FiniteUniformAverage.uniformAverage (fun i => f i v)} ≤ ENNReal.ofReal (L/r) := by
    apply ht.trans
    apply ENNReal.ofReal_le_ofReal
    rw [integral_div]
    exact div_le_div_of_nonneg_right (integral_finiteScalarAverage_le μ f hfI hfM) hr.le
  have hsub : {v | v ∈ E ∧ r+r < ‖finiteMatrixAverage (fun i => Y i v)‖} ⊆
      {v | r < ‖finiteMatrixAverage (fun i => G i v)‖} ∪
      {v | r < FiniteUniformAverage.uniformAverage (fun i => f i v)} := by
    rintro v ⟨hvE,hv⟩
    by_contra h
    have hgsmall : ‖finiteMatrixAverage (fun i => G i v)‖ ≤ r := by
      by_contra hg
      exact h (Or.inl (lt_of_not_ge hg))
    have hfsmall : FiniteUniformAverage.uniformAverage (fun i => f i v) ≤ r := by
      by_contra hf'
      exact h (Or.inr (lt_of_not_ge hf'))
    have hdec : finiteMatrixAverage (fun i => Y i v) =
        finiteMatrixAverage (fun i => G i v)+finiteMatrixAverage (fun i => Y i v-G i v) := by
      simp only [finiteMatrixAverage, ←smul_add, ←Finset.sum_add_distrib, add_sub_cancel]
    have hremAvg : ‖finiteMatrixAverage (fun i => Y i v-G i v)‖ ≤
        FiniteUniformAverage.uniformAverage (fun i => f i v) := by
      apply (show ‖finiteMatrixAverage (fun i => Y i v-G i v)‖ ≤
        FiniteUniformAverage.uniformAverage (fun i => ‖Y i v-G i v‖) by
          simpa only [finiteMatrixAverage, FiniteUniformAverage.uniformAverage, pow_one] using norm_uniform_average_pow_le (fun i => Y i v-G i v) 1).trans
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hrem v hvE i)) (by positivity)
    apply not_lt_of_ge (show ‖finiteMatrixAverage (fun i => Y i v)‖ ≤ r+r from ?_) hv
    rw [hdec]
    exact (norm_add_le _ _).trans (add_le_add hgsmall (hremAvg.trans hfsmall))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hgood hbad))

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `selected_gaussian_quadratic_moment` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 10000

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open GaussianRidgeMoments ProductVariance
variable {d m n : ℕ}


/-- Product integration transfers an ordinary source norm moment to the literal
fresh quadratic, including the integrability needed for subsequent averaging. -/
theorem freshQuadratic_abs128_integrable_and_le (hd : 0 < d)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace = 0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n))
    (r : Fin (n+1)) :
    Integrable (fun v => |freshQuadratic K r v|^128) (gaussianSample d (n+1)) ∧
      (∫v, |freshQuadratic K r v|^128 ∂gaussianSample d (n+1)) ≤
        (2*(514 : ℝ)^128/(d : ℝ)^64) * ∫v, ‖K v‖^128 ∂gaussianSample d n := by
  let f : (Fin (n+1) → Fin d → ℝ) → ℝ := fun v => |freshQuadratic K r v|^128
  have hf : Measurable f := (measurable_freshQuadratic K hK r).abs.pow_const 128
  have hmp := insertNth_measurePreserving (μ := gaussianPoint d) r
  let g : (Fin d → ℝ) × (Fin n → Fin d → ℝ) → ℝ :=
    fun p => f (r.insertNth p.1 p.2)
  have hg : Measurable g := hf.comp hmp.measurable
  have hgn (p) : 0 ≤ g p := by dsimp [g,f]; positivity
  let D : ℝ := 2*(514 : ℝ)^128/(d : ℝ)^64
  let M : (Fin n → Fin d → ℝ) → ℝ := fun t => ∫z, g (z,t) ∂gaussianPoint d
  have hMm : Measurable M := hg.stronglyMeasurable.integral_prod_left'.measurable
  have hMn (t) : 0 ≤ M t := integral_nonneg (fun z => hgn (z,t))
  have hMb (t) : M t ≤ D * ‖K t‖^128 := by
    simpa only [M,g,f,freshQuadratic_insertNth,D] using
      gaussianPoint_quadratic128_le hd (K t) (hsym t) (htr t)
  have hMi : Integrable M (gaussianSample d n) :=
    (hInt.const_mul D).mono' hMm.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hMn t)]; exact hMb t)
  have hgi : Integrable g ((gaussianPoint d).prod (gaussianSample d n)) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro t
      have hi := integrable_gaussianPoint_quadratic_pow (K t) 128
      simpa only [g,f,freshQuadratic_insertNth,show 128=2*64 by decide,pow_abs_two_mul] using hi
    · have he : (fun t => ∫z, ‖g (z,t)‖ ∂gaussianPoint d) = M := by
        funext t
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => Real.norm_of_nonneg (hgn (z,t)))
      rw [he]
      exact hMi
  have hfi : Integrable f (gaussianSample d (n+1)) :=
    (hmp.integrable_comp hf.aestronglyMeasurable).mp hgi
  refine ⟨hfi,?_⟩
  change (∫v, f v ∂gaussianSample d (n+1)) ≤ D * ∫v, ‖K v‖^128 ∂gaussianSample d n
  calc
    _ = ∫p, g p ∂(gaussianPoint d).prod (gaussianSample d n) := by
      have he := integral_map (μ := (gaussianPoint d).prod (Measure.pi (fun _ : Fin n => gaussianPoint d)))
        hmp.measurable.aemeasurable hf.aestronglyMeasurable
      rw [hmp.map_eq] at he
      exact he
    _ = ∫t, M t ∂gaussianSample d n := integral_prod_symm _ hgi
    _ ≤ ∫t, D * ‖K t‖^128 ∂gaussianSample d n :=
      integral_mono hMi (hInt.const_mul D) hMb
    _ = _ := integral_const_mul _ _

/-- Exact selection of a disjoint tested row and source rows transfers both
integrability and the full moment, without a probability cutoff. -/
theorem selectedQuadratic_abs128_integrable_and_le (hd : 0 < d)
    (e : Fin n ↪ Fin m) (r : Fin m) (hr : r ∉ Set.range e)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace = 0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n)) :
    Integrable (fun v => |v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r)|^128)
      (gaussianSample d m) ∧
      (∫v, |v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r)|^128 ∂gaussianSample d m) ≤
        (2*(514 : ℝ)^128/(d : ℝ)^64) * ∫v, ‖K v‖^128 ∂gaussianSample d n := by
  let E : Fin (n+1) ↪ Fin m := Fin.Embedding.cons e hr
  let f : (Fin (n+1) → Fin d → ℝ) → ℝ := fun v => |freshQuadratic K 0 v|^128
  have hf : Measurable f := (measurable_freshQuadratic K hK 0).abs.pow_const 128
  have heq (v : Fin m → Fin d → ℝ) :
      freshQuadratic K 0 (fun i => v (E i)) = v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r) := by
    have hdel : deleteRow (0 : Fin (n+1)) (fun i => v (E i)) = fun i => v (e i) := by
      funext i
      simp [deleteRow,E,Fin.Embedding.cons]
    unfold freshQuadratic
    rw [hdel]
    rfl
  have hmp := gaussianSample_select_measurePreserving (d:=d) E
  obtain ⟨hfi,hbound⟩ := freshQuadratic_abs128_integrable_and_le hd K hK hsym htr hInt 0
  constructor
  · have hi := hmp.integrable_comp_of_integrable hfi
    simpa only [Function.comp_def,heq] using hi
  · have he := integral_map (μ := gaussianSample d m)
      hmp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hmp.map_eq] at he
    have he' : (∫v, f v ∂gaussianSample d (n+1)) =
        ∫v, |v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r)|^128 ∂gaussianSample d m := by
      simpa only [f,heq] using he
    rw [←he']
    exact hbound

theorem integrable_selectedQuadratic_abs128 (hd : 0 < d)
    (e : Fin n ↪ Fin m) (r : Fin m) (hr : r ∉ Set.range e)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace = 0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n)) :
    Integrable (fun v => |v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r)|^128)
      (gaussianSample d m) :=
  (selectedQuadratic_abs128_integrable_and_le hd e r hr K hK hsym htr hInt).1

theorem integral_selectedQuadratic_abs128_le (hd : 0 < d)
    (e : Fin n ↪ Fin m) (r : Fin m) (hr : r ∉ Set.range e)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace = 0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n)) :
    (∫v, |v r ⬝ᵥ (K (fun i => v (e i)) *ᵥ v r)|^128 ∂gaussianSample d m) ≤
      (2*(514 : ℝ)^128/(d : ℝ)^64) * ∫v, ‖K v‖^128 ∂gaussianSample d n :=
  (selectedQuadratic_abs128_integrable_and_le hd e r hr K hK hsym htr hInt).2

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `measurable_qf_gate` -/

section

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
variable {n : ℕ}

/-- The quadratic-form gate is a closed set of matrices, including its
symmetry requirement. This does not require the matrix-valued map to be continuous. -/
theorem isClosed_qfBound_set (r : ℝ) : IsClosed {A : Mat n | QFBound A r} := by
  have he : {A : Mat n | QFBound A r}=
      {A : Mat n | Aᵀ=A} ∩
        ⋂x : Fin n → ℝ,{A : Mat n | |x ⬝ᵥ (A*ᵥx)|≤ r*(x ⬝ᵥx)} := by
    ext A
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,QFBound,Matrix.IsSymm]
  rw [he]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_id)
  apply isClosed_iInter
  intro x
  apply isClosed_le _ continuous_const
  change Continuous (fun A : Mat n=>|∑i,x i*(∑j,A i j*x j)|)
  fun_prop

theorem measurableSet_qfBound {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Mat n) (hA : Measurable A) (r : ℝ) :
    MeasurableSet {x | QFBound (A x) r} :=
  hA (isClosed_qfBound_set r).measurableSet

theorem measurableSet_not_qfBound {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Mat n) (hA : Measurable A) (r : ℝ) :
    MeasurableSet {x | ¬QFBound (A x) r} := (measurableSet_qfBound A hA r).compl

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `jacobi_kernel_events` -/

section

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-- Kernel-only assembly for a non-rooted sequence. Unlike the receiver estimate,
this needs just the alternating series, and spends only one static-event allowance. -/
theorem measure_typeA_kernel_failure_le {d m K : ℕ} {γ ρ a b : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Y : (Fin m → Fin d → ℝ) → ℕ → Mat d)
    (hsymm : ∀ v k, (Y v k).IsSymm) (hoff : ∀ v k, offdiagProjection d (Y v k) = Y v k)
    (hZ : gaussianSample d m {v | ¬QFBound (alternatingSeries (Y v) K) ρ} ≤ ENNReal.ofReal a)
    (hC : gaussianSample d m {v | ¬frobInner (seedForcing v γ (Y v))
      (seedForcing v γ (Y v)) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hE : ∀ k < K, gaussianSample d m {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT0 : gaussianSample d m {v | ¬frobInner (Y v K) (Y v K) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT1 : gaussianSample d m {v | ¬frobInner (Y v (K + 1)) (Y v (K + 1)) ≤ ρ ^ 2} ≤
      ENNReal.ofReal b) :
    gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
      ¬QFBound (Y v 0 - offdiagInverseProjection v (Y v 0))
        (2101 * ((K : ℝ) + 3) ^ 2 * ρ)} ≤
      ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
  refine measure_le_of_events (gaussianSample d m)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2}) ha hb ?_ hZ hC hE hT0 hT1
  rintro v ⟨hW, hbad⟩ hZv hCv hEv hT0v hT1v
  have hA := (qfBound_typeA v hγ hγ1 hW (Y v) (hsymm v) (hoff v) K hρ
    (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v)).1
  have h := hA.add ((not_not.mp hZv).smul (1 - γ))
  rw [sub_add_cancel] at h
  apply hbad
  refine h.mono ?_
  have hK3 : (1 : ℝ) ≤ (K : ℝ) + 3 := by linarith
  have hc : |1 - γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : |1 - γ| * ρ ≤ ((K : ℝ) + 3) ^ 2 * ρ :=
    mul_le_mul_of_nonneg_right (hc.trans (one_le_pow₀ hK3)) hρ
  linarith

/-- Kernel-only assembly for a rooted sequence. The static alternating-series event
is unnecessary, because the deterministic rooted kernel estimate already closes. -/
theorem measure_typeB_kernel_failure_le {d m K : ℕ} {γ ρ b : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (Y : (Fin m → Fin d → ℝ) → ℕ → Mat d)
    (hsymm : ∀ v k, (Y v k).IsSymm) (hoff : ∀ v k, offdiagProjection d (Y v k) = Y v k)
    (hC : gaussianSample d m {v | ¬frobInner (mpResidual v γ (Y v) 0)
      (mpResidual v γ (Y v) 0) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hE : ∀ k < K, gaussianSample d m {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT0 : gaussianSample d m {v | ¬frobInner (Y v K) (Y v K) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT1 : gaussianSample d m {v | ¬frobInner (Y v (K + 1)) (Y v (K + 1)) ≤ ρ ^ 2} ≤
      ENNReal.ofReal b) :
    gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
      ¬QFBound (Y v 0 - offdiagInverseProjection v (Y v 0))
        (2 * ((K : ℝ) + 3) * ρ)} ≤ ENNReal.ofReal (((K : ℝ) + 3) * b) := by
  have h := measure_le_of_events (gaussianSample d m)
    (S := {v | RemainingScaffold.OffdiagWindowGood γ v ∧
      ¬QFBound (Y v 0 - offdiagInverseProjection v (Y v 0)) (2 * ((K : ℝ) + 3) * ρ)})
    (Z := ∅) (a := 0)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2}) (by norm_num) hb ?_ (by simp) hC hE hT0 hT1
  · simpa using h
  rintro v ⟨hW, hbad⟩ _ hCv hEv hT0v hT1v
  exact hbad (qfBound_typeB v hγ hγ1 hW (Y v) (hsymm v) (hoff v) K hρ
    (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v)).1

end EllipsoidFitting.Graph.GeometricWord

end
