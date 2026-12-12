import graph.semicircle.recurrence
import graph.lifted_inverse_energy_event
import graph.exceptional.physical_budget

/-!
# Compression entropy

This module collects the following parts, each in its own section:

- `primitives`
- `graph_bound`
- `compression_entropy`: Coarse physical compression entropy
-/

/-! ## `primitives` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

namespace FramedShape

def LowIndices (τ : FramedShape) : Prop := ∀ s c, τ.edge s c ≤ 2

theorem lowIndices_value {τ : FramedShape} (hτ : τ.LowIndices) (s c : ℕ) :
    τ.value s c ≤ 2 := by
  unfold value
  split_ifs
  · exact hτ s c
  · omega

theorem leaf_lowIndices : leaf.LowIndices := by
  intro s c
  simp only [leaf]
  split_ifs <;> omega

theorem wrap_lowIndices {τ : FramedShape} (hτ : τ.LowIndices) : τ.wrap.LowIndices := by
  intro s c
  simp only [wrap]
  split_ifs <;> try omega
  exact lowIndices_value hτ _ _

theorem join_lowIndices {τ σ : FramedShape} (hτ : τ.LowIndices) (hσ : σ.LowIndices) :
    (join τ σ).LowIndices := by
  intro s c
  simp only [join]
  split_ifs <;> first | exact lowIndices_value hτ _ _ | exact lowIndices_value hσ _ _ | omega

theorem chain_lowIndices (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.LowIndices) :
    (chain ts).LowIndices := by
  match ts with
  | [] => intro s c; simp [chain]
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_lowIndices (h τ (by simp))
      (chain_lowIndices (σ :: ts) (by intro q hq; exact h q (by simp [hq])))

theorem terminal_lowIndices (ts : List FramedShape) (h : ∀ τ ∈ ts, τ.LowIndices) :
    (terminal ts).LowIndices := by
  cases ts with
  | nil => exact leaf_lowIndices
  | cons τ ts => exact wrap_lowIndices (chain_lowIndices _ h)

theorem stem_lowIndices (l : ℕ) {τ : FramedShape} (hτ : τ.LowIndices) :
    (stem l τ).LowIndices := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_lowIndices ih

end FramedShape

namespace Cactus

theorem encode_lowIndices (t : Quantitative.DerivationTree) : (encode t).LowIndices := by
  cases t with
  | node l ts =>
    rw [encode]
    exact FramedShape.stem_lowIndices l (FramedShape.terminal_lowIndices (ts.map encode) (by
      intro τ hτ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
      exact encode_lowIndices u))
termination_by t.cost
decreasing_by exact Quantitative.DerivationTree.cost_lt_parent _ hu

end Cactus

namespace OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem horizontalSpace_support_lowIndices {H : FramedCombination} (hH : H ∈ horizontalSpace)
    (τ : FramedShape) (hτ : τ ∈ H.support) : τ.LowIndices := by
  have hsub : horizontalSpace ≤ Finsupp.supported ℝ ℝ {τ : FramedShape | τ.LowIndices} := by
    apply Submodule.span_le.mpr
    rintro G ⟨f, j, hf, hj, rfl⟩
    change ∀ ⦃q : FramedShape⦄, q ∈ (properHorizontalChain f j).support → q.LowIndices
    intro q hq
    obtain ⟨children, rfl⟩ := properHorizontalChain_support_exists f j q hq
    apply FramedShape.chain_lowIndices
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
    exact Cactus.encode_lowIndices _
  have hsupported := hsub hH
  change ∀ ⦃q : FramedShape⦄, q ∈ H.support → q.LowIndices at hsupported
  exact hsupported hτ

/-- Every finite real-valued measurable statistic has a finite upper quantile under a finite
measure. No integrability or nonsingularity hypothesis is required. -/
theorem exists_finite_quantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (δ : ENNReal) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ μ {ω | R < f ω} ≤ δ := by
  let s : ℕ → Set Ω := fun n => {ω | (n : ℝ) < f ω}
  have hs : ∀ n, NullMeasurableSet (s n) μ := fun n =>
    (measurableSet_lt measurable_const hf).nullMeasurableSet
  have hm : Antitone s := by
    intro n k hnk ω hω
    change (k : ℝ) < f ω at hω
    exact lt_of_le_of_lt (by exact_mod_cast hnk : (n : ℝ) ≤ k) hω
  have he : (⋂ n, s n) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hω
    obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
    exact (not_lt_of_ge hn) (hω n)
  have ht : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    simpa only [he, measure_empty, Function.comp_def] using
      tendsto_measure_iInter_atTop hs hm ⟨0, measure_ne_top μ _⟩
  obtain ⟨n, hn, hnone⟩ := ((ht.eventually_le_const hδ).and (eventually_ge_atTop (1 : ℕ))).exists
  exact ⟨n, by exact_mod_cast hnone, hn⟩

theorem continuous_gramMatrix (d m : ℕ) :
    Continuous (gramMatrix : (Fin m → Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ) := by
  unfold gramMatrix
  fun_prop

@[fun_prop] theorem measurable_gramMatrix_inv_entry (d m : ℕ) (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => (gramMatrix v)⁻¹ i j) := by
  have hc := continuous_gramMatrix d m
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i := i) (j := j))

noncomputable def sampleEnvelope {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  1 + (∑ i, ∑ a, |v i a|) + ∑ i, ∑ j, |(gramMatrix v)⁻¹ i j|

theorem sampleEnvelope_measurable (d m : ℕ) :
    Measurable (sampleEnvelope : (Fin m → Fin d → ℝ) → ℝ) := by
  unfold sampleEnvelope
  fun_prop

theorem coordinate_le_sampleEnvelope {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (i : Fin m) (a : Fin d) : |v i a| ≤ sampleEnvelope v := by
  have h1 : |v i a| ≤ ∑ b, |v i b| :=
    Finset.single_le_sum (f := fun b => |v i b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ b, |v i b|) ≤ ∑ k, ∑ b, |v k b| :=
    Finset.single_le_sum (f := fun k => ∑ b, |v k b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ k, ∑ j, |(gramMatrix v)⁻¹ k j| := by positivity
  unfold sampleEnvelope
  linarith

theorem inverse_entry_le_sampleEnvelope {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (i j : Fin m) : |(gramMatrix v)⁻¹ i j| ≤ sampleEnvelope v := by
  have h1 : |(gramMatrix v)⁻¹ i j| ≤ ∑ k, |(gramMatrix v)⁻¹ i k| :=
    Finset.single_le_sum (f := fun k => |(gramMatrix v)⁻¹ i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ k, |(gramMatrix v)⁻¹ i k|) ≤ ∑ k, ∑ l, |(gramMatrix v)⁻¹ k l| :=
    Finset.single_le_sum (f := fun k => ∑ l, |(gramMatrix v)⁻¹ k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ k, ∑ a, |v k a| := by positivity
  unfold sampleEnvelope
  linarith

/-- One event bounds all sample coordinates and totalized Gram inverse entries. This event
is independent of every graph budget, coefficient vector, input radius, and MP cutoff. -/
theorem exists_sample_inverse_quantile (d m : ℕ) (δ : ENNReal) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ gaussianSample d m {v | ¬ (
      (∀ i a, |v i a| ≤ K) ∧ (∀ i j, |(gramMatrix v)⁻¹ i j| ≤ K))} ≤ δ := by
  obtain ⟨K, hK, hprob⟩ := exists_finite_quantile (gaussianSample d m)
    sampleEnvelope (sampleEnvelope_measurable d m) δ hδ
  refine ⟨K, hK, (measure_mono ?_).trans hprob⟩
  intro v hv
  change K < sampleEnvelope v
  by_contra hbad
  have hle := le_of_not_gt hbad
  apply hv
  exact ⟨fun i a => (coordinate_le_sampleEnvelope v i a).trans hle,
    fun i j => (inverse_entry_le_sampleEnvelope v i j).trans hle⟩

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `graph_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

/-- A nonnegative polynomial controlling every Hermite factor of index at most two. -/
noncomputable def samplePolynomial {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  2 + (∑ i, ∑ a, (v i a) ^ 2) + ((d : ℝ)⁻¹) ^ 2

theorem samplePolynomial_one_le {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    1 ≤ samplePolynomial v := by
  have hsum : 0 ≤ ∑ i, ∑ a, (v i a) ^ 2 := by positivity
  unfold samplePolynomial
  nlinarith [sq_nonneg (d : ℝ)⁻¹]

theorem samplePolynomial_isPolyFn (d m : ℕ) :
    IsPolyFn (samplePolynomial : (Fin m → Fin d → ℝ) → ℝ) := by
  unfold samplePolynomial
  exact ((IsPolyFn.const 2).add (IsPolyFn.sum Finset.univ (fun i _ =>
    IsPolyFn.sum Finset.univ (fun a _ => (IsPolyFn.coord i a).pow 2)))).add
      (IsPolyFn.const _)

theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg x]

theorem sampleHermite_le_samplePolynomial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (i : Fin m) (a : Fin d) {k : ℕ} (hk : k ≤ 2) :
    |(sampleHermite d k).eval (v i a)| ≤ samplePolynomial v := by
  have h1 : (v i a) ^ 2 ≤ ∑ b, (v i b) ^ 2 :=
    Finset.single_le_sum (f := fun b => (v i b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ b, (v i b) ^ 2) ≤ ∑ j, ∑ b, (v j b) ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ b, (v j b) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hsq := h1.trans h2
  have hkinv := abs_le_one_add_sq (d : ℝ)⁻¹
  have hx := abs_le_one_add_sq (v i a)
  have hki : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hki with rfl | rfl | rfl
  · simpa only [sampleHermite_zero, Polynomial.eval_one, abs_one] using samplePolynomial_one_le v
  · simp only [sampleHermite_one, Polynomial.eval_X]
    unfold samplePolynomial
    nlinarith [sq_nonneg (d : ℝ)⁻¹]
  · have he : (sampleHermite d 2).eval (v i a) = (v i a) ^ 2 - (d : ℝ)⁻¹ := by
      norm_num [sampleHermite, pow_two, div_eq_mul_inv]
    rw [he]
    calc
      |(v i a) ^ 2 - (d : ℝ)⁻¹| ≤ |(v i a) ^ 2| + |(d : ℝ)⁻¹| := abs_sub _ _
      _ ≤ samplePolynomial v := by
        rw [abs_of_nonneg (sq_nonneg _)]
        unfold samplePolynomial
        nlinarith

@[irreducible] noncomputable def embeddingCount (d m s c : ℕ) : ℝ :=
  (Fintype.card (Fin s ↪ Fin m) : ℝ) * (Fintype.card (Fin c ↪ Fin d) : ℝ)

theorem embeddingCount_nonneg (d m s c : ℕ) : 0 ≤ embeddingCount d m s c := by
  unfold embeddingCount
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

noncomputable def embeddingCountBudget (d m D : ℕ) : ℝ :=
  1 + ∑ s : Fin (D + 1), ∑ c : Fin (D + 1), embeddingCount d m s.val c.val

theorem embeddingCountBudget_nonneg (d m D : ℕ) : 0 ≤ embeddingCountBudget d m D := by
  unfold embeddingCountBudget
  exact add_nonneg zero_le_one
    (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun c _ => embeddingCount_nonneg _ _ _ _)

theorem embeddingCount_le_budget (d m D s c : ℕ) (hs : s ≤ D) (hc : c ≤ D) :
    embeddingCount d m s c ≤ embeddingCountBudget d m D := by
  let si : Fin (D + 1) := ⟨s, by omega⟩
  let ci : Fin (D + 1) := ⟨c, by omega⟩
  have h1 : embeddingCount d m s c ≤ ∑ k : Fin (D + 1), embeddingCount d m s k.val :=
    Finset.single_le_sum (f := fun k : Fin (D + 1) => embeddingCount d m s k.val)
      (fun k _ => embeddingCount_nonneg _ _ _ _) (Finset.mem_univ ci)
  have h2 : (∑ k : Fin (D + 1), embeddingCount d m s k.val) ≤
      ∑ j : Fin (D + 1), ∑ k : Fin (D + 1), embeddingCount d m j.val k.val :=
    Finset.single_le_sum (f := fun j : Fin (D + 1) => ∑ k : Fin (D + 1), embeddingCount d m j.val k.val)
      (fun j _ => Finset.sum_nonneg fun k _ => embeddingCount_nonneg _ _ _ _) (Finset.mem_univ si)
  unfold embeddingCountBudget
  linarith

noncomputable def graphEntryEnvelope (d m D : ℕ) (v : Fin m → Fin d → ℝ) : ℝ :=
  embeddingCountBudget d m D * samplePolynomial v ^ (D * D)

theorem graphEntryEnvelope_nonneg (d m D : ℕ) (v : Fin m → Fin d → ℝ) :
    0 ≤ graphEntryEnvelope d m D v := by
  unfold graphEntryEnvelope
  exact mul_nonneg (embeddingCountBudget_nonneg _ _ _)
    (pow_nonneg (zero_le_one.trans (samplePolynomial_one_le v)) _)

theorem graphEntryEnvelope_isPolyFn (d m D : ℕ) :
    IsPolyFn (graphEntryEnvelope d m D) := by
  exact ((samplePolynomial_isPolyFn d m).pow _).smul _

/-- Vertex and index budgets give one polynomial entry envelope for every shape. No choice
of a representative graph, canonical encoding, or simultaneous coefficient event is needed. -/
theorem matrix_entry_le_graphEntryEnvelope {d m D : ℕ} (v : Fin m → Fin d → ℝ)
    (τ : BipartiteShape) (hτ : ∀ s c, τ.index s c ≤ 2) (hD : τ.vertexCount ≤ D)
    (i j : Fin d) : |τ.matrix v i j| ≤ graphEntryEnvelope d m D v := by
  let P := samplePolynomial v
  have hP : 0 ≤ P := zero_le_one.trans (samplePolynomial_one_le v)
  have hw (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
      |τ.labelingWeight v s c| ≤ P ^ (τ.squares * τ.circles) := by
    simp only [BipartiteShape.labelingWeight, Finset.abs_prod]
    calc
      (∏ a, ∏ b, |(sampleHermite d (τ.index a b)).eval (v (s a) (c b))|) ≤
          ∏ _a : Fin τ.squares, ∏ _b : Fin τ.circles, P := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
        intro a ha
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b hb =>
          sampleHermite_le_samplePolynomial v _ _ (hτ a b)
      _ = P ^ (τ.squares * τ.circles) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← pow_mul, Nat.mul_comm]
  have hentry : |τ.matrix v i j| ≤
      (Fintype.card (Fin τ.squares ↪ Fin m) : ℝ) *
      (Fintype.card (Fin τ.circles ↪ Fin d) : ℝ) * P ^ (τ.squares * τ.circles) := by
    unfold BipartiteShape.matrix
    calc
      |∑ s, ∑ c, if c τ.left = i ∧ c τ.right = j then τ.labelingWeight v s c else 0| ≤
          ∑ s, ∑ c, |if c τ.left = i ∧ c τ.right = j then τ.labelingWeight v s c else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _s : Fin τ.squares ↪ Fin m, ∑ _c : Fin τ.circles ↪ Fin d,
          P ^ (τ.squares * τ.circles) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro c hc
        split_ifs
        · exact hw s c
        · simpa using pow_nonneg hP (τ.squares * τ.circles)
      _ = _ := by simp; ring
  have hs : τ.squares ≤ D := by unfold BipartiteShape.vertexCount at hD; omega
  have hc : τ.circles ≤ D := by unfold BipartiteShape.vertexCount at hD; omega
  have hentry' : |τ.matrix v i j| ≤
      embeddingCount d m τ.squares τ.circles * P ^ (τ.squares * τ.circles) := by
    simpa only [embeddingCount] using hentry
  exact hentry'.trans (mul_le_mul (embeddingCount_le_budget d m D _ _ hs hc)
    (pow_le_pow_right₀ (samplePolynomial_one_le v) (Nat.mul_le_mul hs hc))
    (pow_nonneg hP _) (embeddingCountBudget_nonneg _ _ _))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `compression_entropy` -/

section

/-!
# Coarse physical compression entropy

All component seeds, cut-root penalties and exceptional mates have polynomial
pool cost with an exponent linear in the total stored exceptional occurrences.
The factor two for each regular square class remains explicit, ready for the
actual aspect-ratio damping before the exceptional tags are summed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance coarseCompressionEntropyQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

private def globalSlotsRootSeedEquiv {k : ℕ} (ts : Fin k → SquareTree) :
    FourierSlotOccurrence (fun i => (ts i).encode.toShape) ≃
      Σ i, TraceTransport.TargetSlot (ts i).encode.toShape where
  toFun s := ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩
  invFun s := ⟨⟨s.1, s.2.1, s.2.2.1⟩, s.2.2.2⟩
  left_inv s := by rcases s with ⟨⟨i, b, c⟩, r⟩; rfl
  right_inv s := by rcases s with ⟨i, b, c, r⟩; rfl

/-- The one-component seed pool is the physical global Fourier-slot set. -/
theorem globalFourierSlots_card_eq_rootSeedCount {k : ℕ} (ts : Fin k → SquareTree) :
    Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) =
      physicalRootSeedCount ts := by
  rw [Nat.card_congr (globalSlotsRootSeedEquiv ts), Nat.card_sigma]
  rfl

/-- The actual fixed-exceptional-tag fiber has only a linear exceptional
entropy exponent. Its local orientation/Wick multiplicity is still charged
once per earlier regular square class. -/
theorem card_exceptionalDataFiber_le_pool {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (pool : ℕ)
    (hpool : 3 ≤ pool) (hseed : physicalRootSeedCount ts ≤ pool) :
    Nat.card (ExceptionalDataFiber ts d E) ≤
      pool ^ (2 * k + 16 * (E.1.1.card + E.2.1.card)) *
        2 ^ exceptionalTagEarlierBudget ts E := by
  classical
  have hF : Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ≤ pool := by
    rw [globalFourierSlots_card_eq_rootSeedCount]
    exact hseed
  have hC : Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) ≤
      k + 4 * (E.1.1.card + E.2.1.card) := by
    simpa only [Nat.card_eq_fintype_card] using exceptionalDataPhysicalComponents_card_le ts E
  have hQ := exceptionalData_cutSlots_sum_le ts E
  have hcard := card_exceptionalDataFiber_le ts d hindex E pool (by omega) hseed
  rw [exceptionalDataSquareSlots_card] at hcard
  calc
    _ ≤ Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ^ (4 * E.1.1.card) *
        (2 ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
          pool ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
            2 ^ exceptionalTagEarlierBudget ts E *
              3 ^ (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) := hcard
    _ ≤ pool ^ (4 * E.1.1.card) *
        (pool ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
          pool ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
            2 ^ exceptionalTagEarlierBudget ts E *
              pool ^ (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hF _)
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ pool) _))
      · exact Nat.pow_le_pow_left hpool _
    _ = pool ^ (4 * E.1.1.card +
          2 * Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) +
            (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) *
              2 ^ exceptionalTagEarlierBudget ts E := by
      simp only [two_mul, pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega : 1 ≤ pool) (by omega))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
