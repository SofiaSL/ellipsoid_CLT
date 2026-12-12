import graph.block.closure

/-!
# Exact global dimension deficit

Quotient vertex labels contribute two powers of the dimension for a square
class and one for a circle class. The Hermite degree contributes twice the
total decorated cost. The difference is exactly half the excess weighted
middle-appearance count above the trace boundary baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem endpoint_occurrence_card {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b)
    (endpoint : Quotient r → Fin k)
    (hmem : ∀ C, endpoint C ∈ appearanceBlocks r block C) :
    (Finset.univ.filter (fun a => endpoint (Quotient.mk r a) = block a)).card =
      Nat.card (Quotient r) := by
  classical
  let : Fintype (Quotient r) := Fintype.ofFinite _
  let S := Finset.univ.filter (fun a => endpoint (Quotient.mk r a) = block a)
  have hbij : Function.Bijective (fun a : S => Quotient.mk r (a : ι)) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hinj a b
      · calc
          block a = endpoint (Quotient.mk r (a : ι)) := (Finset.mem_filter.mp a.property).2.symm
          _ = endpoint (Quotient.mk r (b : ι)) := congrArg endpoint hab
          _ = block b := (Finset.mem_filter.mp b.property).2
      · exact Quotient.exact hab
    · intro C
      obtain ⟨a, hblock, hclass⟩ := (Finset.mem_filter.mp (hmem C)).2
      refine ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hclass⟩
      rw [hclass]
      exact hblock.symm
  have hc := Fintype.card_congr (Equiv.ofBijective _ hbij)
  simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using hc

/-- With at most one class occurrence per block, each class has exactly one
first occurrence and one last occurrence; every other occurrence is middle. -/
theorem middle_occurrence_card {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b)
    (hrepeat : ∀ C : Quotient r, firstAppearance r block C < lastAppearance r block C) :
    (Finset.univ.filter (fun a => MiddleAppearance r block (Quotient.mk r a) (block a))).card +
      2 * Nat.card (Quotient r) = Fintype.card ι := by
  classical
  have hfirst := endpoint_occurrence_card r block hinj (firstAppearance r block)
    (fun C => Finset.min'_mem _ _)
  have hlast := endpoint_occurrence_card r block hinj (lastAppearance r block)
    (fun C => Finset.max'_mem _ _)
  have hpoint (a : ι) :
      (if MiddleAppearance r block (Quotient.mk r a) (block a) then 1 else 0) +
      (if firstAppearance r block (Quotient.mk r a) = block a then 1 else 0) +
      (if lastAppearance r block (Quotient.mk r a) = block a then 1 else 0) = (1 : ℕ) := by
    have hmin := firstAppearance_le r block a
    have hmax := le_lastAppearance r block a
    have hlt := hrepeat (Quotient.mk r a)
    by_cases hf : firstAppearance r block (Quotient.mk r a) = block a
    · have hl : lastAppearance r block (Quotient.mk r a) ≠ block a := by omega
      have hm : ¬MiddleAppearance r block (Quotient.mk r a) (block a) := by
        intro hm
        exact (ne_of_lt hm.1) hf
      simp [hf, hl, hm]
    · by_cases hl : lastAppearance r block (Quotient.mk r a) = block a
      · have hm : ¬MiddleAppearance r block (Quotient.mk r a) (block a) := by
          intro hm
          exact (ne_of_lt hm.2) hl.symm
        simp [hf, hl, hm]
      · have hm : MiddleAppearance r block (Quotient.mk r a) (block a) :=
          ⟨lt_of_le_of_ne hmin hf, lt_of_le_of_ne hmax (Ne.symm hl)⟩
        simp [hf, hl, hm]
  have hsum : (∑ a : ι, (
      (if MiddleAppearance r block (Quotient.mk r a) (block a) then 1 else 0) +
      (if firstAppearance r block (Quotient.mk r a) = block a then 1 else 0) +
      (if lastAppearance r block (Quotient.mk r a) = block a then 1 else 0))) =
      ∑ _a : ι, (1 : ℕ) := Finset.sum_congr rfl (fun a _ => hpoint a)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Nat.cast_id] at hsum
  rw [hfirst, hlast] at hsum
  omega

noncomputable def weightedMiddleTotal {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : ℕ :=
  ∑ i, (2 * (middleSquares p i).card + (middleCircles p i).card)

noncomputable def middleStepCount {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : ℕ :=
  (Finset.univ.filter (MiddleBlockStep p)).card

noncomputable def dimensionDeficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : ℤ :=
  2 * (∑ i, (ts i).cost : ℕ) -
    (2 * (Nat.card (Quotient p.square) : ℤ) + Nat.card (Quotient p.circle)) + 1

private theorem occurrence_card_as_sum {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (Finset.univ.filter (fun a : SquareOccurrence τ =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square a) a.1)).card =
        ∑ i, (middleSquares p i).card := by
  classical
  have hcard := (Finset.sum_boole (R := ℕ)
    (fun a : SquareOccurrence τ =>
      MiddleAppearance p.square Sigma.fst (Quotient.mk p.square a) a.1) Finset.univ).symm
  simp only [Nat.cast_id] at hcard
  rw [hcard, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ b : Fin (τ i).squares, if BlockMiddleSquare p i b then 1 else 0) = _
  simpa only [Nat.cast_id, middleSquares] using Finset.sum_boole (R := ℕ) (BlockMiddleSquare p i) Finset.univ

private theorem circle_occurrence_card_as_sum {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (Finset.univ.filter (fun a : CircleOccurrence τ =>
      MiddleAppearance p.circle Sigma.fst (Quotient.mk p.circle a) a.1)).card =
        ∑ i, (middleCircles p i).card := by
  classical
  have hcard := (Finset.sum_boole (R := ℕ)
    (fun a : CircleOccurrence τ =>
      MiddleAppearance p.circle Sigma.fst (Quotient.mk p.circle a) a.1) Finset.univ).symm
  simp only [Nat.cast_id] at hcard
  rw [hcard, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ e : Fin (τ i).circles, if BlockMiddleCircle p i e then 1 else 0) = _
  simpa only [Nat.cast_id, middleCircles] using Finset.sum_boole (R := ℕ) (BlockMiddleCircle p i) Finset.univ

/-- The weighted number of actual middle occurrences is exactly the total
weighted vertex-occurrence count minus the two endpoints of each quotient class. -/
theorem weightedMiddleTotal_class_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    weightedMiddleTotal p + 2 *
      (2 * Nat.card (Quotient p.square) + Nat.card (Quotient p.circle)) =
      4 * (∑ i, (ts i).cost) + k := by
  classical
  have hsq := middle_occurrence_card p.square Sigma.fst (by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
    change i = j at hij
    subst j
    have heq := p.square_injective i a b hab
    subst b
    rfl) (fun C => firstAppearance_lt_lastAppearance p.square Sigma.fst (by
      intro a
      obtain ⟨j, hji, b, hab⟩ := (encoded_occurrences_repeat ts d p h).1 a.1 a.2
      exact ⟨⟨j, b⟩, hji, hab⟩) C)
  have hci := middle_occurrence_card p.circle Sigma.fst (by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
    change i = j at hij
    subst j
    have heq := p.circle_injective i a b hab
    subst b
    rfl) (fun C => firstAppearance_lt_lastAppearance p.circle Sigma.fst (by
      intro a
      obtain ⟨j, hji, e, hae⟩ := (encoded_occurrences_repeat ts d p h).2 a.1 a.2
      exact ⟨⟨j, e⟩, hji, hae⟩) C)
  rw [occurrence_card_as_sum p] at hsq
  rw [circle_occurrence_card_as_sum p] at hci
  simp only [Fintype.card_sigma, Fintype.card_fin, Cactus.encode_squares,
    FramedShape.toShape_squares] at hsq
  simp only [Fintype.card_sigma, Fintype.card_fin, Cactus.encode_circles,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hci
  have hcostsum : (∑ i, 2 * (ts i).cost) = 2 * ∑ i, (ts i).cost :=
    (Finset.mul_sum Finset.univ (fun i => (ts i).cost) 2).symm
  rw [hcostsum] at hci
  have hsqCommon : (∑ i : Fin k, (middleSquares p i).card) +
      2 * Nat.card (Quotient p.square) = ∑ i : Fin k, (ts i).cost := by
    convert hsq using 1; congr!
  have hciCommon : (∑ i : Fin k, (middleCircles p i).card) +
      2 * Nat.card (Quotient p.circle) = 2 * (∑ i : Fin k, (ts i).cost) + k := by
    convert hci using 1
  have htotal : weightedMiddleTotal p =
      2 * (∑ i : Fin k, (middleSquares p i).card) +
        (∑ i : Fin k, (middleCircles p i).card) := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib, Finset.mul_sum]
  omega

/-- Integer form: the actual deficit is half the global excess over the
`k - 2` trace-boundary baseline. No natural-number subtraction is used. -/
theorem weightedMiddleTotal_eq_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (weightedMiddleTotal p : ℤ) = (k : ℤ) - 2 + 2 * dimensionDeficit ts p := by
  have heq := weightedMiddleTotal_class_count ts d p h
  have hz := congrArg (fun n : ℕ => (n : ℤ)) heq
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hz
  unfold dimensionDeficit
  omega

private theorem F_incoming_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : 0 < i.val)
    (hF : FirstBlockStep p i) :
    BlockMiddleCircle p i (Cactus.encode (ts i)).toShape.left := by
  let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hji : j < i := by change i.val - 1 < i.val; omega
  have hnext : nextIndex j = i := by
    apply Fin.ext
    change (i.val - 1 + 1) % k = i.val
    have hp : i.val - 1 + 1 = i.val := by omega
    rw [hp, Nat.mod_eq_of_lt i.isLt]
  have hrel := p.trace_boundary j
  rw [hnext] at hrel
  have heq : circleFirst p ⟨j, (Cactus.encode (ts j)).toShape.right⟩ =
      circleFirst p ⟨i, (Cactus.encode (ts i)).toShape.left⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) (Quotient.sound hrel)
  have hpast := circleFirst_le_block p j (Cactus.encode (ts j)).toShape.right
  rw [heq] at hpast
  obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i)
    (Cactus.encode (ts i)).toShape.left
  exact ⟨hpast.trans_lt hji, first_square_forces_circle_future d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i b _
    (Nat.pos_of_ne_zero hb) (hF.1 b)⟩

private theorem R_outgoing_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i.val + 1 < k)
    (hR : LastBlockStep p i) :
    BlockMiddleCircle p i (Cactus.encode (ts i)).toShape.right := by
  have hij : i < nextIndex i := by
    change i.val < (i.val + 1) % k
    rw [Nat.mod_eq_of_lt hi]
    omega
  have heq : circleLast p ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
      circleLast p ⟨nextIndex i, (Cactus.encode (ts (nextIndex i))).toShape.left⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) (Quotient.sound (p.trace_boundary i))
  have hfuture := block_le_circleLast p (nextIndex i)
    (Cactus.encode (ts (nextIndex i))).toShape.left
  rw [← heq] at hfuture
  obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i)
    (Cactus.encode (ts i)).toShape.right
  exact ⟨last_square_forces_circle_past d p
    (fun j => Cactus.encode_index_le_two (ts j)) h i b _
    (Nat.pos_of_ne_zero hb) (hR.1 b), hij.trans_le hfuture⟩

/-- Every interior trace step contributes a middle trace boundary in the F/R
cases, or the checked weighted separator in the S case. -/
theorem trace_boundary_middle_with_S_baseline {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    k + middleStepCount p ≤ weightedMiddleTotal p + 2 := by
  classical
  have hpoint (i : Fin k) : 1 + (if MiddleBlockStep p i then 1 else 0) ≤
      (2 * (middleSquares p i).card + (middleCircles p i).card) +
        (if i.val = 0 then 1 else 0) + (if i.val + 1 = k then 1 else 0) := by
    by_cases hS : MiddleBlockStep p i
    · have hsep := encoded_S_step_weighted_middle_separator ts d p h i hS
      simp only [hS, ite_true]
      omega
    · simp only [hS, ite_false, add_zero]
      by_cases hzero : i.val = 0
      · simp only [hzero, ite_true]
        omega
      · by_cases hlast : i.val + 1 = k
        · simp only [hlast, ite_true]
          omega
        · have hi : 0 < i.val := by omega
          have hi' : i.val + 1 < k := by have := i.isLt; omega
          have hmid : 1 ≤ 2 * (middleSquares p i).card + (middleCircles p i).card := by
            rcases blockStep_trichotomy p i with hF | hR | hS
            · have hm := F_incoming_middle ts d p h i hi hF
              have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
              omega
            · have hm := R_outgoing_middle ts d p h i hi' hR
              have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
              omega
            · have hsep := encoded_S_step_weighted_middle_separator ts d p h i hS
              omega
          simp only [hzero, hlast, ite_false, add_zero]
          exact hmid
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id] at hsum
  have hzeroCard : (Finset.univ.filter (fun i : Fin k => i.val = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  have hlastCard : (Finset.univ.filter (fun i : Fin k => i.val + 1 = k)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Fin.ext
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  have htotal : (∑ i, 2 * (middleSquares p i).card) +
      (∑ i, (middleCircles p i).card) = weightedMiddleTotal p := by
    simp only [weightedMiddleTotal, Finset.sum_add_distrib]
  rw [htotal] at hsum
  change k + middleStepCount p ≤ weightedMiddleTotal p + _ + _ at hsum
  omega

/-- The trace boundary contributes at least `k - 2` weighted middle appearances. -/
theorem trace_boundary_middle_baseline {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : k ≤ weightedMiddleTotal p + 2 := by
  have hbound := trace_boundary_middle_with_S_baseline ts d p h
  omega

/-- Every S step spends at least one unit of the total excess middle capacity. -/
theorem middleStepCount_le_twice_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (middleStepCount p : ℤ) ≤ 2 * dimensionDeficit ts p := by
  have hbase : (k : ℤ) + (middleStepCount p : ℤ) ≤
      (weightedMiddleTotal p : ℤ) + 2 := by
    exact_mod_cast trace_boundary_middle_with_S_baseline ts d p h
  have heq := weightedMiddleTotal_eq_deficit ts d p h
  omega

/-- Every nonzero encoded-cactus overlap has nonnegative global dimension
deficit. This is the exact power suppression available for global charging. -/
theorem dimensionDeficit_nonneg {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : 0 ≤ dimensionDeficit ts p := by
  have hbase : (k : ℤ) ≤ (weightedMiddleTotal p : ℤ) + 2 := by
    exact_mod_cast trace_boundary_middle_baseline ts d p h
  have heq := weightedMiddleTotal_eq_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

