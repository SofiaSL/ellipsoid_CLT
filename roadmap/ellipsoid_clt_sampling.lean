import roadmap.ellipsoid_clt_last_block

/-!
# Sampling a dual certificate without replacement

Transfer bounds on a certificate for the full cloud to the regular separator
needed on the last block. The full certificate may depend on every row. A finite
permutation average avoids choosing it measurably.
-/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

namespace BlockSampling

variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def count (n : ℕ) : ℝ := Fintype.card (Perm n)

theorem count_pos (n : ℕ) : 0 < count n := by
  unfold count
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Perm n))

def avg (f : Fin n → ℝ) : ℝ := (∑ i, f i) / n

def total (S : Finset (Fin n)) (f : Fin n → ℝ) : ℝ := S.card * avg f

def sample (S : Finset (Fin n)) (f : Fin n → ℝ) (π : Perm n) : ℝ :=
  ∑ i ∈ S, f (π i)

private theorem sum_coord (f : Fin n → ℝ) (i : Fin n) :
    (∑ π : Perm n, f (π i)) = count n * avg f := by
  have hd : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have hu (j : Fin n) : (∑ π : Perm n, f (π j)) = ∑ π : Perm n, f (π i) := by
    simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun π : Perm n => f (π i))
  have he : (∑ j, ∑ π : Perm n, f (π j)) = ∑ _ : Perm n, ∑ j, f j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => Equiv.sum_comp π f
  simp_rw [hu] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [avg, ← mul_div_assoc, eq_div_iff hd, mul_comm]
  exact he

theorem mean (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ π, sample S f π) = count n * total S f := by
  unfold sample
  rw [Finset.sum_comm]
  simp only [sum_coord, Finset.sum_const, nsmul_eq_mul, total]
  ring

private theorem covariance_nonpos (f : Fin n → ℝ) (hf : ∑ i, f i = 0)
    {i j : Fin n} (hij : i ≠ j) : (∑ π : Perm n, f (π i) * f (π j)) ≤ 0 := by
  have hrow : ∑ k, ∑ π : Perm n, f (π i) * f (π k) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro π _
    rw [← Finset.mul_sum, Equiv.sum_comp π f, hf, mul_zero]
  have hsame (k : Fin n) (hk : k ∈ Finset.univ.erase i) :
      (∑ π : Perm n, f (π i) * f (π k)) = ∑ π : Perm n, f (π i) * f (π j) := by
    have hki := Finset.ne_of_mem_erase hk
    simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k)) (fun π : Perm n => f (π i) * f (π j))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl hsame,
    Finset.sum_const, nsmul_eq_mul] at hrow
  by_contra! hp
  have hc : 0 < (Finset.univ.erase i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩⟩
  exact (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun π _ => mul_self_nonneg (f (π i)))
    (mul_pos (Nat.cast_pos.mpr hc) hp)).ne' hrow

private theorem centered_bound (S : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∑ i, f i = 0) :
    (∑ π, sample S f π ^ 2) ≤ ∑ π, sample S (fun i => f i ^ 2) π := by
  simp only [sample, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hi]
  apply add_le_of_nonpos_right
  exact Finset.sum_nonpos fun j hj => covariance_nonpos f hf (Finset.ne_of_mem_erase hj).symm

/-- Variance of the sampled total is bounded by the expected sum of squares.
Paper: Completing a narrow pilot cone, Section 2. -/
theorem variance_bound (hn : 0 < n) (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ π, (sample S f π - total S f)^2) ≤ count n * total S (fun i => f i^2) := by
  let g i := f i - avg f
  have hμ : ∑ i, f i = n * avg f := by
    unfold avg
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have hg : ∑ i, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hμ, sub_self]
  have hsq : (∑ i, (g i)^2) ≤ ∑ i, (f i)^2 := by
    simp only [g, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hμ]
    linarith only [show 0 ≤ (n : ℝ) * (avg f)^2 by positivity]
  have he (π : Perm n) : sample S f π - total S f = sample S g π := by
    simp only [sample, g, total, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [he]
  refine (centered_bound S g hg).trans ?_
  rw [mean]
  unfold total avg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)) (count_pos n).le

variable {d : ℕ}

/-- The indices revealed after conditioning on the pilot. -/
def block (d n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => pilotCount d n ≤ i.val

def ratio (d : ℕ) : ℝ := (lastBlockSize d : ℝ) / d

def tailScale (d : ℕ) : ℝ :=
  ratio d * Real.log (ratio d) * Real.sqrt (Real.log (ratio d))

def mass (d : ℕ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * (|w i| / Real.sqrt (lastBlockSize d))

def bulk (w : Fin n → ℝ) (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ T then 0 else (w i)^2

def headCost (d : ℕ) (w : Fin n → ℝ) (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ T then |w i| else 0) / ratio d

def tailCost (d : ℕ) (a : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((if a / Real.sqrt d < |w i| then |w i| else 0) /
    Real.sqrt (lastBlockSize d)) * tailScale d

/-- Quantitative conditions on the whole certificate, in the normalization of
the restricted weights. The four contributions to the probability bound
are two second moments and two first moments.
Paper: Completing a narrow pilot cone, (3) and Section 2. -/
def Budget (d : ℕ) (C a η : ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) : Prop :=
  let S := block d n
  0 < ratio d ∧ 0 < tailScale d ∧ total S (mass d w) = 2 ∧ total S (bulk w T) + 1 ≤ C^2 ∧
    total S (fun i => mass d w i ^ 2) + total S (fun i => bulk w T i ^ 2) +
      total S (headCost d w T) + total S (tailCost d a w) ≤ η

def restrict (d : ℕ) (w : Fin n → ℝ) (π : Perm n) (i : Fin n) : ℝ :=
  if i ∈ block d n then w (π i) else 0

private theorem sum_restrict (d : ℕ) (w : Fin n → ℝ) (π : Perm n)
    (f : Fin n → ℝ → ℝ) (h0 : ∀ i, f i 0 = 0) :
    (∑ i, f i (restrict d w π i)) = ∑ i ∈ block d n, f i (w (π i)) := by
  rw [← Finset.sum_subset (Finset.subset_univ (block d n))
    (f := fun i => f i (restrict d w π i)) (by intro i _ hi; simp [restrict, hi, h0])]
  exact Finset.sum_congr rfl fun i hi => by simp [restrict, hi]

private theorem sampled_regular {w : Fin n → ℝ} {T : Finset (Fin n)}
    {C a η : ℝ} (h : Budget d C a η w T) (π : Perm n)
    (hm : (sample (block d n) (mass d w) π - total (block d n) (mass d w))^2 ≤ 1)
    (hb : (sample (block d n) (bulk w T) π - total (block d n) (bulk w T))^2 ≤ 1)
    (hh : sample (block d n) (headCost d w T) π ≤ 1)
    (ht : sample (block d n) (tailCost d a w) π ≤ 1) :
    RegularWeight d C a (restrict d w π) := by
  obtain ⟨hr, hs, hμ, hbulk, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [restrict, block, not_le.mpr hi]
  · rw [hμ] at hm
    have he : 2 * ((∑ i, |restrict d w π i|) / Real.sqrt (lastBlockSize d)) =
        sample (block d n) (mass d w) π := by
      rw [sum_restrict d w π (fun _ x => |x|) (by simp), Finset.sum_div, Finset.mul_sum]
      rfl
    constructor <;> nlinarith
  · refine ⟨Finset.univ.filter (fun i => π i ∈ T), ?_, ?_⟩
    · rw [Finset.sum_filter, sum_restrict d w π (fun i x => if π i ∈ T then |x| else 0)
        (by simp)]
      unfold sample headCost at hh
      rw [← Finset.sum_div, div_le_iff₀ hr, one_mul] at hh
      exact hh
    · have he : (Finset.univ.filter (fun i => π i ∈ T))ᶜ =
          Finset.univ.filter (fun i => π i ∉ T) := by ext; simp
      rw [he, Finset.sum_filter, sum_restrict d w π
        (fun i x => if π i ∉ T then x^2 else 0) (by simp)]
      have hu : sample (block d n) (bulk w T) π ≤ C^2 := by nlinarith
      simpa only [sample, bulk, ite_not] using hu
  · rw [Finset.sum_filter, sum_restrict d w π
      (fun _ x => if a / Real.sqrt d < |x| then |x| else 0) (by simp)]
    unfold sample tailCost at ht
    rw [← Finset.sum_mul, ← Finset.sum_div] at ht
    exact (le_div_iff₀ hs).mpr ht

def penalty (d : ℕ) (a : ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) (π : Perm n) : ℝ :=
  let S := block d n
  (sample S (mass d w) π - total S (mass d w))^2 +
    (sample S (bulk w T) π - total S (bulk w T))^2 +
    sample S (headCost d w T) π + sample S (tailCost d a w) π

theorem penalty_sum (hn : 0 < n) {w : Fin n → ℝ} {T : Finset (Fin n)}
    {C a η : ℝ} (h : Budget d C a η w T) :
    ∑ π, penalty d a w T π ≤ count n * η := by
  simp only [penalty, Finset.sum_add_distrib]
  rw [mean, mean]
  refine le_trans (add_le_add_left (add_le_add_left
    (add_le_add (variance_bound hn _ _) (variance_bound hn _ _)) _) _) ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left h.2.2.2.2 (count_pos n).le

theorem regular_or_penalty {w : Fin n → ℝ} {T : Finset (Fin n)}
    {C a η : ℝ} (h : Budget d C a η w T) (π : Perm n) :
    0 ≤ penalty d a w T π ∧
      (RegularWeight d C a (restrict d w π) ∨ 1 ≤ penalty d a w T π) := by
  have hh : 0 ≤ sample (block d n) (headCost d w T) π :=
    Finset.sum_nonneg fun i _ => div_nonneg (by split <;> positivity) h.1.le
  have ht : 0 ≤ sample (block d n) (tailCost d a w) π :=
    Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (by split <;> positivity)
      (Real.sqrt_nonneg _)) h.2.1.le
  refine ⟨by unfold penalty; dsimp; positivity, ?_⟩
  by_cases he : 1 ≤ penalty d a w T π
  · exact Or.inr he
  simp only [penalty, not_le] at he
  left
  apply sampled_regular h π <;> linarith [sq_nonneg (sample (block d n) (mass d w) π -
    total (block d n) (mass d w)), sq_nonneg (sample (block d n) (bulk w T) π -
      total (block d n) (bulk w T))]

/-- The constraints concern the whole cloud before the pilot block is chosen.
All capped, trace-one matrices are tested against the same weights. -/
def HasCertificate (v : Fin n → Fin d → ℝ) (C a η : ℝ) : Prop :=
  ∃ w T, Budget d C a η w T ∧
    ∀ X, InSectionCone v 0 X → X.trace = 1 → 0 < lastScore v w X

private theorem score_restrict {v : Fin n → Fin d → ℝ} (π : Perm n) (w : Fin n → ℝ)
    {X : Mat d} (hx : InSectionCone (v ∘ π) (pilotCount d n) X) (ht : X.trace = 1) :
    lastScore (v ∘ π) (restrict d w π) X = lastScore v w X := by
  unfold lastScore
  rw [← Equiv.sum_comp π (fun i => w i * (v i ⬝ᵥ (X *ᵥ v i) - (1 - 4 / (d : ℝ))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < pilotCount d n
  · have he := hx.2.2 i hi
    rw [ht, mul_one] at he
    simp at he
    simp [he]
  · simp [restrict, block, le_of_not_gt hi]

private theorem not_lastSeparator {v : Fin n → Fin d → ℝ} (hf : CappedFit v)
    (π : Perm n) : ¬ LastSeparator (v ∘ π) := by
  obtain ⟨X, hX, ht, hc, he⟩ := hf
  rintro ⟨w, _, h⟩
  have hx : InSectionCone (v ∘ π) (pilotCount d n) X :=
    ⟨hX, by rwa [ht, mul_one], fun i _ => by rw [ht, mul_one]; exact he (π i)⟩
  have := h X hx ht
  simp [lastScore, he] at this

def Bad (d n : ℕ) (C a : ℝ) : Set (Fin n → Fin d → ℝ) :=
  {v | LastSeparator v ∧ ¬ RegularSeparator v C a}

private theorem sampled_bound {C a η : ℝ} (hn : 0 < n) (hη : 0 ≤ η)
    {v : Fin n → Fin d → ℝ} (hv : CappedFit v ∨ HasCertificate v C a η) :
    ∑ π : Perm n, (Bad d n C a).indicator (1 : (Fin n → Fin d → ℝ) → ℝ) (v ∘ π) ≤ count n * η := by
  rcases hv with hf | ⟨w, T, hb, h⟩
  · refine le_trans (Finset.sum_nonpos fun π _ => ?_) (mul_nonneg (count_pos _).le hη)
    have hnm : v ∘ π ∉ Bad d n C a := fun hm => not_lastSeparator hf π hm.1
    rw [Set.indicator_of_notMem hnm]
  refine le_trans (Finset.sum_le_sum fun π _ => ?_) (penalty_sum hn hb)
  obtain ⟨hp, hor⟩ := regular_or_penalty hb π
  by_cases hm : v ∘ π ∈ Bad d n C a
  · rw [Set.indicator_of_mem hm, Pi.one_apply]
    refine hor.resolve_left fun hw => hm.2 ⟨restrict d w π, hw, ?_⟩
    intro X hx ht
    rw [score_restrict π w hx ht]
    exact h X ⟨hx.1, hx.2.1, fun i hi => by omega⟩ ht
  · rwa [Set.indicator_of_notMem hm]

open private compact_pilot_slice from roadmap.ellipsoid_clt_last_block

private theorem open_strict (w : Fin n → ℝ) :
    IsOpen {v : Fin n → Fin d → ℝ |
      ∀ X, InSectionCone v (pilotCount d n) X → X.trace = 1 → 0 < lastScore v w X} := by
  let K := {X : Mat d | InSectionCone (0 : Fin n → Fin d → ℝ) 0 X ∧ X.trace = 1}
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_pilot_slice _ _)
  let B : Set ((Fin n → Fin d → ℝ) × K) :=
    {z | (∀ i : Fin n, i.val < pilotCount d n →
      z.1 i ⬝ᵥ (z.2.val *ᵥ z.1 i) = (1 - 4 / (d : ℝ)) * z.2.val.trace) ∧
      lastScore z.1 w z.2.val ≤ 0}
  have hcl : IsClosed B := by
    simp only [B, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ?_ ?_).inter (isClosed_le ?_ continuous_const)
    · exact (by fun_prop : Continuous (fun z : (Fin n → Fin d → ℝ) × K => z.1 i)).dotProduct
        ((by fun_prop : Continuous (fun z : (Fin n → Fin d → ℝ) × K => z.2.val)).matrix_mulVec
          (by fun_prop))
    · fun_prop
    · unfold lastScore
      apply continuous_finsetSum
      intro i _
      exact continuous_const.mul (((by fun_prop : Continuous
        (fun z : (Fin n → Fin d → ℝ) × K => z.1 i)).dotProduct
        ((by fun_prop : Continuous (fun z : (Fin n → Fin d → ℝ) × K => z.2.val)).matrix_mulVec
          (by fun_prop))).sub continuous_const)
  convert (isClosedMap_fst_of_compactSpace B hcl).isOpen_compl using 1
  ext v
  constructor
  · intro hv
    rintro ⟨⟨v, X⟩, ⟨he, hl⟩, rfl⟩
    exact hl.not_gt (hv X.val ⟨X.property.1.1, X.property.1.2.1, he⟩ X.property.2)
  · intro hv X hx ht
    by_contra! h
    exact hv ⟨(v, ⟨X, ⟨hx.1, hx.2.1, fun _ hi => by omega⟩, ht⟩), ⟨hx.2.2, h⟩, rfl⟩

private theorem measurable_bad (d n : ℕ) (C a : ℝ) : MeasurableSet (Bad d n C a) := by
  have aux (P : (Fin n → ℝ) → Prop) :
      IsOpen {v : Fin n → Fin d → ℝ | ∃ w, P w ∧
        ∀ X, InSectionCone v (pilotCount d n) X → X.trace = 1 → 0 < lastScore v w X} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    apply isOpen_iUnion
    intro w
    by_cases hw : P w
    · simpa only [hw, Set.ofPred_true, Set.univ_inter] using (open_strict (d := d) w)
    · simp [hw]
  exact (aux (fun w => ∀ i : Fin n, i.val < pilotCount d n → w i = 0)).measurableSet.inter
    (aux (RegularWeight d C a)).measurableSet.compl

private theorem perm_preserving (d : ℕ) (π : Perm n) :
    MeasurePreserving (fun v => v ∘ π) (pilotLawMeasure d n) (pilotLawMeasure d n) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => standardPointLaw d) π.symm
  convert h using 1
  funext v i
  have he := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin n => Fin d → ℝ) π.symm v (π i)
  simpa using he.symm

/-- Failure of the separator estimate costs at most the exceptional probability
for the full certificate plus its sampling budget. No independence assumption
on the separator is needed.
Paper: Completing a narrow pilot cone, Section 2. -/
theorem separator_bound (d n : ℕ) (hn : 0 < n) (C a η : ℝ) (hη : 0 ≤ η) :
    (pilotLawMeasure d n).real (Bad d n C a) ≤ η +
      (pilotLawMeasure d n).real {v | ¬ CappedFit v ∧ ¬ HasCertificate v C a η} := by
  let μ := pilotLawMeasure d n
  let E := {v : Fin n → Fin d → ℝ | ¬ CappedFit v ∧ ¬ HasCertificate v C a η}
  let F := toMeasurable μ E
  have hF : MeasurableSet F := measurableSet_toMeasurable _ _
  let f (π : Perm n) (v : Fin n → Fin d → ℝ) :=
    (Bad d n C a).indicator (1 : (Fin n → Fin d → ℝ) → ℝ) (v ∘ π)
  have he (π : Perm n) : f π = ((fun v => v ∘ π) ⁻¹' (Bad d n C a)).indicator 1 := by
    ext v
    by_cases hv : v ∘ π ∈ Bad d n C a <;> simp [f, Set.indicator, hv]
  have hi (π : Perm n) : Integrable (f π) μ := by
    rw [he π]
    exact (integrable_const (μ := μ) (1:ℝ)).indicator
      ((measurable_bad d n C a).preimage (perm_preserving d π).measurable)
  have hval (π : Perm n) : ∫ v, f π v ∂μ = μ.real (Bad d n C a) := by
    have h := measurable_bad d n C a
    rw [he, integral_indicator_one (h.preimage (perm_preserving d π).measurable)]
    exact (perm_preserving d π).measureReal_preimage h.nullMeasurableSet
  let g := F.indicator (1 : (Fin n → Fin d → ℝ) → ℝ)
  have hgi : Integrable g μ := (integrable_const (μ := μ) (1:ℝ)).indicator hF
  have hpt (v) : ∑ π, f π v ≤ count n * (η + g v) := by
    by_cases hv : v ∈ F
    · have he : g v = 1 := Set.indicator_of_mem hv _
      rw [he]
      calc
        _ ≤ ∑ _ : Perm n, (1:ℝ) := Finset.sum_le_sum fun π _ => by
          unfold f
          by_cases h : v ∘ π ∈ Bad d n C a <;> simp [h]
        _ = count n := by simp [count]
        _ ≤ _ := le_mul_of_one_le_right (count_pos n).le (by linarith)
    · have hnE : v ∉ E := fun he => hv (subset_toMeasurable μ E he)
      have hok : CappedFit v ∨ HasCertificate v C a η := by
        by_cases hc : CappedFit v
        · exact Or.inl hc
        · exact Or.inr (by_contra fun h => hnE ⟨hc, h⟩)
      rw [show g v = 0 from Set.indicator_of_notMem hv _, add_zero]
      exact sampled_bound hn hη hok
  have h := integral_mono (integrable_finsetSum _ (fun π _ => hi π))
    (((integrable_const η).add hgi).const_mul (count n)) hpt
  rw [integral_finsetSum _ (fun π _ => hi π), integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const η) hgi] at h
  have hv : ∫ v, g v ∂μ = μ.real E := by
    rw [show g = F.indicator 1 from rfl, integral_indicator_one hF, Measure.real, Measure.real,
      show F = toMeasurable μ E from rfl, measure_toMeasurable]
  simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv, integral_const,
    probReal_univ, one_smul] at h
  exact le_of_mul_le_mul_left h (count_pos n)

end BlockSampling

open BlockSampling

/-- A full-sample delocalization input. The row order plays no role in the
constraints on the certificate. -/
def FullSeparatorEstimate (m : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ η : ℕ → ℝ, (∀ d, 0 ≤ η d) ∧
    Tendsto η atTop (𝓝 0) ∧ Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ¬ CappedFit v ∧ ¬ HasCertificate v C a (η d)}) atTop (𝓝 0)

theorem separatorSpread_of_full {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (h : FullSeparatorEstimate m) : SeparatorSpread m := by
  obtain ⟨C, hC, ha⟩ := h
  refine ⟨C, hC, fun a hpos => ?_⟩
  obtain ⟨η, hn, he, hf⟩ := ha a hpos
  have ht := he.add hf
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm.eventually_admissible] with d hd
  exact separator_bound d (m d) (hd.1.trans_le hd.2) C a _ (hn d)

end EllipsoidFitting.CriticalCLT
