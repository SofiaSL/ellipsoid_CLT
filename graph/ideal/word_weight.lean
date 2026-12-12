import graph.peak.deletion
import graph.peak.two_weight
import graph.adjacent.peak_insertion
import graph.peak.two_reconstruction
import graph.block.peak_existence
import graph.peak.weight_sum

/-!
# Word weight

This module collects the following parts, each in its own section:

- `parity`: Graph-class parity in zero-deficit trace overlaps
- `word_code`: One binary word encodes an actual zero-deficit overlap
- `word_weight`: Covariance-weighted fibers of the actual one-word encoding
-/

/-! ## `parity` -/

section

/-!
# Graph-class parity in zero-deficit trace overlaps

Repeated actual peak deletion shows that every graph class occurs an even
number of times in a zero-deficit nonzero overlap. The induction keeps the
shorter Gaussian overlap and its dimension deficit, rather than assuming a
matching or a Catalan encoding. The two-block case ends the induction.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Any natural weight assigned to graph classes has even total weight in a
nonzero zero-deficit overlap. In particular each individual class occurs an
even number of times. -/
theorem graphClass_weight_even_of_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hdef : dimensionDeficit ts p = 0)
    (w : Cactus.GraphClass → ℕ) : Even (∑ i, w (Cactus.graphClass (ts i))) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        obtain ⟨i, j, hij, _, _⟩ :=
          exists_adjacent_F_R_of_deficit_zero ts d (by omega) p h hdef
        have hi := i.isLt
        have hj := j.isLt
        omega
      | succ n =>
        obtain ⟨i, j, hij, hF, hR⟩ :=
          exists_adjacent_F_R_of_deficit_zero ts d (by omega) p h hdef
        let e := peakRotation i
        let he := peakRotation_nextIndex i
        let qs := fun t => ts (e t)
        let q := p.reindex e he
        have hq : overlapMoment d q ≠ 0 := by
          simpa only [q, overlapMoment_reindex] using h
        have hqdef : dimensionDeficit qs q = 0 := by
          simpa only [qs, q, dimensionDeficit_reindex] using hdef
        obtain ⟨hsource, htarget⟩ := peakRotation_final_steps ts d p h i j hij hF hR
        have hclass : Cactus.graphClass (qs (finalPeakSource n)) =
            Cactus.graphClass (qs (finalPeakTarget n)) :=
          adjacent_F_R_graphClass_eq qs d q hq (finalPeakSource n) (finalPeakTarget n)
            rfl hsource htarget
        have hpref : Even (∑ t : Fin n, w (Cactus.graphClass (qs (t.castAdd 2)))) := by
          by_cases hn : n = 0
          · subst n
            simp
          · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
            let r := q.deleteFinalPeak qs d hq hsource htarget
            have hr : overlapMoment d r ≠ 0 :=
              overlapMoment_deleteFinalPeak_ne_zero qs d q hq hsource htarget
            have hrdef : dimensionDeficit (fun t : Fin n => qs (t.castAdd 2)) r = 0 := by
              rw [dimensionDeficit_deleteFinalPeak hn0 qs d q hq hsource htarget, hqdef]
            exact ih n (by omega) (fun t : Fin n => qs (t.castAdd 2)) r hr hrdef
        have hsum : (∑ t, w (Cactus.graphClass (qs t))) =
            ∑ t, w (Cactus.graphClass (ts t)) :=
          Equiv.sum_comp e (fun t => w (Cactus.graphClass (ts t)))
        rw [← hsum, Fin.sum_univ_add, Fin.sum_univ_two]
        change Even ((∑ t : Fin n, w (Cactus.graphClass (qs (t.castAdd 2)))) +
          (w (Cactus.graphClass (qs (finalPeakSource n))) +
            w (Cactus.graphClass (qs (finalPeakTarget n)))))
        rw [hclass]
        exact hpref.add ⟨_, rfl⟩

/-- Every graph isomorphism class has even multiplicity in an ideal overlap. -/
theorem graphClass_count_even_of_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hdef : dimensionDeficit ts p = 0)
    (C : Cactus.GraphClass) :
    Even (∑ i, if Cactus.graphClass (ts i) = C then 1 else 0) := by
  classical
  exact graphClass_weight_even_of_deficit_zero ts d p h hdef
    (fun T => if T = C then 1 else 0)

/-- Odd-length scalar trace words cannot have a nonzero zero-deficit overlap. -/
theorem traceLength_even_of_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hdef : dimensionDeficit ts p = 0) : Even k := by
  simpa using graphClass_weight_even_of_deficit_zero ts d p h hdef (fun _ => 1)

/-- Every nonzero odd-length overlap spends at least one full dimension. -/
theorem one_le_dimensionDeficit_of_odd {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hk : Odd k) : 1 ≤ dimensionDeficit ts p := by
  have hnonneg := dimensionDeficit_nonneg ts d p h
  have hne : dimensionDeficit ts p ≠ 0 := by
    intro hzero
    exact (Nat.not_even_iff_odd.mpr hk) (traceLength_even_of_deficit_zero ts d p h hzero)
  omega

/-- A dimension-free support formulation for counting actual Wick contractions. -/
theorem one_le_dimensionDeficit_of_odd_contractions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapContractionCount p ≠ 0) (hk : Odd k) :
    1 ≤ dimensionDeficit ts p := by
  apply one_le_dimensionDeficit_of_odd ts 1 p _ hk
  rw [overlapMoment_one_eq_contractionCount ts p]
  exact_mod_cast h

/-- The full finite-label weight of every odd trace overlap loses the leading
factor of the dimension. Zero contraction counts are included. -/
theorem overlapWeight_odd_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 1 ≤ d)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (hk : Odd k) :
    overlapWeight d m p ≤
      ((m : ℝ) / (d : ℝ) ^ 2) ^ Nat.card (Quotient p.square) *
        (overlapContractionCount p : ℝ) := by
  by_cases hc : overlapContractionCount p = 0
  · have hm : overlapMoment d p = 0 := by
      rw [overlapMoment_encoded_eq_contractionCount ts d p, hc]
      simp
    unfold overlapWeight
    change _ * overlapMoment d p ≤ _
    rw [hm, mul_zero, hc, Nat.cast_zero, mul_zero]
  · have hbound := overlapWeight_le_of_dimensionDeficit_ge ts (m := m) (r := 1) hd p
        (one_le_dimensionDeficit_of_odd_contractions ts p hc hk)
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    apply hbound.trans_eq
    simp only [Nat.cast_one, Real.rpow_neg_one]
    field_simp [hdR]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `word_code` -/

section

/-!
# One binary word encodes an actual zero-deficit overlap

A selected adjacent true/false transition is a function of the initial bits.
Order-preserving deletion restricts that same word. Recursive reconstruction
therefore records no fresh binary classifications: only the actual local graph
isomorphisms remain in the fibers over the one original binary word.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def firstBlockBits {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fin k → Bool := by
  classical
  exact fun i => decide (FirstBlockStep p i)

/-- Any deterministic adjacent true/false transition depends only on the word. -/
noncomputable def bitPeak {n : ℕ} (bits : Fin (n + 2) → Bool) : Option (Fin (n + 1)) := by
  classical
  exact if h : ∃ a : Fin (n + 1), bits a.castSucc = true ∧ bits a.succ = false then
    some (Classical.choose h) else none

abbrev SelectedBitPeak {n : ℕ} (bits : Fin (n + 2) → Bool) :=
  {a : Fin (n + 1) // bitPeak bits = some a}

instance idealWordSelectedPeakSubsingleton {n : ℕ} (bits : Fin (n + 2) → Bool) : Subsingleton (SelectedBitPeak bits) where
  allEq a b := Subtype.ext (Option.some.inj (a.property.symm.trans b.property))

theorem bitPeak_spec {n : ℕ} (bits : Fin (n + 2) → Bool) (a : SelectedBitPeak bits) :
    bits a.val.castSucc = true ∧ bits a.val.succ = false := by
  classical
  have ha := a.property
  unfold bitPeak at ha
  split_ifs at ha with h
  · have heq : Classical.choose h = a.val := Option.some.inj ha
    exact heq ▸ Classical.choose_spec h

abbrev IdealOverlap {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :=
  {p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape) //
    overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = 0}

private theorem idealOverlap_zero_false
    (ts : Fin 0 → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) : False := by
  have hh := p.property.2
  simp [dimensionDeficit] at hh

private theorem idealOverlap_one_false
    (ts : Fin 1 → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) : False := by
  obtain ⟨i, j, hij, _, _⟩ := exists_adjacent_F_R_of_deficit_zero ts d (by omega)
    p.val p.property.1 p.property.2
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem selectedBitPeak_nonempty {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) : Nonempty (SelectedBitPeak bits) := by
  classical
  obtain ⟨i, j, hij, hF, hR⟩ := exists_adjacent_F_R_of_deficit_zero ts d (by omega)
    p.val p.property.1 p.property.2
  let a : Fin (n + 1) := ⟨i.val, by have := j.isLt; omega⟩
  have hi : a.castSucc = i := Fin.ext rfl
  have hj : a.succ = j := Fin.ext (by change i.val + 1 = j.val; omega)
  have hnotF : ¬FirstBlockStep p.val j := fun hh =>
    encoded_first_last_disjoint ts d p.val p.property.1 j ⟨hh, hR⟩
  have hex : ∃ a : Fin (n + 1), bits a.castSucc = true ∧ bits a.succ = false := by
    refine ⟨a, ?_, ?_⟩
    · simp only [hb, hi, firstBlockBits, decide_eq_true_eq]
      exact hF
    · simp only [hb, hj, firstBlockBits, decide_eq_false_iff_not]
      exact hnotF
  refine ⟨⟨Classical.choose hex, ?_⟩⟩
  unfold bitPeak
  rw [dite_eq_left hex]

theorem selectedBitPeak_steps {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    FirstBlockStep p.val a.val.castSucc ∧ LastBlockStep p.val a.val.succ := by
  classical
  obtain ⟨hfirst, hnotfirst⟩ := bitPeak_spec bits a
  have hfirst' : firstBlockBits p.val a.val.castSucc = true :=
    (congrArg (fun word : Fin (n + 2) → Bool => word a.val.castSucc) hb).symm.trans hfirst
  have hnotfirst' : firstBlockBits p.val a.val.succ = false :=
    (congrArg (fun word : Fin (n + 2) → Bool => word a.val.succ) hb).symm.trans hnotfirst
  have hF : FirstBlockStep p.val a.val.castSucc := of_decide_eq_true hfirst'
  have hnotF : ¬FirstBlockStep p.val a.val.succ := of_decide_eq_false hnotfirst'
  have hcount := middleStepCount_le_twice_deficit ts d p.val p.property.1
  rw [p.property.2] at hcount
  have hzero : middleStepCount p.val = 0 := by omega
  have hnotS : ¬MiddleBlockStep p.val a.val.succ := by
    intro hh
    have hp : 0 < (Finset.univ.filter (MiddleBlockStep p.val)).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    change (Finset.univ.filter (MiddleBlockStep p.val)).card = 0 at hzero
    omega
  refine ⟨hF, ?_⟩
  rcases blockStep_trichotomy p.val a.val.succ with hf | hr | hs
  · exact (hnotF hf).elim
  · exact hr
  · exact (hnotS hs).elim

noncomputable def idealPeakAtBits {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    AdjacentPeakPattern ts d a.val :=
  ⟨p.val, p.property.1, selectedBitPeak_steps ts d bits p hb a⟩

noncomputable def deleteIdealAtBits {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    IdealOverlap (fun r : Fin n => ts (adjacentSkip a.val r)) d := by
  let hsteps := selectedBitPeak_steps ts d bits p hb a
  refine ⟨p.val.deleteAdjacentPeak ts d p.property.1 a.val hsteps.1 hsteps.2, ?_, ?_⟩
  · exact overlapMoment_deleteAdjacentPeak_ne_zero hn ts d p.val p.property.1 a.val hsteps.1 hsteps.2
  · rw [dimensionDeficit_deleteAdjacentPeak hn ts d p.val p.property.1 a.val hsteps.1 hsteps.2,
      p.property.2]

theorem deleteIdealAtBits_word {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    (fun r : Fin n => bits (adjacentSkip a.val r)) =
      firstBlockBits (deleteIdealAtBits hn ts d bits p hb a).val := by
  classical
  funext r
  let hsteps := selectedBitPeak_steps ts d bits p hb a
  have heq := deleteAdjacentPeak_first_iff ts d p.val p.property.1 a.val hsteps.1 hsteps.2 r
  have hbit := congrArg
    (fun word : Fin (n + 2) → Bool => word (adjacentSkip a.val r)) hb
  refine hbit.trans ?_
  change decide (FirstBlockStep p.val (adjacentSkip a.val r)) =
    decide (FirstBlockStep
      (p.val.deleteAdjacentPeak ts d p.property.1 a.val hsteps.1 hsteps.2) r)
  exact congrArg (fun P : Prop => decide P) (propext heq.symm)

noncomputable def localIdealIso {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)) :=
  (adjacentPeakEncoding ts d a.val (idealPeakAtBits ts d bits p hb a)).2

private theorem deleteIdealAtBits_iso_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 2) → Bool) (p q : IdealOverlap ts d)
    (hp : bits = firstBlockBits p.val) (hq : bits = firstBlockBits q.val)
    (a : SelectedBitPeak bits)
    (hdelete : deleteIdealAtBits hn ts d bits p hp a = deleteIdealAtBits hn ts d bits q hq a)
    (hiso : localIdealIso ts d bits p hp a = localIdealIso ts d bits q hq a) : p = q := by
  have henc : adjacentPeakEncoding ts d a.val (idealPeakAtBits ts d bits p hp a) =
      adjacentPeakEncoding ts d a.val (idealPeakAtBits ts d bits q hq a) :=
    Prod.ext (congrArg Subtype.val hdelete) hiso
  apply Subtype.ext
  exact congrArg (fun z : AdjacentPeakPattern ts d a.val => z.val)
    (adjacentPeakEncoding_injective hn ts d a.val henc)

/-- Fibers over one initial bits vector contain only actual graph isomorphisms.
The selected index is a subsingleton and contributes no additional choices. -/
noncomputable def IdealWordCode :
    (k : ℕ) → (Fin k → Quantitative.DerivationTree) → (Fin k → Bool) → Type
  | 0, _, _ => Empty
  | 1, _, _ => Empty
  | 2, ts, _ => FinalPeakIso ts
  | n + 3, ts, bits =>
      Σ a : SelectedBitPeak bits,
        FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)) ×
          IdealWordCode (n + 1) (fun r => ts (adjacentSkip a.val r))
            (fun r => bits (adjacentSkip a.val r))
termination_by structural k _ _ => k

private noncomputable def idealTwoPeak
    (ts : Fin 2 → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) :
    FinalPeakPattern ts d := by
  refine ⟨p.val, p.property.1, initialBlock_first (by decide) p.val, ?_⟩
  exact terminalBlock_last (by decide) p.val

/-- Encode an actual ideal overlap in the fiber of its fixed original word. -/
noncomputable def encodeIdealFixed :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) → (d : ℕ) →
      (bits : Fin k → Bool) → (p : IdealOverlap ts d) →
      bits = firstBlockBits p.val → IdealWordCode k ts bits
  | 0, ts, d, _, p, _ => False.elim (idealOverlap_zero_false ts d p)
  | 1, ts, d, _, p, _ => False.elim (idealOverlap_one_false ts d p)
  | 2, ts, d, _, p, _ => finalPeakIso ts d (idealTwoPeak ts d p)
  | n + 3, ts, d, bits, p, hb => by
      let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p hb)
      exact ⟨a, localIdealIso ts d bits p hb a,
        encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
          (fun r => bits (adjacentSkip a.val r))
          (deleteIdealAtBits (by omega) ts d bits p hb a)
          (deleteIdealAtBits_word (by omega) ts d bits p hb a)⟩
termination_by structural k _ _ _ _ _ => k

@[instance_reducible] private noncomputable def idealWordCodeFintype :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) → (bits : Fin k → Bool) →
      Fintype (IdealWordCode k ts bits)
  | 0, _, _ => inferInstanceAs (Fintype Empty)
  | 1, _, _ => inferInstanceAs (Fintype Empty)
  | 2, ts, _ => by
      change Fintype (FinalPeakIso ts)
      infer_instance
  | n + 3, ts, bits => by
      classical
      change Fintype (Σ a : SelectedBitPeak bits,
        FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)) ×
          IdealWordCode (n + 1) (fun r => ts (adjacentSkip a.val r))
            (fun r => bits (adjacentSkip a.val r)))
      letI : ∀ a : SelectedBitPeak bits, Fintype (IdealWordCode (n + 1)
          (fun r => ts (adjacentSkip a.val r)) (fun r => bits (adjacentSkip a.val r))) :=
        fun a => idealWordCodeFintype (n + 1) _ _
      infer_instance
termination_by structural k _ _ => k

noncomputable instance idealWordCodeFiniteType (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (bits : Fin k → Bool) :
    Fintype (IdealWordCode k ts bits) := idealWordCodeFintype k ts bits

/-- Reconstruction in a fixed word fiber never records a new word. -/
theorem encodeIdealFixed_injective (k : ℕ) (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (bits : Fin k → Bool) (p q : IdealOverlap ts d)
    (hp : bits = firstBlockBits p.val) (hq : bits = firstBlockBits q.val)
    (henc : encodeIdealFixed k ts d bits p hp = encodeIdealFixed k ts d bits q hq) : p = q := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact (idealOverlap_zero_false ts d p).elim
    | succ k =>
      cases k with
      | zero => exact (idealOverlap_one_false ts d p).elim
      | succ k =>
        cases k with
        | zero =>
          apply Subtype.ext
          exact congrArg (fun z : FinalPeakPattern ts d => z.val)
            (finalPeakIso_two_injective ts d henc)
        | succ n =>
          let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p hp)
          let P := deleteIdealAtBits (by omega : 0 < n + 1) ts d bits p hp a
          let Q := deleteIdealAtBits (by omega : 0 < n + 1) ts d bits q hq a
          change (⟨a, localIdealIso ts d bits p hp a,
              encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
                (fun r => bits (adjacentSkip a.val r)) P
                (deleteIdealAtBits_word (by omega) ts d bits p hp a)⟩ :
              IdealWordCode (n + 3) ts bits) =
            ⟨a, localIdealIso ts d bits q hq a,
              encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
                (fun r => bits (adjacentSkip a.val r)) Q
                (deleteIdealAtBits_word (by omega) ts d bits q hq a)⟩ at henc
          have hdata := eq_of_heq (Sigma.mk.inj_iff.mp henc).2
          have hchild : P = Q := ih (n + 1) (by omega)
            (fun r => ts (adjacentSkip a.val r)) (fun r => bits (adjacentSkip a.val r)) P Q
            (deleteIdealAtBits_word (by omega) ts d bits p hp a)
            (deleteIdealAtBits_word (by omega) ts d bits q hq a) (congrArg Prod.snd hdata)
          exact deleteIdealAtBits_iso_injective (by omega) ts d bits p q hp hq a
            hchild (congrArg Prod.fst hdata)

theorem encodeIdealFixed_heq_of_word_eq (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (bits words : Fin k → Bool) (hbits : bits = words) (p : IdealOverlap ts d)
    (hp : words = firstBlockBits p.val) :
    HEq (encodeIdealFixed k ts d bits p (hbits.trans hp))
      (encodeIdealFixed k ts d words p hp) := by
  subst words
  rfl

/-- One initial binary word plus actual iso data encodes every ideal overlap. -/
noncomputable def idealWordEncoding {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) :
    Σ bits : Fin k → Bool, IdealWordCode k ts bits :=
  ⟨firstBlockBits p.val, encodeIdealFixed k ts d (firstBlockBits p.val) p rfl⟩

theorem idealWordEncoding_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (idealWordEncoding ts d) := by
  intro p q hpq
  have hbits := (Sigma.mk.inj_iff.mp hpq).1
  have hcode := (Sigma.mk.inj_iff.mp hpq).2
  have htransport := encodeIdealFixed_heq_of_word_eq k ts d
    (firstBlockBits p.val) (firstBlockBits q.val) hbits q rfl
  exact encodeIdealFixed_injective k ts d (firstBlockBits p.val) p q rfl hbits
    (eq_of_heq (hcode.trans htransport.symm))

/-- Actual ideal-overlap multiplicity is the sum of fibers over one word. -/
theorem idealOverlap_card_le_wordCodes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :
    Nat.card (IdealOverlap ts d) ≤ ∑ bits : Fin k → Bool, Nat.card (IdealWordCode k ts bits) := by
  have hh := Nat.card_le_card_of_injective (idealWordEncoding ts d)
    (idealWordEncoding_injective ts d)
  simpa only [Nat.card_sigma] using hh

/-- There are exactly `2^k` original binary classifications; no recursive word
choices occur in the encoding. -/
theorem card_original_words (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by simp

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `word_weight` -/

section

/-!
# Covariance-weighted fibers of the actual one-word encoding

The code carries the actual normalized Hermite variance at each removed pair,
with the trace root factor only at the two-block base. Its weight dominates
every encoded overlap. Summing local isomorphism fibers gives exactly the
existing leading covariance kernel.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def codePairVariance (d m : ℕ) (t : Quantitative.DerivationTree) : ℝ :=
  (2 : ℝ) ^ t.leafCount * ((m : ℝ) / (d : ℝ) ^ 2) ^ t.cost

theorem codePairVariance_nonneg (d m : ℕ) (t : Quantitative.DerivationTree) :
    0 ≤ codePairVariance d m t := by unfold codePairVariance; positivity

/-- The actual local variance bound transfers to deletion in original order. -/
theorem overlapWeight_deleteAdjacentPeak_le {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapWeight d m p ≤ codePairVariance d m (ts a.castSucc) *
      overlapWeight d m (p.deleteAdjacentPeak ts d h a hF hR) := by
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let pr := p.reindex e he
  have hr : overlapMoment d pr ≠ 0 := by rw [overlapMoment_reindex]; exact h
  have hs := peakRotation_final_steps ts d p h a.castSucc a.succ rfl hF hR
  have hsrc : e (finalPeakSource n) = a.castSucc := peakRotation_penultimate a.castSucc
  have hbound := overlapWeight_deleteFinalPeak_le (m := m) hn (fun t => ts (e t)) hd pr hr hs.1 hs.2
  have hdelete := overlapWeight_deleteAdjacentPeak_eq_rotatedFinal hn ts d m p h a hF hR
  change overlapWeight d m (p.deleteAdjacentPeak ts d h a hF hR) =
    overlapWeight d m (pr.deleteFinalPeak (fun t => ts (e t)) d hr hs.1 hs.2) at hdelete
  rw [hsrc, ← hdelete, overlapWeight_reindex] at hbound
  exact hbound

/-- A code records the product of actual pair variance factors, retaining the
single trace-root dimension at its final two-block base. -/
noncomputable def idealWordCodeWeight (d m : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) → (bits : Fin k → Bool) →
      IdealWordCode k ts bits → ℝ
  | 0, _, _, c => Empty.elim c
  | 1, _, _, c => Empty.elim c
  | 2, ts, _, _ => (d : ℝ) * codePairVariance d m (ts 0)
  | n + 3, ts, bits, ⟨a, _, c⟩ =>
      codePairVariance d m (ts a.val.castSucc) *
        idealWordCodeWeight d m (n + 1) (fun r => ts (adjacentSkip a.val r))
          (fun r => bits (adjacentSkip a.val r)) c
termination_by structural k _ _ _ => k

theorem idealWordCodeWeight_nonneg (d m k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (bits : Fin k → Bool)
    (c : IdealWordCode k ts bits) : 0 ≤ idealWordCodeWeight d m k ts bits c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact Empty.elim c
    | succ k =>
      cases k with
      | zero => exact Empty.elim c
      | succ k =>
        cases k with
        | zero => exact mul_nonneg (Nat.cast_nonneg d) (codePairVariance_nonneg d m _)
        | succ n =>
          obtain ⟨a, e, c⟩ := c
          exact mul_nonneg (codePairVariance_nonneg d m _)
            (ih (n + 1) (by omega) _ _ c)

/-- The recursively encoded covariance weight bounds the original actual
Gaussian overlap, without charging any new F/R word at a recursive step. -/
theorem overlapWeight_le_fixedCode {d m : ℕ} (hd : 0 < d) (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (bits : Fin k → Bool)
    (p : IdealOverlap ts d) (hb : bits = firstBlockBits p.val) :
    overlapWeight d m p.val ≤
      idealWordCodeWeight d m k ts bits (encodeIdealFixed k ts d bits p hb) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact Empty.elim (encodeIdealFixed 0 ts d bits p hb)
    | succ k =>
      cases k with
      | zero => exact Empty.elim (encodeIdealFixed 1 ts d bits p hb)
      | succ k =>
        cases k with
        | zero => exact overlapWeight_two_le ts hd p.val p.property.1
        | succ n =>
          let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p hb)
          let P := deleteIdealAtBits (by omega : 0 < n + 1) ts d bits p hb a
          let hs := selectedBitPeak_steps ts d bits p hb a
          change overlapWeight d m p.val ≤ codePairVariance d m (ts a.val.castSucc) *
            idealWordCodeWeight d m (n + 1) (fun r => ts (adjacentSkip a.val r))
              (fun r => bits (adjacentSkip a.val r))
              (encodeIdealFixed (n + 1) _ d _ P (deleteIdealAtBits_word (by omega) ts d bits p hb a))
          have hlocal := overlapWeight_deleteAdjacentPeak_le (m := m) (by omega) ts hd p.val
            p.property.1 a.val hs.1 hs.2
          have htail := ih (n + 1) (by omega) (fun r => ts (adjacentSkip a.val r))
            (fun r => bits (adjacentSkip a.val r)) P
            (deleteIdealAtBits_word (by omega) ts d bits p hb a)
          exact hlocal.trans (mul_le_mul_of_nonneg_left htail (codePairVariance_nonneg d m _))

/-- The complete actual ideal overlap sum is dominated by the weighted fibers
of the single-word encoding. -/
theorem sum_idealOverlap_weight_le_codes {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) :
    (∑ p : IdealOverlap ts d, overlapWeight d m p.val) ≤
      ∑ bits : Fin k → Bool, ∑ c : IdealWordCode k ts bits,
        idealWordCodeWeight d m k ts bits c := by
  classical
  let G (c : Σ bits : Fin k → Bool, IdealWordCode k ts bits) :=
    idealWordCodeWeight d m k ts c.1 c.2
  calc
    _ ≤ ∑ p : IdealOverlap ts d, G (idealWordEncoding ts d p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_fixedCode hd k ts _ p rfl)
    _ = ∑ c ∈ Finset.univ.image (idealWordEncoding ts d), G c :=
      (Finset.sum_image (fun a _ b _ hab => idealWordEncoding_injective ts d hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => idealWordCodeWeight_nonneg d m k ts c.1 c.2)
    _ = _ := Fintype.sum_sigma _

/-- Exact base fiber weight: the local isomorphism sum is precisely covariance. -/
theorem sum_idealWordCodeWeight_two
    (ts : Fin 2 → Quantitative.DerivationTree) (bits : Fin 2 → Bool) (d m : ℕ)
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    (∑ c : IdealWordCode 2 ts bits, idealWordCodeWeight d m 2 ts bits c) =
      (d : ℝ) * Cactus.leadingCovariance γ (ts 0) (ts 1) := by
  classical
  change (∑ _c : FinalPeakIso ts, (d : ℝ) * codePairVariance d m (ts 0)) = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard := finalPeakIso_card ts
  change Nat.card (FinalPeakIso ts) =
    Fintype.card ((Cactus.encode (ts 0)).toShape.Iso (Cactus.encode (ts 1)).toShape) at hcard
  rw [Nat.card_eq_fintype_card] at hcard
  rw [hcard]
  unfold codePairVariance Cactus.leadingCovariance
  rw [hγ]
  ring

/-- Exact recursive fiber weight, before summing the actual iso count. -/
theorem sum_idealWordCodeWeight_step_raw (n d m : ℕ)
    (ts : Fin (n + 3) → Quantitative.DerivationTree) (bits : Fin (n + 3) → Bool) :
    (∑ c : IdealWordCode (n + 3) ts bits, idealWordCodeWeight d m (n + 3) ts bits c) =
      ∑ a : SelectedBitPeak bits,
        (Nat.card (FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t))) : ℝ) *
          codePairVariance d m (ts a.val.castSucc) *
          ∑ c : IdealWordCode (n + 1) (fun r => ts (adjacentSkip a.val r))
              (fun r => bits (adjacentSkip a.val r)),
            idealWordCodeWeight d m (n + 1) _ _ c := by
  classical
  change (∑ c : Σ a : SelectedBitPeak bits,
      FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)) ×
        IdealWordCode (n + 1) (fun r => ts (adjacentSkip a.val r))
          (fun r => bits (adjacentSkip a.val r)),
      codePairVariance d m (ts c.1.val.castSucc) *
        idealWordCodeWeight d m (n + 1) _ _ c.2.2) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  ring

/-- Under actual aspect calibration, every selected pair is paid by the exact
leading covariance kernel. The selected-index type is a subsingleton. -/
theorem sum_idealWordCodeWeight_step (n d m : ℕ)
    (ts : Fin (n + 3) → Quantitative.DerivationTree) (bits : Fin (n + 3) → Bool)
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    (∑ c : IdealWordCode (n + 3) ts bits, idealWordCodeWeight d m (n + 3) ts bits c) =
      ∑ a : SelectedBitPeak bits,
        Cactus.leadingCovariance γ (ts a.val.castSucc) (ts a.val.succ) *
          ∑ c : IdealWordCode (n + 1) (fun r => ts (adjacentSkip a.val r))
              (fun r => bits (adjacentSkip a.val r)),
            idealWordCodeWeight d m (n + 1) _ _ c := by
  rw [sum_idealWordCodeWeight_step_raw]
  apply Finset.sum_congr rfl
  intro a _
  have hsrc : peakRotation a.val.castSucc (finalPeakSource (n + 1)) = a.val.castSucc :=
    peakRotation_penultimate a.val.castSucc
  have htgt : peakRotation a.val.castSucc (finalPeakTarget (n + 1)) = a.val.succ := by
    have hn : nextIndex a.val.castSucc = a.val.succ := by
      apply Fin.ext
      change (a.val + 1) % (n + 3) = a.val + 1
      exact Nat.mod_eq_of_lt (by have := a.val.isLt; omega)
    exact (peakRotation_last a.val.castSucc).trans hn
  have hcard := finalPeakIso_card (fun t => ts (peakRotation a.val.castSucc t))
  rw [hsrc, htgt] at hcard
  rw [hcard]
  unfold codePairVariance Cactus.leadingCovariance
  rw [hγ]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
