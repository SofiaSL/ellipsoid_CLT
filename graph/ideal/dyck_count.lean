import graph.coefficient_contraction
import graph.ideal.word_weight
import graph.variance.classes
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.OfFn

/-!
# Dyck count

This module collects the following parts, each in its own section:

- `coefficient_sum`: The complete ideal leading contribution
- `dyck_word`: Actual zero-deficit words are Dyck words
- `dyck_deletion`: Removing a selected balanced peak preserves Dyck validity
- `dyck_count`: Every valid nonempty word has a selected peak, and exact Catalan counting
-/

/-! ## `coefficient_sum` -/

section

/-!
# The complete ideal leading contribution

For each fixed original F/R word, the selected positions depend only on that
word. Exact coefficient contraction pays each pair by leading variance. There
are only `2^k` original words, giving the sharp leading moment scale.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

noncomputable def familyLeadingVariance {T : Type*} [Fintype T]
    (γ : ℝ) (tree : T → DerivationTree) (c : T → ℝ) : ℝ :=
  ∑ u : T, ∑ v : T, c u * c v * Cactus.leadingCovariance γ (tree u) (tree v)

noncomputable def weightedCodeMass {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    (k : ℕ) (bits : Fin k → Bool) : ℝ :=
  ∑ ts : Fin k → T, (∏ i, c (ts i)) *
    ∑ z : IdealWordCode k (fun i => tree (ts i)) bits,
      idealWordCodeWeight d m k _ bits z

/-- The complete two-block code mass contracts to variance. -/
theorem weightedCodeMass_two {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ) (bits : Fin 2 → Bool)
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    weightedCodeMass d m tree c 2 bits = (d : ℝ) * familyLeadingVariance γ tree c := by
  classical
  unfold weightedCodeMass
  simp_rw [sum_idealWordCodeWeight_two _ _ _ _ hγ]
  have hcontract := sum_coefficient_adjacent_contraction (0 : Fin 1) c
    (fun u v => Cactus.leadingCovariance γ (tree u) (tree v))
    (fun _ : Fin 0 → T => (1 : ℝ))
  have hfin0 : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := Fin.ext rfl
  have hfin1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := Fin.ext rfl
  have hsum : (∑ ts : Fin 2 → T,
      (∏ i, c (ts i)) * Cactus.leadingCovariance γ (tree (ts 0)) (tree (ts 1))) =
      familyLeadingVariance γ tree c := by
    simpa only [hfin0, hfin1, Finset.univ_eq_empty, Finset.prod_empty,
      Fintype.sum_unique, mul_one, familyLeadingVariance] using hcontract
  calc
    _ = (d : ℝ) * ∑ ts : Fin 2 → T,
        (∏ i, c (ts i)) * Cactus.leadingCovariance γ (tree (ts 0)) (tree (ts 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ts _
      ring
    _ = _ := congrArg ((d : ℝ) * ·) hsum

/-- The selected pair is fixed before tree words are summed, so its covariance
contracts exactly to one leading variance factor. -/
theorem weightedCodeMass_step {T : Type*} [Fintype T]
    (n d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    (bits : Fin (n + 3) → Bool) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    weightedCodeMass d m tree c (n + 3) bits =
      ∑ a : SelectedBitPeak bits,
        familyLeadingVariance γ tree c *
          weightedCodeMass d m tree c (n + 1) (fun r => bits (adjacentSkip a.val r)) := by
  classical
  unfold weightedCodeMass
  simp_rw [sum_idealWordCodeWeight_step _ _ _ _ _ hγ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hh := sum_coefficient_adjacent_contraction a.val c
    (fun u v => Cactus.leadingCovariance γ (tree u) (tree v))
    (fun ts : Fin (n + 1) → T =>
      ∑ z : IdealWordCode (n + 1) (fun i => tree (ts i))
          (fun r => bits (adjacentSkip a.val r)),
        idealWordCodeWeight d m (n + 1) _ _ z)
  simpa only [mul_assoc, familyLeadingVariance, Finset.mul_sum] using hh

/-- One fixed original word costs at most one variance factor per pair. The
selected-index subtype is subsingleton, so no new word-count factor appears. -/
theorem weightedCodeMass_le {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hV : 0 ≤ familyLeadingVariance γ tree c) (k : ℕ) (bits : Fin k → Bool) :
    weightedCodeMass d m tree c k bits ≤
      (d : ℝ) * (familyLeadingVariance γ tree c) ^ (k / 2) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hmass : weightedCodeMass d m tree c 0 bits = 0 := by
        unfold weightedCodeMass
        apply Finset.sum_eq_zero
        intro ts _
        let : IsEmpty (IdealWordCode 0 (fun i => tree (ts i)) bits) := ⟨fun z => Empty.elim z⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      rw [hmass]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hV _)
    | succ k =>
      cases k with
      | zero =>
        have hmass : weightedCodeMass d m tree c 1 bits = 0 := by
          unfold weightedCodeMass
          apply Finset.sum_eq_zero
          intro ts _
          let : IsEmpty (IdealWordCode 1 (fun i => tree (ts i)) bits) := ⟨fun z => Empty.elim z⟩
          simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        rw [hmass]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hV _)
      | succ k =>
        cases k with
        | zero => rw [weightedCodeMass_two d m tree c bits hγ]; simp
        | succ n =>
          rw [weightedCodeMass_step n d m tree c bits hγ]
          have hterm (a : SelectedBitPeak bits) :
              familyLeadingVariance γ tree c *
                  weightedCodeMass d m tree c (n + 1) (fun r => bits (adjacentSkip a.val r)) ≤
                (d : ℝ) * (familyLeadingVariance γ tree c) ^ ((n + 3) / 2) := by
            have htail := ih (n + 1) (by omega) (fun r => bits (adjacentSkip a.val r))
            have hp : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
            calc
              _ ≤ familyLeadingVariance γ tree c *
                  ((d : ℝ) * (familyLeadingVariance γ tree c) ^ ((n + 1) / 2)) :=
                mul_le_mul_of_nonneg_left htail hV
              _ = _ := by rw [hp, pow_succ]; ring
          by_cases hex : Nonempty (SelectedBitPeak bits)
          · let : Unique (SelectedBitPeak bits) := uniqueOfSubsingleton (Classical.choice hex)
            simpa only [Fintype.sum_unique] using hterm (default : SelectedBitPeak bits)
          · let : IsEmpty (SelectedBitPeak bits) := not_nonempty_iff.mp hex
            simp only [Finset.univ_eq_empty, Finset.sum_empty]
            exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hV _)

/-- Specializing the generic pair contraction to supported trees gives exactly
the existing signed leading variance, including all class multiplicities. -/
theorem familyLeadingVariance_support (γ : ℝ) (f : DerivationTree →₀ ℝ) :
    familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) =
      leadingVariance γ f := by
  classical
  unfold familyLeadingVariance leadingVariance
  calc
    _ = ∑ t : f.support, ∑ u ∈ f.support,
        f t.val * f u * Cactus.leadingCovariance γ t.val u := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_coe_sort f.support
        (fun u => f t.val * f u * Cactus.leadingCovariance γ t.val u)
    _ = _ := Finset.sum_coe_sort f.support
      (fun t => ∑ u ∈ f.support, f t * f u * Cactus.leadingCovariance γ t u)

noncomputable def idealTraceContribution (d m : ℕ) (f : DerivationTree →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
    ∑ p : IdealOverlap (fun i => (ts i).val) d, overlapWeight d m p.val

/-- The complete actual ideal contribution, with all coefficients and labeled
overlap multiplicities included, is on the `2^k` leading-variance scale. -/
theorem idealTraceContribution_le {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (k : ℕ) :
    idealTraceContribution d m f k ≤
      (2 : ℝ) ^ k * (d : ℝ) * (leadingVariance γ f) ^ (k / 2) := by
  classical
  have hratio : 0 ≤ (m : ℝ) / (d : ℝ) ^ 2 := by positivity
  have hγpos : 0 ≤ γ := by rw [hγ] at hratio; linarith
  have hV : 0 ≤ familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) := by
    rw [familyLeadingVariance_support]
    exact leadingVariance_nonneg hγpos f
  calc
    _ ≤ ∑ ts : Fin k → f.support, (∏ i, f (ts i).val) *
        ∑ bits : Fin k → Bool, ∑ z : IdealWordCode k (fun i => (ts i).val) bits,
          idealWordCodeWeight d m k _ bits z := by
      apply Finset.sum_le_sum
      intro ts _
      exact mul_le_mul_of_nonneg_left (sum_idealOverlap_weight_le_codes hd (fun i => (ts i).val))
        (Finset.prod_nonneg (fun i _ => hf _))
    _ = ∑ bits : Fin k → Bool,
        weightedCodeMass d m (fun t : f.support => t.val) (fun t => f t.val) k bits := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [weightedCodeMass, Finset.mul_sum]
    _ ≤ ∑ _bits : Fin k → Bool, (d : ℝ) * (leadingVariance γ f) ^ (k / 2) := by
      apply Finset.sum_le_sum
      intro bits _
      simpa only [familyLeadingVariance_support] using
        weightedCodeMass_le d m (fun t : f.support => t.val) (fun t => f t.val) hγ hV k bits
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_original_words, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The even ideal leading contribution has the exact sharp high-moment scale
used by the original graph estimates. -/
theorem idealTraceContribution_even_le {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (q : ℕ) :
    idealTraceContribution d m f (2 * q) ≤
      (d : ℝ) * (2 * Real.sqrt (leadingVariance γ f)) ^ (2 * q) := by
  have hratio : 0 ≤ (m : ℝ) / (d : ℝ) ^ 2 := by positivity
  have hγpos : 0 ≤ γ := by rw [hγ] at hratio; linarith
  have hV := leadingVariance_nonneg hγpos f
  have hh := idealTraceContribution_le hd f hf hγ (2 * q)
  apply hh.trans_eq
  rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), mul_pow,
    pow_mul (Real.sqrt (leadingVariance γ f)) 2 q, Real.sq_sqrt hV]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `dyck_word` -/

section

/-!
# Actual zero-deficit words are Dyck words

Deleting an actual adjacent F/R pair preserves the original order and the F/R
status of every retained block. Reinserting U,D anywhere in a Dyck word
preserves its balanced-prefix property. Consequently the one original word in
an actual ideal encoding ranges over at most Catalan many words.
-/

open scoped BigOperators Classical
open DyckStep

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Insert one balanced peak at an arbitrary position in a Dyck word. -/
def insertDyckPeak (w : DyckWord) (a : ℕ) : DyckWord := by
  let A := w.toList.take a
  let B := w.toList.drop a
  have hjoin : A ++ B = w.toList := List.take_append_drop a w.toList
  refine ⟨A ++ U :: D :: B, ?_, ?_⟩
  · have hq := w.count_U_eq_count_D
    rw [← hjoin, List.count_append, List.count_append] at hq
    simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : D ≠ U),
      List.count_cons_of_ne (by decide : U ≠ D)]
    omega
  · intro i
    by_cases hi : i ≤ A.length
    · have hq := w.count_D_le_count_U i
      rw [← hjoin, List.take_append_of_le_length hi] at hq
      rwa [List.take_append_of_le_length hi]
    · by_cases he : i = A.length + 1
      · subst i
        have hq := w.count_D_le_count_U A.length
        rw [← hjoin, List.take_left] at hq
        rw [List.take_append, List.take_of_length_le (Nat.le_succ _),
          show A.length + 1 - A.length = 1 by omega]
        simp only [List.take_succ_cons, List.take_zero, List.count_append,
          List.count_cons_self, List.count_nil,
          
          List.count_cons_of_ne (by decide : U ≠ D)]
        omega
      · have hge : A.length + 2 ≤ i := by omega
        have hq := w.count_D_le_count_U (i - 2)
        rw [← hjoin, List.take_append,
          List.take_of_length_le (by omega : A.length ≤ i - 2),
          show i - 2 - A.length = i - A.length - 2 by omega] at hq
        rw [List.take_append, List.take_of_length_le (by omega : A.length ≤ i),
          show i - A.length = (i - A.length - 2) + 2 by omega]
        simp only [List.take_succ_cons, List.count_append, List.count_cons_self,
          List.count_cons_of_ne (by decide : D ≠ U),
          List.count_cons_of_ne (by decide : U ≠ D)] at hq ⊢
        omega

/-- The finite-list form of deletion in the original order. -/
theorem ofFn_adjacent_insert {n : ℕ} {α : Type*}
    (f : Fin (n + 2) → α) (a : Fin (n + 1)) :
    List.ofFn f =
      (List.ofFn (fun r => f (adjacentSkip a r))).take a.val ++
        f a.castSucc :: f a.succ ::
          (List.ofFn (fun r => f (adjacentSkip a r))).drop a.val := by
  let short := List.ofFn (fun r => f (adjacentSkip a r))
  have ha : a.val ≤ n := by have := a.isLt; omega
  have hlen : short.length = n := by simp only [short, List.length_ofFn]
  have htake : (short.take a.val).length = a.val := by
    rw [List.length_take, hlen, Nat.min_eq_left ha]
  change List.ofFn f = short.take a.val ++ f a.castSucc :: f a.succ :: short.drop a.val
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_drop,
      htake, hlen]
    omega
  · intro i hi _
    have hib : i < n + 2 := by simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    by_cases hia : i < a.val
    · rw [List.getElem_append_left (by rw [htake]; exact hia), List.getElem_take]
      simp only [short, List.getElem_ofFn]
      apply congrArg f
      apply Fin.ext
      simp only [adjacentSkip, Fin.val_mk, ite_eq_left hia]
    · rw [List.getElem_append_right (by rw [htake]; omega)]
      simp only [htake]
      by_cases his : i = a.val
      · subst i
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact congrArg f (Fin.ext rfl)
      · by_cases hit : i = a.val + 1
        · subst i
          simp only [show a.val + 1 - a.val = 1 by omega]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact congrArg f (Fin.ext rfl)
        · let tail := f a.castSucc :: f a.succ :: short.drop a.val
          have hold : i - a.val < tail.length := by
            simp only [tail, List.length_cons, List.length_drop, hlen]
            omega
          have hnew : (i - a.val - 2) + 2 < tail.length := by
            simp only [tail, List.length_cons, List.length_drop, hlen]
            omega
          have hindex : (⟨i - a.val, hold⟩ : Fin tail.length) =
              ⟨(i - a.val - 2) + 2, hnew⟩ := Fin.ext (by
                change i - a.val = (i - a.val - 2) + 2
                omega)
          have hget := congrArg tail.get hindex
          change tail[i - a.val]'hold = tail[(i - a.val - 2) + 2]'hnew at hget
          rw [hget]
          simp only [tail, List.getElem_cons_succ, List.getElem_drop, short, List.getElem_ofFn]
          apply congrArg f
          apply Fin.ext
          change i = if a.val + (i - a.val - 2) < a.val then
            a.val + (i - a.val - 2) else a.val + (i - a.val - 2) + 2
          split_ifs <;> omega

def bitDyckStep (b : Bool) : DyckStep := if b then U else D

theorem bitDyckStep_injective : Function.Injective bitDyckStep := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitDyckStep]

def bitDyckList {k : ℕ} (bits : Fin k → Bool) : List DyckStep :=
  List.ofFn (fun i => bitDyckStep (bits i))

/-- Actual ideal words satisfy the full balanced-prefix condition, rather than
merely having equal numbers of F and R blocks. -/
theorem firstBlockBits_isDyck (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) :
    ∃ w : DyckWord, w.toList = bitDyckList (firstBlockBits p.val) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact Empty.elim (encodeIdealFixed 0 ts d (firstBlockBits p.val) p rfl)
    | succ k =>
      cases k with
      | zero => exact Empty.elim (encodeIdealFixed 1 ts d (firstBlockBits p.val) p rfl)
      | succ k =>
        cases k with
        | zero =>
          let bits := firstBlockBits p.val
          let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p rfl)
          have ha := bitPeak_spec bits a
          have ha0 : a.val = (0 : Fin 1) := by
            apply Fin.ext
            have hh := a.val.isLt
            change a.val.val = 0
            omega
          have hb0 : bits 0 = true := by simpa [ha0] using ha.1
          have hb1 : bits 1 = false := by simpa [ha0] using ha.2
          refine ⟨insertDyckPeak 0 0, ?_⟩
          change [U, D] = bitDyckList bits
          simp [bitDyckList, List.ofFn_succ, bitDyckStep, hb0, hb1]
        | succ n =>
          let bits := firstBlockBits p.val
          let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p rfl)
          let q := deleteIdealAtBits (by omega : 0 < n + 1) ts d bits p rfl a
          obtain ⟨w, hw⟩ := ih (n + 1) (by omega) (fun r => ts (adjacentSkip a.val r)) q
          have hword := deleteIdealAtBits_word (by omega : 0 < n + 1) ts d bits p rfl a
          have hshort : bitDyckList (fun r => bits (adjacentSkip a.val r)) = w.toList := by
            rw [hword]
            exact hw.symm
          have ha := bitPeak_spec bits a
          have hsplit := ofFn_adjacent_insert (fun i => bitDyckStep (bits i)) a.val
          change bitDyckList bits =
            (bitDyckList (fun r => bits (adjacentSkip a.val r))).take a.val.val ++
              bitDyckStep (bits a.val.castSucc) :: bitDyckStep (bits a.val.succ) ::
                (bitDyckList (fun r => bits (adjacentSkip a.val r))).drop a.val.val at hsplit
          rw [hshort, ha.1, ha.2] at hsplit
          refine ⟨insertDyckPeak w a.val.val, ?_⟩
          simpa [insertDyckPeak, bitDyckStep] using hsplit.symm

abbrev DyckBits (k : ℕ) :=
  {bits : Fin k → Bool // ∃ w : DyckWord, w.toList = bitDyckList bits}

noncomputable instance idealDyckBitsFintype (k : ℕ) : Fintype (DyckBits k) := Fintype.ofFinite _

noncomputable def dyckBitsWord {k : ℕ} (bits : DyckBits k) : DyckWord :=
  Classical.choose bits.property

theorem dyckBitsWord_toList {k : ℕ} (bits : DyckBits k) :
    (dyckBitsWord bits).toList = bitDyckList bits.val := Classical.choose_spec bits.property

theorem dyckBitsWord_injective {k : ℕ} : Function.Injective (dyckBitsWord (k := k)) := by
  intro a b hab
  have hl : bitDyckList a.val = bitDyckList b.val :=
    (dyckBitsWord_toList a).symm.trans ((congrArg DyckWord.toList hab).trans (dyckBitsWord_toList b))
  apply Subtype.ext
  funext i
  exact bitDyckStep_injective (congrFun (List.ofFn_injective hl) i)

noncomputable def dyckBitsSemilengthWord (q : ℕ) (bits : DyckBits (2 * q)) :
    {w : DyckWord // w.semilength = q} := by
  refine ⟨dyckBitsWord bits, ?_⟩
  have hlen := congrArg List.length (dyckBitsWord_toList bits)
  simp only [bitDyckList, List.length_ofFn] at hlen
  have htwo := (dyckBitsWord bits).two_mul_semilength_eq_length
  omega

theorem dyckBits_card_le_catalan (q : ℕ) : Nat.card (DyckBits (2 * q)) ≤ catalan q := by
  have hinj : Function.Injective (dyckBitsSemilengthWord q) := by
    intro a b hab
    exact dyckBitsWord_injective (congrArg Subtype.val hab)
  have hc := Nat.card_le_card_of_injective (dyckBitsSemilengthWord q) hinj
  simpa only [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan] using hc

/-- The actual code uses one Dyck word and no additional word at recursive
stages. Its code fibers remain the checked covariance-weighted fibers. -/
noncomputable def idealDyckEncoding {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (p : IdealOverlap ts d) :
    Σ bits : DyckBits k, IdealWordCode k ts bits.val :=
  ⟨⟨firstBlockBits p.val, firstBlockBits_isDyck k ts d p⟩,
    encodeIdealFixed k ts d (firstBlockBits p.val) p rfl⟩

theorem idealDyckEncoding_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (idealDyckEncoding ts d) := by
  intro p q hpq
  apply idealWordEncoding_injective ts d
  exact congrArg (fun z : Σ bits : DyckBits k, IdealWordCode k ts bits.val =>
    (⟨z.1.val, z.2⟩ : Σ bits : Fin k → Bool, IdealWordCode k ts bits)) hpq

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `dyck_deletion` -/

section

/-! # Removing a selected balanced peak preserves Dyck validity -/

open DyckStep

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Delete a displayed U,D peak from a Dyck word. -/
def eraseDisplayedDyckPeak (A B : List DyckStep) (w : DyckWord)
    (hword : w.toList = A ++ U :: D :: B) : DyckWord := by
  refine ⟨A ++ B, ?_, ?_⟩
  · have hq := w.count_U_eq_count_D
    rw [hword] at hq
    simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : D ≠ U),
      List.count_cons_of_ne (by decide : U ≠ D)] at hq ⊢
    omega
  · intro i
    by_cases hi : i ≤ A.length
    · have hq := w.count_D_le_count_U i
      rw [hword, List.take_append_of_le_length hi] at hq
      rwa [List.take_append_of_le_length hi]
    · have hq := w.count_D_le_count_U (i + 2)
      rw [hword, List.take_append,
        List.take_of_length_le (by omega : A.length ≤ i + 2),
        show i + 2 - A.length = (i - A.length) + 2 by omega] at hq
      rw [List.take_append, List.take_of_length_le (by omega : A.length ≤ i)]
      simp only [List.take_succ_cons, List.count_append, List.count_cons_self,
        List.count_cons_of_ne (by decide : D ≠ U),
        List.count_cons_of_ne (by decide : U ≠ D)] at hq ⊢
      omega

/-- The recursive child word selected solely by the original bits is again
valid. This is independent of the existence of an actual overlap. -/
theorem dyckBits_delete_selected {n : ℕ} (bits : DyckBits (n + 2))
    (a : SelectedBitPeak bits.val) :
    ∃ w : DyckWord, w.toList = bitDyckList (fun r => bits.val (adjacentSkip a.val r)) := by
  let w := dyckBitsWord bits
  let short := bitDyckList (fun r => bits.val (adjacentSkip a.val r))
  have ha := bitPeak_spec bits.val a
  have hsplit := ofFn_adjacent_insert (fun i => bitDyckStep (bits.val i)) a.val
  change bitDyckList bits.val = short.take a.val.val ++
    bitDyckStep (bits.val a.val.castSucc) :: bitDyckStep (bits.val a.val.succ) ::
      short.drop a.val.val at hsplit
  rw [ha.1, ha.2] at hsplit
  have hword : w.toList = short.take a.val.val ++ U :: D :: short.drop a.val.val := by
    exact (dyckBitsWord_toList bits).trans (by simpa [bitDyckStep] using hsplit)
  refine ⟨eraseDisplayedDyckPeak (short.take a.val.val) (short.drop a.val.val) w hword, ?_⟩
  exact List.take_append_drop a.val.val short

/-- A valid two-letter word is exactly U,D. -/
theorem dyckBits_two_values (bits : DyckBits 2) : bits.val 0 = true ∧ bits.val 1 = false := by
  let w := dyckBitsWord bits
  have hword : w.toList = [bitDyckStep (bits.val 0), bitDyckStep (bits.val 1)] := by
    rw [dyckBitsWord_toList]
    simp [bitDyckList, List.ofFn_succ]
  have hbal := w.count_U_eq_count_D
  have hpre := w.count_D_le_count_U 1
  rw [hword] at hbal hpre
  cases h0 : bits.val 0 <;> cases h1 : bits.val 1 <;>
    simp [bitDyckStep, h0, h1] at hbal hpre ⊢

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `dyck_count` -/

section

/-! # Every valid nonempty word has a selected peak, and exact Catalan counting -/

open scoped Classical
open DyckStep

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- A valid nonempty original word has an adjacent U,D transition. -/
theorem selectedBitPeak_nonempty_of_dyck {n : ℕ} (bits : DyckBits (n + 2)) :
    Nonempty (SelectedBitPeak bits.val) := by
  classical
  have hfirst : bits.val 0 = true := by
    have hpre := (dyckBitsWord bits).count_D_le_count_U 1
    rw [dyckBitsWord_toList] at hpre
    cases h0 : bits.val 0
    · simp [bitDyckList, List.ofFn_succ, bitDyckStep, h0] at hpre
    · rfl
  have hfalse : ∃ i : Fin (n + 2), bits.val i = false := by
    by_contra hn
    have hall (i : Fin (n + 2)) : bits.val i = true := by
      cases hi : bits.val i
      · exact (hn ⟨i, hi⟩).elim
      · rfl
    have hbal := (dyckBitsWord bits).count_U_eq_count_D
    rw [dyckBitsWord_toList] at hbal
    simp [bitDyckList, hall, bitDyckStep, List.count_replicate] at hbal
  let T := Finset.univ.filter (fun i : Fin (n + 2) => bits.val i = false)
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hfalse
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := T.min' hT
  have hj : bits.val j = false := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  have hjpos : 0 < j.val := by
    by_contra hn
    have hz : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hn)
    rw [hz, hfirst] at hj
    contradiction
  let a : Fin (n + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hsucc : a.succ = j := Fin.ext (by dsimp [a]; omega)
  have hprev : bits.val a.castSucc = true := by
    cases hv : bits.val a.castSucc
    · have haT : a.castSucc ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hmin := Finset.min'_le T a.castSucc haT
      change j.val ≤ j.val - 1 at hmin
      omega
    · rfl
  have hex : ∃ a : Fin (n + 1), bits.val a.castSucc = true ∧ bits.val a.succ = false :=
    ⟨a, hprev, by rw [hsucc]; exact hj⟩
  refine ⟨⟨Classical.choose hex, ?_⟩⟩
  unfold bitPeak
  rw [dite_eq_left hex]

def dyckStepBit : DyckStep → Bool
  | U => true
  | D => false

theorem bitDyckStep_dyckStepBit (s : DyckStep) : bitDyckStep (dyckStepBit s) = s := by
  cases s <;> simp [dyckStepBit, bitDyckStep]

/-- Every Dyck word of semilength q is represented by one binary word of
length 2q. This provides exact counting, independently of graph insertion. -/
theorem dyckBitsSemilengthWord_surjective (q : ℕ) :
    Function.Surjective (dyckBitsSemilengthWord q) := by
  intro w
  have hlen : w.val.toList.length = 2 * q := by
    rw [← w.val.two_mul_semilength_eq_length, w.property]
  let bits : Fin (2 * q) → Bool := fun i =>
    dyckStepBit (w.val.toList[i.val]'(by rw [hlen]; exact i.isLt))
  have hlist : bitDyckList bits = w.val.toList := by
    apply List.ext_getElem
    · simpa only [bitDyckList, List.length_ofFn] using hlen.symm
    · intro i _ hi
      simp only [bitDyckList, List.getElem_ofFn]
      change bitDyckStep (dyckStepBit (w.val.toList[i]'hi)) = w.val.toList[i]'hi
      exact bitDyckStep_dyckStepBit _
  let b : DyckBits (2 * q) := ⟨bits, ⟨w.val, hlist.symm⟩⟩
  refine ⟨b, ?_⟩
  apply Subtype.ext
  apply DyckWord.ext
  exact (dyckBitsWord_toList b).trans hlist

theorem dyckBits_card_eq_catalan (q : ℕ) : Nat.card (DyckBits (2 * q)) = catalan q := by
  have hinj : Function.Injective (dyckBitsSemilengthWord q) := by
    intro a b hab
    exact dyckBitsWord_injective (congrArg Subtype.val hab)
  have hc := Nat.card_congr (Equiv.ofBijective (dyckBitsSemilengthWord q)
    ⟨hinj, dyckBitsSemilengthWord_surjective q⟩)
  simpa only [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan] using hc

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
