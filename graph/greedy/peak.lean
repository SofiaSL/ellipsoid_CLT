import graph.greedy.peak_word_code
import graph.ideal.word_weight

/-!
# Peak

This module collects the following parts, each in its own section:

- `peak_word_weight`: Covariance-weighted actual greedy peak reinsertion
- `peak_word_fiber`: Sparse original-word fibers for actual greedy reinsertion
- `peak_word_deficit`: Deficit-preserving fibers of actual greedy reinsertion
- `peak_deficit_covariance`: Exact covariance contraction inside one actual deficit fiber
-/

/-! ## `peak_word_weight` -/

section

/-!
# Covariance-weighted actual greedy peak reinsertion

Every removed pair contributes its true normalized Hermite pair variance.
The remaining actual pattern contributes its literal overlap weight. The
local isomorphism sum is exactly leadingCovariance, with one fixed word
throughout the recursion and no per-removal peak-choice factor.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def greedyPeakWordWeight (d m : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
      (word : Fin k → Bool × Bool) → GreedyPeakWordCode d k ts word → ℝ
  | 0,_,_,c => overlapWeight d m c.val
  | 1,_,_,c => overlapWeight d m c.val
  | 2,_,_,c => overlapWeight d m c.val
  | n+3,ts,word,c =>
    match ha : greedyFRPeak word with
    | none => overlapWeight d m
        (show GreedyTerminalPattern ts d word from cast (by rw [GreedyPeakWordCode,ha]) c).val
    | some a => codePairVariance d m (ts a.castSucc) *
        greedyPeakWordWeight d m (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r))
          (show FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
            GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)) from cast (by rw [GreedyPeakWordCode,ha]) c).2
termination_by structural k _ _ _ => k

theorem greedyPeakWordWeight_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none)
    (c : GreedyPeakWordCode d (n+3) ts word) (p : GreedyTerminalPattern ts d word)
    (hc : HEq c p) : greedyPeakWordWeight d m (n+3) ts word c = overlapWeight d m p.val := by
  rw [greedyPeakWordWeight]
  split
  · rename_i hnone
    have he : (cast (by rw [GreedyPeakWordCode,hnone]) c : GreedyTerminalPattern ts d word) = p :=
      eq_of_heq ((cast_heq _ _).trans hc)
    rw [he]
  · rename_i a hsome
    rw [ha] at hsome
    cases hsome

theorem greedyPeakWordWeight_some {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (c : GreedyPeakWordCode d (n+3) ts word)
    (e : FinalPeakIso (fun i => ts (peakRotation a.castSucc i)))
    (t : GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
      (fun r => word (adjacentSkip a r)))
    (hc : HEq c (e,t)) :
    greedyPeakWordWeight d m (n+3) ts word c = codePairVariance d m (ts a.castSucc) *
      greedyPeakWordWeight d m (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r)) t := by
  rw [greedyPeakWordWeight]
  split
  · rename_i hnone
    rw [ha] at hnone
    cases hnone
  · rename_i b hb
    have hba : b = a := Option.some.inj (hb.symm.trans ha)
    subst b
    have he : (cast (by rw [GreedyPeakWordCode,ha]) c :
        FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
          GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
            (fun r => word (adjacentSkip a r))) = (e,t) :=
      eq_of_heq ((cast_heq _ _).trans hc)
    rw [he]

private noncomputable def greedyNoneEquiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    GreedyPeakWordCode d (n+3) ts word ≃ GreedyTerminalPattern ts d word :=
  Equiv.cast (by rw [GreedyPeakWordCode,ha])

private noncomputable def greedySomeEquiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a) :
    GreedyPeakWordCode d (n+3) ts word ≃
      FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) :=
  Equiv.cast (by rw [GreedyPeakWordCode,ha])

theorem greedyPeakWordWeight_nonneg (d m k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool)
    (c : GreedyPeakWordCode d k ts word) : 0 ≤ greedyPeakWordWeight d m k ts word c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact overlapWeight_nonneg d m c.val
    | succ k =>
      cases k with
      | zero => exact overlapWeight_nonneg d m c.val
      | succ k =>
        cases k with
        | zero => exact overlapWeight_nonneg d m c.val
        | succ n =>
          cases ha : greedyFRPeak word with
          | none =>
            let E := greedyNoneEquiv ts d word ha
            have hc : HEq c (E c) := (Equiv.cast_eq_iff_heq _).mp rfl
            rw [greedyPeakWordWeight_none ts d m word ha c (E c) hc]
            exact overlapWeight_nonneg d m _
          | some a =>
            let E := greedySomeEquiv ts d word a ha
            have hc : HEq c ((E c).1,(E c).2) := (Equiv.cast_eq_iff_heq _).mp rfl
            rw [greedyPeakWordWeight_some ts d m word a ha c (E c).1 (E c).2 hc]
            exact mul_nonneg (codePairVariance_nonneg d m _) (ih (n+1) (by omega) _ _ _)

/-- Weight domination for arbitrary actual nonzero patterns. The terminal
core is retained literally, including the rooted two-block base. -/
theorem overlapWeight_le_greedyPeakWordWeight {d m : ℕ} (hd : 0 < d) (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool)
    (p : GreedyTerminalPattern ts d word) :
    overlapWeight d m p.val ≤ greedyPeakWordWeight d m k ts word (encodeGreedyPeakWord d k ts word p) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact le_refl _
    | succ k =>
      cases k with
      | zero => exact le_refl _
      | succ k =>
        cases k with
        | zero => exact le_refl _
        | succ n =>
          cases ha : greedyFRPeak word with
          | none =>
            rw [greedyPeakWordWeight_none ts d m word ha _ p
              (encodeGreedyPeakWord_none ts d word p ha)]
          | some a =>
            rw [greedyPeakWordWeight_some ts d m word a ha _
              (greedyWordLocalIso ts d word p a ha) _ (encodeGreedyPeakWord_some ts d word p a ha)]
            have hsteps := greedyFRPeak_actual_steps p.val a
              ((congrArg greedyFRPeak p.property.2).symm.trans ha)
            have hlocal := overlapWeight_deleteAdjacentPeak_le (m := m) (by omega)
              ts hd p.val p.property.1 a hsteps.1 hsteps.2
            have htail := ih (n+1) (by omega) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)) (greedyWordDelete (by omega) ts d word p a ha)
            exact hlocal.trans (mul_le_mul_of_nonneg_left htail (codePairVariance_nonneg d m _))

/-- In a stopped word fiber the exact sum is the literal remaining core
pattern sum; no norm estimate for that core is assumed. -/
theorem sum_greedyPeakWordWeight_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    (∑ c : GreedyPeakWordCode d (n+3) ts word, greedyPeakWordWeight d m (n+3) ts word c) =
      ∑ p : GreedyTerminalPattern ts d word, overlapWeight d m p.val := by
  apply Fintype.sum_equiv (greedyNoneEquiv ts d word ha)
  intro c
  exact greedyPeakWordWeight_none ts d m word ha c _ ((Equiv.cast_eq_iff_heq _).mp rfl)

theorem adjacentIso_variance_eq_covariance (n d m : ℕ)
    (ts : Fin (n+3) → Quantitative.DerivationTree) (a : Fin (n+2))
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ)^2 = γ / 2) :
    (Nat.card (FinalPeakIso (fun i => ts (peakRotation a.castSucc i))) : ℝ) *
      codePairVariance d m (ts a.castSucc) =
        Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ) := by
  have hsrc : peakRotation a.castSucc (finalPeakSource (n+1)) = a.castSucc :=
    peakRotation_penultimate a.castSucc
  have htgt : peakRotation a.castSucc (finalPeakTarget (n+1)) = a.succ := by
    have hn : nextIndex a.castSucc = a.succ := by
      apply Fin.ext
      change (a.val+1) % (n+3) = a.val+1
      exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
    exact (peakRotation_last a.castSucc).trans hn
  have hcard := finalPeakIso_card (fun i => ts (peakRotation a.castSucc i))
  rw [hsrc,htgt] at hcard
  rw [hcard]
  unfold codePairVariance Cactus.leadingCovariance
  rw [hγ]
  ring

/-- The actual local graph-class sum contracts to covariance EXACTLY.
The selected pair address is fixed by the one original word, with no sum
over fresh choices of either a peak index or a new step word. -/
theorem sum_greedyPeakWordWeight_some {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ)^2 = γ / 2) :
    (∑ c : GreedyPeakWordCode d (n+3) ts word, greedyPeakWordWeight d m (n+3) ts word c) =
      Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ) *
        ∑ c : GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)), greedyPeakWordWeight d m (n+1) _ _ c := by
  calc
    _ = ∑ c : FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)),
        codePairVariance d m (ts a.castSucc) * greedyPeakWordWeight d m (n+1) _ _ c.2 := by
      apply Fintype.sum_equiv (greedySomeEquiv ts d word a ha)
      intro c
      exact greedyPeakWordWeight_some ts d m word a ha c _ _
        ((Equiv.cast_eq_iff_heq _).mp rfl)
    _ = (Nat.card (FinalPeakIso (fun i => ts (peakRotation a.castSucc i))) : ℝ) *
        codePairVariance d m (ts a.castSucc) *
          ∑ c : GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
            (fun r => word (adjacentSkip a r)), greedyPeakWordWeight d m (n+1) _ _ c := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      ring
    _ = _ := by rw [adjacentIso_variance_eq_covariance n d m ts a hγ]

/-- Weighted reconstruction dominates the complete actual nonzero-overlap
sum. The code still contains the actual core pattern, whose global bound
is a separate remaining mathematical obligation. -/
theorem sum_nonzeroOverlap_weight_le_greedyPeakWordCodes {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) :
    (∑ p : GreedyNonzeroPattern ts d, overlapWeight d m p.val) ≤
      ∑ word : Fin k → Bool × Bool, ∑ c : GreedyPeakWordCode d k ts word,
        greedyPeakWordWeight d m k ts word c := by
  let G (c : Σ word : Fin k → Bool × Bool, GreedyPeakWordCode d k ts word) :=
    greedyPeakWordWeight d m k ts c.1 c.2
  calc
    _ ≤ ∑ p : GreedyNonzeroPattern ts d, G (greedyPeakWordEncoding ts d p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_greedyPeakWordWeight hd k ts _ ⟨p.val,p.property,rfl⟩)
    _ = ∑ c ∈ Finset.univ.image (greedyPeakWordEncoding ts d), G c :=
      (Finset.sum_image (fun a _ b _ hab => greedyPeakWordEncoding_injective ts d hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => greedyPeakWordWeight_nonneg d m k ts c.1 c.2)
    _ = _ := Fintype.sum_sigma _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_word_fiber` -/

section

/-!
# Sparse original-word fibers for actual greedy reinsertion

The weighted bound can be restricted to any finite set of original words
which contains the actual nonzero patterns. This avoids replacing the
actual sparse F/R/S metadata count by the full four-letter alphabet.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem sum_greedyTerminalPattern_weight_le_code_fiber {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool) :
    (∑ p : GreedyTerminalPattern ts d word, overlapWeight d m p.val) ≤
      ∑ c : GreedyPeakWordCode d k ts word, greedyPeakWordWeight d m k ts word c := by
  let G := greedyPeakWordWeight d m k ts word
  calc
    _ ≤ ∑ p : GreedyTerminalPattern ts d word, G (encodeGreedyPeakWord d k ts word p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_greedyPeakWordWeight hd k ts word p)
    _ = ∑ c ∈ Finset.univ.image (encodeGreedyPeakWord d k ts word), G c :=
      (Finset.sum_image (fun a _ b _ hab => encodeGreedyPeakWord_injective d k ts word hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => greedyPeakWordWeight_nonneg d m k ts word c)

/-- Sparse word metadata is paid ONCE. Every local peak iso remains in
its fixed-word fiber, and the terminal actual core is still literal. -/
theorem sum_nonzeroOverlap_weight_le_sparse_greedyPeakWordCodes {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) (B : Finset (Fin k → Bool × Bool))
    (hB : ∀ p : GreedyNonzeroPattern ts d, blockFRWord p.val ∈ B) :
    (∑ p : GreedyNonzeroPattern ts d, overlapWeight d m p.val) ≤
      ∑ word ∈ B, ∑ c : GreedyPeakWordCode d k ts word, greedyPeakWordWeight d m k ts word c := by
  let enc (p : GreedyNonzeroPattern ts d) : Σ word : B, GreedyPeakWordCode d k ts word.val :=
    ⟨⟨blockFRWord p.val,hB p⟩,encodeGreedyPeakWord d k ts _ ⟨p.val,p.property,rfl⟩⟩
  let forget (c : Σ word : B, GreedyPeakWordCode d k ts word.val) :
      Σ word : Fin k → Bool × Bool, GreedyPeakWordCode d k ts word := ⟨c.1.val,c.2⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact greedyPeakWordEncoding_injective ts d (congrArg forget he)
  let G (c : Σ word : B, GreedyPeakWordCode d k ts word.val) :=
    greedyPeakWordWeight d m k ts c.1.val c.2
  calc
    _ ≤ ∑ p : GreedyNonzeroPattern ts d, G (enc p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_greedyPeakWordWeight hd k ts _ ⟨p.val,p.property,rfl⟩)
    _ = ∑ c ∈ Finset.univ.image enc, G c :=
      (Finset.sum_image (fun a _ b _ hab => hi hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => greedyPeakWordWeight_nonneg d m k ts c.1.val c.2)
    _ = ∑ word : B, ∑ c : GreedyPeakWordCode d k ts word.val,
        greedyPeakWordWeight d m k ts word.val c := Fintype.sum_sigma _
    _ = _ := Finset.sum_coe_sort B (fun word => ∑ c : GreedyPeakWordCode d k ts word,
      greedyPeakWordWeight d m k ts word c)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_word_deficit` -/

section

/-!
# Deficit-preserving fibers of actual greedy reinsertion

The original step word does not determine dimension deficit. This file
reads the actual terminal deficit from the reconstructed code, proves exact
preservation under every removed peak, and restricts weighted fibers before
any residual-core estimate is applied.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def greedyPeakWordDeficit (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
      (word : Fin k → Bool × Bool) → GreedyPeakWordCode d k ts word → ℤ
  | 0,ts,_,c => dimensionDeficit ts c.val
  | 1,ts,_,c => dimensionDeficit ts c.val
  | 2,ts,_,c => dimensionDeficit ts c.val
  | n+3,ts,word,c =>
    match ha : greedyFRPeak word with
    | none => dimensionDeficit ts
        (show GreedyTerminalPattern ts d word from cast (by rw [GreedyPeakWordCode,ha]) c).val
    | some a => greedyPeakWordDeficit d (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r))
        (show FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
          GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
            (fun r => word (adjacentSkip a r)) from cast (by rw [GreedyPeakWordCode,ha]) c).2
termination_by structural k _ _ _ => k

theorem greedyPeakWordDeficit_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none)
    (c : GreedyPeakWordCode d (n+3) ts word) (p : GreedyTerminalPattern ts d word)
    (hc : HEq c p) : greedyPeakWordDeficit d (n+3) ts word c = dimensionDeficit ts p.val := by
  rw [greedyPeakWordDeficit]
  split
  · rename_i hnone
    have he : (cast (by rw [GreedyPeakWordCode,hnone]) c : GreedyTerminalPattern ts d word) = p :=
      eq_of_heq ((cast_heq _ _).trans hc)
    rw [he]
  · rename_i a hsome
    rw [ha] at hsome
    cases hsome

theorem greedyPeakWordDeficit_some {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (c : GreedyPeakWordCode d (n+3) ts word)
    (e : FinalPeakIso (fun i => ts (peakRotation a.castSucc i)))
    (t : GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
      (fun r => word (adjacentSkip a r))) (hc : HEq c (e,t)) :
    greedyPeakWordDeficit d (n+3) ts word c =
      greedyPeakWordDeficit d (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r)) t := by
  rw [greedyPeakWordDeficit]
  split
  · rename_i hnone
    rw [ha] at hnone
    cases hnone
  · rename_i b hb
    have hba : b = a := Option.some.inj (hb.symm.trans ha)
    subst b
    have he : (cast (by rw [GreedyPeakWordCode,ha]) c :
        FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
          GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
            (fun r => word (adjacentSkip a r))) = (e,t) :=
      eq_of_heq ((cast_heq _ _).trans hc)
    rw [he]

/-- The code's terminal deficit is the original ACTUAL dimension deficit;
no claim that it is a function of the step word is made. -/
theorem greedyPeakWordDeficit_encode (d k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool)
    (p : GreedyTerminalPattern ts d word) :
    greedyPeakWordDeficit d k ts word (encodeGreedyPeakWord d k ts word p) = dimensionDeficit ts p.val := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ n =>
          cases ha : greedyFRPeak word with
          | none =>
            exact greedyPeakWordDeficit_none ts d word ha _ p
              (encodeGreedyPeakWord_none ts d word p ha)
          | some a =>
            rw [greedyPeakWordDeficit_some ts d word a ha _
              (greedyWordLocalIso ts d word p a ha) _ (encodeGreedyPeakWord_some ts d word p a ha)]
            rw [ih (n+1) (by omega) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)) (greedyWordDelete (by omega) ts d word p a ha)]
            have hs := greedyFRPeak_actual_steps p.val a
              ((congrArg greedyFRPeak p.property.2).symm.trans ha)
            exact dimensionDeficit_deleteAdjacentPeak (by omega) ts d p.val p.property.1 a hs.1 hs.2

abbrev GreedyDeficitWordCode (d k : ℕ) (ts : Fin k → Quantitative.DerivationTree)
    (word : Fin k → Bool × Bool) (δ : ℤ) :=
  {c : GreedyPeakWordCode d k ts word // greedyPeakWordDeficit d k ts word c = δ}

abbrev GreedyNonzeroDeficitPattern {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (δ : ℤ) :=
  {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) //
    overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = δ}

/-- Actual same-deficit patterns embed into sparse fixed-word code fibers
of EXACTLY that deficit. The core bound may therefore keep its δ index. -/
theorem sum_actual_deficit_weight_le_sparse_greedyPeakWordCodes {k d m : ℕ}
    (hd : 0 < d) (ts : Fin k → Quantitative.DerivationTree) (δ : ℤ)
    (B : Finset (Fin k → Bool × Bool))
    (hB : ∀ p : GreedyNonzeroDeficitPattern ts d δ, blockFRWord p.val ∈ B) :
    (∑ p : GreedyNonzeroDeficitPattern ts d δ, overlapWeight d m p.val) ≤
      ∑ word ∈ B, ∑ c : GreedyDeficitWordCode d k ts word δ,
        greedyPeakWordWeight d m k ts word c.val := by
  let enc (p : GreedyNonzeroDeficitPattern ts d δ) :
      Σ word : B, GreedyDeficitWordCode d k ts word.val δ :=
    ⟨⟨blockFRWord p.val,hB p⟩,
      ⟨encodeGreedyPeakWord d k ts _ ⟨p.val,p.property.1,rfl⟩,
        (greedyPeakWordDeficit_encode d k ts _ ⟨p.val,p.property.1,rfl⟩).trans p.property.2⟩⟩
  let forget (c : Σ word : B, GreedyDeficitWordCode d k ts word.val δ) :
      Σ word : Fin k → Bool × Bool, GreedyPeakWordCode d k ts word := ⟨c.1.val,c.2.val⟩
  have hi : Function.Injective enc := by
    intro p q he
    have hcode : greedyPeakWordEncoding ts d (⟨p.val,p.property.1⟩ : GreedyNonzeroPattern ts d) =
        greedyPeakWordEncoding ts d (⟨q.val,q.property.1⟩ : GreedyNonzeroPattern ts d) :=
      congrArg forget he
    have hpq := greedyPeakWordEncoding_injective ts d hcode
    apply Subtype.ext
    exact congrArg (fun z : GreedyNonzeroPattern ts d => z.val) hpq
  let G (c : Σ word : B, GreedyDeficitWordCode d k ts word.val δ) :=
    greedyPeakWordWeight d m k ts c.1.val c.2.val
  calc
    _ ≤ ∑ p : GreedyNonzeroDeficitPattern ts d δ, G (enc p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_greedyPeakWordWeight hd k ts _ ⟨p.val,p.property.1,rfl⟩)
    _ = ∑ c ∈ Finset.univ.image enc, G c :=
      (Finset.sum_image (fun a _ b _ hab => hi hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => greedyPeakWordWeight_nonneg d m k ts c.1.val c.2.val)
    _ = ∑ word : B, ∑ c : GreedyDeficitWordCode d k ts word.val δ,
        greedyPeakWordWeight d m k ts word.val c.val := Fintype.sum_sigma _
    _ = _ := Finset.sum_coe_sort B (fun word => ∑ c : GreedyDeficitWordCode d k ts word δ,
      greedyPeakWordWeight d m k ts word c.val)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_deficit_covariance` -/

section

/-!
# Exact covariance contraction inside one actual deficit fiber

The local graph iso changes neither the selected shorter word nor the
terminal dimension deficit. Consequently the actual same-deficit code
fiber is a product of that iso and the shorter same-deficit code fiber.
Summing the former gives leadingCovariance exactly.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private noncomputable def deficitPairCodeEquiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a) :
    GreedyPeakWordCode d (n+3) ts word ≃
      FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) :=
  Equiv.cast (by rw [GreedyPeakWordCode,ha])

private theorem deficitPairCode_deficit {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (c : GreedyPeakWordCode d (n+3) ts word) :
    greedyPeakWordDeficit d (n+3) ts word c =
      greedyPeakWordDeficit d (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r)) (deficitPairCodeEquiv ts d word a ha c).2 := by
  have hc : HEq c ((deficitPairCodeEquiv ts d word a ha c).1,
      (deficitPairCodeEquiv ts d word a ha c).2) := (Equiv.cast_eq_iff_heq _).mp rfl
  exact greedyPeakWordDeficit_some ts d word a ha c _ _ hc

private theorem deficitPairCode_weight {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (c : GreedyPeakWordCode d (n+3) ts word) :
    greedyPeakWordWeight d m (n+3) ts word c = codePairVariance d m (ts a.castSucc) *
      greedyPeakWordWeight d m (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r)) (deficitPairCodeEquiv ts d word a ha c).2 := by
  have hc : HEq c ((deficitPairCodeEquiv ts d word a ha c).1,
      (deficitPairCodeEquiv ts d word a ha c).2) := (Equiv.cast_eq_iff_heq _).mp rfl
  exact greedyPeakWordWeight_some ts d m word a ha c _ _ hc

/-- This is an actual product equivalence; no deficit independence or
reconstruction certificate is supplied as a hypothesis. -/
noncomputable def greedyDeficitWordCode_some_equiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (δ : ℤ) :
    GreedyDeficitWordCode d (n+3) ts word δ ≃
      FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyDeficitWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) δ := by
  let E := deficitPairCodeEquiv ts d word a ha
  refine {
    toFun := fun c => ((E c.val).1,
      ⟨(E c.val).2,(deficitPairCode_deficit ts d word a ha c.val).symm.trans c.property⟩)
    invFun := fun z => ⟨E.symm (z.1,z.2.val),?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [deficitPairCode_deficit ts d word a ha]
    have he := E.apply_symm_apply (z.1,z.2.val)
    exact (congrArg (fun t => greedyPeakWordDeficit d (n+1)
      (fun r => ts (adjacentSkip a r)) (fun r => word (adjacentSkip a r)) t.2) he).trans z.2.property
  · intro c
    apply Subtype.ext
    exact E.symm_apply_apply c.val
  · rintro ⟨e,c⟩
    have he := E.apply_symm_apply (e,c.val)
    apply Prod.ext
    · change (E (E.symm (e,c.val))).1 = e
      exact congrArg Prod.fst he
    · apply Subtype.ext
      change (E (E.symm (e,c.val))).2 = c.val
      exact congrArg Prod.snd he

/-- Every covariance contraction stays in the SAME actual δ fiber.
There is no fresh word or pair-position count at a recursive step. -/
theorem sum_greedyDeficitWordWeight_some {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2)) (ha : greedyFRPeak word = some a)
    (δ : ℤ) {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ)^2 = γ / 2) :
    (∑ c : GreedyDeficitWordCode d (n+3) ts word δ,
      greedyPeakWordWeight d m (n+3) ts word c.val) =
      Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ) *
        ∑ c : GreedyDeficitWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) δ, greedyPeakWordWeight d m (n+1) _ _ c.val := by
  calc
    _ = ∑ c : FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyDeficitWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) δ,
        codePairVariance d m (ts a.castSucc) * greedyPeakWordWeight d m (n+1) _ _ c.2.val := by
      apply Fintype.sum_equiv (greedyDeficitWordCode_some_equiv ts d word a ha δ)
      intro c
      exact deficitPairCode_weight ts d m word a ha c.val
    _ = (Nat.card (FinalPeakIso (fun i => ts (peakRotation a.castSucc i))) : ℝ) *
        codePairVariance d m (ts a.castSucc) *
          ∑ c : GreedyDeficitWordCode d (n+1) (fun r => ts (adjacentSkip a r))
            (fun r => word (adjacentSkip a r)) δ, greedyPeakWordWeight d m (n+1) _ _ c.val := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      ring
    _ = _ := by rw [adjacentIso_variance_eq_covariance n d m ts a hγ]

/-- A stopped terminal word consists of actual no-adjacent-peak patterns. -/
theorem greedyTerminalPattern_noAdjacent_of_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none)
    (p : GreedyTerminalPattern ts d word) : NoAdjacentFR p.val := by
  have hnone : greedyFRPeak (blockFRWord p.val) = none :=
    (congrArg greedyFRPeak p.property.2).symm.trans ha
  have hh := (greedyFRPeak_none_iff (blockFRWord p.val)).mp hnone
  intro i j hij hp
  let a : Fin (n+2) := ⟨i.val,by have := j.isLt; omega⟩
  have hi : a.castSucc = i := Fin.ext rfl
  have hj : a.succ = j := Fin.ext hij.symm
  apply hh a
  simpa only [blockFRWord,hi,hj,decide_eq_true_eq] using hp

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
