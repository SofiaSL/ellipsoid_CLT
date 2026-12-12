import graph.ideal.dyck_count
import graph.adjacent.peak_insertion
import graph.ideal.word_weight
import graph.gaussian.fourier
import graph.peak.insertion

/-!
# Two insertion

This module collects the following parts, each in its own section:

- `catalan_upper`: Catalan upper bound for the full actual ideal contribution
- `peak_insertion`: Genuine insertion in one prescribed original word fiber
- `two_insertion`: Genuine two-block ideal overlaps from prescribed graph isomorphisms
-/

/-! ## `catalan_upper` -/

section

/-!
# Catalan upper bound for the full actual ideal contribution

The checked weighted code fibers are summed only over actual Dyck words. This
proves the Catalan upper bound without assuming any code-fiber surjectivity.
Exact leading equality is a separate insertion-completeness question.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- Actual ideal overlaps inject into the covariance-weighted code fibers over
Dyck words, with no fresh recursive word choice. -/
theorem sum_idealOverlap_weight_le_dyckCodes {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → DerivationTree) :
    (∑ p : IdealOverlap ts d, overlapWeight d m p.val) ≤
      ∑ bits : DyckBits k, ∑ c : IdealWordCode k ts bits.val,
        idealWordCodeWeight d m k ts bits.val c := by
  classical
  let G (c : Σ bits : DyckBits k, IdealWordCode k ts bits.val) :=
    idealWordCodeWeight d m k ts c.1.val c.2
  calc
    _ ≤ ∑ p : IdealOverlap ts d, G (idealDyckEncoding ts d p) :=
      Finset.sum_le_sum (fun p _ => overlapWeight_le_fixedCode hd k ts _ p rfl)
    _ = ∑ c ∈ Finset.univ.image (idealDyckEncoding ts d), G c :=
      (Finset.sum_image (fun a _ b _ hab => idealDyckEncoding_injective ts d hab)).symm
    _ ≤ ∑ c, G c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => idealWordCodeWeight_nonneg d m k ts c.1.val c.2)
    _ = _ := Fintype.sum_sigma _

/-- The entire actual ideal leading contribution has the Catalan scale. The
proof uses only injectivity into valid original words and the checked exact
coefficient contraction; it makes no assertion of full code surjectivity. -/
theorem idealTraceContribution_catalan_le {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (q : ℕ) :
    idealTraceContribution d m f (2 * q) ≤
      (d : ℝ) * (catalan q : ℝ) * (leadingVariance γ f) ^ q := by
  classical
  have hratio : 0 ≤ (m : ℝ) / (d : ℝ) ^ 2 := by positivity
  have hγpos : 0 ≤ γ := by rw [hγ] at hratio; linarith
  have hVar := leadingVariance_nonneg hγpos f
  have hV : 0 ≤ familyLeadingVariance γ (fun t : f.support => t.val) (fun t => f t.val) := by
    rw [familyLeadingVariance_support]
    exact hVar
  have hcard : (Fintype.card (DyckBits (2 * q)) : ℝ) ≤ (catalan q : ℝ) := by
    have hc : Fintype.card (DyckBits (2 * q)) ≤ catalan q := by
      simpa only [Nat.card_eq_fintype_card] using dyckBits_card_le_catalan q
    exact_mod_cast hc
  calc
    _ ≤ ∑ ts : Fin (2 * q) → f.support, (∏ i, f (ts i).val) *
        ∑ bits : DyckBits (2 * q), ∑ z : IdealWordCode (2 * q) (fun i => (ts i).val) bits.val,
          idealWordCodeWeight d m (2 * q) _ bits.val z := by
      apply Finset.sum_le_sum
      intro ts _
      exact mul_le_mul_of_nonneg_left
        (sum_idealOverlap_weight_le_dyckCodes hd (fun i => (ts i).val))
        (Finset.prod_nonneg (fun i _ => hf _))
    _ = ∑ bits : DyckBits (2 * q),
        weightedCodeMass d m (fun t : f.support => t.val) (fun t => f t.val) (2 * q) bits.val := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [weightedCodeMass, Finset.mul_sum]
    _ ≤ ∑ _bits : DyckBits (2 * q), (d : ℝ) * (leadingVariance γ f) ^ q := by
      apply Finset.sum_le_sum
      intro bits _
      simpa only [familyLeadingVariance_support,
        Nat.mul_div_cancel_left q (by decide : 0 < 2)] using
          weightedCodeMass_le d m (fun t : f.support => t.val) (fun t => f t.val)
            hγ hV (2 * q) bits.val
    _ = (Fintype.card (DyckBits (2 * q)) : ℝ) *
        ((d : ℝ) * (leadingVariance γ f) ^ q) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (catalan q : ℝ) * ((d : ℝ) * (leadingVariance γ f) ^ q) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hVar _))
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_insertion` -/

section

/-!
# Genuine insertion in one prescribed original word fiber

The new source is F, its receiver is R, and checked ordered-deletion stability
preserves the bits of every retained block. Thus actual interior insertion
recovers both the prescribed shorter ideal pattern and the prescribed local
isomorphism in the selected original-word fiber.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem firstBlockBits_insertAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape))
    (hq : overlapMoment d q ≠ 0)
    (f : FinalPeakIso (fun t => ts (peakRotation a.castSucc t)))
    (bits : Fin (n + 2) → Bool) (ha : bits a.castSucc = true ∧ bits a.succ = false)
    (hbits : (fun r => bits (adjacentSkip a r)) = firstBlockBits q) :
    firstBlockBits (insertAdjacentPeak hn ts hd a q hq f).val = bits := by
  classical
  let p := insertAdjacentPeak hn ts hd a q hq f
  have hdelete := congrArg Prod.fst (adjacentPeakEncoding_insertAdjacentPeak hn ts hd a q hq f)
  change p.val.deleteAdjacentPeak ts d p.property.1 a p.property.2.1 p.property.2.2 = q at hdelete
  funext t
  by_cases hs : t = a.castSucc
  · subst t
    have hh : firstBlockBits p.val a.castSucc = true := by
      simp only [firstBlockBits, decide_eq_true p.property.2.1]
    exact hh.trans ha.1.symm
  · by_cases ht : t = a.succ
    · subst t
      have hnot : ¬FirstBlockStep p.val a.succ := fun hF =>
        encoded_first_last_disjoint ts d p.val p.property.1 a.succ ⟨hF, p.property.2.2⟩
      have hh : firstBlockBits p.val a.succ = false := by
        simp only [firstBlockBits, decide_eq_false hnot]
      exact hh.trans ha.2.symm
    · obtain ⟨r, rfl⟩ := adjacentSkip_cover a t hs ht
      have hiff : FirstBlockStep p.val (adjacentSkip a r) ↔ FirstBlockStep q r := by
        have hh := deleteAdjacentPeak_first_iff ts d p.val p.property.1 a p.property.2.1 p.property.2.2 r
        exact hh.symm.trans (Iff.of_eq (congrArg (fun z => FirstBlockStep z r) hdelete))
      have hh : firstBlockBits p.val (adjacentSkip a r) = firstBlockBits q r :=
        congrArg (fun P : Prop => decide P) (propext hiff)
      exact hh.trans (congrArg (fun word : Fin n → Bool => word r) hbits).symm

/-- Insert a nonzero zero-deficit child and a local iso as an actual ideal
pattern, with no assumed matching certificate. -/
noncomputable def insertIdealAtBits {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (bits : Fin (n + 2) → Bool) (a : SelectedBitPeak bits)
    (q : IdealOverlap (fun r : Fin n => ts (adjacentSkip a.val r)) d)
    (f : FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t))) : IdealOverlap ts d := by
  let p := insertAdjacentPeak hn ts hd a.val q.val q.property.1 f
  refine ⟨p.val, p.property.1, ?_⟩
  exact (dimensionDeficit_insertAdjacentPeak hn ts hd a.val q.val q.property.1 f).trans q.property.2

theorem insertIdealAtBits_word {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (bits : Fin (n + 2) → Bool) (a : SelectedBitPeak bits)
    (q : IdealOverlap (fun r : Fin n => ts (adjacentSkip a.val r)) d)
    (f : FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)))
    (hbits : (fun r => bits (adjacentSkip a.val r)) = firstBlockBits q.val) :
    bits = firstBlockBits (insertIdealAtBits hn ts hd bits a q f).val :=
  (firstBlockBits_insertAdjacentPeak hn ts hd a.val q.val q.property.1 f bits
    (bitPeak_spec bits a) hbits).symm

/-- Actual ordered deletion recovers the prescribed shorter ideal pattern. -/
theorem deleteIdealAtBits_insertIdealAtBits {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (bits : Fin (n + 2) → Bool) (a : SelectedBitPeak bits)
    (q : IdealOverlap (fun r : Fin n => ts (adjacentSkip a.val r)) d)
    (f : FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)))
    (hbits : (fun r => bits (adjacentSkip a.val r)) = firstBlockBits q.val) :
    deleteIdealAtBits hn ts d bits (insertIdealAtBits hn ts hd bits a q f)
      (insertIdealAtBits_word hn ts hd bits a q f hbits) a = q := by
  apply Subtype.ext
  exact congrArg Prod.fst (adjacentPeakEncoding_insertAdjacentPeak hn ts hd a.val q.val q.property.1 f)

/-- The actual chosen local iso recovers the prescribed code coordinate. -/
theorem localIdealIso_insertIdealAtBits {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (bits : Fin (n + 2) → Bool) (a : SelectedBitPeak bits)
    (q : IdealOverlap (fun r : Fin n => ts (adjacentSkip a.val r)) d)
    (f : FinalPeakIso (fun t => ts (peakRotation a.val.castSucc t)))
    (hbits : (fun r => bits (adjacentSkip a.val r)) = firstBlockBits q.val) :
    localIdealIso ts d bits (insertIdealAtBits hn ts hd bits a q f)
      (insertIdealAtBits_word hn ts hd bits a q f hbits) a = f :=
  congrArg Prod.snd (adjacentPeakEncoding_insertAdjacentPeak hn ts hd a.val q.val q.property.1 f)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `two_insertion` -/

section

/-!
# Genuine two-block ideal overlaps from prescribed graph isomorphisms

Both kernels retain the full source vertex set, including its free trace-root
circle. At every coordinate the two factors are the same Hermite polynomial,
so the moment is nonzero at positive dimension before any peak-deletion theorem
is invoked. This supplies existence for the genuine two-block base.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private def twoPeakCode {α : Fin 2 → Type*} (e : α 0 ≃ α 1) :
    (Σ i, α i) → α 0 := fun a =>
  if hi : a.1 = 0 then hi ▸ a.2
  else e.symm ((Fin.eq_one_of_ne_zero a.1 hi) ▸ a.2)

private theorem twoPeakCode_zero {α : Fin 2 → Type*} (e : α 0 ≃ α 1) (a : α 0) :
    twoPeakCode e ⟨0, a⟩ = a := by
  unfold twoPeakCode
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private theorem twoPeakCode_one {α : Fin 2 → Type*} (e : α 0 ≃ α 1) (a : α 1) :
    twoPeakCode e ⟨1, a⟩ = e.symm a := by
  simp [twoPeakCode]

/-- The prescribed square equivalence with its physical two-block types exposed. -/
def twoPeakSquareEquiv (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Fin (Cactus.encode (ts 0)).toShape.squares ≃ Fin (Cactus.encode (ts 1)).toShape.squares :=
  e.square

/-- The prescribed circle equivalence with its physical two-block types exposed. -/
def twoPeakCircleEquiv (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Fin (Cactus.encode (ts 0)).toShape.circles ≃ Fin (Cactus.encode (ts 1)).toShape.circles :=
  e.circle

/-- The complete two-block equality pattern attached to a prescribed reversed
isomorphism. All source circle classes, including the trace root, survive. -/
noncomputable def twoPeakPattern (ts : Fin 2 → Quantitative.DerivationTree)
    (e : FinalPeakIso ts) :
    TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) where
  square := Setoid.ker (twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e))
  circle := Setoid.ker (twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e))
  square_injective i := by
    fin_cases i
    · intro a b h
      change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨0, a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨0, b⟩ at h
      simpa only [twoPeakCode_zero] using h
    · intro a b h
      change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨1, a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨1, b⟩ at h
      apply (twoPeakSquareEquiv ts e).symm.injective
      simpa only [twoPeakCode_one] using h
  circle_injective i := by
    fin_cases i
    · intro a b h
      change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, b⟩ at h
      simpa only [twoPeakCode_zero] using h
    · intro a b h
      change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨1, a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨1, b⟩ at h
      apply (twoPeakCircleEquiv ts e).symm.injective
      simpa only [twoPeakCode_one] using h
  trace_boundary i := by
    fin_cases i
    · change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, (Cactus.encode (ts 0)).toShape.right⟩ =
        twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨1, (Cactus.encode (ts 1)).toShape.left⟩
      rw [twoPeakCode_zero, twoPeakCode_one]
      apply (twoPeakCircleEquiv ts e).injective
      exact e.right.trans ((twoPeakCircleEquiv ts e).apply_symm_apply _).symm
    · change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨1, (Cactus.encode (ts 1)).toShape.right⟩ =
        twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, (Cactus.encode (ts 0)).toShape.left⟩
      rw [twoPeakCode_one, twoPeakCode_zero]
      apply (twoPeakCircleEquiv ts e).injective
      exact ((twoPeakCircleEquiv ts e).apply_symm_apply _).trans e.left.symm

theorem twoPeakPattern_square_match (ts : Fin 2 → Quantitative.DerivationTree)
    (e : FinalPeakIso ts) (b : Fin (Cactus.encode (ts 0)).toShape.squares) :
    Quotient.mk (twoPeakPattern ts e).square ⟨1, (twoPeakSquareEquiv ts e) b⟩ =
      Quotient.mk (twoPeakPattern ts e).square ⟨0, b⟩ := by
  apply Quotient.sound
  change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨1, (twoPeakSquareEquiv ts e) b⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨0, b⟩
  rw [twoPeakCode_one, twoPeakCode_zero, (twoPeakSquareEquiv ts e).symm_apply_apply]

theorem twoPeakPattern_circle_match (ts : Fin 2 → Quantitative.DerivationTree)
    (e : FinalPeakIso ts) (c : Fin (Cactus.encode (ts 0)).toShape.circles) :
    Quotient.mk (twoPeakPattern ts e).circle ⟨1, (twoPeakCircleEquiv ts e) c⟩ =
      Quotient.mk (twoPeakPattern ts e).circle ⟨0, c⟩ := by
  apply Quotient.sound
  change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨1, (twoPeakCircleEquiv ts e) c⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, c⟩
  rw [twoPeakCode_one, twoPeakCode_zero, (twoPeakCircleEquiv ts e).symm_apply_apply]

private theorem twoPeakPattern_square_source_surjective
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Function.Surjective (fun b : Fin (Cactus.encode (ts 0)).toShape.squares =>
      Quotient.mk (twoPeakPattern ts e).square ⟨0, b⟩) := by
  intro S
  induction S using Quotient.inductionOn with
  | h a =>
    refine ⟨twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) a, Quotient.sound ?_⟩
    change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) ⟨0, twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) (twoPeakSquareEquiv ts e) a
    exact twoPeakCode_zero _ _

private theorem twoPeakPattern_circle_source_surjective
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Function.Surjective (fun c : Fin (Cactus.encode (ts 0)).toShape.circles =>
      Quotient.mk (twoPeakPattern ts e).circle ⟨0, c⟩) := by
  intro C
  induction C using Quotient.inductionOn with
  | h a =>
    refine ⟨twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) a, Quotient.sound ?_⟩
    change twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) ⟨0, twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) a⟩ = twoPeakCode (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) (twoPeakCircleEquiv ts e) a
    exact twoPeakCode_zero _ _

private theorem twoPeak_coordinateBlockProduct {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (i : Fin k)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (S : Quotient p.square) (C : Quotient p.circle)
    (hs : Quotient.mk p.square ⟨i, b⟩ = S)
    (hc : Quotient.mk p.circle ⟨i, c⟩ = C) (x : ℝ) :
    (∏ a : Fin (τ i).squares, ∏ w : Fin (τ i).circles,
      if Quotient.mk p.square ⟨i, a⟩ = S ∧ Quotient.mk p.circle ⟨i, w⟩ = C
      then (sampleHermite d ((τ i).index a w)).eval x else 1) =
      (sampleHermite d ((τ i).index b c)).eval x := by
  rw [Finset.prod_eq_single b]
  · rw [Finset.prod_eq_single c]
    · simp [hs, hc]
    · intro w _ hw
      have hne : Quotient.mk p.circle ⟨i, w⟩ ≠ C := by
        intro hh
        exact hw (p.circle_injective i w c (Quotient.exact (hh.trans hc.symm)))
      simp [hne]
    · simp
  · intro a _ ha
    have hne : Quotient.mk p.square ⟨i, a⟩ ≠ S := by
      intro hh
      exact ha (p.square_injective i a b (Quotient.exact (hh.trans hs.symm)))
    exact Finset.prod_eq_one (fun _ _ => by simp [hne])
  · simp

/-- The coordinate factors are positive squared Hermite norms, derived
without any nonzero assumption on the constructed full pattern. -/
theorem twoPeakPattern_coordinateMoment
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) (d : ℕ)
    (b : Fin (Cactus.encode (ts 0)).toShape.squares)
    (c : Fin (Cactus.encode (ts 0)).toShape.circles) :
    overlapCoordinateMoment d (twoPeakPattern ts e)
      (Quotient.mk _ ⟨0, b⟩) (Quotient.mk _ ⟨0, c⟩) =
      (((Cactus.encode (ts 0)).toShape.index b c).factorial : ℝ) *
        (1 / (d : ℝ)) ^ (Cactus.encode (ts 0)).toShape.index b c := by
  let p := twoPeakPattern ts e
  have hprod (x : ℝ) :
      (∏ i, ∏ a : Fin (Cactus.encode (ts i)).toShape.squares,
        ∏ w : Fin (Cactus.encode (ts i)).toShape.circles,
        if Quotient.mk p.square ⟨i, a⟩ = Quotient.mk p.square ⟨0, b⟩ ∧
          Quotient.mk p.circle ⟨i, w⟩ = Quotient.mk p.circle ⟨0, c⟩
        then (sampleHermite d ((Cactus.encode (ts i)).toShape.index a w)).eval x else 1) =
      (sampleHermite d ((Cactus.encode (ts 0)).toShape.index b c)).eval x *
        (sampleHermite d ((Cactus.encode (ts 0)).toShape.index b c)).eval x := by
    rw [Fin.prod_univ_two]
    rw [twoPeak_coordinateBlockProduct d p 0 b c _ _ rfl rfl,
      twoPeak_coordinateBlockProduct d p 1 ((twoPeakSquareEquiv ts e) b) ((twoPeakCircleEquiv ts e) c) _ _
        (twoPeakPattern_square_match ts e b) (twoPeakPattern_circle_match ts e c)]
    have he : (Cactus.encode (ts 1)).toShape.index ((twoPeakSquareEquiv ts e) b) ((twoPeakCircleEquiv ts e) c) =
        (Cactus.encode (ts 0)).toShape.index b c := e.edge b c
    rw [he]
  calc
    _ = ∫ x : ℝ,
        (sampleHermite d ((Cactus.encode (ts 0)).toShape.index b c)).eval x *
          (sampleHermite d ((Cactus.encode (ts 0)).toShape.index b c)).eval x
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      unfold overlapCoordinateMoment
      apply integral_congr_ae
      filter_upwards [] with x
      exact hprod x
    _ = _ := by
      simpa only [ite_true] using sampleHermite_orthogonal d
        (⟨(Cactus.encode (ts 0)).toShape.index b c, by
          have hh := Cactus.encode_index_le_two (ts 0) b c
          omega⟩ : Fin 3)
        (⟨(Cactus.encode (ts 0)).toShape.index b c, by
          have hh := Cactus.encode_index_le_two (ts 0) b c
          omega⟩ : Fin 3)

noncomputable local instance idealTwoInsertionSquareFintype
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Fintype (Quotient (twoPeakPattern ts e).square) := Fintype.ofFinite _

noncomputable local instance idealTwoInsertionCircleFintype
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts) :
    Fintype (Quotient (twoPeakPattern ts e).circle) := Fintype.ofFinite _

/-- Positive dimension suffices for nonzero Gaussian support. Distinct label
feasibility is not needed for the moment factor itself. -/
theorem overlapMoment_twoPeakPattern_ne_zero
    (ts : Fin 2 → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d) (e : FinalPeakIso ts) :
    overlapMoment d (twoPeakPattern ts e) ≠ 0 := by
  change (∏ S : Quotient (twoPeakPattern ts e).square,
    ∏ C : Quotient (twoPeakPattern ts e).circle,
      overlapCoordinateMoment d (twoPeakPattern ts e) S C) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro S _
  obtain ⟨b, rfl⟩ := twoPeakPattern_square_source_surjective ts e S
  apply Finset.prod_ne_zero_iff.mpr
  intro C _
  obtain ⟨c, rfl⟩ := twoPeakPattern_circle_source_surjective ts e C
  rw [twoPeakPattern_coordinateMoment]
  apply ne_of_gt
  apply mul_pos
  · exact_mod_cast Nat.factorial_pos _
  · exact pow_pos (one_div_pos.mpr (by exact_mod_cast hd)) _

/-- The retained full source quotient has exactly zero dimension deficit. -/
theorem dimensionDeficit_twoPeakPattern (ts : Fin 2 → Quantitative.DerivationTree)
    (e : FinalPeakIso ts) : dimensionDeficit ts (twoPeakPattern ts e) = 0 := by
  let p := twoPeakPattern ts e
  have hsq : Nat.card (Quotient p.square) = (Cactus.encode (ts 0)).toShape.squares := by
    let f := fun b : Fin (Cactus.encode (ts 0)).toShape.squares =>
      Quotient.mk p.square ⟨0, b⟩
    have hf : Function.Bijective f := ⟨fun a b h => p.square_injective 0 a b (Quotient.exact h),
      twoPeakPattern_square_source_surjective ts e⟩
    simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective f hf)).symm
  have hci : Nat.card (Quotient p.circle) = (Cactus.encode (ts 0)).toShape.circles := by
    let f := fun c : Fin (Cactus.encode (ts 0)).toShape.circles =>
      Quotient.mk p.circle ⟨0, c⟩
    have hf : Function.Bijective f := ⟨fun a b h => p.circle_injective 0 a b (Quotient.exact h),
      twoPeakPattern_circle_source_surjective ts e⟩
    simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective f hf)).symm
  have hcost : (ts 0).cost = (ts 1).cost := by
    have hh := Nat.card_congr (twoPeakSquareEquiv ts e)
    simp only [Nat.card_fin] at hh
    change (Cactus.encode (ts 0)).toShape.squares = (Cactus.encode (ts 1)).toShape.squares at hh
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using hh
  change dimensionDeficit ts p = 0
  unfold dimensionDeficit
  rw [hsq, hci]
  simp only [Fin.sum_univ_two, FramedShape.toShape_squares,
    Cactus.encode_squares, Cactus.encode_circles]
  push_cast
  omega

/-- The constructed two-block pattern is genuinely ideal. -/
noncomputable def idealTwoOfIso (ts : Fin 2 → Quantitative.DerivationTree)
    {d : ℕ} (hd : 0 < d) (e : FinalPeakIso ts) : IdealOverlap ts d :=
  ⟨twoPeakPattern ts e, overlapMoment_twoPeakPattern_ne_zero ts hd e,
    dimensionDeficit_twoPeakPattern ts e⟩

noncomputable def peakTwoOfIso (ts : Fin 2 → Quantitative.DerivationTree)
    {d : ℕ} (hd : 0 < d) (e : FinalPeakIso ts) : FinalPeakPattern ts d :=
  ⟨twoPeakPattern ts e, overlapMoment_twoPeakPattern_ne_zero ts hd e,
    initialBlock_first (by decide) _, terminalBlock_last (by decide) _⟩

/-- The actual local isomorphism selected from the constructed pattern is
exactly the prescribed isomorphism. -/
theorem finalPeakIso_peakTwoOfIso (ts : Fin 2 → Quantitative.DerivationTree)
    {d : ℕ} (hd : 0 < d) (e : FinalPeakIso ts) :
    finalPeakIso ts d (peakTwoOfIso ts hd e) = e := by
  let p := peakTwoOfIso ts hd e
  let f := finalPeakIso ts d p
  have hf := Classical.choose_spec (adjacent_F_R_reversed_iso ts d p.val p.property.1
    (finalPeakSource 0) (finalPeakTarget 0) rfl p.property.2.1 p.property.2.2)
  change (∀ b, Quotient.mk p.val.square ⟨1, (twoPeakSquareEquiv ts f) b⟩ =
      Quotient.mk p.val.square ⟨0, b⟩) ∧
    (∀ c, Quotient.mk p.val.circle ⟨1, (twoPeakCircleEquiv ts f) c⟩ =
      Quotient.mk p.val.circle ⟨0, c⟩) at hf
  apply BipartiteShape.Iso.ext f e
  · apply Equiv.ext
    intro b
    change (twoPeakSquareEquiv ts f) b = (twoPeakSquareEquiv ts e) b
    exact p.val.square_injective 1 _ _
      (Quotient.exact ((hf.1 b).trans (twoPeakPattern_square_match ts e b).symm))
  · apply Equiv.ext
    intro c
    change (twoPeakCircleEquiv ts f) c = (twoPeakCircleEquiv ts e) c
    exact p.val.circle_injective 1 _ _
      (Quotient.exact ((hf.2 c).trans (twoPeakPattern_circle_match ts e c).symm))

/-- The actual two-block ideal encoder recovers every prescribed base iso. -/
theorem encodeIdealFixed_twoOfIso (ts : Fin 2 → Quantitative.DerivationTree)
    {d : ℕ} (hd : 0 < d) (e : FinalPeakIso ts) (bits : Fin 2 → Bool)
    (hb : bits = firstBlockBits (idealTwoOfIso ts hd e).val) :
    encodeIdealFixed 2 ts d bits (idealTwoOfIso ts hd e) hb = e := by
  change finalPeakIso ts d (peakTwoOfIso ts hd e) = e
  exact finalPeakIso_peakTwoOfIso ts hd e

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
