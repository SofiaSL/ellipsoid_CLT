import graph.ideal.two_insertion
import graph.ideal.dyck_count
import graph.ideal.word_weight
import graph.adjacent.peak_insertion

/-!
# Power weight

This module collects the following parts, each in its own section:

- `dyck_equiv`: Exact reconstruction in valid original-word fibers
- `power_weight`: Exact power-label weights of actual ideal overlaps
-/

/-! ## `dyck_equiv` -/

section

/-!
# Exact reconstruction in valid original-word fibers

Genuine interior insertion reconstructs a code at its selected peak. Dyck
validity passes to its shorter word, and the actual two-block constructor
supplies the terminal case. This proves surjectivity only for valid Dyck
words; no claim is made for arbitrary binary-word code fibers.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev IdealWordFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (bits : Fin k → Bool) :=
  {p : IdealOverlap ts d // bits = firstBlockBits p.val}

noncomputable def encodeIdealWordFiber (k : ℕ) (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (bits : Fin k → Bool) (p : IdealWordFiber ts d bits) : IdealWordCode k ts bits :=
  encodeIdealFixed k ts d bits p.val p.property

theorem encodeIdealWordFiber_injective (k : ℕ) (ts : Fin k → Quantitative.DerivationTree)
    (d : ℕ) (bits : Fin k → Bool) : Function.Injective (encodeIdealWordFiber k ts d bits) := by
  intro p q hpq
  apply Subtype.ext
  exact encodeIdealFixed_injective k ts d bits p.val q.val p.property q.property hpq

/-- The selected subtype is a subsingleton, so the encoder may be unfolded
at any specified selected peak, without an additional index choice. -/
theorem encodeIdealFixed_at_selected (n : ℕ)
    (ts : Fin (n + 3) → Quantitative.DerivationTree) (d : ℕ)
    (bits : Fin (n + 3) → Bool) (p : IdealOverlap ts d)
    (hb : bits = firstBlockBits p.val) (a : SelectedBitPeak bits) :
    encodeIdealFixed (n + 3) ts d bits p hb =
      ⟨a, localIdealIso ts d bits p hb a,
        encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
          (fun r => bits (adjacentSkip a.val r))
          (deleteIdealAtBits (by omega) ts d bits p hb a)
          (deleteIdealAtBits_word (by omega) ts d bits p hb a)⟩ := by
  let a0 : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p hb)
  have ha : a0 = a := Subsingleton.elim _ _
  subst a
  rfl

/-- Every code over a valid Dyck word is realized by an actual nonzero,
zero-deficit overlap carrying exactly that word. -/
theorem encodeIdealWordFiber_surjective {d : ℕ} (hd : 0 < d) (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (bits : DyckBits k) :
    Function.Surjective (encodeIdealWordFiber k ts d bits.val) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z
    cases k with
    | zero => exact Empty.elim z
    | succ k =>
      cases k with
      | zero => exact Empty.elim z
      | succ k =>
        cases k with
        | zero =>
          let p := idealTwoOfIso ts hd z
          have hvals := dyckBits_two_values bits
          have hF : FirstBlockStep p.val (0 : Fin 2) := initialBlock_first (by decide) p.val
          have hR : LastBlockStep p.val (1 : Fin 2) := terminalBlock_last (by decide) p.val
          have hnot : ¬FirstBlockStep p.val (1 : Fin 2) := fun hh =>
            encoded_first_last_disjoint ts d p.val p.property.1 (1 : Fin 2) ⟨hh, hR⟩
          have hb : bits.val = firstBlockBits p.val := by
            funext i
            fin_cases i
            · apply hvals.1.trans
              unfold firstBlockBits
              apply Eq.symm
              apply decide_eq_true
              convert hF using 1
              congr!
            · apply hvals.2.trans
              unfold firstBlockBits
              apply Eq.symm
              apply decide_eq_false
              convert hnot using 1
              congr!
          refine ⟨⟨p, hb⟩, ?_⟩
          exact encodeIdealFixed_twoOfIso ts hd z bits.val hb
        | succ n =>
          obtain ⟨a, f, c⟩ := z
          let childBits : DyckBits (n + 1) :=
            ⟨(fun r => bits.val (adjacentSkip a.val r)), dyckBits_delete_selected bits a⟩
          obtain ⟨q, hq⟩ := ih (n + 1) (by omega) (fun r => ts (adjacentSkip a.val r)) childBits c
          let p := insertIdealAtBits (by omega : 0 < n + 1) ts hd bits.val a q.val f
          have hp : bits.val = firstBlockBits p.val :=
            insertIdealAtBits_word (by omega) ts hd bits.val a q.val f q.property
          refine ⟨⟨p, hp⟩, ?_⟩
          change encodeIdealFixed (n + 3) ts d bits.val p hp = ⟨a, f, c⟩
          have hlocal : localIdealIso ts d bits.val p hp a = f :=
            localIdealIso_insertIdealAtBits (by omega) ts hd bits.val a q.val f q.property
          have hdelete : deleteIdealAtBits (by omega : 0 < n + 1) ts d bits.val p hp a = q.val :=
            deleteIdealAtBits_insertIdealAtBits (by omega) ts hd bits.val a q.val f q.property
          have hchildFiber :
              (⟨deleteIdealAtBits (by omega : 0 < n + 1) ts d bits.val p hp a,
                deleteIdealAtBits_word (by omega) ts d bits.val p hp a⟩ :
                IdealWordFiber (fun r => ts (adjacentSkip a.val r)) d childBits.val) = q := by
            apply Subtype.ext
            exact hdelete
          have hchild : encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
              childBits.val (deleteIdealAtBits (by omega) ts d bits.val p hp a)
              (deleteIdealAtBits_word (by omega) ts d bits.val p hp a) = c :=
            (congrArg (encodeIdealWordFiber (n + 1) (fun r => ts (adjacentSkip a.val r)) d childBits.val)
              hchildFiber).trans hq
          calc
            _ = ⟨a, localIdealIso ts d bits.val p hp a,
                encodeIdealFixed (n + 1) (fun r => ts (adjacentSkip a.val r)) d
                  childBits.val (deleteIdealAtBits (by omega) ts d bits.val p hp a)
                  (deleteIdealAtBits_word (by omega) ts d bits.val p hp a)⟩ :=
              encodeIdealFixed_at_selected n ts d bits.val p hp a
            _ = _ := congrArg (fun pair =>
              (⟨a, pair⟩ : IdealWordCode (n + 3) ts bits.val)) (Prod.ext hlocal hchild)

noncomputable def idealDyckFiberEquiv {d : ℕ} (hd : 0 < d) (k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (bits : DyckBits k) :
    IdealWordFiber ts d bits.val ≃ IdealWordCode k ts bits.val :=
  Equiv.ofBijective (encodeIdealWordFiber k ts d bits.val)
    ⟨encodeIdealWordFiber_injective k ts d bits.val, encodeIdealWordFiber_surjective hd k ts bits⟩

/-- The actual original-word encoding is complete precisely after restricting
its words to Dyck words. -/
theorem idealDyckEncoding_surjective {k d : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) : Function.Surjective (idealDyckEncoding ts d) := by
  rintro ⟨bits, z⟩
  obtain ⟨p, hp⟩ := encodeIdealWordFiber_surjective hd k ts bits z
  refine ⟨p.val, ?_⟩
  have hb : (⟨firstBlockBits p.val.val, firstBlockBits_isDyck k ts d p.val⟩ : DyckBits k) = bits :=
    Subtype.ext p.property.symm
  have hword := encodeIdealFixed_heq_of_word_eq k ts d bits.val (firstBlockBits p.val.val)
    p.property p.val rfl
  exact Sigma.ext hb (hword.symm.trans (heq_of_eq hp))

noncomputable def idealDyckEquiv {k d : ℕ} (hd : 0 < d)
    (ts : Fin k → Quantitative.DerivationTree) :
    IdealOverlap ts d ≃ Σ bits : DyckBits k, IdealWordCode k ts bits.val :=
  Equiv.ofBijective (idealDyckEncoding ts d)
    ⟨idealDyckEncoding_injective ts d, idealDyckEncoding_surjective hd ts⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `power_weight` -/

section

/-!
# Exact power-label weights of actual ideal overlaps

Power labels retain the leading normalization exactly. They are distinct from
the descending-factorial counts in the finite Gaussian trace expansion. The
actual Gaussian factorization and class-cardinality identities prove equality
with the checked code weight, and genuine Dyck reconstruction makes the
complete leading-weight sum exact.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable def overlapPowerWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) : ℝ :=
  (m : ℝ) ^ Nat.card (Quotient p.square) *
    (d : ℝ) ^ Nat.card (Quotient p.circle) * overlapMoment d p

theorem overlapPowerWeight_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) (e : Equiv.Perm (Fin k))
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    overlapPowerWeight d m (p.reindex e he) = overlapPowerWeight d m p := by
  unfold overlapPowerWeight
  rw [TraceOverlapPattern.reindex_square_card, TraceOverlapPattern.reindex_circle_card,
    overlapMoment_reindex]

theorem overlapPowerWeight_transportTrees {k : ℕ}
    {ts us : Fin k → DerivationTree} (d m : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : ts = us) :
    overlapPowerWeight d m (p.transportTrees h) = overlapPowerWeight d m p := by cases h; rfl

theorem powerNormalization_eq_codePairVariance (t : DerivationTree) (d m : ℕ) (hd : 0 < d) :
    (m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) * (Cactus.encode t).toShape.hermiteNorm d =
      codePairVariance d m t := by
  unfold codePairVariance
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have h := Cactus.encode_leading_normalization t d m hd
  have heq : ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
      (Cactus.encode t).toShape.hermiteNorm d) / (d : ℝ) =
      (m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) *
        (Cactus.encode t).toShape.hermiteNorm d := by
    rw [pow_add, pow_one]
    field_simp [hdR]
  rwa [heq] at h

/-- The leading power-label weight has an exact local variance recurrence. -/
theorem overlapPowerWeight_deleteFinalPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    overlapPowerWeight d m p = codePairVariance d m (ts (finalPeakSource n)) *
      overlapPowerWeight d m (p.deleteFinalPeak ts d h hF hR) := by
  let r := p.deleteFinalPeak ts d h hF hR
  let t := ts (finalPeakSource n)
  have hs := deleteFinalPeak_square_card ts d p h hF hR
  simp only [FramedShape.toShape_squares, Cactus.encode_squares] at hs
  have hc := deleteFinalPeak_circle_card hn ts d p h hF hR
  have hf := overlapMoment_deleteFinalPeak_factorization ts d p h hF hR
  unfold overlapPowerWeight
  rw [hs, hc, hf]
  simp only [pow_add]
  calc
    _ = ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) *
          (Cactus.encode t).toShape.hermiteNorm d) *
        ((m : ℝ) ^ Nat.card (Quotient r.square) *
          (d : ℝ) ^ Nat.card (Quotient r.circle) * overlapMoment d r) := by ring
    _ = _ := by rw [powerNormalization_eq_codePairVariance t d m hd]

theorem overlapPowerWeight_deleteAdjacentPeak_eq_rotatedFinal {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapPowerWeight d m (p.deleteAdjacentPeak ts d h a hF hR) =
      overlapPowerWeight d m (p.rotatedFinalDeletion ts d h a hF hR) := by
  let q := p.deleteAdjacentPeak ts d h a hF hR
  let qr := q.reindex (finCycle (adjacentSurvivorShift hn a))
    (finCycle_nextIndex (adjacentSurvivorShift hn a))
  let ht := adjacentSurvivorTree_eq hn ts a
  have hbridge := deleteAdjacentPeak_survivor_reindex_heq hn ts d p h a hF hR
  have hp : qr.transportTrees ht = p.rotatedFinalDeletion ts d h a hF hR :=
    eq_of_heq ((TraceOverlapPattern.transportTrees_heq qr ht).trans hbridge)
  calc
    _ = overlapPowerWeight d m qr := (overlapPowerWeight_reindex d m q _ _).symm
    _ = overlapPowerWeight d m (qr.transportTrees ht) := (overlapPowerWeight_transportTrees d m qr ht).symm
    _ = _ := congrArg (overlapPowerWeight d m) hp

/-- The exact power recurrence holds in the original order as well. -/
theorem overlapPowerWeight_deleteAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapPowerWeight d m p = codePairVariance d m (ts a.castSucc) *
      overlapPowerWeight d m (p.deleteAdjacentPeak ts d h a hF hR) := by
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let pr := p.reindex e he
  have hr : overlapMoment d pr ≠ 0 := by rw [overlapMoment_reindex]; exact h
  have hs := peakRotation_final_steps ts d p h a.castSucc a.succ rfl hF hR
  have hsrc : e (finalPeakSource n) = a.castSucc := peakRotation_penultimate a.castSucc
  have hlocal := overlapPowerWeight_deleteFinalPeak (m := m) hn (fun t => ts (e t)) hd pr hr hs.1 hs.2
  have hdelete := overlapPowerWeight_deleteAdjacentPeak_eq_rotatedFinal hn ts d m p h a hF hR
  change overlapPowerWeight d m (p.deleteAdjacentPeak ts d h a hF hR) =
    overlapPowerWeight d m (pr.deleteFinalPeak (fun t => ts (e t)) d hr hs.1 hs.2) at hdelete
  rw [hsrc, ← hdelete, overlapPowerWeight_reindex] at hlocal
  exact hlocal

theorem overlapPowerWeight_two (ts : Fin 2 → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    overlapPowerWeight d m p = (d : ℝ) * codePairVariance d m (ts 0) := by
  obtain ⟨hs, hc⟩ := overlap_two_class_cards ts d p h
  have hm := overlapMoment_two_eq_hermiteNorm ts d p h
  unfold overlapPowerWeight
  rw [hs, hc, hm]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hn := Cactus.encode_leading_normalization (ts 0) d m hd
  exact ((div_eq_iff hdR).mp hn).trans (by unfold codePairVariance; ring)

/-- Every actual encoded ideal overlap has exactly its power-label code
weight; finite-label depletion has not been folded into this identity. -/
theorem overlapPowerWeight_eq_fixedCode {d m : ℕ} (hd : 0 < d) (k : ℕ)
    (ts : Fin k → DerivationTree) (bits : Fin k → Bool)
    (p : IdealOverlap ts d) (hb : bits = firstBlockBits p.val) :
    overlapPowerWeight d m p.val =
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
        | zero => exact overlapPowerWeight_two ts hd p.val p.property.1
        | succ n =>
          let a : SelectedBitPeak bits := Classical.choice (selectedBitPeak_nonempty ts d bits p hb)
          let P := deleteIdealAtBits (by omega : 0 < n + 1) ts d bits p hb a
          let hs := selectedBitPeak_steps ts d bits p hb a
          change overlapPowerWeight d m p.val = codePairVariance d m (ts a.val.castSucc) *
            idealWordCodeWeight d m (n + 1) (fun r => ts (adjacentSkip a.val r))
              (fun r => bits (adjacentSkip a.val r))
              (encodeIdealFixed (n + 1) _ d _ P (deleteIdealAtBits_word (by omega) ts d bits p hb a))
          have hlocal := overlapPowerWeight_deleteAdjacentPeak (m := m) (by omega) ts hd p.val
            p.property.1 a.val hs.1 hs.2
          have htail := ih (n + 1) (by omega) (fun r => ts (adjacentSkip a.val r))
            (fun r => bits (adjacentSkip a.val r)) P
            (deleteIdealAtBits_word (by omega) ts d bits p hb a)
          exact hlocal.trans (congrArg (codePairVariance d m (ts a.val.castSucc) * ·) htail)

/-- Genuine reconstruction makes the complete actual leading sum equal to
its code sum over precisely the valid original Dyck words. -/
theorem sum_idealOverlap_power_eq_codes {k d m : ℕ} (hd : 0 < d)
    (ts : Fin k → DerivationTree) :
    (∑ p : IdealOverlap ts d, overlapPowerWeight d m p.val) =
      ∑ bits : DyckBits k, ∑ c : IdealWordCode k ts bits.val,
        idealWordCodeWeight d m k ts bits.val c := by
  classical
  calc
    _ = ∑ z : Σ bits : DyckBits k, IdealWordCode k ts bits.val,
        idealWordCodeWeight d m k ts z.1.val z.2 := by
      apply Fintype.sum_equiv (idealDyckEquiv hd ts)
      intro p
      exact overlapPowerWeight_eq_fixedCode hd k ts (firstBlockBits p.val) p rfl
    _ = _ := Fintype.sum_sigma _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
