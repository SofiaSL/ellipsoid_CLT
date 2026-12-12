import graph.adjacent.deletion
import graph.peak.two_weight
import graph.peak.deletion
import graph.peak.two_reconstruction
import graph.peak.insertion
import graph.peak.weight_sum

/-!
# Peak insertion

This module collects the following parts, each in its own section:

- `deletion_rotation`: Exact agreement of ordered and rotated peak deletion
- `peak_encoding`: Actual order-preserving peak encoding and reconstruction
- `peak_insertion`: Genuine insertion at an ordered interior peak
-/

/-! ## `deletion_rotation` -/

section

/-!
# Exact agreement of ordered and rotated peak deletion

The survivor rotation begins at the block following the removed pair. Its
explicit increasing-skip identity identifies both actual equality partitions.
Thus the checked nonzero-moment and dimension-deficit deletion results transfer
to order-preserving deletion.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Rotation of the ordered survivors starts after the selected peak. -/
def adjacentSurvivorShift {n : ℕ} (hn : 0 < n) (a : Fin (n + 1)) : Fin n :=
  ⟨a.val % n, Nat.mod_lt _ hn⟩

/-- The actual survivor block maps agree, including peaks at either endpoint. -/
theorem adjacentSkip_survivor_rotation {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1)) (r : Fin n) :
    adjacentSkip a (finCycle (adjacentSurvivorShift hn a) r) =
      peakRotation a.castSucc (r.castAdd 2) := by
  apply Fin.ext
  have hrot : (finCycle (adjacentSurvivorShift hn a) r).val = (r.val + a.val) % n := by
    change (r.val + a.val % n) % n = (r.val + a.val) % n
    exact Nat.add_mod_mod _ _ _
  have hpeak : (peakRotation a.castSucc (r.castAdd 2)).val =
      (r.val + a.val + 2) % (n + 2) := by
    change (r.val + (((a.val + 1) % (n + 2) + 1) % (n + 2))) % (n + 2) = _
    rw [Nat.mod_eq_of_lt (show a.val + 1 < n + 2 by have := a.isLt; omega), Nat.add_mod_mod]
    congr 1
  change (if (finCycle (adjacentSurvivorShift hn a) r).val < a.val then
    (finCycle (adjacentSurvivorShift hn a) r).val else
      (finCycle (adjacentSurvivorShift hn a) r).val + 2) = _
  rw [hrot, hpeak]
  have hr := r.isLt
  have ha := a.isLt
  by_cases hend : a.val = n
  · rw [hend, Nat.add_mod_right, Nat.mod_eq_of_lt hr, ite_eq_left hr]
    rw [show r.val + n + 2 = r.val + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show r.val < n + 2 by omega)]
  · have han : a.val < n := by omega
    by_cases hsum : r.val + a.val < n
    · rw [Nat.mod_eq_of_lt hsum,
        ite_eq_right (show ¬r.val + a.val < a.val by omega),
        Nat.mod_eq_of_lt (show r.val + a.val + 2 < n + 2 by omega)]
    · have hsumlo : n ≤ r.val + a.val := by omega
      have hsumhi : r.val + a.val - n < n := by omega
      have hskip : r.val + a.val - n < a.val := by omega
      rw [Nat.mod_eq_sub_mod hsumlo, Nat.mod_eq_of_lt hsumhi, ite_eq_left hskip,
        Nat.mod_eq_sub_mod (show n + 2 ≤ r.val + a.val + 2 by omega),
        Nat.mod_eq_of_lt (show r.val + a.val + 2 - (n + 2) < n + 2 by omega)]
      omega

private def pullbackSquareOccurrence {k l : ℕ} (τ : Fin k → BipartiteShape)
    (f : Fin l → Fin k) : SquareOccurrence (fun i => τ (f i)) → SquareOccurrence τ :=
  fun a => ⟨f a.1, a.2⟩

private def pullbackCircleOccurrence {k l : ℕ} (τ : Fin k → BipartiteShape)
    (f : Fin l → Fin k) : CircleOccurrence (fun i => τ (f i)) → CircleOccurrence τ :=
  fun a => ⟨f a.1, a.2⟩

private theorem pullback_pattern_heq {k l : ℕ} (τ : Fin k → BipartiteShape)
    (p : TraceOverlapPattern τ) (f g : Fin l → Fin k) (hfg : f = g)
    (qf : TraceOverlapPattern (fun r => τ (f r)))
    (qg : TraceOverlapPattern (fun r => τ (g r)))
    (hsf : qf.square = Setoid.comap (pullbackSquareOccurrence τ f) p.square)
    (hsg : qg.square = Setoid.comap (pullbackSquareOccurrence τ g) p.square)
    (hcf : qf.circle = Setoid.comap (pullbackCircleOccurrence τ f) p.circle)
    (hcg : qg.circle = Setoid.comap (pullbackCircleOccurrence τ g) p.circle) : HEq qf qg := by
  subst g
  exact heq_of_eq (traceOverlapPattern_ext (hsf.trans hsg.symm) (hcf.trans hcg.symm))

private theorem pullback_moment_eq {k l : ℕ} (τ : Fin k → BipartiteShape) (d : ℕ)
    (p : TraceOverlapPattern τ) (f g : Fin l → Fin k) (hfg : f = g)
    (qf : TraceOverlapPattern (fun r => τ (f r)))
    (qg : TraceOverlapPattern (fun r => τ (g r)))
    (hsf : qf.square = Setoid.comap (pullbackSquareOccurrence τ f) p.square)
    (hsg : qg.square = Setoid.comap (pullbackSquareOccurrence τ g) p.square)
    (hcf : qf.circle = Setoid.comap (pullbackCircleOccurrence τ f) p.circle)
    (hcg : qg.circle = Setoid.comap (pullbackCircleOccurrence τ g) p.circle) :
    overlapMoment d qf = overlapMoment d qg := by
  subst g
  have heq : qf = qg := traceOverlapPattern_ext (hsf.trans hsg.symm) (hcf.trans hcg.symm)
  rw [heq]

private theorem pullback_weight_eq {k l : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ)
    (p : TraceOverlapPattern τ) (f g : Fin l → Fin k) (hfg : f = g)
    (qf : TraceOverlapPattern (fun r => τ (f r)))
    (qg : TraceOverlapPattern (fun r => τ (g r)))
    (hsf : qf.square = Setoid.comap (pullbackSquareOccurrence τ f) p.square)
    (hsg : qg.square = Setoid.comap (pullbackSquareOccurrence τ g) p.square)
    (hcf : qf.circle = Setoid.comap (pullbackCircleOccurrence τ f) p.circle)
    (hcg : qg.circle = Setoid.comap (pullbackCircleOccurrence τ g) p.circle) :
    overlapWeight d m qf = overlapWeight d m qg := by
  subst g
  have heq : qf = qg := traceOverlapPattern_ext (hsf.trans hsg.symm) (hcf.trans hcg.symm)
  rw [heq]

private theorem pullback_deficit_eq {k l : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (f g : Fin l → Fin k) (hfg : f = g)
    (qf : TraceOverlapPattern (fun r => (Cactus.encode (ts (f r))).toShape))
    (qg : TraceOverlapPattern (fun r => (Cactus.encode (ts (g r))).toShape))
    (hsf : qf.square = Setoid.comap
      (pullbackSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) f) p.square)
    (hsg : qg.square = Setoid.comap
      (pullbackSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) g) p.square)
    (hcf : qf.circle = Setoid.comap
      (pullbackCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) f) p.circle)
    (hcg : qg.circle = Setoid.comap
      (pullbackCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) g) p.circle) :
    dimensionDeficit (fun r => ts (f r)) qf = dimensionDeficit (fun r => ts (g r)) qg := by
  subst g
  have heq : qf = qg := traceOverlapPattern_ext (hsf.trans hsg.symm) (hcf.trans hcg.symm)
  rw [heq]

/-- The already-checked final deletion after the explicit original peak rotation. -/
noncomputable def TraceOverlapPattern.rotatedFinalDeletion {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    TraceOverlapPattern (fun r : Fin n =>
      (Cactus.encode (ts (peakRotation a.castSucc (r.castAdd 2)))).toShape) := by
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let pr := p.reindex e he
  have hr : overlapMoment d pr ≠ 0 := by
    rw [overlapMoment_reindex]
    exact h
  have hsteps := peakRotation_final_steps ts d p h a.castSucc a.succ rfl hF hR
  exact pr.deleteFinalPeak (fun t => ts (e t)) d hr hsteps.1 hsteps.2

/-- The actual equality partitions agree after rotating the ordered survivors.
Heterogeneous equality records the propositionally equal graph families. -/
theorem deleteAdjacentPeak_survivor_reindex_heq {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    HEq ((p.deleteAdjacentPeak ts d h a hF hR).reindex
      (finCycle (adjacentSurvivorShift hn a))
      (finCycle_nextIndex (adjacentSurvivorShift hn a)))
      (p.rotatedFinalDeletion ts d h a hF hR) := by
  exact pullback_pattern_heq (fun t => (Cactus.encode (ts t)).toShape) p
    (fun r => adjacentSkip a (finCycle (adjacentSurvivorShift hn a) r))
    (fun r => peakRotation a.castSucc (r.castAdd 2))
    (funext (adjacentSkip_survivor_rotation hn a)) _ _ rfl rfl rfl rfl

/-- Ordered and rotated-final deletion have exactly equal Gaussian moments. -/
theorem overlapMoment_deleteAdjacentPeak_eq_rotatedFinal {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapMoment d (p.deleteAdjacentPeak ts d h a hF hR) =
      overlapMoment d (p.rotatedFinalDeletion ts d h a hF hR) := by
  let s := adjacentSurvivorShift hn a
  let q := p.deleteAdjacentPeak ts d h a hF hR
  rw [← overlapMoment_reindex d q (finCycle s) (finCycle_nextIndex s)]
  exact pullback_moment_eq (fun t => (Cactus.encode (ts t)).toShape) d p
    (fun r => adjacentSkip a (finCycle s r))
    (fun r => peakRotation a.castSucc (r.castAdd 2))
    (funext (adjacentSkip_survivor_rotation hn a))
    (q.reindex (finCycle s) (finCycle_nextIndex s))
    (p.rotatedFinalDeletion ts d h a hF hR) rfl rfl rfl rfl

/-- Ordered and rotated-final deletion have exactly equal finite-label weights. -/
theorem overlapWeight_deleteAdjacentPeak_eq_rotatedFinal {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapWeight d m (p.deleteAdjacentPeak ts d h a hF hR) =
      overlapWeight d m (p.rotatedFinalDeletion ts d h a hF hR) := by
  let s := adjacentSurvivorShift hn a
  let q := p.deleteAdjacentPeak ts d h a hF hR
  rw [← overlapWeight_reindex d m q (finCycle s) (finCycle_nextIndex s)]
  exact pullback_weight_eq (fun t => (Cactus.encode (ts t)).toShape) d m p
    (fun r => adjacentSkip a (finCycle s r))
    (fun r => peakRotation a.castSucc (r.castAdd 2))
    (funext (adjacentSkip_survivor_rotation hn a))
    (q.reindex (finCycle s) (finCycle_nextIndex s))
    (p.rotatedFinalDeletion ts d h a hF hR) rfl rfl rfl rfl

/-- Removing an actual matched peak in original order preserves nonzero support. -/
theorem overlapMoment_deleteAdjacentPeak_ne_zero {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapMoment d (p.deleteAdjacentPeak ts d h a hF hR) ≠ 0 := by
  rw [overlapMoment_deleteAdjacentPeak_eq_rotatedFinal hn ts d p h a hF hR]
  unfold TraceOverlapPattern.rotatedFinalDeletion
  exact overlapMoment_deleteFinalPeak_ne_zero _ _ _ _ _ _

/-- Removing an actual matched peak in original order preserves the exact
integer deficit, so zero-deficit induction can retain the original F/R word. -/
theorem dimensionDeficit_deleteAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    dimensionDeficit (fun r => ts (adjacentSkip a r)) (p.deleteAdjacentPeak ts d h a hF hR) =
      dimensionDeficit ts p := by
  let s := adjacentSurvivorShift hn a
  let q := p.deleteAdjacentPeak ts d h a hF hR
  have hrot := dimensionDeficit_reindex (fun r => ts (adjacentSkip a r)) q
    (finCycle s) (finCycle_nextIndex s)
  have heq := pullback_deficit_eq ts p
    (fun r => adjacentSkip a (finCycle s r))
    (fun r => peakRotation a.castSucc (r.castAdd 2))
    (funext (adjacentSkip_survivor_rotation hn a))
    (q.reindex (finCycle s) (finCycle_nextIndex s))
    (p.rotatedFinalDeletion ts d h a hF hR) rfl rfl rfl rfl
  rw [← hrot, heq]
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let pr := p.reindex e he
  have hr : overlapMoment d pr ≠ 0 := by rw [overlapMoment_reindex]; exact h
  have hs := peakRotation_final_steps ts d p h a.castSucc a.succ rfl hF hR
  change dimensionDeficit (fun r : Fin n => ts (e (r.castAdd 2)))
    (pr.deleteFinalPeak (fun t => ts (e t)) d hr hs.1 hs.2) = dimensionDeficit ts p
  exact (dimensionDeficit_deleteFinalPeak hn (fun t => ts (e t)) d pr hr hs.1 hs.2).trans
    (dimensionDeficit_reindex ts p e he)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_encoding` -/

section

/-! # Actual order-preserving peak encoding and reconstruction -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Reindexing both actual equality partitions is injective. -/
theorem TraceOverlapPattern.reindex_injective {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    Function.Injective (fun p : TraceOverlapPattern τ => p.reindex e he) := by
  intro p q hpq
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    obtain ⟨a, rfl⟩ := (reindexSquareOccurrence τ e).surjective a
    obtain ⟨b, rfl⟩ := (reindexSquareOccurrence τ e).surjective b
    exact Iff.of_eq (congrArg
      (fun r : TraceOverlapPattern (fun i => τ (e i)) => r.square.r a b) hpq)
  · apply Setoid.ext
    intro a b
    obtain ⟨a, rfl⟩ := (reindexCircleOccurrence τ e).surjective a
    obtain ⟨b, rfl⟩ := (reindexCircleOccurrence τ e).surjective b
    exact Iff.of_eq (congrArg
      (fun r : TraceOverlapPattern (fun i => τ (e i)) => r.circle.r a b) hpq)

abbrev AdjacentPeakPattern {n : ℕ} (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (d : ℕ) (a : Fin (n + 1)) :=
  {p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape) //
    overlapMoment d p ≠ 0 ∧ FirstBlockStep p a.castSucc ∧ LastBlockStep p a.succ}

/-- Move the actual chosen pair to the final two positions. -/
noncomputable def adjacentRotatedPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (a : Fin (n + 1))
    (p : AdjacentPeakPattern ts d a) :
    FinalPeakPattern (fun t => ts (peakRotation a.castSucc t)) d := by
  refine ⟨p.val.reindex (peakRotation a.castSucc) (peakRotation_nextIndex a.castSucc), ?_, ?_⟩
  · rw [overlapMoment_reindex]
    exact p.property.1
  · exact peakRotation_final_steps ts d p.val p.property.1 a.castSucc a.succ rfl
      p.property.2.1 p.property.2.2

/-- Record only the shorter ordered pattern and the actual local graph iso. -/
noncomputable def adjacentPeakEncoding {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (a : Fin (n + 1))
    (p : AdjacentPeakPattern ts d a) :
    TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape) ×
      FinalPeakIso (fun t => ts (peakRotation a.castSucc t)) :=
  (p.val.deleteAdjacentPeak ts d p.property.1 a p.property.2.1 p.property.2.2,
    finalPeakIso _ d (adjacentRotatedPeak ts d a p))

/-- With a nonempty retained trace, ordered deletion and the actual selected
iso determine the full original overlap. -/
theorem adjacentPeakEncoding_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (a : Fin (n + 1)) :
    Function.Injective (adjacentPeakEncoding ts d a) := by
  intro p q hpq
  have hdelete := congrArg Prod.fst hpq
  have hiso := congrArg Prod.snd hpq
  have hp := deleteAdjacentPeak_survivor_reindex_heq hn ts d p.val p.property.1 a
    p.property.2.1 p.property.2.2
  have hq := deleteAdjacentPeak_survivor_reindex_heq hn ts d q.val q.property.1 a
    q.property.2.1 q.property.2.2
  change p.val.deleteAdjacentPeak ts d p.property.1 a p.property.2.1 p.property.2.2 =
    q.val.deleteAdjacentPeak ts d q.property.1 a q.property.2.1 q.property.2.2 at hdelete
  have hrotate := congrArg (fun r => r.reindex
    (finCycle (adjacentSurvivorShift hn a))
    (finCycle_nextIndex (adjacentSurvivorShift hn a))) hdelete
  have hfinal : p.val.rotatedFinalDeletion ts d p.property.1 a p.property.2.1 p.property.2.2 =
      q.val.rotatedFinalDeletion ts d q.property.1 a q.property.2.1 q.property.2.2 :=
    eq_of_heq (hp.symm.trans ((heq_of_eq hrotate).trans hq))
  have hencoding : finalPeakEncoding (fun t => ts (peakRotation a.castSucc t)) d
      (adjacentRotatedPeak ts d a p) =
      finalPeakEncoding (fun t => ts (peakRotation a.castSucc t)) d
        (adjacentRotatedPeak ts d a q) := by
    apply Prod.ext
    · exact hfinal
    · exact hiso
  have hrotated := congrArg Subtype.val
    (finalPeakEncoding_injective hn (fun t => ts (peakRotation a.castSucc t)) d hencoding)
  apply Subtype.ext
  exact TraceOverlapPattern.reindex_injective _ (peakRotation a.castSucc)
    (peakRotation_nextIndex a.castSucc) hrotated

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_insertion` -/

section

/-!
# Genuine insertion at an ordered interior peak

The shorter overlap is cyclically reordered to match the prefix after moving
the selected pair to the end. Equality transport is confined to that prefix.
Actual final insertion is then pulled back by inverse occurrence equivalences.
Fresh-peak exclusivity proves F/R in original order, and the existing ordered
HEq deletion bridge proves exact recovery of the prescribed shorter overlap.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem peakRotation_adjacent_target {n : ℕ} (a : Fin (n + 1)) :
    peakRotation a.castSucc (finalPeakTarget n) = a.succ := by
  have hn : nextIndex a.castSucc = a.succ := by
    apply Fin.ext
    change (a.val + 1) % (n + 2) = a.val + 1
    exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  exact (peakRotation_last a.castSucc).trans hn

theorem adjacentSurvivorTree_eq {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (a : Fin (n + 1)) :
    (fun r : Fin n => ts (adjacentSkip a (finCycle (adjacentSurvivorShift hn a) r))) =
      (fun r => ts (peakRotation a.castSucc (r.castAdd 2))) := by
  funext r
  exact congrArg ts (adjacentSkip_survivor_rotation hn a r)

/-- The actual shorter pattern in the rotated prefix family. -/
noncomputable def rotateAdjacentSurvivor {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape)) :
    TraceOverlapPattern
      (fun r : Fin n => (Cactus.encode (ts (peakRotation a.castSucc (r.castAdd 2)))).toShape) :=
  (q.reindex (finCycle (adjacentSurvivorShift hn a))
    (finCycle_nextIndex (adjacentSurvivorShift hn a))).transportTrees
      (adjacentSurvivorTree_eq hn ts a)

theorem rotateAdjacentSurvivor_heq {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape)) :
    HEq (rotateAdjacentSurvivor hn ts a q)
      (q.reindex (finCycle (adjacentSurvivorShift hn a))
        (finCycle_nextIndex (adjacentSurvivorShift hn a))) :=
  TraceOverlapPattern.transportTrees_heq _ _

theorem overlapMoment_rotateAdjacentSurvivor {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape)) :
    overlapMoment d (rotateAdjacentSurvivor hn ts a q) = overlapMoment d q := by
  unfold rotateAdjacentSurvivor
  rw [overlapMoment_transportTrees, overlapMoment_reindex]

theorem dimensionDeficit_rotateAdjacentSurvivor {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape)) :
    dimensionDeficit (fun r : Fin n => ts (peakRotation a.castSucc (r.castAdd 2)))
        (rotateAdjacentSurvivor hn ts a q) =
      dimensionDeficit (fun r => ts (adjacentSkip a r)) q := by
  unfold rotateAdjacentSurvivor
  rw [dimensionDeficit_transportTrees]
  exact dimensionDeficit_reindex (fun r => ts (adjacentSkip a r)) q
    (finCycle (adjacentSurvivorShift hn a)) (finCycle_nextIndex (adjacentSurvivorShift hn a))

/-- Insert a prescribed local graph iso into an arbitrary nonzero shorter
actual overlap, and prove the original-order F/R properties of the new pair. -/
noncomputable def insertAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape))
    (hq : overlapMoment d q ≠ 0)
    (f : FinalPeakIso (fun t => ts (peakRotation a.castSucc t))) : AdjacentPeakPattern ts d a := by
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let qr := rotateAdjacentSurvivor hn ts a q
  have hqr : overlapMoment d qr ≠ 0 := by
    rw [overlapMoment_rotateAdjacentSurvivor]
    exact hq
  let P := insertedFinalPeakPattern hn (fun t => ts (e t)) hd qr f hqr
  let p := TraceOverlapPattern.unreindex
    (τ := fun i => (Cactus.encode (ts i)).toShape) e he P.val
  have hp : overlapMoment d p ≠ 0 := by
    rw [overlapMoment_unreindex]
    exact P.property.1
  have hsrc : e (finalPeakSource n) = a.castSucc := peakRotation_penultimate a.castSucc
  have htgt : e (finalPeakTarget n) = a.succ := peakRotation_adjacent_target a
  have horder : e (finalPeakSource n) ≤ e (finalPeakTarget n) := by
    rw [hsrc, htgt]
    change a.val ≤ a.val + 1
    omega
  have hs := adjacent_F_R_unreindex_steps ts d e he P.val P.property.1
    (finalPeakSource n) (finalPeakTarget n) rfl P.property.2.1 P.property.2.2 horder
  refine ⟨p, hp, ?_⟩
  simpa only [hsrc, htgt] using hs

/-- Genuine insertion recovers the exact prescribed reconstruction data. -/
theorem adjacentPeakEncoding_insertAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape))
    (hq : overlapMoment d q ≠ 0)
    (f : FinalPeakIso (fun t => ts (peakRotation a.castSucc t))) :
    adjacentPeakEncoding ts d a (insertAdjacentPeak hn ts hd a q hq f) = (q, f) := by
  let e := peakRotation a.castSucc
  let he := peakRotation_nextIndex a.castSucc
  let qr := rotateAdjacentSurvivor hn ts a q
  have hqr : overlapMoment d qr ≠ 0 := by
    rw [overlapMoment_rotateAdjacentSurvivor]
    exact hq
  let P := insertedFinalPeakPattern hn (fun t => ts (e t)) hd qr f hqr
  let p := insertAdjacentPeak hn ts hd a q hq f
  have hrot : adjacentRotatedPeak ts d a p = P := by
    apply Subtype.ext
    change (TraceOverlapPattern.unreindex
      (τ := fun i => (Cactus.encode (ts i)).toShape) e he P.val).reindex e he = P.val
    exact TraceOverlapPattern.reindex_unreindex
      (τ := fun i => (Cactus.encode (ts i)).toShape) e he P.val
  have hencrot : finalPeakEncoding (fun t => ts (e t)) d (adjacentRotatedPeak ts d a p) =
      (qr, f) := by
    rw [hrot]
    exact finalPeakEncoding_insertedFinalPeakPattern hn (fun t => ts (e t)) hd qr f hqr
  have hfinal : p.val.rotatedFinalDeletion ts d p.property.1 a p.property.2.1 p.property.2.2 = qr := by
    change (finalPeakEncoding (fun t => ts (e t)) d (adjacentRotatedPeak ts d a p)).1 = qr
    exact congrArg Prod.fst hencrot
  have hbridge := deleteAdjacentPeak_survivor_reindex_heq hn ts d p.val p.property.1 a
    p.property.2.1 p.property.2.2
  have hshort : p.val.deleteAdjacentPeak ts d p.property.1 a p.property.2.1 p.property.2.2 = q := by
    apply TraceOverlapPattern.reindex_injective _
      (finCycle (adjacentSurvivorShift hn a)) (finCycle_nextIndex (adjacentSurvivorShift hn a))
    exact eq_of_heq (hbridge.trans ((heq_of_eq hfinal).trans (rotateAdjacentSurvivor_heq hn ts a q)))
  apply Prod.ext
  · exact hshort
  · exact congrArg (fun z :
        TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (e (r.castAdd 2)))).toShape) ×
          FinalPeakIso (fun t => ts (e t)) => z.2) hencrot

/-- Since actual ordered deletion recovers q, its exact deficit identity also
shows that genuine interior insertion preserves the deficit. -/
theorem dimensionDeficit_insertAdjacentPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (a : Fin (n + 1))
    (q : TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape))
    (hq : overlapMoment d q ≠ 0)
    (f : FinalPeakIso (fun t => ts (peakRotation a.castSucc t))) :
    dimensionDeficit ts (insertAdjacentPeak hn ts hd a q hq f).val =
      dimensionDeficit (fun r => ts (adjacentSkip a r)) q := by
  let p := insertAdjacentPeak hn ts hd a q hq f
  have hdelete := congrArg Prod.fst (adjacentPeakEncoding_insertAdjacentPeak hn ts hd a q hq f)
  have hδ := dimensionDeficit_deleteAdjacentPeak hn ts d p.val p.property.1 a
    p.property.2.1 p.property.2.2
  change p.val.deleteAdjacentPeak ts d p.property.1 a p.property.2.1 p.property.2.2 = q at hdelete
  rw [hdelete] at hδ
  exact hδ.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
