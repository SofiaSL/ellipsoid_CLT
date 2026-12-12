import graph.core.forest_starts
import graph.clean.block_inverse_payload

/-!
# Actual canonical receiver continuation inside F/R paths

The orientation is chosen from an actual complete quotient-preserving graph
isomorphism. Consecutive canonical good R receivers have the same orientation
and consecutive F sources whenever neither source starts an F run. Direct
pairs move forward along the source run; reversed pairs move backward.

This is a local reconstruction theorem for actual overlaps. It does not
assume or assert a complete decoder, and does not charge all crossings to
ports or identify a common partner across the trace backbone.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

def pathLeftClass {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Quotient p.circle :=
  Quotient.mk p.circle ⟨i, (τ i).left⟩

def pathRightClass {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Quotient p.circle :=
  Quotient.mk p.circle ⟨i, (τ i).right⟩

def ReceiverDirectIso {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) : Prop :=
  ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape (Cactus.encode (ts j)).toShape,
    (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
    (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)

def ReceiverReversedIso {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) : Prop :=
  ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts j)).toShape.transpose,
    (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
    (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)

/-- True denotes the actual direct boundary orientation. The choice keeps
the complete quotient-consistent Fourier graph isomorphism. -/
noncomputable def canonicalReceiverOrientation {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) : Bool :=
  decide (ReceiverDirectIso ts p i (firstReuseReceiver ts d p h i))

theorem canonicalReceiverOrientation_iso {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i ∈ goodFirstPositions ts p) :
    (canonicalReceiverOrientation ts d p h i = true ∧
      ReceiverDirectIso ts p i (firstReuseReceiver ts d p h i)) ∨
    (canonicalReceiverOrientation ts d p h i = false ∧
      ReceiverReversedIso ts p i (firstReuseReceiver ts d p h i)) := by
  classical
  obtain ⟨hF, hg⟩ := (mem_goodFirstPositions ts p i).mp hi
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨hR, hcost, _⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hg
  have he := first_reuse_R_equal_cost_direct_or_reversed_iso
    ts d p h i (firstReuseReceiver ts d p h i) hij hF hR hmin hshare hcost
  by_cases hd : ReceiverDirectIso ts p i (firstReuseReceiver ts d p h i)
  · exact Or.inl ⟨by simp [canonicalReceiverOrientation, hd], hd⟩
  · exact Or.inr ⟨by simp [canonicalReceiverOrientation, hd],
      he.resolve_left hd⟩

theorem canonicalReceiverOrientation_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i ∈ goodFirstPositions ts p) :
    (canonicalReceiverOrientation ts d p h i = true ∧
      pathLeftClass p (firstReuseReceiver ts d p h i) = pathLeftClass p i ∧
      pathRightClass p (firstReuseReceiver ts d p h i) = pathRightClass p i) ∨
    (canonicalReceiverOrientation ts d p h i = false ∧
      pathLeftClass p (firstReuseReceiver ts d p h i) = pathRightClass p i ∧
      pathRightClass p (firstReuseReceiver ts d p h i) = pathLeftClass p i) := by
  rcases canonicalReceiverOrientation_iso ts d p h i hi with
    ⟨ho, e, _, hc⟩ | ⟨ho, e, _, hc⟩
  · refine Or.inl ⟨ho, ?_, ?_⟩
    · have hh := hc (Cactus.encode (ts i)).toShape.left
      rw [e.left] at hh
      exact hh
    · have hh := hc (Cactus.encode (ts i)).toShape.right
      rw [e.right] at hh
      exact hh
  · refine Or.inr ⟨ho, ?_, ?_⟩
    · have hh := hc (Cactus.encode (ts i)).toShape.right
      rw [e.right] at hh
      exact hh
    · have hh := hc (Cactus.encode (ts i)).toShape.left
      rw [e.left] at hh
      exact hh

private theorem path_adjacent_boundary {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : j.val = i.val + 1) :
    pathRightClass p i = pathLeftClass p j := by
  have hn : nextIndex i = j := by
    apply Fin.ext
    change (i.val + 1) % k = j.val
    rw [← hij, Nat.mod_eq_of_lt j.isLt]
  have hb := Quotient.sound (p.trace_boundary i)
  rw [hn] at hb
  exact hb

private theorem path_F_predecessor {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hF : FirstBlockStep p i)
    (hn : ¬FirstRunStart p i) :
    ∃ r : Fin k, i.val = r.val + 1 ∧ FirstBlockStep p r := by
  classical
  by_contra he
  apply hn
  refine ⟨hF, ?_⟩
  intro r hr hFr
  exact he ⟨r, hr, hFr⟩

private theorem path_F_right_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) (hF : FirstBlockStep p i) (hF' : FirstBlockStep p j)
    (hc : pathRightClass p i = pathRightClass p j) : i = j := by
  have he := congrArg (firstAppearance p.circle Sigma.fst) hc
  change circleFirst p ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
    circleFirst p ⟨j, (Cactus.encode (ts j)).toShape.right⟩ at he
  rw [hF.2 _ (Ne.symm (Cactus.encode (ts i)).boundary_distinct),
    hF'.2 _ (Ne.symm (Cactus.encode (ts j)).boundary_distinct)] at he
  exact he

private theorem path_F_left_injective_inside_runs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) (hF : FirstBlockStep p i) (hF' : FirstBlockStep p j)
    (hni : ¬FirstRunStart p i) (hnj : ¬FirstRunStart p j)
    (hc : pathLeftClass p i = pathLeftClass p j) : i = j := by
  obtain ⟨r, hr, hFr⟩ := path_F_predecessor p i hF hni
  obtain ⟨s, hs, hFs⟩ := path_F_predecessor p j hF' hnj
  have he := path_F_right_injective ts p r s hFr hFs
    ((path_adjacent_boundary p r i hr).trans
      (hc.trans (path_adjacent_boundary p s j hs).symm))
  apply Fin.ext
  have hv := congrArg Fin.val he
  omega

/-- A genuine local reconstruction step: consecutive actual canonical good
R receivers, away from F-path starts, force both the next source position
and the unchanged exact boundary orientation. No matching map is supplied
by the caller. -/
theorem canonicalReceiver_consecutive_continuation {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i i' : Fin k)
    (hi : i ∈ goodFirstPositions ts p) (hi' : i' ∈ goodFirstPositions ts p)
    (hni : ¬FirstRunStart p i) (hni' : ¬FirstRunStart p i')
    (hrr : (firstReuseReceiver ts d p h i').val =
      (firstReuseReceiver ts d p h i).val + 1) :
    canonicalReceiverOrientation ts d p h i = canonicalReceiverOrientation ts d p h i' ∧
      (if canonicalReceiverOrientation ts d p h i then i'.val = i.val + 1
        else i.val = i'.val + 1) := by
  have hF := ((mem_goodFirstPositions ts p i).mp hi).1
  have hF' := ((mem_goodFirstPositions ts p i').mp hi').1
  have hne : i ≠ i' := by
    intro he
    have hv : (firstReuseReceiver ts d p h i).val =
        (firstReuseReceiver ts d p h i).val + 1 := by simpa only [← he] using hrr
    omega
  have hb := path_adjacent_boundary p (firstReuseReceiver ts d p h i)
    (firstReuseReceiver ts d p h i') hrr
  rcases canonicalReceiverOrientation_boundary ts d p h i hi with
    ⟨ho, hl, hr⟩ | ⟨ho, hl, hr⟩
  · rcases canonicalReceiverOrientation_boundary ts d p h i' hi' with
      ⟨ho', hl', hr'⟩ | ⟨ho', hl', hr'⟩
    · have hc : pathRightClass p i = pathLeftClass p i' :=
        hr.symm.trans (hb.trans hl')
      obtain ⟨r, hri', hFr⟩ := path_F_predecessor p i' hF' hni'
      have he := (first_parent_forced_inside_run ts p i r i' hF hFr hri' hc).2
      exact ⟨by rw [ho, ho'], by simpa [ho] using he⟩
    · have hc : pathRightClass p i = pathRightClass p i' :=
        hr.symm.trans (hb.trans hl')
      exact False.elim (hne (path_F_right_injective ts p i i' hF hF' hc))
  · rcases canonicalReceiverOrientation_boundary ts d p h i' hi' with
      ⟨ho', hl', hr'⟩ | ⟨ho', hl', hr'⟩
    · have hc : pathLeftClass p i = pathLeftClass p i' :=
        hr.symm.trans (hb.trans hl')
      exact False.elim (hne (path_F_left_injective_inside_runs ts p i i' hF hF' hni hni' hc))
    · have hc : pathLeftClass p i = pathRightClass p i' :=
        hr.symm.trans (hb.trans hl')
      obtain ⟨r, hri, hFr⟩ := path_F_predecessor p i hF hni
      have he := (first_parent_forced_inside_run ts p i' r i hF' hFr hri hc.symm).2
      exact ⟨by rw [ho, ho'], by simpa [ho] using he⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof
