import graph.middle.gap_budget

/-!
# Nonideal source budget

This module collects the following parts, each in its own section:

- `strict_r_tickets`: Actual source tickets at strict larger R first-reuse receivers
- `nonideal_source_budget`: A global budget for exceptional first-reuse coefficient sources
-/

/-! ## `strict_r_tickets` -/

section

/-!
# Actual source tickets at strict larger R first-reuse receivers

Each source in the finite set below supplies its real first-reuse receiver.
The last-gap charge is constructed from that receiver and is not an input to
the count. Distinct sources are paid by distinct first-square values within
a receiver, while distinct receivers are paid by actual S-middle last values.
Full containment of the source is unnecessary for this stronger statement.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- An F source whose first later active-coordinate reuse is a strictly
larger R block. All conditions describe the actual overlap pattern. -/
def StrictRFirstReuse {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i j : Fin k) : Prop :=
  FirstBlockStep p i ∧ LastBlockStep p j ∧ i < j ∧ NoIntermediateReuse p i j ∧
    (∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j) ∧ (ts i).cost < (ts j).cost

/-- Only the actual receiving-square budget is used in the source filter. -/
noncomputable def strictRFirstReuseSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) (D : ℕ) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ j, StrictRFirstReuse ts p i j ∧
    (Cactus.encode (ts j)).toShape.squares ≤ D)

/-- Choose a receiver only for actual members. The outside value does not
require a distinguished element of the possibly empty block index type. -/
noncomputable def strictRFirstReuseReceiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) (D : ℕ)
    (i : Fin k) : Fin k :=
  if hi : i ∈ strictRFirstReuseSources ts p D then
    ((Finset.mem_filter.mp hi).2).choose else i

theorem strictRFirstReuseReceiver_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) (D : ℕ)
    (i : Fin k) (hi : i ∈ strictRFirstReuseSources ts p D) :
    StrictRFirstReuse ts p i (strictRFirstReuseReceiver ts p D i) ∧
      (Cactus.encode (ts (strictRFirstReuseReceiver ts p D i))).toShape.squares ≤ D := by
  unfold strictRFirstReuseReceiver
  simp only [dite_eq_left hi]
  exact ((Finset.mem_filter.mp hi).2).choose_spec

/-- The complete actual source family has at most `4D` tickets per integer
dimension deficit. No receiver assignment, gap assignment, or decoder is
assumed by the caller. This does not assert a weighted moment estimate. -/
theorem strictRFirstReuseSources_card_le_four_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (D : ℕ) :
    ((strictRFirstReuseSources ts p D).card : ℤ) ≤
      4 * (D : ℤ) * dimensionDeficit ts p := by
  classical
  let sources := strictRFirstReuseSources ts p D
  let receiver := strictRFirstReuseReceiver ts p D
  let targets := sources.image receiver
  refine lastGap_source_tickets_le ts d p h sources targets receiver ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  · intro i hi
    obtain ⟨hF, _, _, _, hshare, _⟩ := (strictRFirstReuseReceiver_spec ts p D i hi).1
    exact ⟨hF, hshare⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (strictRFirstReuseReceiver_spec ts p D i hi).2
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hF, hR, hij, hmin, hshare, hcost⟩ := (strictRFirstReuseReceiver_spec ts p D i hi).1
    obtain ⟨s, _, _, hS, hgap⟩ :=
      strict_size_R_receiver_has_last_gap ts d p h i (receiver i) hF hR hij hmin hshare hcost
    exact ⟨s, hS, hgap⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `nonideal_source_budget` -/

section

/-!
# A global budget for exceptional first-reuse coefficient sources

Non-R receivers are actual S steps and each receives at most its square
count in distinct first-source tickets. Strict larger R receivers use the
last-gap tickets. Their union has at most six receiving-square budgets per
integer dimension deficit. This counts actual source positions; the
variance-weighted high-moment reconstruction remains a separate problem.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def nonRReuseSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => FirstBlockStep p i ∧ ∃ j, i < j ∧
    ¬LastBlockStep p j ∧ ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j)

noncomputable def nonRReuseReceiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i : Fin k) : Fin k :=
  if hi : i ∈ nonRReuseSources ts p then
    (Finset.mem_filter.mp hi).2.2.choose else i

theorem nonRReuseReceiver_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i : Fin k) (hi : i ∈ nonRReuseSources ts p) :
    FirstBlockStep p i ∧ i < nonRReuseReceiver ts p i ∧
      ¬LastBlockStep p (nonRReuseReceiver ts p i) ∧
      ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
        CoordinateReusedAt p i b e (nonRReuseReceiver ts p i) := by
  unfold nonRReuseReceiver
  simp only [dite_eq_left hi]
  exact ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.choose_spec⟩

/-- All F sources entering any later non-R block have the actual S-step
budget. No choice of a first-reuse map is needed as an assumption. -/
theorem nonRReuseSources_card_le_two_deficit {k D : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hsize : ∀ j, (Cactus.encode (ts j)).toShape.squares ≤ D) :
    ((nonRReuseSources ts p).card : ℤ) ≤
      2 * (D : ℤ) * dimensionDeficit ts p := by
  classical
  let sources := nonRReuseSources ts p
  let receiver := nonRReuseReceiver ts p
  let targets := sources.image receiver
  have htarget : ∀ i ∈ sources, receiver i ∈ targets := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hlocal (j : Fin k) (hj : j ∈ targets) :
      (sources.filter (fun i => receiver i = j)).card ≤ D := by
    apply le_trans (firstSquareCharge_count p j
      (sources.filter (fun i => receiver i = j)) ?_) (hsize j)
    intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_filter.mp hi
    change nonRReuseReceiver ts p i = j at hij
    obtain ⟨hF, _, _, hshare⟩ := nonRReuseReceiver_spec ts p i his
    apply firstSquareCharge_of_shared_F p i j hF
    simpa only [hij] using hshare
  have htargetS : ∀ j ∈ targets, MiddleBlockStep p j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hF, hij, hnotR, hshare⟩ := nonRReuseReceiver_spec ts p i hi
    exact ⟨firstSquareCharge_not_F p i (receiver i) hij
      (firstSquareCharge_of_shared_F p i (receiver i) hF hshare), hnotR⟩
  have htargetsNat : targets.card ≤ middleStepCount p := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htargetS j hj⟩
  have hsourcesNat : sources.card ≤ D * targets.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := receiver) htarget]
    calc
      _ ≤ ∑ j ∈ targets, D := Finset.sum_le_sum hlocal
      _ = _ := by simp [Nat.mul_comm]
  have hsources : (sources.card : ℤ) ≤ (D : ℤ) * (targets.card : ℤ) := by
    exact_mod_cast hsourcesNat
  have htargets : (targets.card : ℤ) ≤ middleStepCount p := by
    exact_mod_cast htargetsNat
  have hgap := middleStepCount_le_twice_deficit ts d p h
  have hmul := mul_le_mul_of_nonneg_left (htargets.trans hgap)
    (Nat.cast_nonneg D : (0 : ℤ) ≤ D)
  nlinarith [hmul]

/-- A genuine first-reuse source is exceptional if the receiver is not R,
or if an R receiver is strictly larger. Other first-reuse cases are kept
outside this ticket count for the variance-pairing argument. -/
noncomputable def exceptionalFirstReuseSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => FirstBlockStep p i ∧ ∃ j, i < j ∧
    NoIntermediateReuse p i j ∧
    (∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j) ∧
    (¬LastBlockStep p j ∨ (ts i).cost < (ts j).cost))

/-- The two real source-ticket families fit in a uniform deficit budget. -/
theorem exceptionalFirstReuseSources_card_le_six_deficit {k D : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hsize : ∀ j, (Cactus.encode (ts j)).toShape.squares ≤ D) :
    ((exceptionalFirstReuseSources ts p).card : ℤ) ≤
      6 * (D : ℤ) * dimensionDeficit ts p := by
  classical
  have hsub : exceptionalFirstReuseSources ts p ⊆
      nonRReuseSources ts p ∪ strictRFirstReuseSources ts p D := by
    intro i hi
    obtain ⟨hF, j, hij, hmin, hshare, hbad⟩ := (Finset.mem_filter.mp hi).2
    by_cases hR : LastBlockStep p j
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, j, ⟨hF, hR, hij, hmin, hshare,
        hbad.resolve_left (not_not.mpr hR)⟩, hsize j⟩
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hF, j, hij, hR, hshare⟩
  have hcard : (exceptionalFirstReuseSources ts p).card ≤
      (nonRReuseSources ts p).card + (strictRFirstReuseSources ts p D).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardInt : ((exceptionalFirstReuseSources ts p).card : ℤ) ≤
      ((nonRReuseSources ts p).card : ℤ) + ((strictRFirstReuseSources ts p D).card : ℤ) := by
    exact_mod_cast hcard
  have hnonR := nonRReuseSources_card_le_two_deficit ts d p h hsize
  have hstrict := strictRFirstReuseSources_card_le_four_deficit ts d p h D
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
