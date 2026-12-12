import graph.greedy.peak_word_code

/-!
# Actual F-path starts in the residual core

Inside an F run, the incoming boundary is the preceding F block's new
outgoing boundary. Its actual first appearance determines that predecessor
uniquely. In a word with no adjacent F/R, every completed F run exits at S,
so there are at most S-count plus one freely starting F paths. Applied to
the actual greedy core this is at most twice the original deficit plus one.

This counts actual path starts, not crossing pairs. It does not reconstruct
R receivers or assert a complete weighted overlap decoder.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- An actual F block with no immediately preceding F block. -/
def FirstRunStart {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  FirstBlockStep p i ∧
    ∀ r : Fin k, i.val = r.val + 1 → ¬FirstBlockStep p r

noncomputable def coreFRunStarts {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (FirstRunStart p)

/-- An actual R block with no immediately preceding R block. -/
def LastRunStart {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Prop :=
  LastBlockStep p i ∧
    ∀ r : Fin k, i.val = r.val + 1 → ¬LastBlockStep p r

noncomputable def coreRRunStarts {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (LastRunStart p)

/-- The actual quotient boundary fixes every parent pointer inside an F run.
An incoming boundary equal to an F source's new outgoing boundary can have
no other immediately preceding F block. -/
theorem first_parent_forced_inside_run {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i r t : Fin k) (hFi : FirstBlockStep p i) (hFr : FirstBlockStep p r)
    (hrt : t.val = r.val + 1)
    (hc : Quotient.mk p.circle ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
      Quotient.mk p.circle ⟨t, (Cactus.encode (ts t)).toShape.left⟩) :
    r = i ∧ t.val = i.val + 1 := by
  have hn : nextIndex r = t := by
    apply Fin.ext
    change (r.val + 1) % k = t.val
    rw [← hrt, Nat.mod_eq_of_lt t.isLt]
  have hb := Quotient.sound (p.trace_boundary r)
  rw [hn] at hb
  have he := congrArg (firstAppearance p.circle Sigma.fst) (hc.trans hb.symm)
  change circleFirst p ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
    circleFirst p ⟨r, (Cactus.encode (ts r)).toShape.right⟩ at he
  rw [hFi.2 _ (Ne.symm (Cactus.encode (ts i)).boundary_distinct),
    hFr.2 _ (Ne.symm (Cactus.encode (ts r)).boundary_distinct)] at he
  exact ⟨he.symm, by simpa only [he] using hrt⟩

private theorem firstRunExit_exists {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (hNo : NoAdjacentFR p)
    (i : Fin k) (hFi : FirstBlockStep p i) :
    ∃ o : Option {s : Fin k // MiddleBlockStep p s},
      (∀ s, o = some s → i < s.val) ∧
      (∀ j, i < j → ¬FirstBlockStep p j →
        ∃ s, o = some s ∧ s.val ≤ j) := by
  classical
  let T := Finset.univ.filter (fun j : Fin k => i < j ∧ ¬FirstBlockStep p j)
  by_cases hT : T.Nonempty
  · let s := T.min' hT
    have hs := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    let r : Fin k := ⟨s.val - 1, by
      have hi : i.val < s.val := hs.1
      have := s.isLt
      omega⟩
    have hir : i ≤ r := by
      have hi : i.val < s.val := hs.1
      change i.val ≤ s.val - 1
      omega
    have hrs : s.val = r.val + 1 := by
      have hi : i.val < s.val := hs.1
      dsimp [r]
      omega
    have hrF : FirstBlockStep p r := by
      by_cases hri : r = i
      · simpa only [hri] using hFi
      · by_contra hn
        have hir' : i < r := lt_of_le_of_ne hir (Ne.symm hri)
        have hrT : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir', hn⟩
        have hmin : s ≤ r := Finset.min'_le T r hrT
        have hmin' : s.val ≤ r.val := hmin
        omega
    have hsS : MiddleBlockStep p s := by
      refine ⟨hs.2, ?_⟩
      intro hsR
      exact hNo r s hrs ⟨hrF, hsR⟩
    refine ⟨some ⟨s, hsS⟩, ?_, ?_⟩
    · intro u hu
      have heq := Option.some.inj hu
      simpa only [← heq] using hs.1
    · intro j hij hj
      refine ⟨⟨s, hsS⟩, rfl, ?_⟩
      exact Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hj⟩)
  · refine ⟨none, ?_, ?_⟩
    · intro s hs
      cases hs
    · intro j hij hj
      exact False.elim (hT ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hj⟩⟩)

/-- Distinct F-run starts exit at distinct actual S blocks; the one terminal
F run uses the `none` exit. This is an actual injection, not an assumed
capacity certificate. -/
theorem coreFRunStarts_card_le_middle_add_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (hNo : NoAdjacentFR p) :
    (coreFRunStarts p).card ≤ middleStepCount p + 1 := by
  classical
  choose E hE using fun i : {i : Fin k // FirstRunStart p i} =>
    firstRunExit_exists p hNo i.val i.property.1
  have hordered : ∀ i j : {i : Fin k // FirstRunStart p i},
      i.val < j.val → E i ≠ E j := by
    intro i j hij heq
    let r : Fin k := ⟨j.val.val - 1, by
      have hi : i.val.val < j.val.val := hij
      have := j.val.isLt
      omega⟩
    have hrj : j.val.val = r.val + 1 := by
      have hi : i.val.val < j.val.val := hij
      dsimp [r]
      omega
    have hrNF : ¬FirstBlockStep p r := j.property.2 r hrj
    have hir : i.val < r := by
      have hi : i.val.val < j.val.val := hij
      have hle : i.val ≤ r := by change i.val.val ≤ j.val.val - 1; omega
      apply lt_of_le_of_ne hle
      intro he
      exact hrNF (by simpa only [← he] using i.property.1)
    obtain ⟨s, hs, hsr⟩ := (hE i).2 r hir hrNF
    have hjs : j.val < s.val := (hE j).1 s (heq.symm.trans hs)
    have hrjLt : r < j.val := by change r.val < j.val.val; omega
    exact (not_lt_of_ge (hsr.trans hrjLt.le)) hjs
  have hEinj : Function.Injective E := by
    intro i j heq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hordered i j hij heq
    · exact hordered j i hji heq.symm
  have hc := Fintype.card_le_of_injective E hEinj
  simpa only [coreFRunStarts, middleStepCount, Fintype.card_option,
    Fintype.card_subtype] using hc

private theorem lastRunEntry_exists {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (hNo : NoAdjacentFR p)
    (i : Fin k) (hi : LastRunStart p i) :
    ∃ o : Option {s : Fin k // MiddleBlockStep p s},
      (o = none → i.val = 0) ∧
      (∀ s, o = some s → i.val = s.val.val + 1) := by
  classical
  by_cases hi0 : i.val = 0
  · refine ⟨none, fun _ => hi0, ?_⟩
    intro s hs
    cases hs
  · let r : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hr : i.val = r.val + 1 := by dsimp [r]; omega
    have hrS : MiddleBlockStep p r := by
      refine ⟨?_, hi.2 r hr⟩
      intro hrF
      exact hNo r i hr ⟨hrF, hi.1⟩
    refine ⟨some ⟨r, hrS⟩, ?_, ?_⟩
    · intro hs
      cases hs
    · intro s hs
      have heq := Option.some.inj hs
      simpa only [← heq] using hr

/-- In a word with no adjacent F/R, each R run after the initial position
begins immediately after an actual S block. These predecessor charges are
injective. -/
theorem coreRRunStarts_card_le_middle_add_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (hNo : NoAdjacentFR p) :
    (coreRRunStarts p).card ≤ middleStepCount p + 1 := by
  classical
  choose E hE using fun i : {i : Fin k // LastRunStart p i} =>
    lastRunEntry_exists p hNo i.val i.property
  have hEinj : Function.Injective E := by
    intro i j heq
    apply Subtype.ext
    apply Fin.ext
    cases ho : E i with
    | none =>
        exact ((hE i).1 ho).trans ((hE j).1 (heq.symm.trans ho)).symm
    | some s =>
        exact ((hE i).2 s ho).trans ((hE j).2 s (heq.symm.trans ho)).symm
  have hc := Fintype.card_le_of_injective E hEinj
  simpa only [coreRRunStarts, middleStepCount, Fintype.card_option,
    Fintype.card_subtype] using hc

private theorem coreFRunStarts_card_le_one_of_small {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (hk : k ≤ 2) :
    (coreFRunStarts p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hiS := (Finset.mem_filter.mp hi).2
  have hjS := (Finset.mem_filter.mp hj).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have he : j.val = i.val + 1 := by
      have hi := i.isLt
      have hj := j.isLt
      have hh : i.val < j.val := hij
      omega
    exact hjS.2 i he hiS.1
  · have he : i.val = j.val + 1 := by
      have hi := i.isLt
      have hj := j.isLt
      have hh : j.val < i.val := hji
      omega
    exact hiS.2 j he hjS.1

private theorem coreRRunStarts_card_le_one_of_small {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (hk : k ≤ 2) :
    (coreRRunStarts p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hiS := (Finset.mem_filter.mp hi).2
  have hjS := (Finset.mem_filter.mp hj).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have he : j.val = i.val + 1 := by
      have hi := i.isLt
      have hj := j.isLt
      have hh : i.val < j.val := hij
      omega
    exact hjS.2 i he hiS.1
  · have he : i.val = j.val + 1 := by
      have hi := i.isLt
      have hj := j.isLt
      have hh : j.val < i.val := hji
      omega
    exact hiS.2 j he hjS.1

/-- The actual greedy reduction leaves at most the original number of S
steps plus one F-path starts, including its genuine two-block terminal case. -/
theorem greedyActualPeakCore_FRunStarts_card_le_middle_add_one {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (coreFRunStarts (greedyActualPeakCore d k ts p h).pattern).card ≤
      middleStepCount p + 1 := by
  let r := greedyActualPeakCore d k ts p h
  rcases r.terminal with hsmall | hNo
  · exact (coreFRunStarts_card_le_one_of_small r.pattern hsmall).trans (by omega)
  · have hc := coreFRunStarts_card_le_middle_add_one r.pattern hNo
    simpa only [r.middle_count_eq] using hc

/-- Only deficit-dependent F-path starts remain freely positioned in the
actual core. Receiver reconstruction and coefficient allocation are separate. -/
theorem greedyActualPeakCore_FRunStarts_card_le_twice_deficit_add_one {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((coreFRunStarts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
      2 * dimensionDeficit ts p + 1 := by
  have hc : ((coreFRunStarts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
      (middleStepCount p : ℤ) + 1 := by
    exact_mod_cast greedyActualPeakCore_FRunStarts_card_le_middle_add_one ts d p h
  have hs := middleStepCount_le_twice_deficit ts d p h
  omega

/-- The same actual core has at most the original S count plus one R runs. -/
theorem greedyActualPeakCore_RRunStarts_card_le_middle_add_one {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (coreRRunStarts (greedyActualPeakCore d k ts p h).pattern).card ≤
      middleStepCount p + 1 := by
  let r := greedyActualPeakCore d k ts p h
  rcases r.terminal with hsmall | hNo
  · exact (coreRRunStarts_card_le_one_of_small r.pattern hsmall).trans (by omega)
  · have hc := coreRRunStarts_card_le_middle_add_one r.pattern hNo
    simpa only [r.middle_count_eq] using hc

theorem greedyActualPeakCore_RRunStarts_card_le_twice_deficit_add_one {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((coreRRunStarts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
      2 * dimensionDeficit ts p + 1 := by
  have hc : ((coreRRunStarts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
      (middleStepCount p : ℤ) + 1 := by
    exact_mod_cast greedyActualPeakCore_RRunStarts_card_le_middle_add_one ts d p h
  have hs := middleStepCount_le_twice_deficit ts d p h
  omega

/-- Both kinds of path starts together have a deficit-only budget. -/
theorem greedyActualPeakCore_FRRunStarts_card_le_four_deficit_add_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((coreFRunStarts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) +
      (coreRRunStarts (greedyActualPeakCore d k ts p h).pattern).card ≤
      4 * dimensionDeficit ts p + 2 := by
  have hF := greedyActualPeakCore_FRunStarts_card_le_twice_deficit_add_one ts d p h
  have hR := greedyActualPeakCore_RRunStarts_card_le_twice_deficit_add_one ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof
