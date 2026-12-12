import graph.adjacent.peak_insertion
import graph.peak.deletion
import graph.block.peak_existence

/-!
# Nonadjacent peak gap

This module collects the following parts, each in its own section:

- `defect_backbone_transport`: Ordered F/R deletion for arbitrary nonzero overlap words
- `nonadjacent_peak_gap`: An actual intervening gap for a strict containing R receiver
-/

/-! ## `defect_backbone_transport` -/

section

/-!
# Ordered F/R deletion for arbitrary nonzero overlap words

The selector uses only the original F/R/S word and always takes its least
adjacent F/R peak. Actual ordered deletion preserves every retained step tag,
the complete S count, the exact dimension deficit, and the exact Gaussian
Hermite factor. No ideal-overlap or core-count assumption is used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Both step bits are retained: S is `(false,false)`. -/
noncomputable def blockFRWord {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fin k → Bool × Bool :=
  fun i => (decide (FirstBlockStep p i), decide (LastBlockStep p i))

/-- The least eligible adjacent peak depends only on the F/R/S word. -/
noncomputable def greedyFRPeak {n : ℕ} (word : Fin (n + 2) → Bool × Bool) :
    Option (Fin (n + 1)) := by
  classical
  let S := Finset.univ.filter (fun a : Fin (n + 1) =>
    (word a.castSucc).1 = true ∧ (word a.succ).2 = true)
  exact if h : S.Nonempty then some (S.min' h) else none

theorem greedyFRPeak_spec {n : ℕ} (word : Fin (n + 2) → Bool × Bool)
    (a : Fin (n + 1)) (ha : greedyFRPeak word = some a) :
    (word a.castSucc).1 = true ∧ (word a.succ).2 = true := by
  classical
  unfold greedyFRPeak at ha
  dsimp only at ha
  split_ifs at ha with hS
  · have heq := Option.some.inj ha
    have hm := Finset.min'_mem _ hS
    rw [heq] at hm
    exact (Finset.mem_filter.mp hm).2

theorem greedyFRPeak_none_iff {n : ℕ} (word : Fin (n + 2) → Bool × Bool) :
    greedyFRPeak word = none ↔
      ∀ a : Fin (n + 1), ¬((word a.castSucc).1 = true ∧ (word a.succ).2 = true) := by
  classical
  let S := Finset.univ.filter (fun a : Fin (n + 1) =>
    (word a.castSucc).1 = true ∧ (word a.succ).2 = true)
  constructor
  · intro hn a ha
    have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hh : greedyFRPeak word = some (S.min' hS) := by
      simp only [greedyFRPeak, S, dite_eq_left hS]
    rw [hn] at hh
    cases hh
  · intro h
    have hS : ¬S.Nonempty := by
      rintro ⟨a, ha⟩
      exact h a (Finset.mem_filter.mp ha).2
    simp only [greedyFRPeak, S, dite_eq_right hS]

theorem greedyFRPeak_actual_steps {n : ℕ}
    {τ : Fin (n + 2) → BipartiteShape} (p : TraceOverlapPattern τ)
    (a : Fin (n + 1)) (ha : greedyFRPeak (blockFRWord p) = some a) :
    FirstBlockStep p a.castSucc ∧ LastBlockStep p a.succ := by
  have hh := greedyFRPeak_spec (blockFRWord p) a ha
  simpa only [blockFRWord, decide_eq_true_eq] using hh

theorem deleteAdjacentPeak_middle_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) (r : Fin n) :
    MiddleBlockStep (p.deleteAdjacentPeak ts d h a hF hR) r ↔
      MiddleBlockStep p (adjacentSkip a r) := by
  simp only [MiddleBlockStep, deleteAdjacentPeak_first_iff,
    deleteAdjacentPeak_last_iff]

/-- The retained word is the original word with precisely the two peak
positions removed, including all S-step tags. -/
theorem blockFRWord_deleteAdjacentPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    blockFRWord (p.deleteAdjacentPeak ts d h a hF hR) =
      fun r => blockFRWord p (adjacentSkip a r) := by
  funext r
  apply Prod.ext
  · exact decide_eq_decide.mpr
      (deleteAdjacentPeak_first_iff ts d p h a hF hR r)
  · exact decide_eq_decide.mpr
      (deleteAdjacentPeak_last_iff ts d p h a hF hR r)

/-- No S block is lost: the removed positions are F and R, and every retained
position keeps its exact S status. -/
theorem middleStepCount_deleteAdjacentPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    middleStepCount (p.deleteAdjacentPeak ts d h a hF hR) = middleStepCount p := by
  classical
  let q := p.deleteAdjacentPeak ts d h a hF hR
  let F : {r : Fin n // MiddleBlockStep q r} →
      {t : Fin (n + 2) // MiddleBlockStep p t} :=
    fun r => ⟨adjacentSkip a r.val,
      (deleteAdjacentPeak_middle_iff ts d p h a hF hR r.val).mp r.property⟩
  have hFinj : Function.Injective F := by
    intro r s hrs
    apply Subtype.ext
    exact (adjacentSkip_strictMono a).injective (congrArg Subtype.val hrs)
  have hFsurj : Function.Surjective F := by
    intro t
    have hs : t.val ≠ a.castSucc := by
      intro ht
      exact t.property.1 (by simpa only [ht] using hF)
    have ht : t.val ≠ a.succ := by
      intro ht
      exact t.property.2 (by simpa only [ht] using hR)
    obtain ⟨r, hr⟩ := adjacentSkip_cover a t.val hs ht
    have hrS : MiddleBlockStep q r :=
      (deleteAdjacentPeak_middle_iff ts d p h a hF hR r).mpr
        (by simpa only [hr] using t.property)
    exact ⟨⟨r, hrS⟩, Subtype.ext hr⟩
  have hc := Fintype.card_congr (Equiv.ofBijective F ⟨hFinj, hFsurj⟩)
  simpa only [middleStepCount, Fintype.card_subtype] using hc

/-- Ordered deletion contracts the actual Gaussian overlap by exactly the
removed source graph's Hermite norm. Finite injective-label weights are not
claimed to factor exactly. -/
theorem overlapMoment_deleteAdjacentPeak_factorization {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    overlapMoment d p = overlapMoment d (p.deleteAdjacentPeak ts d h a hF hR) *
      (Cactus.encode (ts a.castSucc)).toShape.hermiteNorm d := by
  let e := peakRotation a.castSucc
  let q := p.reindex e (peakRotation_nextIndex a.castSucc)
  let qs := fun t => ts (e t)
  have hq : overlapMoment d q ≠ 0 := by
    simpa only [q, overlapMoment_reindex] using h
  obtain ⟨hqF, hqR⟩ := peakRotation_final_steps ts d p h a.castSucc a.succ rfl hF hR
  have hf := overlapMoment_deleteFinalPeak_factorization qs d q hq hqF hqR
  have hs : qs (finalPeakSource n) = ts a.castSucc := by
    dsimp [qs, e]
    change ts ((peakRotation a.castSucc) (Fin.last n).castSucc) = ts a.castSucc
    rw [peakRotation_penultimate]
  rw [hs] at hf
  change overlapMoment d q =
    overlapMoment d (p.rotatedFinalDeletion ts d h a hF hR) *
      (Cactus.encode (ts a.castSucc)).toShape.hermiteNorm d at hf
  rw [show overlapMoment d q = overlapMoment d p by
    exact overlapMoment_reindex d p e (peakRotation_nextIndex a.castSucc),
    ← overlapMoment_deleteAdjacentPeak_eq_rotatedFinal hn ts d p h a hF hR] at hf
  exact hf

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `nonadjacent_peak_gap` -/

section

/-!
# An actual intervening gap for a strict containing R receiver

An interval containing only F/R blocks reduces by ordered peak deletion.
If its F source and R receiver share a square, the resulting adjacent peak
is a complete reversed graph isomorphism preserving their actual quotient
classes. Thus failure of that complete identification forces an intervening
S step. This existence result does not assert a coefficient-load bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Complete reversed identification of two blocks inside the actual overlap. -/
def QuotientReversedIso {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (i j : Fin k) : Prop :=
  ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts j)).toShape.transpose,
    (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
    (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)

private theorem interval_first_nonF {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hclean : ∀ s, i < s → s < j → FirstBlockStep p s ∨ LastBlockStep p s) :
    ∃ u r, i ≤ u ∧ r ≤ j ∧ r.val = u.val + 1 ∧
      FirstBlockStep p u ∧ LastBlockStep p r := by
  classical
  let T := Finset.univ.filter fun r => i < r ∧ r ≤ j ∧ ¬FirstBlockStep p r
  have hjT : j ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, le_rfl, ?_⟩
    intro hf
    exact encoded_first_last_disjoint ts d p h j ⟨hf, hR⟩
  have hT : T.Nonempty := ⟨j, hjT⟩
  let r := T.min' hT
  have hr := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  let u : Fin k := ⟨r.val - 1, by have := r.isLt; have : i.val < r.val := hr.1; omega⟩
  have hu : i ≤ u := by change i.val ≤ r.val - 1; have : i.val < r.val := hr.1; omega
  have hur : r.val = u.val + 1 := by dsimp [u]; have : i.val < r.val := hr.1; omega
  have huF : FirstBlockStep p u := by
    by_cases hui : u = i
    · simpa only [hui] using hF
    · by_contra hnu
      have hiu : i < u := lt_of_le_of_ne hu (Ne.symm hui)
      have huj : u ≤ j := by
        have : r.val ≤ j.val := hr.2.1
        change r.val - 1 ≤ j.val
        omega
      have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, huj, hnu⟩
      have hmin := Finset.min'_le T u huT
      have hmin' : r.val ≤ u.val := hmin
      omega
  have hrR : LastBlockStep p r := by
    by_cases hrj : r = j
    · simpa only [hrj] using hR
    · exact (hclean r hr.1 (lt_of_le_of_ne hr.2.1 hrj)).resolve_left hr.2.2
  exact ⟨u, r, hu, hr.2.1, hur, huF, hrR⟩

/-- Without an intervening S step, any shared source square identifies the
entire F source with its R receiver, including actual Fourier indices and
quotient classes. No zero-deficit or first-coordinate-reuse premise is used. -/
theorem interval_noS_reversed_iso {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hshare : ∃ b : Fin (Cactus.encode (ts i)).toShape.squares,
      ∃ c : Fin (Cactus.encode (ts j)).toShape.squares,
        Quotient.mk p.square ⟨j, c⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hclean : ∀ s, i < s → s < j → FirstBlockStep p s ∨ LastBlockStep p s) :
    QuotientReversedIso ts p i j := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk2 : 2 ≤ k := by
      have hi := i.isLt
      have hj := j.isLt
      have hij' : i.val < j.val := hij
      omega
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    obtain ⟨u, r, hiu, hrj, hur, huF, hrR⟩ :=
      interval_first_nonF ts d p h i j hij hF hR hclean
    obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h u r hur huF hrR
    have hno_source_removed : i = u → j = r := by
      intro hi
      subst i
      obtain ⟨b, c, hbc⟩ := hshare
      rcases adjacent_F_R_square_exclusive p u r hur huF hrR b (iso.square b)
        (hsq b) j c hbc with hju | hjr
      · exact False.elim ((ne_of_lt hij) hju.symm)
      · exact hjr
    have hno_target_late : r = j → u = i := by
      intro hr
      subst r
      obtain ⟨b, c, hbc⟩ := hshare
      let a := iso.square.symm c
      have hac : Quotient.mk p.square ⟨j, c⟩ = Quotient.mk p.square ⟨u, a⟩ := by
        have hc := congrArg
          (fun z : Fin (Cactus.encode (ts j)).toShape.squares => Quotient.mk p.square ⟨j, z⟩)
          (iso.square.apply_symm_apply c)
        exact hc.symm.trans (hsq (iso.square.symm c))
      rcases adjacent_F_R_square_exclusive p u j hur huF hrR a c hac i b
        (hbc.symm.trans hac) with hiu | hij'
      · exact hiu.symm
      · exact False.elim ((ne_of_lt hij) hij')
    by_cases hrjEq : r = j
    · have hui := hno_target_late hrjEq
      subst r
      subst u
      exact adjacent_F_R_reversed_iso ts d p h i j hur huF hrR
    · have hir : i < u := by
        apply lt_of_le_of_ne hiu
        intro hi
        exact hrjEq (hno_source_removed hi).symm
      have hrjLt : r < j := lt_of_le_of_ne hrj hrjEq
      have hurLt : u < r := by change u.val < r.val; omega
      let a : Fin (n + 1) := ⟨u.val, by have := r.isLt; omega⟩
      have has : a.castSucc = u := Fin.ext rfl
      have hat : a.succ = r := Fin.ext hur.symm
      have haF : FirstBlockStep p a.castSucc := by simpa only [has] using huF
      have haR : LastBlockStep p a.succ := by simpa only [hat] using hrR
      have his : i ≠ a.castSucc := by rw [has]; exact ne_of_lt hir
      have hit : i ≠ a.succ := by rw [hat]; exact ne_of_lt (hir.trans hurLt)
      have hjs : j ≠ a.castSucc := by rw [has]; exact (ne_of_lt (hurLt.trans hrjLt)).symm
      have hjt : j ≠ a.succ := by rw [hat]; exact (ne_of_lt hrjLt).symm
      obtain ⟨i', hi'⟩ := adjacentSkip_cover a i his hit
      obtain ⟨j', hj'⟩ := adjacentSkip_cover a j hjs hjt
      let qs := fun t : Fin n => ts (adjacentSkip a t)
      let q := p.deleteAdjacentPeak ts d h a haF haR
      have hn : 0 < n := by have := i'.isLt; omega
      have hq : overlapMoment d q ≠ 0 :=
        overlapMoment_deleteAdjacentPeak_ne_zero hn ts d p h a haF haR
      have hiF : FirstBlockStep q i' := by
        apply (deleteAdjacentPeak_first_iff ts d p h a haF haR i').mpr
        simpa only [hi'] using hF
      have hjR : LastBlockStep q j' := by
        apply (deleteAdjacentPeak_last_iff ts d p h a haF haR j').mpr
        simpa only [hj'] using hR
      have hskipij : adjacentSkip a i' < adjacentSkip a j' := by
        simpa only [hi', hj'] using hij
      have hij' : i' < j' := (adjacentSkip_strictMono a).lt_iff_lt.mp hskipij
      have hshareRetained : ∃ b : Fin (Cactus.encode (qs i')).toShape.squares,
          ∃ c : Fin (Cactus.encode (qs j')).toShape.squares,
            Quotient.mk p.square ⟨adjacentSkip a j', c⟩ =
              Quotient.mk p.square ⟨adjacentSkip a i', b⟩ := by
        let Share : Fin (n + 2) → Fin (n + 2) → Prop := fun v w =>
          ∃ b : Fin (Cactus.encode (ts v)).toShape.squares,
            ∃ c : Fin (Cactus.encode (ts w)).toShape.squares,
              Quotient.mk p.square ⟨w, c⟩ = Quotient.mk p.square ⟨v, b⟩
        have heq : Share (adjacentSkip a i') (adjacentSkip a j') = Share i j :=
          congrArg₂ Share hi' hj'
        exact Eq.mpr heq hshare
      have hshare' : ∃ b : Fin (Cactus.encode (qs i')).toShape.squares,
          ∃ c : Fin (Cactus.encode (qs j')).toShape.squares,
            Quotient.mk q.square ⟨j', c⟩ = Quotient.mk q.square ⟨i', b⟩ := by
        obtain ⟨b, c, hbc⟩ := hshareRetained
        refine ⟨b, c, Quotient.sound ?_⟩
        change p.square.r ⟨adjacentSkip a j', c⟩ ⟨adjacentSkip a i', b⟩
        exact Quotient.exact hbc
      have hclean' : ∀ s, i' < s → s < j' → FirstBlockStep q s ∨ LastBlockStep q s := by
        intro s his hsj
        have hisOld : i < adjacentSkip a s := by
          simpa only [hi'] using (adjacentSkip_strictMono a) his
        have hsjOld : adjacentSkip a s < j := by
          simpa only [hj'] using (adjacentSkip_strictMono a) hsj
        rcases hclean (adjacentSkip a s) hisOld hsjOld with hs | hs
        · exact Or.inl ((deleteAdjacentPeak_first_iff ts d p h a haF haR s).mpr hs)
        · exact Or.inr ((deleteAdjacentPeak_last_iff ts d p h a haF haR s).mpr hs)
      obtain ⟨e, heS, heC⟩ := ih n (by omega) qs q hq i' j' hij' hiF hjR hshare' hclean'
      have hresult : QuotientReversedIso ts p (adjacentSkip a i') (adjacentSkip a j') := by
        refine ⟨e, ?_, ?_⟩
        · intro b
          have hr := Quotient.exact (heS b)
          change p.square.r ⟨adjacentSkip a j', e.square b⟩ ⟨adjacentSkip a i', b⟩ at hr
          exact Quotient.sound hr
        · intro c
          have hr := Quotient.exact (heC c)
          change p.circle.r ⟨adjacentSkip a j', e.circle c⟩ ⟨adjacentSkip a i', c⟩ at hr
          exact Quotient.sound hr
      simpa only [hi', hj'] using hresult

/-- A genuinely different R receiver has an actual intervening S step and
its checked weighted middle separator. This is an existence charge only;
no claim about source-load capacity is made. -/
theorem nonisomorphic_R_receiver_has_intervening_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hshare : ∃ b : Fin (Cactus.encode (ts i)).toShape.squares,
      ∃ c : Fin (Cactus.encode (ts j)).toShape.squares,
        Quotient.mk p.square ⟨j, c⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hne : ¬QuotientReversedIso ts p i j) :
    ∃ s, i < s ∧ s < j ∧ MiddleBlockStep p s ∧
      2 * (middleSquares p s).card + (middleCircles p s).card ≥ 2 := by
  classical
  have hex : ∃ s, i < s ∧ s < j ∧ MiddleBlockStep p s := by
    by_contra hn
    apply hne
    apply interval_noS_reversed_iso ts d p h i j hij hF hR hshare
    intro s his hsj
    rcases blockStep_trichotomy p s with hs | hs | hs
    · exact Or.inl hs
    · exact Or.inr hs
    · exact False.elim (hn ⟨s, his, hsj, hs⟩)
  obtain ⟨s, his, hsj, hs⟩ := hex
  exact ⟨s, his, hsj, hs, encoded_S_step_weighted_middle_separator ts d p h s hs⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
