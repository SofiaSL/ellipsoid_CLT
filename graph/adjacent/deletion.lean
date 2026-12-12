import graph.block.peak_existence

/-!
# Deletion

This module collects the following parts, each in its own section:

- `deletion`: Order-preserving deletion of an actual adjacent F/R peak
- `deletion_steps`: Retained F/R status under order-preserving peak deletion
-/

/-! ## `deletion` -/

section

/-!
# Order-preserving deletion of an actual adjacent F/R peak

The increasing skip map removes the two selected positions while retaining the
original linear order. At the single new trace boundary, the actual reversed
peak boundary closes the gap.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Skip adjacent positions `a` and `a+1`, preserving the order of all others. -/
def adjacentSkip {n : ℕ} (a : Fin (n + 1)) (r : Fin n) : Fin (n + 2) :=
  ⟨if r.val < a.val then r.val else r.val + 2, by
    have hr := r.isLt
    split_ifs <;> omega⟩

theorem adjacentSkip_strictMono {n : ℕ} (a : Fin (n + 1)) : StrictMono (adjacentSkip a) := by
  intro r s hrs
  have hlt : r.val < s.val := hrs
  change (if r.val < a.val then r.val else r.val + 2) <
    (if s.val < a.val then s.val else s.val + 2)
  split_ifs <;> omega

theorem adjacentSkip_le_iff {n : ℕ} (a : Fin (n + 1)) (r s : Fin n) :
    adjacentSkip a r ≤ adjacentSkip a s ↔ r ≤ s :=
  (adjacentSkip_strictMono a).le_iff_le

theorem adjacentSkip_ne_source {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    adjacentSkip a r ≠ a.castSucc := by
  intro heq
  have hv := congrArg Fin.val heq
  change (if r.val < a.val then r.val else r.val + 2) = a.val at hv
  split_ifs at hv <;> omega

theorem adjacentSkip_ne_target {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    adjacentSkip a r ≠ a.succ := by
  intro heq
  have hv := congrArg Fin.val heq
  change (if r.val < a.val then r.val else r.val + 2) = a.val + 1 at hv
  split_ifs at hv <;> omega

/-- Every block outside the removed pair has a unique retained index. -/
theorem adjacentSkip_cover {n : ℕ} (a : Fin (n + 1)) (t : Fin (n + 2))
    (hsource : t ≠ a.castSucc) (htarget : t ≠ a.succ) :
    ∃ r, adjacentSkip a r = t := by
  have ha := a.isLt
  have ht := t.isLt
  have hs : t.val ≠ a.val := fun hh => hsource (Fin.ext hh)
  have hj : t.val ≠ a.val + 1 := fun hh => htarget (Fin.ext hh)
  by_cases hbefore : t.val < a.val
  · refine ⟨⟨t.val, by omega⟩, ?_⟩
    apply Fin.ext
    change (if t.val < a.val then t.val else t.val + 2) = t.val
    exact ite_eq_left hbefore
  · have hafter : a.val + 2 ≤ t.val := by omega
    refine ⟨⟨t.val - 2, by omega⟩, ?_⟩
    apply Fin.ext
    change (if t.val - 2 < a.val then t.val - 2 else t.val - 2 + 2) = t.val
    split_ifs <;> omega

private theorem nextIndex_val_cases {k : ℕ} (i : Fin k) :
    (nextIndex i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  by_cases hi : i.val + 1 < k
  · simp only [nextIndex, Fin.val_mk, ite_eq_left hi, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = k := by have := i.isLt; omega
    simp only [nextIndex, Fin.val_mk, heq, Nat.mod_self, lt_self_iff_false, ite_false]

/-- Consecutive retained blocks were consecutive originally, except for the
one boundary crossing the removed adjacent pair. -/
theorem adjacentSkip_nextIndex {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    nextIndex (adjacentSkip a r) = adjacentSkip a (nextIndex r) ∨
      (nextIndex (adjacentSkip a r) = a.castSucc ∧
        nextIndex a.succ = adjacentSkip a (nextIndex r)) := by
  by_cases hsame : nextIndex (adjacentSkip a r) = adjacentSkip a (nextIndex r)
  · exact Or.inl hsame
  · right
    have hn := r.isLt
    have ha := a.isLt
    have hneq : (nextIndex (adjacentSkip a r)).val ≠
        (adjacentSkip a (nextIndex r)).val := fun hh => hsame (Fin.ext hh)
    constructor
    · apply Fin.ext
      change (nextIndex (adjacentSkip a r)).val = a.val
      simp only [nextIndex_val_cases, adjacentSkip, Fin.val_mk] at hneq ⊢
      split_ifs at hneq ⊢ <;> omega
    · apply Fin.ext
      change (nextIndex a.succ).val = (adjacentSkip a (nextIndex r)).val
      simp only [nextIndex_val_cases, adjacentSkip, Fin.val_mk, Fin.val_succ] at hneq ⊢
      split_ifs at hneq ⊢ <;> omega

def adjacentSquareOccurrence {n : ℕ} (a : Fin (n + 1))
    (τ : Fin (n + 2) → BipartiteShape) :
    SquareOccurrence (fun r : Fin n => τ (adjacentSkip a r)) → SquareOccurrence τ :=
  fun r => ⟨adjacentSkip a r.1, r.2⟩

def adjacentCircleOccurrence {n : ℕ} (a : Fin (n + 1))
    (τ : Fin (n + 2) → BipartiteShape) :
    CircleOccurrence (fun r : Fin n => τ (adjacentSkip a r)) → CircleOccurrence τ :=
  fun r => ⟨adjacentSkip a r.1, r.2⟩

/-- Delete the actual adjacent matched peak without rotating the trace. -/
noncomputable def TraceOverlapPattern.deleteAdjacentPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) :
    TraceOverlapPattern (fun r : Fin n => (Cactus.encode (ts (adjacentSkip a r))).toShape) where
  square := Setoid.comap
    (adjacentSquareOccurrence a (fun t => (Cactus.encode (ts t)).toShape)) p.square
  circle := Setoid.comap
    (adjacentCircleOccurrence a (fun t => (Cactus.encode (ts t)).toShape)) p.circle
  square_injective r b c hbc := p.square_injective (adjacentSkip a r) b c hbc
  circle_injective r b c hbc := p.circle_injective (adjacentSkip a r) b c hbc
  trace_boundary r := by
    change p.circle.r ⟨adjacentSkip a r, _⟩ ⟨adjacentSkip a (nextIndex r), _⟩
    rcases adjacentSkip_nextIndex a r with hsame | ⟨hsource, htarget⟩
    · have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) hsame
      rw [← hocc]
      exact p.trace_boundary (adjacentSkip a r)
    · have hbefore := p.trace_boundary (adjacentSkip a r)
      rw [hsource] at hbefore
      have hafter := p.trace_boundary a.succ
      rw [htarget] at hafter
      have hreturn := adjacent_F_R_return_boundary ts d p h a.castSucc a.succ rfl hF hR
      exact Quotient.exact ((Quotient.sound hbefore).trans
        (hreturn.trans (Quotient.sound hafter)))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deletion_steps` -/

section

/-!
# Retained F/R status under order-preserving peak deletion

Only the returned circle class can meet both a removed block and a retained
block. Its successor occurrence is a left boundary and its predecessor
occurrence is a right boundary, exactly the roles excluded from F and R.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem firstAppearance_eq_iff_minimal {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    firstAppearance r block (Quotient.mk r a) = block a ↔
      ∀ b, r.r b a → (block a).val ≤ (block b).val := by
  classical
  constructor
  · intro heq b hba
    have hh := firstAppearance_le r block b
    rw [Quotient.sound hba, heq] at hh
    exact hh
  · intro hmin
    apply le_antisymm (firstAppearance_le r block a)
    have hm := Finset.min'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block (Quotient.mk r a))
    obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
    have hh := hmin b (Quotient.exact hba)
    change (block a).val ≤ (firstAppearance r block (Quotient.mk r a)).val
    simpa only [hb, firstAppearance] using hh

private theorem lastAppearance_eq_iff_maximal {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (a : ι) :
    lastAppearance r block (Quotient.mk r a) = block a ↔
      ∀ b, r.r b a → (block b).val ≤ (block a).val := by
  classical
  constructor
  · intro heq b hba
    have hh := le_lastAppearance r block b
    rw [Quotient.sound hba, heq] at hh
    exact hh
  · intro hmax
    apply le_antisymm _ (le_lastAppearance r block a)
    have hm := Finset.max'_mem (appearanceBlocks r block (Quotient.mk r a))
      (appearanceBlocks_nonempty r block (Quotient.mk r a))
    obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
    have hh := hmax b (Quotient.exact hba)
    change (lastAppearance r block (Quotient.mk r a)).val ≤ (block a).val
    simpa only [hb, lastAppearance] using hh

private theorem external_square_ne_source {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (b : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.squares)
    (c : Fin (Cactus.encode (ts a.castSucc)).toShape.squares) :
    Quotient.mk p.square ⟨adjacentSkip a r, b⟩ ≠ Quotient.mk p.square ⟨a.castSucc, c⟩ := by
  intro heq
  obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h a.castSucc a.succ rfl hF hR
  exact (adjacent_F_R_square_exclusive p _ _ rfl hF hR c (iso.square c) (hsq c)
    (adjacentSkip a r) b heq).elim (adjacentSkip_ne_source a r) (adjacentSkip_ne_target a r)

private theorem external_square_ne_target {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (b : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.squares)
    (c : Fin (Cactus.encode (ts a.succ)).toShape.squares) :
    Quotient.mk p.square ⟨adjacentSkip a r, b⟩ ≠ Quotient.mk p.square ⟨a.succ, c⟩ := by
  intro heq
  obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h a.castSucc a.succ rfl hF hR
  have hc : Quotient.mk p.square ⟨a.succ, c⟩ =
      Quotient.mk p.square ⟨a.castSucc, iso.square.symm c⟩ :=
    (congrArg (fun b => Quotient.mk p.square ⟨a.succ, b⟩)
      (iso.square.apply_symm_apply c)).symm.trans (hsq (iso.square.symm c))
  exact external_square_ne_source ts d p h a hF hR r b _ (heq.trans hc)

private theorem external_circle_source_eq_left {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (c : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.circles)
    (b : Fin (Cactus.encode (ts a.castSucc)).toShape.circles)
    (heq : Quotient.mk p.circle ⟨adjacentSkip a r, c⟩ = Quotient.mk p.circle ⟨a.castSucc, b⟩) :
    b = (Cactus.encode (ts a.castSucc)).toShape.left := by
  by_contra hb
  exact (adjacent_F_R_circle_exclusive ts d p h a.castSucc a.succ rfl hF hR b hb
    (adjacentSkip a r) c heq).elim (adjacentSkip_ne_source a r) (adjacentSkip_ne_target a r)

private theorem removed_circle_eq_returned {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (c : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.circles)
    (t : Fin (n + 2)) (b : Fin (Cactus.encode (ts t)).toShape.circles)
    (ht : t = a.castSucc ∨ t = a.succ)
    (heq : Quotient.mk p.circle ⟨t, b⟩ = Quotient.mk p.circle ⟨adjacentSkip a r, c⟩) :
    Quotient.mk p.circle ⟨adjacentSkip a r, c⟩ =
      Quotient.mk p.circle ⟨a.castSucc, (Cactus.encode (ts a.castSucc)).toShape.left⟩ := by
  rcases ht with ht | ht
  · subst t
    have hb := external_circle_source_eq_left ts d p h a hF hR r c b heq.symm
    exact heq.symm.trans (congrArg (fun b => Quotient.mk p.circle ⟨a.castSucc, b⟩) hb)
  · subst t
    obtain ⟨iso, _, hci⟩ := adjacent_F_R_reversed_iso ts d p h a.castSucc a.succ rfl hF hR
    have hb : Quotient.mk p.circle ⟨a.succ, b⟩ =
        Quotient.mk p.circle ⟨a.castSucc, iso.circle.symm b⟩ :=
      (congrArg (fun c => Quotient.mk p.circle ⟨a.succ, c⟩)
        (iso.circle.apply_symm_apply b)).symm.trans (hci (iso.circle.symm b))
    have hclass := heq.symm.trans hb
    have hleft := external_circle_source_eq_left ts d p h a hF hR r c _ hclass
    exact hclass.trans (congrArg (fun b => Quotient.mk p.circle ⟨a.castSucc, b⟩) hleft)

/-- Every retained square has its original first/last status. -/
theorem deleteAdjacentPeak_squareFirst_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (b : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.squares) :
    squareFirst (p.deleteAdjacentPeak ts d h a hF hR) ⟨r, b⟩ = r ↔
      squareFirst p ⟨adjacentSkip a r, b⟩ = adjacentSkip a r := by
  let q := p.deleteAdjacentPeak ts d h a hF hR
  change firstAppearance q.square Sigma.fst (Quotient.mk q.square ⟨r, b⟩) = r ↔
    firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨adjacentSkip a r, b⟩) = adjacentSkip a r
  rw [firstAppearance_eq_iff_minimal, firstAppearance_eq_iff_minimal]
  constructor
  · intro hmin t ht
    obtain ⟨t, c⟩ := t
    have hs : t ≠ a.castSucc := by
      intro hh
      subst t
      exact external_square_ne_source ts d p h a hF hR r b c (Quotient.sound ht).symm
    have hj : t ≠ a.succ := by
      intro hh
      subst t
      exact external_square_ne_target ts d p h a hF hR r b c (Quotient.sound ht).symm
    obtain ⟨s, hs⟩ := adjacentSkip_cover a t hs hj
    subst t
    have hle : r ≤ s := hmin ⟨s, c⟩ ht
    exact (adjacentSkip_strictMono a).monotone hle
  · intro hmin s hs
    obtain ⟨s, c⟩ := s
    have hle : adjacentSkip a r ≤ adjacentSkip a s := hmin ⟨adjacentSkip a s, c⟩ hs
    exact (adjacentSkip_le_iff a r s).mp hle

theorem deleteAdjacentPeak_squareLast_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (b : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.squares) :
    squareLast (p.deleteAdjacentPeak ts d h a hF hR) ⟨r, b⟩ = r ↔
      squareLast p ⟨adjacentSkip a r, b⟩ = adjacentSkip a r := by
  let q := p.deleteAdjacentPeak ts d h a hF hR
  change lastAppearance q.square Sigma.fst (Quotient.mk q.square ⟨r, b⟩) = r ↔
    lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨adjacentSkip a r, b⟩) = adjacentSkip a r
  rw [lastAppearance_eq_iff_maximal, lastAppearance_eq_iff_maximal]
  constructor
  · intro hmax t ht
    obtain ⟨t, c⟩ := t
    have hs : t ≠ a.castSucc := by
      intro hh
      subst t
      exact external_square_ne_source ts d p h a hF hR r b c (Quotient.sound ht).symm
    have hj : t ≠ a.succ := by
      intro hh
      subst t
      exact external_square_ne_target ts d p h a hF hR r b c (Quotient.sound ht).symm
    obtain ⟨s, hs⟩ := adjacentSkip_cover a t hs hj
    subst t
    have hle : s ≤ r := hmax ⟨s, c⟩ ht
    exact (adjacentSkip_strictMono a).monotone hle
  · intro hmax s hs
    obtain ⟨s, c⟩ := s
    have hle : adjacentSkip a s ≤ adjacentSkip a r := hmax ⟨adjacentSkip a s, c⟩ hs
    exact (adjacentSkip_le_iff a s r).mp hle

/-- Retained circles other than the local left boundary preserve first status. -/
theorem deleteAdjacentPeak_circleFirst_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (c : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.circles)
    (hc : c ≠ (Cactus.encode (ts (adjacentSkip a r))).toShape.left) :
    circleFirst (p.deleteAdjacentPeak ts d h a hF hR) ⟨r, c⟩ = r ↔
      circleFirst p ⟨adjacentSkip a r, c⟩ = adjacentSkip a r := by
  let q := p.deleteAdjacentPeak ts d h a hF hR
  change firstAppearance q.circle Sigma.fst (Quotient.mk q.circle ⟨r, c⟩) = r ↔
    firstAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨adjacentSkip a r, c⟩) = adjacentSkip a r
  rw [firstAppearance_eq_iff_minimal, firstAppearance_eq_iff_minimal]
  constructor
  · intro hmin t ht
    obtain ⟨t, b⟩ := t
    by_cases hout : t ≠ a.castSucc ∧ t ≠ a.succ
    · obtain ⟨s, hs⟩ := adjacentSkip_cover a t hout.1 hout.2
      subst t
      have hle : r ≤ s := hmin ⟨s, b⟩ ht
      exact (adjacentSkip_strictMono a).monotone hle
    · have hremoved : t = a.castSucc ∨ t = a.succ := by tauto
      by_contra hbad
      change ¬(adjacentSkip a r).val ≤ t.val at hbad
      have hbefore : t.val < (adjacentSkip a r).val := by omega
      have hclass := removed_circle_eq_returned ts d p h a hF hR r c t b hremoved
        (Quotient.sound ht)
      have hskipne : (adjacentSkip a r).val ≠ a.val + 1 :=
        fun hh => adjacentSkip_ne_target a r (Fin.ext hh)
      have hbound : a.val + 2 ≤ (adjacentSkip a r).val := by
        rcases hremoved with ht | ht
        · have hv := congrArg Fin.val ht
          change t.val = a.val at hv
          omega
        · have hv := congrArg Fin.val ht
          change t.val = a.val + 1 at hv
          omega
      let u : Fin (n + 2) := ⟨a.val + 2, by have := (adjacentSkip a r).isLt; omega⟩
      have hus : u ≠ a.castSucc := by intro hh; have hv := congrArg Fin.val hh; change a.val + 2 = a.val at hv; omega
      have hut : u ≠ a.succ := by intro hh; have hv := congrArg Fin.val hh; change a.val + 2 = a.val + 1 at hv; omega
      obtain ⟨s, hs⟩ := adjacentSkip_cover a u hus hut
      have hnext : nextIndex a.succ = u := by
        apply Fin.ext
        change (a.val + 1 + 1) % (n + 2) = a.val + 2
        rw [show a.val + 1 + 1 = a.val + 2 by omega, Nat.mod_eq_of_lt u.isLt]
      have hboundary := p.trace_boundary a.succ
      rw [hnext, ← hs] at hboundary
      have hreturn := adjacent_F_R_return_boundary ts d p h a.castSucc a.succ rfl hF hR
      have hmatch := hclass.trans (hreturn.trans (Quotient.sound hboundary))
      have hrel : q.circle.r
          ⟨s, (Cactus.encode (ts (adjacentSkip a s))).toShape.left⟩ ⟨r, c⟩ := by
        change p.circle.r
          ⟨adjacentSkip a s, (Cactus.encode (ts (adjacentSkip a s))).toShape.left⟩
          ⟨adjacentSkip a r, c⟩
        exact Quotient.exact hmatch.symm
      have hrs : r.val ≤ s.val := hmin _ hrel
      have hsu : (adjacentSkip a s).val = a.val + 2 := congrArg Fin.val hs
      have hsr : s ≤ r := (adjacentSkip_le_iff a s r).mp (by change _ ≤ _; omega)
      have hsr' : s = r := Fin.ext (by have : s.val ≤ r.val := hsr; omega)
      subst s
      exact hc (p.circle_injective _ c _ (Quotient.exact hmatch))
  · intro hmin s hs
    obtain ⟨s, b⟩ := s
    have hle : adjacentSkip a r ≤ adjacentSkip a s := hmin ⟨adjacentSkip a s, b⟩ hs
    exact (adjacentSkip_le_iff a r s).mp hle

/-- Retained circles other than the local right boundary preserve last status. -/
theorem deleteAdjacentPeak_circleLast_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ)
    (r : Fin n) (c : Fin (Cactus.encode (ts (adjacentSkip a r))).toShape.circles)
    (hc : c ≠ (Cactus.encode (ts (adjacentSkip a r))).toShape.right) :
    circleLast (p.deleteAdjacentPeak ts d h a hF hR) ⟨r, c⟩ = r ↔
      circleLast p ⟨adjacentSkip a r, c⟩ = adjacentSkip a r := by
  let q := p.deleteAdjacentPeak ts d h a hF hR
  change lastAppearance q.circle Sigma.fst (Quotient.mk q.circle ⟨r, c⟩) = r ↔
    lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨adjacentSkip a r, c⟩) = adjacentSkip a r
  rw [lastAppearance_eq_iff_maximal, lastAppearance_eq_iff_maximal]
  constructor
  · intro hmax t ht
    obtain ⟨t, b⟩ := t
    by_cases hout : t ≠ a.castSucc ∧ t ≠ a.succ
    · obtain ⟨s, hs⟩ := adjacentSkip_cover a t hout.1 hout.2
      subst t
      have hle : s ≤ r := hmax ⟨s, b⟩ ht
      exact (adjacentSkip_strictMono a).monotone hle
    · have hremoved : t = a.castSucc ∨ t = a.succ := by tauto
      by_contra hbad
      change ¬t.val ≤ (adjacentSkip a r).val at hbad
      have hafter : (adjacentSkip a r).val < t.val := by omega
      have hclass := removed_circle_eq_returned ts d p h a hF hR r c t b hremoved
        (Quotient.sound ht)
      have hskipne : (adjacentSkip a r).val ≠ a.val :=
        fun hh => adjacentSkip_ne_source a r (Fin.ext hh)
      have hbound : (adjacentSkip a r).val + 1 ≤ a.val := by
        rcases hremoved with ht | ht
        · have hv := congrArg Fin.val ht
          change t.val = a.val at hv
          omega
        · have hv := congrArg Fin.val ht
          change t.val = a.val + 1 at hv
          omega
      have ha : 0 < a.val := by omega
      let u : Fin (n + 2) := ⟨a.val - 1, by have := a.isLt; omega⟩
      have hus : u ≠ a.castSucc := by intro hh; have hv := congrArg Fin.val hh; change a.val - 1 = a.val at hv; omega
      have hut : u ≠ a.succ := by intro hh; have hv := congrArg Fin.val hh; change a.val - 1 = a.val + 1 at hv; omega
      obtain ⟨s, hs⟩ := adjacentSkip_cover a u hus hut
      have hnext : nextIndex u = a.castSucc := by
        apply Fin.ext
        change (a.val - 1 + 1) % (n + 2) = a.val
        rw [Nat.sub_add_cancel ha, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
      have hboundary := p.trace_boundary u
      rw [hnext, ← hs] at hboundary
      have hmatch := hclass.trans (Quotient.sound hboundary).symm
      have hrel : q.circle.r
          ⟨s, (Cactus.encode (ts (adjacentSkip a s))).toShape.right⟩ ⟨r, c⟩ := by
        change p.circle.r
          ⟨adjacentSkip a s, (Cactus.encode (ts (adjacentSkip a s))).toShape.right⟩
          ⟨adjacentSkip a r, c⟩
        exact Quotient.exact hmatch.symm
      have hsr : s.val ≤ r.val := hmax _ hrel
      have hsu : (adjacentSkip a s).val = a.val - 1 := congrArg Fin.val hs
      have hrs : r ≤ s := (adjacentSkip_le_iff a r s).mp (by change _ ≤ _; omega)
      have hsr' : s = r := Fin.ext (by have : r.val ≤ s.val := hrs; omega)
      subst s
      exact hc (p.circle_injective _ c _ (Quotient.exact hmatch))
  · intro hmax s hs
    obtain ⟨s, b⟩ := s
    have hle : adjacentSkip a s ≤ adjacentSkip a r := hmax ⟨adjacentSkip a s, b⟩ hs
    exact (adjacentSkip_le_iff a s r).mp hle

/-- Deleting an actual adjacent matched peak preserves the original F bit of
every retained block, including the case where the first pair is removed. -/
theorem deleteAdjacentPeak_first_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) (r : Fin n) :
    FirstBlockStep (p.deleteAdjacentPeak ts d h a hF hR) r ↔
      FirstBlockStep p (adjacentSkip a r) := by
  constructor
  · intro hh
    exact ⟨fun b => (deleteAdjacentPeak_squareFirst_iff ts d p h a hF hR r b).mp (hh.1 b),
      fun c hc => (deleteAdjacentPeak_circleFirst_iff ts d p h a hF hR r c hc).mp (hh.2 c hc)⟩
  · intro hh
    exact ⟨fun b => (deleteAdjacentPeak_squareFirst_iff ts d p h a hF hR r b).mpr (hh.1 b),
      fun c hc => (deleteAdjacentPeak_circleFirst_iff ts d p h a hF hR r c hc).mpr (hh.2 c hc)⟩

/-- Deleting an actual adjacent matched peak preserves the original R bit of
every retained block, including the case where the last pair is removed. -/
theorem deleteAdjacentPeak_last_iff {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (a : Fin (n + 1))
    (hF : FirstBlockStep p a.castSucc) (hR : LastBlockStep p a.succ) (r : Fin n) :
    LastBlockStep (p.deleteAdjacentPeak ts d h a hF hR) r ↔
      LastBlockStep p (adjacentSkip a r) := by
  constructor
  · intro hh
    exact ⟨fun b => (deleteAdjacentPeak_squareLast_iff ts d p h a hF hR r b).mp (hh.1 b),
      fun c hc => (deleteAdjacentPeak_circleLast_iff ts d p h a hF hR r c hc).mp (hh.2 c hc)⟩
  · intro hh
    exact ⟨fun b => (deleteAdjacentPeak_squareLast_iff ts d p h a hF hR r b).mpr (hh.1 b),
      fun c hc => (deleteAdjacentPeak_circleLast_iff ts d p h a hF hR r c hc).mpr (hh.2 c hc)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
