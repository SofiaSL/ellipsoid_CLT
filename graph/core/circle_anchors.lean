import graph.core.circle

/-!
# Circle anchors

This module collects the following parts, each in its own section:

- `circle_classes`: Recognizing actual physical circle classes from their mates
- `circle_anchors`: Actual retained-preferred circle anchor metadata
-/

/-! ## `circle_classes` -/

section

/-!
# Recognizing actual physical circle classes from their mates

Outside the explicit expanded circle cut, each actual class has exactly
its source node and its different actual mate. Equal actual mate maps
therefore determine every retained class relation. Together with the
recorded class relations touching the common cut, they determine the full
physical node relation and the original circle setoid.

The cut relations include a cut node compared with any physical node;
relations restricted to pairs of cut nodes alone are not assumed sufficient.
No component decoder, target labels, or independently chosen mate is used.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem not_deleted_of_expanded_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts)
    (hx : x ∉ expandedCircleCuts ts W) : ¬Deleted ts p x := by
  intro h
  apply hx
  apply cuts_subset_expandedCircleCuts ts W
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- A retained physical circle class consists of the node and its different
actual Wick mate. The two-node capacity is proved from actual endpoint
representatives in the original trace, rather than assumed here. -/
theorem retained_nodeClass_eq_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (x y : CircleNode ts)
    (hx : x ∉ expandedCircleCuts ts W) (hy : y ∉ expandedCircleCuts ts W) :
    nodeClass ts p x = nodeClass ts p y ↔ y = x ∨ y = circleMate ts W x := by
  classical
  constructor
  · intro hxy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · apply Or.inr
      by_contra hym
      let C := nodeClass ts p x
      let F := retainedFiber ts p C
      have hm : circleMate ts W x ∉ expandedCircleCuts ts W :=
        (circleMate_mem_expanded_iff ts hNo W x).not.mpr hx
      have hxF : x ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_deleted_of_expanded_retained ts W x hx, rfl⟩
      have hmF : circleMate ts W x ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_deleted_of_expanded_retained ts W _ hm,
          circleMate_class ts W x⟩
      have hyF : y ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_deleted_of_expanded_retained ts W y hy, hxy.symm⟩
      have hne := circleMate_ne_of_retained ts hNo W x hx
      have hlarge : 2 < F.card := Finset.two_lt_card.mpr
        ⟨x, hxF, circleMate ts W x, hmF, y, hyF, hne.symm, Ne.symm hyx, Ne.symm hym⟩
      have hsmall := retainedFiber_card_le_two ts p hNo C
      change F.card ≤ 2 at hsmall
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact (circleMate_class ts W x).symm

/-- Equal actual mate maps determine all retained physical class relations.
The expanded cut is the same literal set of physical source nodes. -/
theorem retained_nodeClass_relation_iff_of_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hcut : expandedCircleCuts ts Wp = expandedCircleCuts ts Wq)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts Wp →
      circleMate ts Wp x = circleMate ts Wq x)
    (x y : CircleNode ts)
    (hx : x ∉ expandedCircleCuts ts Wp) (hy : y ∉ expandedCircleCuts ts Wp) :
    nodeClass ts p x = nodeClass ts p y ↔ nodeClass ts q x = nodeClass ts q y := by
  have hxq : x ∉ expandedCircleCuts ts Wq := by simpa only [← hcut] using hx
  have hyq : y ∉ expandedCircleCuts ts Wq := by simpa only [← hcut] using hy
  calc
    _ ↔ y = x ∨ y = circleMate ts Wp x := retained_nodeClass_eq_iff ts hp Wp x y hx hy
    _ ↔ y = x ∨ y = circleMate ts Wq x := by rw [hmate x hx]
    _ ↔ _ := (retained_nodeClass_eq_iff ts hq Wq x y hxq hyq).symm

/-- Actual mates plus the class relations touching the common cut reconstruct
the entire physical circle-class relation. The recorded relation includes
cut-to-retained comparisons, not just the restricted partition on the cut. -/
theorem nodeClass_relation_iff_of_mates_and_cut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hcut : expandedCircleCuts ts Wp = expandedCircleCuts ts Wq)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts Wp →
      circleMate ts Wp x = circleMate ts Wq x)
    (hrecord : ∀ x, x ∈ expandedCircleCuts ts Wp → ∀ y,
      (nodeClass ts p x = nodeClass ts p y ↔ nodeClass ts q x = nodeClass ts q y))
    (x y : CircleNode ts) :
    nodeClass ts p x = nodeClass ts p y ↔ nodeClass ts q x = nodeClass ts q y := by
  classical
  by_cases hx : x ∈ expandedCircleCuts ts Wp
  · exact hrecord x hx y
  · by_cases hy : y ∈ expandedCircleCuts ts Wp
    · constructor
      · intro hxy
        exact ((hrecord y hy x).mp hxy.symm).symm
      · intro hxy
        exact ((hrecord y hy x).mpr hxy.symm).symm
    · exact retained_nodeClass_relation_iff_of_mates ts hp hq Wp Wq hcut hmate x y hx hy

/-- The physical node reconstruction recovers the original overlap circle
setoid by the actual trace-boundary occurrence map. -/
theorem circle_setoid_eq_of_mates_and_cut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hcut : expandedCircleCuts ts Wp = expandedCircleCuts ts Wq)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts Wp →
      circleMate ts Wp x = circleMate ts Wq x)
    (hrecord : ∀ x, x ∈ expandedCircleCuts ts Wp → ∀ y,
      (nodeClass ts p x = nodeClass ts p y ↔ nodeClass ts q x = nodeClass ts q y)) :
    p.circle = q.circle := by
  apply Setoid.ext
  intro a b
  have hrel := nodeClass_relation_iff_of_mates_and_cut ts hp hq Wp Wq hcut hmate hrecord
    (occurrenceNode ts a) (occurrenceNode ts b)
  simp only [nodeClass_occurrenceNode] at hrel
  constructor
  · intro hab
    have hq' : Quotient.mk q.circle a = Quotient.mk q.circle b :=
      hrel.mp (Quotient.sound hab)
    exact Quotient.exact hq'
  · intro hab
    have hp' : Quotient.mk p.circle a = Quotient.mk p.circle b :=
      hrel.mpr (Quotient.sound hab)
    exact Quotient.exact hp'

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `circle_anchors` -/

section

/-!
# Actual retained-preferred circle anchor metadata

Use one source-only numbering of physical nodes. In each actual circle
class choose the least retained node when one exists, otherwise the least
node of the class. On the expanded cut, one physical-node reference per
cut node records both its cut-class partition and its unique optional
retained mate orbit. No cut-to-all-node Boolean relation rows are stored.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def circleAnchorNumbering {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    CircleNode ts ≃ Fin (Fintype.card (CircleNode ts)) := Fintype.equivFin _

private noncomputable def chooseCircleAnchor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (CircleNode ts))
    (hS : S.Nonempty) : CircleNode ts :=
  (circleAnchorNumbering ts).symm
    ((S.image (circleAnchorNumbering ts)).min' (hS.image (circleAnchorNumbering ts)))

private theorem chooseCircleAnchor_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (CircleNode ts))
    (hS : S.Nonempty) : chooseCircleAnchor ts S hS ∈ S := by
  classical
  have hm := Finset.min'_mem (S.image (circleAnchorNumbering ts))
    (hS.image (circleAnchorNumbering ts))
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
  have ha : chooseCircleAnchor ts S hS = x := by
    unfold chooseCircleAnchor
    rw [← he, Equiv.symm_apply_apply]
  exact ha.symm ▸ hx

private theorem chooseCircleAnchor_congr {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S T : Finset (CircleNode ts))
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : S = T) :
    chooseCircleAnchor ts S hS = chooseCircleAnchor ts T hT := by
  subst T
  rfl

private noncomputable def fullCircleAnchorCandidates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (x : CircleNode ts) : Finset (CircleNode ts) :=
  Finset.univ.filter (fun y => nodeClass ts p y = nodeClass ts p x)

private noncomputable def retainedCircleAnchorCandidates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) : Finset (CircleNode ts) :=
  Finset.univ.filter (fun y => y ∉ expandedCircleCuts ts W ∧
    nodeClass ts p y = nodeClass ts p x)

private noncomputable def preferredCircleAnchorCandidates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) : Finset (CircleNode ts) :=
  if (retainedCircleAnchorCandidates ts W x).Nonempty then
    retainedCircleAnchorCandidates ts W x else fullCircleAnchorCandidates ts p x

private theorem preferredCircleAnchorCandidates_nonempty {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) :
    (preferredCircleAnchorCandidates ts W x).Nonempty := by
  classical
  unfold preferredCircleAnchorCandidates
  split_ifs with hr
  · exact hr
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- A single canonical representative for an entire actual class. Only the
tie-breaking order is source-only; class membership is actual overlap data. -/
noncomputable def preferredCircleAnchor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) : CircleNode ts :=
  chooseCircleAnchor ts (preferredCircleAnchorCandidates ts W x)
    (preferredCircleAnchorCandidates_nonempty ts W x)

theorem preferredCircleAnchor_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts) :
    nodeClass ts p (preferredCircleAnchor ts W x) = nodeClass ts p x := by
  classical
  have hm := chooseCircleAnchor_mem ts (preferredCircleAnchorCandidates ts W x)
    (preferredCircleAnchorCandidates_nonempty ts W x)
  change preferredCircleAnchor ts W x ∈ preferredCircleAnchorCandidates ts W x at hm
  unfold preferredCircleAnchorCandidates at hm
  split_ifs at hm with hr
  · exact (Finset.mem_filter.mp hm).2.2
  · exact (Finset.mem_filter.mp hm).2

theorem preferredCircleAnchor_eq_of_class_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x y : CircleNode ts)
    (hxy : nodeClass ts p x = nodeClass ts p y) :
    preferredCircleAnchor ts W x = preferredCircleAnchor ts W y := by
  classical
  have hr : retainedCircleAnchorCandidates ts W x = retainedCircleAnchorCandidates ts W y := by
    ext z
    simp only [retainedCircleAnchorCandidates, Finset.mem_filter, Finset.mem_univ,
      true_and, hxy]
  have hf : fullCircleAnchorCandidates ts p x = fullCircleAnchorCandidates ts p y := by
    ext z
    simp only [fullCircleAnchorCandidates, Finset.mem_filter, Finset.mem_univ, true_and, hxy]
  have hp : preferredCircleAnchorCandidates ts W x = preferredCircleAnchorCandidates ts W y := by
    simp only [preferredCircleAnchorCandidates, hr, hf]
  unfold preferredCircleAnchor
  exact chooseCircleAnchor_congr ts _ _ _ _ hp

theorem preferredCircleAnchor_eq_iff_class_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x y : CircleNode ts) :
    preferredCircleAnchor ts W x = preferredCircleAnchor ts W y ↔
      nodeClass ts p x = nodeClass ts p y := by
  constructor
  · intro ha
    exact (preferredCircleAnchor_class ts W x).symm.trans
      ((congrArg (nodeClass ts p) ha).trans (preferredCircleAnchor_class ts W y))
  · exact preferredCircleAnchor_eq_of_class_eq ts W x y

theorem preferredCircleAnchor_retained_of_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts)
    (hex : ∃ y : CircleNode ts, y ∉ expandedCircleCuts ts W ∧
      nodeClass ts p y = nodeClass ts p x) :
    preferredCircleAnchor ts W x ∉ expandedCircleCuts ts W := by
  classical
  have hr : (retainedCircleAnchorCandidates ts W x).Nonempty := by
    obtain ⟨y, hy, hC⟩ := hex
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hC⟩⟩
  have hm := chooseCircleAnchor_mem ts (preferredCircleAnchorCandidates ts W x)
    (preferredCircleAnchorCandidates_nonempty ts W x)
  change preferredCircleAnchor ts W x ∈ preferredCircleAnchorCandidates ts W x at hm
  simp only [preferredCircleAnchorCandidates, hr, ite_true] at hm
  exact (Finset.mem_filter.mp hm).2.1

/-- A cut-valued anchor certifies that its class has no retained node. -/
theorem preferredCircleAnchor_cut_excludes_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (x : CircleNode ts)
    (ha : preferredCircleAnchor ts W x ∈ expandedCircleCuts ts W)
    (y : CircleNode ts) (hy : y ∉ expandedCircleCuts ts W) :
    nodeClass ts p x ≠ nodeClass ts p y := by
  intro hxy
  exact preferredCircleAnchor_retained_of_exists ts W x ⟨y, hy, hxy.symm⟩ ha

/-- Finite metadata with one actual node reference per cut node. -/
abbrev CircleAnchorRecord {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  Σ C : Finset (CircleNode ts), C → CircleNode ts

noncomputable def circleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : CircleAnchorRecord ts :=
  ⟨expandedCircleCuts ts W, fun x => preferredCircleAnchor ts W x.val⟩

private noncomputable def circleAnchorRecordLookup {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (R : CircleAnchorRecord ts)
    (x : CircleNode ts) : Option (CircleNode ts) :=
  if hx : x ∈ R.1 then some (R.2 ⟨x, hx⟩) else none

theorem circleAnchorRecord_cut_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : circleAnchorRecord ts W = circleAnchorRecord ts V) :
    expandedCircleCuts ts W = expandedCircleCuts ts V := congrArg Sigma.fst hrec

theorem circleAnchorRecord_anchor_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : circleAnchorRecord ts W = circleAnchorRecord ts V)
    (x : CircleNode ts) (hx : x ∈ expandedCircleCuts ts W) :
    preferredCircleAnchor ts W x = preferredCircleAnchor ts V x := by
  classical
  have hxq : x ∈ expandedCircleCuts ts V := (circleAnchorRecord_cut_eq ts W V hrec) ▸ hx
  have hh := congrArg (fun R : CircleAnchorRecord ts => circleAnchorRecordLookup ts R x) hrec
  change (if _ : x ∈ expandedCircleCuts ts W then
      some (preferredCircleAnchor ts W x) else none) =
    (if _ : x ∈ expandedCircleCuts ts V then
      some (preferredCircleAnchor ts V x) else none) at hh
  split_ifs at hh
  exact Option.some.inj hh

/-- The compact cut anchors supply all cut-to-retained comparisons needed
for the full physical circle relation reconstruction. -/
theorem cut_nodeClass_relation_iff_of_anchors {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcut : expandedCircleCuts ts W = expandedCircleCuts ts V)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts W → circleMate ts W x = circleMate ts V x)
    (hanchor : ∀ x, x ∈ expandedCircleCuts ts W →
      preferredCircleAnchor ts W x = preferredCircleAnchor ts V x)
    (x : CircleNode ts) (hx : x ∈ expandedCircleCuts ts W) (y : CircleNode ts) :
    nodeClass ts p x = nodeClass ts p y ↔ nodeClass ts q x = nodeClass ts q y := by
  classical
  have hax := hanchor x hx
  by_cases hy : y ∈ expandedCircleCuts ts W
  · calc
      _ ↔ preferredCircleAnchor ts W x = preferredCircleAnchor ts W y :=
        (preferredCircleAnchor_eq_iff_class_eq ts W x y).symm
      _ ↔ preferredCircleAnchor ts V x = preferredCircleAnchor ts V y := by
        rw [hax, hanchor y hy]
      _ ↔ _ := preferredCircleAnchor_eq_iff_class_eq ts V x y
  · have hyq : y ∉ expandedCircleCuts ts V := by simpa only [← hcut] using hy
    by_cases ha : preferredCircleAnchor ts W x ∈ expandedCircleCuts ts W
    · have haq : preferredCircleAnchor ts V x ∈ expandedCircleCuts ts V := by
        simpa only [hax, hcut] using ha
      have hpn := preferredCircleAnchor_cut_excludes_retained ts W x ha y hy
      have hqn := preferredCircleAnchor_cut_excludes_retained ts V x haq y hyq
      exact ⟨fun he => False.elim (hpn he), fun he => False.elim (hqn he)⟩
    · calc
        _ ↔ nodeClass ts p (preferredCircleAnchor ts W x) = nodeClass ts p y := by
          rw [preferredCircleAnchor_class]
        _ ↔ nodeClass ts q (preferredCircleAnchor ts W x) = nodeClass ts q y :=
          retained_nodeClass_relation_iff_of_mates ts hp hq W V hcut hmate _ _ ha hy
        _ ↔ _ := by rw [hax, preferredCircleAnchor_class]

/-- Equal finite anchor records and actual retained circle mates reconstruct
the original overlap circle setoid. No relation row over all nodes is given. -/
theorem circle_setoid_eq_of_mates_and_anchor_record {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : circleAnchorRecord ts W = circleAnchorRecord ts V)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts W → circleMate ts W x = circleMate ts V x) :
    p.circle = q.circle := by
  have hcut := circleAnchorRecord_cut_eq ts W V hrec
  apply circle_setoid_eq_of_mates_and_cut ts hp hq W V hcut hmate
  intro x hx y
  exact cut_nodeClass_relation_iff_of_anchors ts hp hq W V hcut hmate
    (circleAnchorRecord_anchor_eq ts W V hrec) x hx y

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
