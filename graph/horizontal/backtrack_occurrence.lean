import graph.nonadjacent_peak_gap
import graph.horizontal.full_backtrack

/-!
# Backtrack occurrence

This module collects the following parts, each in its own section:

- `collision_noS`: A nonfresh source against an injective tail needs S or the first backtrack
- `backtrack_occurrence`: Literal full-backtrack labels and the actual quotient reversed isomorphism
-/

/-! ## `collision_noS` -/

section

/-!
# A nonfresh source against an injective tail needs S or the first backtrack

The tail hypotheses are literal quotient versions of two consequences of
one injective horizontal-chain labeling: distinct children have disjoint
square labels, and the incoming outer circle occurs only at the first
child's left boundary. Circle-only collisions are included. In an S-free
interval, a nonfresh source must therefore form the complete adjacent F/R
backtrack with the FIRST child.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- An extra source/tail identification, excluding the prescribed one
outgoing/incoming boundary glue. -/
def IntervalNonfresh {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i n j : Fin k) : Prop :=
  ∃ r : Fin k, i < r ∧ r ≤ j ∧
    ((∃ a : Fin (τ i).squares, ∃ b : Fin (τ r).squares,
      p.square.r ⟨i,a⟩ ⟨r,b⟩) ∨
    (∃ a : Fin (τ i).circles, ∃ b : Fin (τ r).circles,
      p.circle.r ⟨i,a⟩ ⟨r,b⟩ ∧
        (a ≠ (τ i).right ∨ r ≠ n ∨ b ≠ (τ r).left)))

/-- A last source cannot collide with an injective tail except at its
mandatory outgoing boundary. -/
theorem last_source_not_intervalNonfresh {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i n j : Fin k) (hn : n.val=i.val+1)
    (hR : LastBlockStep p i)
    (hincoming : ∀ r, i < r → r ≤ j → ∀ b : Fin (τ r).circles,
      p.circle.r ⟨n,(τ n).left⟩ ⟨r,b⟩ → r=n ∧ b=(τ r).left) :
    ¬IntervalNonfresh p i n j := by
  rintro ⟨r,hir,hrj,hcollision⟩
  rcases hcollision with ⟨a,b,hab⟩ | ⟨a,b,hab,hbad⟩
  · have he := congrArg (lastAppearance p.square Sigma.fst) (Quotient.sound hab)
    change squareLast p ⟨i,a⟩ = squareLast p ⟨r,b⟩ at he
    rw [hR.1 a] at he
    have hh := le_lastAppearance p.square Sigma.fst (⟨r,b⟩ : SquareOccurrence τ)
    change r ≤ squareLast p ⟨r,b⟩ at hh
    rw [← he] at hh
    exact (not_le_of_gt hir) hh
  · by_cases ha : a=(τ i).right
    · have hnext : nextIndex i=n := by
        apply Fin.ext
        change (i.val+1)%k=n.val
        rw [← hn,Nat.mod_eq_of_lt n.isLt]
      have ht := p.trace_boundary i
      rw [hnext] at ht
      subst a
      have hc := hincoming r hir hrj b (p.circle.trans' (p.circle.symm' ht) hab)
      rcases hbad with hbad | hbad | hbad
      · exact hbad rfl
      · exact hbad hc.1
      · exact hbad hc.2
    · have he := congrArg (lastAppearance p.circle Sigma.fst) (Quotient.sound hab)
      change circleLast p ⟨i,a⟩ = circleLast p ⟨r,b⟩ at he
      rw [hR.2 a ha] at he
      have hh := block_le_circleLast p r b
      rw [← he] at hh
      exact (not_le_of_gt hir) hh

/-- First appearances also prohibit every extra circle collision, including
a later child's incoming boundary (which is its predecessor's fresh right
boundary). -/
theorem all_first_not_intervalNonfresh {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i n j : Fin k) (hn : n.val=i.val+1)
    (hboundary : ∀ t, (τ t).right ≠ (τ t).left)
    (hF : ∀ t, i ≤ t → t ≤ j → FirstBlockStep p t) :
    ¬IntervalNonfresh p i n j := by
  rintro ⟨r,hir,hrj,hcollision⟩
  have hFi := hF i le_rfl (hir.le.trans hrj)
  have hFr := hF r hir.le hrj
  rcases hcollision with ⟨a,b,hab⟩ | ⟨a,b,hab,hbad⟩
  · have he := congrArg (firstAppearance p.square Sigma.fst) (Quotient.sound hab)
    change squareFirst p ⟨i,a⟩ = squareFirst p ⟨r,b⟩ at he
    rw [hFi.1 a,hFr.1 b] at he
    exact (ne_of_lt hir) he
  · by_cases hb : b=(τ r).left
    · subst b
      by_cases hrn : r=n
      · have hnext : nextIndex i=r := by
          apply Fin.ext
          change (i.val+1)%k=r.val
          rw [hrn,← hn,Nat.mod_eq_of_lt n.isLt]
        have ht := p.trace_boundary i
        rw [hnext] at ht
        have ha : a=(τ i).right :=
          p.circle_injective i a (τ i).right (p.circle.trans' hab (p.circle.symm' ht))
        rcases hbad with hbad | hbad | hbad
        · exact hbad ha
        · exact hbad hrn
        · exact hbad rfl
      · let t : Fin k := ⟨r.val-1,by have := r.isLt; omega⟩
        have hit : i < t := by
          have hir' : i.val < r.val := hir
          have hrn' : r.val ≠ n.val := fun he => hrn (Fin.ext he)
          change i.val < r.val-1
          omega
        have htr : t < r := by change r.val-1 < r.val; have : i.val< r.val := hir; omega
        have hnext : nextIndex t=r := by
          apply Fin.ext
          change (r.val-1+1)%k=r.val
          rw [Nat.sub_add_cancel (by have : i.val< r.val := hir; omega : 1≤ r.val),
            Nat.mod_eq_of_lt r.isLt]
        have ht := p.trace_boundary t
        rw [hnext] at ht
        have he := congrArg (firstAppearance p.circle Sigma.fst)
          (Quotient.sound (p.circle.trans' hab (p.circle.symm' ht)))
        change circleFirst p ⟨i,a⟩ = circleFirst p ⟨t,(τ t).right⟩ at he
        rw [(hF t hit.le (htr.le.trans hrj)).2 _ (hboundary t)] at he
        have hh := circleFirst_le_block p i a
        rw [he] at hh
        exact (not_le_of_gt hit) hh
    · have he := congrArg (firstAppearance p.circle Sigma.fst) (Quotient.sound hab)
      change circleFirst p ⟨i,a⟩ = circleFirst p ⟨r,b⟩ at he
      rw [hFr.2 b hb] at he
      have hh := circleFirst_le_block p i a
      rw [he] at hh
      exact (not_le_of_gt hir) hh

private theorem SFree_interval_has_adjacent_peak {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i< j)
    (hFi : FirstBlockStep p i) (hRj : LastBlockStep p j)
    (hNoS : ∀ t, i< t → t< j → FirstBlockStep p t ∨ LastBlockStep p t) :
    ∃ u r, i≤ u ∧ r≤ j ∧ r.val=u.val+1 ∧
      FirstBlockStep p u ∧ LastBlockStep p r := by
  classical
  let T := Finset.univ.filter fun r => i< r ∧ r≤ j ∧ ¬FirstBlockStep p r
  have hjT : j∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,le_rfl,by
    intro hf
    exact encoded_first_last_disjoint ts d p h j ⟨hf,hRj⟩⟩
  let r := T.min' ⟨j,hjT⟩
  have hr := (Finset.mem_filter.mp (Finset.min'_mem T ⟨j,hjT⟩)).2
  let u : Fin k := ⟨r.val-1,by have := r.isLt; have : i.val< r.val := hr.1; omega⟩
  have hiu : i≤ u := by change i.val≤ r.val-1; have : i.val< r.val := hr.1; omega
  have hur : r.val=u.val+1 := by dsimp [u]; have : i.val< r.val := hr.1; omega
  have huF : FirstBlockStep p u := by
    by_cases hui : u=i
    · simpa only [hui] using hFi
    · by_contra hn
      have hiu' : i< u := lt_of_le_of_ne hiu (Ne.symm hui)
      have huj : u≤ j := by
        have : r.val≤ j.val := hr.2.1
        change r.val-1≤ j.val
        omega
      have huT : u∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiu',huj,hn⟩
      have hm := Finset.min'_le T u huT
      have hm' : r.val≤ u.val := hm
      omega
  have hrR : LastBlockStep p r := by
    by_cases hrj : r=j
    · simpa only [hrj] using hRj
    · exact (hNoS r hr.1 (lt_of_le_of_ne hr.2.1 hrj)).resolve_left hr.2.2
  exact ⟨u,r,hiu,hr.2.1,hur,huF,hrR⟩

/-- Actual S-free nonfresh copies are precisely in the first-child full
backtracking sector. The supplied tail properties are direct injectivity
properties of its labeled horizontal chain, not a decoder or loss bound. -/
theorem SFree_nonfresh_tail_first_backtracks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i n j : Fin k) (hn : n.val=i.val+1) (hnj : n≤ j)
    (hNoS : ∀ t, i≤ t → t≤ j → FirstBlockStep p t ∨ LastBlockStep p t)
    (hsquare : ∀ u r, i< u → u≤ j → i< r → r≤ j → u≠r →
      ∀ a : Fin (Cactus.encode (ts u)).toShape.squares,
      ∀ b : Fin (Cactus.encode (ts r)).toShape.squares,
        ¬p.square.r ⟨u,a⟩ ⟨r,b⟩)
    (hincoming : ∀ r, i< r → r≤ j →
      ∀ b : Fin (Cactus.encode (ts r)).toShape.circles,
      p.circle.r ⟨n,(Cactus.encode (ts n)).toShape.left⟩ ⟨r,b⟩ →
        r=n ∧ b=(Cactus.encode (ts r)).toShape.left)
    (hnonfresh : IntervalNonfresh p i n j) :
    FirstBlockStep p i ∧ LastBlockStep p n ∧ QuotientReversedIso ts p i n := by
  classical
  have hin : i< n := by change i.val< n.val; omega
  have hij : i≤ j := hin.le.trans hnj
  have hFi : FirstBlockStep p i := by
    rcases hNoS i le_rfl hij with hf | hr
    · exact hf
    · exact False.elim ((last_source_not_intervalNonfresh p i n j hn hr hincoming) hnonfresh)
  by_cases hexR : ∃ r, i< r ∧ r≤ j ∧ LastBlockStep p r
  · obtain ⟨v,hiv,hvj,hvR⟩ := hexR
    obtain ⟨u,r,hiu,hrv,hur,huF,hrR⟩ := SFree_interval_has_adjacent_peak ts d p h i v hiv hFi hvR
      (fun t hit htv => hNoS t hit.le (htv.le.trans hvj))
    have hui : u=i := by
      by_contra hne
      have hiu' : i< u := lt_of_le_of_ne hiu (Ne.symm hne)
      have hur' : u< r := by change u.val< r.val; omega
      obtain ⟨e,heS,_⟩ := adjacent_F_R_reversed_iso ts d p h u r hur huF hrR
      have hp : 0<(Cactus.encode (ts u)).toShape.squares := by
        simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using (ts u).cost_pos
      let a : Fin (Cactus.encode (ts u)).toShape.squares := ⟨0,hp⟩
      exact hsquare u r hiu' (hur'.le.trans (hrv.trans hvj))
        (hiu'.trans hur') (hrv.trans hvj) (ne_of_lt hur') a (e.square a)
        (Quotient.exact (heS a).symm)
    have hrn : r=n := Fin.ext (by rw [hui] at hur; omega)
    subst u
    subst r
    exact ⟨hFi,hrR,adjacent_F_R_reversed_iso ts d p h i n hn hFi hrR⟩
  · have hall : ∀ t, i≤ t → t≤ j → FirstBlockStep p t := by
      intro t hit htj
      rcases hNoS t hit htj with hf | hr
      · exact hf
      · by_cases hti : t=i
        · simpa only [hti] using hFi
        · exact False.elim (hexR ⟨t,lt_of_le_of_ne hit (Ne.symm hti),htj,hr⟩)
    exact False.elim ((all_first_not_intervalNonfresh p i n j hn
      (fun t => Ne.symm (Cactus.encode (ts t)).boundary_distinct) hall) hnonfresh)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `backtrack_occurrence` -/

section

/-!
# Literal full-backtrack labels and the actual quotient reversed isomorphism

These equivalences use only the actual source and first-right-piece label
restrictions of a product term inside a trace occurrence labeling. They do
not hypothesize an isomorphism, an S gap, or an estimate. The longer tail can
be any framed graph, including a collided graph supplied by another expansion.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape FramedShape HorizontalJoin

private def reverseConvention {σ τ : BipartiteShape} (e : Iso σ.transpose τ) : Iso σ τ.transpose where
  square := e.square
  circle := e.circle
  left := e.right
  right := e.left
  edge := e.edge

private def reverseConventionInv {σ τ : BipartiteShape} (e : Iso σ τ.transpose) : Iso σ.transpose τ where
  square := e.square
  circle := e.circle
  left := e.right
  right := e.left
  edge := e.edge

/-- Actual `BacktracksFirst` is precisely complete reversed identification
of the corresponding original factors in the original occurrence partition. -/
theorem backtracksFirst_iff_quotientReversedIso_of_labels {k d m : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m)
    (i j : Fin k) (ν : FramedShape)
    (L : PairLabeling (Cactus.encode (ts i)) (join (Cactus.encode (ts j)) ν) d m)
    (hsourceS : ∀ a, L.leftSquare a=l.square ⟨i,a⟩)
    (hsourceC : ∀ b, L.leftCircle b=l.circle ⟨i,b⟩)
    (hfirstS : ∀ a, L.rightSquare ((joinLeftEmbedding (Cactus.encode (ts j)) ν).square a)=
      l.square ⟨j,a⟩)
    (hfirstC : ∀ b, L.rightCircle ((joinLeftEmbedding (Cactus.encode (ts j)) ν).circle b)=
      l.circle ⟨j,b⟩) :
    L.BacktracksFirst ↔ QuotientReversedIso ts l.pattern i j := by
  constructor
  · rintro ⟨e,hes,hec⟩
    refine ⟨reverseConvention e,?_,?_⟩
    · intro a
      apply Quotient.sound
      change l.square ⟨j,e.square a⟩=l.square ⟨i,a⟩
      rw [← hfirstS,← hsourceS]
      exact (hes a).symm
    · intro b
      apply Quotient.sound
      change l.circle ⟨j,e.circle b⟩=l.circle ⟨i,b⟩
      rw [← hfirstC,← hsourceC]
      exact (hec b).symm
  · rintro ⟨e,hes,hec⟩
    refine ⟨reverseConventionInv e,?_,?_⟩
    · intro a
      let a' : Fin (Cactus.encode (ts j)).toShape.squares := e.square a
      have hh : l.square ⟨j,a'⟩=l.square ⟨i,a⟩ := Quotient.exact (hes a)
      exact (hsourceS a).trans (hh.symm.trans (hfirstS a').symm)
    · intro b
      let b' : Fin (Cactus.encode (ts j)).toShape.circles := e.circle b
      have hh : l.circle ⟨j,b'⟩=l.circle ⟨i,b⟩ := Quotient.exact (hec b)
      exact (hsourceC b).trans (hh.symm.trans (hfirstC b').symm)

/-- The terminal two-factor case uses the same actual quotient criterion,
without introducing a raw empty injective chain as a third graph. -/
theorem backtracks_iff_quotientReversedIso_of_labels {k d m : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m)
    (i j : Fin k) (L : PairLabeling (Cactus.encode (ts i)) (Cactus.encode (ts j)) d m)
    (hsourceS : ∀ a, L.leftSquare a=l.square ⟨i,a⟩)
    (hsourceC : ∀ b, L.leftCircle b=l.circle ⟨i,b⟩)
    (htargetS : ∀ a, L.rightSquare a=l.square ⟨j,a⟩)
    (htargetC : ∀ b, L.rightCircle b=l.circle ⟨j,b⟩) :
    L.Backtracks ↔ QuotientReversedIso ts l.pattern i j := by
  constructor
  · rintro ⟨e,hes,hec⟩
    refine ⟨reverseConvention e,?_,?_⟩
    · intro a
      apply Quotient.sound
      change l.square ⟨j,e.square a⟩=l.square ⟨i,a⟩
      rw [← htargetS,← hsourceS]
      exact (hes a).symm
    · intro b
      apply Quotient.sound
      change l.circle ⟨j,e.circle b⟩=l.circle ⟨i,b⟩
      rw [← htargetC,← hsourceC]
      exact (hec b).symm
  · rintro ⟨e,hes,hec⟩
    refine ⟨reverseConventionInv e,?_,?_⟩
    · intro a
      let a' : Fin (Cactus.encode (ts j)).toShape.squares := e.square a
      have hh : l.square ⟨j,a'⟩=l.square ⟨i,a⟩ := Quotient.exact (hes a)
      exact (hsourceS a).trans (hh.symm.trans (htargetS a').symm)
    · intro b
      let b' : Fin (Cactus.encode (ts j)).toShape.circles := e.circle b
      have hh : l.circle ⟨j,b'⟩=l.circle ⟨i,b⟩ := Quotient.exact (hec b)
      exact (hsourceC b).trans (hh.symm.trans (htargetC b').symm)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
