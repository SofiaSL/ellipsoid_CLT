import graph.nonadjacent_peak_gap
import graph.adjacent.peak_insertion

/-!
# Peak word code

This module collects the following parts, each in its own section:

- `peak_core`: Exact greedy adjacent-peak reduction to an actual residual core
- `core_word_placement`: The original F/R/S word determines every retained core position
- `peak_word_code`: Actual peak reinsertion over one fixed original F/R/S word
-/

/-! ## `peak_core` -/

section

/-!
# Exact greedy adjacent-peak reduction to an actual residual core

The algorithm always removes the least adjacent F/R transition of the
current word. It retains the original order, all surviving F/R/S statuses,
the S count and exact dimension deficit. Removed pairs have equal actual
graph classes, and their Hermite norms factor the actual Gaussian moment.

The genuine two-block terminal peak is retained: deleting it into an empty
unrooted trace would lose its free circle label. No bound on the residual
core or its reconstruction choices is assumed in this reduction.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- There is no actual adjacent first/last pair in this ordered word. -/
def NoAdjacentFR {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) : Prop :=
  ∀ i j, j.val = i.val + 1 → ¬(FirstBlockStep p i ∧ LastBlockStep p j)

/-- The output retains actual original blocks and an actual nonzero overlap.
Its terminal small base and its no-peak core are kept as distinct cases. -/
structure GreedyPeakCore {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) where
  arity : ℕ
  keep : Fin arity ↪ Fin k
  increasing : StrictMono keep
  pattern : TraceOverlapPattern (fun r => (Cactus.encode (ts (keep r))).toShape)
  moment_ne_zero : overlapMoment d pattern ≠ 0
  deficit_eq : dimensionDeficit (fun r => ts (keep r)) pattern = dimensionDeficit ts p
  first_iff : ∀ r, FirstBlockStep pattern r ↔ FirstBlockStep p (keep r)
  last_iff : ∀ r, LastBlockStep pattern r ↔ LastBlockStep p (keep r)
  middle_count_eq : middleStepCount pattern = middleStepCount p
  terminal : arity ≤ 2 ∨ NoAdjacentFR pattern
  removedPairs : List (Quantitative.DerivationTree × Quantitative.DerivationTree)
  pair_graphClass : ∀ pair ∈ removedPairs,
    Cactus.graphClass pair.1 = Cactus.graphClass pair.2
  arity_eq : arity + 2 * removedPairs.length = k
  moment_factorization : overlapMoment d p = overlapMoment d pattern *
    (removedPairs.map (fun pair => (Cactus.encode pair.1).toShape.hermiteNorm d)).prod

private noncomputable def identityGreedyPeakCore {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hstop : k ≤ 2 ∨ NoAdjacentFR p) :
    GreedyPeakCore ts d p where
  arity := k
  keep := Function.Embedding.refl _
  increasing := fun _ _ hlt => hlt
  pattern := p
  moment_ne_zero := h
  deficit_eq := rfl
  first_iff := fun _ => Iff.rfl
  last_iff := fun _ => Iff.rfl
  middle_count_eq := rfl
  terminal := hstop
  removedPairs := []
  pair_graphClass := by simp
  arity_eq := by simp
  moment_factorization := by simp only [List.map_nil, List.prod_nil, mul_one]; rfl

private theorem noAdjacentFR_of_greedy_none {n : ℕ}
    {τ : Fin (n + 2) → BipartiteShape} (p : TraceOverlapPattern τ)
    (hn : greedyFRPeak (blockFRWord p) = none) : NoAdjacentFR p := by
  classical
  have hh := (greedyFRPeak_none_iff (blockFRWord p)).mp hn
  intro i j hij hp
  let a : Fin (n + 1) := ⟨i.val, by have := j.isLt; omega⟩
  have hi : a.castSucc = i := Fin.ext rfl
  have hj : a.succ = j := Fin.ext hij.symm
  apply hh a
  simpa only [blockFRWord, hi, hj, decide_eq_true_eq] using hp

/-- A deterministic word-selected greedy reduction of an arbitrary actual
nonzero overlap. The construction supplies every shorter pattern; no core
decoder, matching map or moment estimate is provided by the caller. -/
noncomputable def greedyActualPeakCore (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) →
    (h : overlapMoment d p ≠ 0) → GreedyPeakCore ts d p
  | 0, ts, p, h => identityGreedyPeakCore ts d p h (Or.inl (by omega))
  | 1, ts, p, h => identityGreedyPeakCore ts d p h (Or.inl (by omega))
  | 2, ts, p, h => identityGreedyPeakCore ts d p h (Or.inl (by omega))
  | n + 3, ts, p, h =>
      match hs : greedyFRPeak (blockFRWord p) with
      | none => identityGreedyPeakCore ts d p h
          (Or.inr (noAdjacentFR_of_greedy_none p hs))
      | some a => by
          have hsteps := greedyFRPeak_actual_steps p a hs
          let hF := hsteps.1
          let hR := hsteps.2
          let qs := fun r : Fin (n + 1) => ts (adjacentSkip a r)
          let q := p.deleteAdjacentPeak ts d h a hF hR
          have hq : overlapMoment d q ≠ 0 :=
            overlapMoment_deleteAdjacentPeak_ne_zero (by omega : 0 < n + 1)
              ts d p h a hF hR
          let r := greedyActualPeakCore d (n + 1) qs q hq
          let E : Fin (n + 1) ↪ Fin (n + 3) :=
            ⟨adjacentSkip a, (adjacentSkip_strictMono a).injective⟩
          refine {
            arity := r.arity
            keep := r.keep.trans E
            increasing := (adjacentSkip_strictMono a).comp r.increasing
            pattern := r.pattern
            moment_ne_zero := r.moment_ne_zero
            deficit_eq := r.deficit_eq.trans
              (dimensionDeficit_deleteAdjacentPeak (by omega : 0 < n + 1) ts d p h a hF hR)
            first_iff := ?_
            last_iff := ?_
            middle_count_eq := r.middle_count_eq.trans
              (middleStepCount_deleteAdjacentPeak ts d p h a hF hR)
            terminal := r.terminal
            removedPairs := (ts a.castSucc, ts a.succ) :: r.removedPairs
            pair_graphClass := ?_
            arity_eq := ?_
            moment_factorization := ?_ }
          · intro u
            exact (r.first_iff u).trans
              (deleteAdjacentPeak_first_iff ts d p h a hF hR (r.keep u))
          · intro u
            exact (r.last_iff u).trans
              (deleteAdjacentPeak_last_iff ts d p h a hF hR (r.keep u))
          · intro pair hp
            rcases List.mem_cons.mp hp with heq | hp
            · subst pair
              exact adjacent_F_R_graphClass_eq ts d p h a.castSucc a.succ rfl hF hR
            · exact r.pair_graphClass pair hp
          · have heq := r.arity_eq
            simp only [List.length_cons]
            omega
          · have hf := overlapMoment_deleteAdjacentPeak_factorization
              (by omega : 0 < n + 1) ts d p h a hF hR
            change overlapMoment d p = overlapMoment d q *
              (Cactus.encode (ts a.castSucc)).toShape.hermiteNorm d at hf
            rw [r.moment_factorization] at hf
            calc
              _ = _ := hf
              _ = _ := by
                simp only [List.map_cons, List.prod_cons]
                let A : ℝ := overlapMoment d r.pattern
                let B : ℝ := (r.removedPairs.map
                  (fun pair => (Cactus.encode pair.1).toShape.hermiteNorm d)).prod
                let C : ℝ := (Cactus.encode (ts a.castSucc)).toShape.hermiteNorm d
                change A * B * C = A * (C * B)
                exact (mul_assoc A B C).trans
                  (congrArg (fun x : ℝ => A * x) (mul_comm B C))
termination_by structural k _ _ _ => k

/-- The actual reduced word has exactly the original S steps at its retained
positions. This follows from the constructed F/R equivalences. -/
theorem greedyActualPeakCore_middle_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0)
    (u : Fin (greedyActualPeakCore d k ts p h).arity) :
    MiddleBlockStep (greedyActualPeakCore d k ts p h).pattern u ↔
      MiddleBlockStep p ((greedyActualPeakCore d k ts p h).keep u) := by
  let r := greedyActualPeakCore d k ts p h
  exact and_congr (not_congr (r.first_iff u)) (not_congr (r.last_iff u))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `core_word_placement` -/

section

/-!
# The original F/R/S word determines every retained core position

Greedy peak selection is independent of all tree values. The actual core's
retained original addresses are recovered from its original step word,
using only the proved preservation of all retained F/R/S tags.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def greedyWordKept :
    (k : ℕ) → (Fin k → Bool × Bool) → List (Fin k)
  | 0,_ => List.ofFn id
  | 1,_ => List.ofFn id
  | 2,_ => List.ofFn id
  | n+3,word =>
    match greedyFRPeak word with
    | none => List.ofFn id
    | some a => (greedyWordKept (n+1) (fun i => word (adjacentSkip a i))).map (adjacentSkip a)
termination_by structural k _ => k

theorem greedyActualPeakCore_keep_eq_word (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) →
    (h : overlapMoment d p ≠ 0) →
    List.ofFn (greedyActualPeakCore d k ts p h).keep = greedyWordKept k (blockFRWord p)
  | 0,ts,p,h => by rfl
  | 1,ts,p,h => by rfl
  | 2,ts,p,h => by rfl
  | n+3,ts,p,h => by
    cases hs : greedyFRPeak (blockFRWord p) with
    | none =>
      rw [greedyActualPeakCore,greedyWordKept]
      simp only [hs]
      split
      · rfl
      · rename_i b hb
        rw [hs] at hb
        cases hb
    | some a =>
      have hsteps := greedyFRPeak_actual_steps p a hs
      let qs := fun r : Fin (n+1) => ts (adjacentSkip a r)
      let q := p.deleteAdjacentPeak ts d h a hsteps.1 hsteps.2
      have hq : overlapMoment d q ≠ 0 :=
        overlapMoment_deleteAdjacentPeak_ne_zero (by omega : 0 < n+1)
          ts d p h a hsteps.1 hsteps.2
      have hi := greedyActualPeakCore_keep_eq_word d (n+1) qs q hq
      have hword : blockFRWord q = fun r => blockFRWord p (adjacentSkip a r) :=
        blockFRWord_deleteAdjacentPeak ts d p h a hsteps.1 hsteps.2
      rw [hword] at hi
      rw [greedyActualPeakCore,greedyWordKept]
      simp only [hs]
      split
      · rename_i hb
        rw [hs] at hb
        cases hb
      · rename_i b hb
        have hba : b = a := Option.some.inj (hb.symm.trans hs)
        subst b
        change List.ofFn (fun i => adjacentSkip a ((greedyActualPeakCore d (n+1) qs q hq).keep i)) =
        (greedyWordKept (n+1) (fun i => blockFRWord p (adjacentSkip a i))).map (adjacentSkip a)
        calc
          _ = (List.ofFn (greedyActualPeakCore d (n+1) qs q hq).keep).map (adjacentSkip a) := by
            simpa only [Function.comp_def] using
              (List.map_ofFn (g := adjacentSkip a) (f := (greedyActualPeakCore d (n+1) qs q hq).keep)).symm
          _ = _ := congrArg (List.map (adjacentSkip a)) hi
termination_by structural k _ _ _ => k

/-- Even across different tree words, the literal retained address list is
fixed by the common step metadata. No placement subset is stored. -/
theorem greedyActualPeakCore_kept_addresses_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (q : TraceOverlapPattern (fun i => (Cactus.encode (us i)).toShape))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hword : blockFRWord p = blockFRWord q) :
    List.ofFn (greedyActualPeakCore d k ts p hp).keep =
      List.ofFn (greedyActualPeakCore d k us q hq).keep := by
  rw [greedyActualPeakCore_keep_eq_word,greedyActualPeakCore_keep_eq_word,hword]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_word_code` -/

section

/-!
# Actual peak reinsertion over one fixed original F/R/S word

For an arbitrary nonzero Gaussian overlap, the selected adjacent peak is a
function of the single original step word. Its recursive restrictions do
not introduce new step words or peak-position labels. The code stores the
actual local graph isomorphism at each removed pair and the actual terminal
nonzero core pattern (including the small rooted bases).
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev GreedyTerminalPattern {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (word : Fin k → Bool × Bool) :=
  {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) //
    overlapMoment d p ≠ 0 ∧ word = blockFRWord p}

private theorem greedy_word_actual_steps {n : ℕ}
    (ts : Fin (n+2) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+2) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (a : Fin (n+1)) (ha : greedyFRPeak word = some a) :
    FirstBlockStep p.val a.castSucc ∧ LastBlockStep p.val a.succ :=
  greedyFRPeak_actual_steps p.val a
    ((congrArg greedyFRPeak p.property.2).symm.trans ha)

noncomputable def greedyWordPeakPattern {n : ℕ}
    (ts : Fin (n+2) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+2) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (a : Fin (n+1)) (ha : greedyFRPeak word = some a) : AdjacentPeakPattern ts d a :=
  ⟨p.val,p.property.1,greedy_word_actual_steps ts d word p a ha⟩

noncomputable def greedyWordDelete {n : ℕ} (hn : 0 < n)
    (ts : Fin (n+2) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+2) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (a : Fin (n+1)) (ha : greedyFRPeak word = some a) :
    GreedyTerminalPattern (fun r : Fin n => ts (adjacentSkip a r)) d
      (fun r => word (adjacentSkip a r)) := by
  let hs := greedy_word_actual_steps ts d word p a ha
  refine ⟨p.val.deleteAdjacentPeak ts d p.property.1 a hs.1 hs.2,?_,?_⟩
  · exact overlapMoment_deleteAdjacentPeak_ne_zero hn ts d p.val p.property.1 a hs.1 hs.2
  · have hw := blockFRWord_deleteAdjacentPeak ts d p.val p.property.1 a hs.1 hs.2
    exact (congrArg (fun w : Fin (n+2) → Bool × Bool => fun r => w (adjacentSkip a r))
      p.property.2).trans hw.symm

noncomputable def greedyWordLocalIso {n : ℕ}
    (ts : Fin (n+2) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+2) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (a : Fin (n+1)) (ha : greedyFRPeak word = some a) :
    FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) :=
  (adjacentPeakEncoding ts d a (greedyWordPeakPattern ts d word p a ha)).2

/-- The only terminal data are the actual residual pattern. A recursive
node stores an iso and a shorter code; its pair address is fixed by word. -/
noncomputable def GreedyPeakWordCode (d : ℕ) :
    (k : ℕ) → (Fin k → Quantitative.DerivationTree) → (Fin k → Bool × Bool) → Type
  | 0,ts,word => GreedyTerminalPattern ts d word
  | 1,ts,word => GreedyTerminalPattern ts d word
  | 2,ts,word => GreedyTerminalPattern ts d word
  | n+3,ts,word =>
    match greedyFRPeak word with
    | none => GreedyTerminalPattern ts d word
    | some a => FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
        GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r))
termination_by structural k _ _ => k

noncomputable def encodeGreedyPeakWord (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) →
      (word : Fin k → Bool × Bool) → GreedyTerminalPattern ts d word →
        GreedyPeakWordCode d k ts word
  | 0,_,_,p => p
  | 1,_,_,p => p
  | 2,_,_,p => p
  | n+3,ts,word,p =>
    match ha : greedyFRPeak word with
    | none => cast (by rw [GreedyPeakWordCode,ha]) p
    | some a => cast (by rw [GreedyPeakWordCode,ha])
      (greedyWordLocalIso ts d word p a ha,
        encodeGreedyPeakWord d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) (greedyWordDelete (by omega) ts d word p a ha))
termination_by structural k _ _ _ => k

/-- Equation at a genuine stopped core. This isolates the dependent match
so reconstruction never unfolds it under a heterogeneous equality. -/
theorem encodeGreedyPeakWord_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (ha : greedyFRPeak word = none) : HEq (encodeGreedyPeakWord d (n+3) ts word p) p := by
  rw [encodeGreedyPeakWord]
  split
  · exact cast_heq _ _
  · rename_i a ha'
    rw [ha] at ha'
    cases ha'

theorem encodeGreedyPeakWord_some {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (p : GreedyTerminalPattern ts d word)
    (a : Fin (n+2)) (ha : greedyFRPeak word = some a) :
    HEq (encodeGreedyPeakWord d (n+3) ts word p)
      (greedyWordLocalIso ts d word p a ha,
        encodeGreedyPeakWord d (n+1) (fun r => ts (adjacentSkip a r))
          (fun r => word (adjacentSkip a r)) (greedyWordDelete (by omega) ts d word p a ha)) := by
  rw [encodeGreedyPeakWord]
  split
  · rename_i ha'
    rw [ha] at ha'
    cases ha'
  · rename_i b hb
    have hba : b = a := Option.some.inj (hb.symm.trans ha)
    subst b
    exact cast_heq _ _

private theorem greedyWordDelete_iso_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n+2) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+2) → Bool × Bool) (p q : GreedyTerminalPattern ts d word)
    (a : Fin (n+1)) (ha : greedyFRPeak word = some a)
    (hd : greedyWordDelete hn ts d word p a ha = greedyWordDelete hn ts d word q a ha)
    (hi : greedyWordLocalIso ts d word p a ha = greedyWordLocalIso ts d word q a ha) : p = q := by
  have he : adjacentPeakEncoding ts d a (greedyWordPeakPattern ts d word p a ha) =
      adjacentPeakEncoding ts d a (greedyWordPeakPattern ts d word q a ha) :=
    Prod.ext (congrArg (fun z : GreedyTerminalPattern
      (fun r : Fin n => ts (adjacentSkip a r)) d (fun r => word (adjacentSkip a r)) => z.val) hd) hi
  apply Subtype.ext
  exact congrArg (fun z : AdjacentPeakPattern ts d a => z.val)
    (adjacentPeakEncoding_injective hn ts d a he)

/-- Arbitrary actual nonzero overlaps reconstruct from one original word,
local graph isos, and the actual remaining core pattern. -/
theorem encodeGreedyPeakWord_injective (d k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool) :
    Function.Injective (encodeGreedyPeakWord d k ts word) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro p q he; exact he
    | succ k =>
      cases k with
      | zero => intro p q he; exact he
      | succ k =>
        cases k with
        | zero => intro p q he; exact he
        | succ n =>
          intro p q he
          cases ha : greedyFRPeak word with
          | none =>
            exact eq_of_heq ((encodeGreedyPeakWord_none ts d word p ha).symm.trans
              ((heq_of_eq he).trans (encodeGreedyPeakWord_none ts d word q ha)))
          | some a =>
            have hpair := eq_of_heq ((encodeGreedyPeakWord_some ts d word p a ha).symm.trans
              ((heq_of_eq he).trans (encodeGreedyPeakWord_some ts d word q a ha)))
            have hchild := ih (n+1) (by omega) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)) (congrArg Prod.snd hpair)
            exact greedyWordDelete_iso_injective (by omega) ts d word p q a ha hchild
              (congrArg Prod.fst hpair)

@[instance_reducible] private noncomputable def greedyPeakWordCodeFintype (d : ℕ) :
    (k : ℕ) → (ts : Fin k → Quantitative.DerivationTree) → (word : Fin k → Bool × Bool) →
      Fintype (GreedyPeakWordCode d k ts word)
  | 0,ts,word => by
      change Fintype (GreedyTerminalPattern ts d word)
      exact Fintype.ofFinite _
  | 1,ts,word => by
      change Fintype (GreedyTerminalPattern ts d word)
      exact Fintype.ofFinite _
  | 2,ts,word => by
      change Fintype (GreedyTerminalPattern ts d word)
      exact Fintype.ofFinite _
  | n+3,ts,word => by
    cases ha : greedyFRPeak word with
    | none =>
      change Fintype (match greedyFRPeak word with
        | none => GreedyTerminalPattern ts d word
        | some a => FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
            GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)))
      rw [ha]
      exact Fintype.ofFinite _
    | some a =>
      change Fintype (match greedyFRPeak word with
        | none => GreedyTerminalPattern ts d word
        | some a => FinalPeakIso (fun i => ts (peakRotation a.castSucc i)) ×
            GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
              (fun r => word (adjacentSkip a r)))
      rw [ha]
      letI : Fintype (GreedyPeakWordCode d (n+1) (fun r => ts (adjacentSkip a r))
        (fun r => word (adjacentSkip a r))) := greedyPeakWordCodeFintype d (n+1) _ _
      infer_instance
termination_by structural k _ _ => k

noncomputable instance greedyPeakWordCodeFiniteType (d k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word : Fin k → Bool × Bool) :
    Fintype (GreedyPeakWordCode d k ts word) := greedyPeakWordCodeFintype d k ts word

abbrev GreedyNonzeroPattern {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :=
  {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) // overlapMoment d p ≠ 0}

noncomputable def greedyPeakWordEncoding {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (p : GreedyNonzeroPattern ts d) :
    Σ word : Fin k → Bool × Bool, GreedyPeakWordCode d k ts word :=
  ⟨blockFRWord p.val,encodeGreedyPeakWord d k ts _ ⟨p.val,p.property,rfl⟩⟩

private theorem encodeGreedyPeakWord_heq_of_word_eq (d k : ℕ)
    (ts : Fin k → Quantitative.DerivationTree) (word words : Fin k → Bool × Bool)
    (hw : word = words) (p : GreedyTerminalPattern ts d words) :
    HEq (encodeGreedyPeakWord d k ts word ⟨p.val,p.property.1,hw.trans p.property.2⟩)
      (encodeGreedyPeakWord d k ts words p) := by
  subst words
  rfl

theorem greedyPeakWordEncoding_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (greedyPeakWordEncoding ts d) := by
  intro p q he
  have hw := congrArg (fun z : Σ word : Fin k → Bool × Bool, GreedyPeakWordCode d k ts word => z.1) he
  have hc := (Sigma.mk.inj_iff.mp he).2
  have hsame := encodeGreedyPeakWord_heq_of_word_eq d k ts
    (blockFRWord p.val) (blockFRWord q.val) hw
    (⟨q.val,q.property,rfl⟩ : GreedyTerminalPattern ts d (blockFRWord q.val))
  have hcodes := eq_of_heq (hc.trans hsame.symm)
  apply Subtype.ext
  exact congrArg (fun z : GreedyTerminalPattern ts d (blockFRWord p.val) => z.val)
    (encodeGreedyPeakWord_injective d k ts _ hcodes)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
