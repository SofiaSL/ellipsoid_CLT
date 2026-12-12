import graph.tuple_chain_geometry
import graph.horizontal.backtrack_occurrence
import graph.partially_centered_trace_overlap
import graph.dimension_deficit

/-!
# Interval labels

This module collects the following parts, each in its own section:

- `chain_labels`: Literal original-factor labels of one injectively labeled chain
- `collision_marked_gap`: Surviving compensated collision copies have actual S steps
- `interval_labels`: Actual injective-tail labelings inside a literal trace word
-/

/-! ## `chain_labels` -/

section

/-!
# Literal original-factor labels of one injectively labeled chain

The original factor labels are restrictions of the actual chain embeddings.
This identifies every nonfresh source/chain collision with a literal collision
against an original factor, excluding exactly the first incoming boundary.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry

def chainSquareLabels (n : ℕ) (τ : Fin n → FramedShape) {m : ℕ}
    (s : Fin (chain (List.ofFn τ)).toShape.squares ↪ Fin m) (i : Fin n) :
    Fin (τ i).toShape.squares ↪ Fin m := (actualEmbedding n τ i).square.trans s

def chainCircleLabels (n : ℕ) (τ : Fin n → FramedShape) {d : ℕ}
    (c : Fin (chain (List.ofFn τ)).toShape.circles ↪ Fin d) (i : Fin n) :
    Fin (τ i).toShape.circles ↪ Fin d := (actualEmbedding n τ i).circle.trans c

theorem chainSquareLabels_disjoint (n : ℕ) (τ : Fin n → FramedShape) {m : ℕ}
    (s : Fin (chain (List.ofFn τ)).toShape.squares ↪ Fin m)
    (i j : Fin n) (hij : i≠j) (a : Fin (τ i).toShape.squares) (b : Fin (τ j).toShape.squares) :
    chainSquareLabels n τ s i a≠chainSquareLabels n τ s j b := by
  intro he
  exact actual_square_disjoint n τ i j hij a b (s.injective he)

theorem actual_circle_left_iff (n : ℕ) (τ : Fin (n+1) → FramedShape)
    (i : Fin (n+1)) (b : Fin (τ i).toShape.circles) :
    (actualEmbedding (n+1) τ i).circle b=(chain (List.ofFn τ)).toShape.left ↔
      i=0 ∧ b=(τ i).toShape.left := by
  constructor
  · intro hb
    obtain ⟨hi,hb⟩ := actual_incoming_unique (n+1) τ (by omega) i b hb
    exact ⟨Fin.ext hi,hb⟩
  · rintro ⟨rfl,rfl⟩
    exact actual_zero_left n τ

theorem chainCircleLabels_incoming_iff (n : ℕ) (τ : Fin (n+1) → FramedShape) {d : ℕ}
    (c : Fin (chain (List.ofFn τ)).toShape.circles ↪ Fin d)
    (i : Fin (n+1)) (b : Fin (τ i).toShape.circles) :
    chainCircleLabels (n+1) τ c i b=c (chain (List.ofFn τ)).toShape.left ↔
      i=0 ∧ b=(τ i).toShape.left := by
  rw [← actual_circle_left_iff]
  exact c.injective.eq_iff

/-- A literal source collision with an original tail factor. The only omitted
circle equality is source-right = first-tail-left. -/
def PairLabeling.ChainNonfresh {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m) : Prop :=
  (∃ i : Fin (n+1), ∃ a : Fin σ.toShape.squares, ∃ b : Fin (τ i).toShape.squares,
    L.leftSquare a=chainSquareLabels (n+1) τ L.rightSquare i b) ∨
  (∃ i : Fin (n+1), ∃ a : Fin σ.toShape.circles, ∃ b : Fin (τ i).toShape.circles,
    L.leftCircle a=chainCircleLabels (n+1) τ L.rightCircle i b ∧
      (a≠σ.toShape.right ∨ i≠0 ∨ b≠(τ i).toShape.left))

theorem PairLabeling.not_fresh_iff_chainNonfresh {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m) :
    ¬L.Fresh ↔ L.ChainNonfresh := by
  rw [L.not_fresh_iff]
  constructor
  · intro h
    rcases h with ⟨a,b,hab⟩ | ⟨a,b,hab,hbad⟩
    · obtain ⟨i,c,rfl⟩ := actual_square_cover (n+1) τ b
      exact Or.inl ⟨i,a,c,hab⟩
    · obtain ⟨i,c,rfl⟩ := actual_circle_cover (n+1) τ (by omega) b
      refine Or.inr ⟨i,a,c,hab,?_⟩
      rcases hbad with ha | hb
      · exact Or.inl ha
      · right
        by_cases hi : i=0
        · right
          intro hc
          exact hb ((actual_circle_left_iff n τ i c).mpr ⟨hi,hc⟩)
        · exact Or.inl hi
  · intro h
    rcases h with ⟨i,a,b,hab⟩ | ⟨i,a,b,hab,hbad⟩
    · exact Or.inl ⟨a,(actualEmbedding (n+1) τ i).square b,hab⟩
    · refine Or.inr ⟨a,(actualEmbedding (n+1) τ i).circle b,hab,?_⟩
      rcases hbad with ha | hi | hb
      · exact Or.inl ha
      · right
        intro he
        exact hi ((actual_circle_left_iff n τ i b).mp he).1
      · right
        intro he
        exact hb ((actual_circle_left_iff n τ i b).mp he).2

/-- Full source identification with the first original factor of a positive
chain, including the terminal one-factor case. -/
def PairLabeling.BacktracksHead {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m) : Prop :=
  ∃ e : Iso σ.toShape.transpose (τ 0).toShape,
    (∀ a, L.leftSquare a=chainSquareLabels (n+1) τ L.rightSquare 0 (e.square a)) ∧
    (∀ b, L.leftCircle b=chainCircleLabels (n+1) τ L.rightCircle 0 (e.circle b))

/-- Transfer the same vertex maps between the two equivalent reversed-boundary
conventions. Edge indices are unchanged by transpose. -/
def reversedBoundaryIso {σ τ : BipartiteShape} (e : Iso σ.transpose τ) : Iso σ τ.transpose where
  square := e.square
  circle := e.circle
  left := e.right
  right := e.left
  edge := e.edge

def reversedBoundaryIsoSymm {σ τ : BipartiteShape} (e : Iso σ τ.transpose) : Iso σ.transpose τ where
  square := e.square
  circle := e.circle
  left := e.right
  right := e.left
  edge := e.edge

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `collision_marked_gap` -/

section

/-!
# Surviving compensated collision copies have actual S steps

An adjacent F/R pair is closed under the genuine global Wick mate map.
Consequently a partially centered matched pair cannot survive inside an
S-free nonfresh copy. Together with the nonbacktracking alternative this
gives one actual S step per disjoint residual copy, and hence deficit at
least `q` for `2q` copies. No dimension-loss or counting conclusion is a
hypothesis. The injective-tail conditions remain explicit geometric data
to be supplied by the actual compensated label expansion.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem adjacent_FR_mate_stays_pair {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i n : Fin k) (hn : n.val = i.val+1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p n)
    (a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape))
    (ha : a.1.1 = i ∨ a.1.1 = n) : (W.mate a).1.1 = i ∨ (W.mate a).1.1 = n := by
  obtain ⟨e,heS,_⟩ := adjacent_F_R_reversed_iso ts d p h i n hn hF hR
  have hrep : ∀ t : Fin k, ∀ b : Fin (Cactus.encode (ts t)).toShape.squares,
      t = i ∨ t = n → ∃ c : Fin (Cactus.encode (ts i)).toShape.squares,
        Quotient.mk p.square ⟨t,b⟩ = Quotient.mk p.square ⟨i,c⟩ := by
    intro t b ht
    rcases ht with ht | ht
    · subst t
      exact ⟨b,rfl⟩
    · subst t
      let c := e.square.symm b
      have hc := congrArg
        (fun z : Fin (Cactus.encode (ts n)).toShape.squares => Quotient.mk p.square ⟨n,z⟩)
        (e.square.apply_symm_apply b)
      exact ⟨c,hc.symm.trans (heS c)⟩
  obtain ⟨b,hb⟩ := hrep a.1.1 a.1.2.1 ha
  exact adjacent_F_R_square_exclusive p i n hn hF hR b (e.square b) (heS b)
    (W.mate a).1.1 (W.mate a).1.2.1 ((W.mate_square_class a).trans hb)

theorem adjacent_FR_pair_copy_isolated {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i n : Fin k) (hn : n.val = i.val+1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p n)
    {G : Type*} (group : Fin k → G) (g : G)
    (hgroup : ∀ t, group t = g ↔ t = i ∨ t = n) : WickCopyIsolated group W g := by
  intro a ha
  exact (hgroup (W.mate a).1.1).mpr
    (adjacent_FR_mate_stays_pair ts d p h W i n hn hF hR a ((hgroup a.1.1).mp ha))

/-- A surviving centered matched subfactor really crosses out of its
two-block pair. The other groups, including its random tail, stay uncentered. -/
theorem marked_pair_survivor_crosses_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (h : Disjoint marked (wickIsolatedCopies group W)) (g : G) (hg : g∈marked)
    (i n : Fin k) (hgroup : ∀ t, group t = g ↔ t = i ∨ t = n) :
    ∃ a : FourierSlotOccurrence τ, (a.1.1 = i ∨ a.1.1 = n) ∧
      (W.mate a).1.1 ≠ i ∧ (W.mate a).1.1 ≠ n := by
  obtain ⟨a,ha,hout⟩ := crossing_slot_of_marked_disjoint_isolatedCopies
    group marked W h g hg
  refine ⟨a,(hgroup a.1.1).mp ha,?_,?_⟩
  · intro hm
    exact hout ((hgroup (W.mate a).1.1).mpr (Or.inl hm))
  · intro hm
    exact hout ((hgroup (W.mate a).1.1).mpr (Or.inr hm))

/-- A genuine nonbacktracking collision, or a matched pair with an actual
external mate, cannot lie in an S-free injective-tail interval. -/
theorem nonfresh_supported_copy_has_S {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i n j : Fin k) (hn : n.val = i.val+1) (hnj : n ≤ j)
    (hsquare : ∀ u r, i < u → u ≤ j → i < r → r ≤ j → u ≠ r →
      ∀ a : Fin (Cactus.encode (ts u)).toShape.squares,
      ∀ b : Fin (Cactus.encode (ts r)).toShape.squares,
        ¬p.square.r ⟨u,a⟩ ⟨r,b⟩)
    (hincoming : ∀ r, i < r → r ≤ j →
      ∀ b : Fin (Cactus.encode (ts r)).toShape.circles,
      p.circle.r ⟨n,(Cactus.encode (ts n)).toShape.left⟩ ⟨r,b⟩ →
        r = n ∧ b = (Cactus.encode (ts r)).toShape.left)
    (hnonfresh : IntervalNonfresh p i n j)
    (hsupported : ¬QuotientReversedIso ts p i n ∨
      ∃ a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape),
        (a.1.1 = i ∨ a.1.1 = n) ∧ (W.mate a).1.1 ≠ i ∧ (W.mate a).1.1 ≠ n) :
    ∃ s : Fin k, i ≤ s ∧ s ≤ j ∧ MiddleBlockStep p s := by
  classical
  by_contra hno
  have hNoS : ∀ t, i ≤ t → t ≤ j → FirstBlockStep p t ∨ LastBlockStep p t := by
    intro t hit htj
    rcases blockStep_trichotomy p t with hf | hr | hs
    · exact Or.inl hf
    · exact Or.inr hr
    · exact False.elim (hno ⟨t,hit,htj,hs⟩)
  obtain ⟨hF,hR,hiso⟩ := SFree_nonfresh_tail_first_backtracks
    ts d p h i n j hn hnj hNoS hsquare hincoming hnonfresh
  rcases hsupported with hniso | ⟨a,ha,hmi,hmn⟩
  · exact hniso hiso
  · exact (adjacent_FR_mate_stays_pair ts d p h W i n hn hF hR a ha).elim hmi hmn

/-- Disjoint copy colors give the actual injection into S steps; no
capacity bound or arbitrary choice of time labels is assumed. -/
theorem card_copies_le_middleStepCount {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {C : Type*} [Fintype C]
    (copy : Fin k → C)
    (hgap : ∀ c : C, ∃ s : Fin k, copy s = c ∧ MiddleBlockStep p s) :
    Fintype.card C ≤ middleStepCount p := by
  classical
  choose step hcopy hstep using hgap
  let f : C → {s : Fin k // MiddleBlockStep p s} := fun c => ⟨step c,hstep c⟩
  have hf : Function.Injective f := by
    intro c c' he
    have hh := congrArg (fun s : {s : Fin k // MiddleBlockStep p s} => copy s.val) he
    exact (hcopy c).symm.trans (hh.trans (hcopy c'))
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_subtype,middleStepCount] using hc

theorem traceOrder_le_dimensionDeficit_of_copy_S_steps {k q : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (copy : Fin k → Fin (2*q))
    (hgap : ∀ c : Fin (2*q), ∃ s : Fin k, copy s = c ∧ MiddleBlockStep p s) :
    (q : ℤ) ≤ dimensionDeficit ts p := by
  have hc := card_copies_le_middleStepCount p copy hgap
  simp only [Fintype.card_fin] at hc
  have hc' : (2*(q : ℤ)) ≤ middleStepCount p := by exact_mod_cast hc
  have hs := middleStepCount_le_twice_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `interval_labels` -/

section

/-!
# Actual injective-tail labelings inside a literal trace word

An interval labeling stores the actual PairLabeling used by the product
expansion and its literal restrictions to the original occurrence labels.
The two tail properties required by the collision gap theorem are consequences
of these injective labels; neither property is an independent hypothesis.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape HorizontalJoin

/-- Source followed by n+1 positive tail factors, with no wrap in the word. -/
def sourceBlock {K : ℕ} (start n : ℕ) (hend : start+n+1< K) : Fin K :=
  ⟨start,by omega⟩

def tailBlock {K : ℕ} (start n : ℕ) (hend : start+n+1< K) : Fin (n+1) ↪ Fin K where
  toFun t := ⟨start+1+t.val,by have := t.isLt; omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have hh : start+1+a.val=start+1+b.val := congrArg Fin.val h
    omega

def firstBlock {K : ℕ} (start n : ℕ) (hend : start+n+1< K) : Fin K := tailBlock start n hend 0

def lastBlock {K : ℕ} (start n : ℕ) (hend : start+n+1< K) : Fin K :=
  tailBlock start n hend (Fin.last n)

abbrev tailShapes {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (start n : ℕ) (hend : start+n+1< K) (t : Fin (n+1)) : FramedShape :=
  Cactus.encode (ts (tailBlock start n hend t))

theorem source_lt_tail {K : ℕ} (start n : ℕ) (hend : start+n+1< K) (t : Fin (n+1)) :
    sourceBlock start n hend < tailBlock start n hend t := by
  change start < start+1+t.val
  omega

theorem tail_le_last {K : ℕ} (start n : ℕ) (hend : start+n+1< K) (t : Fin (n+1)) :
    tailBlock start n hend t ≤ lastBlock start n hend := by
  change start+1+t.val ≤ start+1+n
  have := t.isLt
  omega

theorem tailBlock_cover {K : ℕ} (start n : ℕ) (hend : start+n+1< K) (r : Fin K)
    (hr : sourceBlock start n hend < r) (hrlast : r ≤ lastBlock start n hend) :
    ∃ t : Fin (n+1), tailBlock start n hend t=r := by
  have hr' : start< r.val := hr
  have hrj : r.val ≤ start+1+n := hrlast
  refine ⟨⟨r.val-(start+1),by omega⟩,Fin.ext ?_⟩
  change start+1+(r.val-(start+1))=r.val
  omega

/-- These equalities are the literal label bookkeeping supplied by a product
term, rather than a geometry or counting assumption. -/
structure IntervalLabeling {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
    (start n : ℕ) (hend : start+n+1< K) where
  labels : PairLabeling (Cactus.encode (ts (sourceBlock start n hend)))
    (chain (List.ofFn (tailShapes ts start n hend))) d m
  sourceSquare : ∀ a, labels.leftSquare a=l.square ⟨sourceBlock start n hend,a⟩
  sourceCircle : ∀ b, labels.leftCircle b=l.circle ⟨sourceBlock start n hend,b⟩
  tailSquare : ∀ t a, chainSquareLabels (n+1) (tailShapes ts start n hend) labels.rightSquare t a=
    l.square ⟨tailBlock start n hend t,a⟩
  tailCircle : ∀ t b, chainCircleLabels (n+1) (tailShapes ts start n hend) labels.rightCircle t b=
    l.circle ⟨tailBlock start n hend t,b⟩

variable {K d m : ℕ} {ts : Fin K → Quantitative.DerivationTree}
  {l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m}
  {start n : ℕ} {hend : start+n+1< K}

/-- Distinct tail factors have disjoint actual sample classes. -/
theorem IntervalLabeling.tail_square_disjoint (L : IntervalLabeling ts l start n hend)
    (u r : Fin K) (hu : sourceBlock start n hend< u) (huj : u≤ lastBlock start n hend)
    (hr : sourceBlock start n hend< r) (hrj : r≤ lastBlock start n hend) (hur : u≠r)
    (a : Fin (Cactus.encode (ts u)).toShape.squares)
    (b : Fin (Cactus.encode (ts r)).toShape.squares) :
    ¬l.pattern.square.r ⟨u,a⟩ ⟨r,b⟩ := by
  obtain ⟨i,rfl⟩ := tailBlock_cover start n hend u hu huj
  obtain ⟨j,rfl⟩ := tailBlock_cover start n hend r hr hrj
  intro he
  change l.square ⟨tailBlock start n hend i,a⟩=l.square ⟨tailBlock start n hend j,b⟩ at he
  rw [← L.tailSquare i a,← L.tailSquare j b] at he
  exact chainSquareLabels_disjoint (n+1) (tailShapes ts start n hend) L.labels.rightSquare
    i j (fun hij => hur (congrArg (tailBlock start n hend) hij)) a b he

/-- The incoming tail circle is unique among every original tail factor. -/
theorem IntervalLabeling.tail_incoming_unique (L : IntervalLabeling ts l start n hend)
    (r : Fin K) (hr : sourceBlock start n hend< r) (hrj : r≤ lastBlock start n hend)
    (b : Fin (Cactus.encode (ts r)).toShape.circles)
    (he : l.pattern.circle.r
      ⟨firstBlock start n hend,(Cactus.encode (ts (firstBlock start n hend))).toShape.left⟩ ⟨r,b⟩) :
    r=firstBlock start n hend ∧ b=(Cactus.encode (ts r)).toShape.left := by
  obtain ⟨i,rfl⟩ := tailBlock_cover start n hend r hr hrj
  change l.circle ⟨firstBlock start n hend,(tailShapes ts start n hend 0).toShape.left⟩=
    l.circle ⟨tailBlock start n hend i,b⟩ at he
  have hf := HorizontalChainGeometry.actual_zero_left n (tailShapes ts start n hend)
  have hlabel : chainCircleLabels (n+1) (tailShapes ts start n hend) L.labels.rightCircle i b=
      L.labels.rightCircle (chain (List.ofFn (tailShapes ts start n hend))).toShape.left := by
    calc
      _ = l.circle ⟨tailBlock start n hend i,b⟩ := L.tailCircle i b
      _ = l.circle ⟨firstBlock start n hend,(tailShapes ts start n hend 0).toShape.left⟩ := he.symm
      _ = chainCircleLabels (n+1) (tailShapes ts start n hend) L.labels.rightCircle 0
          (tailShapes ts start n hend 0).toShape.left := (L.tailCircle 0 _).symm
      _ = _ := congrArg L.labels.rightCircle hf
  obtain ⟨hi,hb⟩ := (chainCircleLabels_incoming_iff n (tailShapes ts start n hend)
    L.labels.rightCircle i b).mp hlabel
  exact ⟨congrArg (tailBlock start n hend) hi,hb⟩

/-- The actual finite pair-label collision is exactly the interval collision
used in the verified no-S and marked-gap arguments. -/
theorem IntervalLabeling.nonfresh_iff (L : IntervalLabeling ts l start n hend) :
    ¬L.labels.Fresh ↔ IntervalNonfresh l.pattern (sourceBlock start n hend)
      (firstBlock start n hend) (lastBlock start n hend) := by
  rw [L.labels.not_fresh_iff_chainNonfresh]
  constructor
  · intro h
    rcases h with ⟨t,a,b,hab⟩ | ⟨t,a,b,hab,hbad⟩
    · refine ⟨tailBlock start n hend t,source_lt_tail start n hend t,
        tail_le_last start n hend t,Or.inl ⟨a,b,?_⟩⟩
      change l.square ⟨sourceBlock start n hend,a⟩=l.square ⟨tailBlock start n hend t,b⟩
      rw [← L.sourceSquare a,← L.tailSquare t b]
      exact hab
    · refine ⟨tailBlock start n hend t,source_lt_tail start n hend t,
        tail_le_last start n hend t,Or.inr ⟨a,b,?_,?_⟩⟩
      · change l.circle ⟨sourceBlock start n hend,a⟩=l.circle ⟨tailBlock start n hend t,b⟩
        rw [← L.sourceCircle a,← L.tailCircle t b]
        exact hab
      · rcases hbad with ha | ht | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl (fun he => ht ((tailBlock start n hend).injective he)))
        · exact Or.inr (Or.inr hb)
  · rintro ⟨r,hr,hrj,h⟩
    obtain ⟨t,rfl⟩ := tailBlock_cover start n hend r hr hrj
    rcases h with ⟨a,b,hab⟩ | ⟨a,b,hab,hbad⟩
    · refine Or.inl ⟨t,a,b,?_⟩
      change l.square ⟨sourceBlock start n hend,a⟩=l.square ⟨tailBlock start n hend t,b⟩ at hab
      rw [← L.sourceSquare a,← L.tailSquare t b] at hab
      exact hab
    · refine Or.inr ⟨t,a,b,?_,?_⟩
      · change l.circle ⟨sourceBlock start n hend,a⟩=l.circle ⟨tailBlock start n hend t,b⟩ at hab
        rw [← L.sourceCircle a,← L.tailCircle t b] at hab
        exact hab
      · rcases hbad with ha | ht | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl (fun he => ht (congrArg (tailBlock start n hend) he)))
        · exact Or.inr (Or.inr hb)

/-- Complete actual reversed first-factor labels agree exactly with the
quotient reversed isomorphism of the source and first original tail block. -/
theorem IntervalLabeling.backtracksHead_iff (L : IntervalLabeling ts l start n hend) :
    L.labels.BacktracksHead ↔ QuotientReversedIso ts l.pattern
      (sourceBlock start n hend) (firstBlock start n hend) := by
  constructor
  · rintro ⟨e,hes,hec⟩
    refine ⟨reversedBoundaryIso e,?_,?_⟩
    · intro a
      apply Quotient.sound
      change l.square ⟨firstBlock start n hend,e.square a⟩=l.square ⟨sourceBlock start n hend,a⟩
      exact (L.tailSquare 0 (e.square a)).symm.trans ((hes a).symm.trans (L.sourceSquare a))
    · intro b
      apply Quotient.sound
      change l.circle ⟨firstBlock start n hend,e.circle b⟩=l.circle ⟨sourceBlock start n hend,b⟩
      exact (L.tailCircle 0 (e.circle b)).symm.trans ((hec b).symm.trans (L.sourceCircle b))
  · rintro ⟨e,hes,hec⟩
    refine ⟨reversedBoundaryIsoSymm e,?_,?_⟩
    · intro a
      let a' : Fin (Cactus.encode (ts (firstBlock start n hend))).toShape.squares := e.square a
      have hh : l.square ⟨firstBlock start n hend,a'⟩=l.square ⟨sourceBlock start n hend,a⟩ :=
        Quotient.exact (hes a)
      exact (L.sourceSquare a).trans (hh.symm.trans (L.tailSquare 0 a').symm)
    · intro b
      let b' : Fin (Cactus.encode (ts (firstBlock start n hend))).toShape.circles := e.circle b
      have hh : l.circle ⟨firstBlock start n hend,b'⟩=l.circle ⟨sourceBlock start n hend,b⟩ :=
        Quotient.exact (hec b)
      exact (L.sourceCircle b).trans (hh.symm.trans (L.tailCircle 0 b').symm)

/-- The no-S alternative now uses only the actual labels of the interval.
Both tail geometry conditions are internally derived above. -/
theorem IntervalLabeling.SFree_nonfresh_backtracksHead
    (L : IntervalLabeling ts l start n hend) (h : overlapMoment d l.pattern≠0)
    (hNoS : ∀ t, sourceBlock start n hend≤ t → t≤ lastBlock start n hend →
      FirstBlockStep l.pattern t ∨ LastBlockStep l.pattern t)
    (hnonfresh : ¬L.labels.Fresh) :
    FirstBlockStep l.pattern (sourceBlock start n hend) ∧
      LastBlockStep l.pattern (firstBlock start n hend) ∧ L.labels.BacktracksHead := by
  have hfirst : (firstBlock start n hend).val=(sourceBlock start n hend).val+1 := rfl
  have hfj : firstBlock start n hend≤ lastBlock start n hend := tail_le_last start n hend 0
  obtain ⟨hF,hR,hiso⟩ := SFree_nonfresh_tail_first_backtracks ts d l.pattern h
    (sourceBlock start n hend) (firstBlock start n hend) (lastBlock start n hend)
    hfirst hfj hNoS L.tail_square_disjoint L.tail_incoming_unique (L.nonfresh_iff.mp hnonfresh)
  exact ⟨hF,hR,L.backtracksHead_iff.mpr hiso⟩

/-- Actual nonbacktracking collision support, including an externally paired
compensated backtrack, forces a genuine S step. Tail separation is derived
from the original injective chain labels rather than supplied separately. -/
theorem IntervalLabeling.nonfresh_supported_has_S
    (L : IntervalLabeling ts l start n hend) (h : overlapMoment d l.pattern≠0)
    (W : OverlapWickWitness l.pattern) (hnonfresh : ¬L.labels.Fresh)
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape),
        (a.1.1=sourceBlock start n hend ∨ a.1.1=firstBlock start n hend) ∧
          (W.mate a).1.1≠sourceBlock start n hend ∧
          (W.mate a).1.1≠firstBlock start n hend) :
    ∃ s : Fin K, sourceBlock start n hend ≤ s ∧ s ≤ lastBlock start n hend ∧
      MiddleBlockStep l.pattern s := by
  apply nonfresh_supported_copy_has_S ts d l.pattern h W
    (sourceBlock start n hend) (firstBlock start n hend) (lastBlock start n hend)
    rfl (tail_le_last start n hend 0) L.tail_square_disjoint L.tail_incoming_unique
    (L.nonfresh_iff.mp hnonfresh)
  rcases hsupported with hnback | hexternal
  · exact Or.inl (fun hiso => hnback (L.backtracksHead_iff.mpr hiso))
  · exact Or.inr hexternal

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end
