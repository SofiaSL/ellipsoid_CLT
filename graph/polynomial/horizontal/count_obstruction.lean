import graph.polynomial.collision.critical_fourth
import graph.reference.quotient_extension_weight
import graph.polynomial.collision
import quantitative.polynomial
import graph.proper.orbit_deficit_allocation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Count obstruction

This module collects the following parts, each in its own section:

- `count`: Summing all finite-label extensions of a collision diagram
- `count_obstruction`: Exponential unmatched-tree mass after applying the Wick aspect discount
-/

/-! ## `count` -/

section

/-! # Summing all finite-label extensions of a collision diagram

After the mandatory identifications and the slot pairing are fixed, giving
labels to any extension gives a coloring of the mandatory quotient. The
coloring determines the complete extension, including its Wick witness.
Thus the sum over extra identifications costs at most the unrestricted
color count on the quotient, uniformly in the total cost and deficit. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick ActualMixedCollision ActualOrientedIntervals SegmentedTailTags

/-- Every coarsening of the two equivalence relations retaining the original
slot mates. There is no bound on the number of extra identifications. -/
abbrev WickLabelExtensions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) :=
  {Q : PatternWickWitness τ // p.square ≤ Q.1.square ∧ p.circle ≤ Q.1.circle ∧ Q.2.mate = W.mate}

noncomputable instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) : Fintype (WickLabelExtensions p W) :=
  Fintype.ofFinite _

private abbrev LabeledExtensions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) (d m : ℕ) :=
  Σ Q : WickLabelExtensions p W,
    (Quotient Q.val.1.square ↪ Fin m) × (Quotient Q.val.1.circle ↪ Fin d)

private def extensionColoring {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) {d m : ℕ}
    (X : LabeledExtensions p W d m) :
    (Quotient p.square → Fin m) × (Quotient p.circle → Fin d) :=
  (X.2.1 ∘ quotientProjection X.1.property.1, X.2.2 ∘ quotientProjection X.1.property.2.1)

private theorem extensionColoring_injective {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) :
    Function.Injective (extensionColoring (d:=d) (m:=m) p W) := by
  rintro ⟨⟨⟨q,U⟩,hu⟩,s,c⟩ ⟨⟨⟨r,V⟩,hv⟩,s',c'⟩ he
  have hs (a : SquareOccurrence τ) : s (Quotient.mk q.square a) = s' (Quotient.mk r.square a) :=
    congrFun (congrArg Prod.fst he) (Quotient.mk p.square a)
  have hc (a : CircleOccurrence τ) : c (Quotient.mk q.circle a) = c' (Quotient.mk r.circle a) :=
    congrFun (congrArg Prod.snd he) (Quotient.mk p.circle a)
  have hqr : q = r := by
    have h := congrArg TraceOccurrenceLabeling.pattern
      (TraceOccurrenceLabeling.ext (funext hs) (funext hc) :
        q.ofClassLabels s c = r.ofClassLabels s' c')
    simpa only [TraceOverlapPattern.ofClassLabels_pattern] using h
  subst r
  have hUV : U = V := OverlapWickWitness.mate_injective (hu.2.2.trans hv.2.2.symm)
  subst V
  have hs' : s = s' := Function.Embedding.ext fun a =>
    Quotient.inductionOn a hs
  have hc' : c = c' := Function.Embedding.ext fun a =>
    Quotient.inductionOn a hc
  subst s'
  subst c'
  rfl

/-- All class labels on all admissible extensions together use at most one
unrestricted coloring per square and circle of the mandatory quotient. -/
theorem wickLabelExtensions_count_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) (d m : ℕ) :
    (∑ Q : WickLabelExtensions p W,
      m.descFactorial (Nat.card (Quotient Q.val.1.square)) *
        d.descFactorial (Nat.card (Quotient Q.val.1.circle))) ≤
      m^(Nat.card (Quotient p.square)) * d^(Nat.card (Quotient p.circle)) := by
  classical
  have h := Nat.card_le_card_of_injective _ (extensionColoring_injective (d:=d) (m:=m) p W)
  change Nat.card (LabeledExtensions p W d m) ≤ _ at h
  unfold LabeledExtensions at h
  rw [Nat.card_sigma, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro Q _
  let : Fintype (Quotient Q.val.1.square) := Fintype.ofFinite _
  let : Fintype (Quotient Q.val.1.circle) := Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]

/-- The sum of the single-Wick weights of every extension is bounded by the
unrestricted label weight of the one mandatory diagram. -/
theorem wickLabelExtensions_mass_le {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (d m : ℕ) :
    (∑ Q : WickLabelExtensions p W, actualWickLabelFactor ts d m Q.val.1) ≤
      (m:ℝ)^(Nat.card (Quotient p.square)) * (d:ℝ)^(Nat.card (Quotient p.circle)) *
        (d:ℝ)⁻¹ ^ (2*∑ i, (ts i).cost) := by
  unfold actualWickLabelFactor
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast wickLabelExtensions_count_le p W d m

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- A fourth-moment diagram that is already its marked quotient, with one
middle step in each copy and the chronological tail restriction. A diagram
with several possible marks still occupies a single term of the sum. -/
def MinimalHorizontalFourth {n : ℕ} (ts : Fin (4*(n+2)) → DerivationTree)
    (Y : PatternWickWitness (Shapes ts)) : Prop :=
  ∃ code : Fin 4 → LiteralIntervalMarkCode (n+1) (∑ i, (Shapes ts i).vertexCount),
    let M := rectangularEndpointMarkFamily (alternatingFlip 2) code ts
    ∃ hM : M.Realized Y.1, pattern Y.2 M hM = Y.1 ∧
      (∀ c : Fin 4, ∃ i, referenceRectangularCopy 2 n i = c ∧ MiddleBlockStep Y.1 i) ∧
      blockFRWord Y.1 ∈ orientedGlobalThresholdWords (alternatingFlip 2)
        (orientedCopyTailPositions (alternatingFlip 2) (Finset.univ.filter (MiddleBlockStep Y.1)))

/-- The dimension loss already occurs in the mandatory quotient. -/
theorem MinimalHorizontalFourth.deficit {n d : ℕ} (hd : 0 < d)
    {ts : Fin (4*(n+2)) → DerivationTree} {Y : PatternWickWitness (Shapes ts)}
    (h : MinimalHorizontalFourth ts Y) : 2 ≤ dimensionDeficit ts Y.1 := by
  obtain ⟨code, hM, hmin, hgap, htail⟩ := h
  exact traceOrder_le_dimensionDeficit_of_copy_S_steps ts d Y.1
    (overlapMoment_ne_zero_of_witness ts hd Y.1 Y.2) (referenceRectangularCopy 2 n) hgap

private theorem exists_minimal_horizontal_extension {d m n : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (w : Fin (4*(n+2)) → f.support)
    (Q : PatternWickWitness (Shapes (fun i => (w i).val))) (C : Fin 4 → Bool)
    (hn : collisionFourthTerm d m C ⟨w,Q⟩ ≠ 0) (hun : ¬ PaidCollisionDeficit d ⟨w,Q⟩) :
    ∃ Y : PatternWickWitness (Shapes (fun i => (w i).val)),
      MinimalHorizontalFourth (fun i => (w i).val) Y ∧ ¬ PaidCollisionDeficit d ⟨w,Y⟩ ∧
        Y.1.square ≤ Q.1.square ∧ Y.1.circle ≤ Q.1.circle ∧ Q.2.mate = Y.2.mate := by
  let ts := fun i => (w i).val
  let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨w,Q⟩
  dsimp only [collisionFourthTerm] at hn
  split_ifs at hn with hs
  case neg => exact (hn rfl).elim
  have hz := dimensionDeficit_nonneg ts d Q.1 (overlapMoment_ne_zero_of_witness ts hd Q.1 Q.2)
  let z := (dimensionDeficit ts Q.1).toNat
  have hp := ActualOrientedIntervals.recoveredPatternSector_survivor_property (q:=2) (δ:=z)
    (Dv:=∑ i, (Shapes ts i).vertexCount) f hd X C (alternatingFlip 2) hs.1 hs.2
    (right_ne_zero_of_mul hn) (Int.toNat_of_nonneg hz).symm
    (fun i => Finset.single_le_sum (f:=fun i => (Shapes ts i).vertexCount) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  obtain ⟨code,hM,hgap,htail⟩ := hp.marked
  let M := rectangularEndpointMarkFamily (alternatingFlip 2) code ts
  let p := pattern Q.2 M hM
  let V := MinimalMarkedWick.witness Q.2 M hM
  have hm : V.mate = Q.2.mate := Equiv.ext (witness_mate Q.2 M hM)
  have hbound := pattern_le_original Q.2 M hM
  have hself := marks_realized_pattern Q.2 M hM
  refine ⟨⟨p,V⟩,⟨code,hself,pattern_eq_of_mate_eq V Q.2 M hself hM hm,hgap,htail⟩,?_,
    hbound.1,hbound.2,hm.symm⟩
  intro hpay
  apply hun
  have hloss := dimensionDeficit_sub_of_refinement ts p Q.1 hbound.1 hbound.2
  have hdef : dimensionDeficit ts p ≤ dimensionDeficit ts Q.1 := by omega
  refine ⟨hpay.1.trans hdef, hpay.2.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d)
  have hdef' : (dimensionDeficit ts p:ℝ) ≤ dimensionDeficit ts Q.1 := by exact_mod_cast hdef
  exact div_le_div_of_nonneg_right (by linarith only [hdef']) (by norm_num)

/-- The unrestricted row and coordinate assignments on a given minimal
horizontal quotient. This directly includes the Gaussian slot scaling. -/
noncomputable def horizontalCoreLabelWeight {k : ℕ} (ts : Fin k → DerivationTree)
    (d m : ℕ) (p : TraceOverlapPattern (Shapes ts)) : ℝ :=
  (m:ℝ)^(Nat.card (Quotient p.square)) * (d:ℝ)^(Nat.card (Quotient p.circle)) *
    (d:ℝ)⁻¹^(2*∑ i, (ts i).cost)

private theorem sum_extension_ite {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (d m : ℕ) :
    (∑ Q : PatternWickWitness (Shapes ts),
      if p.square ≤ Q.1.square ∧ p.circle ≤ Q.1.circle ∧ Q.2.mate = W.mate
      then actualWickLabelFactor ts d m Q.1 else 0) ≤ horizontalCoreLabelWeight ts d m p := by
  classical
  rw [←Finset.sum_filter]
  apply le_trans _ (wickLabelExtensions_mass_le ts p W d m)
  exact le_of_eq (Finset.sum_subtype _ (by intro Q; simp) _)

/-- A single sum over the minimal quotients. The input word and its
coefficient remain fixed, and no extension or choice of marks is counted. -/
noncomputable def minimalHorizontalWordMass {n : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin (4*(n+2)) → f.support) (d m : ℕ) : ℝ :=
  let ts := fun i => (w i).val
  (∏ i, |f (ts i)|) * ∑ Y : PatternWickWitness (Shapes ts),
    if MinimalHorizontalFourth ts Y ∧ ¬PaidCollisionDeficit d ⟨w,Y⟩
    then horizontalCoreLabelWeight ts d m Y.1 else 0

/-- Each unpaid fourth-moment sector is covered by its mandatory diagrams,
even when the original deficit is larger than the mandatory deficit. -/
theorem unpaid_fourth_word_le_minimal_mass {d m n : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (w : Fin (4*(n+2)) → f.support) (C : Fin 4 → Bool) :
    (∑ Q : PatternWickWitness (Shapes (fun i => (w i).val)),
      |if PaidCollisionDeficit d ⟨w,Q⟩ then 0 else collisionFourthTerm d m C ⟨w,Q⟩|) ≤
        minimalHorizontalWordMass w d m := by
  classical
  let ts := fun i => (w i).val
  let YS := PatternWickWitness (Shapes ts)
  let good := fun Y : YS => MinimalHorizontalFourth ts Y ∧ ¬PaidCollisionDeficit d ⟨w,Y⟩
  let ext := fun Y Q : YS => Y.1.square ≤ Q.1.square ∧ Y.1.circle ≤ Q.1.circle ∧ Q.2.mate=Y.2.mate
  let a := ∏ i, |f (ts i)|
  let L := fun Q : YS => actualWickLabelFactor ts d m Q.1
  let u := fun Y Q : YS => if good Y ∧ ext Y Q then L Q else 0
  have ha : 0 ≤ a := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hu (Y Q : YS) : 0 ≤ u Y Q := by dsimp only [u]; split_ifs <;> first | exact actualWickLabelFactor_nonneg .. | exact le_rfl
  have hpoint (Q : YS) :
      |if PaidCollisionDeficit d ⟨w,Q⟩ then 0 else collisionFourthTerm d m C ⟨w,Q⟩| ≤
        a*(∑ Y : YS, u Y Q) := by
    have hnn : 0 ≤ a*(∑ Y : YS, u Y Q) := mul_nonneg ha (Finset.sum_nonneg fun _ _ => hu _ _)
    split_ifs with hpaid
    · simpa only [abs_zero] using hnn
    by_cases hz : collisionFourthTerm d m C ⟨w,Q⟩ = 0
    · simpa only [hz,abs_zero] using hnn
    obtain ⟨Y,hY,hpaid',he₁,he₂,hW⟩ := exists_minimal_horizontal_extension hd w Q C hz hpaid
    have hsub := Finset.single_le_sum (f:=fun Y : YS => u Y Q) (fun i _ => hu i Q) (Finset.mem_univ Y)
    rw [show u Y Q=L Q from ite_eq_left ⟨⟨hY,hpaid'⟩,he₁,he₂,hW⟩] at hsub
    apply le_trans _ (mul_le_mul_of_nonneg_left hsub ha)
    dsimp only [collisionFourthTerm]
    split_ifs
    · exact le_of_eq (by rw [abs_mul,Finset.abs_prod,abs_of_nonneg (actualWickLabelFactor_nonneg ..)])
    · rw [abs_zero]; exact mul_nonneg ha (actualWickLabelFactor_nonneg ..)
  apply (Finset.sum_le_sum (fun Q _ => hpoint Q)).trans
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  apply Finset.sum_le_sum
  intro Y _
  change (∑ Q : YS, u Y Q) ≤ (if good Y then horizontalCoreLabelWeight ts d m Y.1 else 0)
  by_cases hg : good Y
  · simp only [u,hg,true_and,ite_true]
    exact sum_extension_ite ts Y.1 Y.2 d m
  · simp [u,hg]

/-- Absolute mass of the remaining compulsory diagrams over the tested levels. -/
noncomputable def minimalHorizontalFourthMass (d m J : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  16 * ∑ s ∈ Finset.Ico 1 J, ∑ w : Fin (4*(s-1+2)) → f.support,
    minimalHorizontalWordMass w d m

theorem unpaid_fourth_abs_le_minimal_mass {d m J : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ) :
    |unpaidCollisionFourthMoment d m J f| ≤ minimalHorizontalFourthMass d m J f := by
  classical
  unfold unpaidCollisionFourthMoment minimalHorizontalFourthMass
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro s hs
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _C : Fin 4 → Bool, ∑ w : Fin (4*(s-1+2)) → f.support, minimalHorizontalWordMass w d m := by
      apply Finset.sum_le_sum
      intro C _
      rw [Fintype.sum_sigma]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro w _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (unpaid_fourth_word_le_minimal_mass hd w C)
    _ = _ := by simp [Fintype.card_pi,Finset.prod_const]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

namespace EllipsoidFitting.Quantitative.polynomialWitness
open Filter Topology MeasureTheory
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof.CorePhysical HorizontalJoin
open scoped Matrix.Norms.L2Operator

/-- A bound on the mandatory quotients suffices for the horizontal probability
at the polynomial witness. Optional identifications are summed exactly at
the counting step before applying the moment bound. -/
theorem horizontal_collision_of_minimal_fourth (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 ≤ 1) (hc : ∀ᶠ d in atTop, ∀ j, |c d j| ≤ 5)
    (hu : Tendsto (fun d => (polynomialDegree d:ℝ)^20 * minimalHorizontalFourthMass d (m d)
      (polynomialEscapeLength polynomialDegree d)
      (retained (c d) (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d))) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
      polynomialCollisionRadius polynomialDegree d/2 < ‖randomCollisionPart
        (retained (c d) (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0) := by
  apply horizontal_collision_of_unpaid_fourth m c hm hc
  apply squeeze_zero_norm' _ hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left (unpaid_fourth_abs_le_minimal_mass hd _) (by positivity)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `count_obstruction` -/

section

/-! # Exponential unmatched-tree mass after applying the Wick aspect discount

Even the binary part of the calibrated witness grammar has an exponentially
growing absolute tree sum after multiplying each coefficient by
`sqrt(γ/2)^cost`. This tests estimates that sum an unmatched tree
independently of its other Wick partners. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

/-- Absolute one-tree weight with a per-unit-cost discount. -/
noncomputable def discountedRetainedMass (b : ℕ → ℝ) (L D S : ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ DerivationCode.treesUpTo S, |fullCoefficient b L D t| * x^t.cost

private theorem discountedRetainedMass_mono (b : ℕ → ℝ) (L D : ℕ) {S T : ℕ} (h : S ≤ T)
    {x : ℝ} (hx : 0 ≤ x) :
    discountedRetainedMass b L D S x ≤ discountedRetainedMass b L D T x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    exact (DerivationCode.mem_treesUpTo T t).mpr (((DerivationCode.mem_treesUpTo S t).mp ht).trans h)
  · intro _ _ _; positivity

private abbrev SmallTree (s : ℕ) := ↥(DerivationCode.treesUpTo s)
private def binaryParent {S T : ℕ} (i : Fin 6 × Option (SmallTree S × SmallTree T)) : DerivationTree :=
  .node i.1.val (match i.2 with | none => [] | some q => [q.1.val,q.2.val])

private theorem binaryParent_injective (S T : ℕ) : Function.Injective (@binaryParent S T) := by
  rintro ⟨l,a⟩ ⟨l',b⟩ h
  have hh := DerivationTree.node.inj h
  have hl : l = l' := Fin.ext hh.1
  subst l'
  cases a with
  | none => cases b <;> simp_all [binaryParent]
  | some u =>
    cases b with
    | none => simp_all [binaryParent]
    | some v =>
      have hi := hh.2
      simp only [List.cons.injEq, and_true] at hi
      exact congrArg (fun z => (l,some z)) (Prod.ext (Subtype.ext hi.1) (Subtype.ext hi.2))

private def rootDiscount (x : ℝ) : ℝ := ∑ l : Fin 6, x^(l.val+1)

private theorem binary_mass_step (b : ℕ → ℝ) {L D : ℕ} (hL : 5 ≤ L) (hD : 2 ≤ D)
    (S T : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rootDiscount x * (|b 0| + |b 2| * discountedRetainedMass b L D S x *
      discountedRetainedMass b L D T x) ≤ discountedRetainedMass b L D (S+T+6) x := by
  classical
  let wt := fun t : DerivationTree => |fullCoefficient b L D t| * x^t.cost
  let I := Fin 6 × Option (SmallTree S × SmallTree T)
  have hcode : (Finset.univ : Finset I).image binaryParent ⊆ DerivationCode.treesUpTo (S+T+6) := by
    intro t ht
    obtain ⟨⟨l,a⟩,_,rfl⟩ := Finset.mem_image.mp ht
    apply (DerivationCode.mem_treesUpTo _ _).mpr
    have hl := l.isLt
    cases a with
    | none => simp [binaryParent,DerivationTree.cost_node]; omega
    | some u =>
      have hS := (DerivationCode.mem_treesUpTo S u.1.val).mp u.1.property
      have hT := (DerivationCode.mem_treesUpTo T u.2.val).mp u.2.property
      simp only [binaryParent, DerivationTree.cost_node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  have hsum (s : ℕ) : (∑ a : SmallTree s, wt a.val) = discountedRetainedMass b L D s x :=
    Finset.sum_coe_sort _ _
  have hword (l : Fin 6) :
      (∑ a : Option (SmallTree S × SmallTree T), wt (binaryParent (l,a))) =
      x^(l.val+1) * (|b 0| + |b 2| * discountedRetainedMass b L D S x * discountedRetainedMass b L D T x) := by
    have hl : l.val ≤ L := by have := l.isLt; omega
    have hleaf : wt (binaryParent (l,(none : Option (SmallTree S × SmallTree T)))) =
        x^(l.val+1)*|b 0| := by
      simp [wt,binaryParent,fullCoefficient,hl,DerivationTree.cost_node,abs_mul,abs_pow,Nat.add_comm,mul_comm]
    have hbranch (a : SmallTree S × SmallTree T) : wt (binaryParent (l,some a)) =
        (x^(l.val+1)*|b 2|)*(wt a.1.val * wt a.2.val) := by
      simp [wt,binaryParent,fullCoefficient,hl,hD,DerivationTree.cost_node,abs_mul,abs_pow,pow_add]
      ring
    rw [Fintype.sum_option,hleaf]
    simp_rw [hbranch,←Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,hsum,hsum]
    ring
  calc
    _ = ∑ i : I, wt (binaryParent i) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hword]
      rw [←Finset.sum_mul]
      rfl
    _ = ∑ t ∈ (Finset.univ : Finset I).image binaryParent,wt t :=
      (Finset.sum_image (fun _ _ _ _ h => binaryParent_injective S T h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcode (fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _))

private theorem discounted_mass_nonneg (b : ℕ → ℝ) (L D S : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ discountedRetainedMass b L D S x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)

private theorem rootDiscount_lower {x : ℝ} (hx : 49/100 ≤ x) : 9/10 ≤ rootDiscount x := by
  calc
    (9/10:ℝ) ≤ rootDiscount (49/100) := by norm_num [rootDiscount,Fin.sum_univ_succ]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (by norm_num) hx _

private theorem discounted_mass_step (b : ℕ → ℝ) {L D : ℕ} (hL : 5 ≤ L) (hD : 2 ≤ D)
    {x : ℝ} (hx : 49/100 ≤ x) (hb : 4/5 ≤ |b 0|) (hc : 12/25 ≤ |b 2|) (S T : ℕ) :
    7/10 + 2/5*discountedRetainedMass b L D S x * discountedRetainedMass b L D T x ≤
      discountedRetainedMass b L D (S+T+6) x := by
  have hx0 : 0 ≤ x := by linarith
  have hs := discounted_mass_nonneg b L D S hx0
  have ht := discounted_mass_nonneg b L D T hx0
  apply le_trans _ (binary_mass_step b hL hD S T hx0)
  rw [mul_add]
  have h0 := mul_le_mul (rootDiscount_lower hx) hb (by norm_num) (by linarith only [rootDiscount_lower hx])
  have h2 := mul_le_mul (rootDiscount_lower hx) hc (by norm_num) (by linarith only [rootDiscount_lower hx])
  nlinarith only [h0, mul_le_mul_of_nonneg_right h2 (mul_nonneg hs ht), mul_nonneg hs ht]

private def seedSize : ℕ → ℕ
  | 0 => 0
  | n+1 => seedSize n + seedSize n + 6

private def seedMassUnits : ℕ → ℕ
  | 0 => 0
  | n+1 => 700 + (2*(seedMassUnits n)^2)/5000

private theorem seed_mass (b : ℕ → ℝ) {L D : ℕ} (hL : 5 ≤ L) (hD : 2 ≤ D)
    {x : ℝ} (hx : 49/100 ≤ x) (hb : 4/5 ≤ |b 0|) (hc : 12/25 ≤ |b 2|) (n : ℕ) :
    (seedMassUnits n : ℝ)/1000 ≤ discountedRetainedMass b L D (seedSize n) x := by
  induction n with
  | zero => simpa only [seedMassUnits, Nat.cast_zero, zero_div] using
      discounted_mass_nonneg b L D (seedSize 0) (by linarith : 0 ≤ x)
  | succ n ih =>
    apply le_trans _ (discounted_mass_step b hL hD hx hb hc _ _)
    have hn := Nat.div_mul_le_self (2*(seedMassUnits n)^2) 5000
    have hr : ((2*(seedMassUnits n)^2/5000 : ℕ):ℝ)*5000 ≤ 2*(seedMassUnits n:ℝ)^2 := by exact_mod_cast hn
    have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ (seedMassUnits n:ℝ)/1000 by positivity) ih 2
    simp only [seedMassUnits, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hr,hp]

/-- Independently summing a decorated unmatched tree already grows
exponentially in the cutoff, with its full half-cost aspect weight. -/
theorem discountedRetainedMass_binary_lower (b : ℕ → ℝ) {L D S n : ℕ}
    (hL : 5 ≤ L) (hD : 2 ≤ D) {x : ℝ} (hx : 49/100 ≤ x)
    (hb : 4/5 ≤ |b 0|) (hc : 12/25 ≤ |b 2|) (hS : 800000*(n+1) ≤ S) :
    5*(2:ℝ)^n ≤ discountedRetainedMass b L D S x := by
  have hx0 : 0 ≤ x := by linarith
  have hinit : 5 ≤ discountedRetainedMass b L D (seedSize 17) x := by
    have h := seed_mass b hL hD hx hb hc 17
    have hn : 5000 ≤ seedMassUnits 17 := by decide
    have h' : (5000:ℝ) ≤ (seedMassUnits 17:ℝ) := by exact_mod_cast hn
    linarith
  have hsize : seedSize 17+6 ≤ 800000 := by decide
  have hlower (j : ℕ) : 5*(2:ℝ)^j ≤ discountedRetainedMass b L D (800000*(j+1)) x := by
    induction j with
    | zero =>
      simp only [pow_zero,mul_one,Nat.zero_add]
      exact hinit.trans (discountedRetainedMass_mono b L D (by omega) hx0)
    | succ j ih =>
      have hs := discounted_mass_step b hL hD hx hb hc (seedSize 17) (800000*(j+1))
      have hp := mul_le_mul hinit ih (by positivity) (discounted_mass_nonneg b L D _ hx0)
      have hsz : seedSize 17+800000*(j+1)+6 ≤ 800000*(j+1+1) := by
        rw [Nat.mul_add 800000 (j+1) 1, Nat.mul_one]
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          Nat.add_le_add_left hsize (800000*(j+1))
      apply le_trans _ (hs.trans (discountedRetainedMass_mono b L D hsz hx0))
      rw [pow_succ]
      nlinarith only [hp]
  exact (hlower n).trans (discountedRetainedMass_mono b L D hS hx0)

theorem discountedRetainedMass_eq_support (b : ℕ → ℝ) (L D S : ℕ) (x : ℝ) :
    discountedRetainedMass b L D S x =
      ∑ t ∈ (retained b L D S).support, |retained b L D S t| *x^t.cost := by
  let f := retained b L D S
  have hsub : f.support ⊆ DerivationCode.treesUpTo S := by
    intro t ht
    exact (DerivationCode.mem_treesUpTo _ _).mpr (retained_support_cost _ _ _ _ _ ht)
  calc
    _ = ∑ t ∈ DerivationCode.treesUpTo S, |f t| *x^t.cost := by
      apply Finset.sum_congr rfl
      intro t ht
      change |fullCoefficient b L D t| * _ = |retainedCoefficient b L D S t| * _
      rw [retainedCoefficient,ite_eq_left ((DerivationCode.mem_treesUpTo _ _).mp ht)]
    _ = _ := (Finset.sum_subset hsub (fun t _ h => by rw [Finsupp.notMem_support_iff.mp h,abs_zero,zero_mul])).symm

end EllipsoidFitting.Graph.ProperRecursion
namespace EllipsoidFitting.Quantitative
open EllipsoidFitting.Graph.ProperRecursion

private theorem actual_binary_modes (P : WitnessGeometry 0 (inverseDegreeCube polynomialDegree) polynomialEdgeMargin) :
    ∀ᶠ d in atTop, 83/100 ≤ P.coefficients d 0 ∧ 1/2 ≤ P.coefficients d 2 := by
  have h0 : (83/100:ℝ) < chebCoeff outerF 0 := by
    rw [chebCoeff_outerF_zero, lt_div_iff₀ (by positivity)]
    linarith only [Real.pi_lt_d2]
  have h2 : (1/2:ℝ) < chebCoeff outerF 2 := by
    change (1/2:ℝ) < chebCoeff outerF (2*0+2)
    rw [chebCoeff_outerF_even]
    norm_num
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [Real.pi_lt_d2]
  filter_upwards [P.degree_tendsto.eventually ((positiveLocalizedActivation_coefficient_tendsto 0).eventually_const_le h0),
    P.degree_tendsto.eventually ((positiveLocalizedActivation_coefficient_tendsto 2).eventually_const_le h2)]
    with d hd he
  simpa only [WitnessGeometry.coefficients,activationCoefficients,show (0:ℕ) ≠ 1 by decide,
    show (2:ℕ) ≠ 1 by decide,ite_false] using And.intro hd he

/-- At both calibrated samples the mass of an independently chosen unmatched
tree grows exponentially even with its full square-root Wick aspect factor. -/
theorem eventually_polynomial_unmatched_discounted_mass :
    ∀ᶠ d in atTop, ∀ pair ∈ ({(polynomialWitness.aspectMinus d,polynomialWitness.primalCoefficients d),
      (polynomialWitness.aspectPlus d,polynomialWitness.dualCoefficients d)} : Set (ℝ × (ℕ → ℝ))),
      let f := retained pair.2 (polynomialDegree d) (polynomialWitness.arity d) (polynomialWitness.size d)
      5*(2:ℝ)^(polynomialDegree d) ≤ ∑ t ∈ f.support, |f t| *Real.sqrt ((pair.1/2)^t.cost) := by
  let P := polynomialWitness
  let δ := inverseDegreeCube polynomialDegree
  have hsmall := (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree).const_mul P.width
  rw [mul_zero] at hsmall
  filter_upwards [P.parameters,P.eventually_scalar_parameters,actual_binary_modes P.toWitnessGeometry,
    hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/100), P.slack_pos,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 5, eventually_gt_atTop (0:ℕ)]
    with d hp hscalar hcoef hwindow hδ hk hd
  change P.width*δ d ≤ 1/100 at hwindow
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hdown := hp.2.2.1
  have hup := hp.2.2.2.2.1
  change (1-P.width*δ d)*(d:ℝ)^2/4 ≤ P.sampleMinus d at hdown
  change (P.samplePlus d:ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 at hup
  have ham : 99/200 ≤ P.aspectMinus d := by
    change 99/200 ≤ 2*(P.sampleMinus d:ℝ)/(d:ℝ)^2
    apply (le_div_iff₀ (sq_pos_of_pos hdp)).mpr
    nlinarith only [hdown,mul_le_mul_of_nonneg_right hwindow (sq_nonneg (d:ℝ))]
  have hap : P.aspectPlus d ≤ 101/200 := by
    change 2*(P.samplePlus d:ℝ)/(d:ℝ)^2 ≤ 101/200
    apply (div_le_iff₀ (sq_pos_of_pos hdp)).mpr
    nlinarith only [hup,mul_le_mul_of_nonneg_right hwindow (sq_nonneg (d:ℝ))]
  rcases hscalar with ⟨_,_,hplus,hρ,_,_,hC,_,hF,_⟩
  have hr : 97/100 ≤ dualRatio (P.aspectPlus d) := by
    unfold dualRatio
    apply (le_div_iff₀ (by linarith only [hplus.1])).mpr
    linarith only [hap]
  have hrF : 97/100 ≤ P.dualFactor d := by
    apply hr.trans
    apply le_trans _ hF
    nlinarith only [mul_nonneg hρ.le hδ.le]
  have hsize : 800000*(polynomialDegree d+1) ≤ P.size d := by
    have h := (localizedSizeCutoff_bounds P.cutoff_pos.le (P.degree d)).1
    change polynomialSizeCutoff*(polynomialDegree d:ℝ) ≤ (P.size d:ℝ) at h
    norm_num only [polynomialSizeCutoff, Nat.reduceAdd, Nat.reduceMul] at h
    exact_mod_cast (show 800000*((polynomialDegree d:ℝ)+1) ≤ (P.size d:ℝ) by
      linarith only [h, show (5:ℝ) ≤ polynomialDegree d by exact_mod_cast hk])
  intro pair hpair
  have hgood : 99/200 ≤ pair.1 ∧ 4/5 ≤ |pair.2 0| ∧ 12/25 ≤ |pair.2 2| := by
    rcases hpair with h | h
    · subst pair
      refine ⟨ham,?_,?_⟩
      · change 4/5 ≤ |-(P.coefficients d 0)|
        rw [abs_neg]
        linarith only [hcoef.1,le_abs_self (P.coefficients d 0)]
      · change 12/25 ≤ |-(P.coefficients d 2)|
        rw [abs_neg]
        linarith only [hcoef.2,le_abs_self (P.coefficients d 2)]
    · change pair = (P.aspectPlus d,P.dualCoefficients d) at h
      subst pair
      refine ⟨by linarith only [hplus.1],?_,?_⟩
      · change 4/5 ≤ |P.dualCoefficients d 0|
        rw [P.dualCoefficients_zero]
        apply le_trans _ (le_abs_self _)
        have hc0 : 83/100 ≤ P.constant d := hcoef.1
        linarith only [mul_le_mul hc0 hrF (by norm_num) (by linarith only [hc0])]
      · change 12/25 ≤ |P.dualCoefficients d 2|
        rw [P.dualCoefficients_positive_arity _ _ (by decide)]
        apply le_trans _ (le_abs_self _)
        linarith only [mul_le_mul hr hcoef.2 (by norm_num) hρ.le]
  have hx : 49/100 ≤ Real.sqrt (pair.1/2) := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [hgood.1])).mpr
    linarith only [hgood.1]
  have h := discountedRetainedMass_binary_lower pair.2 hk (D:=12*polynomialDegree d+2) (by omega)
    hx hgood.2.1 hgood.2.2 hsize
  rw [discountedRetainedMass_eq_support] at h
  dsimp only
  have hpow (n : ℕ) : Real.sqrt ((pair.1/2)^n) = (Real.sqrt (pair.1/2))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (by linarith only [hgood.1]) _), ih, pow_succ]
  simpa only [hpow, P, WitnessGeometry.arity, polynomialWitness_degree] using h

end EllipsoidFitting.Quantitative

end
