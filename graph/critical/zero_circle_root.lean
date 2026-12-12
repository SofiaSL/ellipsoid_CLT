import graph.middle.gap_budget
import graph.critical.component_positive_map
import graph.cut.slot_budget
import graph.core.mate_owner_partition

/-!
# Zero circle root

This module collects the following parts, each in its own section:

- `middle_saturation`: Saturation of the actual separator budget at critical deficit
- `middle_steps`: Every critical S step has the minimum separator
- `local_direction_components`: One actual direction bit per E-clean local component
- `owned_component_domain`: The genuine root component of an uncut owned Fourier subshape
- `zero_circle_root`: The actual root square at a zero-circle S step
-/

/-! ## `middle_saturation` -/

section

/-!
# Saturation of the actual separator budget at critical deficit

When the number of S steps is twice the actual dimension deficit, every
available unit of the S-middle budget is already committed to the minimum
two units per S step. This is an exact consequence of the checked local
separator and global deficit inequalities, not a marked counting estimate.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem two_mul_middleStepCount_le_middleStepWeight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    2*middleStepCount p ≤ middleStepWeight p := by
  have htwo : (∑ i : Fin k, if MiddleBlockStep p i then 2 else 0) =
      2*middleStepCount p := by
    calc
      _ = 2*(∑ i : Fin k, if MiddleBlockStep p i then 1 else 0) := by
        simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
      _ = _ := by simp only [Finset.sum_boole,middleStepCount,Nat.cast_id]
  rw [← htwo]
  unfold middleStepWeight
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : MiddleBlockStep p i
  · simp only [hi,ite_true]
    exact encoded_S_step_weighted_middle_separator ts d p h i hi
  · simp only [hi,ite_false,le_refl]

theorem middleStepWeight_eq_twice_count_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    middleStepWeight p = 2*middleStepCount p := by
  have hl := two_mul_middleStepCount_le_middleStepWeight ts d p h
  have hu := middleStepWeight_le_four_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `middle_steps` -/

section

/-!
# Every critical S step has the minimum separator

This gives the local equality cases of the actual saturated middle budget.
It asserts no reconstruction count for those cases.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem S_step_weight_eq_two_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (i : Fin k) (hi : MiddleBlockStep p i) :
    2*(middleSquares p i).card+(middleCircles p i).card = 2 := by
  let W : Fin k → ℕ := fun a => if MiddleBlockStep p a then
    2*(middleSquares p a).card+(middleCircles p a).card else 0
  let B : Fin k → ℕ := fun a => if MiddleBlockStep p a then 2 else 0
  have hB : (∑ a, B a) = 2*middleStepCount p := by
    dsimp only [B]
    calc
      _ = 2*(∑ a : Fin k, if MiddleBlockStep p a then 1 else 0) := by
        simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
      _ = _ := by simp only [Finset.sum_boole,middleStepCount,Nat.cast_id]
  have hpoint (a : Fin k) : B a ≤ W a := by
    by_cases ha : MiddleBlockStep p a
    · simpa only [B,W,ha,ite_true] using
        encoded_S_step_weighted_middle_separator ts d p h a ha
    · simp only [B,W,ha,ite_false,le_refl]
  let E : Fin k → ℤ := fun a => (W a : ℤ)-(B a : ℤ)
  have hE (a : Fin k) : 0 ≤ E a := by
    exact sub_nonneg.mpr (by exact_mod_cast hpoint a)
  have hsum : (∑ a, E a) = 0 := by
    dsimp only [E]
    rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
    change (middleStepWeight p : ℤ)-((∑ a, B a : ℕ) : ℤ) = 0
    rw [hB,middleStepWeight_eq_twice_count_of_critical ts d p h hcritical,sub_self]
  have hsingle : E i ≤ ∑ a, E a :=
    Finset.single_le_sum (fun a _ => hE a) (Finset.mem_univ i)
  rw [hsum] at hsingle
  have hwi : W i = 2*(middleSquares p i).card+(middleCircles p i).card := by
    simp only [W,hi,ite_true]
  have hbi : B i = 2 := by simp only [B,hi,ite_true]
  have hlo := encoded_S_step_weighted_middle_separator ts d p h i hi
  dsimp only [E] at hsingle
  rw [hwi,hbi] at hsingle
  omega

theorem S_step_middle_cases_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (i : Fin k) (hi : MiddleBlockStep p i) :
    ((middleSquares p i).card=1 ∧ (middleCircles p i).card=0) ∨
      ((middleSquares p i).card=0 ∧ (middleCircles p i).card=2) := by
  have hh := S_step_weight_eq_two_of_critical ts d p h hcritical i hi
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `local_direction_components` -/

section

/-! # One actual direction bit per E-clean local component

At zero middle-circle mass a positive circle cannot join a regular FIRST
row and a regular LAST row. Thus the LAST predicate descends to the actual
local components after removing only exceptional rows. The component set
depends on the original tree and the literal removed-row support, not on
the overlap or its Wick mates.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

theorem criticalRegularRowStep_last_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hC : (middleCircles p i).card = 0)
    (a b : Fin (Shapes ts i).squares) (hab : criticalRegularRowStep ts p i a b) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i := by
  obtain ⟨ha,hb,c,hac,hbc⟩ := hab
  have hc : ¬BlockMiddleCircle p i c := by
    intro hc
    have hpos : 0 < (middleCircles p i).card := Finset.card_pos.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
    omega
  exact ⟨fun hal => regular_last_neighbor_of_no_middle_circle ts d p h i a b c
      hal hb hac hbc hc,
    fun hbl => regular_last_neighbor_of_no_middle_circle ts d p h i b a c
      hbl ha hbc hac hc⟩

theorem criticalRegularRowReach_last_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hC : (middleCircles p i).card = 0)
    {a b : Fin (Shapes ts i).squares} (hab : CriticalRegularRowReach ts p i a b) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i := by
  induction hab with
  | refl => exact Iff.rfl
  | @tail b c hp hbc ih =>
    exact ih.trans (criticalRegularRowStep_last_iff ts d p h i hC b c hbc)

/-- A genuine retained bipartite path projects to a path of regular rows.
No row-component or propagation certificate is assumed. -/
theorem criticalRegularRowReach_of_retained_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : Finset (Shapes ts i).Vertex)
    (hD : ∀ a : Fin (Shapes ts i).squares,
      (Sum.inl a : (Shapes ts i).Vertex) ∉ D → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (ha : (Sum.inl a : (Shapes ts i).Vertex) ∉ D)
    (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D)
    (hab : Relation.ReflTransGen (TraceCut.retainedStep (Shapes ts i).Adjacent D)
      ⟨.inl a,ha⟩ ⟨.inl b,hb⟩) : CriticalRegularRowReach ts p i a b := by
  have hproject {v : TraceCut.Retained D}
      (hv : Relation.ReflTransGen (TraceCut.retainedStep (Shapes ts i).Adjacent D)
        ⟨.inl a,ha⟩ v) :
      match v.val with
      | .inl b => CriticalRegularRowReach ts p i a b
      | .inr c => ∃ b : Fin (Shapes ts i).squares,
          CriticalRegularRowReach ts p i a b ∧ RegularSquare ts p ⟨i,b⟩ ∧
          (Shapes ts i).index b c ≠ 0 := by
    induction hv with
    | refl => exact .refl
    | @tail v w hp hstep ih =>
      rcases v with ⟨v,hv⟩
      rcases w with ⟨w,hw⟩
      cases v with
      | inl b =>
        cases w with
        | inl e => exact False.elim hstep
        | inr c => exact ⟨b,ih,hD b hv,hstep⟩
      | inr c =>
        cases w with
        | inl b =>
          obtain ⟨e,hreach,he,hec⟩ := ih
          exact hreach.tail ⟨he,hD b hw,c,hec,hstep⟩
        | inr e => exact False.elim hstep
  exact hproject hab

theorem last_iff_of_local_retained_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hC : (middleCircles p i).card = 0)
    (D : Finset (Shapes ts i).Vertex)
    (hD : ∀ a : Fin (Shapes ts i).squares,
      (Sum.inl a : (Shapes ts i).Vertex) ∉ D → RegularSquare ts p ⟨i,a⟩)
    (a b : Fin (Shapes ts i).squares)
    (ha : (Sum.inl a : (Shapes ts i).Vertex) ∉ D)
    (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D)
    (hab : Relation.ReflTransGen (TraceCut.retainedStep (Shapes ts i).Adjacent D)
      ⟨.inl a,ha⟩ ⟨.inl b,hb⟩) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i :=
  criticalRegularRowReach_last_iff ts d p h i hC
    (criticalRegularRowReach_of_retained_path ts p i D hD a b ha hb hab)

noncomputable def localRowOnlyCut (σ : BipartiteShape)
    (E : Finset (Fin σ.squares)) : Finset σ.Vertex := E.image Sum.inl

@[simp] theorem not_mem_localRowOnlyCut_inl (σ : BipartiteShape)
    (E : Finset (Fin σ.squares)) (a : Fin σ.squares) :
    (Sum.inl a : σ.Vertex) ∉ localRowOnlyCut σ E ↔ a ∉ E := by
  classical
  simp [localRowOnlyCut]

abbrev LocalDirectionComponent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) :=
  TraceCut.Component (Shapes ts i).Adjacent (fun _ _ h => h.symm)
    (localRowOnlyCut (Shapes ts i) E)

abbrev LocalDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) := LocalDirectionComponent ts i E → Bool

noncomputable def actualLocalDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (E : Finset (Fin (Shapes ts i).squares)) : LocalDirectionCode ts i E :=
  fun C => decide (∃ a : Fin (Shapes ts i).squares,
    ∃ ha : (Sum.inl a : (Shapes ts i).Vertex) ∉ localRowOnlyCut (Shapes ts i) E,
      Quotient.mk (TraceCut.componentSetoid (Shapes ts i).Adjacent
        (fun _ _ h => h.symm) (localRowOnlyCut (Shapes ts i) E)) ⟨.inl a,ha⟩ = C ∧
      squareLast p ⟨i,a⟩ = i)

theorem actualLocalDirectionCode_at_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hC : (middleCircles p i).card = 0)
    (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ a : Fin (Shapes ts i).squares, a ∉ E → RegularSquare ts p ⟨i,a⟩)
    (a : Fin (Shapes ts i).squares) (ha : a ∉ E) :
    actualLocalDirectionCode ts p i E
      (Quotient.mk _ ⟨.inl a,(not_mem_localRowOnlyCut_inl _ E a).mpr ha⟩) =
      decide (squareLast p ⟨i,a⟩ = i) := by
  classical
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨b,hb,hclass,hbl⟩
    have hab := Quotient.exact hclass
    exact (last_iff_of_local_retained_path ts d p h i hC
      (localRowOnlyCut (Shapes ts i) E)
      (fun b hb => hE b ((not_mem_localRowOnlyCut_inl _ E b).mp hb)) b a hb
      ((not_mem_localRowOnlyCut_inl _ E a).mpr ha) hab).mp hbl
  · intro hal
    exact ⟨a,(not_mem_localRowOnlyCut_inl _ E a).mpr ha,rfl,hal⟩

/-- Equal component bits recover every actual retained-row direction; the
component domain is fixed by the literal exceptional-row support. -/
theorem last_directions_eq_of_localDirectionCode_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hq : overlapMoment d q ≠ 0) (i : Fin k)
    (hCp : (middleCircles p i).card = 0) (hCq : (middleCircles q i).card = 0)
    (E : Finset (Fin (Shapes ts i).squares))
    (hEp : ∀ a : Fin (Shapes ts i).squares, a ∉ E → RegularSquare ts p ⟨i,a⟩)
    (hEq : ∀ a : Fin (Shapes ts i).squares, a ∉ E → RegularSquare ts q ⟨i,a⟩)
    (hc : actualLocalDirectionCode ts p i E = actualLocalDirectionCode ts q i E)
    (a : Fin (Shapes ts i).squares) (ha : a ∉ E) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast q ⟨i,a⟩ = i := by
  have hh := congrFun hc
    (Quotient.mk _ ⟨.inl a,(not_mem_localRowOnlyCut_inl _ E a).mpr ha⟩)
  rw [actualLocalDirectionCode_at_row ts d p hp i hCp E hEp a ha,
    actualLocalDirectionCode_at_row ts d q hq i hCq E hEq a ha] at hh
  exact decide_eq_decide.mp hh

theorem localDirectionComponent_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) :
    Nat.card (LocalDirectionComponent ts i E) ≤ 1 + 4 * E.card := by
  have h := encoded_cut_component_card_le_removed (ts i)
    (localRowOnlyCut (Shapes ts i) E)
  have he : (localRowOnlyCut (Shapes ts i) E).card = E.card :=
    Finset.card_image_of_injective E Sum.inl_injective
  simpa only [he] using h

theorem localDirectionCode_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) :
    Nat.card (LocalDirectionCode ts i E) ≤ 2 ^ (1 + 4 * E.card) := by
  have hb : Nat.card Bool = 2 := by norm_num [Nat.card_eq_fintype_card]
  change Nat.card (LocalDirectionComponent ts i E → Bool) ≤ _
  rw [Nat.card_fun,hb]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (localDirectionComponent_card_le ts i E)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `owned_component_domain` -/

section

/-! # The genuine root component of an uncut owned Fourier subshape -/

open scoped Classical

namespace EllipsoidFitting.Graph.SquareTree

abbrev OwnedRootReach (t : SquareTree) (a : Fin t.encode.toShape.squares) :=
  Relation.ReflTransGen (t.ownedShape a).Adjacent (.inl a)

noncomputable def ownedComponentCut (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    Finset t.encode.toShape.Vertex := Finset.univ.filter (fun v => ¬OwnedRootReach t a v)

@[simp] theorem not_mem_ownedComponentCut {t : SquareTree}
    (a : Fin t.encode.toShape.squares) (v : t.encode.toShape.Vertex) :
    v ∉ t.ownedComponentCut a ↔ OwnedRootReach t a v := by
  classical
  simp only [ownedComponentCut,Finset.mem_filter,Finset.mem_univ,true_and,not_not]

theorem own_root_not_cut (t : SquareTree) (D : Finset t.encode.toShape.Vertex)
    (a : Fin t.encode.toShape.squares) (ha : a ∉ t.cutOwnerRoots (t.cutSlots D)) :
    (Sum.inl a : t.encode.toShape.Vertex) ∉ D := by
  have hpos : 0 < Fintype.card {s : t.encode.toShape.RowSlot a //
      t.rowSlotOwner a s=some a} := by
    rw [t.card_ownedRowSlot a]
    omega
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp hpos
  exact (t.own_slot_retained D a ha a s.val s.property).1

/-- Only the actual root-connected owner component is used. No premise
asserts that every vertex of the whole owner fiber is connected to it. -/
theorem owned_root_component_not_cut (t : SquareTree)
    (D : Finset t.encode.toShape.Vertex) (a : Fin t.encode.toShape.squares)
    (ha : a ∉ t.cutOwnerRoots (t.cutSlots D))
    {v : t.encode.toShape.Vertex} (hv : OwnedRootReach t a v) : v ∉ D := by
  induction hv with
  | refl => exact own_root_not_cut t D a ha
  | tail _ hstep _ => exact (t.owned_adjacent_retained D a ha hstep).2

/-- A retained circle has an actual retained row neighbor in the same
owned component. This gives the circle-domain hypothesis of the actual
single-target positive-map constructor. -/
theorem owned_component_circle_neighbor (t : SquareTree)
    (a : Fin t.encode.toShape.squares) (c : Fin t.encode.toShape.circles)
    (hc : OwnedRootReach t a (.inr c)) :
    ∃ b : Fin t.encode.toShape.squares,
      OwnedRootReach t a (.inl b) ∧ (t.ownedShape a).index b c≠0 := by
  have hproject {v : t.encode.toShape.Vertex} (h : OwnedRootReach t a v) :
      match v with
      | .inl _ => True
      | .inr c => ∃ b : Fin t.encode.toShape.squares,
          OwnedRootReach t a (.inl b) ∧ (t.ownedShape a).index b c≠0 := by
    induction h with
    | refl => trivial
    | @tail v w hp hstep _ =>
      cases v with
      | inl b =>
        cases w with
        | inl d => exact False.elim hstep
        | inr c => exact ⟨b,hp,hstep⟩
      | inr c =>
        cases w with
        | inl b => trivial
        | inr d => exact False.elim hstep
  exact hproject hc

/-- Every prefix of the actual own-port avoiding route remains in the
root component. The route itself was constructed from actual even degrees.
-/
theorem own_route_in_root_component (t : SquareTree)
    (a : Fin t.encode.toShape.squares) (s : t.encode.toShape.RowSlot a)
    (hs : t.rowSlotOwner a s=some a)
    {v : t.encode.toShape.Vertex}
    (hv : (t.ownedShape a).ReachAvoid (.inl a) (.inr s.1) v) :
    OwnedRootReach t a v := by
  have hstart : OwnedRootReach t a (.inr s.1) := by
    apply Relation.ReflTransGen.single
    change (t.ownedShape a).index a s.1≠0
    have howner : t.circleOwner s.1=some a := hs
    dsimp only [ownedShape]
    rw [ite_eq_left howner]
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt)
  induction hv with
  | refl => exact hstart
  | tail _ hstep ih => exact ih.tail hstep.2.2

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `zero_circle_root` -/

section

/-!
# The actual root square at a zero-circle S step

The first and final blocks are automatically F and R. Thus an S block has
an earlier incoming and later outgoing trace occurrence. Both boundary
edges meet the encoded root square. If there are no middle circles, this
square can be neither first nor last, so it is an actual middle square.
At a critical S step it is the unique middle square.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape FramedShape

theorem firstBlockStep_of_val_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : i.val=0) : FirstBlockStep p i := by
  constructor
  · intro b
    apply le_antisymm (firstAppearance_le p.square Sigma.fst ⟨i,b⟩)
    change i.val  ≤  (squareFirst p ⟨i,b⟩).val
    omega
  · intro c _
    apply le_antisymm (firstAppearance_le p.circle Sigma.fst ⟨i,c⟩)
    change i.val  ≤  (circleFirst p ⟨i,c⟩).val
    omega

theorem lastBlockStep_of_val_succ_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : i.val+1=k) : LastBlockStep p i := by
  constructor
  · intro b
    apply le_antisymm _ (le_lastAppearance p.square Sigma.fst ⟨i,b⟩)
    have hh := (squareLast p ⟨i,b⟩).isLt
    change (squareLast p ⟨i,b⟩).val  ≤  i.val
    omega
  · intro c _
    apply le_antisymm _ (le_lastAppearance p.circle Sigma.fst ⟨i,c⟩)
    have hh := (circleLast p ⟨i,c⟩).isLt
    change (circleLast p ⟨i,c⟩).val  ≤  i.val
    omega

theorem middleBlockStep_interior {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hi : MiddleBlockStep p i) :
    0 < i.val ∧ i.val+1 < k := by
  constructor
  · by_contra hn
    have hz : i.val=0 := by omega
    exact hi.1 (firstBlockStep_of_val_zero p i hz)
  · by_contra hn
    have hz : i.val+1=k := by have := i.isLt; omega
    exact hi.2 (lastBlockStep_of_val_succ_eq p i hz)

noncomputable def encodedRootRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) : Fin (Shapes ts i).squares :=
  ⟨0,by
    change 0 < (Cactus.encode (ts i)).squares
    rw [Cactus.encode_squares]
    exact (ts i).cost_pos⟩

theorem S_boundary_circle_past_future {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (hS : MiddleBlockStep p i) :
    circleFirst p ⟨i,(Shapes ts i).left⟩ < i ∧
      i < circleLast p ⟨i,(Shapes ts i).right⟩ := by
  obtain ⟨hi0,hik⟩ := middleBlockStep_interior p i hS
  let prev : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
  let nxt : Fin k := ⟨i.val+1,hik⟩
  have hp : nextIndex prev=i := by
    apply Fin.ext
    change (prev.val+1)%k=i.val
    have hv : prev.val+1=i.val := by dsimp only [prev]; omega
    rw [hv,Nat.mod_eq_of_lt i.isLt]
  have hn : nextIndex i=nxt := by
    apply Fin.ext
    change (i.val+1)%k=i.val+1
    exact Nat.mod_eq_of_lt hik
  have hprev : Quotient.mk p.circle ⟨prev,(Shapes ts prev).right⟩=
      Quotient.mk p.circle ⟨i,(Shapes ts i).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary prev)
    have he := congrArg (fun x : Fin k => 
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hp
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hnext : Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩=
      Quotient.mk p.circle ⟨nxt,(Shapes ts nxt).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary i)
    have he := congrArg (fun x : Fin k => 
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hn
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hfp : circleFirst p ⟨prev,(Shapes ts prev).right⟩=
      circleFirst p ⟨i,(Shapes ts i).left⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) hprev
  have hln : circleLast p ⟨i,(Shapes ts i).right⟩=
      circleLast p ⟨nxt,(Shapes ts nxt).left⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) hnext
  constructor
  · have hh := firstAppearance_le p.circle Sigma.fst ⟨prev,(Shapes ts prev).right⟩
    change circleFirst p ⟨prev,(Shapes ts prev).right⟩ ≤ prev at hh
    rw [hfp] at hh
    exact hh.trans_lt (by change i.val-1 < i.val; omega)
  · have hh := le_lastAppearance p.circle Sigma.fst ⟨nxt,(Shapes ts nxt).left⟩
    change nxt ≤ circleLast p ⟨nxt,(Shapes ts nxt).left⟩ at hh
    rw [← hln] at hh
    exact (show i < nxt by change i.val < i.val+1; omega).trans_le hh

/-- The middle row is the literal encoded root, rather than a free local
row address. This needs only the actual zero-circle S condition. -/
theorem S_root_middle_of_no_middle_circles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0) :
    BlockMiddleSquare p i (encodedRootRow ts i) := by
  classical
  have hnomid (c : Fin (Shapes ts i).circles) : ¬BlockMiddleCircle p i c := by
    intro hc
    have hp : 0 < (middleCircles p i).card := Finset.card_pos.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
    omega
  obtain ⟨hpast,hfuture⟩ := S_boundary_circle_past_future ts p i hS
  have hleft : 0 < (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).left := by
    have hh := (Cactus.encode_rootedBoundary (ts i) (encodedRootRow ts i).val).1
    change (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).left=
      if (encodedRootRow ts i).val=0 then 1 else 0 at hh
    rw [hh]
    norm_num [encodedRootRow]
  have hright : 0 < (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).right := by
    have hh := (Cactus.encode_rootedBoundary (ts i) (encodedRootRow ts i).val).2
    change (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).right=
      if (encodedRootRow ts i).val=0 then 1 else 0 at hh
    rw [hh]
    norm_num [encodedRootRow]
  have hnf : squareFirst p ⟨i,encodedRootRow ts i⟩≠i := by
    intro hf
    have hc := first_square_forces_circle_future d p
      (fun j =>  Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).left hleft hf
    exact hnomid _ ⟨hpast,hc⟩
  have hnl : squareLast p ⟨i,encodedRootRow ts i⟩≠i := by
    intro hl
    have hc := last_square_forces_circle_past d p
      (fun j =>  Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).right hright hl
    exact hnomid _ ⟨hc,hfuture⟩
  exact ⟨lt_of_le_of_ne (firstAppearance_le p.square Sigma.fst ⟨i,encodedRootRow ts i⟩) hnf,
    lt_of_le_of_ne (le_lastAppearance p.square Sigma.fst ⟨i,encodedRootRow ts i⟩) hnl.symm⟩

theorem S_root_exceptional_of_no_middle_circles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0) :
    ¬RegularSquare ts p ⟨i,encodedRootRow ts i⟩ := by
  intro hreg
  have hm := S_root_middle_of_no_middle_circles ts d p h i hS hC
  have he := middleOccurrences_subset_exceptionalOccurrences p.square Sigma.fst
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
  exact hreg (Finset.mem_filter.mp he).2

theorem S_middleSquares_eq_root_of_critical_no_middle_circles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (hcritical : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0) :
    middleSquares p i={encodedRootRow ts i} := by
  classical
  have hw := S_step_weight_eq_two_of_critical ts d p h hcritical i hS
  have hcard : (middleSquares p i).card=1 := by omega
  have hmem : encodedRootRow ts i∈middleSquares p i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,S_root_middle_of_no_middle_circles ts d p h i hS hC⟩
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hr : encodedRootRow ts i=b := Finset.mem_singleton.mp (hb ▸ hmem)
  exact hb.trans (congrArg (fun a =>  ({a} : Finset (Fin (Shapes ts i).squares))) hr.symm)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
