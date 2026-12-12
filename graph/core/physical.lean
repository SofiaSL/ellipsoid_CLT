import graph.core.circle
import graph.cut.partition

/-!
# Physical

This module collects the following parts, each in its own section:

- `physical_graph`: Connectivity of the actual physical trace graph
- `physical_exterior`: Local exterior sides are stable under global trace gluing
- `physical_ports`: Actual physical graph neighbor and cut-port budgets
-/

/-! ## `physical_graph` -/

section

/-!
# Connectivity of the actual physical trace graph

Keep every square occurrence and identify only the prescribed consecutive
trace boundaries. Internal circles stay separate physical nodes. Local
encoded connectivity and the actual cyclic trace gluing give connectivity
of this whole graph. Consequently any physical vertex cut has at most one
plus its actual boundary incidences as retained component starting points.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev Vertex {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  SquareOccurrence (Shapes ts) ⊕ CircleNode ts

def Adjacent {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Vertex ts → Vertex ts → Prop
  | .inl b, .inr x => ∃ c, (Shapes ts b.1).index b.2 c ≠ 0 ∧
      occurrenceNode ts ⟨b.1, c⟩ = x
  | .inr x, .inl b => ∃ c, (Shapes ts b.1).index b.2 c ≠ 0 ∧
      occurrenceNode ts ⟨b.1, c⟩ = x
  | _, _ => False

theorem adjacent_symm {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Symmetric (Adjacent ts) := by
  intro x y h
  cases x <;> cases y <;> exact h

noncomputable def localVertex {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    (Shapes ts i).Vertex → Vertex ts
  | .inl b => .inl ⟨i,b⟩
  | .inr c => .inr (occurrenceNode ts ⟨i,c⟩)

theorem localVertex_adjacent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    {x y : (Shapes ts i).Vertex} (h : (Shapes ts i).Adjacent x y) :
    Adjacent ts (localVertex ts i x) (localVertex ts i y) := by
  cases x with
  | inl b =>
    cases y with
    | inl a => exact False.elim h
    | inr c => exact ⟨c,h,rfl⟩
  | inr c =>
    cases y with
    | inl b => exact ⟨c,h,rfl⟩
    | inr e => exact False.elim h

theorem localVertex_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    {x y : (Shapes ts i).Vertex}
    (h : Relation.ReflTransGen (Shapes ts i).Adjacent x y) :
    Relation.ReflTransGen (Adjacent ts) (localVertex ts i x) (localVertex ts i y) := by
  induction h with
  | refl => exact .refl
  | tail hprev hstep ih => exact ih.tail (localVertex_adjacent ts i hstep)

theorem localVertex_connected {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (x : (Shapes ts i).Vertex) :
    Relation.ReflTransGen (Adjacent ts)
      (localVertex ts i (.inr (Shapes ts i).left)) (localVertex ts i x) :=
  localVertex_path ts i (CactusSeparatorProof.encode_connected (ts i) x)

theorem localVertex_right {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    localVertex ts i (.inr (Shapes ts i).right) = .inr (.inr i) := by
  apply congrArg Sum.inr
  exact (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inl rfl)

theorem localVertex_next_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    localVertex ts (nextIndex i) (.inr (Shapes ts (nextIndex i)).left) =
      .inr (.inr i) := by
  apply congrArg Sum.inr
  exact (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inr rfl)

/-- The boundary connection uses only the prescribed trace gluing. It does
not identify all occurrences of an overlap circle class. -/
theorem localVertex_trace_glue {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k) :
    localVertex ts i (.inr (Shapes ts i).right) =
      localVertex ts (nextIndex i) (.inr (Shapes ts (nextIndex i)).left) := by
  rw [localVertex_right, localVertex_next_left]

theorem physical_left_reachable {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (i : Fin k) :
    Relation.ReflTransGen (Adjacent ts)
      (localVertex ts ⟨0,hk⟩ (.inr (Shapes ts ⟨0,hk⟩).left))
      (localVertex ts i (.inr (Shapes ts i).left)) := by
  have hall : ∀ (n : ℕ) (hn : n < k),
      Relation.ReflTransGen (Adjacent ts)
        (localVertex ts ⟨0,hk⟩ (.inr (Shapes ts ⟨0,hk⟩).left))
        (localVertex ts ⟨n,hn⟩ (.inr (Shapes ts ⟨n,hn⟩).left)) := by
    intro n
    induction n with
    | zero => intro hn; exact .refl
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      let j : Fin k := ⟨n,hn'⟩
      have hj : nextIndex j = ⟨n+1,hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      have hpath := (ih hn').trans (localVertex_connected ts j (.inr (Shapes ts j).right))
      rw [localVertex_trace_glue, hj] at hpath
      exact hpath
  exact hall i.val i.isLt

/-- Every actual physical vertex is reached from the first block's incoming
boundary. The only required arity hypothesis is that a first block exists. -/
theorem physical_connected {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (x : Vertex ts) :
    Relation.ReflTransGen (Adjacent ts)
      (localVertex ts ⟨0,hk⟩ (.inr (Shapes ts ⟨0,hk⟩).left)) x := by
  cases x with
  | inl b =>
    exact (physical_left_reachable ts hk b.1).trans
      (localVertex_connected ts b.1 (.inl b.2))
  | inr x =>
    cases x with
    | inl a =>
      have hp := (physical_left_reachable ts hk a.val.1).trans
        (localVertex_connected ts a.val.1 (.inr a.val.2))
      change Relation.ReflTransGen (Adjacent ts) _
        (.inr (occurrenceNode ts a.val)) at hp
      rw [(occurrenceNode_internal_iff ts a.val a).mpr rfl] at hp
      exact hp
    | inr i =>
      have hp := (physical_left_reachable ts hk i).trans
        (localVertex_connected ts i (.inr (Shapes ts i).right))
      rw [localVertex_right] at hp
      exact hp

/-- A component start is a single root or an actual boundary incidence of
the physical cut, even when its graph travels across many trace blocks. -/
theorem physical_cut_component_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k)
    (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) D) ≤
      1 + Nat.card (TraceCut.BoundaryPort (Adjacent ts) D) := by
  apply TraceCut.component_card_le _ _ D
    (localVertex ts ⟨0,hk⟩ (.inr (Shapes ts ⟨0,hk⟩).left))
  exact physical_connected ts hk

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `physical_exterior` -/

section

/-!
# Local exterior sides are stable under global trace gluing

Trace gluing changes only the boundary circles of a block, and both of those
circles are exterior to every deleted square. A nonexterior circle is an
internal physical node, so an adjacent global edge still comes from that
same block. Thus the image of a local nonexterior component cannot acquire
new connections to the exterior when other trace blocks are attached.

The path below may cross target blocks. No constant target-block premise is
needed for recognition of the local two-plus-two row-slot partition.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The local interior, viewed inside the whole physical trace graph. -/
def GlobalInterior {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (x : Vertex ts) : Prop :=
  ∃ v : (Shapes ts i).Vertex,
    localVertex ts i v = x ∧ ¬(Shapes ts i).ExteriorVertex a v

theorem nonexterior_circle_ne_boundaries {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hc : ¬(Shapes ts i).ExteriorVertex a (.inr c)) :
    c ≠ (Shapes ts i).left ∧ c ≠ (Shapes ts i).right := by
  constructor
  · intro hh
    subst c
    exact hc (Or.inl .refl)
  · intro hh
    subst c
    exact hc (Or.inr .refl)

/-- A nonexterior local vertex has a unique local preimage under physical
trace gluing. The two boundary circles may coincide physically at arity one,
but neither boundary can be such a vertex. -/
theorem localVertex_eq_of_nonexterior {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (v w : (Shapes ts i).Vertex)
    (hv : ¬(Shapes ts i).ExteriorVertex a v)
    (he : localVertex ts i v = localVertex ts i w) : v = w := by
  cases v with
  | inl b =>
      cases w with
      | inl c =>
          have hh : (⟨i, b⟩ : SquareOccurrence (Shapes ts)) = ⟨i, c⟩ := Sum.inl.inj he
          exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj hh).2)
      | inr c => cases he
  | inr c =>
      cases w with
      | inl b => cases he
      | inr d =>
          have hc := nonexterior_circle_ne_boundaries ts i a c hv
          let z : InternalCircle ts := ⟨⟨i, c⟩, hc⟩
          have hz : occurrenceNode ts ⟨i, c⟩ = .inl z :=
            (occurrenceNode_internal_iff ts _ z).mpr rfl
          have hd : occurrenceNode ts ⟨i, d⟩ = .inl z :=
            (Sum.inr.inj he).symm.trans hz
          have hocc : (⟨i, d⟩ : CircleOccurrence (Shapes ts)) = ⟨i, c⟩ :=
            (occurrenceNode_internal_iff ts _ z).mp hd
          exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj hocc).2).symm

/-- Every edge from a nonexterior local vertex still has a local endpoint
in the same block. This is the key no-crossing fact under trace gluing. -/
theorem adjacent_lift_of_nonexterior {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (v : (Shapes ts i).Vertex)
    (hv : ¬(Shapes ts i).ExteriorVertex a v) (y : Vertex ts)
    (hxy : Adjacent ts (localVertex ts i v) y) :
    ∃ w : (Shapes ts i).Vertex,
      localVertex ts i w = y ∧ (Shapes ts i).Adjacent v w := by
  cases v with
  | inl b =>
      cases y with
      | inl d => exact False.elim hxy
      | inr x =>
          obtain ⟨c, hindex, hnode⟩ := hxy
          exact ⟨.inr c, congrArg Sum.inr hnode, hindex⟩
  | inr c =>
      have hc := nonexterior_circle_ne_boundaries ts i a c hv
      let z : InternalCircle ts := ⟨⟨i, c⟩, hc⟩
      have hz : occurrenceNode ts ⟨i, c⟩ = .inl z :=
        (occurrenceNode_internal_iff ts _ z).mpr rfl
      cases y with
      | inr x => exact False.elim hxy
      | inl b =>
          rcases b with ⟨j, b⟩
          obtain ⟨d, hindex, hnode⟩ := hxy
          have hd : occurrenceNode ts ⟨j, d⟩ = .inl z := hnode.trans hz
          have hocc : (⟨j, d⟩ : CircleOccurrence (Shapes ts)) = ⟨i, c⟩ :=
            (occurrenceNode_internal_iff ts _ z).mp hd
          have hji : j = i := congrArg Sigma.fst hocc
          subst j
          have hdc : d = c := eq_of_heq (Sigma.mk.inj hocc).2
          subst d
          exact ⟨.inl b, rfl, hindex⟩

theorem globalInterior_localVertex_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (v : (Shapes ts i).Vertex) :
    GlobalInterior ts i a (localVertex ts i v) ↔ ¬(Shapes ts i).ExteriorVertex a v := by
  constructor
  · rintro ⟨w, he, hw⟩
    have hwv := localVertex_eq_of_nonexterior ts i a w v hw he
    exact hwv ▸ hw
  · intro hv
    exact ⟨v, rfl, hv⟩

theorem globalInterior_edge_forward {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (x y : Vertex ts)
    (hx : x ≠ .inl ⟨i, a⟩) (hy : y ≠ .inl ⟨i, a⟩)
    (hxy : Adjacent ts x y) (hinterior : GlobalInterior ts i a x) :
    GlobalInterior ts i a y := by
  obtain ⟨v, hvx, hv⟩ := hinterior
  have hvy : Adjacent ts (localVertex ts i v) y := by rw [hvx]; exact hxy
  obtain ⟨w, hwy, hvw⟩ := adjacent_lift_of_nonexterior ts i a v hv y hvy
  have hvroot : v ≠ .inl a := by
    intro he
    subst v
    exact hx hvx.symm
  have hwroot : w ≠ .inl a := by
    intro he
    subst w
    exact hy hwy.symm
  have hside : (Shapes ts i).ExteriorVertex a v ↔ (Shapes ts i).ExteriorVertex a w :=
    BipartiteShape.ExteriorVertex.step_iff ⟨hvroot, hwroot, hvw⟩
  exact ⟨w, hwy, fun hw => hv (hside.mpr hw)⟩

/-- Every global edge avoiding the fixed square preserves its local
interior predicate. Other trace blocks may contain either endpoint. -/
theorem globalInterior_edge_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (x y : Vertex ts)
    (hx : x ≠ .inl ⟨i, a⟩) (hy : y ≠ .inl ⟨i, a⟩)
    (hxy : Adjacent ts x y) :
    GlobalInterior ts i a x ↔ GlobalInterior ts i a y :=
  ⟨globalInterior_edge_forward ts i a x y hx hy hxy,
    globalInterior_edge_forward ts i a y x hy hx (adjacent_symm ts hxy)⟩

def AvoidSquareStep {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (x y : Vertex ts) : Prop :=
  x ≠ .inl ⟨i, a⟩ ∧ y ≠ .inl ⟨i, a⟩ ∧ Adjacent ts x y

abbrev ReachAvoidSquare {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (x y : Vertex ts) :=
  Relation.ReflTransGen (AvoidSquareStep ts i a) x y

theorem globalInterior_path_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) {x y : Vertex ts}
    (h : ReachAvoidSquare ts i a x y) :
    GlobalInterior ts i a x ↔ GlobalInterior ts i a y := by
  induction h with
  | refl => exact Iff.rfl
  | @tail y z hprev hyz ih =>
      exact ih.trans (globalInterior_edge_iff ts i a y z hyz.1 hyz.2.1 hyz.2.2)

/-- Recovery of the actual local row side from a path through the whole
physical trace graph. The path is allowed to visit other blocks. -/
theorem local_exterior_iff_of_physical_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (v w : (Shapes ts i).Vertex)
    (h : ReachAvoidSquare ts i a (localVertex ts i v) (localVertex ts i w)) :
    (Shapes ts i).ExteriorVertex a v ↔ (Shapes ts i).ExteriorVertex a w := by
  classical
  have hh := globalInterior_path_iff ts i a h
  rw [globalInterior_localVertex_iff, globalInterior_localVertex_iff] at hh
  constructor
  · intro hv
    by_contra hw
    exact (hh.mpr hw) hv
  · intro hw
    by_contra hv
    exact (hh.mp hv) hw

theorem incident_circle_exterior_iff_of_physical_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a : Fin (Shapes ts i).squares) (c d : Fin (Shapes ts i).circles)
    (h : ReachAvoidSquare ts i a
      (.inr (occurrenceNode ts ⟨i, c⟩)) (.inr (occurrenceNode ts ⟨i, d⟩))) :
    (Shapes ts i).ExteriorVertex a (.inr c) ↔
      (Shapes ts i).ExteriorVertex a (.inr d) :=
  local_exterior_iff_of_physical_path ts i a (.inr c) (.inr d) h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `physical_ports` -/

section

/-!
# Actual physical graph neighbor and cut-port budgets

Every square has four original incident Fourier slots. Every physical
circle has two. Sending a slot to its adjacent physical vertex covers all
actual neighbors, even when several Fourier slots give the same neighbor.
Thus a physical vertex cut has at most four times its size boundary ports,
or the sharper mixed square/circle budget below.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev IncidentSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Vertex ts → Type
  | .inl b => (Shapes ts b.1).RowSlot b.2
  | .inr x => CircleSlotFiber ts x

def incidentBudget {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) : Vertex ts → ℕ
  | .inl _ => 4
  | .inr _ => 2

noncomputable def incidentSlotNeighbor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (v : Vertex ts) :
    IncidentSlot ts v → {w : Vertex ts // Adjacent ts v w} := by
  cases v with
  | inl b =>
      exact fun s => ⟨.inr (occurrenceNode ts ⟨b.1, s.1⟩),
        ⟨s.1, by have hh := s.2.isLt; omega, rfl⟩⟩
  | inr x =>
      exact fun s => ⟨.inl ⟨s.1.val.1, s.2.1⟩,
        ⟨s.1.val.2, Nat.ne_of_gt (Fin.pos s.2.2), s.1.property⟩⟩

theorem incidentSlotNeighbor_surjective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (v : Vertex ts) :
    Function.Surjective (incidentSlotNeighbor ts v) := by
  classical
  cases v with
  | inl b =>
      rintro ⟨w, hw⟩
      cases w with
      | inl a => exact False.elim hw
      | inr x =>
          obtain ⟨c, hindex, hnode⟩ := hw
          refine ⟨⟨c, ⟨0, Nat.pos_of_ne_zero hindex⟩⟩, ?_⟩
          apply Subtype.ext
          exact congrArg Sum.inr hnode
  | inr x =>
      rintro ⟨w, hw⟩
      cases w with
      | inl b =>
          obtain ⟨c, hindex, hnode⟩ := hw
          refine ⟨⟨⟨⟨b.1, c⟩, hnode⟩, ⟨b.2, ⟨0, Nat.pos_of_ne_zero hindex⟩⟩⟩, ?_⟩
          apply Subtype.ext
          rfl
      | inr y => exact False.elim hw

theorem incidentSlot_card {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (v : Vertex ts) : Nat.card (IncidentSlot ts v) = incidentBudget ts v := by
  classical
  cases v with
  | inl b =>
      calc
        _ = ∑ c : Fin (Shapes ts b.1).circles, (Shapes ts b.1).index b.2 c := by
          simp only [IncidentSlot, BipartiteShape.RowSlot, Nat.card_sigma, Nat.card_fin]
        _ = _ := Cactus.encode_row_sum (ts b.1) b.2
  | inr x => exact circleSlotFiber_card ts x

/-- Counting distinct physical neighbors spends no more than the original
incident slots, including repeated Hermite slots. -/
theorem neighbor_card_le_incidentBudget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (v : Vertex ts) :
    Nat.card {w : Vertex ts // Adjacent ts v w} ≤ incidentBudget ts v := by
  classical
  let : Finite (IncidentSlot ts v) := by
    cases v <;> dsimp only [IncidentSlot] <;> infer_instance
  exact (Nat.card_le_card_of_surjective (incidentSlotNeighbor ts v)
    (incidentSlotNeighbor_surjective ts v)).trans_eq (incidentSlot_card ts v)

theorem square_neighbor_card_le_four {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    Nat.card {w : Vertex ts // Adjacent ts (.inl b) w} ≤ 4 :=
  neighbor_card_le_incidentBudget ts (.inl b)

theorem circle_neighbor_card_le_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (x : CircleNode ts) :
    Nat.card {w : Vertex ts // Adjacent ts (.inr x) w} ≤ 2 :=
  neighbor_card_le_incidentBudget ts (.inr x)

theorem boundaryPort_card_le_incidentBudget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.BoundaryPort (Adjacent ts) D) ≤
      ∑ v ∈ D, incidentBudget ts v := by
  classical
  let N := Σ d : D, {w : Vertex ts // Adjacent ts d.val w}
  let f : TraceCut.BoundaryPort (Adjacent ts) D → N :=
    fun p => ⟨p.val.1, ⟨p.val.2.val, p.property⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Sigma.fst hab
    · apply Subtype.ext
      exact congrArg (fun z : N => z.2.val) hab
  calc
    _ ≤ Nat.card N := Nat.card_le_card_of_injective f hf
    _ = ∑ d : D, Nat.card {w : Vertex ts // Adjacent ts d.val w} := by
      simp only [N, Nat.card_sigma]
    _ ≤ ∑ d : D, incidentBudget ts d.val :=
      Finset.sum_le_sum (fun d _ => neighbor_card_le_incidentBudget ts d.val)
    _ = _ := Finset.sum_coe_sort D (incidentBudget ts)

/-- Square and circle cuts retain their separate degree-four and degree-two
budgets in the actual globally glued physical trace graph. -/
theorem boundaryPort_card_le_mixed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.BoundaryPort (Adjacent ts) D) ≤
      4 * D.toLeft.card + 2 * D.toRight.card := by
  classical
  apply (boundaryPort_card_le_incidentBudget ts D).trans_eq
  calc
    _ = ∑ v ∈ D.toLeft.disjSum D.toRight, incidentBudget ts v :=
      congrArg (fun E : Finset (Vertex ts) => ∑ v ∈ E, incidentBudget ts v)
        (Finset.toLeft_disjSum_toRight (u := D)).symm
    _ = _ := by
      rw [Finset.sum_disjSum]
      simp only [incidentBudget, Finset.sum_const, smul_eq_mul]
      ring

theorem boundaryPort_card_le_four_removed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.BoundaryPort (Adjacent ts) D) ≤ 4 * D.card := by
  have hports := boundaryPort_card_le_mixed ts D
  have hcard := Finset.card_toLeft_add_card_toRight (u := D)
  omega

theorem cut_component_card_le_mixed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) D) ≤
      1 + (4 * D.toLeft.card + 2 * D.toRight.card) :=
  (physical_cut_component_card_le ts hk D).trans
    (Nat.add_le_add_left (boundaryPort_card_le_mixed ts D) 1)

theorem cut_component_card_le_four_removed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k) (D : Finset (Vertex ts)) :
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) D) ≤ 1 + 4 * D.card :=
  (physical_cut_component_card_le ts hk D).trans
    (Nat.add_le_add_left (boundaryPort_card_le_four_removed ts D) 1)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
