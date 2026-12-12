import graph.cactus

/-!
# Vertex-deleted reachability and exterior sides of squares

Adjacency and vertex-avoiding reachability (`ReachAvoid`) in the bipartite
Fourier graph, without any graph-library assumptions. Induced embeddings,
and in particular boundary-preserving isomorphisms, transport these paths.
The exterior side of a square (`ExteriorVertex`) consists of the vertices
reachable from an ordered outer boundary after that square is deleted.

For framed shapes, `RootedBoundary` says that both outer boundary circles are
attached only to square zero, by single edges; every encoded cactus has rooted
boundaries and connects its two boundaries. The exterior side of every old
square is preserved exactly by an α attachment (`wrap_exteriorVertex_iff`) and
by horizontal attachment of a boundary-connected piece
(`joinLeft_exteriorVertex_iff`, `joinRight_exteriorVertex_iff`). The proofs use
actual graph reachability and therefore remain valid under arbitrary
boundary-preserving graph isomorphisms.
-/

namespace EllipsoidFitting.Graph

namespace BipartiteShape

/-! ### Reachability after deleting a vertex -/

/-- Vertices of the original bipartite graph. -/
abbrev Vertex (τ : BipartiteShape) := Fin τ.squares ⊕ Fin τ.circles

def Adjacent (τ : BipartiteShape) : τ.Vertex → τ.Vertex → Prop
  | .inl a, .inr c => τ.index a c ≠ 0
  | .inr c, .inl a => τ.index a c ≠ 0
  | _, _ => False

/-- One graph step avoiding a deleted vertex. -/
def AvoidStep (τ : BipartiteShape) (v x y : τ.Vertex) : Prop :=
  x ≠ v ∧ y ≠ v ∧ τ.Adjacent x y

/-- Reachability after deleting a vertex, expressed without any graph-library
assumptions. Endpoints may coincide; every nontrivial step avoids the deletion. -/
def ReachAvoid (τ : BipartiteShape) (v x y : τ.Vertex) : Prop :=
  Relation.ReflTransGen (τ.AvoidStep v) x y

theorem Adjacent.symm {τ : BipartiteShape} {x y : τ.Vertex} (h : τ.Adjacent x y) :
    τ.Adjacent y x := by cases x <;> cases y <;> exact h

theorem AvoidStep.symm {τ : BipartiteShape} {v x y : τ.Vertex} (h : τ.AvoidStep v x y) :
    τ.AvoidStep v y x := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem ReachAvoid.symm {τ : BipartiteShape} {v x y : τ.Vertex} (h : τ.ReachAvoid v x y) :
    τ.ReachAvoid v y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- A partition with no edge crossing away from the deleted vertex is constant
on every remaining connected component. -/
theorem ReachAvoid.partition {τ : BipartiteShape} {v x y : τ.Vertex}
    (h : τ.ReachAvoid v x y) (P : τ.Vertex → Prop)
    (hstep : ∀ a b, τ.AvoidStep v a b → (P a ↔ P b)) : P x ↔ P y := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hstep _ _ hab)

theorem ReachAvoid.eq_of_isolated {τ : BipartiteShape} {v x y : τ.Vertex}
    (h : τ.ReachAvoid v x y) (hx : ∀ z, ¬τ.AvoidStep v x z) : x = y := by
  induction h with
  | refl => rfl
  | tail _ hab ih =>
    subst ih
    exact False.elim (hx _ hab)

def BoundaryConnected (τ : BipartiteShape) : Prop :=
  Relation.ReflTransGen τ.Adjacent (.inr τ.left) (.inr τ.right)

/-! ### Induced embeddings -/

/-- An induced embedding of the bipartite Fourier incidence matrix. Boundaries
need not remain outer boundaries after attaching this piece to another piece. -/
structure Embedding (τ σ : BipartiteShape) where
  square : Fin τ.squares ↪ Fin σ.squares
  circle : Fin τ.circles ↪ Fin σ.circles
  edge : ∀ a b, σ.index (square a) (circle b) = τ.index a b

def Embedding.vertexEmbedding {τ σ : BipartiteShape} (e : Embedding τ σ) :
    τ.Vertex ↪ σ.Vertex := Function.Embedding.sumMap e.square e.circle

/-- Attaching a piece introduces no additional incidence at one of its old
squares: each nonzero circle entry comes from an old circle. -/
def Embedding.RowSurjective {τ σ : BipartiteShape} (e : Embedding τ σ) : Prop :=
  ∀ a c, σ.index (e.square a) c ≠ 0 → ∃ b, e.circle b = c

theorem Embedding.adjacent_iff {τ σ : BipartiteShape} (e : Embedding τ σ) (x y : τ.Vertex) :
    σ.Adjacent (e.vertexEmbedding x) (e.vertexEmbedding y) ↔ τ.Adjacent x y := by
  cases x <;> cases y <;> simp [Adjacent, vertexEmbedding, e.edge]

theorem Embedding.reach_map {τ σ : BipartiteShape} (e : Embedding τ σ)
    {x y : τ.Vertex} (h : Relation.ReflTransGen τ.Adjacent x y) :
    Relation.ReflTransGen σ.Adjacent (e.vertexEmbedding x) (e.vertexEmbedding y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ((e.adjacent_iff _ _).mpr hstep)

theorem Embedding.reachAvoid_map {τ σ : BipartiteShape} (e : Embedding τ σ)
    {v x y : τ.Vertex} (h : τ.ReachAvoid v x y) :
    σ.ReachAvoid (e.vertexEmbedding v) (e.vertexEmbedding x) (e.vertexEmbedding y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    apply ih.tail
    exact ⟨e.vertexEmbedding.injective.ne hstep.1, e.vertexEmbedding.injective.ne hstep.2.1,
      (e.adjacent_iff _ _).mpr hstep.2.2⟩

theorem Embedding.reachAvoid_of_disjoint {τ σ : BipartiteShape} (e : Embedding τ σ)
    (a : Fin σ.squares) (hdisj : ∀ b, e.square b ≠ a) {x y : τ.Vertex}
    (h : Relation.ReflTransGen τ.Adjacent x y) :
    σ.ReachAvoid (.inl a) (e.vertexEmbedding x) (e.vertexEmbedding y) := by
  have hne (z : τ.Vertex) : e.vertexEmbedding z ≠ .inl a := by
    cases z with
    | inl b => intro he; exact hdisj b (Sum.inl.inj he)
    | inr c => intro he; cases he
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hne _, hne _, (e.adjacent_iff _ _).mpr hstep⟩

/-- A boundary-preserving graph isomorphism, viewed as an induced embedding. -/
def Iso.toEmbedding {τ σ : BipartiteShape} (e : Iso τ σ) : Embedding τ σ where
  square := e.square.toEmbedding
  circle := e.circle.toEmbedding
  edge := e.edge

/-- Arbitrary graph isomorphisms preserve the intrinsic components obtained
by deleting a vertex. No particular derivation or polygon decomposition occurs
in this statement. -/
theorem Iso.reachAvoid_iff {τ σ : BipartiteShape} (e : Iso τ σ) (v x y : τ.Vertex) :
    σ.ReachAvoid (e.toEmbedding.vertexEmbedding v) (e.toEmbedding.vertexEmbedding x)
      (e.toEmbedding.vertexEmbedding y) ↔ τ.ReachAvoid v x y := by
  refine ⟨fun h => ?_, e.toEmbedding.reachAvoid_map⟩
  have hinv (z : τ.Vertex) :
      e.symm.toEmbedding.vertexEmbedding (e.toEmbedding.vertexEmbedding z) = z := by
    cases z
    · exact congrArg Sum.inl (e.square.symm_apply_apply _)
    · exact congrArg Sum.inr (e.circle.symm_apply_apply _)
  simpa only [hinv] using e.symm.toEmbedding.reachAvoid_map h

/-! ### Exterior sides of a deleted square -/

/-- Exterior membership for either type of vertex.

Paper: Quantitative-sharpening note §6: actual graph grammar. -/
def ExteriorVertex (τ : BipartiteShape) (a : Fin τ.squares) (x : τ.Vertex) : Prop :=
  τ.ReachAvoid (.inl a) (.inr τ.left) x ∨ τ.ReachAvoid (.inl a) (.inr τ.right) x

theorem ExteriorVertex.step_iff {τ : BipartiteShape} {a : Fin τ.squares} {x y : τ.Vertex}
    (h : τ.AvoidStep (.inl a) x y) : τ.ExteriorVertex a x ↔ τ.ExteriorVertex a y := by
  constructor <;> rintro (hl | hr)
  · exact Or.inl (hl.tail h)
  · exact Or.inr (hr.tail h)
  · exact Or.inl (hl.tail h.symm)
  · exact Or.inr (hr.tail h.symm)

theorem ExteriorVertex.append {τ : BipartiteShape} {a : Fin τ.squares} {x y : τ.Vertex}
    (hx : τ.ExteriorVertex a x) (h : τ.ReachAvoid (.inl a) x y) :
    τ.ExteriorVertex a y := by
  rcases hx with hl | hr
  · exact Or.inl (hl.trans h)
  · exact Or.inr (hr.trans h)

theorem Embedding.exteriorVertex_map {τ σ : BipartiteShape} (e : Embedding τ σ)
    (a : Fin τ.squares)
    (hl : σ.ExteriorVertex (e.square a) (.inr (e.circle τ.left)))
    (hr : σ.ExteriorVertex (e.square a) (.inr (e.circle τ.right)))
    {x : τ.Vertex} (hx : τ.ExteriorVertex a x) :
    σ.ExteriorVertex (e.square a) (e.vertexEmbedding x) := by
  rcases hx with hx | hx
  · exact hl.append (e.reachAvoid_map hx)
  · exact hr.append (e.reachAvoid_map hx)

end BipartiteShape

namespace FramedShape

/-! ### Rooted boundaries -/

/-- The exterior boundaries are attached only to square zero, by single edges. -/
def RootedBoundary (τ : FramedShape) : Prop :=
  ∀ s, τ.edge s 0 = (if s = 0 then 1 else 0) ∧ τ.edge s 1 = (if s = 0 then 1 else 0)

theorem leaf_rootedBoundary : leaf.RootedBoundary := by
  intro s
  simp [leaf]

theorem wrap_rootedBoundary (τ : FramedShape) : τ.wrap.RootedBoundary := by
  intro s
  simp [wrap]

theorem terminal_rootedBoundary (ts : List FramedShape) : (terminal ts).RootedBoundary := by
  cases ts with
  | nil => exact leaf_rootedBoundary
  | cons τ ts => exact wrap_rootedBoundary _

theorem stem_rootedBoundary (l : ℕ) {τ : FramedShape} (hτ : τ.RootedBoundary) :
    (stem l τ).RootedBoundary := by
  cases l with
  | zero => exact hτ
  | succ l => exact wrap_rootedBoundary _

/-- Every rooted piece connects its two boundaries through its root square. -/
theorem boundaryConnected_of_rooted {τ : FramedShape} (hτ : τ.RootedBoundary)
    (hs : 0 < τ.squares) : τ.toShape.BoundaryConnected := by
  let a : Fin τ.toShape.squares := ⟨0, hs⟩
  have hl : τ.toShape.Adjacent (.inr τ.toShape.left) (.inl a) := by
    change τ.edge 0 0 ≠ 0
    rw [(hτ 0).1]
    decide
  have hr : τ.toShape.Adjacent (.inl a) (.inr τ.toShape.right) := by
    change τ.edge 0 1 ≠ 0
    rw [(hτ 0).2]
    decide
  exact (Relation.ReflTransGen.single hl).tail hr

/-! ### Exterior sides under α attachment -/

/-- The old graph is an induced subgraph after a fresh α square is attached. -/
def wrapEmbedding (τ : FramedShape) : BipartiteShape.Embedding τ.toShape τ.wrap.toShape where
  square := {
    toFun := fun a => ⟨(a : ℕ) + 1, by
      have h : (a : ℕ) < τ.squares := a.isLt
      change (a : ℕ) + 1 < τ.squares + 1
      omega⟩
    inj' := by intro a b h; apply Fin.ext; have := congrArg Fin.val h; simpa using this }
  circle := {
    toFun := fun c => ⟨(c : ℕ) + 2, by
      have h : (c : ℕ) < τ.interior + 2 := c.isLt
      change (c : ℕ) + 2 < τ.interior + 2 + 2
      omega⟩
    inj' := by intro a b h; apply Fin.ext; have := congrArg Fin.val h; simpa using this }
  edge := by
    intro a c
    have ha : (a : ℕ) < τ.squares := a.isLt
    have hc : (c : ℕ) < τ.interior + 2 := c.isLt
    change τ.wrap.edge ((a : ℕ) + 1) ((c : ℕ) + 2) = τ.edge a c
    simp [wrap, value, ha, hc]

theorem wrapEmbedding_rowSurjective (τ : FramedShape) : τ.wrapEmbedding.RowSurjective := by
  intro a c he
  change τ.wrap.edge ((a : ℕ) + 1) c ≠ 0 at he
  have hc2 : 2 ≤ (c : ℕ) := by
    by_contra h
    simp [wrap, h] at he
  have hc : (c : ℕ) < τ.interior + 2 + 2 := c.isLt
  refine ⟨⟨(c : ℕ) - 2, by change _ < τ.interior + 2; omega⟩, ?_⟩
  apply Fin.ext
  change (c : ℕ) - 2 + 2 = (c : ℕ)
  omega

private theorem wrap_boundary_exterior (τ : FramedShape) (a : Fin τ.toShape.squares)
    (b : Fin τ.toShape.circles) (hb : b = τ.toShape.left ∨ b = τ.toShape.right) :
    τ.wrap.toShape.ExteriorVertex (τ.wrapEmbedding.square a)
      (.inr (τ.wrapEmbedding.circle b)) := by
  let r : Fin τ.wrap.toShape.squares := ⟨0, by change 0 < τ.squares + 1; omega⟩
  have hne : r ≠ τ.wrapEmbedding.square a := by
    intro h
    have he := congrArg Fin.val h
    simp [r, wrapEmbedding] at he
  have hstep (c : Fin τ.wrap.toShape.circles) (hc : (c : ℕ) < 4) :
      τ.wrap.toShape.AvoidStep (.inl (τ.wrapEmbedding.square a)) (.inl r) (.inr c) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hne (Sum.inl.inj h)
    · intro h; cases h
    · change τ.wrap.edge r c ≠ 0
      simp [wrap, r, hc]
  have hfirst := (hstep τ.wrap.toShape.left (by change (0 : ℕ) < 4; decide)).symm
  have hb4 : (τ.wrapEmbedding.circle b : ℕ) < 4 := by
    rcases hb with rfl | rfl
    · change (2 : ℕ) < 4; decide
    · change (3 : ℕ) < 4; decide
  exact Or.inl ((Relation.ReflTransGen.single hfirst).tail (hstep _ hb4))

private def unWrapSquare (τ : FramedShape) (s : Fin τ.wrap.toShape.squares)
    (h : (s : ℕ) ≠ 0) : Fin τ.toShape.squares :=
  ⟨(s : ℕ) - 1, by have hs := s.isLt; change (s : ℕ) < τ.squares + 1 at hs; change _ < τ.squares; omega⟩

private def unWrapCircle (τ : FramedShape) (c : Fin τ.wrap.toShape.circles)
    (h : ¬((c : ℕ) < 2)) : Fin τ.toShape.circles :=
  ⟨(c : ℕ) - 2, by have hc := c.isLt; change (c : ℕ) < τ.interior + 2 + 2 at hc; change _ < τ.interior + 2; omega⟩

private def wrapExterior (τ : FramedShape) (a : Fin τ.toShape.squares) :
    τ.wrap.toShape.Vertex → Prop
  | .inl s => if h : (s : ℕ) = 0 then True
    else τ.toShape.ExteriorVertex a (.inl (unWrapSquare τ s h))
  | .inr c => if h : (c : ℕ) < 2 then True
    else τ.toShape.ExteriorVertex a (.inr (unWrapCircle τ c h))

private theorem wrapExterior_image (τ : FramedShape) (a : Fin τ.toShape.squares)
    (x : τ.toShape.Vertex) :
    wrapExterior τ a (τ.wrapEmbedding.vertexEmbedding x) ↔ τ.toShape.ExteriorVertex a x := by
  cases x with
  | inl s =>
    change wrapExterior τ a (.inl ⟨(s : ℕ) + 1, _⟩) ↔ _
    simp [wrapExterior, unWrapSquare]
    rfl
  | inr c =>
    change wrapExterior τ a (.inr ⟨(c : ℕ) + 2, _⟩) ↔ _
    simp [wrapExterior, unWrapCircle]
    rfl

private theorem wrapExterior_step (τ : FramedShape) (a : Fin τ.toShape.squares)
    (x y : τ.wrap.toShape.Vertex)
    (hxy : τ.wrap.toShape.AvoidStep (.inl (τ.wrapEmbedding.square a)) x y) :
    wrapExterior τ a x ↔ wrapExterior τ a y := by
  rcases hxy with ⟨hx, hy, hadj⟩
  have hinc (s : Fin τ.wrap.toShape.squares) (c : Fin τ.wrap.toShape.circles)
      (hs : s ≠ τ.wrapEmbedding.square a) (he : τ.wrap.toShape.index s c ≠ 0) :
      wrapExterior τ a (.inl s) ↔ wrapExterior τ a (.inr c) := by
    change τ.wrap.edge s c ≠ 0 at he
    by_cases hs0 : (s : ℕ) = 0
    · have hc4 : (c : ℕ) < 4 := by
        by_contra h
        simp [wrap, hs0, h] at he
      simp only [wrapExterior, dite_eq_left hs0]
      by_cases hc2 : (c : ℕ) < 2
      · simp [hc2]
      · simp only [dite_eq_right hc2, true_iff]
        have hc : (c : ℕ) = 2 ∨ (c : ℕ) = 3 := by omega
        rcases hc with hc | hc
        · have hval : unWrapCircle τ c hc2 = τ.toShape.left := by
            apply Fin.ext
            simp [unWrapCircle, hc, toShape]
          rw [hval]
          exact Or.inl .refl
        · have hval : unWrapCircle τ c hc2 = τ.toShape.right := by
            apply Fin.ext
            simp [unWrapCircle, hc, toShape]
          rw [hval]
          exact Or.inr .refl
    · have hc2 : ¬((c : ℕ) < 2) := by
        intro h
        simp [wrap, hs0, show ¬2 ≤ (c : ℕ) by omega] at he
      have hsOld : unWrapSquare τ s hs0 ≠ a := by
        intro h
        apply hs
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [unWrapSquare] at hv
        change (s : ℕ) = (a : ℕ) + 1
        omega
      have haBound : (s : ℕ) - 1 < τ.squares := (unWrapSquare τ s hs0).isLt
      have hcBound : (c : ℕ) - 2 < τ.interior + 2 := (unWrapCircle τ c hc2).isLt
      have hold : τ.toShape.AvoidStep (.inl a)
          (.inl (unWrapSquare τ s hs0)) (.inr (unWrapCircle τ c hc2)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hsOld (Sum.inl.inj h)
        · intro h; cases h
        · change τ.edge ((s : ℕ) - 1) ((c : ℕ) - 2) ≠ 0
          simpa [wrap, hs0, show 2 ≤ (c : ℕ) by omega, value, haBound, hcBound] using he
      simpa only [wrapExterior, dite_eq_right hs0, dite_eq_right hc2] using BipartiteShape.ExteriorVertex.step_iff hold
  cases x with
  | inl s =>
    cases y with
    | inl b => exact False.elim hadj
    | inr c => exact hinc s c (by intro h; exact hx (congrArg Sum.inl h)) hadj
  | inr c =>
    cases y with
    | inr d => exact False.elim hadj
    | inl s => exact (hinc s c (by intro h; exact hy (congrArg Sum.inl h)) hadj).symm

/-- α attachment preserves the entire intrinsic exterior side of every old
square, not just that of the root, including when deleting the old root
separates its two old boundary components. This is the induction step
through MP paths. -/
theorem wrap_exteriorVertex_iff (τ : FramedShape) (a : Fin τ.toShape.squares)
    (x : τ.toShape.Vertex) :
    τ.wrap.toShape.ExteriorVertex (τ.wrapEmbedding.square a)
      (τ.wrapEmbedding.vertexEmbedding x) ↔ τ.toShape.ExteriorVertex a x := by
  constructor
  · rintro (hl | hr)
    · apply (wrapExterior_image τ a x).mp
      exact (hl.partition (wrapExterior τ a) (wrapExterior_step τ a)).mp
        (by change True; trivial)
    · apply (wrapExterior_image τ a x).mp
      exact (hr.partition (wrapExterior τ a) (wrapExterior_step τ a)).mp
        (by change True; trivial)
  · exact τ.wrapEmbedding.exteriorVertex_map a
      (wrap_boundary_exterior τ a _ (Or.inl rfl))
      (wrap_boundary_exterior τ a _ (Or.inr rfl))

/-! ### Exterior sides under horizontal attachment -/

private def joinLeftCircle (τ σ : FramedShape) (c : Fin τ.toShape.circles) :
    Fin (join τ σ).toShape.circles :=
  ⟨if (c : ℕ) = 0 then 0 else if (c : ℕ) = 1 then 2 else (c : ℕ) + 1, by
    have hc : (c : ℕ) < τ.interior + 2 := c.isLt
    change _ < τ.interior + σ.interior + 1 + 2
    split_ifs <;> omega⟩

private def joinRightCircle (τ σ : FramedShape) (c : Fin σ.toShape.circles) :
    Fin (join τ σ).toShape.circles :=
  ⟨if (c : ℕ) = 0 then 2 else if (c : ℕ) = 1 then 1 else (c : ℕ) + (τ.interior + 1), by
    have hc : (c : ℕ) < σ.interior + 2 := c.isLt
    change _ < τ.interior + σ.interior + 1 + 2
    split_ifs <;> omega⟩

/-- Inclusion of the first piece in horizontal concatenation. -/
def joinLeftEmbedding (τ σ : FramedShape) :
    BipartiteShape.Embedding τ.toShape (join τ σ).toShape where
  square := {
    toFun := fun a => ⟨a, by
      have h : (a : ℕ) < τ.squares := a.isLt
      change (a : ℕ) < τ.squares + σ.squares
      omega⟩
    inj' := by
      intro a b h
      apply Fin.ext
      have hv := congrArg (fun x : Fin (join τ σ).toShape.squares => x.val) h
      exact hv }
  circle := {
    toFun := joinLeftCircle τ σ
    inj' := by
      intro a b h
      apply Fin.ext
      have he := congrArg Fin.val h
      simp only [joinLeftCircle] at he
      split_ifs at he <;> omega }
  edge := by
    intro a c
    have ha : (a : ℕ) < τ.squares := a.isLt
    have hc : (c : ℕ) < τ.interior + 2 := c.isLt
    change (join τ σ).edge a (joinLeftCircle τ σ c) = τ.edge a c
    by_cases hc0 : (c : ℕ) = 0
    · simp [join, joinLeftCircle, hc0, value, ha]
    by_cases hc1 : (c : ℕ) = 1
    · simp [join, joinLeftCircle, hc1, value, ha]
    · simp [join, joinLeftCircle, hc0, hc1, value, ha, hc, show (c : ℕ) + 1 ≠ 2 by omega,
        show 3 ≤ (c : ℕ) + 1 by omega, show (c : ℕ) + 1 < τ.interior + 3 by omega]

/-- Inclusion of the second piece in horizontal concatenation. -/
def joinRightEmbedding (τ σ : FramedShape) :
    BipartiteShape.Embedding σ.toShape (join τ σ).toShape where
  square := {
    toFun := fun a => ⟨(a : ℕ) + τ.squares, by
      have h : (a : ℕ) < σ.squares := a.isLt
      change (a : ℕ) + τ.squares < τ.squares + σ.squares
      omega⟩
    inj' := by
      intro a b h
      apply Fin.ext
      have hv := congrArg (fun x : Fin (join τ σ).toShape.squares => x.val) h
      change (a : ℕ) + τ.squares = (b : ℕ) + τ.squares at hv
      omega }
  circle := {
    toFun := joinRightCircle τ σ
    inj' := by
      intro a b h
      apply Fin.ext
      have he := congrArg Fin.val h
      simp only [joinRightCircle] at he
      split_ifs at he <;> omega }
  edge := by
    intro a c
    have ha : (a : ℕ) < σ.squares := a.isLt
    have hc : (c : ℕ) < σ.interior + 2 := c.isLt
    change (join τ σ).edge ((a : ℕ) + τ.squares) (joinRightCircle τ σ c) = σ.edge a c
    by_cases hc0 : (c : ℕ) = 0
    · simp [join, joinRightCircle, hc0, value, ha]
    by_cases hc1 : (c : ℕ) = 1
    · simp [join, joinRightCircle, hc1, value, ha]
    · simp [join, joinRightCircle, hc0, hc1, value, ha, hc,
        show (c : ℕ) + (τ.interior + 1) ≠ 1 by omega,
        show (c : ℕ) + (τ.interior + 1) ≠ 2 by omega,
        show τ.interior + 3 ≤ (c : ℕ) + (τ.interior + 1) by omega]

theorem join_boundaryConnected {τ σ : FramedShape}
    (hτ : τ.toShape.BoundaryConnected) (hσ : σ.toShape.BoundaryConnected) :
    (join τ σ).toShape.BoundaryConnected := by
  have hl := (joinLeftEmbedding τ σ).reach_map hτ
  have hr := (joinRightEmbedding τ σ).reach_map hσ
  exact hl.trans hr

theorem chain_boundaryConnected {ts : List FramedShape} (hne : ts ≠ [])
    (h : ∀ τ ∈ ts, τ.toShape.BoundaryConnected) : (chain ts).toShape.BoundaryConnected := by
  match ts with
  | [] => contradiction
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_boundaryConnected (h τ (by simp))
      (chain_boundaryConnected (by simp) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem joinLeftEmbedding_rowSurjective (τ σ : FramedShape) :
    (joinLeftEmbedding τ σ).RowSurjective := by
  intro a c he
  have ha : (a : ℕ) < τ.squares := a.isLt
  change (join τ σ).edge a c ≠ 0 at he
  by_cases hc0 : (c : ℕ) = 0
  · refine ⟨τ.toShape.left, ?_⟩
    apply Fin.ext
    change 0 = (c : ℕ)
    exact hc0.symm
  by_cases hc2 : (c : ℕ) = 2
  · refine ⟨τ.toShape.right, ?_⟩
    apply Fin.ext
    change 2 = (c : ℕ)
    exact hc2.symm
  have hci : 3 ≤ (c : ℕ) ∧ (c : ℕ) < τ.interior + 3 := by
    by_contra h
    simp [join, ha, hc0, hc2, h] at he
  refine ⟨⟨(c : ℕ) - 1, by change _ < τ.interior + 2; omega⟩, ?_⟩
  apply Fin.ext
  change (if (c : ℕ) - 1 = 0 then 0 else if (c : ℕ) - 1 = 1 then 2 else (c : ℕ) - 1 + 1) = (c : ℕ)
  split_ifs <;> omega

theorem joinRightEmbedding_rowSurjective (τ σ : FramedShape) :
    (joinRightEmbedding τ σ).RowSurjective := by
  intro a c he
  change (join τ σ).edge ((a : ℕ) + τ.squares) c ≠ 0 at he
  by_cases hc2 : (c : ℕ) = 2
  · refine ⟨σ.toShape.left, ?_⟩
    apply Fin.ext
    change 2 = (c : ℕ)
    exact hc2.symm
  by_cases hc1 : (c : ℕ) = 1
  · refine ⟨σ.toShape.right, ?_⟩
    apply Fin.ext
    change 1 = (c : ℕ)
    exact hc1.symm
  have hci : τ.interior + 3 ≤ (c : ℕ) := by
    by_contra h
    simp [join, hc2, hc1, h] at he
  have hc : (c : ℕ) < τ.interior + σ.interior + 1 + 2 := c.isLt
  refine ⟨⟨(c : ℕ) - (τ.interior + 1), by change _ < σ.interior + 2; omega⟩, ?_⟩
  apply Fin.ext
  change (if (c : ℕ) - (τ.interior + 1) = 0 then 2 else
    if (c : ℕ) - (τ.interior + 1) = 1 then 1 else (c : ℕ) - (τ.interior + 1) + (τ.interior + 1)) = (c : ℕ)
  split_ifs <;> omega

private theorem joinLeft_right_exterior (τ σ : FramedShape) (hσ : σ.toShape.BoundaryConnected)
    (a : Fin τ.toShape.squares) :
    (join τ σ).toShape.ExteriorVertex ((joinLeftEmbedding τ σ).square a)
      (.inr ((joinLeftEmbedding τ σ).circle τ.toShape.right)) := by
  have hd (b : Fin σ.toShape.squares) : (joinRightEmbedding τ σ).square b ≠
      (joinLeftEmbedding τ σ).square a := by
    intro h
    have hv := congrArg Fin.val h
    have ha : (a : ℕ) < τ.squares := a.isLt
    change (b : ℕ) + τ.squares = (a : ℕ) at hv
    omega
  have h := (joinRightEmbedding τ σ).reachAvoid_of_disjoint
    ((joinLeftEmbedding τ σ).square a) hd hσ
  have hs : (joinRightEmbedding τ σ).vertexEmbedding (.inr σ.toShape.left) =
      .inr ((joinLeftEmbedding τ σ).circle τ.toShape.right) := by rfl
  have ht : (joinRightEmbedding τ σ).vertexEmbedding (.inr σ.toShape.right) =
      .inr (join τ σ).toShape.right := by rfl
  rw [hs, ht] at h
  exact Or.inr h.symm

private def unJoinLeftSquare (τ σ : FramedShape) (s : Fin (join τ σ).toShape.squares)
    (h : (s : ℕ) < τ.squares) : Fin τ.toShape.squares := ⟨s, h⟩

private def unJoinLeftCircle (τ σ : FramedShape) (c : Fin (join τ σ).toShape.circles)
    (h : 3 ≤ (c : ℕ) ∧ (c : ℕ) < τ.interior + 3) : Fin τ.toShape.circles :=
  ⟨(c : ℕ) - 1, by change _ < τ.interior + 2; omega⟩

private def joinLeftExterior (τ σ : FramedShape) (a : Fin τ.toShape.squares) :
    (join τ σ).toShape.Vertex → Prop
  | .inl s => if h : (s : ℕ) < τ.squares then
      τ.toShape.ExteriorVertex a (.inl (unJoinLeftSquare τ σ s h)) else True
  | .inr c => if h : 3 ≤ (c : ℕ) ∧ (c : ℕ) < τ.interior + 3 then
      τ.toShape.ExteriorVertex a (.inr (unJoinLeftCircle τ σ c h)) else True

private theorem joinLeftExterior_image (τ σ : FramedShape) (a : Fin τ.toShape.squares)
    (x : τ.toShape.Vertex) :
    joinLeftExterior τ σ a ((joinLeftEmbedding τ σ).vertexEmbedding x) ↔
      τ.toShape.ExteriorVertex a x := by
  cases x with
  | inl s =>
    change joinLeftExterior τ σ a (.inl ⟨(s : ℕ), _⟩) ↔ _
    have hs : (s : ℕ) < τ.squares := s.isLt
    simp [joinLeftExterior, hs, unJoinLeftSquare]
    rfl
  | inr c =>
    change joinLeftExterior τ σ a (.inr (joinLeftCircle τ σ c)) ↔ _
    by_cases hc0 : (c : ℕ) = 0
    · have hc : c = τ.toShape.left := Fin.ext hc0
      subst c
      change True ↔ τ.toShape.ExteriorVertex a (.inr τ.toShape.left)
      exact iff_of_true trivial (Or.inl .refl)
    by_cases hc1 : (c : ℕ) = 1
    · have hc : c = τ.toShape.right := Fin.ext hc1
      subst c
      change True ↔ τ.toShape.ExteriorVertex a (.inr τ.toShape.right)
      exact iff_of_true trivial (Or.inr .refl)
    · have hcb : (c : ℕ) < τ.interior + 2 := c.isLt
      simp [joinLeftCircle, hc0, hc1, joinLeftExterior, unJoinLeftCircle,
        show 3 ≤ (c : ℕ) + 1 by omega, show (c : ℕ) + 1 < τ.interior + 3 by omega]
      rfl

private theorem joinLeftExterior_step (τ σ : FramedShape) (a : Fin τ.toShape.squares)
    (x y : (join τ σ).toShape.Vertex)
    (hxy : (join τ σ).toShape.AvoidStep (.inl ((joinLeftEmbedding τ σ).square a)) x y) :
    joinLeftExterior τ σ a x ↔ joinLeftExterior τ σ a y := by
  rcases hxy with ⟨hx, hy, hadj⟩
  have hinc (s : Fin (join τ σ).toShape.squares) (c : Fin (join τ σ).toShape.circles)
      (hs : s ≠ (joinLeftEmbedding τ σ).square a)
      (he : (join τ σ).toShape.index s c ≠ 0) :
      joinLeftExterior τ σ a (.inl s) ↔ joinLeftExterior τ σ a (.inr c) := by
    change (join τ σ).edge s c ≠ 0 at he
    by_cases hsτ : (s : ℕ) < τ.squares
    · have hsOld : unJoinLeftSquare τ σ s hsτ ≠ a := by
        intro h
        have hv := congrArg Fin.val h
        apply hs
        apply Fin.ext
        exact hv
      have hold (b : Fin τ.toShape.circles) (hb : τ.toShape.index (unJoinLeftSquare τ σ s hsτ) b ≠ 0) :
          τ.toShape.ExteriorVertex a (.inl (unJoinLeftSquare τ σ s hsτ)) ↔
            τ.toShape.ExteriorVertex a (.inr b) := by
        apply BipartiteShape.ExteriorVertex.step_iff
        refine ⟨?_, ?_, hb⟩
        · intro h; exact hsOld (Sum.inl.inj h)
        · intro h; cases h
      by_cases hc0 : (c : ℕ) = 0
      · have hi : τ.toShape.index (unJoinLeftSquare τ σ s hsτ) τ.toShape.left ≠ 0 := by
          simpa [join, hsτ, hc0, value, unJoinLeftSquare, toShape] using he
        have hp := hold _ hi
        have ho : τ.toShape.ExteriorVertex a (.inl (unJoinLeftSquare τ σ s hsτ)) := hp.mpr (Or.inl .refl)
        simpa [joinLeftExterior, hsτ, hc0] using (iff_of_true ho trivial)
      by_cases hc2 : (c : ℕ) = 2
      · have hi : τ.toShape.index (unJoinLeftSquare τ σ s hsτ) τ.toShape.right ≠ 0 := by
          simpa [join, hsτ, hc0, hc2, value, unJoinLeftSquare, toShape] using he
        have hp := hold _ hi
        have ho : τ.toShape.ExteriorVertex a (.inl (unJoinLeftSquare τ σ s hsτ)) := hp.mpr (Or.inr .refl)
        simpa [joinLeftExterior, hsτ, hc2] using (iff_of_true ho trivial)
      by_cases hci : 3 ≤ (c : ℕ) ∧ (c : ℕ) < τ.interior + 3
      · have hi : τ.toShape.index (unJoinLeftSquare τ σ s hsτ) (unJoinLeftCircle τ σ c hci) ≠ 0 := by
          have hcb : (c : ℕ) - 1 < τ.interior + 2 := by omega
          simpa [join, hsτ, hc0, hc2, hci, value, unJoinLeftSquare, unJoinLeftCircle, toShape, hcb] using he
        simpa only [joinLeftExterior, dite_eq_left hsτ, dite_eq_left hci] using hold _ hi
      · simp [join, hsτ, hc0, hc2, hci] at he
    · have hci : ¬(3 ≤ (c : ℕ) ∧ (c : ℕ) < τ.interior + 3) := by
        rintro ⟨hc3, hcτ⟩
        simp [join, hsτ, show (c : ℕ) ≠ 2 by omega, show (c : ℕ) ≠ 1 by omega,
          show ¬τ.interior + 3 ≤ (c : ℕ) by omega] at he
      simp [joinLeftExterior, hsτ, hci]
  cases x with
  | inl s =>
    cases y with
    | inl b => exact False.elim hadj
    | inr c => exact hinc s c (by intro h; exact hx (congrArg Sum.inl h)) hadj
  | inr c =>
    cases y with
    | inr d => exact False.elim hadj
    | inl s => exact (hinc s c (by intro h; exact hy (congrArg Sum.inl h)) hadj).symm

/-- Horizontal attachment preserves the exterior side of every square of the
left piece, as soon as the complementary piece joins its own two boundaries. -/
theorem joinLeft_exteriorVertex_iff (τ σ : FramedShape) (hσ : σ.toShape.BoundaryConnected)
    (a : Fin τ.toShape.squares) (x : τ.toShape.Vertex) :
    (join τ σ).toShape.ExteriorVertex ((joinLeftEmbedding τ σ).square a)
      ((joinLeftEmbedding τ σ).vertexEmbedding x) ↔ τ.toShape.ExteriorVertex a x := by
  constructor
  · rintro (hl | hr)
    · apply (joinLeftExterior_image τ σ a x).mp
      exact (hl.partition (joinLeftExterior τ σ a) (joinLeftExterior_step τ σ a)).mp
        (by change True; trivial)
    · apply (joinLeftExterior_image τ σ a x).mp
      exact (hr.partition (joinLeftExterior τ σ a) (joinLeftExterior_step τ σ a)).mp
        (by change True; trivial)
  · exact (joinLeftEmbedding τ σ).exteriorVertex_map a (Or.inl .refl)
      (joinLeft_right_exterior τ σ hσ a)

private theorem joinRight_left_exterior (τ σ : FramedShape) (hτ : τ.toShape.BoundaryConnected)
    (a : Fin σ.toShape.squares) :
    (join τ σ).toShape.ExteriorVertex ((joinRightEmbedding τ σ).square a)
      (.inr ((joinRightEmbedding τ σ).circle σ.toShape.left)) := by
  have hd (b : Fin τ.toShape.squares) : (joinLeftEmbedding τ σ).square b ≠
      (joinRightEmbedding τ σ).square a := by
    intro h
    have hv := congrArg Fin.val h
    have hb : (b : ℕ) < τ.squares := b.isLt
    change (b : ℕ) = (a : ℕ) + τ.squares at hv
    omega
  have h := (joinLeftEmbedding τ σ).reachAvoid_of_disjoint
    ((joinRightEmbedding τ σ).square a) hd hτ
  have hs : (joinLeftEmbedding τ σ).vertexEmbedding (.inr τ.toShape.left) =
      .inr (join τ σ).toShape.left := by rfl
  have ht : (joinLeftEmbedding τ σ).vertexEmbedding (.inr τ.toShape.right) =
      .inr ((joinRightEmbedding τ σ).circle σ.toShape.left) := by rfl
  rw [hs, ht] at h
  exact Or.inl h

private def unJoinRightSquare (τ σ : FramedShape) (s : Fin (join τ σ).toShape.squares)
    (h : τ.squares ≤ (s : ℕ)) : Fin σ.toShape.squares :=
  ⟨(s : ℕ) - τ.squares, by have hs := s.isLt; change (s : ℕ) < τ.squares + σ.squares at hs; change _ < σ.squares; omega⟩

private def unJoinRightCircle (τ σ : FramedShape) (c : Fin (join τ σ).toShape.circles)
    (h : τ.interior + 3 ≤ (c : ℕ)) : Fin σ.toShape.circles :=
  ⟨(c : ℕ) - (τ.interior + 1), by have hc := c.isLt; change (c : ℕ) < τ.interior + σ.interior + 1 + 2 at hc; change _ < σ.interior + 2; omega⟩

private def joinRightExterior (τ σ : FramedShape) (a : Fin σ.toShape.squares) :
    (join τ σ).toShape.Vertex → Prop
  | .inl s => if h : τ.squares ≤ (s : ℕ) then
      σ.toShape.ExteriorVertex a (.inl (unJoinRightSquare τ σ s h)) else True
  | .inr c => if h : τ.interior + 3 ≤ (c : ℕ) then
      σ.toShape.ExteriorVertex a (.inr (unJoinRightCircle τ σ c h)) else True

private theorem joinRightExterior_image (τ σ : FramedShape) (a : Fin σ.toShape.squares)
    (x : σ.toShape.Vertex) :
    joinRightExterior τ σ a ((joinRightEmbedding τ σ).vertexEmbedding x) ↔
      σ.toShape.ExteriorVertex a x := by
  cases x with
  | inl s =>
    change joinRightExterior τ σ a (.inl ⟨(s : ℕ) + τ.squares, _⟩) ↔ _
    simp [joinRightExterior, unJoinRightSquare]
    rfl
  | inr c =>
    change joinRightExterior τ σ a (.inr (joinRightCircle τ σ c)) ↔ _
    by_cases hc0 : (c : ℕ) = 0
    · have hc : c = σ.toShape.left := Fin.ext hc0
      subst c
      have hP : joinRightExterior τ σ a (.inr (joinRightCircle τ σ σ.toShape.left)) := by
        simp [joinRightExterior, joinRightCircle, toShape]
      exact iff_of_true hP (Or.inl .refl)
    by_cases hc1 : (c : ℕ) = 1
    · have hc : c = σ.toShape.right := Fin.ext hc1
      subst c
      have hP : joinRightExterior τ σ a (.inr (joinRightCircle τ σ σ.toShape.right)) := by
        simp [joinRightExterior, joinRightCircle, toShape]
      exact iff_of_true hP (Or.inr .refl)
    · simp [joinRightCircle, hc0, hc1, joinRightExterior, unJoinRightCircle,
        show τ.interior + 3 ≤ (c : ℕ) + (τ.interior + 1) by omega]
      rfl

private theorem joinRightExterior_step (τ σ : FramedShape) (a : Fin σ.toShape.squares)
    (x y : (join τ σ).toShape.Vertex)
    (hxy : (join τ σ).toShape.AvoidStep (.inl ((joinRightEmbedding τ σ).square a)) x y) :
    joinRightExterior τ σ a x ↔ joinRightExterior τ σ a y := by
  rcases hxy with ⟨hx, hy, hadj⟩
  have hinc (s : Fin (join τ σ).toShape.squares) (c : Fin (join τ σ).toShape.circles)
      (hs : s ≠ (joinRightEmbedding τ σ).square a)
      (he : (join τ σ).toShape.index s c ≠ 0) :
      joinRightExterior τ σ a (.inl s) ↔ joinRightExterior τ σ a (.inr c) := by
    change (join τ σ).edge s c ≠ 0 at he
    by_cases hsσ : τ.squares ≤ (s : ℕ)
    · have hsτ : ¬((s : ℕ) < τ.squares) := by omega
      have hsOld : unJoinRightSquare τ σ s hsσ ≠ a := by
        intro h
        have hv := congrArg Fin.val h
        change (s : ℕ) - τ.squares = (a : ℕ) at hv
        apply hs
        apply Fin.ext
        change (s : ℕ) = (a : ℕ) + τ.squares
        omega
      have hsb : (s : ℕ) - τ.squares < σ.squares := (unJoinRightSquare τ σ s hsσ).isLt
      have hold (b : Fin σ.toShape.circles) (hb : σ.toShape.index (unJoinRightSquare τ σ s hsσ) b ≠ 0) :
          σ.toShape.ExteriorVertex a (.inl (unJoinRightSquare τ σ s hsσ)) ↔
            σ.toShape.ExteriorVertex a (.inr b) := by
        apply BipartiteShape.ExteriorVertex.step_iff
        refine ⟨?_, ?_, hb⟩
        · intro h; exact hsOld (Sum.inl.inj h)
        · intro h; cases h
      by_cases hc2 : (c : ℕ) = 2
      · have hi : σ.toShape.index (unJoinRightSquare τ σ s hsσ) σ.toShape.left ≠ 0 := by
          simpa [join, hsτ, hc2, value, hsb, unJoinRightSquare, toShape] using he
        have ho := (hold _ hi).mpr (Or.inl Relation.ReflTransGen.refl)
        simpa [joinRightExterior, hsσ, hc2] using (iff_of_true ho trivial)
      by_cases hc1 : (c : ℕ) = 1
      · have hi : σ.toShape.index (unJoinRightSquare τ σ s hsσ) σ.toShape.right ≠ 0 := by
          simpa [join, hsτ, hc2, hc1, value, hsb, unJoinRightSquare, toShape] using he
        have ho := (hold _ hi).mpr (Or.inr Relation.ReflTransGen.refl)
        simpa [joinRightExterior, hsσ, hc1] using (iff_of_true ho trivial)
      by_cases hci : τ.interior + 3 ≤ (c : ℕ)
      · have hi : σ.toShape.index (unJoinRightSquare τ σ s hsσ) (unJoinRightCircle τ σ c hci) ≠ 0 := by
          have hcb : (c : ℕ) - (τ.interior + 1) < σ.interior + 2 := (unJoinRightCircle τ σ c hci).isLt
          simpa [join, hsτ, hc2, hc1, hci, value, hsb, hcb, unJoinRightSquare, unJoinRightCircle, toShape] using he
        simpa only [joinRightExterior, dite_eq_left hsσ, dite_eq_left hci] using hold _ hi
      · simp [join, hsτ, hc2, hc1, hci] at he
    · have hsτ : (s : ℕ) < τ.squares := by omega
      have hci : ¬τ.interior + 3 ≤ (c : ℕ) := by
        intro hcτ
        simp [join, hsτ, show (c : ℕ) ≠ 0 by omega, show (c : ℕ) ≠ 2 by omega,
          show ¬((c : ℕ) < τ.interior + 3) by omega] at he
      simp [joinRightExterior, hsσ, hci]
  cases x with
  | inl s =>
    cases y with
    | inl b => exact False.elim hadj
    | inr c => exact hinc s c (by intro h; exact hx (congrArg Sum.inl h)) hadj
  | inr c =>
    cases y with
    | inr d => exact False.elim hadj
    | inl s => exact (hinc s c (by intro h; exact hy (congrArg Sum.inl h)) hadj).symm

/-- The matching exterior-preservation theorem for the right piece. -/
theorem joinRight_exteriorVertex_iff (τ σ : FramedShape) (hτ : τ.toShape.BoundaryConnected)
    (a : Fin σ.toShape.squares) (x : σ.toShape.Vertex) :
    (join τ σ).toShape.ExteriorVertex ((joinRightEmbedding τ σ).square a)
      ((joinRightEmbedding τ σ).vertexEmbedding x) ↔ σ.toShape.ExteriorVertex a x := by
  constructor
  · rintro (hl | hr)
    · apply (joinRightExterior_image τ σ a x).mp
      exact (hl.partition (joinRightExterior τ σ a) (joinRightExterior_step τ σ a)).mp
        (by simp [joinRightExterior, toShape])
    · apply (joinRightExterior_image τ σ a x).mp
      exact (hr.partition (joinRightExterior τ σ a) (joinRightExterior_step τ σ a)).mp
        (by simp [joinRightExterior, toShape])
  · exact (joinRightEmbedding τ σ).exteriorVertex_map a (joinRight_left_exterior τ σ hτ a)
      (Or.inr .refl)

end FramedShape

namespace Cactus

open Quantitative

/-- Paper: Quantitative-sharpening note §6: actual graph grammar. -/
theorem encode_rootedBoundary (t : DerivationTree) : (encode t).RootedBoundary := by
  cases t with
  | node l ts =>
    rw [encode]
    exact FramedShape.stem_rootedBoundary l (FramedShape.terminal_rootedBoundary _)

theorem encode_boundaryConnected (t : DerivationTree) : (encode t).toShape.BoundaryConnected :=
  FramedShape.boundaryConnected_of_rooted (encode_rootedBoundary t)
    (by rw [encode_squares]; exact t.cost_pos)

end Cactus

end EllipsoidFitting.Graph
