import roadmap.critical_confined_block_reversal

/-!
# Rotating a first-level survivor by whole copies

At the first collision level each copy has one source block and one tail block. Its recovered
sector is equivalent to a flip-free statement about the two trace blocks of the copy: the glue,
a shared vertex other than the glue pair, and the absence of a class-identity reversal
(`recoveredPatternSector_iff_trace`). This form is transported along any reindexing of the trace
blocks without change, which is what rotating a survivor by whole copies requires.

The file has these parts:

- `Pairs`: the trace-level nonfresh and reversal predicates of two blocks;
- `Sector`: the equivalence with the recovered sector, for either orientation of a copy;
- `Rotation`: a minimum-deficit survivor has no reversed copy (`minimum_no_copy_backtracks`),
  so rotating it by whole copies with every copy uncentered gives again a minimum-deficit
  survivor (`rotatedInput_survives`). Every rotation is therefore saturated
  (`rotated_minimum_saturated`) and consists of openers and closers
  (`rotated_copy_orientation`).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof

/-! ## Pairs -/

section Pairs
variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- Two trace blocks share a row, or a circle pair other than the right-left glue pair. -/
def PairNonfresh (p : TraceOverlapPattern τ) (L H : Fin k) : Prop :=
  (∃ a : Fin (τ L).squares, ∃ b : Fin (τ H).squares, p.square.r ⟨L, a⟩ ⟨H, b⟩) ∨
    (∃ a : Fin (τ L).circles, ∃ b : Fin (τ H).circles, p.circle.r ⟨L, a⟩ ⟨H, b⟩ ∧
      (a ≠ (τ L).right ∨ b ≠ (τ H).left))

/-- The class identity is an isomorphism from the transpose of block `L` onto block `H`. -/
def PairBacktracks (p : TraceOverlapPattern τ) (L H : Fin k) : Prop :=
  ∃ E : BipartiteShape.Iso (τ L).transpose (τ H),
    (∀ a, p.square.r ⟨L, a⟩ ⟨H, E.square a⟩) ∧ ∀ x, p.circle.r ⟨L, x⟩ ⟨H, E.circle x⟩

/-- Both predicates read a reindexed pattern at the reindexed blocks. -/
theorem pairNonfresh_reindex (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) (L H : Fin k) :
    PairNonfresh (p.reindex e he) L H ↔ PairNonfresh p (e L) (e H) := Iff.rfl

theorem pairBacktracks_reindex (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) (L H : Fin k) :
    PairBacktracks (p.reindex e he) L H ↔ PairBacktracks p (e L) (e H) := Iff.rfl

end Pairs

/-! ## Sector -/

section Sector
open CorePhysical ActualMixedCollision HorizontalJoin HorizontalChainLabelsExact HorizontalChainGeometry

variable {c : ℕ} (ts : Fin (c*(0+2)) → DerivationTree) (σ : FramedShape)
  (τ : Fin (0+1) → FramedShape) (i : Fin c) (p : TraceOverlapPattern (Shapes ts))

/-- Native occurrences read at their trace positions through factor isomorphisms. -/
noncomputable def nativeSquare (b : Bool)
    (R : ∀ j, BipartiteShape.Iso (orientedShapes (headOriginalShapes σ τ) b j)
      (blockShapes ts i j))
    (u : SquareOccurrence (headOriginalShapes σ τ)) : SquareOccurrence (Shapes ts) :=
  ⟨finProdFinEquiv (i, (orientedSquareEquiv (headOriginalShapes σ τ) b u).1),
    (R _).square (orientedSquareEquiv (headOriginalShapes σ τ) b u).2⟩

noncomputable def nativeCircle (b : Bool)
    (R : ∀ j, BipartiteShape.Iso (orientedShapes (headOriginalShapes σ τ) b j)
      (blockShapes ts i j))
    (u : CircleOccurrence (headOriginalShapes σ τ)) : CircleOccurrence (Shapes ts) :=
  ⟨finProdFinEquiv (i, (orientedCircleEquiv (headOriginalShapes σ τ) b u).1),
    (R _).circle (orientedCircleEquiv (headOriginalShapes σ τ) b u).2⟩

private theorem fin_one_eq (j : Fin (0+1)) : j = 0 := Fin.ext (by have := j.isLt; omega)

/-- With a single tail, the kernel of a native copy relation is just the glue. -/
theorem native_kernel (b : Bool)
    (R : ∀ j, BipartiteShape.Iso (orientedShapes (headOriginalShapes σ τ) b j)
      (blockShapes ts i j))
    (hglue : p.circle.r ⟨finProdFinEquiv (i, 0), (Shapes ts (finProdFinEquiv (i, 0))).right⟩
      ⟨finProdFinEquiv (i, 1), (Shapes ts (finProdFinEquiv (i, 1))).left⟩) :
    headRelationKernel σ τ
      (fun u v => p.square.r (nativeSquare ts σ τ i b R u) (nativeSquare ts σ τ i b R v))
      (fun u v => p.circle.r (nativeCircle ts σ τ i b R u) (nativeCircle ts σ τ i b R v)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, x⟩ ⟨j', y⟩
    obtain rfl := fin_one_eq j
    obtain rfl := fin_one_eq j'
    have hpl : squarePlacement 0 τ ⟨0, x⟩ = squarePlacement 0 τ ⟨0, y⟩ ↔ x = y := by
      constructor
      · intro h
        have := horizontalChainSquarePlacement_injective τ h
        exact eq_of_heq (Sigma.mk.inj this).2
      · rintro rfl; rfl
    rw [hpl]
    constructor
    · intro h
      cases b
      · have h' : p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square x⟩
            ⟨finProdFinEquiv (i, 1), (R 1).square y⟩ := h
        exact (R 1).square.injective (p.square_injective _ _ _ h')
      · have h' : p.square.r ⟨finProdFinEquiv (i, 0), (R 0).square x⟩
            ⟨finProdFinEquiv (i, 0), (R 0).square y⟩ := h
        exact (R 0).square.injective (p.square_injective _ _ _ h')
    · rintro rfl; exact p.square.refl _
  · rintro ⟨j, x⟩ ⟨j', y⟩
    obtain rfl := fin_one_eq j
    obtain rfl := fin_one_eq j'
    have hpl : circlePlacement 0 τ ⟨0, x⟩ = circlePlacement 0 τ ⟨0, y⟩ ↔ x = y := by
      constructor
      · intro h
        exact (actualEmbedding (0+1) τ 0).circle.injective h
      · rintro rfl; rfl
    rw [hpl]
    constructor
    · intro h
      cases b
      · have h' : p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle x⟩
            ⟨finProdFinEquiv (i, 1), (R 1).circle y⟩ := h
        exact (R 1).circle.injective (p.circle_injective _ _ _ h')
      · have h' : p.circle.r ⟨finProdFinEquiv (i, 0), (R 0).circle x⟩
            ⟨finProdFinEquiv (i, 0), (R 0).circle y⟩ := h
        exact (R 0).circle.injective (p.circle_injective _ _ _ h')
    · rintro rfl; exact p.circle.refl _
  · cases b
    · change p.circle.r ⟨finProdFinEquiv (i, 0), (R 0).circle σ.toShape.right⟩
        ⟨finProdFinEquiv (i, 1), (R 1).circle (τ 0).toShape.left⟩
      have h0 : (R 0).circle σ.toShape.right = (Shapes ts (finProdFinEquiv (i, 0))).right :=
        (R 0).right
      have h1 : (R 1).circle (τ 0).toShape.left = (Shapes ts (finProdFinEquiv (i, 1))).left :=
        (R 1).left
      rw [h0, h1]; exact hglue
    · change p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle σ.toShape.right⟩
        ⟨finProdFinEquiv (i, 0), (R 0).circle (τ 0).toShape.left⟩
      have h0 : (R 1).circle σ.toShape.right = (Shapes ts (finProdFinEquiv (i, 1))).left :=
        (R 1).left
      have h1 : (R 0).circle (τ 0).toShape.left = (Shapes ts (finProdFinEquiv (i, 0))).right :=
        (R 0).right
      rw [h0, h1]; exact p.circle.symm hglue

private def isoT {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) :
    BipartiteShape.Iso τ.transpose σ.transpose :=
  ⟨e.square, e.circle, e.right, e.left, e.edge⟩

/-- A native shared vertex is a trace-level shared vertex of the copy's two blocks. -/
theorem native_nonfresh_iff (b : Bool)
    (R : ∀ j, BipartiteShape.Iso (orientedShapes (headOriginalShapes σ τ) b j)
      (blockShapes ts i j)) :
    headRelationNonfresh σ τ
      (fun u v => p.square.r (nativeSquare ts σ τ i b R u) (nativeSquare ts σ τ i b R v))
      (fun u v => p.circle.r (nativeCircle ts σ τ i b R u) (nativeCircle ts σ τ i b R v)) ↔
    PairNonfresh p (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) := by
  cases b
  · constructor
    · rintro (⟨j, a, x, h⟩ | ⟨j, a, x, h, hne⟩)
      · obtain rfl := fin_one_eq j
        exact Or.inl ⟨(R 0).square a, (R 1).square x, h⟩
      · obtain rfl := fin_one_eq j
        refine Or.inr ⟨(R 0).circle a, (R 1).circle x, h, ?_⟩
        rcases hne with hne | hne | hne
        · left; intro h'; apply hne; apply (R 0).circle.injective; rw [h']; exact (R 0).right.symm
        · exact (hne rfl).elim
        · right; intro h'; apply hne; apply (R 1).circle.injective; rw [h']; exact (R 1).left.symm
    · rintro (⟨a, x, h⟩ | ⟨a, x, h, hne⟩)
      · refine Or.inl ⟨0, (R 0).square.symm a, (R 1).square.symm x, ?_⟩
        change p.square.r ⟨_, (R 0).square ((R 0).square.symm a)⟩
          ⟨_, (R 1).square ((R 1).square.symm x)⟩
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · refine Or.inr ⟨0, (R 0).circle.symm a, (R 1).circle.symm x, ?_, ?_⟩
        · change p.circle.r ⟨_, (R 0).circle ((R 0).circle.symm a)⟩
            ⟨_, (R 1).circle ((R 1).circle.symm x)⟩
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rcases hne with hne | hne
          · left; intro h'; apply hne
            have := congrArg (R 0).circle h'
            rw [Equiv.apply_symm_apply] at this; rw [this]; exact (R 0).right
          · right; right; intro h'; apply hne
            have := congrArg (R 1).circle h'
            rw [Equiv.apply_symm_apply] at this; rw [this]; exact (R 1).left
  · constructor
    · rintro (⟨j, a, x, h⟩ | ⟨j, a, x, h, hne⟩)
      · obtain rfl := fin_one_eq j
        exact Or.inl ⟨(R 0).square x, (R 1).square a, p.square.symm h⟩
      · obtain rfl := fin_one_eq j
        refine Or.inr ⟨(R 0).circle x, (R 1).circle a, p.circle.symm h, ?_⟩
        rcases hne with hne | hne | hne
        · right; intro h'; apply hne; apply (R 1).circle.injective; rw [h']; exact (R 1).left.symm
        · exact (hne rfl).elim
        · left; intro h'; apply hne; apply (R 0).circle.injective; rw [h']; exact (R 0).right.symm
    · rintro (⟨a, x, h⟩ | ⟨a, x, h, hne⟩)
      · refine Or.inl ⟨0, (R 1).square.symm x, (R 0).square.symm a, ?_⟩
        change p.square.r ⟨_, (R 1).square ((R 1).square.symm x)⟩
          ⟨_, (R 0).square ((R 0).square.symm a)⟩
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact p.square.symm h
      · refine Or.inr ⟨0, (R 1).circle.symm x, (R 0).circle.symm a, ?_, ?_⟩
        · change p.circle.r ⟨_, (R 1).circle ((R 1).circle.symm x)⟩
            ⟨_, (R 0).circle ((R 0).circle.symm a)⟩
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact p.circle.symm h
        · rcases hne with hne | hne
          · right; right; intro h'; apply hne
            have := congrArg (R 0).circle h'
            rw [Equiv.apply_symm_apply] at this; rw [this]; exact (R 0).right
          · left; intro h'; apply hne
            have := congrArg (R 1).circle h'
            rw [Equiv.apply_symm_apply] at this; rw [this]; exact (R 1).left

/-- A native backtracking is a class-identity reversal of the copy's two trace blocks. -/
theorem native_backtracks_iff (b : Bool)
    (R : ∀ j, BipartiteShape.Iso (orientedShapes (headOriginalShapes σ τ) b j)
      (blockShapes ts i j)) :
    headRelationBacktracks σ τ
      (fun u v => p.square.r (nativeSquare ts σ τ i b R u) (nativeSquare ts σ τ i b R v))
      (fun u v => p.circle.r (nativeCircle ts σ τ i b R u) (nativeCircle ts σ τ i b R v)) ↔
    PairBacktracks p (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) := by
  cases b
  · constructor
    · rintro ⟨e', hs, hc⟩
      refine ⟨(isoT (R 0)).symm.trans (e'.trans (R 1)), fun a => ?_, fun x => ?_⟩
      · have h := hs ((R 0).square.symm a)
        change p.square.r ⟨_, (R 0).square ((R 0).square.symm a)⟩ _ at h
        rwa [Equiv.apply_symm_apply] at h
      · have h := hc ((R 0).circle.symm x)
        change p.circle.r ⟨_, (R 0).circle ((R 0).circle.symm x)⟩ _ at h
        rwa [Equiv.apply_symm_apply] at h
    · rintro ⟨E, hs, hc⟩
      refine ⟨(isoT (R 0)).trans (E.trans (R 1).symm), fun a => ?_, fun x => ?_⟩
      · have h := hs ((R 0).square a)
        change p.square.r ⟨finProdFinEquiv (i, 0), (R 0).square a⟩
          ⟨finProdFinEquiv (i, 1), (R 1).square ((R 1).square.symm (E.square ((R 0).square a)))⟩
        rwa [Equiv.apply_symm_apply]
      · have h := hc ((R 0).circle x)
        change p.circle.r ⟨finProdFinEquiv (i, 0), (R 0).circle x⟩
          ⟨finProdFinEquiv (i, 1), (R 1).circle ((R 1).circle.symm (E.circle ((R 0).circle x)))⟩
        rwa [Equiv.apply_symm_apply]
  · constructor
    · rintro ⟨e', hs, hc⟩
      refine ⟨(isoT (R 0)).symm.trans (e'.symm.trans (R 1)), fun a => ?_, fun x => ?_⟩
      · have h := hs (e'.square.symm ((R 0).square.symm a))
        change p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square (e'.square.symm ((R 0).square.symm a))⟩
          ⟨finProdFinEquiv (i, 0), (R 0).square (e'.square (e'.square.symm ((R 0).square.symm a)))⟩ at h
        have h1 := (congrArg (fun y => p.square.r
          ⟨finProdFinEquiv (i, 1), (R 1).square (e'.square.symm ((R 0).square.symm a))⟩
          ⟨finProdFinEquiv (i, 0), (R 0).square y⟩) (e'.square.apply_symm_apply _)).mp h
        have h2 := (congrArg (fun y => p.square.r
          ⟨finProdFinEquiv (i, 1), (R 1).square (e'.square.symm ((R 0).square.symm a))⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).square.apply_symm_apply a)).mp h1
        exact p.square.symm h2
      · have h := hc (e'.circle.symm ((R 0).circle.symm x))
        change p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle (e'.circle.symm ((R 0).circle.symm x))⟩
          ⟨finProdFinEquiv (i, 0), (R 0).circle (e'.circle (e'.circle.symm ((R 0).circle.symm x)))⟩ at h
        have h1 := (congrArg (fun y => p.circle.r
          ⟨finProdFinEquiv (i, 1), (R 1).circle (e'.circle.symm ((R 0).circle.symm x))⟩
          ⟨finProdFinEquiv (i, 0), (R 0).circle y⟩) (e'.circle.apply_symm_apply _)).mp h
        have h2 := (congrArg (fun y => p.circle.r
          ⟨finProdFinEquiv (i, 1), (R 1).circle (e'.circle.symm ((R 0).circle.symm x))⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).circle.apply_symm_apply x)).mp h1
        exact p.circle.symm h2
    · rintro ⟨E, hs, hc⟩
      refine ⟨(R 1).trans (E.symm.trans (isoT (R 0)).symm), fun a => ?_, fun x => ?_⟩
      · have h := p.square.symm (hs (E.square.symm ((R 1).square a)))
        change p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square a⟩
          ⟨finProdFinEquiv (i, 0), (R 0).square ((R 0).square.symm
            (E.square.symm ((R 1).square a)))⟩
        exact (congrArg (fun y => p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square a⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).square.apply_symm_apply _)).mpr
          ((congrArg (fun y => p.square.r ⟨finProdFinEquiv (i, 1), y⟩
            ⟨finProdFinEquiv (i, 0), E.square.symm ((R 1).square a)⟩)
            (E.square.apply_symm_apply ((R 1).square a))).mp h)
      · have h := p.circle.symm (hc (E.circle.symm ((R 1).circle x)))
        change p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle x⟩
          ⟨finProdFinEquiv (i, 0), (R 0).circle ((R 0).circle.symm
            (E.circle.symm ((R 1).circle x)))⟩
        exact (congrArg (fun y => p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle x⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).circle.apply_symm_apply _)).mpr
          ((congrArg (fun y => p.circle.r ⟨finProdFinEquiv (i, 1), y⟩
            ⟨finProdFinEquiv (i, 0), E.circle.symm ((R 1).circle x)⟩)
            (E.circle.apply_symm_apply ((R 1).circle x))).mp h)

theorem copy_lo_next {c : ℕ} (i : Fin c) :
    nextIndex (finProdFinEquiv (i, (0 : Fin (0+2)))) = finProdFinEquiv (i, 1) := by
  apply Fin.ext
  change (0 + (0+2) * i.val + 1) % (c*(0+2)) = 1 + (0+2) * i.val
  have := i.isLt
  rw [Nat.mod_eq_of_lt (by nlinarith)]
  omega

theorem copy_glue {c : ℕ} {ts : Fin (c*(0+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin c) :
    p.circle.r ⟨finProdFinEquiv (i, 0), (Shapes ts (finProdFinEquiv (i, 0))).right⟩
      ⟨finProdFinEquiv (i, 1), (Shapes ts (finProdFinEquiv (i, 1))).left⟩ := by
  have h0 := p.trace_boundary (finProdFinEquiv (i, 0))
  rwa [copy_lo_next] at h0

/-- At the first collision level the recovered sector is a flip-free statement about the two
trace blocks of each copy. -/
theorem recoveredPatternSector_iff_trace {c : ℕ} (ts : Fin (c*(0+2)) → DerivationTree)
    (centered flip : Fin c → Bool) (p : TraceOverlapPattern (Shapes ts)) :
    ActualMixedCollision.recoveredPatternSector ts centered flip p ↔
      ∀ i, if centered i then
        PairBacktracks p (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1))
      else PairNonfresh p (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) ∧
        ¬PairBacktracks p (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) := by
  unfold ActualMixedCollision.recoveredPatternSector ActualMixedCollision.patternSector
  refine forall_congr' (fun i => ?_)
  change headRelationSector _ _ (centered i)
    (fun u v => p.square.r (nativeSquare ts _ _ i (flip i) (recoveredFactorIso ts flip i) u)
      (nativeSquare ts _ _ i (flip i) (recoveredFactorIso ts flip i) v))
    (fun u v => p.circle.r (nativeCircle ts _ _ i (flip i) (recoveredFactorIso ts flip i) u)
      (nativeCircle ts _ _ i (flip i) (recoveredFactorIso ts flip i) v)) ↔ _
  unfold headRelationSector
  rw [native_backtracks_iff, native_nonfresh_iff]
  have hk := native_kernel ts _ _ i p (flip i) (recoveredFactorIso ts flip i) (copy_glue p i)
  simp only [hk, true_and]

end Sector

/-! ## Rotation -/

section Rotation
open CorePhysical ActualMixedCollision

/-- Translating the trace by whole copies moves block `j` of copy `i` to block `j` of copy
`i + s`. -/
theorem copy_shift {c : ℕ} (s i : Fin c) (j : Fin (0+2)) :
    finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) (finProdFinEquiv (i, j)) =
      finProdFinEquiv (i + s, j) := by
  apply Fin.ext
  have hc : 0 < c := i.pos
  change ((finProdFinEquiv (i, j)).val + (finProdFinEquiv (s, (0 : Fin (0+2)))).val) %
      (c*(0+2)) = j.val + (0+2) * (i + s).val
  rw [Fin.val_add]
  change (j.val + (0+2) * i.val + (0 + (0+2) * s.val)) % (c*(0+2)) =
    j.val + (0+2) * ((i.val + s.val) % c)
  have hj := j.isLt
  have hmod := Nat.mod_add_div (i.val + s.val) c
  have hlt := Nat.mod_lt (i.val + s.val) hc
  have hmul : c * (0+2) * ((i.val + s.val) / c) = 2 * (c * ((i.val + s.val) / c)) := by ring
  have hsplit : j.val + (0+2) * i.val + (0 + (0+2) * s.val) =
      (j.val + (0+2) * ((i.val + s.val) % c)) + c * (0+2) * ((i.val + s.val) / c) := by
    omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- No copy of a minimum-deficit survivor is a class-identity reversal: its source block has a
coordinate leaving the copy, which together with its reversed image would make three active
blocks. -/
theorem minimum_no_copy_backtracks {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (j : Fin (2*q)) :
    ¬PairBacktracks X.pattern (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)) := by
  rintro ⟨E, hs, hc⟩
  obtain ⟨b, c', t, a, e, hpos, hpos', hsq, hci, ht1, ht2⟩ :=
    survivor_block_exports hd C X hterm j 0 1 (by decide)
  have hsat := first_minimum_saturated hd C X hterm hz
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hk : 0 < 2*q*(0+2) := lt_of_le_of_lt (Nat.zero_le _) (finProdFinEquiv (j, (0 : Fin (0+2)))).isLt
  have hne : finProdFinEquiv (j, (0 : Fin (0+2))) ≠ finProdFinEquiv (j, 1) := by
    intro h
    have := congrArg Fin.val h
    change 0 + (0+2) * j.val = 1 + (0+2) * j.val at this
    omega
  have hhi : 0 < (Shapes X.trees (finProdFinEquiv (j, 1))).index (E.square b) (E.circle c') := by
    exact lt_of_lt_of_eq hpos (E.edge b c').symm
  exact saturated_coordinate_not_three' X.trees X.pattern hp hk hsat
    (Quotient.mk X.pattern.square ⟨finProdFinEquiv (j, 0), b⟩)
    (Quotient.mk X.pattern.circle ⟨finProdFinEquiv (j, 0), c'⟩)
    hne (Ne.symm ht1) (Ne.symm ht2) ⟨b, c', hpos, rfl, rfl⟩
    ⟨E.square b, E.circle c', hhi, (Quotient.sound (hs b)).symm, (Quotient.sound (hc c')).symm⟩
    ⟨a, e, hpos', hsq, hci⟩

/-- Every copy of a minimum-deficit survivor shares a non-glue vertex and is not reversed. -/
theorem minimum_copy_sector {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (j : Fin (2*q)) :
    PairNonfresh X.pattern (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)) ∧
      ¬PairBacktracks X.pattern (finProdFinEquiv (j, 0)) (finProdFinEquiv (j, 1)) := by
  have hnb := minimum_no_copy_backtracks hd C X hterm hz j
  have hterm' := hterm
  dsimp only [signedCollisionTerm] at hterm'
  split_ifs at hterm' with hsector
  case neg => exact (hterm' rfl).elim
  have h := ((recoveredPatternSector_iff_trace X.trees C (alternatingFlip q) X.pattern).mp
    hsector.1) j
  cases hC : C j
  · simp only [hC, Bool.false_eq_true, ite_false] at h
    exact h
  · simp only [hC, ite_true] at h
    exact (hnb h).elim

/-- The survivor rotated by `s` copies, with a chosen witness of the rotated pattern. -/
noncomputable def rotatedInput {q : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f (2*q*(0+2))) (s : Fin (2*q))
    (W : OverlapWickWitness (X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2)))))) :
    SupportedOriginalWickInput f (2*q*(0+2)) :=
  ⟨fun i => X.1 (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) i),
    X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2)))), W⟩

/-- Rotating a minimum-deficit survivor by whole copies, with every copy uncentered, gives a
minimum-deficit survivor. -/
theorem rotatedInput_survives {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (s : Fin (2*q))
    (W0 : OverlapWickWitness (X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2)))))) :
    signedCollisionTerm d m (fun _ => false) (rotatedInput X s W0) ≠ 0 ∧
      dimensionDeficit (rotatedInput X s W0).trees (rotatedInput X s W0).pattern = (q : ℤ) := by
  have hdef : dimensionDeficit (rotatedInput X s W0).trees (rotatedInput X s W0).pattern =
      dimensionDeficit X.trees X.pattern :=
    dimensionDeficit_reindex X.trees X.pattern (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))))
      (finCycle_nextIndex _)
  refine ⟨?_, hdef.trans hz⟩
  have hterm' := hterm
  dsimp only [signedCollisionTerm] at hterm'
  split_ifs at hterm' with hsector
  case neg => exact (hterm' rfl).elim
  have hsec' : ActualMixedCollision.recoveredPatternSector (rotatedInput X s W0).trees
      (fun _ => false) (alternatingFlip q) (rotatedInput X s W0).pattern := by
    apply (recoveredPatternSector_iff_trace _ _ _ _).mpr
    intro i
    simp only [Bool.false_eq_true, ite_false]
    change PairNonfresh X.pattern
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) (finProdFinEquiv (i, 0)))
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) (finProdFinEquiv (i, 1))) ∧
      ¬PairBacktracks X.pattern
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) (finProdFinEquiv (i, 0)))
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) (finProdFinEquiv (i, 1)))
    rw [copy_shift, copy_shift]
    exact minimum_copy_sector hd C X hterm hz (i + s)
  have hdisj : Disjoint (uniformBlockMarks (fun _ : Fin (2*q) =>
      if (false = true) then ({none} : Finset (Option (Fin 0))) else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup
        (alternatingFlip q i))) (rotatedInput X s W0).witness) := by
    have hempty : uniformBlockMarks (fun _ : Fin (2*q) =>
        if (false = true) then ({none} : Finset (Option (Fin 0))) else ∅) = ∅ := by
      ext z
      simp [uniformBlockMarks]
    rw [hempty]
    exact Finset.disjoint_empty_left _
  have hprod : (∏ i, f ((rotatedInput X s W0).trees i)) = ∏ i, f (X.trees i) :=
    Equiv.prod_comp (finCycle (finProdFinEquiv (s, (0 : Fin (0+2))))) (fun i => f (X.trees i))
  have hlab : actualWickLabelFactor (rotatedInput X s W0).trees d m (rotatedInput X s W0).pattern =
      actualWickLabelFactor X.trees d m X.pattern := by
    unfold actualWickLabelFactor
    have hsum := Equiv.sum_comp (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))))
      (fun i => (X.trees i).cost)
    change (m.descFactorial (Nat.card (Quotient (X.pattern.reindex
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2))))) (finCycle_nextIndex _)).square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient (X.pattern.reindex
        (finCycle (finProdFinEquiv (s, (0 : Fin (0+2))))) (finCycle_nextIndex _)).circle)) : ℝ) *
      (d : ℝ)⁻¹ ^ (2 * ∑ i, (X.trees (finCycle (finProdFinEquiv (s, (0 : Fin (0+2)))) i)).cost) = _
    rw [TraceOverlapPattern.reindex_square_card, TraceOverlapPattern.reindex_circle_card, hsum]
  unfold signedCollisionTerm
  simp only [hsec', hdisj, and_self, ite_true, hprod, hlab]
  exact hterm'

/-- Some rotated input exists: the rotated pattern has a nonzero moment, hence a witness. -/
theorem exists_rotatedInput {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (s : Fin (2*q)) :
    ∃ W0, signedCollisionTerm d m (fun _ => false) (rotatedInput X s W0) ≠ 0 ∧
      dimensionDeficit (rotatedInput X s W0).trees (rotatedInput X s W0).pattern = (q : ℤ) := by
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hp' : overlapMoment d (X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2))))) ≠ 0 := by
    unfold TraceOverlapPattern.rotate
    rw [overlapMoment_reindex]; exact hp
  obtain ⟨W0⟩ := nonempty_overlapWickWitness_of_moment_ne_zero d _ hp'
  exact ⟨W0, rotatedInput_survives hd C X hterm hz s W0⟩

/-- Every rotation of a minimum-deficit survivor by whole copies is saturated. -/
theorem rotated_minimum_saturated {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (s : Fin (2*q)) :
    2*q*(0+2) + middleStepCount (X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2))))) =
      weightedMiddleTotal (X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2))))) + 2 := by
  obtain ⟨W0, h1, h2⟩ := exists_rotatedInput hd C X hterm hz s
  exact first_minimum_saturated hd _ (rotatedInput X s W0) h1 h2

/-- In every rotation by whole copies, each copy is again an opener or a closer. -/
theorem rotated_copy_orientation {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (s i : Fin (2*q)) :
    let p := X.pattern.rotate (finProdFinEquiv (s, (0 : Fin (0+2))))
    (FirstBlockStep p (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
        MiddleBlockStep p (finProdFinEquiv (i, (1 : Fin (0+2))))) ∨
      (MiddleBlockStep p (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
        LastBlockStep p (finProdFinEquiv (i, (1 : Fin (0+2))))) := by
  obtain ⟨W0, h1, h2⟩ := exists_rotatedInput hd C X hterm hz s
  exact first_minimum_copy_orientation hd _ (rotatedInput X s W0) h1 h2 i

end Rotation

end EllipsoidFitting.Roadmap.ShortCollision
