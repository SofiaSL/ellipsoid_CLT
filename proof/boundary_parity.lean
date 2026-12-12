import proof.lift.pattern_admissible
import proof.lift.pattern_wrap
import Mathlib.Data.ZMod.Basic

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
namespace GeometricWord

/-- Every square has even total Hermite degree. -/
def EvenRows (σ : BipartiteShape) : Prop :=
  ∀ s, ∑ c, (σ.index s c : ZMod 2) = 0

/-- The only odd columns are the two specified boundary circles. -/
def BoundaryColumns (σ : BipartiteShape) (L R : Fin σ.circles) : Prop :=
  ∀ c, (∑ s, (σ.index s c : ZMod 2)) =
    (if c=L then 1 else 0)+(if c=R then 1 else 0)

/-- Conservation of parity forces the two odd boundary columns into one component. -/
theorem reach_right_of_boundaryParity (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right) : Reach σ σ.right := by
  by_contra hr
  let C : Finset (Fin σ.circles) := Finset.univ.filter (Reach σ)
  have hL : σ.left ∈ C := by simp [C,Reach.base]
  have hR : σ.right ∉ C := by simpa [C] using hr
  have hrows : ∀ s, (∑ c ∈ C, (σ.index s c : ZMod 2)) = 0 := by
    intro s
    by_cases hs : ∃ c ∈ C, σ.index s c ≠ 0
    · obtain ⟨c,hc,hsc⟩ := hs
      have hzero : ∀ c' ∉ C, σ.index s c' = 0 := by
        intro c' hc'
        by_contra hsc'
        apply hc'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Reach.step s (Finset.mem_filter.mp hc).2
            (Nat.pos_of_ne_zero hsc) (Nat.pos_of_ne_zero hsc')⟩
      calc
        _ = ∑ c, (σ.index s c : ZMod 2) := by
          apply Finset.sum_subset (Finset.subset_univ C)
          intro c _ hc
          simp [hzero c hc]
        _ = 0 := hrow s
    · apply Finset.sum_eq_zero
      intro c hc
      have : σ.index s c=0 := by
        by_contra hn
        exact hs ⟨c,hc,hn⟩
      simp [this]
  have htotal : (∑ c ∈ C, ∑ s, (σ.index s c : ZMod 2)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [hrows]
    simp
  have hone : (∑ c ∈ C, ∑ s, (σ.index s c : ZMod 2)) = 1 := by
    dsimp only [BoundaryColumns] at hcol
    simp_rw [hcol]
    rw [Finset.sum_add_distrib]
    simp [hL,hR]
  rw [hone] at htotal
  exact one_ne_zero htotal

theorem boundary_active_of_parity (σ : BipartiteShape)
    (hcol : BoundaryColumns σ σ.left σ.right) (hne : σ.left≠σ.right) :
    (∃ s, σ.index s σ.left ≠ 0) ∧ (∃ s, σ.index s σ.right ≠ 0) := by
  constructor
  · by_contra hn
    push Not at hn
    have h := hcol σ.left
    simp [hn,hne] at h
  · by_contra hn
    push Not at hn
    have h := hcol σ.right
    simp [hn,Ne.symm hne] at h

/-- Isolated vertices can be pruned after parity establishes boundary connectivity. -/
theorem admissible_prune_of_boundaryParity (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right)
    (hne : σ.left≠σ.right) : Admissible σ.prune := by
  obtain ⟨hL,hR⟩ := boundary_active_of_parity σ hcol hne
  exact BipartiteShape.admissible_prune σ hL hR (reach_right_of_boundaryParity σ hrow hcol)

theorem EvenRows.addSquare {σ : BipartiteShape} (h : EvenRows σ) : EvenRows σ.addSquare := by
  change ∀ s : Fin (σ.squares+1), (∑ c : Fin σ.circles,
    ((Fin.cases 0 (fun u => σ.index u c) s : ℕ) : ZMod 2))=0
  intro s
  refine Fin.cases ?_ (fun u => ?_) s
  · simp only [Fin.cases_zero,Nat.cast_zero,Finset.sum_const_zero]
  · exact h u

theorem BoundaryColumns.addSquare {σ : BipartiteShape} {L R : Fin σ.circles}
    (h : BoundaryColumns σ L R) : BoundaryColumns σ.addSquare L R := by
  change ∀ c : Fin σ.circles, (∑ s : Fin (σ.squares+1),
    ((Fin.cases 0 (fun u => σ.index u c) s : ℕ) : ZMod 2)) = _
  intro c
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Nat.cast_zero,zero_add]
  exact h c

theorem EvenRows.addCircle {σ : BipartiteShape} (h : EvenRows σ) : EvenRows σ.addCircle := by
  change ∀ s : Fin σ.squares, (∑ c : Fin (σ.circles+1),
    ((Fin.cases 0 (fun w => σ.index s w) c : ℕ) : ZMod 2))=0
  intro s
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cases_zero,Fin.cases_succ,Nat.cast_zero,zero_add] using h s

theorem BoundaryColumns.addCircle {σ : BipartiteShape} {L R : Fin σ.circles}
    (h : BoundaryColumns σ L R) : BoundaryColumns σ.addCircle L.succ R.succ := by
  change ∀ c : Fin (σ.circles+1), (∑ s : Fin σ.squares,
    ((Fin.cases 0 (fun w => σ.index s w) c : ℕ) : ZMod 2)) =
      (if c=L.succ then 1 else 0)+(if c=R.succ then 1 else 0)
  intro c
  refine Fin.cases ?_ (fun w => ?_) c
  · simp only [Fin.cases_zero,Nat.cast_zero,Finset.sum_const_zero,Ne.symm (Fin.succ_ne_zero L),Ne.symm (Fin.succ_ne_zero R),
      ite_false,add_zero]
  · simpa only [Fin.cases_succ,Fin.succ_inj] using h w

theorem EvenRows.withBoundary {σ : BipartiteShape} (h : EvenRows σ)
    (L R : Fin σ.circles) : EvenRows (σ.withBoundary L R) := h

theorem BoundaryColumns.withBoundary {σ : BipartiteShape} {L R : Fin σ.circles}
    (h : BoundaryColumns σ L R) (I J : Fin σ.circles) :
    BoundaryColumns (σ.withBoundary I J) L R := h

theorem EvenRows.prune {σ : BipartiteShape} (h : EvenRows σ) : EvenRows σ.prune := by
  intro u
  have hc : (∑ w, (σ.index (σ.keptSquares.orderEmbOfFin rfl u) w : ZMod 2)) =
      ∑ w ∈ Finset.univ.map (σ.keptCircles.orderEmbOfFin rfl).toEmbedding,
        (σ.index (σ.keptSquares.orderEmbOfFin rfl u) w : ZMod 2) := by
    refine (Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => ?_)).symm
    rw [Finset.map_orderEmbOfFin_univ] at hw
    simp only [((BipartiteShape.notMem_keptCircles_iff σ w).mp hw).1, Nat.cast_zero]
  rw [Finset.sum_map] at hc
  exact hc.symm.trans (h _)

theorem BoundaryColumns.prune {σ : BipartiteShape}
    (h : BoundaryColumns σ σ.left σ.right) :
    BoundaryColumns σ.prune σ.prune.left σ.prune.right := by
  intro c
  let ec := σ.keptCircles.orderEmbOfFin rfl
  have hs : (∑ u, (σ.index u (ec c) : ZMod 2)) =
      ∑ u ∈ Finset.univ.map (σ.keptSquares.orderEmbOfFin rfl).toEmbedding,
        (σ.index u (ec c) : ZMod 2) := by
    refine (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)).symm
    rw [Finset.map_orderEmbOfFin_univ] at hu
    simp only [(BipartiteShape.notMem_keptSquares_iff σ u).mp hu, Nat.cast_zero]
  rw [Finset.sum_map] at hs
  have heL : ec c=σ.left ↔ c=σ.prune.left := by
    rw [←BipartiteShape.orderEmbOfFin_keptCircles_prune_left σ]
    exact ec.injective.eq_iff
  have heR : ec c=σ.right ↔ c=σ.prune.right := by
    rw [←BipartiteShape.orderEmbOfFin_keptCircles_prune_right σ]
    exact ec.injective.eq_iff
  have hh := hs.symm.trans (h (ec c))
  change (∑ u : Fin σ.keptSquares.card,
    (σ.index (σ.keptSquares.orderEmbOfFin rfl u) (ec c) : ZMod 2)) = _
  simp only [heL,heR] at hh
  convert hh using 1

theorem EvenRows.of_iso {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ)
    (h : EvenRows σ) : EvenRows τ := by
  intro s
  calc
    _ = ∑ c, (σ.index (e.square s) (e.circle c) : ZMod 2) := by simp_rw [e.edge]
    _ = ∑ c, (σ.index (e.square s) c : ZMod 2) := e.circle.sum_comp (fun c => (σ.index (e.square s) c : ZMod 2))
    _ = 0 := h _

theorem BoundaryColumns.of_iso {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ)
    (h : BoundaryColumns σ σ.left σ.right) : BoundaryColumns τ τ.left τ.right := by
  intro c
  have heL : e.circle c=σ.left ↔ c=τ.left := by rw [←e.left]; exact e.circle.injective.eq_iff
  have heR : e.circle c=σ.right ↔ c=τ.right := by rw [←e.right]; exact e.circle.injective.eq_iff
  calc
    _ = ∑ u, (σ.index (e.square u) (e.circle c) : ZMod 2) := by simp_rw [e.edge]
    _ = ∑ u, (σ.index u (e.circle c) : ZMod 2) := e.square.sum_comp (fun u => (σ.index u (e.circle c) : ZMod 2))
    _ = _ := by simpa only [heL,heR] using h (e.circle c)

end GeometricWord
namespace PatternExpansion
open GeometricWord BipartiteShape

/-- Every valid Hermite lowering changes a coordinate degree by an even number. -/
theorem cast_linIndex_mod_two {n k : ℕ} (r : Fin n → ℕ) (D : Fin k → Fin n)
    (b : Fin k → Bool) (hv : LinValid k r D b) (w : Fin n) :
    (linIndex k r D b w : ZMod 2) = (r w : ZMod 2)+∑ i, if D i=w then 1 else 0 := by
  obtain ⟨low,_,h⟩ := exists_linIndex_add_two_mul_eq_of_valid k r D b hv w
  have hh := congrArg (fun z : ℕ => (z : ZMod 2)) h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_ofNat,show (2 : ZMod 2)=0 from rfl,zero_mul,add_zero,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh

/-- Four decorations preserve even square degrees and move column parity to the new boundary. -/
theorem boundaryParity_setRow_four (σ : BipartiteShape) (u : Fin σ.squares)
    (D : Fin 4 → Fin σ.circles) (b : Fin 4 → Bool)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ (D 2) (D 3))
    (hv : LinValid 4 (σ.index u) D b) :
    EvenRows (σ.setRow u (linIndex 4 (σ.index u) D b)) ∧
    BoundaryColumns (σ.setRow u (linIndex 4 (σ.index u) D b)) (D 0) (D 1) := by
  have hnew := cast_linIndex_mod_two (σ.index u) D b hv
  constructor
  · change ∀ s : Fin σ.squares, (∑ c : Fin σ.circles,
      ((if s=u then linIndex 4 (σ.index u) D b c else σ.index s c) : ℕ) : ZMod 2)=0
    intro s
    by_cases hs : s=u
    · subst s
      simp only [ite_true]
      simp_rw [hnew]
      rw [Finset.sum_add_distrib,hrow u,zero_add,Finset.sum_comm]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      rfl
    · simpa only [ite_eq_right hs] using hrow s
  · change ∀ c : Fin σ.circles, (∑ s : Fin σ.squares,
      ((if s=u then linIndex 4 (σ.index u) D b c else σ.index s c) : ℕ) : ZMod 2)=
      (if c=D 0 then 1 else 0)+(if c=D 1 then 1 else 0)
    intro c
    have he : ∀ s : Fin σ.squares,
        (((if s=u then linIndex 4 (σ.index u) D b c else σ.index s c) : ℕ) : ZMod 2) =
        (σ.index s c : ZMod 2)+(if s=u then ∑ i, if D i=c then 1 else 0 else 0) := by
      intro s
      by_cases hs : s=u
      · subst s; simpa only [ite_true] using hnew c
      · simp only [ite_eq_right hs,add_zero]
    simp_rw [he]
    rw [Finset.sum_add_distrib,hcol c]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.sum_univ_four]
    simp only [eq_comm (a:=c)]
    ring_nf
    simp only [show (2 : ZMod 2)=0 from rfl,mul_zero,add_zero,zero_add]

/-- The undecorated part carries the parity of the two original boundary circles. -/
theorem boundaryParity_decorated (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right) (π : Pattern σ) :
    EvenRows (decorated σ π).shape ∧
    BoundaryColumns (decorated σ π).shape ((decorated σ π).dec 2) ((decorated σ π).dec 3) := by
  rcases π with ⟨α,β,δ⟩
  cases α <;> cases β <;> cases δ
  all_goals constructor
  all_goals first
    | exact hrow.addSquare.addCircle.addCircle.withBoundary _ _
    | exact hcol.addSquare.addCircle.addCircle.withBoundary _ _
    | exact hrow.addSquare.addCircle.withBoundary _ _
    | exact hcol.addSquare.addCircle.withBoundary _ _
    | exact hrow.addSquare.withBoundary _ _
    | exact hcol.addSquare.withBoundary _ _
    | exact hrow.addCircle.addCircle.withBoundary _ _
    | exact hcol.addCircle.addCircle.withBoundary _ _
    | exact hrow.addCircle.withBoundary _ _
    | exact hcol.addCircle.withBoundary _ _
    | exact hrow.withBoundary _ _
    | exact hcol.withBoundary _ _

/-- Every valid lift pattern preserves the two-boundary parity invariant. -/
theorem boundaryParity_termRaw (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b) :
    EvenRows (termRaw σ π b) ∧
    BoundaryColumns (termRaw σ π b) (termRaw σ π b).left (termRaw σ π b).right := by
  obtain ⟨hr,hc⟩ := boundaryParity_decorated σ hrow hcol π
  have hh := boundaryParity_setRow_four (decorated σ π).shape (decorated σ π).sq
    (decorated σ π).dec b hr hc hv
  obtain ⟨hL,hR⟩ := decorated_boundary_eq_dec σ π
  refine ⟨hh.1,?_⟩
  change BoundaryColumns (termRaw σ π b) (decorated σ π).shape.left (decorated σ π).shape.right
  rw [hL,hR]
  exact hh.2

/-- Parity replaces the source-specific detachment check for all valid terms. -/
theorem admissible_termShape_of_boundaryParity (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b)
    (hnd : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    GeometricWord.Admissible (termShape σ π b) := by
  obtain ⟨hr,hc⟩ := boundaryParity_termRaw σ hrow hcol π b hv
  exact admissible_prune_of_boundaryParity (termRaw σ π b) hr hc hnd

theorem boundaryParity_termShape (σ : BipartiteShape)
    (hrow : EvenRows σ) (hcol : BoundaryColumns σ σ.left σ.right)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b) :
    EvenRows (termShape σ π b) ∧
    BoundaryColumns (termShape σ π b) (termShape σ π b).left (termShape σ π b).right := by
  obtain ⟨hr,hc⟩ := boundaryParity_termRaw σ hrow hcol π b hv
  exact ⟨hr.prune,hc.prune⟩

end PatternExpansion
namespace GeometricWord
open PatternExpansion

theorem boundaryParity_wrap (τ : FramedShape)
    (hrow : EvenRows τ.toShape) (hcol : BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right) :
    EvenRows τ.wrap.toShape ∧
    BoundaryColumns τ.wrap.toShape τ.wrap.toShape.left τ.wrap.toShape.right := by
  rw [←termRaw_fresh τ]
  exact boundaryParity_termRaw τ.toShape hrow hcol (none,none,none) (fun _=>true)
    (by simp [TermValid,BipartiteShape.LinValid,Fin.tail])

theorem boundaryParity_stem (τ : FramedShape)
    (hrow : EvenRows τ.toShape) (hcol : BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right)
    (k : ℕ) : EvenRows (FramedShape.stem k τ).toShape ∧
    BoundaryColumns (FramedShape.stem k τ).toShape (FramedShape.stem k τ).toShape.left
      (FramedShape.stem k τ).toShape.right := by
  induction k with
  | zero => exact ⟨hrow,hcol⟩
  | succ k ih => exact boundaryParity_wrap _ ih.1 ih.2

end GeometricWord
end EllipsoidFitting.Graph
