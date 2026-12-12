import graph.regular.wick_partition
import graph.partial_matching_contraction

/-!
# Actual global Wick witnesses and their Fourier-slot mates

A witness consists of one legal original-incidence pairing at every actual
sample-coordinate class. Its cardinal is exactly `overlapContractionCount`.
The coordinate tag is uniquely determined by an original Fourier slot, so the
coordinate involutions assemble into one permutation of the actual positive
Fourier slots. Mates preserve both vertex classes and lie in different blocks.
No global encoding or counting assumption is introduced.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance overlapWickSquareFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance overlapWickCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- An original Fourier slot; index-zero incidences contribute no elements. -/
abbrev FourierSlotOccurrence {k : ℕ} (τ : Fin k → BipartiteShape) :=
  Σ a : OverlapIncidence τ, Fin ((τ a.1).index a.2.1 a.2.2)

abbrev TaggedCoordinateSlot {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  Σ q : OverlapCoordinate p, CoordinateSlots p q.1 q.2

theorem coordinateSlot_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    overlapCoordinateOf p a.1 = q := by
  have hh := a.2.isLt
  unfold overlapCoordinateDegree at hh
  split_ifs at hh with he
  · exact he
  · omega

private def coordinateSlotToActual {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    FourierSlotOccurrence τ :=
  ⟨a.1, ⟨a.2.val, by
    have hh := a.2.isLt
    unfold overlapCoordinateDegree at hh
    split_ifs at hh
    · exact hh
    · omega⟩⟩

private def taggedSlotToActual {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : TaggedCoordinateSlot p) : FourierSlotOccurrence τ :=
  coordinateSlotToActual p a.1 a.2

private theorem taggedSlotToActual_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (a : TaggedCoordinateSlot p) :
    overlapCoordinateOf p (taggedSlotToActual p a).1 = a.1 :=
  coordinateSlot_coordinate p a.1 a.2

private theorem taggedSlotToActual_bijective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Function.Bijective (taggedSlotToActual p) := by
  constructor
  · intro a b hab
    have hq : a.1 = b.1 := (taggedSlotToActual_coordinate p a).symm.trans
      ((congrArg (fun c : FourierSlotOccurrence τ => overlapCoordinateOf p c.1) hab).trans
        (taggedSlotToActual_coordinate p b))
    rcases a with ⟨q, a⟩
    rcases b with ⟨r, b⟩
    change q = r at hq
    subst r
    have hi : a.1 = b.1 :=
      congrArg (fun c : FourierSlotOccurrence τ => c.1) hab
    have hv : a.2.val = b.2.val :=
      congrArg (fun c : FourierSlotOccurrence τ => c.2.val) hab
    rcases a with ⟨a, u⟩
    rcases b with ⟨b, v⟩
    change a = b at hi
    subst b
    have huv : u = v := Fin.ext hv
    exact congrArg (fun x => (⟨q, ⟨a, x⟩⟩ : TaggedCoordinateSlot p)) huv
  · intro a
    let q := overlapCoordinateOf p a.1
    let c : CoordinateSlots p q.1 q.2 := ⟨a.1, ⟨a.2.val, by
      simpa [overlapCoordinateDegree, q] using a.2.isLt⟩⟩
    refine ⟨⟨q, c⟩, ?_⟩
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

/-- Coordinate-tagged slots are exactly the original positive Fourier slots;
the coordinate tag is not additional combinatorial data. -/
noncomputable def actualCoordinateSlotEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : TaggedCoordinateSlot p ≃ FourierSlotOccurrence τ :=
  Equiv.ofBijective (taggedSlotToActual p) (taggedSlotToActual_bijective p)

/-- One actual Wick involution at each coordinate class. All factor colors
are the original block incidences, not a relabeled surrogate. -/
abbrev OverlapWickWitness {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  ∀ q : OverlapCoordinate p,
    Wick.Pairing (fun a : CoordinateSlots p q.1 q.2 => a.1)

/-- The witness type counts exactly the contraction multiplicity already used
in the exact Gaussian overlap expansion. -/
theorem overlapWickWitness_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Nat.card (OverlapWickWitness p) = overlapContractionCount p := by
  rw [OverlapWickWitness, Nat.card_pi]
  rfl

/-- Every actual nonzero Gaussian overlap has at least one global witness. -/
theorem nonempty_overlapWickWitness_of_moment_ne_zero {k : ℕ}
    {τ : Fin k → BipartiteShape} (d : ℕ) (p : TraceOverlapPattern τ)
    (h : overlapMoment d p ≠ 0) : Nonempty (OverlapWickWitness p) := by
  apply (Nat.card_ne_zero.mp ?_).1
  rw [overlapWickWitness_card]
  exact overlapContractionCount_ne_zero_of_moment_ne_zero d p h

namespace OverlapWickWitness

/-- The global mate permutation on original Fourier slots. -/
noncomputable def mate {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) :
    Equiv.Perm (FourierSlotOccurrence τ) :=
  (actualCoordinateSlotEquiv p).symm.trans
    ((Equiv.sigmaCongrRight (fun q => (W q).val)).trans (actualCoordinateSlotEquiv p))

@[simp] theorem mate_tagged {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    W.mate (actualCoordinateSlotEquiv p ⟨q, a⟩) =
      actualCoordinateSlotEquiv p ⟨q, (W q).val a⟩ := by
  change actualCoordinateSlotEquiv p
    ((Equiv.sigmaCongrRight (fun q => (W q).val))
      ((actualCoordinateSlotEquiv p).symm (actualCoordinateSlotEquiv p ⟨q, a⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem mate_involutive {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) : Function.Involutive W.mate := by
  intro a
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged, mate_tagged, (W q).property.1 a]

/-- Different actual coordinate witnesses give different original-slot mate
permutations; no Wick choice is lost by assembling the coordinates. -/
theorem mate_injective {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} : Function.Injective (mate (p := p)) := by
  intro W V h
  funext q
  apply Wick.Pairing.ext
  intro a
  have hh := congrArg (fun e : Equiv.Perm (FourierSlotOccurrence τ) =>
    e (actualCoordinateSlotEquiv p ⟨q, a⟩)) h
  rw [mate_tagged, mate_tagged] at hh
  have ht := (actualCoordinateSlotEquiv p).injective hh
  exact eq_of_heq (Sigma.mk.inj ht).2

theorem mate_coordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    overlapCoordinateOf p (W.mate a).1 = overlapCoordinateOf p a.1 := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged]
  exact (taggedSlotToActual_coordinate p ⟨q, (W q).val a⟩).trans
    (taggedSlotToActual_coordinate p ⟨q, a⟩).symm

theorem mate_factor_ne {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    (W.mate a).1 ≠ a.1 := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  rw [mate_tagged]
  change ((W q).val a).1 ≠ a.1
  exact (W q).property.2 a

private theorem factor_eq_of_coordinate_eq_of_block_eq
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (a b : FourierSlotOccurrence τ)
    (hcoord : overlapCoordinateOf p a.1 = overlapCoordinateOf p b.1)
    (hblock : a.1.1 = b.1.1) : a.1 = b.1 := by
  have hs := congrArg Prod.fst hcoord
  have hc := congrArg Prod.snd hcoord
  rcases a with ⟨⟨i, ⟨u, c⟩⟩, r⟩
  rcases b with ⟨⟨j, ⟨v, e⟩⟩, q⟩
  change i = j at hblock
  subst j
  have huv : u = v := p.square_injective i u v (Quotient.exact hs)
  have hce : c = e := p.circle_injective i c e (Quotient.exact hc)
  subst v
  subst e
  rfl

/-- Within-block injectivity upgrades different incidence colors to different
blocks. An actual Wick mate is always a second block occurrence. -/
theorem mate_block_ne {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    (W.mate a).1.1 ≠ a.1.1 := by
  intro hblock
  exact W.mate_factor_ne a (factor_eq_of_coordinate_eq_of_block_eq p
    (W.mate a) a (W.mate_coordinate a) hblock)

theorem mate_ne {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    W.mate a ≠ a := by
  intro h
  exact W.mate_factor_ne a (congrArg Sigma.fst h)

/-- The actual square endpoint class is preserved by every mate. -/
theorem mate_square_class {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    Quotient.mk p.square ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ =
      Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩ :=
  congrArg Prod.fst (W.mate_coordinate a)

/-- The actual circle endpoint class is preserved by every mate. -/
theorem mate_circle_class {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    Quotient.mk p.circle ⟨(W.mate a).1.1, (W.mate a).1.2.2⟩ =
      Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩ :=
  congrArg Prod.snd (W.mate_coordinate a)

private theorem sigma_class_eq_iff_eq_or_partner
    {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (r : Setoid (Σ i, α i))
    (hinj : ∀ i a b, r.r ⟨i, a⟩ ⟨i, b⟩ → a = b)
    (a b : Σ i, α i) (hab : a.1 ≠ b.1)
    (hba : Quotient.mk r b = Quotient.mk r a)
    (hcard : (appearanceBlocks r Sigma.fst (Quotient.mk r a)).card = 2)
    (c : Σ i, α i) :
    Quotient.mk r c = Quotient.mk r a ↔ c = a ∨ c = b := by
  have hs : ({a.1, b.1} : Finset (Fin k)) ⊆
      appearanceBlocks r Sigma.fst (Quotient.mk r a) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩
    · have hi' : i = b.1 := Finset.mem_singleton.mp hi
      subst i
      exact (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨b, rfl, hba⟩
  have hset : ({a.1, b.1} : Finset (Fin k)) =
      appearanceBlocks r Sigma.fst (Quotient.mk r a) :=
    Finset.eq_of_subset_of_card_le hs (by simp [hab, hcard])
  have hsame (u v : Σ i, α i) (huv : u.1 = v.1)
      (hrel : Quotient.mk r u = Quotient.mk r v) : u = v := by
    rcases u with ⟨i, u⟩
    rcases v with ⟨j, v⟩
    change i = j at huv
    subst j
    have huv' : u = v := hinj i u v (Quotient.exact hrel)
    subst v
    rfl
  constructor
  · intro hc
    have hmem : c.1 ∈ appearanceBlocks r Sigma.fst (Quotient.mk r a) :=
      (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨c, rfl, hc⟩
    rw [← hset] at hmem
    rcases Finset.mem_insert.mp hmem with hca | hcb
    · exact Or.inl (hsame c a hca hc)
    · exact Or.inr (hsame c b (Finset.mem_singleton.mp hcb) (hc.trans hba.symm))
  · rintro (rfl | rfl)
    · rfl
    · exact hba

/-- A regular square class is exactly the source square occurrence and the
square endpoint of any one of its actual slot mates. Thus the mate records
its unique second occurrence, not merely a compatible partner block. -/
theorem regularSquare_class_eq_iff_occurrence_or_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ)
    (hcard : (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩)).card = 2)
    (b : SquareOccurrence τ) :
    Quotient.mk p.square b = Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩ ↔
      b = ⟨a.1.1, a.1.2.1⟩ ∨ b = ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ :=
  sigma_class_eq_iff_eq_or_partner p.square p.square_injective
    ⟨a.1.1, a.1.2.1⟩ ⟨(W.mate a).1.1, (W.mate a).1.2.1⟩
    (W.mate_block_ne a).symm (W.mate_square_class a) hcard b

/-- The analogous exact reconstruction of a regular circle class from an
incident actual Fourier-slot mate. -/
theorem regularCircle_class_eq_iff_occurrence_or_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ)
    (hcard : (appearanceBlocks p.circle Sigma.fst
      (Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩)).card = 2)
    (b : CircleOccurrence τ) :
    Quotient.mk p.circle b = Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩ ↔
      b = ⟨a.1.1, a.1.2.2⟩ ∨ b = ⟨(W.mate a).1.1, (W.mate a).1.2.2⟩ :=
  sigma_class_eq_iff_eq_or_partner p.circle p.circle_injective
    ⟨a.1.1, a.1.2.2⟩ ⟨(W.mate a).1.1, (W.mate a).1.2.2⟩
    (W.mate_block_ne a).symm (W.mate_circle_class a) hcard b

/-- Restriction of a global witness gives exactly the unrestricted local
row-slot transport at any twice-appearing square class. -/
noncomputable def regularRowTransport {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p)
    (i j : Fin k) (hij : i ≠ j) (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) :
    ClassPreservingEquiv
      (fun a : (τ i).RowSlot b => Quotient.mk p.circle ⟨i, a.1⟩)
      (fun a : (τ j).RowSlot b' => Quotient.mk p.circle ⟨j, a.1⟩) :=
  regularSquareWickEquiv p i j hij b b' hs honly
    (fun C => W (Quotient.mk p.square ⟨i, b⟩, C))

end OverlapWickWitness
end EllipsoidFitting.Graph.OriginalEstimatesProof
