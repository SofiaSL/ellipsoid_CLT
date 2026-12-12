import graph.component.transport_code

/-!
# A genuine rooted-component transport encoder

One root target Fourier slot and one two- or six-valued star code per source
square determine a whole component transport. A fixed decreasing-rank source
exploration forces all later entering target slots, using target columns of
weight at most two. No per-vertex entering image or assumed decoder is used.

The source exploration and circle coverage are explicit graph hypotheses;
`component_exploration` derives the former from actual retained components.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.TraceTransport

open BipartiteShape

abbrev SquareDomain (τ : BipartiteShape) (D : Finset τ.Vertex) :=
  {a : Fin τ.squares // (.inl a : τ.Vertex) ∉ D}

abbrev CircleDomain (τ : BipartiteShape) (D : Finset τ.Vertex) :=
  {c : Fin τ.circles // (.inr c : τ.Vertex) ∉ D}

abbrev TargetSlot (σ : BipartiteShape) := Σ b : Fin σ.squares, σ.RowSlot b

/-- Actual retained vertex embeddings and all full Fourier-star slot maps,
written in fixed source and target pair coordinates. Compatibility is imposed
only on retained circle endpoints, so cut boundary slots are included. -/
structure Transport (τ σ : BipartiteShape) (D : Finset τ.Vertex)
    (src : ∀ a : SquareDomain τ D, τ.RowSlot a.val ≃ FourSlot.Slot)
    (dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot)
    (good : SquareDomain τ D → Prop) where
  square : SquareDomain τ D ↪ Fin σ.squares
  circle : CircleDomain τ D ↪ Fin σ.circles
  star : SquareDomain τ D → FourSlot.Slot ≃ FourSlot.Slot
  compatible : ∀ a (s : τ.RowSlot a.val) (hs : (.inr s.1 : τ.Vertex) ∉ D),
    ((dst (square a)).symm (star a (src a s))).1 = circle ⟨s.1, hs⟩
  preserves : ∀ a, good a → FourSlot.PreservesPairs (star a)

namespace Transport

variable {τ σ : BipartiteShape} {D : Finset τ.Vertex}
variable {src : ∀ a : SquareDomain τ D, τ.RowSlot a.val ≃ FourSlot.Slot}
variable {dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot}
variable {good : SquareDomain τ D → Prop}

/-- The actual target Fourier slot, before taking a numeric code. -/
def slot (T : Transport τ σ D src dst good) (a : SquareDomain τ D) (s : τ.RowSlot a.val) :
    σ.RowSlot (T.square a) := (dst (T.square a)).symm (T.star a (src a s))

def imageCircle (T : Transport τ σ D src dst good)
    (a : SquareDomain τ D) (s : τ.RowSlot a.val) : Fin σ.circles := (T.slot a s).1

theorem imageCircle_of_sourceCircle (T : Transport τ σ D src dst good)
    (a : SquareDomain τ D) (s : τ.RowSlot a.val) (c : CircleDomain τ D) (hs : s.1 = c.val) :
    T.imageCircle a s = T.circle c := by
  have hsc : (.inr s.1 : τ.Vertex) ∉ D := by simpa only [hs] using c.property
  exact (T.compatible a s hsc).trans (congrArg T.circle (Subtype.ext hs))

theorem positive (T : Transport τ σ D src dst good)
    (a : SquareDomain τ D) (c : CircleDomain τ D) (h : τ.index a.val c.val ≠ 0) :
    0 < σ.index (T.square a) (T.circle c) := by
  let s : τ.RowSlot a.val := ⟨c.val, ⟨0, Nat.pos_of_ne_zero h⟩⟩
  have hslot : 0 < σ.index (T.square a) (T.imageCircle a s) := by
    change 0 < σ.index (T.square a) (T.slot a s).1
    have hh := (T.slot a s).2.isLt
    omega
  rw [T.imageCircle_of_sourceCircle a s c rfl] at hslot
  exact hslot

theorem imageCircle_eq_of_square_star_eq (T U : Transport τ σ D src dst good)
    (a : SquareDomain τ D) (s : τ.RowSlot a.val)
    (hsq : T.square a = U.square a) (hstar : T.star a = U.star a) :
    T.imageCircle a s = U.imageCircle a s := by
  unfold imageCircle slot
  rw [hsq, hstar]

/-- Only the nonproof transport data need to be reconstructed. -/
theorem ext_data {T U : Transport τ σ D src dst good}
    (hsq : T.square = U.square) (hci : T.circle = U.circle) (hst : T.star = U.star) : T = U := by
  cases T
  cases U
  cases hsq
  cases hci
  cases hst
  rfl

abbrev Code (good : SquareDomain τ D → Prop) (a : SquareDomain τ D) :=
  Fin (if good a then 2 else 6)

/-- The local codebook is rooted by its entering image; that image is never
stored as an extra local code. -/
noncomputable def localCode (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val)
    (T : Transport τ σ D src dst good) (a : SquareDomain τ D) : Code good a := by
  classical
  by_cases hg : good a
  · change Fin (if good a then 2 else 6)
    rw [ite_eq_left hg]
    exact FourSlot.rootedPairCode (src a (enter a)) (T.star a) (T.preserves a hg)
  · change Fin (if good a then 2 else 6)
    rw [ite_eq_right hg]
    exact FourSlot.rootedCode (src a (enter a)) (T.star a)

theorem localCode_determines (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val)
    (T U : Transport τ σ D src dst good) (a : SquareDomain τ D)
    (henter : T.star a (src a (enter a)) = U.star a (src a (enter a)))
    (hcode : localCode enter T a = localCode enter U a) : T.star a = U.star a := by
  classical
  by_cases hg : good a
  · apply FourSlot.rootedPairCode_determines (src a (enter a)) (T.star a) (U.star a)
      (T.preserves a hg) (U.preserves a hg) henter
    simpa [localCode, hg] using hcode
  · apply FourSlot.rootedCode_determines (src a (enter a)) (T.star a) (U.star a) henter
    simpa [localCode, hg] using hcode

/-- A single global target slot fixes both the root row and its entering
Fourier slot. -/
def rootSeed (root : SquareDomain τ D) (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val)
    (T : Transport τ σ D src dst good) : TargetSlot σ :=
  ⟨T.square root, T.slot root (enter root)⟩

def normalizeTargetSlot (dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot)
    (s : TargetSlot σ) : FourSlot.Slot := dst s.1 s.2

/-- The actual encoder: one seed per component and one local code per row. -/
noncomputable def encode (root : SquareDomain τ D)
    (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val)
    (T : Transport τ σ D src dst good) : TargetSlot σ × (∀ a, Code good a) :=
  ⟨rootSeed root enter T, fun a => localCode enter T a⟩

private theorem normalized_slot_eq_of_column_bridge
    (dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot)
    (c : Fin σ.circles) (hcol : (∑ b, σ.index b c) ≤ 2)
    (p a b : Fin σ.squares) (hab : a = b) (hpa : p ≠ a)
    (hp : 0 < σ.index p c) (v w : FourSlot.Slot)
    (hv : ((dst a).symm v).1 = c) (hw : ((dst b).symm w).1 = c) : v = w := by
  subst b
  exact (dst a).symm.injective
    (rowSlot_eq_of_column_bridge σ c hcol p a hpa hp _ _ hv hw)

/-- Reconstruction by the fixed source ranks. Target columns force every
later entering target slot, then its local finite code determines its star. -/
theorem encode_injective (root : SquareDomain τ D)
    (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val) (rank : SquareDomain τ D → ℕ)
    (hpredecessor : ∀ a, a ≠ root → ∃ p, rank p < rank a ∧ ∃ c : CircleDomain τ D,
      τ.index p.val c.val ≠ 0 ∧ (enter a).1 = c.val)
    (hcover : ∀ c : CircleDomain τ D, ∃ a : SquareDomain τ D, τ.index a.val c.val ≠ 0)
    (hcol : ∀ c, (∑ b, σ.index b c) ≤ 2) :
    Function.Injective (encode (src := src) (dst := dst) (good := good) root enter) := by
  classical
  intro T U hencode
  have hseed : rootSeed root enter T = rootSeed root enter U := congrArg Prod.fst hencode
  have hcodes (a : SquareDomain τ D) : localCode enter T a = localCode enter U a :=
    congrArg (fun z : TargetSlot σ × (∀ a : SquareDomain τ D, Code good a) => z.2 a) hencode
  have hdata : ∀ a : SquareDomain τ D, T.square a = U.square a ∧ T.star a = U.star a := by
    intro a
    induction hn : rank a using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases haroot : a = root
      · subst a
        have hsq : T.square root = U.square root := congrArg Sigma.fst hseed
        have henter : T.star root (src root (enter root)) = U.star root (src root (enter root)) := by
          have hh := congrArg (normalizeTargetSlot dst) hseed
          change (dst (T.square root)) ((dst (T.square root)).symm
              (T.star root (src root (enter root)))) =
            (dst (U.square root)) ((dst (U.square root)).symm
              (U.star root (src root (enter root)))) at hh
          exact (Equiv.apply_symm_apply (dst (T.square root)) _).symm.trans
            (hh.trans (Equiv.apply_symm_apply (dst (U.square root)) _))
        exact ⟨hsq, localCode_determines enter T U root henter (hcodes root)⟩
      · obtain ⟨p, hp, c, hpc, henterCircle⟩ := hpredecessor a haroot
        have hp' : rank p < n := by omega
        obtain ⟨hpsq, hpstar⟩ := ih (rank p) hp' p rfl
        have hap : a ≠ p := by intro heq; subst a; omega
        let sp : τ.RowSlot p.val := ⟨c.val, ⟨0, Nat.pos_of_ne_zero hpc⟩⟩
        have hcircle : T.circle c = U.circle c :=
          (T.imageCircle_of_sourceCircle p sp c rfl).symm.trans
            ((imageCircle_eq_of_square_star_eq T U p sp hpsq hpstar).trans
              (U.imageCircle_of_sourceCircle p sp c rfl))
        have hac : τ.index a.val c.val ≠ 0 := by
          have hh : 0 < τ.index a.val (enter a).1 := by
            have ht := (enter a).2.isLt
            omega
          rw [henterCircle] at hh
          omega
        have hTa : T.square a ≠ T.square p := fun heq => hap (T.square.injective heq)
        have hUa : U.square a ≠ T.square p := by
          rw [hpsq]
          exact fun heq => hap (U.square.injective heq)
        have hUp : 0 < σ.index (U.square a) (T.circle c) := by
          rw [hcircle]
          exact U.positive a c hac
        have hsq : T.square a = U.square a := column_other_row_unique σ (T.circle c) (hcol _)
          (T.square p) (T.square a) (U.square a) hTa hUa
          (T.positive p c hpc) (T.positive a c hac) hUp
        have henterT : ((dst (T.square a)).symm (T.star a (src a (enter a)))).1 = T.circle c :=
          T.imageCircle_of_sourceCircle a (enter a) c henterCircle
        have henterU : ((dst (U.square a)).symm (U.star a (src a (enter a)))).1 = T.circle c :=
          (U.imageCircle_of_sourceCircle a (enter a) c henterCircle).trans hcircle.symm
        have henter : T.star a (src a (enter a)) = U.star a (src a (enter a)) :=
          normalized_slot_eq_of_column_bridge dst (T.circle c) (hcol _) (T.square p)
            (T.square a) (U.square a) hsq hTa.symm (T.positive p c hpc) _ _ henterT henterU
        exact ⟨hsq, localCode_determines enter T U a henter (hcodes a)⟩
  have hsq : T.square = U.square := DFunLike.ext _ _ (fun a => (hdata a).1)
  have hstar : T.star = U.star := funext (fun a => (hdata a).2)
  have hci : T.circle = U.circle := by
    apply DFunLike.ext
    intro c
    obtain ⟨a, hac⟩ := hcover c
    let s : τ.RowSlot a.val := ⟨c.val, ⟨0, Nat.pos_of_ne_zero hac⟩⟩
    exact (T.imageCircle_of_sourceCircle a s c rfl).symm.trans
      ((imageCircle_eq_of_square_star_eq T U a s (hdata a).1 (hdata a).2).trans
        (U.imageCircle_of_sourceCircle a s c rfl))
  exact ext_data hsq hci hstar

/-- One component seed and a product of two/six local choices bound all
admissible full-slot transports. The finite decoder is the actual encoder
proved injective above. -/
theorem card_le (root : SquareDomain τ D)
    (enter : ∀ a : SquareDomain τ D, τ.RowSlot a.val) (rank : SquareDomain τ D → ℕ)
    (hpredecessor : ∀ a, a ≠ root → ∃ p, rank p < rank a ∧ ∃ c : CircleDomain τ D,
      τ.index p.val c.val ≠ 0 ∧ (enter a).1 = c.val)
    (hcover : ∀ c : CircleDomain τ D, ∃ a : SquareDomain τ D, τ.index a.val c.val ≠ 0)
    (hcol : ∀ c, (∑ b, σ.index b c) ≤ 2) :
    Nat.card (Transport τ σ D src dst good) ≤
      Nat.card (TargetSlot σ) * ∏ a : SquareDomain τ D, (if good a then 2 else 6) := by
  classical
  calc
    _ ≤ Nat.card (TargetSlot σ × (∀ a : SquareDomain τ D, Code good a)) :=
      Nat.card_le_card_of_injective _ (encode_injective root enter rank hpredecessor hcover hcol)
    _ = _ := by
      rw [Nat.card_prod, Nat.card_pi]
      congr 1
      apply Finset.prod_congr rfl
      intro a _
      simp only [Code, Nat.card_eq_fintype_card, Fintype.card_fin]

end Transport

end EllipsoidFitting.Graph.TraceTransport
