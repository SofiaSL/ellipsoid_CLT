import graph.vertical.initial.hermite_wick
import graph.original.interval_kernel
import graph.exact_horizontal_chain_labels
import graph.tuple_chain_boundary_links
import graph.vertical.stem.row_depth_split

/-!
# Mp defect

This module collects the following parts, each in its own section:

- `child_transport`: Original proper child labels and slots of an initial vertical collision
- `mp_defect`: The initial MP forcing and both orientations of its horizontal input
-/

/-! ## `child_transport` -/

section

/-!
# Original proper child labels and slots of an initial vertical collision

Actual source labels restrict along the checked chain embeddings. Every child
remains injective; four separate root factors can repeat old sample or circle
labels. The source chain remains open, with both outer ports retained.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

open Quantitative BipartiteShape FramedShape HorizontalChainGeometry
  HorizontalChainMoments HorizontalChainLabelsExact OriginalEstimatesProof
  HorizontalSpaceSupport

abbrev childShapes {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :
    Fin (n + 2) → FramedShape := fun b => Cactus.encode (ts b)

abbrev source {n : ℕ} (ts : Fin (n + 2) → DerivationTree) : FramedShape :=
  chain (List.ofFn (childShapes ts))

theorem exists_children {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ (n : ℕ) (ts : Fin (n + 2) → DerivationTree),
      (∀ b, Cactus.Proper (ts b)) ∧ τ = source ts := by
  obtain ⟨j, hj, ts, hp, he⟩ := hτ
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm] at hn
  subst j
  exact ⟨n, ts, hp, he⟩

/-- The first actual join separates the two global source endpoints. -/
theorem source_row_endpoint_nonincidence {n : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (a : ℕ) :
    (source ts).edge a 0 = 0 ∨ (source ts).edge a 1 = 0 := by
  have he : source ts = join (Cactus.encode (ts 0))
      (chain (List.ofFn (fun b : Fin (n + 1) => Cactus.encode (ts b.succ)))) := by
    have heta : Fin.cons (Cactus.encode (ts 0))
        (fun b : Fin (n + 1) => Cactus.encode (ts b.succ)) = childShapes ts := by
      funext b
      refine Fin.cases ?_ (fun u => ?_) b <;> rfl
    simpa only [heta] using chain_cons_eq n (Cactus.encode (ts 0))
      (fun b : Fin (n + 1) => Cactus.encode (ts b.succ))
  rw [he]
  by_cases ha : a < (Cactus.encode (ts 0)).squares
  · right
    simp [join, ha]
  · left
    simp [join, ha]

theorem row_endpoint_nonincidence {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (a : ℕ) : τ.edge a 0 = 0 ∨ τ.edge a 1 = 0 := by
  obtain ⟨n, ts, hp, rfl⟩ := exists_children hτ
  exact source_row_endpoint_nonincidence ts a

def childLabels {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) :
    OriginalFactorLabels (fun b => (Cactus.encode (ts b)).toShape) d m :=
  restrictChainLabels (childShapes ts) (s,c)

theorem childLabels_hasChainKernel {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) :
    HasChainKernel (childShapes ts) (childLabels ts s c) :=
  restrict_hasChainKernel (childShapes ts) (s,c)

theorem child_sample_injective {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (b : Fin (n + 2)) :
    Function.Injective (childLabels ts s c b).1 := (childLabels ts s c b).1.injective

theorem child_circle_injective {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (b : Fin (n + 2)) :
    Function.Injective (childLabels ts s c b).2 := (childLabels ts s c b).2.injective

theorem child_samples_disjoint {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d)
    (b e : Fin (n + 2)) (hbe : b ≠ e)
    (u : Fin (Cactus.encode (ts b)).squares) (w : Fin (Cactus.encode (ts e)).squares) :
    (childLabels ts s c b).1 u ≠ (childLabels ts s c e).1 w :=
  HorizontalJoin.chainSquareLabels_disjoint (n + 2) (childShapes ts) s b e hbe u w

theorem child_consecutive_boundary {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (b : Fin (n + 1)) :
    (childLabels ts s c b.castSucc).2 (Cactus.encode (ts b.castSucc)).toShape.right =
      (childLabels ts s c b.succ).2 (Cactus.encode (ts b.succ)).toShape.left :=
  HorizontalJoin.chainCircleLabels_consecutive n (childShapes ts) c b

theorem child_first_boundary {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) :
    (childLabels ts s c 0).2 (Cactus.encode (ts 0)).toShape.left =
      c (source ts).toShape.left :=
  congrArg c (actual_zero_left (n + 1) (childShapes ts))

theorem child_last_boundary {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) :
    (childLabels ts s c (Fin.last (n + 1))).2
      (Cactus.encode (ts (Fin.last (n + 1)))).toShape.right =
      c (source ts).toShape.right :=
  congrArg c (actual_last_right (n + 1) (childShapes ts))

abbrev Factor {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :=
  (Σ b : Fin (n + 2),
    Fin (Cactus.encode (ts b)).squares × Fin ((Cactus.encode (ts b)).interior + 2)) ⊕ Fin 4

def factorMap {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :
    Factor ts → InitialWrapHermite.Factor (source ts)
  | .inl ⟨b,(u,w)⟩ => .inl
      ((actualEmbedding (n + 2) (childShapes ts) b).square u,
       (actualEmbedding (n + 2) (childShapes ts) b).circle w)
  | .inr u => .inr u

def degree {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) : Factor ts → ℕ :=
  Sum.elim (fun x => (Cactus.encode (ts x.1)).edge x.2.1 x.2.2) (extraDegree k)

def coordinate {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) : Factor ts → Fin m × Fin d :=
  Sum.elim (fun x => ((childLabels ts s c x.1).1 x.2.1,
    (childLabels ts s c x.1).2 x.2.2)) (extraCoordinate (source ts) a c i j)

theorem factor_degree {n : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (x : Factor ts) :
    InitialWrapHermite.degree (source ts) k (factorMap ts x) = degree ts k x := by
  cases x with
  | inl x => exact (actualEmbedding (n + 2) (childShapes ts) x.1).edge x.2.1 x.2.2
  | inr u => rfl

theorem factor_coordinate {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) (x : Factor ts) :
    InitialWrapHermite.coordinate (source ts) a s c i j (factorMap ts x) =
      coordinate ts a s c i j x := by
  cases x <;> rfl

theorem factorMap_injective {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :
    Function.Injective (factorMap ts) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rcases x with ⟨b,u,w⟩
      rcases y with ⟨e,t,z⟩
      have hp := Sum.inl.inj h
      have hs := congrArg Prod.fst hp
      have hc := congrArg Prod.snd hp
      by_cases hbe : b = e
      · subst e
        have hu := (actualEmbedding (n + 2) (childShapes ts) b).square.injective hs
        have hw := (actualEmbedding (n + 2) (childShapes ts) b).circle.injective hc
        subst t
        subst z
        rfl
      · exact False.elim (actual_square_disjoint (n + 2) (childShapes ts) b e hbe u t hs)
    | inr y => cases h
  | inr x =>
    cases y with
    | inl y => cases h
    | inr y => exact congrArg Sum.inr (Sum.inr.inj h)

theorem termProduct_eq_children {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) :
    termProduct (source ts) k v a s c i j =
      (∏ b : Fin (n + 2), (Cactus.encode (ts b)).toShape.labelingWeight v
        (childLabels ts s c b).1 (childLabels ts s c b).2) *
      ∏ u : Fin 4, (sampleHermite d (extraDegree k u)).eval
        (v (extraCoordinate (source ts) a c i j u).1
          (extraCoordinate (source ts) a c i j u).2) := by
  rw [termProduct_factor]
  have hw := labelingWeight_actualChain (n + 2) (childShapes ts) v s c
  exact congrArg (fun z : ℝ => z *
    ∏ u : Fin 4, (sampleHermite d (extraDegree k u)).eval
      (v (extraCoordinate (source ts) a c i j u).1
        (extraCoordinate (source ts) a c i j u).2)) hw

theorem termProduct_eq_child_array {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) :
    termProduct (source ts) k v a s c i j =
      ∏ x : Factor ts, (sampleHermite d (degree ts k x)).eval
        (v (coordinate ts a s c i j x).1 (coordinate ts a s c i j x).2) := by
  rw [termProduct_eq_children, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [BipartiteShape.labelingWeight, Fintype.prod_prod_type]
  rfl

abbrev SourceSlots {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :=
  Σ x : InitialWrapHermite.Factor (source ts), Fin (InitialWrapHermite.degree (source ts) k x)

abbrev Slots {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :=
  Σ x : Factor ts, Fin (degree ts k x)

def slotMap {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :
    Slots ts k → SourceSlots ts k := fun x =>
  ⟨factorMap ts x.1, ⟨x.2.val, by rw [factor_degree]; exact x.2.isLt⟩⟩

theorem slotMap_injective {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :
    Function.Injective (slotMap ts k) := by
  rintro ⟨x,u⟩ ⟨y,w⟩ h
  have hxy : x = y := factorMap_injective ts (congrArg Sigma.fst h)
  subst y
  have huw : u = w := by
    apply Fin.ext
    exact congrArg (fun z : SourceSlots ts k => z.2.val) h
  cases huw
  rfl

private theorem row_degree_sum (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    (∑ x : Fin τ.squares × Fin (τ.interior + 2), τ.edge x.1 x.2) = 4 * τ.squares := by
  rw [Fintype.sum_prod_type]
  have hr (b : Fin τ.squares) : (∑ u : Fin (τ.interior + 2), τ.edge b u) = 4 :=
    hτ b b.isLt
  simp_rw [hr]
  simp [Nat.mul_comm]

private theorem source_degreeFourRows {n : ℕ} (ts : Fin (n + 2) → DerivationTree) :
    (source ts).DegreeFourRows := by
  apply chain_degreeFourRows
  intro σ hσ
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hσ
  exact Cactus.encode_degreeFourRows _

/-- The four slots per row give an exact count, including lower-degree sectors. -/
theorem slots_card_eq {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :
    Fintype.card (Slots ts k) = Fintype.card (SourceSlots ts k) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsource :
      (∑ x : InitialWrapHermite.Factor (source ts), InitialWrapHermite.degree (source ts) k x) =
        4 * (source ts).squares + ∑ u : Fin 4, extraDegree k u := by
    rw [Fintype.sum_sum_type]
    change (∑ x : Fin (source ts).squares × Fin ((source ts).interior + 2),
      (source ts).edge x.1 x.2) + _ = _
    rw [row_degree_sum _ (source_degreeFourRows ts)]
    rfl
  have hchildren : (∑ x : Factor ts, degree ts k x) =
      4 * (∑ b : Fin (n + 2), (Cactus.encode (ts b)).squares) +
        ∑ u : Fin 4, extraDegree k u := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    change (∑ b : Fin (n + 2),
      ∑ x : Fin (Cactus.encode (ts b)).squares × Fin ((Cactus.encode (ts b)).interior + 2),
        (Cactus.encode (ts b)).edge x.1 x.2) + _ = _
    simp_rw [row_degree_sum _ (Cactus.encode_degreeFourRows _)]
    rw [← Finset.mul_sum]
    rfl
  have hsquares : (source ts).squares = ∑ b : Fin (n + 2), (Cactus.encode (ts b)).squares := by
    simp only [source, chain_squares, List.map_ofFn, List.sum_ofFn, childShapes,
      Function.comp_def]
  rw [hsource, hchildren, hsquares]

/-- A bijection of every original active slot; omitted zero incidences do not
create artificial colors or pairings. The root slots are unchanged. -/
noncomputable def activeSlotEquiv {n : ℕ} (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) :
    Slots ts k ≃ SourceSlots ts k :=
  Equiv.ofBijective (slotMap ts k)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨slotMap_injective ts k, slots_card_eq ts k⟩)

theorem activeSlotEquiv_color {n : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (x : Slots ts k) :
    (activeSlotEquiv ts k x).1 = factorMap ts x.1 := rfl

theorem activeSlotEquiv_color_eq_iff {n : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (x y : Slots ts k) :
    (activeSlotEquiv ts k x).1 = (activeSlotEquiv ts k y).1 ↔ x.1 = y.1 :=
  (factorMap_injective ts).eq_iff

theorem activeSlotEquiv_coordinate {n d m : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (a : Fin m) (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) (x : Slots ts k) :
    InitialWrapHermite.coordinate (source ts) a s c i j (activeSlotEquiv ts k x).1 =
      coordinate ts a s c i j x.1 := factor_coordinate ts a s c i j x.1

theorem activeSlotEquiv_ordinal {n : ℕ} (ts : Fin (n + 2) → DerivationTree)
    (k : Fin 5) (x : Slots ts k) :
    (activeSlotEquiv ts k x).2.val = x.2.val := rfl

end EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

end

/-! ## `mp_defect` -/

section

/-!
# The initial MP forcing and both orientations of its horizontal input

The explicit initial error keeps the two actual boundary orientations.  Its
symmetry specialization agrees exactly with the later vertical MP error;
no estimate on either error is assumed.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapTelescope MPForcedRecurrence

/-- The finite coefficient corrections and literal collision remainder at
the initial level, before requiring symmetry of its horizontal source. -/
noncomputable def generalInitialMPError (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  (1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ)) •
      τ.wrap.toShape.matrix v +
    ((γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ) / 2) •
      (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) -
    verticalContractionRemainder τ v

/-- The actual initial forcing is the preceding MP mode plus its explicit
finite-label error, retaining both source boundary orientations. -/
theorem actualStemInitialDefect_eq_general (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    actualStemInitialDefect τ v γ =
      -(γ / 2) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) +
        generalInitialMPError τ v γ := by
  unfold actualStemInitialDefect
  change τ.wrap.wrap.toShape.matrix v -
    (offdiagLiftConstraint v (τ.wrap.toShape.matrix v) -
      (1 + γ) • τ.wrap.toShape.matrix v) = _
  rw [actual_wrap_mp_recurrence_general τ v γ hm hratio]
  ext i j
  simp only [generalInitialMPError, boundaryPairCoefficient, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Once its actual source is boundary symmetric, the initial explicit
error is exactly the vertical recurrence error already used at later levels. -/
theorem generalInitialMPError_eq_of_boundarySymmetric (τ : FramedShape)
    (hτ : τ.BoundarySymmetric) {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    generalInitialMPError τ v γ = verticalMPError τ v γ := by
  have hs : (τ.toShape.matrix v)ᵀ = τ.toShape.matrix v :=
    (BipartiteShape.matrix_isSymm _ (τ.transposeIso hτ) v).eq
  rw [generalInitialMPError, hs]
  ext i j
  simp only [verticalMPError, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The symmetric initial forcing has the exact preceding coefficient -γ. -/
theorem actualStemInitialDefect_eq_symmetric (τ : FramedShape)
    (hτ : τ.BoundarySymmetric) {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hm : τ.squares + 1 ≤ m) (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    actualStemInitialDefect τ v γ =
      -γ • τ.toShape.matrix v + verticalMPError τ v γ := by
  have hs : (τ.toShape.matrix v)ᵀ = τ.toShape.matrix v :=
    (BipartiteShape.matrix_isSymm _ (τ.transposeIso hτ) v).eq
  rw [actualStemInitialDefect_eq_general τ v γ hm hratio,
    generalInitialMPError_eq_of_boundarySymmetric τ hτ v γ, hs]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end
