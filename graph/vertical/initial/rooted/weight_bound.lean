import graph.vertical.initial.row.deficit
import graph.minimal
import graph.marked.quotient_extension_encoding

/-!
# Weight bound

This module collects the following parts, each in its own section:

- `pattern`: Genuine root/source overlap patterns for initial vertical collisions
- `extensions`: Sparse excess encodings for genuine rooted patterns
- `weight_bound`: Actual normalized rooted-pattern label weights
-/

/-! ## `pattern` -/

section

/-! # Genuine root/source overlap patterns for initial vertical collisions

Source rows and circles remain injective within each original source. The
separate root row and two outer ports may coincide with source vertices.
Original Hermite factor colors are retained on their active slots.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

abbrev CircleOccurrence {K : ℕ} (τ : Fin K → FramedShape) :=
  Σ b : Fin K,Fin ((τ b).interior+2) ⊕ Fin 2

def sourceCircle {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (u : Fin ((τ b).interior+2)) : CircleOccurrence τ := ⟨b,Sum.inl u⟩

def outerCircle {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (u : Fin 2) : CircleOccurrence τ := ⟨b,Sum.inr u⟩

def rootCircle (τ : FramedShape) : Fin 4 → Fin (τ.interior+2) ⊕ Fin 2 :=
  ![Sum.inr 0,Sum.inr 1,Sum.inl τ.toShape.left,Sum.inl τ.toShape.right]

def factorCircle {K : ℕ} (τ : Fin K → FramedShape) : CopyFactor τ → CircleOccurrence τ :=
  fun x => match x.2 with
  | Sum.inl y => sourceCircle τ x.1 y.2
  | Sum.inr u => ⟨x.1,rootCircle (τ x.1) u⟩

def circleLabel {K d : ℕ} (τ : Fin K → FramedShape)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d) :
    CircleOccurrence τ → Fin d := fun x => match x.2 with
  | Sum.inl u => c x.1 u
  | Sum.inr u => ![i x.1,j x.1] u

theorem circleLabel_factorCircle {K d m : ℕ} (τ : Fin K → FramedShape)
    (a : Fin K → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (x : CopyFactor τ) :
    circleLabel τ c i j (factorCircle τ x)=(copyCoordinate τ a s c i j x).2 := by
  rcases x with ⟨b,x⟩
  cases x with
  | inl x => rfl
  | inr u => fin_cases u <;> rfl

/-- Unlike an overlap pattern on the whole wrapped shape, the root is not
required to be distinct from the source. Both outer entry ports are retained. -/
structure Pattern {K : ℕ} (τ : Fin K → FramedShape) where
  square : Setoid (RowOccurrence τ)
  circle : Setoid (CircleOccurrence τ)
  source_square_injective : ∀ b u v,
    square.r (Sum.inl ⟨b,u⟩) (Sum.inl ⟨b,v⟩) → u=v
  source_circle_injective : ∀ b u v,
    circle.r (sourceCircle τ b u) (sourceCircle τ b v) → u=v
  outer_distinct : ∀ b,¬circle.r (outerCircle τ b 0) (outerCircle τ b 1)
  trace_boundary : ∀ b,circle.r (outerCircle τ b 1) (outerCircle τ (nextIndex b) 0)

theorem Pattern.ext {K : ℕ} {τ : Fin K → FramedShape} {p q : Pattern τ}
    (hs : p.square=q.square) (hc : p.circle=q.circle) : p=q := by
  cases p
  cases q
  cases hs
  cases hc
  rfl

private instance finiteSetoidRooted (α : Type*) [Finite α] : Finite (Setoid α) := by
  apply Finite.of_injective (fun s : Setoid α => s.r)
  intro s t h
  cases s
  cases t
  cases h
  rfl

private instance finitePattern {K : ℕ} (τ : Fin K → FramedShape) : Finite (Pattern τ) := by
  apply Finite.of_injective (fun p : Pattern τ => (p.square,p.circle))
  intro p q h
  exact Pattern.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance {K : ℕ} (τ : Fin K → FramedShape) : Fintype (Pattern τ) :=
  Fintype.ofFinite _

def actualPattern {K d m : ℕ} (τ : Fin K → FramedShape) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (hij : ∀ b,i b ≠ j b) (htrace : ∀ b,j b=i (nextIndex b)) : Pattern τ where
  square := Setoid.ker (sampleRowLabel τ a s)
  circle := Setoid.ker (circleLabel τ c i j)
  source_square_injective b _ _ h := (s b).injective h
  source_circle_injective b _ _ h := (c b).injective h
  outer_distinct b := hij b
  trace_boundary b := htrace b

/-- Active Hermite factors retain their exact original color. Coordinate
classes only constrain mate endpoints; they do not merge factor colors. -/
def coordinateClass {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (x : CopyFactor τ) : Quotient p.square × Quotient p.circle :=
  (Quotient.mk p.square (factorRow τ x),Quotient.mk p.circle (factorCircle τ x))

abbrev Pairing {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) :=
  {P : Wick.Pairing (fun x : GlobalSlots (copyDegree τ k) => x.1) //
    Wick.PreservesPartition (fun x : GlobalSlots (copyDegree τ k) => coordinateClass p x.1) P}

/-- Every numerical-coordinate mate supplies the actual structural pairing
on the same original slots and with the same original permutation. -/
def actualPairing {K d m : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (a : Fin K → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (hij : ∀ b,i b ≠ j b) (htrace : ∀ b,j b=i (nextIndex b))
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j)) :
    Pairing (actualPattern τ a s c i j hij htrace) k := by
  refine ⟨W.val,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    change sampleRowLabel τ a s (factorRow τ (W.val.val x).1)=
      sampleRowLabel τ a s (factorRow τ x.1)
    rw [sampleRowLabel_factorRow τ a s c i j,sampleRowLabel_factorRow τ a s c i j]
    exact congrArg Prod.fst (W.property x)
  · apply Quotient.sound
    change circleLabel τ c i j (factorCircle τ (W.val.val x).1)=
      circleLabel τ c i j (factorCircle τ x.1)
    rw [circleLabel_factorCircle τ a s,circleLabel_factorCircle τ a s]
    exact congrArg Prod.snd (W.property x)

noncomputable def dimensionDeficit {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) : ℤ :=
  1+2*(∑ b : Fin K,((τ b).squares+1) : ℕ)-
    2*(Nat.card (Quotient p.square) : ℤ)-(Nat.card (Quotient p.circle) : ℤ)

noncomputable def weightedClassLoss {K : ℕ} {τ : Fin K → FramedShape}
    (p0 p : Pattern τ) : ℕ :=
  2*(Nat.card (Quotient p0.square)-Nat.card (Quotient p.square))+
    (Nat.card (Quotient p0.circle)-Nat.card (Quotient p.circle))

/-- Extra identifications increase the effective Gaussian dimension deficit
by exactly their row-weighted class loss. This asserts no marked gap. -/
theorem dimensionDeficit_sub_eq_weightedClassLoss {K : ℕ} {τ : Fin K → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    dimensionDeficit p-dimensionDeficit p0=(weightedClassLoss p0 p : ℤ) := by
  have hS := MinimalMarkedWick.quotient_card_antitone hs
  have hC := MinimalMarkedWick.quotient_card_antitone hc
  unfold dimensionDeficit weightedClassLoss
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hS,Nat.cast_sub hC]
  ring

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `extensions` -/

section

/-! # Sparse excess encodings for genuine rooted patterns

Only identifications above a fixed rooted pattern are encoded. The same
sparse anchor record recovers both rooted setoids while preserving the
original source-injectivity and outer-port record fields.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof

noncomputable local instance rootedExtensionQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PooledClass {k : ℕ} {τ : Fin k → FramedShape} (p : Pattern τ) :=
  Quotient p.square ⊕ Quotient p.circle

noncomputable def extraClassLoss {k : ℕ} {τ : Fin k → FramedShape}
    (p0 p : Pattern τ) : ℕ :=
  (Nat.card (Quotient p0.square)-Nat.card (Quotient p.square))+
    (Nat.card (Quotient p0.circle)-Nat.card (Quotient p.circle))

def pooledProjection {k : ℕ} {τ : Fin k → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    PooledClass p0 → PooledClass p :=
  Sum.map (MinimalMarkedWick.quotientProjection hs) (MinimalMarkedWick.quotientProjection hc)

theorem pooledProjection_surjective {k : ℕ} {τ : Fin k → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    Function.Surjective (pooledProjection p0 p hs hc) := by
  intro q
  cases q with
  | inl q =>
      obtain ⟨a,rfl⟩ := MinimalMarkedWick.quotientProjection_surjective hs q
      exact ⟨Sum.inl a,rfl⟩
  | inr q =>
      obtain ⟨a,rfl⟩ := MinimalMarkedWick.quotientProjection_surjective hc q
      exact ⟨Sum.inr a,rfl⟩

theorem pooled_class_loss_eq {k : ℕ} {τ : Fin k → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass p)=extraClassLoss p0 p := by
  have hS := MinimalMarkedWick.quotient_card_antitone hs
  have hC := MinimalMarkedWick.quotient_card_antitone hc
  unfold extraClassLoss
  simp only [PooledClass,Nat.card_sum]
  omega

theorem extraClassLoss_le_weightedClassLoss {k : ℕ} {τ : Fin k → FramedShape}
    (p0 p : Pattern τ) : extraClassLoss p0 p ≤ weightedClassLoss p0 p := by
  unfold extraClassLoss weightedClassLoss
  omega

abbrev BoundedPatternExtensions {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) :=
  {p : Pattern τ //
    p0.square ≤ p.square ∧ p0.circle ≤ p.circle ∧ weightedClassLoss p0 p ≤ e}

theorem extension_projection_loss_le {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass P.val) ≤ e :=
  (pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1).le.trans
    ((extraClassLoss_le_weightedClassLoss p0 P.val).trans P.property.2.2)

/-- The support is stored once, together with its actual pooled class anchors. -/
noncomputable def extensionRecord {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    SparseAnchorRecord (PooledClass p0) e :=
  ExcessAnchors.record (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)

/-- The pointer support has exactly the extra unweighted class loss. -/
theorem extensionRecord_support_card {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    (extensionRecord p0 e P).1.val.card=extraClassLoss p0 P.val := by
  change (ExcessAnchors.support
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)).card = _
  rw [ExcessAnchors.support_card]
  exact pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1

/-- All original square relations are read from the sparse pooled record. -/
theorem square_rel_iff_extensionRecord {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : InitialWrapSurvival.RowOccurrence τ) :
    P.val.square.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inl (Quotient.mk p0.square a)) (Sum.inl (Quotient.mk p0.square b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.square b))) ↔
    (Sum.inl (Quotient.mk P.val.square a) : PooledClass P.val)=
      Sum.inl (Quotient.mk P.val.square b) at hh
  simpa only [Sum.inl.injEq,Quotient.eq] using hh.symm

/-- All original circle relations are read from the same sparse record. -/
theorem circle_rel_iff_extensionRecord {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : CircleOccurrence τ) :
    P.val.circle.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inr (Quotient.mk p0.circle a)) (Sum.inr (Quotient.mk p0.circle b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.circle b))) ↔
    (Sum.inr (Quotient.mk P.val.circle a) : PooledClass P.val)=
      Sum.inr (Quotient.mk P.val.circle b) at hh
  simpa only [Sum.inr.injEq,Quotient.eq] using hh.symm

theorem extensionRecord_injective {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) : Function.Injective (extensionRecord p0 e) := by
  intro P Q hrecord
  apply Subtype.ext
  apply Pattern.ext
  · apply Setoid.ext
    intro a b
    rw [square_rel_iff_extensionRecord p0 e P,square_rel_iff_extensionRecord p0 e Q,hrecord]
  · apply Setoid.ext
    intro a b
    rw [circle_rel_iff_extensionRecord p0 e P,circle_rel_iff_extensionRecord p0 e Q,hrecord]

/-- The exact count concerns only extensions of the fixed genuine p0. -/
theorem boundedPatternExtensions_natCard_le {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤
      (e+1)*(max 1 (Nat.card (PooledClass p0)))^(2*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := sparseAnchorRecord_natCard_le (PooledClass p0) e

noncomputable def occurrencePool {k : ℕ} (τ : Fin k → FramedShape) : ℕ :=
  Nat.card (InitialWrapSurvival.RowOccurrence τ)+Nat.card (CircleOccurrence τ)

theorem pooledClass_card_le_occurrencePool {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) : Nat.card (PooledClass p0) ≤ occurrencePool τ := by
  have hS := Nat.card_le_card_of_surjective
    (Quotient.mk p0.square) (Quotient.mk_surjective (s := p0.square))
  have hC := Nat.card_le_card_of_surjective
    (Quotient.mk p0.circle) (Quotient.mk_surjective (s := p0.circle))
  simpa only [PooledClass,Nat.card_sum,occurrencePool] using Nat.add_le_add hS hC

/-- In the original occurrence pool, polynomial degree three per weighted
excess unit suffices, independently of the amount of baseline marked data. -/
theorem boundedPatternExtensions_natCard_le_pool {k : ℕ} {τ : Fin k → FramedShape}
    (p0 : Pattern τ) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤ (max 2 (occurrencePool τ))^(3*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := ExcessAnchors.sparseAnchorRecord_natCard_le_pool (PooledClass p0) e
      (occurrencePool τ) (pooledClass_card_le_occurrencePool p0)

/-- The actual rooted occurrence alphabet adds one root square and two
outer entry circles to each original source's vertex alphabet. -/
theorem occurrencePool_eq_sum {K : ℕ} (τ : Fin K → FramedShape) :
    occurrencePool τ=∑ b : Fin K,((τ b).squares+((τ b).interior+2)+3) := by
  simp only [occurrencePool,InitialWrapSurvival.RowOccurrence,CircleOccurrence,
    Nat.card_sum,Nat.card_sigma,Nat.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

/-- This budget concerns the literal source vertices, before adding the
separate root and outer ports. -/
theorem occurrencePool_le_source_vertex_budget {K Dv : ℕ} (τ : Fin K → FramedShape)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2) ≤ Dv) :
    occurrencePool τ ≤ K*(Dv+3) := by
  rw [occurrencePool_eq_sum]
  calc
    _ ≤ ∑ _b : Fin K,(Dv+3) := Finset.sum_le_sum (fun b _ => by
      have hb := hbudget b
      omega)
    _ = K*(Dv+3) := by simp

/-- Degree three in the original rooted occurrence pool per literal
weighted excess unit; no marked deficit lower bound is assumed. -/
theorem boundedPatternExtensions_natCard_le_source_budget {K Dv : ℕ}
    {τ : Fin K → FramedShape} (p0 : Pattern τ) (e : ℕ)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2) ≤ Dv) :
    Nat.card (BoundedPatternExtensions p0 e) ≤ (max 2 (K*(Dv+3)))^(3*e) :=
  (boundedPatternExtensions_natCard_le_pool p0 e).trans
    (Nat.pow_le_pow_left (max_le_max_left 2
      (occurrencePool_le_source_vertex_budget τ hbudget)) (3*e))

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `weight_bound` -/

section

/-! # Actual normalized rooted-pattern label weights

The two injective class-label multiplicities are bounded by powers of their
literal label pools. Exact dimension arithmetic then retains the signed
integer deficit; no lower bound on this deficit is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- Exact Gaussian normalization for the actual rooted row/circle class
counts, retaining a possibly negative integer dimension deficit. -/
theorem normalized_class_powers_identity {K d m : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hd : 0 < d) :
    (m : ℝ)^Nat.card (Quotient p.square) * (d : ℝ)^Nat.card (Quotient p.circle) *
        (d : ℝ)⁻¹^(2*(∑ b : Fin K,((τ b).squares+1))) =
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(1-dimensionDeficit p) := by
  let R := Nat.card (Quotient p.square)
  let C := Nat.card (Quotient p.circle)
  let S := ∑ b : Fin K,((τ b).squares+1)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hmd : (m : ℝ)=((m : ℝ)/(d : ℝ)^2)*(d : ℝ)^2 :=
    (div_mul_cancel₀ (m : ℝ) (pow_ne_zero 2 hdR)).symm
  have hexp : (1-dimensionDeficit p : ℤ)=
      ((2*R+C : ℕ) : ℤ)-((2*S : ℕ) : ℤ) := by
    dsimp only [dimensionDeficit,R,C,S]
    push_cast
    ring
  change (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*S)=
    ((m : ℝ)/(d : ℝ)^2)^R*(d : ℝ)^(1-dimensionDeficit p)
  rw [hexp,zpow_natCast_sub_natCast₀ hdR]
  calc
    (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*S) =
        ((m : ℝ)/(d : ℝ)^2)^R*((d : ℝ)^(2*R+C)/(d : ℝ)^(2*S)) := by
      conv_lhs => rw [hmd,mul_pow,←pow_mul]
      rw [pow_add]
      simp only [div_eq_mul_inv,inv_pow]
      ring
    _ = _ := rfl

/-- Falling-factorial class labels are bounded by their exact deficit
normalization, including when one label pool is too small. -/
theorem normalized_label_weight_le_ratio {K d m : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hd : 0 < d) :
    (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
        (d : ℝ)⁻¹^(2*(∑ b : Fin K,((τ b).squares+1))) ≤
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(1-dimensionDeficit p) := by
  have hlabels :
      (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
          (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) ≤
        (m : ℝ)^Nat.card (Quotient p.square) * (d : ℝ)^Nat.card (Quotient p.circle) := by
    exact mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow m (Nat.card (Quotient p.square)))
      (by exact_mod_cast Nat.descFactorial_le_pow d (Nat.card (Quotient p.circle)))
      (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hlabels (by positivity)).trans_eq
    (normalized_class_powers_identity p hd)

/-- At aspect ratio `m/d²=γ/2`, each true rooted-pattern label weight has
precisely its sample-class ratio and its signed dimension power. -/
theorem normalized_label_weight_le_gamma {K d m : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hd : 0 < d) (γ : ℝ)
    (hγ : (m : ℝ)/(d : ℝ)^2=γ/2) :
    (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
        (d : ℝ)⁻¹^(2*(∑ b : Fin K,((τ b).squares+1))) ≤
      (γ/2)^Nat.card (Quotient p.square) * (d : ℝ)^(1-dimensionDeficit p) := by
  simpa only [hγ] using normalized_label_weight_le_ratio (m := m) p hd

/-- A subunit aspect ratio allows the sample-class factor to be dropped.
The signed deficit remains unrestricted. -/
theorem normalized_label_weight_le_dimension_power {K d m : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hd : 0 < d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hγ : (m : ℝ)/(d : ℝ)^2=γ/2) :
    (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
        (d : ℝ)⁻¹^(2*(∑ b : Fin K,((τ b).squares+1))) ≤
      (d : ℝ)^(1-dimensionDeficit p) := by
  have hpow : (γ/2)^Nat.card (Quotient p.square) ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith)
  have hbound := mul_le_mul_of_nonneg_right hpow
    (zpow_nonneg (Nat.cast_nonneg d) (1-dimensionDeficit p))
  exact (normalized_label_weight_le_gamma p hd γ hγ).trans
    (by simpa only [one_mul] using hbound)

end EllipsoidFitting.Graph.InitialRootedWick

end
