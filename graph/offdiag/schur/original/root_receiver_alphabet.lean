import graph.vertical.root.pair.reduced_continuation_charge
import graph.vertical.offdiag.actual_witness
import Mathlib.Algebra.BigOperators.Pi
import graph.offdiag.schur.root.h2_angular_receiver

/-!
# Root receiver alphabet

This module collects the following parts, each in its own section:

- `source_sample_opening`
- `root_receiver_alphabet`: For an actual original horizontal source, an output-root entering mate has an alphabet depending only on its original Hermite source rows and copy count. Free Gram length never enters this alphabet.
-/

/-! ## `source_sample_opening` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick.OriginalSourceOpening
open CompressedLiftGram ProperRecursion WrapProductBridge

variable {d m : ℕ}

private theorem source_double_sum_fintype_transport {A B V : Type*} [AddCommMonoid V]
    {FA GA : Fintype A} {FB GB : Fintype B} (f : A → B → V) (t : V)
    (h : t=∑a∈@Finset.univ A FA,∑b∈@Finset.univ B FB,f a b) :
    t=∑a∈@Finset.univ A GA,∑b∈@Finset.univ B GB,f a b := by
  have ha : FA=GA := Subsingleton.elim _ _
  have hb : FB=GB := Subsingleton.elim _ _
  cases ha
  cases hb
  exact h

/-- This is the actual head/tail embedding bijection; the tail is the
unchanged original source sample labeling. -/
private def sourceHeadTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n+1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0, Fin.Embedding.tail S, by
    rintro ⟨b, hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ)+1=0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b <;> rfl
  right_inv p := by
    rcases p with ⟨a,s,hs⟩
    rfl

private theorem source_sum_head_tail {n : ℕ} {α V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] (F : α → (Fin n ↪ α) → V) :
    (∑ S : Fin (n+1) ↪ α, F (S 0) (Fin.Embedding.tail S))=
      ∑ a : α, ∑ s : Fin n ↪ α,
        if a ∉ Set.range s then F a s else 0 := by
  calc
    _=∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s},
        F p.1 p.2.val := by
      apply Fintype.sum_equiv (sourceHeadTailEquiv n α)
      intro S
      rfl
    _=∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s},
        F a s.val := by rw [Fintype.sum_sigma]
    _=_ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _=∑ s ∈ Finset.univ.filter (fun s : Fin n ↪ α => a ∉ Set.range s),
            F a s := by
          exact (Finset.sum_subtype _ (by intro s; simp) _).symm
        _=_ := by rw [Finset.sum_filter]

/-- The original source column with its two actual boundary coordinates. -/
noncomputable def sourceColumnScalar (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  v a (c 0)*v a (c 1)*τ.toShape.labelingWeight v s c

noncomputable def sourceFreshSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) : ℝ :=
  ∑ s : Fin τ.squares ↪ Fin m,
    if a ∉ Set.range s then
      ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c
    else 0

noncomputable def sourceOccupiedSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) : ℝ :=
  ∑ s : Fin τ.squares ↪ Fin m,
    if a ∈ Set.range s then
      ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c
    else 0

/-- The fresh ROOT-PAIR sample vector is identified before applying any
matrix lift. This is stronger than equality of the offdiagonal lifts. -/
theorem rootPairFreshSampleWeight_eq_sourceFresh (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootPairFreshSampleWeight τ v=sourceFreshSampleWeight τ v := by
  change (∑ S : Fin (τ.squares+1) ↪ Fin m,
    (∑ c : Fin (τ.interior+2) ↪ Fin d,
      sourceColumnScalar τ v (S 0) (Fin.Embedding.tail S) c) • Pi.single (S 0) 1)=_
  calc
    _=∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        if a ∉ Set.range s then
          (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a 1
        else 0 := by
      exact source_sum_head_tail
        (fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) =>
          (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a (1 : ℝ))
    _=∑ a : Fin m, sourceFreshSampleWeight τ v a • Pi.single a 1 := by
      apply Finset.sum_congr rfl
      intro a _
      unfold sourceFreshSampleWeight
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : a ∉ Set.range s <;> simp [ha]
    _=_ := (pi_eq_sum_univ' (sourceFreshSampleWeight τ v)).symm

/-- Pointwise source opening. Occupied samples are retained exactly; all
original coordinate collisions and source Hermite factors remain literal. -/
theorem constraint_source_sample_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    constraintMap v (τ.toShape.matrix v) a=
      rootPairFreshSampleWeight τ v a+sourceOccupiedSampleWeight τ v a := by
  have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := by
    apply Fin.ext
    rfl
  have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
    apply Fin.ext
    change 1=1%(τ.interior+2)
    rw [Nat.mod_eq_of_lt (by omega : 1 < τ.interior+2)]
  have hfull : constraintMap v (τ.toShape.matrix v) a=
      ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c := by
    have hh:=constraint_graph_labeling_sum τ.toShape v a
    simp only [hl,hr] at hh
    exact source_double_sum_fintype_transport
      (fun (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) =>
        sourceColumnScalar τ v a s c) _ hh
  rw [hfull,rootPairFreshSampleWeight_eq_sourceFresh]
  unfold sourceFreshSampleWeight sourceOccupiedSampleWeight
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ha : a ∈ Set.range s <;> simp [ha]

/-- The requested SAMPLE VECTOR identity, valid even when d=0 or m=0. -/
theorem constraint_source_vector_opening (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    constraintMap v (τ.toShape.matrix v)=
      rootPairFreshSampleWeight τ v+sourceOccupiedSampleWeight τ v := by
  funext a
  exact constraint_source_sample_opening τ v a

/-- Each occupied head has exactly its original source-square address.
The source embedding supplies this bijection; no label-cardinality bound
or new physical/source injectivity is assumed. -/
private theorem source_sum_occupied {n : ℕ} {α V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] (s : Fin n ↪ α) (F : α → V) :
    (∑ a : α, if a ∈ Set.range s then F a else 0)=∑ t : Fin n, F (s t) := by
  symm
  calc
    _=∑ a : Set.range s, F a.val := by
      apply Fintype.sum_equiv (Equiv.ofInjective s s.injective)
      intro t
      rfl
    _=∑ a ∈ Finset.univ.filter (fun a : α => a ∈ Set.range s), F a := by
      exact (Finset.sum_subtype _ (by intro a; simp) _).symm
    _=_ := by rw [Finset.sum_filter]

/-- A completely explicit opening of the occupied vector at the SAME
original source row t. The same circle labeling c is used throughout. -/
theorem sourceOccupiedSampleWeight_eq_original_rows (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    sourceOccupiedSampleWeight τ v=
      ∑ s : Fin τ.squares ↪ Fin m, ∑ t : Fin τ.squares,
        (∑ c : Fin (τ.interior+2) ↪ Fin d,
          sourceColumnScalar τ v (s t) s c) • Pi.single (s t) 1 := by
  have hocc (s : Fin τ.squares ↪ Fin m) :
      (∑ a : Fin m, if a ∈ Set.range s then
        (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a (1 : ℝ)
        else 0)=
      ∑ t : Fin τ.squares,
        (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v (s t) s c) • Pi.single (s t) (1 : ℝ) := by
    convert source_sum_occupied (n:=τ.squares) (α:=Fin m) (V:=Fin m → ℝ) s
      (fun (a : Fin m) =>
        (∑ c : Fin (τ.interior+2) ↪ Fin d, sourceColumnScalar τ v a s c) • Pi.single a (1 : ℝ)) using 0
  calc
    _=∑ a : Fin m, sourceOccupiedSampleWeight τ v a • Pi.single a 1 :=
      pi_eq_sum_univ' _
    _=∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        if a ∈ Set.range s then
          (∑ c : Fin (τ.interior+2) ↪ Fin d,
            sourceColumnScalar τ v a s c) • Pi.single a 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      unfold sourceOccupiedSampleWeight
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : a ∈ Set.range s <;> simp [ha]
    _=∑ s : Fin τ.squares ↪ Fin m, ∑ a : Fin m,
        if a ∈ Set.range s then
          (∑ c : Fin (τ.interior+2) ↪ Fin d,
            sourceColumnScalar τ v a s c) • Pi.single a 1 else 0 :=
      Finset.sum_comm
    _=_ := by
      exact Finset.sum_congr rfl (fun s _ => hocc s)

/-- Every original coefficient is retained before any sample operator,
Wick expansion, projection, or absolute value. -/
theorem constraint_evaluateFramed_source_opening (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    constraintMap v (evaluateFramed v H)=
      (∑ τ ∈ H.support, H τ • rootPairFreshSampleWeight τ v)+
      ∑ τ ∈ H.support, H τ • sourceOccupiedSampleWeight τ v := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,constraint_source_vector_opening,smul_add,
    Finset.sum_add_distrib]

/-- Exact finite polynomial transport on the ORIGINAL source combination;
the caller's polynomial and cutoff are unchanged. -/
theorem polynomial_original_source_opening (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    (aeval (offdiagGram v) p)*ᵥconstraintMap v (evaluateFramed v H)=
      (∑ τ ∈ H.support, H τ •
        ((aeval (offdiagGram v) p)*ᵥrootPairFreshSampleWeight τ v))+
      ∑ τ ∈ H.support, H τ •
        ((aeval (offdiagGram v) p)*ᵥsourceOccupiedSampleWeight τ v) := by
  have h:=congrArg (fun w : Fin m → ℝ => (aeval (offdiagGram v) p)*ᵥw)
    (constraint_evaluateFramed_source_opening H v)
  simpa only [Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul] using h

/-- Polynomiality is proved on the literal original Hermite labeling. -/
theorem sourceColumnScalar_isPolyFn (τ : FramedShape) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sourceColumnScalar τ v a s c) := by
  exact ((IsPolyFn.coord a (c 0)).mul (IsPolyFn.coord a (c 1))).mul
    (τ.toShape.labelingWeight_isPolyFn s c)

theorem sourceFreshSampleWeight_isPolyFn (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sourceFreshSampleWeight τ v a) := by
  unfold sourceFreshSampleWeight
  apply IsPolyFn.sum
  intro s _
  by_cases ha : a ∉ Set.range s
  · simp only [ite_eq_left ha]
    exact IsPolyFn.sum _ (fun c _ => sourceColumnScalar_isPolyFn τ a s c)
  · simp only [ite_eq_right ha]
    exact IsPolyFn.const 0

theorem sourceOccupiedSampleWeight_isPolyFn (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sourceOccupiedSampleWeight τ v a) := by
  unfold sourceOccupiedSampleWeight
  apply IsPolyFn.sum
  intro s _
  by_cases ha : a ∈ Set.range s
  · simp only [ite_eq_left ha]
    exact IsPolyFn.sum _ (fun c _ => sourceColumnScalar_isPolyFn τ a s c)
  · simp only [ite_eq_right ha]
    exact IsPolyFn.const 0

theorem rootPairFreshSampleWeight_isPolyFn (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rootPairFreshSampleWeight τ v a) := by
  simpa only [rootPairFreshSampleWeight_eq_sourceFresh] using
    (sourceFreshSampleWeight_isPolyFn (d:=d) τ a)

end EllipsoidFitting.Graph.VerticalRootPairWick.OriginalSourceOpening

end

/-! ## `root_receiver_alphabet` -/

section

/-! For an actual original horizontal source, an output-root entering
mate has an alphabet depending only on its original Hermite source rows
and copy count. Free Gram length never enters this alphabet. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

abbrev OriginalRootReceiverAddress (σ : I→ FramedShape):=
  (Σb : I,Fin (σ b).squares×Fin 4) ⊕ (I×Fin 2)

/-- A literal original Hermite row has exactly four Gaussian slots. -/
noncomputable def originalSourceRowPortEquiv (σ : FramedShape)
    (hσ : ProperHorizontalShape σ) (q : Fin σ.squares) :
    Fin 4 ≃ VerticalRootPairGramWick.SourceRowSlots σ q:=
  Fintype.equivOfCardEq (by
    simp only [VerticalRootPairGramWick.SourceRowSlots,Fintype.card_sigma,Fintype.card_fin]
    exact (degreeFourRows_of_horizontalShape hσ q q.isLt).symm)

noncomputable def originalRootReceiverSlot (σ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (σ b)) :
    OriginalRootReceiverAddress σ→ GlobalSlots (sectorDegree σ l (fun _=>0))
  | .inl ⟨b,(q,p)⟩=>sourceRawSlot σ l (fun _=>0) b q
      (originalSourceRowPortEquiv (σ b) (hshape b) q p)
  | .inr (b,p)=>rootCircleSlot σ l (fun _=>0) b p

 theorem originalRootReceiverAddress_card (σ : I→ FramedShape) :
    Nat.card (OriginalRootReceiverAddress σ)=4*(∑b : I,(σ b).squares)+2*Nat.card I:=by
  simp only [OriginalRootReceiverAddress,Nat.card_sum,Nat.card_sigma,Nat.card_prod,Nat.card_fin]
  rw [Finset.mul_sum]
  simp only [Nat.mul_comm]

 theorem originalRootReceiverSlot_covers_degree_two
    (σ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (σ b))
    (y : GlobalSlots (sectorDegree σ l (fun _=>0)))
    (hy : sectorDegree σ l (fun _=>0) y.1=2) :
    ∃a : OriginalRootReceiverAddress σ,originalRootReceiverSlot σ l hshape a=y:=by
  rcases sectorDegree_two_cases σ l y.1 hy with
    ⟨b,q,c,hf,h2⟩ | ⟨b,hf⟩
  · have hr : factorRow σ l y.1=.inl ⟨b,q⟩:=by
      rw [hf]
      rfl
    obtain ⟨a,ha⟩:=sourceRawSlot_covers σ l (fun _=>0) b q ⟨y,hr⟩
    change sourceRawSlot σ l (fun _=>0) b q a=y at ha
    refine ⟨.inl ⟨b,(q,(originalSourceRowPortEquiv (σ b) (hshape b) q).symm a)⟩,?_⟩
    change sourceRawSlot σ l (fun _=>0) b q
      (originalSourceRowPortEquiv (σ b) (hshape b) q
        ((originalSourceRowPortEquiv (σ b) (hshape b) q).symm a))=y
    rw [Equiv.apply_symm_apply]
    exact ha
  · obtain ⟨p,hp⟩:=rootCircleSlot_covers σ l (fun _=>0) b y (by rw [hf];rfl)
    exact ⟨.inr (b,p),hp⟩

 theorem outputRoot_mate_has_original_address {d m : ℕ}
    (σ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (σ b).squares ↪ Fin m)
    (C : ∀b,Fin ((σ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing σ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (σ b))
    (hD : ∀b e,(D b e).1≠(D b e).2) (b : I)
    (hn : outputRowEndpointSlot σ l b 0 0∉largePairSlots
      (rawSlotMatching σ l (fun _=>0) W.val) (sourceAngularMatching σ l hshape)) :
    ∃a : OriginalRootReceiverAddress σ,originalRootReceiverSlot σ l hshape a=
      W.val.val (outputRowEndpointSlot σ l b 0 0):=
  originalRootReceiverSlot_covers_degree_two σ l hshape _
    (outputRoot_mate_degree_two_of_not_large σ l S C A D X hshape hD W b hn)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
