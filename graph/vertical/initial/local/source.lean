import graph.vertical.initial.structural_inflation
import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.local.separator_geometry
import graph.vertical.initial.rooted.trace_directions

/-!
# Source

This module collects the following parts, each in its own section:

- `source_slots`: The genuine two-slot fiber above an original source circle
- `source_slots_card`: Every physical source circle has exactly two retained local slots
- `source_mates`: Actual mate exclusion on a mixed physical source circle
-/

/-! ## `source_slots` -/

section

/-! # The genuine two-slot fiber above an original source circle

Old source slots are retained separately from the root h1 at either source
endpoint. This is a physical source-circle fiber; numerical outer collisions
are not folded into its factor colors.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev LocalSourceSlots (σ : FramedShape) (e : Fin (σ.interior+2)) :=
  SourceCircleSlots σ e ⊕ {u : Fin 4 // rootCircle σ u=Sum.inl e}

theorem rootDegree_eq_one (k : Fin 5) (hk : k=0 ∨ k=4) (u : Fin 4) :
    extraDegree k u=1 := by
  rcases hk with rfl | rfl <;> simp [extraDegree]

def localSourceSlot {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (b : Fin K) (hk : k b=0 ∨ k b=4) (e : Fin ((τ b).interior+2)) :
    LocalSourceSlots (τ b) e → GlobalSlots (copyDegree τ k)
  | Sum.inl x => sourceCircleSlot τ k b e x
  | Sum.inr u => rootSlot τ k b u.val ⟨0,by rw [rootDegree_eq_one (k b) hk u.val];decide⟩

@[simp] theorem localSourceSlot_copy {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    (localSourceSlot τ k b hk e x).1.1=b := by
  cases x <;> rfl

theorem localSourceSlot_circle {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    factorCircle τ (localSourceSlot τ k b hk e x).1=sourceCircle τ b e := by
  cases x with
  | inl x => rfl
  | inr u => exact congrArg (Sigma.mk b) u.property

theorem localSourceSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2)) :
    Function.Injective (localSourceSlot τ k b hk e) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (sourceCircleSlot_injective τ k b e h)
    | inr y =>
      have hh := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
      cases hh
  | inr x =>
    cases y with
    | inl y =>
      have hh := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
      cases hh
    | inr y =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2)

def wrapRowOccurrence {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    Fin (τ b).wrap.squares → RowOccurrence τ :=
  Fin.cases (Sum.inr b) (fun q => Sum.inl ⟨b,q⟩)

def wrapCircleOccurrence {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    Fin (τ b).wrap.toShape.circles → CircleOccurrence τ :=
  Fin.cases (outerCircle τ b 0)
    (Fin.cases (outerCircle τ b 1) (fun e => sourceCircle τ b e))

@[simp] theorem wrapRowOccurrence_source {K : ℕ}
    (τ : Fin K → FramedShape) (b : Fin K) (q : Fin (τ b).squares) :
    wrapRowOccurrence τ b ((τ b).wrapEmbedding.square q)=Sum.inl ⟨b,q⟩ := rfl

@[simp] theorem wrapCircleOccurrence_source {K : ℕ}
    (τ : Fin K → FramedShape) (b : Fin K) (e : Fin ((τ b).interior+2)) :
    wrapCircleOccurrence τ b ((τ b).wrapEmbedding.circle e)=sourceCircle τ b e := rfl

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `source_slots_card` -/

section

/-! # Every physical source circle has exactly two retained local slots

Horizontal source endpoints have one old incidence and one wrap endpoint
factor. Internal source circles have two old incidences and no wrap factor.
All original factor addresses are retained in this exact cardinality.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem sourceCircleSlots_card_column (σ : FramedShape) (e : Fin (σ.interior+2)) :
    Fintype.card (SourceCircleSlots σ e)=σ.column e := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold FramedShape.column
  apply Finset.sum_congr rfl
  intro q _
  simp [FramedShape.value,q.isLt,e.isLt]

private theorem rootSourceFiber_card (σ : FramedShape) (e : Fin (σ.interior+2)) :
    Nat.card {u : Fin 4 // rootCircle σ u=Sum.inl e}=
      if e.val<2 then 1 else 0 := by
  classical
  by_cases he : e.val<2
  · rw [ite_eq_left he]
    have hcases : e=σ.toShape.left ∨ e=σ.toShape.right := by
      have hv : e.val=0 ∨ e.val=1 := by omega
      exact hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases hcases with h | h
    · subst e
      have hchar (u : Fin 4) : rootCircle σ u=Sum.inl σ.toShape.left ↔ u=2 := by
        fin_cases u <;> simp [rootCircle]
        intro h
        exact (Ne.symm σ.boundary_distinct) (Sum.inl.inj h)
      calc
        _ = Nat.card {u : Fin 4 // u=2} :=
          Nat.card_congr (Equiv.subtypeEquivRight hchar)
        _ = 1 := by simp [Nat.card_eq_fintype_card]
    · subst e
      have hchar (u : Fin 4) : rootCircle σ u=Sum.inl σ.toShape.right ↔ u=3 := by
        fin_cases u <;> simp [rootCircle]
        intro h
        exact σ.boundary_distinct (Sum.inl.inj h)
      calc
        _ = Nat.card {u : Fin 4 // u=3} :=
          Nat.card_congr (Equiv.subtypeEquivRight hchar)
        _ = 1 := by simp [Nat.card_eq_fintype_card]
  · rw [ite_eq_right he]
    have hL : σ.toShape.left ≠ e := by
      intro h
      have hv := congrArg Fin.val h
      change 0=e.val at hv
      omega
    have hR : σ.toShape.right ≠ e := by
      intro h
      have hv := congrArg Fin.val h
      change 1=e.val at hv
      omega
    have hchar (u : Fin 4) : rootCircle σ u=Sum.inl e ↔ False := by
      fin_cases u <;> simp [rootCircle]
      · intro h
        exact hL (Sum.inl.inj h)
      · intro h
        exact hR (Sum.inl.inj h)
    calc
      _ = Nat.card {u : Fin 4 // False} :=
        Nat.card_congr (Equiv.subtypeEquivRight hchar)
      _ = 0 := by simp

/-- Two literal local slots per source circle, including the wrap's own
endpoint factors, follow from the genuine horizontal regular-column rule. -/
theorem localSourceSlots_card_of_regular (σ : FramedShape) (e : Fin (σ.interior+2))
    (hσ : σ.RegularColumns) : Fintype.card (LocalSourceSlots σ e)=2 := by
  have hr : Fintype.card {u : Fin 4 // rootCircle σ u=Sum.inl e}=
      if e.val<2 then 1 else 0 := by
    simpa only [Nat.card_eq_fintype_card] using rootSourceFiber_card σ e
  rw [Fintype.card_sum,sourceCircleSlots_card_column,hr]
  have hreg := hσ e
  rw [hreg,ite_eq_left e.isLt]
  split_ifs <;> norm_num

theorem localSourceSlots_card (σ : FramedShape) (e : Fin (σ.interior+2))
    (hσ : ProperHorizontalShape σ) : Fintype.card (LocalSourceSlots σ e)=2 :=
  localSourceSlots_card_of_regular σ e (horizontal_source_regularColumns hσ)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `source_mates` -/

section

/-! # Actual mate exclusion on a mixed physical source circle -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport CactusSeparatorProof

theorem rootSlot_ordinal_zero {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (u : Fin 4) (r : Fin (extraDegree (k b) u)) :
    rootSlot τ k b u r=rootSlot τ k b u ⟨0,by rw [rootDegree_eq_one (k b) hk u];decide⟩ := by
  apply congrArg (fun z => rootSlot τ k b u z)
  apply Fin.ext
  change r.val=0
  have hr : r.val<1 := by simpa only [rootDegree_eq_one (k b) hk u] using r.isLt
  omega

/-- When no outer port collides with a source circle, an actual same-copy
mate of a physical source slot is another slot in that SAME physical fiber. -/
theorem internal_mate_is_local_source_slot {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2))
    (hno : ∀ u : Fin 2,¬p.circle.r (outerCircle τ b u) (sourceCircle τ b e))
    (x : LocalSourceSlots (τ b) e)
    (hcopy : (W.val.val (localSourceSlot τ k b hk e x)).1.1=b) :
    ∃ y : LocalSourceSlots (τ b) e,
      W.val.val (localSourceSlot τ k b hk e x)=localSourceSlot τ k b hk e y := by
  have hc := congrArg Prod.snd (W.property (localSourceSlot τ k b hk e x))
  change Quotient.mk p.circle (factorCircle τ (W.val.val (localSourceSlot τ k b hk e x)).1)=
    Quotient.mk p.circle (factorCircle τ (localSourceSlot τ k b hk e x).1) at hc
  rw [localSourceSlot_circle] at hc
  rcases hm : W.val.val (localSourceSlot τ k b hk e x) with ⟨⟨d,f⟩,r⟩
  rw [hm] at hcopy hc
  change d=b at hcopy
  subst d
  have hrel := Quotient.exact hc
  cases f with
  | inl z =>
    have hz : z.2=e := p.source_circle_injective b z.2 e hrel
    rcases z with ⟨q,g⟩
    change g=e at hz
    subst g
    exact ⟨Sum.inl ⟨q,r⟩,rfl⟩
  | inr u =>
    fin_cases u
    · exact False.elim (hno 0 hrel)
    · exact False.elim (hno 1 hrel)
    · have he : (τ b).toShape.left=e := p.source_circle_injective b _ _ hrel
      have hu : rootCircle (τ b) 2=Sum.inl e := by rw [←he];rfl
      refine ⟨Sum.inr ⟨2,hu⟩,?_⟩
      exact rootSlot_ordinal_zero τ k b hk 2 r
    · have he : (τ b).toShape.right=e := p.source_circle_injective b _ _ hrel
      have hu : rootCircle (τ b) 3=Sum.inl e := by rw [←he];rfl
      refine ⟨Sum.inr ⟨3,hu⟩,?_⟩
      exact rootSlot_ordinal_zero τ k b hk 3 r

private theorem bool_color_injective_of_card_two {A : Type*} [Fintype A]
    (hcard : Fintype.card A=2) (f : A → Bool) (h : ∃ x y,f x ≠ f y) :
    Function.Injective f := by
  obtain ⟨x,y,hxy⟩ := h
  have hs : Function.Surjective f := by
    intro z
    cases hx : f x <;> cases hy : f y <;> cases z <;>
      first | exact ⟨x,hx⟩ | exact ⟨y,hy⟩ | exact False.elim (hxy (hx.trans hy.symm))
  exact ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs,by simpa only [Fintype.card_bool] using hcard⟩).1

noncomputable def localSourceDirection {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) : Bool :=
  decide (rowFirst p (Quotient.mk p.square
    (factorRow τ (localSourceSlot τ k b hk e x).1))=b)

noncomputable def wrappedRowDirection {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (q : Fin (τ b).wrap.squares) : Bool :=
  decide (rowFirst p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b)

/-- Every positive original wrapped incidence at a source column retains an
actual slot in the physical source fiber, with the same row occurrence. -/
theorem positive_wrap_source_incidence_slot {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (b : Fin K)
    (hk : k b=0 ∨ k b=4) (e : Fin ((τ b).interior+2))
    (q : Fin (τ b).wrap.squares)
    (hpos : 0 < (τ b).wrap.toShape.index q ((τ b).wrapEmbedding.circle e)) :
    ∃ x : LocalSourceSlots (τ b) e,
      factorRow τ (localSourceSlot τ k b hk e x).1=wrapRowOccurrence τ b q := by
  revert hpos
  refine Fin.cases ?_ (fun r => ?_) q
  · intro hpos
    have he : e.val<2 := by
      by_contra hn
      have hh : ¬e.val+2<4 := by omega
      change 0 < (τ b).wrap.edge 0 (e.val+2) at hpos
      simp [FramedShape.wrap,hh] at hpos
    have he01 : e.val=0 ∨ e.val=1 := by omega
    rcases he01 with he0 | he1
    · have heq : e=(τ b).toShape.left := Fin.ext he0
      subst e
      exact ⟨Sum.inr ⟨2,rfl⟩,rfl⟩
    · have heq : e=(τ b).toShape.right := Fin.ext he1
      subst e
      exact ⟨Sum.inr ⟨3,rfl⟩,rfl⟩
  · intro hpos
    refine ⟨Sum.inl ⟨r,⟨0,?_⟩⟩,rfl⟩
    change 0 < (τ b).wrap.toShape.index ((τ b).wrapEmbedding.square r)
      ((τ b).wrapEmbedding.circle e) at hpos
    rw [(τ b).wrapEmbedding.edge r e] at hpos
    exact hpos

theorem mixed_wrap_circle_direction_nonconstant {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e)) :
    ∃ x y : LocalSourceSlots (τ b) e,
      localSourceDirection p k b hk e x ≠ localSourceDirection p k b hk e y := by
  obtain ⟨q,r,hq,hr,hne⟩ := hmix
  obtain ⟨x,hx⟩ := positive_wrap_source_incidence_slot τ k b hk e q hq
  obtain ⟨y,hy⟩ := positive_wrap_source_incidence_slot τ k b hk e r hr
  refine ⟨x,y,?_⟩
  simpa only [localSourceDirection,wrappedRowDirection,hx,hy] using hne

/-- The repeated zero-circle-loss exceptional case has no internally
absorbed slot at a mixed source circle. Degree two and actual row colors
exclude such a mate; no overlap gap is assumed. -/
theorem mixed_circle_mates_external_of_regular {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,(τ b).RegularColumns)
    (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2))
    (hno : ∀ u : Fin 2,¬p.circle.r (outerCircle τ b u) (sourceCircle τ b e))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e)) (x : LocalSourceSlots (τ b) e) :
    (W.val.val (localSourceSlot τ k b hk e x)).1.1 ≠ b := by
  have hinj := bool_color_injective_of_card_two (localSourceSlots_card_of_regular (τ b) e (hshape b))
    (localSourceDirection p k b hk e) (mixed_wrap_circle_direction_nonconstant p k b hk e hmix)
  intro hcopy
  obtain ⟨y,hy⟩ := internal_mate_is_local_source_slot p k W b hk e hno x hcopy
  have hr := congrArg Prod.fst (W.property (localSourceSlot τ k b hk e x))
  rw [hy] at hr
  have hdir : localSourceDirection p k b hk e y=localSourceDirection p k b hk e x :=
    congrArg (fun C => decide (rowFirst p C=b)) hr
  have hyx : y=x := hinj hdir
  subst y
  exact W.val.property.2 _ (congrArg Sigma.fst hy)

theorem mixed_source_circle_all_mates_external_of_no_outer_at {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (hk : k b=0 ∨ k b=4)
    (e : Fin ((τ b).interior+2))
    (hno : ∀ u : Fin 2,¬p.circle.r (outerCircle τ b u) (sourceCircle τ b e))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e)) (x : LocalSourceSlots (τ b) e) :
    (W.val.val (localSourceSlot τ k b hk e x)).1.1 ≠ b :=
  mixed_circle_mates_external_of_regular p k W (fun t => horizontal_source_regularColumns (hshape t)) b hk e hno hmix x

/-- The zero-loss case is the direct global specialization of the local
source-circle exclusion. -/
theorem mixed_source_circle_all_mates_external_of_no_outer_collision {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (hk : k b=0 ∨ k b=4) (hzero : ¬OuterSourceCollision p b)
    (e : Fin ((τ b).interior+2))
    (hmix : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
      ((τ b).wrapEmbedding.circle e)) (x : LocalSourceSlots (τ b) e) :
    (W.val.val (localSourceSlot τ k b hk e x)).1.1 ≠ b := by
  apply mixed_source_circle_all_mates_external_of_no_outer_at p k W hshape b hk e ?_ hmix x
  intro u hu
  fin_cases u
  · exact hzero (Or.inl ⟨e,p.circle.symm hu⟩)
  · exact hzero (Or.inr ⟨e,p.circle.symm hu⟩)

end EllipsoidFitting.Graph.InitialRootedWick

end
