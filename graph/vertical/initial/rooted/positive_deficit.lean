import graph.vertical.initial.global.middle_bookkeeping
import graph.vertical.initial.local.separator_geometry

/-!
# Positive deficit

This module collects the following parts, each in its own section:

- `row_roles`: Genuine rooted row roles with duplicate roots retained as known tokens
- `positive_deficit`: A genuine positive rooted deficit for every marked trace
-/

/-! ## `row_roles` -/

section

/-! # Genuine rooted row roles with duplicate roots retained as known tokens

Removing only an old root's duplicate occurrence makes (copy,class)
injective. Every original physical row then has exactly one role: a known
strict-middle/duplicate token, or the reduced first or last representative
of its class. No injectivity of the whole wrapped source is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport

def ReducedRow {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) : RowOccurrence τ → Prop
  | Sum.inl _ => True
  | Sum.inr b => ¬RootIsOld p b

theorem reducedRow_class_copy_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {x y : RowOccurrence τ} (hx : ReducedRow p x) (hy : ReducedRow p y)
    (hcopy : rowCopy τ x=rowCopy τ y)
    (hclass : Quotient.mk p.square x=Quotient.mk p.square y) : x=y := by
  have hrel := Quotient.exact hclass
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      rcases a with ⟨i,u⟩
      rcases b with ⟨j,v⟩
      change i=j at hcopy
      subst j
      have huv := p.source_square_injective i u v hrel
      subst v
      rfl
    | inr b =>
      rcases a with ⟨i,u⟩
      change i=b at hcopy
      subst b
      exact False.elim (hy ⟨u,hrel⟩)
  | inr a =>
    cases y with
    | inl b =>
      rcases b with ⟨j,v⟩
      change a=j at hcopy
      subst j
      exact False.elim (hx ⟨v,p.square.symm hrel⟩)
    | inr b =>
      exact congrArg Sum.inr hcopy

theorem exists_reduced_row_representative {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (x : RowOccurrence τ) :
    ∃ y : RowOccurrence τ,ReducedRow p y ∧ rowCopy τ y=rowCopy τ x ∧
      Quotient.mk p.square y=Quotient.mk p.square x := by
  cases x with
  | inl a => exact ⟨Sum.inl a,True.intro,rfl,rfl⟩
  | inr b =>
    by_cases hb : RootIsOld p b
    · obtain ⟨u,hu⟩ := hb
      exact ⟨Sum.inl ⟨b,u⟩,True.intro,rfl,Quotient.sound hu⟩
    · exact ⟨Sum.inr b,hb,rfl,rfl⟩

theorem exists_reduced_row_at {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.square) (hC : C∈squareAt p b) :
    ∃ x : RowOccurrence τ,ReducedRow p x ∧ rowCopy τ x=b ∧ Quotient.mk p.square x=C := by
  obtain ⟨y,hy,hclass⟩ := (mem_squareAt_iff p b C).mp hC
  obtain ⟨x,hx,hcopy,hxy⟩ := exists_reduced_row_representative p y
  exact ⟨x,hx,hcopy.trans hy,hxy.trans hclass⟩

private theorem exists_first_reduced_row {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) :
    ∃ x : RowOccurrence τ,ReducedRow p x ∧ rowCopy τ x=rowFirst p C ∧
      Quotient.mk p.square x=C := by
  apply exists_reduced_row_at p (rowFirst p C) C
  apply (squareAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.min'_mem _ (appearanceBlocks_nonempty p.square (rowCopy τ) C)

private theorem exists_last_reduced_row {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) :
    ∃ x : RowOccurrence τ,ReducedRow p x ∧ rowCopy τ x=rowLast p C ∧
      Quotient.mk p.square x=C := by
  apply exists_reduced_row_at p (rowLast p C) C
  apply (squareAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.max'_mem _ (appearanceBlocks_nonempty p.square (rowCopy τ) C)

noncomputable def firstReducedRow {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : RowOccurrence τ :=
  Classical.choose (exists_first_reduced_row p C)
noncomputable def lastReducedRow {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : RowOccurrence τ :=
  Classical.choose (exists_last_reduced_row p C)

@[simp] theorem firstReducedRow_reduced {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : ReducedRow p (firstReducedRow p C) :=
  (Classical.choose_spec (exists_first_reduced_row p C)).1
@[simp] theorem firstReducedRow_copy {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : rowCopy τ (firstReducedRow p C)=rowFirst p C :=
  (Classical.choose_spec (exists_first_reduced_row p C)).2.1
@[simp] theorem firstReducedRow_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : Quotient.mk p.square (firstReducedRow p C)=C :=
  (Classical.choose_spec (exists_first_reduced_row p C)).2.2
@[simp] theorem lastReducedRow_reduced {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : ReducedRow p (lastReducedRow p C) :=
  (Classical.choose_spec (exists_last_reduced_row p C)).1
@[simp] theorem lastReducedRow_copy {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : rowCopy τ (lastReducedRow p C)=rowLast p C :=
  (Classical.choose_spec (exists_last_reduced_row p C)).2.1
@[simp] theorem lastReducedRow_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : Quotient.mk p.square (lastReducedRow p C)=C :=
  (Classical.choose_spec (exists_last_reduced_row p C)).2.2

noncomputable def endpointRowRole {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) : Fin 2 → RowOccurrence τ :=
  fun u => if u.val=0 then firstReducedRow p C else lastReducedRow p C

@[simp] theorem endpointRowRole_reduced {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) (u : Fin 2) : ReducedRow p (endpointRowRole p C u) := by
  fin_cases u
  · exact firstReducedRow_reduced p C
  · exact lastReducedRow_reduced p C
@[simp] theorem endpointRowRole_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) (u : Fin 2) :
    Quotient.mk p.square (endpointRowRole p C u)=C := by
  fin_cases u
  · exact firstReducedRow_class p C
  · exact lastReducedRow_class p C

noncomputable def rootedRowRoleSupport {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (RowOccurrence τ) :=
  Finset.univ.filter (fun x => ¬ReducedRow p x ∨
    (rowFirst p (Quotient.mk p.square x)< rowCopy τ x ∧
      rowCopy τ x< rowLast p (Quotient.mk p.square x)))

theorem endpointRowRole_not_mem_support {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) (u : Fin 2) :
    endpointRowRole p C u∉rootedRowRoleSupport p := by
  intro h
  have hh := (Finset.mem_filter.mp h).2
  rcases hh with hh | hh
  · exact hh (endpointRowRole_reduced p C u)
  · rw [endpointRowRole_class] at hh
    fin_cases u
    · change rowFirst p C< rowCopy τ (firstReducedRow p C) ∧
        rowCopy τ (firstReducedRow p C)< rowLast p C at hh
      rw [firstReducedRow_copy] at hh
      exact (lt_irrefl _ hh.1)
    · change rowFirst p C< rowCopy τ (lastReducedRow p C) ∧
        rowCopy τ (lastReducedRow p C)< rowLast p C at hh
      rw [lastReducedRow_copy] at hh
      exact (lt_irrefl _ hh.2)

theorem endpointRowRole_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (C : Quotient p.square) : Function.Injective (endpointRowRole p C) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · have hh := congrArg (rowCopy τ) h
    change rowCopy τ (firstReducedRow p C)=rowCopy τ (lastReducedRow p C) at hh
    rw [firstReducedRow_copy,lastReducedRow_copy] at hh
    exact False.elim ((ne_of_lt (hrepeat C)) hh)
  · have hh := congrArg (rowCopy τ) h
    change rowCopy τ (lastReducedRow p C)=rowCopy τ (firstReducedRow p C) at hh
    rw [firstReducedRow_copy,lastReducedRow_copy] at hh
    exact False.elim ((ne_of_lt (hrepeat C)) hh.symm)
  · rfl

/-- Every non-token physical row is one of its actual reduced endpoints. -/
theorem row_not_mem_support_is_endpoint {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (x : RowOccurrence τ) (hx : x∉rootedRowRoleSupport p) :
    ∃ u : Fin 2,x=endpointRowRole p (Quotient.mk p.square x) u := by
  have hred : ReducedRow p x := by
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
  have hmid : ¬(rowFirst p (Quotient.mk p.square x)< rowCopy τ x ∧
      rowCopy τ x< rowLast p (Quotient.mk p.square x)) := by
    intro h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
  have hf := firstAppearance_le p.square (rowCopy τ) x
  have hl := le_lastAppearance p.square (rowCopy τ) x
  change rowFirst p (Quotient.mk p.square x) ≤ rowCopy τ x at hf
  change rowCopy τ x ≤ rowLast p (Quotient.mk p.square x) at hl
  by_cases hfirst : rowCopy τ x=rowFirst p (Quotient.mk p.square x)
  · refine ⟨0,?_⟩
    exact reducedRow_class_copy_injective p hred (firstReducedRow_reduced p _)
      (hfirst.trans (firstReducedRow_copy p _).symm) (firstReducedRow_class p _).symm
  · have hlast : rowCopy τ x=rowLast p (Quotient.mk p.square x) := by omega
    refine ⟨1,?_⟩
    exact reducedRow_class_copy_injective p hred (lastReducedRow_reduced p _)
      (hlast.trans (lastReducedRow_copy p _).symm) (lastReducedRow_class p _).symm

abbrev RootedRowRoleCode {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :=
  rootedRowRoleSupport p ⊕ (Quotient p.square × Fin 2)

noncomputable def rootedRowRoleRow {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : RootedRowRoleCode p → RowOccurrence τ :=
  Sum.elim Subtype.val (fun z => endpointRowRole p z.1 z.2)

theorem rootedRowRoleRow_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    Function.Injective (rootedRowRoleRow p) := by
  intro a b h
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr z =>
      change x.val=endpointRowRole p z.1 z.2 at h
      exact False.elim (endpointRowRole_not_mem_support p z.1 z.2 (h ▸ x.property))
  | inr z =>
    cases b with
    | inl y =>
      change endpointRowRole p z.1 z.2=y.val at h
      exact False.elim (endpointRowRole_not_mem_support p z.1 z.2 (h.symm ▸ y.property))
    | inr w =>
      rcases z with ⟨C,u⟩
      rcases w with ⟨D,v⟩
      change endpointRowRole p C u=endpointRowRole p D v at h
      have hCD : C=D := by
        have hh := congrArg (Quotient.mk p.square) h
        simpa only [endpointRowRole_class] using hh
      subst D
      have huv := endpointRowRole_injective p hrepeat C h
      subst v
      rfl

theorem rootedRowRoleRow_surjective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Function.Surjective (rootedRowRoleRow p) := by
  intro x
  by_cases hx : x∈rootedRowRoleSupport p
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · obtain ⟨u,hu⟩ := row_not_mem_support_is_endpoint p x hx
    exact ⟨Sum.inr (Quotient.mk p.square x,u),hu.symm⟩

/-- Actual row-role reconstruction, with two reduced endpoints per class. -/
noncomputable def rootedRowRoleEquiv {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    RootedRowRoleCode p ≃ RowOccurrence τ :=
  Equiv.ofBijective (rootedRowRoleRow p)
    ⟨rootedRowRoleRow_injective p hrepeat,rootedRowRoleRow_surjective p⟩

theorem rootedRowRoleSupport_card_add_endpoints {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    (rootedRowRoleSupport p).card+2*Nat.card (Quotient p.square)=Nat.card (RowOccurrence τ) := by
  have hh := Nat.card_congr (rootedRowRoleEquiv p hrepeat)
  have hsupport : Nat.card (rootedRowRoleSupport p)=(rootedRowRoleSupport p).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [RootedRowRoleCode,Nat.card_sum,Nat.card_prod,Nat.card_fin,hsupport,Nat.mul_comm] using hh

theorem rowOccurrence_card_eq_sum {K : ℕ} (τ : Fin K → FramedShape) :
    Nat.card (RowOccurrence τ)=(∑ b,(τ b).squares)+K := by
  simp only [RowOccurrence,Nat.card_sum,Nat.card_sigma,Nat.card_fin]

/-- The known tokens are exactly the actual strict-middle class occurrences
plus the separate root occurrences already identified with an old row. -/
theorem rootedRowRoleSupport_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    (rootedRowRoleSupport p).card=
      (∑ b,(middleRowClasses p b).card)+(∑ b,repeatIndicator k b) := by
  have hroles := rootedRowRoleSupport_card_add_endpoints p hrepeat
  have hmiddle := middleRowClasses_global_identity p hrepeat
  have hlocal : (∑ b,(squareAt p b).card)+(∑ b,repeatIndicator k b)=Nat.card (RowOccurrence τ) := by
    rw [rowOccurrence_card_eq_sum]
    have hh := Finset.sum_congr rfl
      (fun b (_ : b∈(Finset.univ : Finset (Fin K))) => squareAt_card_add_repeatIndicator p k hm b)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] using hh
  omega

/-- A class with no known token has exactly its two distinct actual reduced
endpoint rows. In particular no duplicate root is hidden in such a class. -/
theorem rowRoleSupport_absent_class_two_rows {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (C : Quotient p.square)
    (habsent : ∀ x∈rootedRowRoleSupport p,Quotient.mk p.square x≠C) :
    ∃ a b : RowOccurrence τ,a≠b ∧
      ∀ x : RowOccurrence τ,Quotient.mk p.square x=C ↔ x=a ∨ x=b := by
  refine ⟨endpointRowRole p C 0,endpointRowRole p C 1,?_,?_⟩
  · intro h
    have hh := endpointRowRole_injective p hrepeat C h
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  · intro x
    constructor
    · intro hx
      have hn : x∉rootedRowRoleSupport p := by
        intro hs
        exact habsent x hs hx
      obtain ⟨u,hu⟩ := row_not_mem_support_is_endpoint p x hn
      rw [hx] at hu
      fin_cases u
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (rfl | rfl) <;> exact endpointRowRole_class p C _

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `positive_deficit` -/

section

/-! # A genuine positive rooted deficit for every marked trace

This uses only actual shape, sector and original Wick pairing data. In
particular it proves the required geometric gap for two-copy moments.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open HorizontalSpaceSupport

theorem dimensionDeficit_ge_one_of_pairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    1 ≤ dimensionDeficit p := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => localCharge_ge_one p k W hK hshape hm b)
  have hsum' : (K : ℤ) ≤ ∑ b,localCharge p k b := by simpa using hsum
  have hidentity := dimensionDeficit_eq_sum_localCharge_of_pairing p k W hshape hm
  omega

theorem two_copy_dimensionDeficit_bound {τ : Fin 2 → FramedShape}
    (p : Pattern τ) (k : Fin 2 → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    1 ≤ dimensionDeficit p :=
  dimensionDeficit_ge_one_of_pairing p k W (by decide) hshape hm

end EllipsoidFitting.Graph.InitialRootedWick

end
