import graph.offdiag.schur.source.energy_component_adapter
import graph.offdiag.schur.component.dimension_mass
import graph.finite.partition.opened_kernel
import graph.finite.collision.terminal_kernel_order
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Paired root

This module collects the following parts, each in its own section:

- `paired_root_forest_palette`: Internal finite-graph argument. The graph is subsequently instantiated with the actual RootVertex and actual paired-query edges.
- `paired_root_dimension_mass`
-/

/-! ## `paired_root_forest_palette` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.ForestPalette
open GramRankOne InitialWrapHermite SchurSourcePhysical Components

private theorem forest80_abs_sum_le_transport {A : Type*} {F G : Fintype A}
    (f g : A → ℝ) {C : ℝ}
    (h : |∑a∈@Finset.univ A F,f a| ≤ C) (hfg : ∀a,g a=f a) :
    |∑a∈@Finset.univ A G,g a| ≤ C := by
  have hFG : F=G := Subsingleton.elim _ _
  cases hFG
  calc
    _=|∑a∈@Finset.univ A F,f a| :=
      congrArg abs (Finset.sum_congr rfl (fun a _=>hfg a))
    _ ≤ C := h

/-! Internal finite-graph argument. The graph is subsequently instantiated
with the actual RootVertex and actual paired-query edges. -/
section FiniteGraph
variable {V E : Type*} [Fintype V] [Fintype E]

private noncomputable instance graph80QuotientFintype (r : Setoid V) :
    Fintype (Quotient r) := Fintype.ofFinite _

private def edgeSetoid (a b : E → V) (e : E) : Setoid V :=
  Relation.EqvGen.setoid (fun x y=>x=a e ∧ y=b e)

private noncomputable def edgeJoin (a b : E → V) (S : Finset E) : Setoid V :=
  S.sup (edgeSetoid a b)

omit [Fintype E] in
private theorem single_edge_loss_le_one (r : Setoid V) (a b : E → V) (e : E) :
    (Nat.card (Quotient r) : ℤ)-Nat.card (Quotient (r⊔edgeSetoid a b e)) ≤ 1 := by
  change (Nat.card (Quotient r) : ℤ)-
    Nat.card (Quotient (FiniteCollision.adjoinPair r (a e,b e))) ≤ 1
  by_cases h : r.r (a e) (b e)
  · rw [FiniteCollision.adjoinPair_eq_of_rel r _ h]
    omega
  · rw [FiniteCollision.adjoinPair_eq_contract r _ h]
    change (Nat.card (Quotient r) : ℤ)-
      Nat.card (Quotient (FiniteCollision.contract r (a e) (b e) h)) ≤ 1
    have hc := FiniteCollision.contract_card r (a e) (b e) h
    have hcZ := congrArg (fun n : ℕ=>(n : ℤ)) hc
    push_cast at hcZ
    omega

/-- Missing edges can reduce the actual quotient by at most one each.
Loops and edges already joined have loss zero automatically. -/
private theorem graph_complement_loss (a b : E → V) (S : Finset E) :
    Nat.card (Quotient (edgeJoin a b S)) ≤ 
      Nat.card (Quotient (edgeJoin a b Finset.univ))+(Finset.univ\S).card := by
  let r := edgeJoin a b S
  have hl := FinitePartitionLoss.quotient_finset_join_loss_le_sum r
    (edgeSetoid a b) (Finset.univ\S)
  have hb : (∑e∈Finset.univ\S,
      ((Nat.card (Quotient r) : ℤ)-Nat.card (Quotient (r⊔edgeSetoid a b e)))) ≤ 
      ((Finset.univ\S).card : ℤ) := by
    calc
      _ ≤ ∑_e∈Finset.univ\S,(1 : ℤ) :=
        Finset.sum_le_sum (fun e _=>single_edge_loss_le_one r a b e)
      _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have he : r⊔(Finset.univ\S).sup (edgeSetoid a b)=edgeJoin a b Finset.univ := by
    change S.sup (edgeSetoid a b)⊔(Finset.univ\S).sup (edgeSetoid a b)=_
    rw [←Finset.sup_union]
    congr 1
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    tauto
  rw [he] at hl
  change Nat.card (Quotient r) ≤ _
  omega

private theorem shift_injective {d : ℕ} (hd : d ≠ 0) (x : Fin d) :
    Function.Injective (fun t : Fin d=>finCycle t x) := by
  let : NeZero d := ⟨hd⟩
  have he : (fun t : Fin d=>finCycle t x)=finCycle x := by
    funext t
    rw [finCycle_apply,finCycle_apply,add_comm]
  rw [he]
  exact (finCycle x).injective

private def ShiftConsistent {d : ℕ} (a b : E → V) (S : Finset E)
    (x y : E → Fin d) (t : V → Fin d) : Prop :=
  ∀e∈S,finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e)

private def agreementSetoid {d : ℕ} (t t' : V → Fin d) : Setoid V where
  r u v := (t u=t' u  ↔  t v=t' v)
  iseqv := ⟨fun _=>Iff.rfl,fun h=>h.symm,fun h h'=>h.trans h'⟩

omit [Fintype V] [Fintype E] in
private theorem edgeJoin_le_agreement {d : ℕ} (hd : d ≠ 0) (a b : E → V)
    (S : Finset E) (x y : E → Fin d) (t t' : V → Fin d)
    (ht : ShiftConsistent a b S x y t) (ht' : ShiftConsistent a b S x y t') :
    edgeJoin a b S ≤ agreementSetoid t t' := by
  apply Finset.sup_le
  intro e he
  apply Setoid.eqvGen_le
  rintro u v ⟨rfl,rfl⟩
  constructor
  · intro ha
    apply shift_injective hd (y e)
    exact (ht e he).symm.trans ((congrArg (fun z=>finCycle z (x e)) ha).trans (ht' e he))
  · intro hb
    apply shift_injective hd (x e)
    exact (ht e he).trans ((congrArg (fun z=>finCycle z (y e)) hb).trans (ht' e he).symm)

/-- An assignment satisfying the genuine translated edge equalities is
encoded by ONE value per computed edge-join component. There is no
arbitrary choice of a forest or assumed independence of existing labels. -/
private noncomputable def consistentAnchor {d : ℕ} (a b : E → V) (S : Finset E)
    (x y : E → Fin d) :
    {t : V → Fin d //ShiftConsistent a b S x y t} → 
      (Quotient (edgeJoin a b S) → Fin d) :=
  fun t C=>t.val C.out

omit [Fintype V] [Fintype E] in
private theorem consistentAnchor_injective {d : ℕ} (hd : d ≠ 0) (a b : E → V)
    (S : Finset E) (x y : E → Fin d) :
    Function.Injective (consistentAnchor a b S x y) := by
  intro t t' he
  apply Subtype.ext
  funext v
  let C : Quotient (edgeJoin a b S) := Quotient.mk _ v
  have hrep : (edgeJoin a b S).r C.out v := Quotient.exact (Quotient.out_eq C)
  have hprop := edgeJoin_le_agreement hd a b S x y t.val t'.val t.property t'.property hrep
  apply hprop.mp
  exact congrFun he C

omit [Fintype E] in
private theorem shifted_equalities_card_le {d : ℕ} (hd : d ≠ 0) (a b : E → V)
    (S : Finset E) (x y : E → Fin d) :
    Nat.card {t : V → Fin d //ShiftConsistent a b S x y t} ≤ 
      d^Nat.card (Quotient (edgeJoin a b S)) := by
  have hi := Nat.card_le_card_of_injective (consistentAnchor a b S x y)
    (consistentAnchor_injective hd a b S x y)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using hi

private theorem product_boole_eq (S : Finset E) (p : E → Prop) [DecidablePred p] :
    (∏e∈S,if p e then (1 : ℝ) else 0)=(if ∀e∈S,p e then 1 else 0) := by
  by_cases h : ∀e∈S,p e
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun e he=>ite_eq_left (h e he))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e,he,hne⟩ := h
    exact Finset.prod_eq_zero he (ite_eq_right hne)

private theorem shifted_equalities_sum_le {d : ℕ} (hd : d ≠ 0) (a b : E → V)
    (S : Finset E) (x y : E → Fin d) :
    (∑t : V → Fin d,∏e∈S,
      if finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e) then (1 : ℝ) else 0) ≤ 
      (d : ℝ)^Nat.card (Quotient (edgeJoin a b S)) := by
  simp_rw [product_boole_eq]
  rw [Finset.sum_boole]
  have hc := shifted_equalities_card_le hd a b S x y
  have he : (Finset.univ.filter (fun t : V → Fin d=>
      ∀e∈S,finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e))).card=
      Nat.card {t : V → Fin d //ShiftConsistent a b S x y t} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext t
    simp [ShiftConsistent]
  rw [he]
  exact_mod_cast hc

private theorem projector_abs_le_boole {d : ℕ} (hd : d ≠ 0) (x y : Fin d) :
    |traceFreeDiagonalWeight x y| ≤ (if x=y then 1 else 0)+(d : ℝ)⁻¹ := by
  have hdi : 0 ≤ (d : ℝ)⁻¹ := by positivity
  unfold traceFreeDiagonalWeight
  calc
    _ ≤ |if y=x then (1 : ℝ) else 0|+|(d : ℝ)⁻¹| := abs_sub _ _
    _=_ := by
      by_cases h : x=y <;> simp [h,eq_comm,abs_of_nonneg hdi]

private theorem inverse_complement_power {d : ℕ} (hd : d ≠ 0) (a b : E → V)
    (S : Finset E) :
    (d : ℝ)^Nat.card (Quotient (edgeJoin a b S))*
        (d : ℝ)⁻¹^((Finset.univ\S).card) ≤ 
      (d : ℝ)^Nat.card (Quotient (edgeJoin a b Finset.univ)) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hp := pow_le_pow_right₀ h1 (graph_complement_loss a b S)
  calc
    _ ≤ (d : ℝ)^(Nat.card (Quotient (edgeJoin a b Finset.univ))+
        (Finset.univ\S).card)*(d : ℝ)⁻¹^((Finset.univ\S).card) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _=_ := by rw [pow_add,mul_assoc,←mul_pow,mul_inv_cancel₀ hdR,one_pow,mul_one]

/-- Complete finite translation average of the actual projector graph.
Numerical endpoint coincidences and loops are allowed. The only loss is
2^#edges; the ambient-coordinate gain is the genuine quotient rank. -/
private theorem translated_projector_sum_abs_le {d : ℕ} (hd : d ≠ 0)
    (a b : E → V) (x y : E → Fin d) :
    |∑t : V → Fin d,∏e : E,traceFreeDiagonalWeight
      (finCycle (t (a e)) (x e)) (finCycle (t (b e)) (y e))| ≤ 
      (2 : ℝ)^Fintype.card E*(d : ℝ)^Nat.card (Quotient (edgeJoin a b Finset.univ)) := by
  have hmajor (t : V → Fin d) :
      |∏e : E,traceFreeDiagonalWeight (finCycle (t (a e)) (x e))
        (finCycle (t (b e)) (y e))| ≤ 
        ∏e : E,((if finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e)
          then (1 : ℝ) else 0)+(d : ℝ)⁻¹) := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
      (fun e _=>projector_abs_le_boole hd _ _)
  calc
    _ ≤ ∑t : V → Fin d,|∏e : E,traceFreeDiagonalWeight
        (finCycle (t (a e)) (x e)) (finCycle (t (b e)) (y e))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑t : V → Fin d,∏e : E,((if finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e)
        then (1 : ℝ) else 0)+(d : ℝ)⁻¹) := Finset.sum_le_sum (fun t _=>hmajor t)
    _=∑S : Finset E,(∑t : V → Fin d,∏e∈S,
        if finCycle (t (a e)) (x e)=finCycle (t (b e)) (y e) then (1 : ℝ) else 0)*
        (d : ℝ)⁻¹^((Finset.univ\S).card) := by
      simp_rw [Fintype.prod_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [Finset.prod_const,←Finset.sum_mul,Finset.compl_eq_univ_sdiff]
    _ ≤ ∑S : Finset E,(d : ℝ)^Nat.card (Quotient (edgeJoin a b S))*
        (d : ℝ)⁻¹^((Finset.univ\S).card) := by
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_right (shifted_equalities_sum_le hd a b S x y) (by positivity)
    _ ≤ ∑_S : Finset E,(d : ℝ)^Nat.card (Quotient (edgeJoin a b Finset.univ)) :=
      Finset.sum_le_sum (fun S _=>inverse_complement_power hd a b S)
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
end FiniteGraph

section Actual
variable {J : Type} [Fintype J] {d m : ℕ}
variable (τ : Copy J → FramedShape) (l : Copy J → ℕ) (P : RawPairing τ l (fun _=>0))

/-- Independent permutations are indexed by the actual coordinate-constraint
quotient, so every within-source and within-Gram restriction uses ONE
permutation. No relation between a root and its whole source copy is used. -/
private noncomputable def allComponentAction
    (π : Quotient (coordinateConstraintSetoid τ l (fun _=>0) P) → Equiv.Perm (Fin d)) :
    Equiv.Perm (GeneratedLabels τ l (fun _=>0) P d m) where
  toFun X := {
    row := X.row
    circle := fun q=>π (coordinateConstraintClass τ l (fun _=>0) P q) (X.circle q)
    sourceRow_injective := X.sourceRow_injective
    sourceCircle_injective := by
      intro b c c' he
      apply X.sourceCircle_injective b
      change π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,c⟩)))
        (X.circle (Quotient.mk _ (.inl ⟨b,c⟩)))=
        π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,c'⟩)))
          (X.circle (Quotient.mk _ (.inl ⟨b,c'⟩))) at he
      rw [coordinateConstraintClass_source τ l (fun _=>0) P b c c'] at he
      exact (π _).injective he
    gram_distinct := by
      intro b e he
      apply X.gram_distinct b e
      change π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))))
        (X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))))=
        π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩))))
          (X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩)))) at he
      rw [coordinateConstraintClass_gram τ l (fun _=>0) P b e] at he
      exact (π _).injective he }
  invFun X := {
    row := X.row
    circle := fun q=>(π (coordinateConstraintClass τ l (fun _=>0) P q)).symm (X.circle q)
    sourceRow_injective := X.sourceRow_injective
    sourceCircle_injective := by
      intro b c c' he
      apply X.sourceCircle_injective b
      change (π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,c⟩)))).symm
        (X.circle (Quotient.mk _ (.inl ⟨b,c⟩)))=
        (π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,c'⟩)))).symm
          (X.circle (Quotient.mk _ (.inl ⟨b,c'⟩))) at he
      rw [coordinateConstraintClass_source τ l (fun _=>0) P b c c'] at he
      exact (π _).symm.injective he
    gram_distinct := by
      intro b e he
      apply X.gram_distinct b e
      change (π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))))).symm
        (X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))))=
        (π (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩))))).symm
          (X.circle (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩)))) at he
      rw [coordinateConstraintClass_gram τ l (fun _=>0) P b e] at he
      exact (π _).symm.injective he }
  left_inv X := by
    refine GeneratedLabels.ext ?_ ?_
    · rfl
    · funext q
      exact (π _).symm_apply_apply _
  right_inv X := by
    refine GeneratedLabels.ext ?_ ?_
    · rfl
    · funext q
      exact (π _).apply_symm_apply _

private noncomputable def rootTranslationPerm (t : RootVertex τ l P → Fin d)
    (K : Quotient (coordinateConstraintSetoid τ l (fun _=>0) P)) : Equiv.Perm (Fin d) :=
  if h : K∈rootConstraintComponents τ l (fun _=>0) P then finCycle (t ⟨K,h⟩)
  else Equiv.refl _

noncomputable def pairedRootTranslation (t : RootVertex τ l P → Fin d) :
    Equiv.Perm (GeneratedLabels τ l (fun _=>0) P d m) :=
  allComponentAction τ l P (rootTranslationPerm τ l P t)

@[simp] theorem pairedRootTranslation_row (t : RootVertex τ l P → Fin d)
    (X : GeneratedLabels τ l (fun _=>0) P d m) :
    (pairedRootTranslation τ l P t X).row=X.row := rfl

@[simp] theorem pairedRootTranslation_root (t : RootVertex τ l P → Fin d)
    (X : GeneratedLabels τ l (fun _=>0) P d m) (i : Copy J) :
    (pairedRootTranslation τ l P t X).circle (rootCircleClass τ l (fun _=>0) P i)=
      finCycle (t (rootVertex τ l P i)) (X.circle (rootCircleClass τ l (fun _=>0) P i)) := by
  change rootTranslationPerm τ l P t (rootConstraintClass τ l (fun _=>0) P i) _=_
  have hi : rootConstraintClass τ l (fun _=>0) P i∈
      rootConstraintComponents τ l (fun _=>0) P := (rootVertex τ l P i).property
  unfold rootTranslationPerm
  rw [dite_eq_left hi]
  rfl

private theorem all_edges_eq_querySetoid :
    edgeJoin (fun b : J=>rootVertex τ l P (b,0)) (fun b : J=>rootVertex τ l P (b,1))
        Finset.univ=querySetoid τ l P := by
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    apply Setoid.eqvGen_le
    rintro x y ⟨rfl,rfl⟩
    exact Relation.EqvGen.rel _ _ (EnergyQueryStep.pair b)
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | pair b=>
      have hle : edgeSetoid (fun b : J=>rootVertex τ l P (b,0))
          (fun b : J=>rootVertex τ l P (b,1)) b ≤
          edgeJoin (fun b : J=>rootVertex τ l P (b,0))
            (fun b : J=>rootVertex τ l P (b,1)) Finset.univ :=
        Finset.le_sup (Finset.mem_univ b)
      exact hle (Relation.EqvGen.rel _ _ ⟨rfl,rfl⟩)

/-- Actual palette estimate in division-free, natural-power form.
It holds for every raw P and the COMPLETE original proper-label fiber,
including empty fibers and arbitrary coincidences between unrelated classes. -/
theorem pairedRootCoefficient_power_abs_sum_le (hd : d ≠ 0) :
    (d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card*
        |∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X| ≤ 
      (2 : ℝ)^Fintype.card J*(Nat.card (GeneratedLabels τ l (fun _=>0) P d m) : ℝ)*
        (d : ℝ)^queryComponentCount τ l P := by
  have hsum :
      (d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card*
          (∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X)=
        ∑X : GeneratedLabels τ l (fun _=>0) P d m,∑t : RootVertex τ l P → Fin d,
          pairedRootCoefficient τ l P (pairedRootTranslation τ l P t X) := by
    calc
      _=∑_t : RootVertex τ l P → Fin d,
          ∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          Fintype.card_coe,Nat.cast_pow,nsmul_eq_mul]
      _=∑t : RootVertex τ l P → Fin d,
          ∑X : GeneratedLabels τ l (fun _=>0) P d m,
            pairedRootCoefficient τ l P (pairedRootTranslation τ l P t X) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (Equiv.sum_comp (pairedRootTranslation τ l P t) (pairedRootCoefficient τ l P)).symm
      _=_ := Finset.sum_comm
  have hpoint (X : GeneratedLabels τ l (fun _=>0) P d m) :
      |∑t : RootVertex τ l P → Fin d,
        pairedRootCoefficient τ l P (pairedRootTranslation τ l P t X)| ≤ 
        (2 : ℝ)^Fintype.card J*(d : ℝ)^queryComponentCount τ l P := by
    have h := translated_projector_sum_abs_le hd
      (fun b : J=>rootVertex τ l P (b,0)) (fun b : J=>rootVertex τ l P (b,1))
      (fun b : J=>X.circle (rootCircleClass τ l (fun _=>0) P (b,0)))
      (fun b : J=>X.circle (rootCircleClass τ l (fun _=>0) P (b,1)))
    rw [all_edges_eq_querySetoid τ l P] at h
    refine forest80_abs_sum_le_transport _ _ h ?_
    intro t
    unfold pairedRootCoefficient
    apply Finset.prod_congr rfl
    intro b hb
    change traceFreeDiagonalWeight
      ((pairedRootTranslation τ l P t X).circle (rootCircleClass τ l (fun _=>0) P (b,0)))
      ((pairedRootTranslation τ l P t X).circle (rootCircleClass τ l (fun _=>0) P (b,1)))=_
    rw [pairedRootTranslation_root,pairedRootTranslation_root]
  calc
    _=|(d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card*
        (∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X)| := by
      have ha : |(d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card|=
          (d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card :=
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg d) _)
      rw [abs_mul,ha]
    _=_ := congrArg abs hsum
    _ ≤ ∑X : GeneratedLabels τ l (fun _=>0) P d m,
        |∑t : RootVertex τ l P → Fin d,
          pairedRootCoefficient τ l P (pairedRootTranslation τ l P t X)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_X : GeneratedLabels τ l (fun _=>0) P d m,
        (2 : ℝ)^Fintype.card J*(d : ℝ)^queryComponentCount τ l P :=
      Finset.sum_le_sum (fun X _=>hpoint X)
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      ring

/-- Exactly the requested graph-rank gain, with c from the actual query
quotient and g from the actual root-coordinate components. Integer power
notation retains c-g literally and does not truncate a negative exponent. -/
theorem pairedRootCoefficient_abs_sum_le (hd : d ≠ 0) :
    |∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X| ≤ 
      (2 : ℝ)^Fintype.card J*(Nat.card (GeneratedLabels τ l (fun _=>0) P d m) : ℝ)*
        (d : ℝ)^((queryComponentCount τ l P : ℤ)-
          ((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hp : 0 < (d : ℝ)^(rootConstraintComponents τ l (fun _=>0) P).card :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) _
  rw [zpow_sub₀ hdR,zpow_natCast,zpow_natCast,←mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  have h := pairedRootCoefficient_power_abs_sum_le (d:=d) (m:=m) τ l P hd
  simpa only [mul_comm] using h

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.ForestPalette

end

/-! ## `paired_root_dimension_mass` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyDimension80QuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Always a concrete natural number. Its integer specification is asserted
only on the genuine nonzero actual paired-palette support. -/
noncomputable def pairedRootOwnSurplus (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) : ℕ :=
  (generatedComponentDeficit τ l (fun _=>0) P-(Fintype.card J : ℤ)-1).toNat

private theorem energyDimension80_sameRaw_nonempty
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    Nonempty (SameRawLabels τ l (fun _=>0) P d m) := by
  have hnum : Nonempty (GeneratedLabels τ l (fun _=>0) P d m) := by
    by_contra hX
    let : IsEmpty (GeneratedLabels τ l (fun _=>0) P d m) := not_nonempty_iff.mp hX
    apply hn
    simp only [pairedRootMass,Finset.univ_eq_empty,Finset.sum_empty,zero_mul]
  obtain ⟨X⟩ := hnum
  exact ⟨sameRawGeneratedLabelsEquiv.symm X⟩

private theorem energyDimension80_gap_add_slack (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    (Fintype.card J : ℤ)+1+(sourceAngularPairSlack τ l hshape P : ℤ)  ≤ 
      generatedComponentDeficit τ l (fun _=>0) P := by
  obtain ⟨X⟩ := energyDimension80_sameRaw_nonempty τ l P hn
  have hc : Fintype.card (Copy J)=2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  exact schurSource_surviving_component_gap_add_pair_slack τ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.rootCircle X.pairing hshape X.gram_distinct
    (Fintype.card J) hc (pairedRootMass_ne_zero_no_single_root_component hd τ l P hn)

/-- No copy-connectivity or nonnegative-deficit premise is supplied. The
actual proper numerical witness comes from the SAME nonzero palette. -/
theorem pairedRootOwnSurplus_spec_of_mass_ne_zero (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    generatedComponentDeficit τ l (fun _=>0) P=
      (Fintype.card J : ℤ)+1+(pairedRootOwnSurplus τ l P : ℤ) := by
  have h := energyDimension80_gap_add_slack hd τ l hshape P hn
  have h0 : 0  ≤  generatedComponentDeficit τ l (fun _=>0) P-(Fintype.card J : ℤ)-1 := by
    have ht : (0 : ℤ)  ≤  sourceAngularPairSlack τ l hshape P := by
      exact_mod_cast Nat.zero_le _
    omega
  have hc := Int.toNat_of_nonneg h0
  unfold pairedRootOwnSurplus
  omega

theorem sourceAngularPairSlack_le_pairedRootOwnSurplus (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    sourceAngularPairSlack τ l hshape P  ≤  pairedRootOwnSurplus τ l P := by
  have hg := energyDimension80_gap_add_slack hd τ l hshape P hn
  have hu := pairedRootOwnSurplus_spec_of_mass_ne_zero hd τ l hshape P hn
  omega

theorem twice_queryComponentCount_le_blocks_add_pairedRootOwnSurplus
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0)
    (hP : Wick.isolatedCopies (Components.slotBlock τ l) P=∅) :
    2*Components.queryComponentCount τ l P  ≤  Fintype.card J+pairedRootOwnSurplus τ l P :=
  Components.twice_queryComponentCount_le_blocks_add_surplus_of_paired_mass_ne_zero
    τ l hshape P hd hn hP (pairedRootOwnSurplus τ l P)
    (pairedRootOwnSurplus_spec_of_mass_ne_zero hd τ l hshape P hn)

/-- Exact physical normalization of the COMPLETE signed paired palette.
The graph-rank factor is c-g, with the ACTUAL query quotient c, and the
resulting exponent is literally 1+c-generatedComponentDeficit. -/
theorem pairedRootMass_abs_le_component_dimension
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (P : RawPairing τ l (fun _=>0))
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    |pairedRootMass τ l P d m|  ≤ 
      ((2 : ℝ)^Fintype.card J*
        (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
          (d : ℝ)^(1+(Components.queryComponentCount τ l P : ℤ)-
            generatedComponentDeficit τ l (fun _=>0) P) := by
  let E := (∑i : Copy J,(τ i).squares)+(∑i : Copy J,l i)+Fintype.card (Copy J)
  let R := Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))
  let C := Nat.card (Quotient (circleSetoid τ l (fun _=>0) P))
  let g := (rootConstraintComponents τ l (fun _=>0) P).card
  let c := Components.queryComponentCount τ l P
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have hn : 0  ≤  (d : ℝ)⁻¹^(2*E) := by positivity
  have hcard : (Nat.card (GeneratedLabels τ l (fun _=>0) P d m) : ℝ)  ≤ 
      (m : ℝ)^R*(d : ℝ)^C := by
    exact_mod_cast generatedLabels_card_le_class_powers (d:=d) (m:=m) τ l (fun _=>0) P
  have hp := ForestPalette.pairedRootCoefficient_abs_sum_le (d:=d) (m:=m) τ l P hd.ne'
  change |∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X|  ≤ 
    (2 : ℝ)^Fintype.card J*(Nat.card (GeneratedLabels τ l (fun _=>0) P d m) : ℝ)*
      (d : ℝ)^((c : ℤ)-(g : ℤ)) at hp
  have hp' : |∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X|  ≤ 
      (2 : ℝ)^Fintype.card J*((m : ℝ)^R*(d : ℝ)^C)*
        (d : ℝ)^((c : ℤ)-(g : ℤ)) :=
    hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by positivity)) (zpow_nonneg (Nat.cast_nonneg d) _))
  have he := VerticalRootPairGramWick.normalizedGeneratedColorWeight_aspect E R C d m hd hcal
  have hδ : 1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))+((c : ℤ)-(g : ℤ))=
      1+(c : ℤ)-generatedComponentDeficit τ l (fun _=>0) P := by
    unfold generatedComponentDeficit
    dsimp only [E,R,C,g]
    push_cast
    ring
  have hrow : Nat.card (Row τ l)=E := schurPhysicalRow_card τ l
  unfold pairedRootMass
  rw [hrow,abs_mul,abs_of_nonneg hn]
  calc
    _  ≤  ((2 : ℝ)^Fintype.card J*((m : ℝ)^R*(d : ℝ)^C)*
        (d : ℝ)^((c : ℤ)-(g : ℤ)))*(d : ℝ)⁻¹^(2*E) :=
      mul_le_mul_of_nonneg_right hp' hn
    _ = (2 : ℝ)^Fintype.card J*
        ((m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E))*
          (d : ℝ)^((c : ℤ)-(g : ℤ)) := by ring
    _ = ((2 : ℝ)^Fintype.card J*(γ/2)^R)*
        ((d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ))))*
          (d : ℝ)^((c : ℤ)-(g : ℤ))) := by rw [he];ring
    _ = _ := by rw [←zpow_add₀ hdR,hδ]

/-- ACTUAL own-surplus squared mass bound. The only survivor assumption is
the original colored Wick pairing having no isolated WHOLE energy block.
For zero palettes the inequality is immediate; on nonzero palettes all
numeric/root-support/own-surplus facts are proved above, never supplied. -/
theorem pairedRootMass_sq_le_own_dimension
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (P : RawPairing τ l (fun _=>0))
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : Wick.isolatedCopies (Components.slotBlock τ l) P=∅) :
    |pairedRootMass τ l P d m|^2  ≤ 
      ((2 : ℝ)^Fintype.card J*
        (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))^2*
          (d : ℝ)^(-((Fintype.card J+pairedRootOwnSurplus τ l P : ℕ) : ℤ)) := by
  have hγ : 0  ≤  γ/2 := by rw [←hcal];positivity
  by_cases hz : pairedRootMass τ l P d m=0
  · rw [hz,abs_zero,zero_pow (by decide : (2 : ℕ)  ≠  0)]
    exact mul_nonneg (sq_nonneg _) (zpow_nonneg (Nat.cast_nonneg d) _)
  · let A := (2 : ℝ)^Fintype.card J*
      (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))
    let e : ℤ := 1+(Components.queryComponentCount τ l P : ℤ)-
      generatedComponentDeficit τ l (fun _=>0) P
    have hA : 0  ≤  A := mul_nonneg (by positivity) (pow_nonneg hγ _)
    have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
    have hd1 : (1 : ℝ)  ≤  d := by exact_mod_cast hd
    have hm : |pairedRootMass τ l P d m|  ≤  A*(d : ℝ)^e :=
      pairedRootMass_abs_le_component_dimension τ l P hd hcal
    have hs := (sq_le_sq₀ (abs_nonneg (pairedRootMass τ l P d m))
      (mul_nonneg hA (zpow_nonneg (Nat.cast_nonneg d) e))).mpr hm
    have he : ((d : ℝ)^e)^2=(d : ℝ)^(2*e) := by
      rw [pow_two,←zpow_add₀ hdR]
      congr 1
      ring
    rw [mul_pow,he] at hs
    have hu := pairedRootOwnSurplus_spec_of_mass_ne_zero hd.ne' τ l hshape P hz
    have hc := twice_queryComponentCount_le_blocks_add_pairedRootOwnSurplus
      hd.ne' τ l hshape P hz hP
    have hexp : 2*e  ≤  -((Fintype.card J+pairedRootOwnSurplus τ l P : ℕ) : ℤ) := by
      dsimp only [e]
      rw [hu]
      push_cast
      omega
    have hp := zpow_le_zpow_right₀ hd1 hexp
    exact hs.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg A))

/-- The requested explicit-u form is now an equality to a computed OWN
surplus, rather than a deficit/gain assumption. -/
theorem pairedRootMass_sq_le_at_computed_surplus
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (P : RawPairing τ l (fun _=>0))
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : Wick.isolatedCopies (Components.slotBlock τ l) P=∅)
    (u : ℕ) (hu : u=pairedRootOwnSurplus τ l P) :
    |pairedRootMass τ l P d m|^2  ≤ 
      ((2 : ℝ)^Fintype.card J*
        (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))^2*
          (d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)) := by
  subst u
  exact pairedRootMass_sq_le_own_dimension τ l hshape P hd hcal hP

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass

end
