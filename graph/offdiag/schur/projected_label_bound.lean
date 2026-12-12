import graph.offdiag.schur.free.row_slots

/-!
# Projected label bound

This module collects the following parts, each in its own section:

- `signed_label_mass`: A signed label bound for the actual Schur-source matching fiber
- `projected_label_bound`: Actual signed diagonal-source label entropy at fixed original mates
-/

/-! ## `signed_label_mass` -/

section

/-! # A signed label bound for the actual Schur-source matching fiber

The free circle label functions are summed completely before absolute
values. All genuine source and Gram constraints remain on the exterior
labels, so each free circle saves its otherwise spurious factor of d.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurSignedLabelQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Fixed
variable {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
  {P : RawPairing τ l s} {d m : ℕ}

abbrev ExternalRoot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s):=
  {b : I // rootCircleClass τ l s P b∈externalCircleClasses τ l s P}

noncomputable def generatedRootCoefficient (X : GeneratedLabels τ l s P d m) (a : Fin d) : ℝ:=
  ∏b : I,traceFreeDiagonalWeight a (X.circle (rootCircleClass τ l s P b))

noncomputable def externalRootCoefficient (X : ExternalLabels τ l s P d m) (a : Fin d) : ℝ:=
  ∏b : ExternalRoot τ l s P,traceFreeDiagonalWeight a
    (X.circle ⟨rootCircleClass τ l s P b.val,b.property⟩)

noncomputable def freeRootCoefficient (a : Fin d) (f : FreeCircleClass τ l s P→ Fin d) : ℝ:=
  ∏b : FreeRoot τ l s P,traceFreeDiagonalWeight a (f (freeRootClass τ l s P b))

/-- The class separation is computed from the actual original matching. -/
theorem generatedRootCoefficient_assemble (X : ExternalLabels τ l s P d m)
    (a : Fin d) (f : FreeCircleClass τ l s P→ Fin d) :
    generatedRootCoefficient (X.assemble f) a=externalRootCoefficient X a*freeRootCoefficient a f := by
  have hp:=(Fintype.prod_subtype_mul_prod_subtype
    (fun b : I=>rootCircleClass τ l s P b∈externalCircleClasses τ l s P)
    (fun b=>traceFreeDiagonalWeight a (X.fullCircle f (rootCircleClass τ l s P b)))).symm
  change (∏b : I,traceFreeDiagonalWeight a (X.fullCircle f (rootCircleClass τ l s P b)))=_
  rw [hp]
  apply congrArg₂ (fun x y : ℝ=>x*y)
  · apply Finset.prod_congr rfl
    intro b _
    exact congrArg (traceFreeDiagonalWeight a) (X.fullCircle_external f
      ⟨rootCircleClass τ l s P b.val,b.property⟩)
  · apply Finset.prod_congr rfl
    intro b _
    exact congrArg (traceFreeDiagonalWeight a) (X.fullCircle_free f
      ⟨rootCircleClass τ l s P b.val,b.property⟩)

theorem abs_externalRootCoefficient_le_one (hd : d≠0)
    (X : ExternalLabels τ l s P d m) (a : Fin d) : |externalRootCoefficient X a|≤1:=by
  rw [externalRootCoefficient,Finset.abs_prod]
  calc
    _≤∏_b : ExternalRoot τ l s P,(1 : ℝ):=by
      apply Finset.prod_le_prod₀
      · intro b _
        exact abs_nonneg _
      · intro b _
        exact VerticalTraceFreeDiagonalWick.abs_traceFreeDiagonalWeight_le_one hd a _
    _=1:=by simp

/-- At each fixed genuine exterior label array, the full coupled root
fiber costs at most one; no absolute-value bound is taken termwise in f. -/
theorem abs_assembled_root_fiber_sum_le_one (hd : d≠0)
    (X : ExternalLabels τ l s P d m) (a : Fin d) :
    |∑f : FreeCircleClass τ l s P→ Fin d,generatedRootCoefficient (X.assemble f) a|≤1:=by
  simp_rw [generatedRootCoefficient_assemble]
  rw [←Finset.mul_sum,abs_mul]
  exact (mul_le_mul (abs_externalRootCoefficient_le_one hd X a)
    (abs_actual_freeRootClassLabelSum_le_one hd a τ l s P)
      (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans (by norm_num)

/-- Signed label mass at the fixed original matching is bounded by the
ACTUAL constrained exterior alphabet; free-root label entropy is absent. -/
theorem abs_generated_root_label_sum_le_exterior (hd : d≠0) (a : Fin d) :
    |∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a|≤
      (Nat.card (ExternalLabels τ l s P d m) : ℝ):=by
  have he : (∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a)=
      ∑Y : ExternalLabels τ l s P d m×(FreeCircleClass τ l s P→ Fin d),
        generatedRootCoefficient (Y.1.assemble Y.2) a:=by
    exact (generatedLabelsFreeFiberEquiv.symm.sum_comp (fun X=>generatedRootCoefficient X a)).symm
  rw [he,Fintype.sum_prod_type]
  calc
    _≤∑X : ExternalLabels τ l s P d m,
        |∑f : FreeCircleClass τ l s P→ Fin d,generatedRootCoefficient (X.assemble f) a|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑_X : ExternalLabels τ l s P d m,(1 : ℝ):=
      Finset.sum_le_sum (fun X _=>abs_assembled_root_fiber_sum_le_one hd X a)
    _=(Nat.card (ExternalLabels τ l s P d m) : ℝ):=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

/-- This final statement is on the genuine ORIGINAL numerical-label
fiber, retaining its raw matching and all source embeddings. -/
theorem abs_sameRaw_root_label_sum_le_exterior (hd : d≠0) (a : Fin d) :
    |∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b)|≤
      (Nat.card (ExternalLabels τ l s P d m) : ℝ):=by
  have he:=sameRawGeneratedLabelsEquiv.sum_comp
    (fun X : GeneratedLabels τ l s P d m=>generatedRootCoefficient X a)
  change (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))=
    ∑X : GeneratedLabels τ l s P d m,generatedRootCoefficient X a at he
  rw [he]
  exact abs_generated_root_label_sum_le_exterior hd a

end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `projected_label_bound` -/

section

/-! # Actual signed diagonal-source label entropy at fixed original mates

Source embedding and Gram-port constraints remain genuine. Every free
root-only circle is summed with its projector signs, giving a bound using
only actual generated row classes and exterior circle classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurProjectedQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Fixed
variable {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
  {P : RawPairing τ l s} {d m : ℕ}

theorem externalLabels_card_le : Nat.card (ExternalLabels τ l s P d m)≤
    m^(Nat.card (Quotient (rowSetoid τ l s P)))*
      d^(Nat.card (ExternalCircleClass τ l s P)):=by
  have h:=Nat.card_le_card_of_injective
    (fun X : ExternalLabels τ l s P d m=>(X.row,X.circle)) (by
      intro X Y he
      exact ExternalLabels.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

/-- Literal all-active projector coefficients are retained on each true
same-raw numerical label array; no independent root matching is counted. -/
theorem abs_sameRaw_projectedCoefficient_sum_le_exterior (hd : d≠0) (a : Fin d) :
    |∑X : SameRawLabels τ l s P d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))|≤
        (Nat.card (ExternalLabels τ l s P d m) : ℝ):=by
  by_cases hs : ∀b,s b=0
  · have he (X : SameRawLabels τ l s P d m) :
        schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))=
          ∏b : I,traceFreeDiagonalWeight a (X.rootCircle b):=by
      simp only [schurSourceProjectedCoefficient,schurSourceProjectedRootWeight,hs,ite_true]
    simp_rw [he]
    exact abs_sameRaw_root_label_sum_le_exterior hd a
  · push Not at hs
    obtain ⟨b,hb⟩:=hs
    have hz (X : SameRawLabels τ l s P d m) :
        schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))=0:=by
      unfold schurSourceProjectedCoefficient
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      simp only [schurSourceProjectedRootWeight,ite_eq_right hb]
    simp only [hz,Finset.sum_const_zero,abs_zero]
    exact Nat.cast_nonneg _

/-- The actual constrained original-label sum has no free-root d-factor.
The remaining exponents are computed from the genuine generated classes. -/
theorem abs_sameRaw_projectedCoefficient_sum_le_class_powers (hd : d≠0) (a : Fin d) :
    |∑X : SameRawLabels τ l s P d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))|≤
        (m : ℝ)^(Nat.card (Quotient (rowSetoid τ l s P)))*
          (d : ℝ)^(Nat.card (ExternalCircleClass τ l s P)):=by
  apply (abs_sameRaw_projectedCoefficient_sum_le_exterior hd a).trans
  have hh : (Nat.card (ExternalLabels τ l s P d m) : ℝ)≤
      ((m^(Nat.card (Quotient (rowSetoid τ l s P)))*
        d^(Nat.card (ExternalCircleClass τ l s P)) : ℕ) : ℝ):=by
    exact_mod_cast (externalLabels_card_le (τ:=τ) (l:=l) (s:=s) (P:=P) (d:=d) (m:=m))
  simpa only [Nat.cast_mul,Nat.cast_pow] using hh

end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
