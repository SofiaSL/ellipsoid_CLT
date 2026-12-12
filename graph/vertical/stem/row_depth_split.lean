import graph.vertical.actual.mp_recurrence
import graph.mp.forced_recurrence

/-!
# Row depth split

This module collects the following parts, each in its own section:

- `mp_duhamel`: Exact MP error propagation for the actual vertical stem sequence
- `row_depth_split`: Literal row depths and original-source rows in a long vertical stem
-/

/-! ## `mp_duhamel` -/

section

/-!
# Exact MP error propagation for the actual vertical stem sequence

Only the initial actual lift defect and the explicit root/nonroot collision
errors are propagated. The finite sample-count bound is needed only through
the requested cutoff, never at arbitrarily high stem levels.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapTelescope MPForcedRecurrence

noncomputable def actualStemMatrix (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  (FramedShape.stem n τ.wrap).toShape.matrix v

noncomputable def actualStemInitialDefect (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  actualStemMatrix τ v 1 -
    shiftedOperator γ (offdiagLiftConstraint v) (actualStemMatrix τ v 0)

noncomputable def actualStemForcing (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d
  | 0 => actualStemInitialDefect τ v γ
  | n + 1 => verticalMPError (FramedShape.stem n τ.wrap) v γ

/-- The actual forcing residual is the explicit pair/root/nonroot error at
each level for which sample labels can be chosen. -/
theorem actualStem_forcing_eq (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (N r : ℕ)
    (hm : τ.squares + N ≤ m) (hr : r < N) :
    forcing γ (offdiagLiftConstraint v) (actualStemMatrix τ v) r =
      actualStemForcing τ v γ r := by
  cases r with
  | zero => rfl
  | succ r =>
    have hrows : (FramedShape.stem r τ.wrap).squares + 1 ≤ m := by
      rw [FramedShape.stem_squares]
      change r + (τ.squares + 1) + 1 ≤ m
      omega
    have hrec := actual_wrap_mp_recurrence_with_error (FramedShape.stem r τ.wrap)
      (FramedShape.stem_boundarySymmetric r (FramedShape.wrap_boundarySymmetric τ))
      v γ hrows hratio
    change actualStemMatrix τ v (r + 2) =
      offdiagLiftConstraint v (actualStemMatrix τ v (r + 1)) -
        (1 + γ) • actualStemMatrix τ v (r + 1) -
        γ • actualStemMatrix τ v r +
        verticalMPError (FramedShape.stem r τ.wrap) v γ at hrec
    simp only [forcing, actualStemForcing, shiftedOperator, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hrec]
    module

/-- Exact cutoff-by-cutoff Green convolution for the actual graph matrices.
The propagator equals evaluation of the shifted orthogonal MP polynomial;
there is no absolute-coefficient enlargement of that polynomial. -/
theorem actualStem_eq_mp_propagator_add_response (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (N : ℕ)
    (hm : τ.squares + N ≤ m) :
    actualStemMatrix τ v N =
      propagator γ (offdiagLiftConstraint v) N (actualStemMatrix τ v 0) +
        response γ (offdiagLiftConstraint v) (actualStemForcing τ v γ) N := by
  calc
    _ = propagator γ (offdiagLiftConstraint v) N (actualStemMatrix τ v 0) +
        response γ (offdiagLiftConstraint v)
          (forcing γ (offdiagLiftConstraint v) (actualStemMatrix τ v)) N :=
      sequence_eq_propagator_add_response γ (offdiagLiftConstraint v) _ N
    _ = _ := by
      congr 1
      unfold response
      apply Finset.sum_congr rfl
      intro r hr
      rw [actualStem_forcing_eq τ v γ hratio N r hm (Finset.mem_range.mp hr)]

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end

/-! ## `row_depth_split` -/

section

/-! # Literal row depths and original-source rows in a long vertical stem

The first r+1 rows of stem r tau.wrap are the introduced backbone roots.
The remaining rows are precisely the original tau rows. Both the complete
repeated-row collision and the nonroot repeated-row recurrence term split
at these actual addresses. No backbone depth is bounded separately here.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit
open WrapProductBridge WrapTelescope SeedFirstWrapContractions
  FreshBoundaryPairContractions

/-- The partition is by literal original row positions, not quotient
classes or an independently supplied decomposition. -/
def stemRowSplitEquiv (τ : FramedShape) (r : ℕ) :
    Fin (r+1) ⊕ Fin τ.squares ≃ Fin (FramedShape.stem r τ.wrap).squares :=
  finSumFinEquiv.trans (finCongr (by
    rw [FramedShape.stem_squares]
    change (r+1)+τ.squares=r+(τ.squares+1)
    omega))

def stemBackboneRow (τ : FramedShape) (r : ℕ) :
    Fin (r+1) ↪ Fin (FramedShape.stem r τ.wrap).squares :=
  ⟨fun a=>stemRowSplitEquiv τ r (Sum.inl a),
    fun _ _ h=>Sum.inl.inj ((stemRowSplitEquiv τ r).injective h)⟩

def stemOriginalSourceRow (τ : FramedShape) (r : ℕ) :
    Fin τ.squares ↪ Fin (FramedShape.stem r τ.wrap).squares :=
  ⟨fun b=>stemRowSplitEquiv τ r (Sum.inr b),
    fun _ _ h=>Sum.inr.inj ((stemRowSplitEquiv τ r).injective h)⟩

@[simp] theorem stemBackboneRow_val (τ : FramedShape) (r : ℕ) (a : Fin (r+1)) :
    (stemBackboneRow τ r a).val=a.val := rfl

@[simp] theorem stemOriginalSourceRow_val (τ : FramedShape) (r : ℕ) (b : Fin τ.squares) :
    (stemOriginalSourceRow τ r b).val=r+1+b.val := rfl

/-- A new wrap adds exactly the newest depth-zero root; every old
backbone address is the literal successor of its previous address. -/
theorem stemBackboneRow_succ (τ : FramedShape) (r : ℕ) (a : Fin (r+1)) :
    stemBackboneRow τ (r+1) a.succ=(stemBackboneRow τ r a).succ := by
  apply Fin.ext
  simp only [stemBackboneRow_val,Fin.val_succ]

theorem stemOriginalSourceRow_succ (τ : FramedShape) (r : ℕ) (b : Fin τ.squares) :
    stemOriginalSourceRow τ (r+1) b=(stemOriginalSourceRow τ r b).succ := by
  apply Fin.ext
  simp only [stemOriginalSourceRow_val,Fin.val_succ]
  omega

theorem stemBackboneRow_ne_originalSourceRow (τ : FramedShape) (r : ℕ)
    (a : Fin (r+1)) (b : Fin τ.squares) :
    stemBackboneRow τ r a≠stemOriginalSourceRow τ r b := by
  intro h
  have hh:=congrArg Fin.val h
  simp only [stemBackboneRow_val,stemOriginalSourceRow_val] at hh
  have ha:=a.isLt
  omega

/-- No count or triangle inequality is paid in the finite split. -/
theorem sum_stem_rows {M : Type*} [AddCommMonoid M] (τ : FramedShape) (r : ℕ)
    (F : Fin (FramedShape.stem r τ.wrap).squares→ M) :
    (∑b,F b)=(∑a : Fin (r+1),F (stemBackboneRow τ r a))+
      ∑b : Fin τ.squares,F (stemOriginalSourceRow τ r b) := by
  have h:=Fintype.sum_equiv (stemRowSplitEquiv τ r)
    (fun a=>F (stemRowSplitEquiv τ r a)) F (fun _=>rfl)
  change (∑b,F b)=(∑a : Fin (r+1),F (stemRowSplitEquiv τ r (Sum.inl a)))+
    ∑b : Fin τ.squares,F (stemRowSplitEquiv τ r (Sum.inr b))
  simpa only [Fintype.sum_sum_type] using h.symm

variable {d m : ℕ}

noncomputable def backboneRepeatedSampleCollision (τ : FramedShape) (r : ℕ)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  fun i j=>if i=j then 0 else
    ∑S : Fin (FramedShape.stem r τ.wrap).squares ↪ Fin m,
      ∑C : Fin ((FramedShape.stem r τ.wrap).interior+2) ↪ Fin d,
        ∑a : Fin (r+1),interaction (FramedShape.stem r τ.wrap) v
          (S (stemBackboneRow τ r a)) S C i j

noncomputable def originalSourceRepeatedSampleCollision (τ : FramedShape) (r : ℕ)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  fun i j=>if i=j then 0 else
    ∑S : Fin (FramedShape.stem r τ.wrap).squares ↪ Fin m,
      ∑C : Fin ((FramedShape.stem r τ.wrap).interior+2) ↪ Fin d,
        ∑b : Fin τ.squares,interaction (FramedShape.stem r τ.wrap) v
          (S (stemOriginalSourceRow τ r b)) S C i j

/-- Every actual repeated label is assigned either to its literal backbone
depth or to its original horizontal-source row, exactly once. -/
theorem repeatedSampleCollision_stem_eq_backbone_add_original (τ : FramedShape)
    (r : ℕ) (v : Fin m→ Fin d→ℝ) :
    repeatedSampleCollision (FramedShape.stem r τ.wrap) v=
      backboneRepeatedSampleCollision τ r v+originalSourceRepeatedSampleCollision τ r v := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [repeatedSampleCollision,backboneRepeatedSampleCollision,
      originalSourceRepeatedSampleCollision,Matrix.add_apply,ite_true,zero_add]
  · rw [repeatedSampleCollision_apply_of_ne _ v i j hij]
    simp only [backboneRepeatedSampleCollision,originalSourceRepeatedSampleCollision,
      Matrix.add_apply,ite_eq_right hij]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    exact sum_stem_rows τ r (fun b=>interaction (FramedShape.stem r τ.wrap) v (S b) S C i j)

/-- In the second wrap, the already extracted newest root is omitted.
All older backbone roots keep their own introduced depth addresses. -/
noncomputable def backboneNonrootRepeatedSampleCollision (τ : FramedShape) (r : ℕ)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  fun i j=>if i=j then 0 else
    ∑S : Fin ((FramedShape.stem r τ.wrap).squares+1) ↪ Fin m,
      ∑C : Fin ((FramedShape.stem r τ.wrap).interior+4) ↪ Fin d,
        ∑a : Fin (r+1),interaction (FramedShape.stem r τ.wrap).wrap v
          (S (stemBackboneRow τ r a).succ) S C i j

noncomputable def originalSourceNonrootRepeatedSampleCollision (τ : FramedShape) (r : ℕ)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  fun i j=>if i=j then 0 else
    ∑S : Fin ((FramedShape.stem r τ.wrap).squares+1) ↪ Fin m,
      ∑C : Fin ((FramedShape.stem r τ.wrap).interior+4) ↪ Fin d,
        ∑b : Fin τ.squares,interaction (FramedShape.stem r τ.wrap).wrap v
          (S (stemOriginalSourceRow τ r b).succ) S C i j

theorem nonrootRepeatedSampleCollision_stem_eq_backbone_add_original (τ : FramedShape)
    (r : ℕ) (v : Fin m→ Fin d→ℝ) :
    nonrootRepeatedSampleCollision (FramedShape.stem r τ.wrap) v=
      backboneNonrootRepeatedSampleCollision τ r v+
        originalSourceNonrootRepeatedSampleCollision τ r v := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [nonrootRepeatedSampleCollision,backboneNonrootRepeatedSampleCollision,
      originalSourceNonrootRepeatedSampleCollision,Matrix.add_apply,ite_true,zero_add]
  · simp only [nonrootRepeatedSampleCollision,backboneNonrootRepeatedSampleCollision,
      originalSourceNonrootRepeatedSampleCollision,Matrix.add_apply,ite_eq_right hij]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    exact sum_stem_rows τ r (fun b=>interaction (FramedShape.stem r τ.wrap).wrap v
      (S b.succ) S C i j)

/-- The actual recurrence's deeper repeated-row term is split without
changing any root coefficient or any of the other literal collisions. -/
theorem verticalContractionRemainder_stem_eq_depth_split (τ : FramedShape)
    (r : ℕ) (v : Fin m→ Fin d→ℝ) :
    verticalContractionRemainder (FramedShape.stem r τ.wrap) v=
      rootPairRemainder (FramedShape.stem r τ.wrap) v+
      (backboneNonrootRepeatedSampleCollision τ r v+
        originalSourceNonrootRepeatedSampleCollision τ r v)+
      rootPairCoefficient (FramedShape.stem r τ.wrap) d •
        (boundaryPairRemainder (FramedShape.stem r τ.wrap) v+
          otherFreshCoordinateCollision (FramedShape.stem r τ.wrap) v)+
      boundaryPairRemainder (FramedShape.stem r τ.wrap).wrap v+
        otherFreshCoordinateCollision (FramedShape.stem r τ.wrap).wrap v := by
  rw [verticalContractionRemainder,
    nonrootRepeatedSampleCollision_stem_eq_backbone_add_original]

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end
