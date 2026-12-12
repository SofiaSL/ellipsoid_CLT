import proof.polynomial.vertical.projected.tail
import graph.polynomial.vertical.canonical_mask
import proof.vertical.fresh_split
import proof.polynomial.vertical.deleted.active_fourth
import proof.polynomial.vertical.deleted.two_blocks

/-!
# Raw split

This module collects the following parts, each in its own section:

- `mask`: One active measurement and a common passive exclusive field
- `passive`: Reindexing the conditional source on exactly its passive sample
- `mask_mean`: Exact mean term after averaging the active/passive split
- `raw_split`: The raw deleted measurement lift splits into its centered active sum and exact conditional mean
-/

/-! ## `mask` -/

section

/-! # One active measurement and a common passive exclusive field -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  VerticalLongNormalOccupied DoubleHit GaussianMehler
variable {d m : ℕ}

noncomputable def passiveExclusiveOrientation (τ : FramedShape) (b : Fin m → Bool) : PolyMat (Fin m × Fin d) d :=
  ∑q : Fin m,∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
    if b q=false ∧ ∀i,b (s i)=false then exclusiveCreatedLabel τ q s c else 0

noncomputable def passiveExclusiveSource (τ : FramedShape) (b : Fin m → Bool) : PolyMat (Fin m × Fin d) d :=
  passiveExclusiveOrientation τ b+(passiveExclusiveOrientation τ b)ᵀ

private theorem compensated_mask {k : ℕ} {p : ℝ} (hp : 0< p) (hp' : p<1) (r q : Fin m) (s : Fin k ↪ Fin m) (hq : q∉Set.range s) :
    (∑b : Fin m → Bool,if b r=true ∧ b q=false ∧ ∀i,b (s i)=false then maskMass p b else 0)*
      sparseRootWeight p (k+1) = if r=q ∨ r∈Set.range s then 0 else 1 := by
  by_cases h : r=q ∨ r∈Set.range s
  · rw [ite_eq_left h]
    have hm (b : Fin m → Bool) : ¬(b r=true ∧ b q=false ∧ ∀i,b (s i)=false) := by
      rintro ⟨hr,hq',hs⟩
      rcases h with rfl|⟨i,rfl⟩
      · simp_all
      · simp_all
    simp [hm]
  let e := Fin.Embedding.cons s hq
  have he : r∉Set.range e := by change r∉Set.range (Fin.cons q s);rw [Fin.range_cons];exact h
  have hh (b : Fin m → Bool) : (∀i,b (e i)=false) ↔ b q=false ∧ ∀i,b (s i)=false := by
    rw [Fin.forall_fin_succ]
    rfl
  have hmass := maskMass_root_source p r e he
  simp_rw [hh] at hmass
  rw [hmass,ite_eq_right h,sparseRootWeight,mul_inv_cancel₀ (by positivity)]

private theorem deleted_label_eq_mask {p : ℝ} (hp : 0< p) (hp' : p<1) (τ : FramedShape) (r q : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    (if r=q ∨ r∈Set.range s then 0 else exclusiveCreatedLabel τ q s c)=
      ∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) • (sparseRootWeight p (τ.squares+1) •
        (if b q=false ∧ ∀i,b (s i)=false then exclusiveCreatedLabel τ q s c else 0)) := by
  let X₀ := exclusiveCreatedLabel τ q s c
  by_cases hq : q∈Set.range s
  · have hz : X₀=0 := by ext i j;simp [X₀,exclusiveCreatedLabel,hq]
    rw [show exclusiveCreatedLabel τ q s c=X₀ from rfl]
    simp [hz]
  have he (b : Fin m → Bool) :
      (if b r=true then maskMass p b else 0) • (sparseRootWeight p (τ.squares+1) • (if b q=false ∧ ∀i,b (s i)=false then X₀ else 0))=
      (if b r=true ∧ b q=false ∧ ∀i,b (s i)=false then maskMass p b else 0) • (sparseRootWeight p (τ.squares+1) • X₀) := by
    by_cases hr : b r=true <;> by_cases hb : b q=false ∧ ∀i,b (s i)=false <;> simp [hr,hb]
  rw [show exclusiveCreatedLabel τ q s c=X₀ from rfl]
  simp_rw [he]
  rw [←Finset.sum_smul,smul_smul,compensated_mask hp hp' r q s hq]
  split <;> simp

private theorem deleted_orientation_mask {p : ℝ} (hp : 0< p) (hp' : p<1) (τ : FramedShape) (r : Fin m) :
    deletedExclusiveOrientation (d:=d) τ r=∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) •
      (sparseRootWeight p (τ.squares+1) • passiveExclusiveOrientation τ b) := by
  unfold deletedExclusiveOrientation passiveExclusiveOrientation
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m → Bool))]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m → Bool))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m → Bool))]
  exact Finset.sum_congr rfl (fun c _ => deleted_label_eq_mask hp hp' τ r q s c)

theorem deleted_exclusive_mask {p : ℝ} (hp : 0< p) (hp' : p<1) (τ : FramedShape) (r : Fin m) :
    deletedExclusiveSource (d:=d) τ r=∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) •
      (sparseRootWeight p (τ.squares+1) • passiveExclusiveSource τ b) := by
  unfold deletedExclusiveSource passiveExclusiveSource
  rw [deleted_orientation_mask hp hp']
  simp only [Matrix.transpose_sum,Matrix.transpose_smul,smul_add,Finset.sum_add_distrib]

noncomputable def compensatedPassivePolynomial (p : ℝ) (H : FramedCombination) (T : ℕ) (b : Fin m → Bool) : PolyMat (Fin m × Fin d) d :=
  ∑j : Fin (T+1),(-(-1:ℝ)^j.val) • ∑τ∈H.support,H τ •
    (sparseRootWeight p ((FramedShape.stem j.val τ).squares+1) • passiveExclusiveSource (FramedShape.stem j.val τ) b)

/-- The same passive polynomial serves every active measurement, including
the inverse receiver, at every signed depth. -/
theorem signed_deleted_mask {p : ℝ} (hp : 0< p) (hp' : p<1) (H : FramedCombination) (T : ℕ) (r : Fin m) :
    signedDeletedCoordinates (d:=d) H T r=∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) •
      sourceConstraintRow r (compensatedPassivePolynomial p H T b) := by
  simp only [signedDeletedCoordinates,compensatedPassivePolynomial,deleted_exclusive_mask hp hp',map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m → Bool))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin m → Bool))]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro b _
  simp only [smul_smul]
  congr 1
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `passive` -/

section

/-! # Reindexing the conditional source on exactly its passive sample -/
open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  VerticalLongNormalOccupied DoubleHit GaussianMehler FreshQuadraticGate
variable {d m n : ℕ}

private theorem passive_root_sum {M : Type*} [AddCommMonoid M] (e : Fin n ↪ Fin m) (b : Fin m → Bool)
    (he : ∀i,b i=false ↔ i∈Set.range e) (f : Fin m → M) :
    (∑q,if b q=false then f q else 0)=∑q : Fin n,f (e q) := by
  rw [←Finset.sum_filter,←Finset.sum_map]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and,he q,Set.mem_range]

theorem passive_exclusive_eval (e : Fin n ↪ Fin m) (b : Fin m → Bool) (he : ∀i,b i=false ↔ i∈Set.range e)
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun ij => v ij.1 ij.2) (passiveExclusiveSource τ b)=
      evalPolyMatrix (fun ij => v (e ij.1) ij.2) (exclusiveSource τ) := by
  have hO (a l : Fin d) :
      MvPolynomial.eval (fun ij => v ij.1 ij.2) (passiveExclusiveOrientation τ b a l) =
        MvPolynomial.eval (fun ij => v (e ij.1) ij.2) (exclusiveOrientation τ a l) := by
    let F (q : Fin m) (s : Fin τ.squares ↪ Fin m) := ∑c : Fin (τ.interior+2) ↪ Fin d,
      MvPolynomial.eval (fun ij => v ij.1 ij.2) (exclusiveCreatedLabel τ q s c a l)
    have hh (q : Fin m) : (∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        MvPolynomial.eval (fun ij => v ij.1 ij.2) ((if b q=false ∧ ∀i,b (s i)=false then exclusiveCreatedLabel τ q s c else 0) a l))=
        if b q=false then ∑s : Fin τ.squares ↪ Fin m,if ∀i,b (s i)=false then F q s else 0 else 0 := by
      by_cases hq : b q=false
      · simp only [hq,true_and,ite_true]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : ∀i,b (s i)=false <;> simp [hs,F]
      · simp [hq]
    simp only [passiveExclusiveOrientation,exclusiveOrientation,Matrix.sum_apply,map_sum]
    simp_rw [hh]
    rw [passive_root_sum e b he]
    apply Finset.sum_congr rfl
    intro q _
    rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=fun s : Fin τ.squares ↪ Fin m => ∀i,b (s i)=false) (by intro s;simp)]
    symm
    apply Fintype.sum_equiv (passiveEmbeddingEquiv (k:=τ.squares) e b he)
    intro s
    apply Finset.sum_congr rfl
    intro c _
    change MvPolynomial.eval _ (exclusiveCreatedLabel τ q s c a l)=
      MvPolynomial.eval _ (exclusiveCreatedLabel τ (e q) (s.trans e) c a l)
    have hq : e q∈Set.range (s.trans e) ↔ q∈Set.range s := by
      simp only [Set.mem_range,Function.Embedding.trans_apply,e.injective.eq_iff]
    unfold exclusiveCreatedLabel
    simp only [hq]
    split
    · simp only [map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval]
      rw [sourceLabelPolynomial_eval τ s c (fun i => v (e i))]
      rfl
    · rfl
  funext a l
  simp only [passiveExclusiveSource,exclusiveSource,evalPolyMatrix_apply,Matrix.add_apply,Matrix.transpose_apply,map_add,hO]

noncomputable def compensatedExclusiveMatrix (p : ℝ) (H : FramedCombination) (T : ℕ)
    (v : Fin n → Fin d → ℝ) : Mat d :=
  ∑j : Fin (T+1),(-(-1:ℝ)^j.val) • ∑τ∈H.support,H τ •
    (sparseRootWeight p ((FramedShape.stem j.val τ).squares+1) • evalPolyMatrix (fun ij => v ij.1 ij.2) (exclusiveSource (FramedShape.stem j.val τ)))

theorem compensated_passive_eval (p : ℝ) (H : FramedCombination) (T : ℕ) (e : Fin n ↪ Fin m) (b : Fin m → Bool)
    (he : ∀i,b i=false ↔ i∈Set.range e) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun ij => v ij.1 ij.2) (compensatedPassivePolynomial p H T b)=
      compensatedExclusiveMatrix p H T (fun i => v (e i)) := by
  simp only [compensatedPassivePolynomial,compensatedExclusiveMatrix,map_sum,map_smul,passive_exclusive_eval e b he]

/-- Each active row now samples one common quadratic form of the independent
passive data; this is an identity for the originally labelled sample. -/
theorem deleted_coordinates_passive {p : ℝ} (hp : 0< p) (hp' : p<1) (H : FramedCombination) (T : ℕ)
    (n : (Fin m → Bool) → ℕ) (e : (b : Fin m → Bool) → Fin (n b) ↪ Fin m)
    (he : ∀b i,b i=false ↔ i∈Set.range (e b)) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    MvPolynomial.eval (fun ij => v ij.1 ij.2) (signedDeletedCoordinates H T r)=
      ∑b : Fin m → Bool,(if b r=true then maskMass p b else 0)*
        (v r ⬝ᵥ (compensatedExclusiveMatrix p H T (fun i => v (e b i)) *ᵥ v r)) := by
  simp only [signed_deleted_mask hp hp',map_sum,MvPolynomial.smul_eval,sourceConstraintRow_eval,compensated_passive_eval p H T _ _ (he _)]
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `mask_mean` -/

section

/-! # Exact mean term after averaging the active/passive split -/
open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative MPInsertion.GaussianIBP CompressedLiftGram GaussianMehler DoubleHit ProperRecursion RadialRowDecoupling FreshQuadraticGate VerticalLongFiniteCoefficients
variable {d m : ℕ}

/-- Every nonzero labelled exclusive term leaves exactly this many row
labels available for an additional fresh test. -/
private theorem available_labels (τ : FramedShape) (q : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) :
    (∑r : Fin m,if r=q ∨ r∈Set.range s then 0 else exclusiveCreatedLabel τ q s c) =
      ((m-(τ.squares+1):ℕ):ℝ) • exclusiveCreatedLabel τ q s c := by
  by_cases hq : q∈Set.range s
  · have hz : exclusiveCreatedLabel τ q s c=0 := by ext i j; simp [exclusiveCreatedLabel,hq]
    simp [hz]
  let e := Fin.Embedding.cons s hq
  let U := Finset.univ.map e
  have hU (r : Fin m) : r∈U ↔ r=q ∨ r∈Set.range s := by
    change r∈Finset.univ.map e ↔ _
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    change r∈Set.range (Fin.cons q s) ↔ _
    rw [Fin.range_cons]
    rfl
  simp_rw [← hU]
  rw [show (∑r : Fin m,if r∈U then 0 else exclusiveCreatedLabel τ q s c)=
      ∑r ∈ Uᶜ,exclusiveCreatedLabel τ q s c from by
    have ht (r : Fin m) : (if r∈U then 0 else exclusiveCreatedLabel τ q s c) = (if r∉U then exclusiveCreatedLabel τ q s c else 0) := by by_cases h : r∈U <;> simp [h]
    simp_rw [ht]
    rw [←Finset.sum_filter]
    congr 1
    ext r
    simp]
  simp only [Finset.sum_const,Finset.card_compl,U,Finset.card_map,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

private theorem sum_deleted_orientation (τ : FramedShape) :
    (∑r : Fin m,deletedExclusiveOrientation (d:=d) τ r)=
      ((m-(τ.squares+1):ℕ):ℝ) • exclusiveOrientation τ := by
  unfold deletedExclusiveOrientation exclusiveOrientation
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => available_labels τ q s c)

theorem sum_deleted_exclusive (τ : FramedShape) :
    (∑r : Fin m,deletedExclusiveSource (d:=d) τ r)=
      ((m-(τ.squares+1):ℕ):ℝ) • exclusiveSource τ := by
  simp only [deletedExclusiveSource,exclusiveSource,Finset.sum_add_distrib,←Matrix.transpose_sum,
    sum_deleted_orientation,smul_add,Matrix.transpose_smul]

noncomputable def availableExclusivePolynomial (H : FramedCombination) (T : ℕ) : PolyMat (Fin m × Fin d) d :=
  ∑j : Fin (T+1),(-(-1:ℝ)^j.val) • ∑τ∈H.support,H τ •
    (((m-((FramedShape.stem j.val τ).squares+1):ℕ):ℝ) • exclusiveSource (FramedShape.stem j.val τ))

theorem deleted_mask_mean {p : ℝ} (hp : 0< p) (hu : p<1) (H : FramedCombination) (T : ℕ) :
    (∑r : Fin m,∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) •
      compensatedPassivePolynomial (d:=d) p H T b) = availableExclusivePolynomial H T := by
  unfold compensatedPassivePolynomial availableExclusivePolynomial
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs =>
    enter [2,b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  let X := FramedShape.stem j.val τ
  have h (r : Fin m) := deleted_exclusive_mask (d:=d) hp hu X r
  rw [←sum_deleted_exclusive]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [h r,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [smul_smul]
  congr 1
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `raw_split` -/

section

/-! # The raw deleted measurement lift splits into its centered active sum and exact conditional mean -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion FreshQuadraticGate RadialRowDecoupling MPInsertion.GaussianIBP
  GaussianMehler DoubleHit CompressedLiftGram VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def rawDeletedLift (H : FramedCombination) (T : ℕ) (v : RowStat d m) : Mat d :=
  offdiagLift v (fun r => MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H T r))

noncomputable def availableExclusiveEval (H : FramedCombination) (T : ℕ) (v : RowStat d m) : Mat d :=
  evalPolyMatrix (fun x => v x.1 x.2) (availableExclusivePolynomial H T)

noncomputable def maskedCenteredLift (p : ℝ) (H : FramedCombination) (T : ℕ) (b : Fin m → Bool) (v : RowStat d m) : Mat d :=
  ∑r : Fin m,if b r=true then activeSummand (evalPolyMatrix (fun x => v x.1 x.2) (compensatedPassivePolynomial p H T b)) (v r) else 0

private theorem split_row {p : ℝ} (hp : 0< p) (hu : p<1) (H : FramedCombination) (T : ℕ)
    (r : Fin m) (v : RowStat d m) :
    MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H T r) • offdiagFeature v r=
      ∑b : Fin m → Bool,(if b r=true then maskMass p b else 0) •
      measuredRow (evalPolyMatrix (fun x => v x.1 x.2) (compensatedPassivePolynomial p H T b)) (v r) := by
  simp only [signed_deleted_mask hp hu,map_sum,MvPolynomial.smul_eval,sourceConstraintRow_eval,Finset.sum_smul,
    measuredRow,smul_smul,offdiagFeature,offdiagRow]
  rfl

theorem raw_deleted_split {p : ℝ} (hp : 0< p) (hu : p<1) (H : FramedCombination) (T : ℕ) (v : RowStat d m) :
    rawDeletedLift H T v - (2/(d:ℝ)^2) • availableExclusiveEval H T v=
      ∑b : Fin m → Bool,maskMass p b • maskedCenteredLift p H T b v := by
  rw [rawDeletedLift,offdiagLift_eq_sum,availableExclusiveEval,←deleted_mask_mean hp hu]
  simp only [split_row hp hu,map_sum,map_smul,Finset.smul_sum,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [maskedCenteredLift,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp_all only [activeSummand,smul_sub,zero_smul,smul_zero,sub_zero,smul_smul,mul_comm]

theorem masked_centered_select {p : ℝ} {n k : ℕ} (H : FramedCombination) (T : ℕ)
    (b : Fin m → Bool) (e : Fin n ↪ Fin m) (he : ∀r,b r=false ↔ r∈Set.range e)
    (f : Fin k ↪ Fin m) (hf : ∀r,b r=true ↔ r∈Set.range f) (v : RowStat d m) :
    maskedCenteredLift p H T b v = centeredMeasuredSum (compensatedExclusiveMatrix p H T (fun i => v (e i))) (fun j => v (f j)) := by
  rw [maskedCenteredLift,compensated_passive_eval p H T e b he,←Finset.sum_filter]
  have hS : Finset.univ.filter (fun r => b r=true)=Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact hf i
  rw [hS,Finset.sum_image f.injective.injOn]
  rfl

theorem compensated_exclusive_poly (p : ℝ) (H : FramedCombination) (T n : ℕ) :
    polyEntries (d:=d) (n:=n) (compensatedExclusiveMatrix p H T) := by
  intro i k
  simp only [compensatedExclusiveMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply IsPolyFn.sum _
  intro j _
  apply IsPolyFn.smul
  apply IsPolyFn.sum _
  intro τ _
  exact ((show IsPolyFn (fun v : RowStat d n => evalPolyMatrix (fun x => v x.1 x.2) (exclusiveSource (FramedShape.stem j.val τ)) i k) from ⟨_,fun _ => rfl⟩).smul _).smul _

theorem compensated_exclusive_symm (p : ℝ) (H : FramedCombination) (T : ℕ) (v : RowStat d m) :
    (compensatedExclusiveMatrix p H T v).IsSymm := by
  have he (X : PolyMat (Fin m × Fin d) d) : evalPolyMatrix (fun x => v x.1 x.2) Xᵀ = (evalPolyMatrix (fun x => v x.1 x.2) X)ᵀ := rfl
  change (compensatedExclusiveMatrix p H T v)ᵀ=_
  simp only [compensatedExclusiveMatrix,Matrix.transpose_sum,Matrix.transpose_smul,exclusiveSource,map_add,
    Matrix.transpose_add,he,Matrix.transpose_transpose,add_comm]

theorem compensated_exclusive_diag (p : ℝ) (H : FramedCombination) (T : ℕ) (v : RowStat d m) (i : Fin d) :
    compensatedExclusiveMatrix p H T v i i=0 := by
  have h (τ : FramedShape) (q : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
      exclusiveCreatedLabel τ q s c i i=0 := by unfold exclusiveCreatedLabel; split <;> tauto
  simp only [compensatedExclusiveMatrix,exclusiveSource,exclusiveOrientation,evalPolyMatrix_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,h,Finset.sum_const_zero,zero_add,map_zero,smul_zero]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
