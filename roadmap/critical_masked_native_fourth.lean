import graph.polynomial.collision.critical_fourth

/-! # Masked four-copy Gaussian trace

The mask is an arbitrary predicate on each complete supported chronological
word, including its source. It remains attached to that word in every
orientation and every centered or nonbacktracking sector. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

noncomputable local instance maskedNativeFourthWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Restrict the actual signed source and complete tail before integrating
the nonfresh and centered backtrack sectors. -/
noncomputable def maskedNativeSector {d m n : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) (centered : Bool) (x : Fin m → Fin d → ℝ) : Mat d :=
  ∑w : Fin (n+2) → f.support,(if P w then ∏i,f (w i).val else 0) • headCollisionSectorMatrix
    (Cactus.encode (w 0).val) (fun i => Cactus.encode (w i.succ).val) centered x

private theorem masked_sector_original_words {c n d m : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) (C flip : Fin c → Bool) :
    (∫v : Fin m → Fin d → ℝ,(List.ofFn (fun i : Fin c => orientedMatrix (maskedNativeSector f P (C i) v) (flip i))).prod.trace
      ∂gaussianSample d m)=
    ∑w : Fin (c*(n+2)) → f.support,if ∀i,P (unflattenOriented flip w i) then (∏j,f (w j).val)*
      (∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun i : Fin c => orientedMatrix
        (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (w a).val) flip i))
          (fun a => Cactus.encode (recoveredTail (fun a => (w a).val) flip i a)) (C i) v) (flip i))).prod.trace
          ∂gaussianSample d m) else 0 := by
  let g (w : Fin (n+2) → f.support) := if P w then ∏i,f (w i).val else 0
  have expand : (∫v : Fin m → Fin d → ℝ,(List.ofFn (fun i : Fin c => orientedMatrix (maskedNativeSector f P (C i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑w : Fin c → Fin (n+2) → f.support,(∏i,g (w i))*(∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun i : Fin c => orientedMatrix
        (headCollisionSectorMatrix (Cactus.encode (w i 0).val) (fun a => Cactus.encode (w i a.succ).val) (C i) v) (flip i))).prod.trace
          ∂gaussianSample d m) := by
    simp_rw [maskedNativeSector,orientedMatrix_sum,orientedMatrix_smul,matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
    · intro w _
      exact ((matrixProduct_trace_isPolyFn _ (native_oriented_sector_isPolyFn (fun i j => (w i j).val) C flip)).integrable).const_mul _
  rw [expand]
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro w
  have he (i : Fin c) : unflattenOriented flip (flattenOriented flip w) i=w i :=
    congrFun ((orientedWordEquiv flip).symm_apply_apply w) i
  have hrec (i : Fin c) (j : Fin (n+2)) :
      unflattenOriented flip (fun a => (flattenOriented flip w a).val) i j=(w i j).val :=
    congrArg Subtype.val (congrFun (he i) j)
  simp only [orientedWordEquiv,Equiv.coe_fn_mk,recoveredSource,recoveredTail,hrec,he]
  by_cases h : ∀i,P (w i)
  · rw [ite_eq_left h,prod_flattenOriented flip w (fun a => f a.val)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi : g (w i)=0),zero_mul]

/-- The fourth trace of a masked random collision is the signed sum over
the actual Wick inputs for which every oriented chronological word passes
the same mask. No inter-copy or within-copy overlap condition is relaxed. -/
theorem masked_native_fourth_trace {d m n : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) :
    (∫v : Fin m → Fin d → ℝ,let A := ∑b : Bool,maskedNativeSector f P b v
      ((A*A.transpose)^2).trace ∂gaussianSample d m)=
    ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
      if ∀i,P (unflattenOriented (alternatingFlip 2) X.1 i) then collisionFourthTerm d m C X else 0 := by
  let flip := alternatingFlip 2
  have one (C : Fin 4 → Bool) :
      (∫v : Fin m → Fin d → ℝ,(List.ofFn (fun i : Fin 4 => orientedMatrix (maskedNativeSector f P (C i) v) (flip i))).prod.trace
        ∂gaussianSample d m)=∑X : SupportedOriginalWickInput f (4*(n+2)),
          if ∀i,P (unflattenOriented flip X.1 i) then collisionFourthTerm d m C X else 0 := by
    rw [masked_sector_original_words,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : ∀i,P (unflattenOriented flip w i)
    · simp only [hw,ite_true]
      rw [integral_trace_recovered_mixed_sectors _ _ _ (by omega),Fintype.sum_sigma,Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [collisionFourthTerm]
      by_cases hp : recoveredPatternSector (fun i => (w i).val) C flip p
      · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro W _
        simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
        split_ifs <;> simp_all [flip]
      · simp [hp,flip,SupportedOriginalWickInput.pattern]
    · simp [hw]
  have he (v : Fin m → Fin d → ℝ) :
      (((∑b : Bool,maskedNativeSector f P b v)*(∑b : Bool,maskedNativeSector f P b v).transpose)^2).trace=
      ∑C : Fin 4 → Bool,(List.ofFn (fun i => orientedMatrix (maskedNativeSector f P (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    simp_rw [orientedMatrix_sum]
    rw [matrixProduct_sum,Matrix.trace_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun C _ => one C
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    simp only [maskedNativeSector,orientedMatrix_sum,orientedMatrix_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun w _ => (native_oriented_sector_isPolyFn (fun _i l => (w l).val) C flip i j k).smul _)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
