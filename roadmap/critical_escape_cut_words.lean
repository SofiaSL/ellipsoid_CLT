import graph.actual.collision

/-! # Collision words left by a cost cutoff

Subtracting the truncated collision matrix removes an entire word precisely
when all of its trees meet the cutoff. In an alternating matrix product the
restriction applies independently to each oriented copy of the word.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments

private def shortWord {l : ℕ} (T : ℕ) (w : Fin l → DerivationTree) : Prop := ∀ j, (w j).cost≤ T

/-- Every copy of the original oriented word contains a tree above the cutoff. -/
def EveryCopyLong {c l : ℕ} (T : ℕ) (flip : Fin c → Bool) (ts : Fin (c*l) → DerivationTree) : Prop :=
  ∀ i, ¬shortWord T (unflattenOriented flip ts i)

private noncomputable def shortWordEquiv {l : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) :
    (Fin l → (f.filter (fun t => t.cost≤ T)).support) ≃
      {w : Fin l → f.support // shortWord T (fun i => (w i).val)} where
  toFun w := ⟨fun i => ⟨(w i).val,(Finset.mem_filter.mp (w i).property).1⟩,
    fun i => (Finset.mem_filter.mp (w i).property).2⟩
  invFun w i := ⟨(w.val i).val,Finset.mem_filter.mpr ⟨(w.val i).property,w.property i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def longCoeff {l : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (w : Fin l → f.support) : ℝ :=
  if shortWord T (fun i => (w i).val) then 0 else ∏ i,f (w i).val

private theorem cut_sector {n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (b : Bool) (v : Fin m → Fin d → ℝ) :
    randomCollisionLevel f n b v-randomCollisionLevel (f.filter (fun t => t.cost≤ T)) n b v =
      ∑ w : Fin (n+2) → f.support, longCoeff T f w • headCollisionSectorMatrix
        (Cactus.encode (w 0).val) (fun j => Cactus.encode (w j.succ).val) b v := by
  classical
  let S (w : Fin (n+2) → DerivationTree) := headCollisionSectorMatrix (Cactus.encode (w 0)) (fun j => Cactus.encode (w j.succ)) b v
  let F (w : Fin (n+2) → f.support) := (∏ i,f (w i).val) • S (fun i => (w i).val)
  let P (w : Fin (n+2) → f.support) := shortWord T (fun i => (w i).val)
  have hshort : randomCollisionLevel (f.filter (fun t => t.cost≤ T)) n b v = ∑ w, if P w then F w else 0 := by
    rw [randomCollisionLevel_eq_supported_words]
    calc _ = ∑ w : {w // P w}, F w.val := by
           apply Fintype.sum_equiv (shortWordEquiv T f)
           intro w
           dsimp only [F,shortWordEquiv,Equiv.coe_fn_mk,S]
           congr 1
           apply Finset.prod_congr rfl
           intro i _
           exact Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp (w i).property).2
         _ = _ := by
           rw [←Finset.sum_filter]
           exact (Finset.sum_subtype _ (by intro w; simp) _).symm
  rw [hshort,randomCollisionLevel_eq_supported_words,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w
  · simp [longCoeff,P,F,S,h]
  · simp [longCoeff,P,F,h]

private theorem cut_sector_product {c n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (C flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (C i) v-
      randomCollisionLevel (f.filter (fun t => t.cost≤ T)) n (C i) v) (flip i))).prod.trace ∂gaussianSample d m) =
    ∑ w : Fin c → Fin (n+2) → f.support, (∏ i,longCoeff T f (w i))*
      (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix (headCollisionSectorMatrix
        (Cactus.encode (w i 0).val) (fun j => Cactus.encode (w i j.succ).val) (C i) v) (flip i))).prod.trace ∂gaussianSample d m) := by
  simp_rw [cut_sector,orientedMatrix_sum,orientedMatrix_smul,matrixProduct_sum,Matrix.trace_sum]
  simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro w _
    exact ((matrixProduct_trace_isPolyFn _ (native_oriented_sector_isPolyFn
      (fun i j => (w i j).val) C flip)).integrable).const_mul _

/-- The native product of cutoff differences has exactly the original signed
word expansion restricted to an above-cutoff tree in every copy. -/
theorem cut_sector_original_words {c n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (C flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (C i) v-
      randomCollisionLevel (f.filter (fun t => t.cost≤ T)) n (C i) v) (flip i))).prod.trace ∂gaussianSample d m) =
    ∑ w : Fin (c*(n+2)) → f.support, if EveryCopyLong T flip (fun a => (w a).val) then
      (∏ j,f (w j).val)*(∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix
        (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (w a).val) flip i))
          (fun a => Cactus.encode (recoveredTail (fun a => (w a).val) flip i a)) (C i) v) (flip i))).prod.trace
            ∂gaussianSample d m) else 0 := by
  classical
  rw [cut_sector_product]
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro w
  have hrec (i : Fin c) (j : Fin (n+2)) :
      unflattenOriented flip (fun a => (flattenOriented flip w a).val) i j=(w i j).val := by
    change (flattenOriented flip w (finProdFinEquiv (i,if flip i then j.rev else j))).val=(w i j).val
    rw [flattenOriented_place]
    cases h : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  have hfun (i : Fin c) : unflattenOriented flip (fun a => (flattenOriented flip w a).val) i=(fun j => (w i j).val) := funext (hrec i)
  simp only [orientedWordEquiv,Equiv.coe_fn_mk,EveryCopyLong,hfun,recoveredSource,recoveredTail,hrec]
  by_cases h : ∀ i, ¬shortWord T (fun j => (w i j).val)
  · rw [ite_eq_left h,prod_flattenOriented flip w (fun a => f a.val)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => ite_eq_right (h i)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : longCoeff T f (w i)=0 := ite_eq_left (not_not.mp hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,zero_mul]

end EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
