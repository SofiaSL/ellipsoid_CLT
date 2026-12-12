import roadmap.critical_nonback_cost_contact
import graph.polynomial.horizontal.unpaired
import graph.vertical.initial.trace.moment

/-! # Fourth moments of restricted first-contact labels

A product of labeled tree weights has nonnegative Gaussian integral. This
allows a deterministic subset of nonbacktracking pairs to be compared in
fourth trace moment with the uncentered native sector with absolute coefficients.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  HorizontalJoin HorizontalChainMoments ActualMixedCollision InitialWrapHermite
  NonnegativeMoments ShortCollision CorePhysical
open private pairSector_poly from roadmap.critical_nonback_geometry
open private filtered_pairs from roadmap.critical_nonback_geometry_deep
open private sector_eq from roadmap.critical_minimum_deficit

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem integral_pair_weights_nonneg (w : Fin 4 → PairRecord f d m) :
    0 ≤ ∫ v, ∏ i, (w i).2.2.weight v ∂gaussianSample d m := by
  let τ : Fin 4 ⊕ Fin 4 → BipartiteShape :=
    Sum.elim (fun i => (Cactus.encode (w i).1.val).toShape)
      (fun i => (Cactus.encode (w i).2.1.val).toShape)
  let L : ∀ i, GraphLabels (τ i) d m
    | .inl i => ⟨(w i).2.2.leftSquare,(w i).2.2.leftCircle⟩
    | .inr i => ⟨(w i).2.2.rightSquare,(w i).2.2.rightCircle⟩
  simpa only [τ,L,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    PairLabeling.weight,Finset.prod_mul_distrib] using integral_prod_labelingWeight_nonneg τ L

private noncomputable def labeledCoefficient (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (z : PairRecord f d m) : ℝ :=
  if P z ∧ z.source=i ∧ z.target=j then a z.1 z.2.1 else 0

private theorem pair_entries_fourth (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin 4 → Fin d) :
    (∫ v, ∏ k, pairSector f a P v (i k) (j k) ∂gaussianSample d m) =
      ∑ w : Fin 4 → PairRecord f d m,
        (∏ k, labeledCoefficient a P (i k) (j k) (w k)) *
          ∫ v, ∏ k, (w k).2.2.weight v ∂gaussianSample d m := by
  let c := fun k => labeledCoefficient a P (i k) (j k)
  have hw (w : Fin 4 → PairRecord f d m) :
      IsPolyFn (fun v => ∏ k, (w k).2.2.weight v) := by
    apply IsPolyFn.prod
    intro k _
    exact ((Cactus.encode _).toShape.labelingWeight_isPolyFn _ _).mul
      ((Cactus.encode _).toShape.labelingWeight_isPolyFn _ _)
  have he (v : Fin m → Fin d → ℝ) (k : Fin 4) :
      pairSector f a P v (i k) (j k) = ∑ z, c k z*z.2.2.weight v := by
    unfold pairSector
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : P z ∧ z.source=i k ∧ z.target=j k <;> simp [c,labeledCoefficient,h]
  simp_rw [he,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [integral_finsetSum _ (fun w _ => (hw w).integrable.const_mul _)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

private theorem pair_entries_fourth_le (a A : f.support → f.support → ℝ)
    (P Q : PairRecord f d m → Prop)
    (ha : ∀ z i j, |labeledCoefficient a P i j z| ≤ labeledCoefficient A Q i j z)
    (i j : Fin 4 → Fin d) :
    (∫ v, ∏ k, pairSector f a P v (i k) (j k) ∂gaussianSample d m) ≤
      ∫ v, ∏ k, pairSector f A Q v (i k) (j k) ∂gaussianSample d m := by
  rw [pair_entries_fourth,pair_entries_fourth]
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_right _ (integral_pair_weights_nonneg w)
  apply (le_abs_self _).trans
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => ha _ _ _)

private theorem pair_trace_fourth (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) :
    (∫ v, let A := pairSector f a P v; ((A*A.transpose)^2).trace ∂gaussianSample d m) =
    ∑ e : TraceEndpoints 4 d, if CyclicTraceEndpoints e then
      (∫ v, ∏ k, pairSector f a P v (sourceEntryLeft (alternatingFlip 2) e k)
        (sourceEntryRight (alternatingFlip 2) e k) ∂gaussianSample d m) else 0 := by
  let X := pairSector f a P
  let V := fun (e : TraceEndpoints 4 d) (v : Fin m → Fin d → ℝ) =>
    ∏ k, X v (sourceEntryLeft (alternatingFlip 2) e k) (sourceEntryRight (alternatingFlip 2) e k)
  have hp (e : TraceEndpoints 4 d) : IsPolyFn (V e) :=
    IsPolyFn.prod _ (fun k _ => pairSector_poly f a P _ _)
  have he (v : Fin m → Fin d → ℝ) : ((X v*(X v).transpose)^2).trace =
      ∑ e : TraceEndpoints 4 d, if CyclicTraceEndpoints e then V e v else 0 := by
    rw [←product_alternatingMatrix,matrixProduct_trace_eq_cyclic_entries _ (by decide)]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hc : CyclicTraceEndpoints e
    · simp only [hc,ite_true,V]
      apply Finset.prod_congr rfl
      intro k _
      cases h : alternatingFlip 2 k <;> simp [orientedMatrix,sourceEntryLeft,sourceEntryRight,h]
    · simp [hc]
  change (∫ v, ((X v*(X v).transpose)^2).trace ∂gaussianSample d m) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun e _ => by
    by_cases h : CyclicTraceEndpoints e
    · simpa only [h,ite_true] using (hp e).integrable
    · simp [h])]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : CyclicTraceEndpoints e <;> simp [h,V,X]

/-- Every deterministic subfamily of the uncentered nonbacktracking pairs is
dominated in fourth trace moment by the same pairs with positive majorants. -/
theorem labeled_pair_fourth_le (a A : f.support → f.support → ℝ)
    (P Q : PairRecord f d m → Prop) (hPQ : ∀ z, P z → Q z)
    (hA : ∀ t u, 0 ≤ A t u) (ha : ∀ z, P z → |a z.1 z.2.1| ≤ A z.1 z.2.1) :
    (∫ v, let B := pairSector f a P v; ((B*B.transpose)^2).trace ∂gaussianSample d m) ≤
      ∫ v, let B := pairSector f A Q v; ((B*B.transpose)^2).trace ∂gaussianSample d m := by
  rw [pair_trace_fourth,pair_trace_fourth]
  apply Finset.sum_le_sum
  intro e _
  split_ifs with he
  · apply pair_entries_fourth_le
    intro z i j
    unfold labeledCoefficient
    by_cases hp : P z ∧ z.source=i ∧ z.target=j
    · have hq : Q z ∧ z.source=i ∧ z.target=j := ⟨hPQ z hp.1,hp.2⟩
      rw [ite_eq_left hp,ite_eq_left hq]
      exact ha z hp.1
    · rw [ite_eq_right hp,abs_zero]
      split <;> first | exact hA _ _ | exact le_rfl
  · exact le_rfl

private theorem filtered_absolute_pairs (f : DerivationTree →₀ ℝ) (T : ℕ) (v : Fin m → Fin d → ℝ) :
    nonbacktrackingCollisionLevel (shortInput T (absolute f)) 1 v =
      pairSector f (fun t u => (if t.val.cost ≤ T ∧ u.val.cost ≤ T then 1 else 0:ℝ) *
        (|f t.val| * |f u.val|)) terminalNonback v := by
  rw [shortInput,filtered_pairs]
  ext i j
  simp only [absolute_support,absolute_apply,pairSector,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Fintype.sum_sigma]
  rw [←Finset.sum_coe_sort f.support]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_coe_sort f.support]
  apply Finset.sum_congr rfl
  intro u _
  rw [nonbacktrackCollisionMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hn : ¬L.Fresh ∧ ¬L.Backtracks <;>
    by_cases hij : L.leftCircle (Cactus.encode t.val).toShape.left=i ∧
      L.rightCircle (Cactus.encode u.val).toShape.right=j <;>
    simp [terminalNonback,PairRecord.source,PairRecord.target,hn,hij,PairLabeling.entryWeight]

/-- The unsigned native fourth bound also applies to a signed deterministic
subfamily of the original labeled nonbacktracking pairs through cost `T`. -/
theorem truncated_pair_fourth_le {d m N T : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hR : 2*N ≤ m) (hC : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hbig : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ))
    (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*T+1 ≤ N)
    (a : f.support → f.support → ℝ) (ha : ∀ t u, |a t u| ≤ |f t.val*f u.val|)
    (P : PairRecord f d m → Prop) (hP : ∀ z, P z → terminalNonback z) :
    (∫ v, let B := pairSector f (fun t u => if t.val.cost ≤ T ∧ u.val.cost ≤ T then a t u else 0) P v
      ((B*B.transpose)^2).trace ∂gaussianSample d m) ≤ 2*(d:ℝ)^(-(1/4):ℝ) := by
  let g := shortInput T (absolute f)
  have hsupp : g.support = f.support.filter (fun t => t.cost ≤ T) := by
    simp [g,shortInput,Finsupp.support_filter]
  have hmass : VerticalTailVariance.orderedMass γ g ≤ 1 := by
    rw [show g=shortInput T (absolute f) from rfl,orderedMass_shortInput,absolute_support]
    simp only [absolute_apply,sq_abs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans hv
  have hnat := HorizontalPins.native_fourth_bound (n:=0) (S:=T) hd hn hm hm' hR hC hvol hbig hg hcal g
    (fun t ht => by rw [hsupp] at ht; exact hf t (Finset.mem_filter.mp ht).1)
    (fun t ht => by rw [hsupp] at ht; exact (Finset.mem_filter.mp ht).2) hmass (by simpa using hN)
  let A := fun (t u : f.support) => (if t.val.cost ≤ T ∧ u.val.cost ≤ T then 1 else 0:ℝ) *
      (|f t.val| * |f u.val|)
  have hab := labeled_pair_fourth_le (d:=d) (m:=m)
    (fun (t u : f.support) => if t.val.cost ≤ T ∧ u.val.cost ≤ T then a t u else 0) A P terminalNonback hP
    (fun t u => by dsimp [A]; split <;> positivity)
    (fun z _ => by
      by_cases ht : z.1.val.cost ≤ T ∧ z.2.1.val.cost ≤ T
      · simpa [A,ht,abs_mul] using ha z.1 z.2.1
      · simp [A,ht])
  apply hab.trans
  have he (v : Fin m → Fin d → ℝ) : pairSector f A terminalNonback v =
      nonbacktrackingCollisionLevel g 1 v := (filtered_absolute_pairs f T v).symm
  simp_rw [he]
  have h := sector_eq (n:=0) (d:=d) (m:=m) g (fun _ : Fin (2*2) => false) (by decide : 0 < 2)
  simp only [randomCollisionLevel,Bool.false_eq_true,ite_false,product_alternatingMatrix] at h
  rw [h]
  let C₀ := fun _ : Fin 4 => false
  change (∑ X : SupportedOriginalWickInput g (4*(0+2)), collisionFourthTerm d m C₀ X) ≤ _
  apply (Finset.sum_le_sum (fun X _ => le_abs_self _)).trans
  exact (Finset.single_le_sum (f:=fun C : Fin 4 → Bool =>
    ∑ X : SupportedOriginalWickInput g (4*(0+2)), |collisionFourthTerm d m C X|)
      (fun C _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ C₀)).trans hnat

end EllipsoidFitting.Roadmap.FirstFluctuation
