import graph.polynomial.vertical.centered_pair_energy
import graph.graph.isotropy
import graph.polynomial.vertical.column_quadratic_score

/-!
# Column bias common

This module collects the following parts, each in its own section:

- `coefficient_exchange`: Exchangeability of ordered pairs of physical coordinate replacements
- `column_bias_common`: Reconstructing the original coefficient differences from one passive field per mask
-/

/-! ## `coefficient_exchange` -/

section

/-! # Exchangeability of ordered pairs of physical coordinate replacements -/
open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof CompressedLiftGram
variable {d m : ℕ}

theorem restore_permute (v : Fin m→ Fin d→ℝ) (π : Equiv.Perm (Fin d)) (i : Fin d) (x : Fin m→ℝ) :
    restoreColumn (fun r k=>v r (π k)) i x=(fun r k=>restoreColumn v (π i) x r (π k)) := by
  ext r k
  simp only [restoreColumn,EmbeddingLike.apply_eq_iff_eq]

theorem sourceSquareCoefficient_permute (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    sourceSquareCoefficient H (fun r k=>v r (π k)) i=sourceSquareCoefficient H v (π i) := by
  have he (x : Fin m→ℝ) : restoredMeasurement H (fun r k=>v r (π k)) i x=restoredMeasurement H v (π i) x := by
    simpa only [restoredMeasurement,restore_permute] using measured_source_permute_columns H (restoreColumn v (π i) x) π
  ext s r;simp only [sourceSquareCoefficient,he]

theorem coefficientRefreshCost_permute (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
    (π : Equiv.Perm (Fin d)) (i j : Fin d) :
    coefficientRefreshCost H (fun r k=>v r (π k)) i j=coefficientRefreshCost H v (π i) (π j) := by
  simp only [coefficientRefreshCost,restore_permute,sourceSquareCoefficient_permute]

theorem refresh_energy_exchange (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns) {i j a b : Fin d}
    (hij : i≠j) (hab : a≠b) :
    (∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v i j ∂gaussianSample d m)=
      ∫v,coefficientRefreshCost H v a b ∂gaussianSample d m := by
  let e := Equiv.swap i a
  let π := e.trans (Equiv.swap (e j) b)
  have hie : e i=a := Equiv.swap_apply_left _ _
  have hne : e j≠a := fun h=>hij.symm (e.injective (h.trans hie.symm))
  have hi : π i=a := by simp only [π,Equiv.trans_apply,hie,Equiv.swap_apply_of_ne_of_ne hne.symm hab]
  have hj : π j=b := Equiv.swap_apply_left _ _
  let f := fun v : Fin m→ Fin d→ℝ=>coefficientRefreshCost H v i j
  let S := fun (v : Fin m→ Fin d→ℝ) r k=>v r (π k)
  have h := measurePreserving_permuteSample d m π
  have hf : AEStronglyMeasurable f (Measure.map S (gaussianSample d m)) := by rw [show Measure.map S _=_ from h.map_eq];exact (coefficientRefreshCost_integrable H hH i j).aestronglyMeasurable
  calc
    _ = (∫v,f v ∂Measure.map S (gaussianSample d m)) := by rw [show Measure.map S _=_ from h.map_eq]
    _ = ∫v,f (S v) ∂gaussianSample d m := integral_map h.measurable.aemeasurable hf
    _ = _ := by simp only [f,S,coefficientRefreshCost_permute,hi,hj]

theorem total_refresh_energy_eq (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (i j : Fin d) (hij : i≠j) :
    (∑a : Fin d,∑b∈Finset.univ.erase a,(∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v a b ∂gaussianSample d m))=
      (d:ℝ)*((d:ℝ)-1)*(∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v i j ∂gaussianSample d m) := by
  let E := ∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v i j ∂gaussianSample d m
  calc
    _ = ∑a : Fin d,∑_b∈Finset.univ.erase a,E := Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl
      (fun b hb=>refresh_energy_exchange H hH (Finset.ne_of_mem_erase hb).symm hij)
    _ = _ := by simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
                  nsmul_eq_mul,Nat.cast_sub hd,Nat.cast_one,E,mul_assoc]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_common` -/

section

/-! # Reconstructing the original coefficient differences from one passive field per mask -/
open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion HorizontalPins RadialRowDecoupling
variable {d m : ℕ}

abbrev ActiveColumnPair (M : Fin d→ Bool) := {a : Fin d×Fin d // a.1≠a.2 ∧ M a.1=true ∧ M a.2=true}

/-- The same quadratic field tests every active column. Only the exterior labels of the mask enter its coefficients. -/
noncomputable def maskedSquareResponse (H : FramedCombination) (p : ℝ) (M : Fin d→ Bool)
    (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) : Mat m :=
  fun s r=>if h : Nonempty (ActiveColumnPair M) then
    let a := (Classical.choice h).val
    maskProjectAt p M v (fun w=>centeredPairResponse H w a.1 a.2 x s r)
  else 0

def PairFourierSupported (H : FramedCombination) (d m : ℕ) : Prop :=
  ∀(i j : Fin d),i≠j → ∀(x : Fin m→ℝ) (s r : Fin m),
    ∃f : FourierIndex d m→ℝ,(∀t,f t≠0 → i∉occupiedColumns t ∧ j∉occupiedColumns t) ∧
      (fun v=>centeredPairResponse H v i j x s r)=columnFourierSum f

theorem pairFourierSupported_of_regular (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) : PairFourierSupported H d m := by
  intro i j hij x s r
  obtain ⟨f,hf,he⟩ := centeredPairResponse_fourier H N hH hij x s r
  exact ⟨f,fun t ht=>⟨(hf t ht).1,(hf t ht).2.1⟩,he⟩

private theorem pair_permutation (M : Fin d→ Bool) (q a : ActiveColumnPair M) :
    ∃π : Equiv.Perm (Fin d),π q.val.1=a.val.1 ∧ π q.val.2=a.val.2 ∧ ∀k,M k=false → π k=k := by
  let e := Equiv.swap q.val.1 a.val.1
  have hi : e q.val.1=a.val.1 := Equiv.swap_apply_left _ _
  have hn : e q.val.2≠a.val.1 := fun h=>q.property.1.symm (e.injective (h.trans hi.symm))
  have hfix (k : Fin d) (hk : M k=false) : e k=k := by
    exact Equiv.swap_apply_of_ne_of_ne (fun h=>by rw [h,q.property.2.1] at hk;contradiction)
      (fun h=>by rw [h,a.property.2.1] at hk;contradiction)
  refine ⟨e.trans (Equiv.swap (e q.val.2) a.val.2),?_,Equiv.swap_apply_left _ _,?_⟩
  · simp only [Equiv.trans_apply,hi,Equiv.swap_apply_of_ne_of_ne hn.symm a.property.1]
  · intro k hk
    rw [Equiv.trans_apply,hfix k hk]
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun h=>by have := e.injective ((hfix k hk).trans h);rw [this,q.property.2.2] at hk;contradiction
    · exact fun h=>by rw [h,a.property.2.2] at hk;contradiction

theorem centeredPairResponse_permute (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
    (π : Equiv.Perm (Fin d)) (i j : Fin d) (x : Fin m→ℝ) :
    centeredPairResponse H (fun r k=>v r (π k)) i j x=centeredPairResponse H v (π i) (π j) x := by
  simp only [centeredPairResponse,pairSquareResponse,restore_permute,sourceSquareCoefficient_permute]

theorem maskedSquareResponse_active (hd : 0< d) (H : FramedCombination) (hF : PairFourierSupported H d m)
    (p : ℝ) (M : Fin d→ Bool) (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) {i j : Fin d}
    (hij : i≠j) (hi : M i=true) (hj : M j=true) (s r : Fin m) :
    maskedSquareResponse H p M v x s r=maskProjectAt p M v (fun w=>centeredPairResponse H w i j x s r) := by
  let a : ActiveColumnPair M := ⟨⟨i,j⟩,hij,hi,hj⟩
  have hn : Nonempty (ActiveColumnPair M) := ⟨a⟩
  let q := Classical.choice hn
  obtain ⟨π,h1,h2,hfix⟩ := pair_permutation M q a
  change π q.val.1=i at h1
  change π q.val.2=j at h2
  obtain ⟨f,_,hf⟩ := hF q.val.1 q.val.2 q.property.1 x s r
  rw [maskedSquareResponse,dite_eq_left hn]
  have h := maskProjectAt_permute hd p M v π hfix (fun w=>centeredPairResponse H w q.val.1 q.val.2 x s r) ⟨f,hf⟩
  simpa only [centeredPairResponse_permute,h1,h2,q] using h.symm

theorem maskedSquareResponse_reconstruct (hd : 0< d) (H : FramedCombination) (hF : PairFourierSupported H d m)
    (p : ℝ) (hp : p≠0) (hc : 1-p≠0) (v : Fin m→ Fin d→ℝ) (i j : Fin d) (hij : i≠j) (r s : Fin m) :
    sourceSquareCoefficient H v i s r-sourceSquareCoefficient H v j s r=
      (p^2)⁻¹*∑M,maskMass p M*(if M i=true ∧ M j=true then maskedSquareResponse H p M v (fun a=>v a j) s r-
        maskedSquareResponse H p M v (fun a=>v a i) s r else 0) := by
  let Q := fun (M : Fin d→ Bool) (x : Fin m→ℝ)=>maskedSquareResponse H p M v x s r
  have hsum (x : Fin m→ℝ) :
      (∑M : Fin d→ Bool,if M i=true ∧ M j=true then maskMass p M*Q M x else 0)=p^2*centeredPairResponse H v i j x s r := by
    obtain ⟨f,hf,he⟩ := hF i j hij x s r
    have Hf : (∑M : Fin d→ Bool,if M i=true ∧ M j=true then maskMass p M*Q M x else 0)=
        ∑M : Fin d→ Bool,if M i=true ∧ M j=true then maskMass p M*columnFourierSum (columnMaskFourier p M f) v else 0 := by
      apply Finset.sum_congr rfl;intro M _
      by_cases h : M i=true ∧ M j=true
      · simp only [h,Q,maskedSquareResponse_active hd H hF p M v x hij h.1 h.2,he,
          maskProjectAt,LinearMap.coe_mk,AddHom.coe_mk,columnAnalysis_synthesis hd]
      · simp [h]
    rw [Hf,marked_column_reconstruction hp hc hij f hf v,←he]
  let a := fun t=>v t j
  let b := fun t=>v t i
  have hsplit : (∑M : Fin d→ Bool,maskMass p M*(if M i=true ∧ M j=true then Q M a-Q M b else 0))=
      (∑M : Fin d→ Bool,if M i=true ∧ M j=true then maskMass p M*Q M a else 0)-
        (∑M : Fin d→ Bool,if M i=true ∧ M j=true then maskMass p M*Q M b else 0) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro M _
    by_cases h : M i=true ∧ M j=true <;> simp [h,mul_sub]
  have h := congrFun (congrFun (sourceSquareCoefficient_centered_pair_sub H v hij) s) r
  change _=(p^2)⁻¹*∑M,maskMass p M*(if M i=true ∧ M j=true then Q M a-Q M b else 0)
  rw [hsplit,hsum,hsum,←mul_sub,inv_mul_cancel_left₀ (pow_ne_zero _ hp)]
  exact h

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
