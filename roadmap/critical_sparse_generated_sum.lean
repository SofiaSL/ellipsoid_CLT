import roadmap.critical_native_wick_base_sum
import roadmap.critical_first_fourth_incidence

/-! # Generated bases in the signed exceptional-incidence sum -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals HorizontalPins

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private def sparsePattern {n : ℕ} (ts : Fin (4*(n+2)) → DerivationTree)
    (Y : PatternWickWitness (Shapes ts)) : Prop :=
  let z := (dimensionDeficit ts Y.1).toNat
  2≤ z ∧ z≤5 ∧ ¬SourceIncidenceWindow z (nativePinMembership (n:=n) (p:=Y.1) (alternatingFlip 2))

/-- The signed contribution from the exceptional-incidence terms generated
by their own Wick pairing and four literal marks. -/
noncomputable def generatedSparseDeficitSum {n : ℕ} (d m : ℕ) (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) : ℝ :=
  ∑C : Fin 4 → Bool, ∑X : SupportedOriginalWickInput f (4*(n+2)),
    if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧
        sparsePattern X.trees X.2 ∧ IsMarkedFourthBase X.trees X.pattern X.witness
    then collisionFourthTerm d m C X else 0

/-- Absolute mass of the distinct generated bases at deficits two through
four over the observed words. The definition counts each possible mate
once on its pattern, independently of the number of possible marks. -/
noncomputable def observedFourthBaseMass {n : ℕ} (d m : ℕ) (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) : ℝ :=
  ∑w : Fin (4*(n+2)) → f.support,
    if ∀i,P (unflattenOriented (alternatingFlip 2) w i) then
      (∏i,|f (w i).val|)*∑B∈strictFourthBases (fun i => (w i).val),
        actualWickLabelFactor (fun i => (w i).val) d m B.1
    else 0

/-- The original signed sparse remainder differs from the signed sum over
generated bases by at most 65536 N²/d times the observed base mass.
This comparison retains all signs on the generated terms. -/
theorem sparseDeficitSum_sub_generated {n d m N : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop)
    (volume : ∀w : Fin (4*(n+2)) → f.support, (∀i,P (unflattenOriented (alternatingFlip 2) w i)) →
      ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N)
    (hN : 8≤ N) (cap : N^6≤ d) (hm : d^2≤8*m) :
    |sparseDeficitSum d m f P-generatedSparseDeficitSum d m f P| ≤
      observedFourthBaseMass d m f P*(65536*(N:ℝ)^2/d) := by
  classical
  let ok (w : Fin (4*(n+2)) → f.support) := ∀i,P (unflattenOriented (alternatingFlip 2) w i)
  let ts (w : Fin (4*(n+2)) → f.support) := fun i => (w i).val
  let rem (C : Fin 4 → Bool) (w : Fin (4*(n+2)) → f.support) (Y : PatternWickWitness (Shapes (ts w))) :=
    if ok w ∧ sparsePattern (ts w) Y ∧ ¬IsMarkedFourthBase (ts w) Y.1 Y.2
    then collisionFourthTerm d m C ⟨w,Y⟩ else 0
  let mass (w : Fin (4*(n+2)) → f.support) := if ok w then (∏i,|f (w i).val|)*
    ∑B∈strictFourthBases (ts w),actualWickLabelFactor (ts w) d m B.1 else 0
  let rate := 4096*(N:ℝ)^2/d
  have split : sparseDeficitSum d m f P-generatedSparseDeficitSum d m f P=
      ∑C : Fin 4 → Bool, ∑w : Fin (4*(n+2)) → f.support,∑Y,rem C w Y := by
    unfold sparseDeficitSum generatedSparseDeficitSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C _
    rw [←Finset.sum_sub_distrib,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro Y _
    by_cases ho : ok w <;> by_cases hs : sparsePattern (ts w) Y <;>
      by_cases hg : IsMarkedFourthBase (ts w) Y.1 Y.2 <;>
      simp_all only [rem,sparsePattern,ok,ts,
        SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness,and_true,and_false,
        true_and,false_and,not_true_eq_false,not_false_eq_true,ite_true,ite_false,sub_zero,sub_self]
  have word (C : Fin 4 → Bool) (w : Fin (4*(n+2)) → f.support) :
      (∑Y,|rem C w Y|) ≤ mass w*rate := by
    by_cases ho : ok w
    · let A := Finset.univ.filter fun Y : PatternWickWitness (Shapes (ts w)) =>
        sparsePattern (ts w) Y ∧ ¬IsMarkedFourthBase (ts w) Y.1 Y.2
      have val := collisionFourthTerm_strict_sum C w (volume w ho) hN cap hm A
        (fun Y h => by
          have bound := (Finset.mem_filter.mp h).2.1.2.1
          change (dimensionDeficit (ts w) Y.1).toNat≤5 at bound
          change dimensionDeficit (ts w) Y.1≤5
          omega) (fun Y h => (Finset.mem_filter.mp h).2.2)
      change _≤_ at val
      rw [Finset.sum_filter] at val
      simp only [mass,ho,ite_true]
      apply le_trans _ val
      apply Finset.sum_le_sum
      intro Y _
      dsimp only [rem]
      rw [if_congr (and_iff_right ho) rfl rfl]
      split_ifs <;> simp
    · simp [rem,mass,ho]
  rw [split]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun C _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans (word C w))))).trans_eq
  simp only [←Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  change ((2^4:ℕ):ℝ)*observedFourthBaseMass d m f P*rate=_
  dsimp only [rate]
  norm_num
  ring

end EllipsoidFitting.Roadmap.HorizontalTasks
