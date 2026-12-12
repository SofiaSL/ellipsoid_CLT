import roadmap.critical_gram_collision_approximation
import roadmap.critical_masked_trace_moment

/-! # Restoring the finite backtrack after truncating the random collision -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin ActualMixedCollision
open private pair_poly from roadmap.critical_horizontal_pair
open private selected_poly from roadmap.critical_masked_trace_moment

/-- At frequency one there are only two trees. The size cap already applies
to both. All higher frequencies use the complete-tail cost restriction. -/
noncomputable def gramApproximation {d m : ℕ} (f : DerivationTree →₀ ℝ) (S : ℕ) (B : ℕ → ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j=1 then randomCollisionPart f 1 v else selectedMode f S B j v

theorem gramApproximation_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (S : ℕ) (B : ℕ → ℝ)
    (j : ℕ) (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => gramApproximation f S B j v a b) := by
  rcases j with _|(_|j)
  · simpa [gramApproximation,selectedMode] using (IsPolyFn.const (0:ℝ) : IsPolyFn (fun _ : Fin m → Fin d → ℝ => (0:ℝ)))
  · have h₁ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0) f false a b
    have h₂ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0) f true a b
    simpa only [gramApproximation,ite_true,randomCollisionPart,Matrix.add_apply,randomCollisionLevel,
      Bool.false_eq_true,ite_false] using h₁.add h₂
  · have he : j+2 ≠ 1 := by omega
    simpa only [gramApproximation,ite_eq_right he] using selected_poly (d:=d) (m:=m) f S B (j+2) (by omega) a b

/-- The original collision differs from its selected random part by the
discarded tails and the finite backtrack. The second term is integrated on
the full sample using its ordinary trace-of-square bound. -/
theorem gramApproximation_error {d m j S : ℕ} (hd : 0< d) (hm : 0 < m) (hj : 1≤ j)
    (f : DerivationTree →₀ ℝ) (B : ℕ → ℝ) (G : Set (Fin m → Fin d → ℝ)) (hG : MeasurableSet G)
    {r E : ℝ} (hr : 0≤ r)
    (op : ∀v∈G, 2≤ j → ‖randomCollisionPart f j v-selectedMode f S B j v‖≤ r)
    (back : (∫v : Fin m → Fin d → ℝ,((backtrackNormCorrection f j v)^2).trace ∂gaussianSample d m) ≤ E) :
    (∫v in G, frobInner (semicircleCollision f j v-gramApproximation f S B j v)
      (semicircleCollision f j v-gramApproximation f S B j v) ∂gaussianSample d m) ≤ 2*d*r^2+2*E := by
  let μ := gaussianSample d m
  let A := gramApproximation (d:=d) (m:=m) f S B j
  let C := semicircleCollision (d:=d) (m:=m) f j
  let M := backtrackNormCorrection (d:=d) (m:=m) f j
  let R := randomCollisionPart (d:=d) (m:=m) f j
  have cal : (m:ℝ)/(d:ℝ)^2=aspect d m/2 := by unfold aspect; ring
  have pR (i l) : IsPolyFn (fun v => (C v-A v) i l) := by
    change IsPolyFn (fun v => C v i l-A v i l)
    simpa only [sub_eq_add_neg,neg_one_mul] using (semicircleCollision_isPolyFn f j i l).add
      ((gramApproximation_poly (d:=d) (m:=m) f S B j i l).smul (-1))
  have pm := backtrackNormCorrection_isPolyFn hd hm cal f hj
  have iM := (pair_poly pm pm).integrable
  have hM (v) : frobInner (M v) (M v)=((M v)^2).trace := by
    rw [frobInner,(backtrackNormCorrection_isSymm hd hm cal f hj v).eq,pow_two]
  have intM : (∫v in G,frobInner (M v) (M v) ∂μ) ≤ E := by
    apply (integral_mono_measure Measure.restrict_le_self (ae_of_all μ fun v => frobInner_self_nonneg (M v)) iM).trans
    simpa only [hM] using (show (∫v,((M v)^2).trace ∂μ)≤ E from back)
  have point (v) (hv : v∈G) : frobInner (C v-A v) (C v-A v) ≤ 2*((d:ℝ)*r^2)+2*frobInner (M v) (M v) := by
    have normBound : ‖R v-A v‖≤ r := by
      by_cases he : j=1
      · simp [R,A,gramApproximation,he,hr]
      · simpa only [R,A,gramApproximation,ite_eq_right he] using op v hv (by omega)
    have he := semicircleCollision_eq_three_sectors f hj v
    change C v=R v+M v at he
    have rel : C v-A v=(R v-A v)+M v := by rw [he]; abel
    rw [rel]
    apply (frob_add_self_le_twice _ _).trans
    have hh := (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq (R v-A v)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) normBound 2) (Nat.cast_nonneg _))
    linarith only [hh]
  have mono := setIntegral_mono_on (pair_poly pR pR).integrable.integrableOn
    ((integrable_const (2*((d:ℝ)*r^2))).add (iM.const_mul 2)).integrableOn hG point
  change (∫v in G,frobInner (C v-A v) (C v-A v) ∂μ) ≤ ∫v in G, 2*((d:ℝ)*r^2)+2*frobInner (M v) (M v) ∂μ at mono
  rw [integral_add (integrable_const _) (iM.integrableOn.const_mul 2),
    integral_const_mul 2 (fun v => frobInner (M v) (M v))] at mono
  have hmass : (∫ _ in G, 2*((d:ℝ)*r^2) ∂μ) ≤ 2*((d:ℝ)*r^2) := by
    apply (integral_mono_measure Measure.restrict_le_self (ae_of_all μ fun _ => by positivity) (integrable_const _)).trans_eq
    simp [μ]
  linarith only [mono,hmass,intM]

end EllipsoidFitting.Roadmap.CriticalGram
