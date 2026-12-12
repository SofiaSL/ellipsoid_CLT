import roadmap.critical_trace_fourth_transfer
import roadmap.critical_signed_trace_tail
import roadmap.critical_selected_collision_volume
import roadmap.critical_mixed_fresh_score

/-! # Scalar mixed moment on the complete retained Gaussian sample -/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion HorizontalJoin OriginalEstimatesProof CorePhysical

/-- The same cutoff on the tail word is used in the coupling and in each
of the four oriented words of the alternating trace. -/
noncomputable def selectedMode {d m : ℕ} (f : DerivationTree →₀ ℝ) (S : ℕ)
    (B : ℕ → ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  match s with
  | n+2 => selectedRandomPart f (fun w : Fin (n+2) → f.support =>
      (∑i,((w i).val.cost:ℝ)) ≤ B (n+3)+S) v
  | _ => 0

private theorem selected_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (S : ℕ) (B : ℕ → ℝ)
    (s : ℕ) (hs : 2 ≤ s) (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => selectedMode f S B s v i j) := by
  obtain ⟨n,rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
  simp only [selectedMode,←masked_native_eq_selected,Matrix.sum_apply,maskedNativeSector,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun b _ => IsPolyFn.sum _ fun w _ =>
    (encoded_headCollisionSectorMatrix_isPolyFn (w 0).val (fun k => (w k.succ).val) b i j).smul _

/-- A uniform fourth moment for the volume-restricted sectors controls the
full clipped mixed trace. Only the measured operator tails of the discarded
words enter. The normalized finite backtrack has exactly zero trace here. -/
theorem mixed_trace_of_masked_fourths {d m K S : ℕ} (hd : 0< d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (B : ℕ → ℝ) {r p T : ℝ} (hr : 0≤ r) (hp : 0≤ p)
    (cuts : ∀s∈modes K, gaussianSample d m {v | r < ‖randomCollisionPart f s.val v-selectedMode f S B s.val v‖} ≤ ENNReal.ofReal p)
    (moments : ∀s∈modes K, (∫v : Fin m → Fin d → ℝ, let A := selectedMode f S B s.val v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) ≤ (s.val:ℝ)^4*T) :
    let W := ∑j∈modes K, (j.val:ℝ)*|activationCoefficients K j.val|
    (∫v : Fin m → Fin d → ℝ, min ((mixedTrace f v K)^2) ((d:ℝ)^2) ∂gaussianSample d m) ≤
      2*((W*d*r)^2+(d:ℝ)^2*((modes K).card*p)+W^2*Real.sqrt ((d:ℝ)^3*T)) := by
  intro W
  let μ := gaussianSample d m
  let Z (v : Fin m → Fin d → ℝ) := ∑ j ∈ modes K, activationCoefficients K j.val*(selectedMode f S B j.val v).trace
  let X (v : Fin m → Fin d → ℝ) := mixedTrace f v K
  have hz : IsPolyFn Z := IsPolyFn.sum _ fun j hj =>
    (IsPolyFn.sum Finset.univ fun i _ => selected_poly f S B j.val (Finset.mem_filter.mp hj).2 i i).smul _
  have hx : IsPolyFn X := IsPolyFn.sum _ fun j _ =>
    (IsPolyFn.sum Finset.univ fun i _ => semicircleCollision_isPolyFn f j.val i i).smul _
  have sub : IsPolyFn (fun v => X v-Z v) := by
    simpa only [sub_eq_add_neg,neg_one_mul] using hx.add (hz.smul (-1))
  let D (v : Fin m → Fin d → ℝ) := min ((X v-Z v)^2) ((d:ℝ)^2)
  have hD : Integrable D μ := (sub.pow 2).integrable.inf (integrable_const _)
  have eq (v : Fin m → Fin d → ℝ) : X v-Z v = ∑j∈modes K, activationCoefficients K j.val *
      ((randomCollisionPart f j.val v).trace-(selectedMode f S B j.val v).trace) := by
    simp only [X,Z,mixedTrace,mul_sub,Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hs := (Finset.mem_filter.mp hj).2
    have he := semicircleCollision_eq_three_sectors f (by omega : 0< j.val) v
    change _=randomCollisionPart f j.val v + backtrackNormCorrection f j.val v at he
    have hb : (backtrackNormCorrection f j.val v).trace=0 := by
      simp only [Matrix.trace,Matrix.diag,FreshDiagonal.backtrack_diag_eq_zero hd hm hs,Finset.sum_const_zero]
    rw [he,Matrix.trace_add,hb,add_zero]
  have derr : (∫v,D v ∂μ) ≤ (W*d*r)^2+(d:ℝ)^2*((modes K).card*p) := by
    simp only [D,eq]
    apply (signed_trace_coupling (modes K) (fun j => activationCoefficients K j.val)
      (fun j => randomCollisionPart f j.val) (fun j => selectedMode f S B j.val) hr hp cuts).trans
    have habs : (∑j∈modes K, |activationCoefficients K j.val|) ≤ W := by
      apply Finset.sum_le_sum
      intro j hj
      have hs := (Finset.mem_filter.mp hj).2
      exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1≤ j.val by omega))
    exact add_le_add (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)) hr) 2) le_rfl
  let A (j : Fin (12*K+2+1)) (v : Fin m → Fin d → ℝ) := (j.val:ℝ)⁻¹ • selectedMode f S B j.val v
  have scaled (q : ℝ) (M : Mat d) : (((q • M)*(q • M).transpose)^2).trace=q^4*((M*M.transpose)^2).trace := by
    simp only [pow_two,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
    ring
  have sm : (∫v,(Z v)^2 ∂μ) ≤ W^2*Real.sqrt ((d:ℝ)^3*T) := by
    have h := signed_second_of_alternating_fourth (m:=m) (modes K)
      (fun j => (j.val:ℝ)*activationCoefficients K j.val) A (T:=T)
      (fun j hj i k => (selected_poly f S B j.val (Finset.mem_filter.mp hj).2 i k).smul _) (by
        intro j hj
        simp only [A,scaled,integral_const_mul]
        have hp : 0<(j.val:ℝ) := by have := (Finset.mem_filter.mp hj).2; exact_mod_cast (show 0< j.val by omega)
        apply (mul_le_mul_of_nonneg_left (moments j hj) (by positivity : 0≤((j.val:ℝ)⁻¹)^4)).trans_eq
        field_simp)
    have he (v : Fin m → Fin d → ℝ) : (∑ j∈modes K, ((j.val:ℝ)*activationCoefficients K j.val)*(A j v).trace) = Z v := by
      apply Finset.sum_congr rfl
      intro j hj
      have hp : 0<(j.val:ℝ) := by have := (Finset.mem_filter.mp hj).2; exact_mod_cast (show 0< j.val by omega)
      simp only [A,Matrix.trace_smul,smul_eq_mul]
      field_simp
    simpa only [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),W,μ] using h
  have point (v : Fin m → Fin d → ℝ) : min ((X v)^2) ((d:ℝ)^2) ≤ 2*(D v+(Z v)^2) := by
    dsimp only [D]
    by_cases h : (X v-Z v)^2 ≤ (d:ℝ)^2
    · rw [min_eq_left h]; exact (min_le_left ..).trans (by nlinarith only [sq_nonneg (X v-2*Z v)])
    · rw [min_eq_right (le_of_not_ge h)]; exact (min_le_right ..).trans (by nlinarith only [sq_nonneg (d:ℝ),sq_nonneg (Z v)])
  apply (integral_mono_of_nonneg (ae_of_all μ fun v => le_min (sq_nonneg _) (sq_nonneg _))
    ((hD.add (hz.pow 2).integrable).const_mul 2) (ae_of_all μ point)).trans
  change (∫v, 2*(D v+(Z v)^2) ∂μ) ≤ _
  rw [integral_const_mul,integral_add hD (hz.pow 2).integrable]
  exact mul_le_mul_of_nonneg_left (add_le_add derr sm) (by norm_num)

end EllipsoidFitting.Roadmap.CriticalGram
