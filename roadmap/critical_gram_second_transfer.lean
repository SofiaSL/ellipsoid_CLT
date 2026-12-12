import roadmap.critical_weighted_second
import roadmap.critical_horizontal_pair

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private AbsMean AbsMean.mk gram_mean_bound pair_poly from roadmap.critical_horizontal_pair
variable {d m : ℕ}
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

private theorem poly_L2 {F : Sample d m → ℝ} (hp : IsPolyFn F)
    {μ : Measure (Sample d m)} (hμ : μ ≤ gaussianSample d m) : MemLp F 2 μ :=
  (memLp_two_iff_integrable_sq hp.continuous.aestronglyMeasurable).mpr
    ((hp.pow 2).integrable.mono_measure hμ)

/-- The signed recurrence for the nonlinear Gram score also transfers
second moments. The fourth power of the first weighted activation mass
accounts for the two indices in the quadratic score. -/
theorem quadratic_second_of_forcing (f : DerivationTree →₀ ℝ) (K : ℕ)
    {μ : Measure (Sample d m)} (hμ : μ ≤ gaussianSample d m) {R : ℝ} (hR : 0 ≤ R)
    (ht : ∀ j, 1≤ j → j≤2*(12*K+2) → (∫ v, (semicircleCollision f j v).trace^2 ∂μ) ≤ R^2)
    (hp : ∀ a b, 1≤ a → a≤2*(12*K+2) → 1≤ b → b≤2*(12*K+2) →
      (∫ v, (frobInner (horizontalRecurrenceLevel f a v) (semicircleCollision f b v) -
        frobInner (semicircleCollision f a v) (horizontalRecurrenceLevel f b v))^2 ∂μ) ≤ R^2) :
    (∫ v, (quadraticDefect f v K)^2 ∂μ) ≤ ((weightBound K)^2*R)^2 := by
  let Q (v : Sample d m) := quadraticDefect f v K
  have hQ : IsPolyFn Q := score_poly f K .nonlinear
  let t := Real.sqrt (∫ v, (Q v)^2 ∂μ)
  have tr (j : ℕ) : IsPolyFn (fun v : Sample d m => (semicircleCollision f j v).trace) :=
    IsPolyFn.sum _ fun i _ => semicircleCollision_isPolyFn f j i i
  have one (F : Sample d m → ℝ) (hf : IsPolyFn F) (h : (∫ v, (F v)^2 ∂μ)≤ R^2) :
      AbsMean (scoreMeasure μ Q) F (t*R) := by
    have he := first_on_scoreMeasure hQ.continuous.measurable (poly_L2 hQ hμ) (poly_L2 hf hμ) hR h
    exact AbsMean.mk he.1 he.2
  have hh := gram_mean_bound f (μ:=scoreMeasure μ Q) K (mul_nonneg (Real.sqrt_nonneg _) hR)
    (fun j hj hd => one _ (tr j) (ht j hj hd)) (by
      intro a b ha hD hb hD'
      apply one _ _ (hp a b ha hD hb hD')
      have A := pair_poly (horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f a)
        (semicircleCollision_isPolyFn f b)
      have B := pair_poly (semicircleCollision_isPolyFn (d:=d) (m:=m) f a)
        (horizontalRecurrenceLevel_isPolyFn f b)
      simpa only [sub_eq_add_neg,neg_one_mul] using A.add (B.smul (-1))) 
  apply second_of_scoreMeasure hQ.continuous.measurable (mul_nonneg (sq_nonneg _) hR)
  exact hh.2.trans_eq (by change (weightBound K)^2*(t*R) = t*((weightBound K)^2*R); ring)

/-- On a common event where all collisions have small operator norm, the
retained levels only need their ordinary second moments. -/
theorem quadratic_second_on_operator_event (f : DerivationTree →₀ ℝ) (K : ℕ)
    (G : Set (Sample d m)) (hG : MeasurableSet G) {r : ℝ} (hr : 0≤ r)
    (op : ∀ v∈G, ∀ j, 1≤ j → j≤2*(12*K+2) → ‖semicircleCollision f j v‖≤ r)
    (hL : ∀ j, 1≤ j → j≤2*(12*K+2) →
      (∫ v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v)
        ∂gaussianSample d m) ≤ 2*d) :
    (∫ v in G, (quadraticDefect f v K)^2 ∂gaussianSample d m) ≤
      ((weightBound K)^2*(3*d*r))^2 := by
  let μ := gaussianSample d m
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  let C := semicircleCollision (d:=d) (m:=m) f
  have hs {v : Sample d m} (hv : v∈G) {j : ℕ} (hj : 1≤ j) (hd : j≤2*(12*K+2)) :
      frobInner (C j v) (C j v) ≤ (d:ℝ)*r^2 :=
    (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (op v hv j hj hd) 2) (Nat.cast_nonneg _))
  have pH j := horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f j
  have pC j := semicircleCollision_isPolyFn (d:=d) (m:=m) f j
  have p j k := pair_poly (pH j) (pC k)
  have pair (a b : ℕ) (ha : 1≤ a) (had : a≤2*(12*K+2)) (hb : 1≤ b) (hbd : b≤2*(12*K+2)) :
      (∫ v in G, (frobInner (H a v) (C b v))^2 ∂μ) ≤ 2*(d*r)^2 := by
    let V := fun v => frobInner (H a v) (H a v)
    have hV : Integrable V μ := (pair_poly (pH a) (pH a)).integrable
    have h := setIntegral_mono_on ((p a b).pow 2).integrable.integrableOn
      (hV.mul_const ((d:ℝ)*r^2)).integrableOn hG (fun v hv =>
        (CompressedLiftGram.frobInner_sq_le_self_mul_self (H a v) (C b v)).trans
          (mul_le_mul_of_nonneg_left (hs hv hb hbd) (frobInner_self_nonneg _)))
    rw [integral_mul_const] at h
    have hv := (integral_mono_measure (μ:=μ.restrict G) Measure.restrict_le_self
      (ae_of_all _ fun v => frobInner_self_nonneg (H a v)) hV).trans (hL a ha had)
    exact h.trans ((mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq (by ring))
  apply quadratic_second_of_forcing f K Measure.restrict_le_self (show 0≤3*(d:ℝ)*r by positivity)
  · intro j hj hd
    have pT := IsPolyFn.sum Finset.univ (fun i _ => pC j i i)
    have h := setIntegral_mono_on (pT.pow 2).integrable.integrableOn (integrable_const ((d*r)^2)).integrableOn hG
      (fun v hv => show (C j v).trace^2 ≤ ((d:ℝ)*r)^2 by
        have e : |(C j v).trace| ≤ (d:ℝ)*r := (Finset.abs_sum_le_sum_abs ..).trans
          ((Finset.sum_le_sum (fun i _ => (VerticalInverse.abs_entry_le_l2_opNorm (C j v) i i).trans
            (op v hv j hj hd))).trans_eq (by simp))
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2)
    have b := integral_mono_measure (μ:=μ.restrict G) (ν:=μ) Measure.restrict_le_self
      (ae_of_all _ fun _ => sq_nonneg ((d:ℝ)*r)) (integrable_const _)
    have he : (∫ _ : Sample d m, ((d:ℝ)*r)^2 ∂μ) = ((d:ℝ)*r)^2 := by simp [μ]
    exact (h.trans (b.trans_eq he)).trans (by nlinarith only [sq_nonneg ((d:ℝ)*r)])
  · intro a b ha had hb hbd
    let F := fun v => frobInner (H a v) (C b v)
    let T := fun v => frobInner (H b v) (C a v)
    have hF : Integrable (fun v => (F v)^2) (μ.restrict G) := ((p a b).pow 2).integrable.integrableOn
    have hT : Integrable (fun v => (T v)^2) (μ.restrict G) := ((p b a).pow 2).integrable.integrableOn
    have h := integral_mono_of_nonneg (ae_of_all (μ.restrict G) fun v => sq_nonneg (F v-T v))
      ((hF.add hT).const_mul 2) (ae_of_all _ fun v => show (F v-T v)^2 ≤ 2*((F v)^2+(T v)^2)
        by nlinarith only [sq_nonneg (F v+T v)])
    change (∫ v in G, (F v-T v)^2 ∂μ) ≤ ∫ v in G, 2*((F v)^2+(T v)^2) ∂μ at h
    rw [integral_const_mul,integral_add hF hT] at h
    have h1 := pair a b ha had hb hbd
    have h2 := pair b a hb hbd ha had
    change (∫ v in G, (F v)^2 ∂μ) ≤ 2*(d*r)^2 at h1
    change (∫ v in G, (T v)^2 ∂μ) ≤ 2*(d*r)^2 at h2
    simp only [frobInner_comm (semicircleCollision f a _)]
    change (∫ v in G, (F v-T v)^2 ∂μ) ≤ _
    nlinarith only [h,h1,h2,sq_nonneg ((d:ℝ)*r)]

end EllipsoidFitting.Roadmap.CriticalGram
