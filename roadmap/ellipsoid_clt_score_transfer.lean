import roadmap.ellipsoid_clt_score_budget

/-!
# Decoupling the last-block test

The transfer is quantitative and holds for arbitrary translated sets.
No measurability requirement on a reference selected from the pilot
enters this deterministic statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix Finset
open scoped RealInnerProductSpace NNReal
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d} {T : Set (MatE d)}

def dependent (T : Set (MatE d)) (S : MatE d) (z : Cloud d m) :=
  support T (sampleMatrix (fun i => -test S (z i)) 1 z)

def independent (T : Set (MatE d)) (p : (Fin m → ℝ) × Cloud d m) :=
  support T (sampleMatrix (-p.1) 1 p.2)

theorem dependent_cont (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) (S : MatE d) (m : ℕ) :
    Continuous (dependent (m:=m) T S) := by
  refine (support_continuous hT hz).comp (f:=fun z : Cloud d m =>
    sampleMatrix (fun i => -test S (z i)) 1 z) ?_
  unfold sampleMatrix test testRow mulVec dotProduct
  fun_prop

theorem independent_cont (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) (m : ℕ) :
    Continuous (independent (m:=m) T) := by
  refine (support_continuous hT hz).comp (f:=fun p : (Fin m → ℝ) × Cloud d m =>
    sampleMatrix (-p.1) 1 p.2) ?_
  unfold sampleMatrix
  fun_prop

private theorem radius_lip {R : ℝ} (hR : 0 ≤ R) (h1 : R ≤ 1)
    (hT : ∀ v ∈ T, ‖v‖ ≤ R) (hz : 0 ∈ T) :
    LipschitzWith (toNNReal R) (supOnE T) := by
  have h (x y) : supOnE T x - supOnE T y ≤ R * dist x y := by
    rw [sub_le_iff_le_add',dist_eq_norm]
    refine csSup_le ⟨_,0,hz,rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    have h2 := (real_inner_le_norm (x-y) v).trans
      (mul_le_mul_of_nonneg_left (hT v hv) (norm_nonneg _))
    rw [inner_sub_left] at h2
    linarith only [h2,le_supOnE (fun v h => (hT v h).trans h1) y hv]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [coe_toNNReal _ hR,Real.dist_eq]
  exact abs_le.mpr ⟨by have hh := h y x; rw [dist_comm] at hh; linarith only [hh],h x y⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {M u : ℝ}

private theorem cut_int (h : Measurable f) (hM : 0 ≤ M) (W : ℝ) :
    Integrable (fun x => min M |f x-W|) μ :=
  Integrable.of_bound (by fun_prop) M (.of_forall fun x => by
    rw [Real.norm_of_nonneg (le_min hM (abs_nonneg _))]
    exact min_le_left _ _)

private theorem cut_lower (h : Measurable f) (hM : 0 ≤ M) (W : ℝ) :
    μ.real {x | M < |f x-W|} * M ≤ ∫ x, min M |f x-W| ∂μ := by
  have hs : MeasurableSet {x | M < |f x-W|} := measurableSet_lt (measurable_const (a:=M))
    (h.sub (measurable_const (a:=W))).abs
  rw [← smul_eq_mul,← integral_indicator_const M hs]
  refine integral_mono ((integrable_const _).indicator hs) (cut_int h hM W) fun x => ?_
  by_cases hx : M < |f x-W|
  · exact (Set.indicator_of_mem (show x ∈ {x | M < |f x-W|} from hx) (fun _ => M)).le.trans (le_min le_rfl hx.le)
  · rw [Set.indicator_of_notMem (show x ∉ {x | M < |f x-W|} from hx)]
    exact le_min hM (abs_nonneg _)

private theorem cut_upper (h : Measurable f) (hM : 0 ≤ M) (hu : 0 ≤ u) (W : ℝ) :
    (∫ x, min M |f x-W| ∂μ) ≤ u + μ.real {x | u < |f x-W|} * M := by
  let E := {x | u < |f x - W|}
  have hs : MeasurableSet E := measurableSet_lt measurable_const (h.sub measurable_const).abs
  let g := E.indicator (fun _ => M)
  have hi : Integrable g μ := (integrable_const _).indicator hs
  have h1 (x) : min M |f x-W| ≤ u+g x := by
    by_cases hx : x ∈ E
    · exact (min_le_left _ _).trans ((Set.indicator_of_mem hx (fun _ => M)).ge.trans
        (le_add_of_nonneg_left hu))
    · rw [show g x = 0 from Set.indicator_of_notMem hx _,add_zero]
      exact (min_le_right _ _).trans (le_of_not_gt hx)
  refine (integral_mono (cut_int h hM W) ((integrable_const _).fun_add hi) h1).trans_eq ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact congrArg (u+·) (integral_indicator_const M hs)

end

theorem transfer {R M u : ℝ} (hd : 0 < d) (hm : 20*d ≤ m) (hs : Reference S)
    (hR : 0 ≤ R) (h1 : R ≤ 1) (hT : ∀ v ∈ T, ‖v‖ ≤ R) (hz : 0 ∈ T)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (W : ℝ) :
    (pilotLawMeasure d m).real {z | M < |dependent T S z-W|} * M ≤
      u + (joint d m).real {p | u < |independent T p-W|} * M + 2*R*(13000000*m) := by
  have ht : ∀ v ∈ T, ‖v‖ ≤ 1 := fun v hv => (hT v hv).trans h1
  have hi := (independent_cont ht hz m).measurable
  have hj := (dependent_cont ht hz S m).measurable
  let φ (x) := min M |supOnE T x-W|
  have hφ : LipschitzWith (toNNReal R) φ := by
    simpa only [one_mul,Real.dist_eq,Function.comp_def] using
      (((LipschitzWith.dist_left W).comp (radius_lip hR h1 hT hz)).const_min M)
  have hh := compare (X_growth d m) (Y_growth S m) (preserving S hs.sym)
    (drift_cost hd hm hs) hφ
  have he : MeasurePreserving g (stdGaussian (H d m)) (pilotLawMeasure d m) :=
    measurePreserving_snd.comp (pair_law d m)
  have hy : (∫ x, φ (Y S x) ∂stdGaussian (H d m)) =
      ∫ z, min M |dependent T S z-W| ∂pilotLawMeasure d m := by
    simp_rw [Y_eq]
    exact pull he (cut_int hj hM W)
  have hx : (∫ x, φ (X x) ∂stdGaussian (H d m)) =
      ∫ p, min M |independent T p-W| ∂joint d m := by
    simp_rw [X_eq]
    exact pull (pair_law d m) (cut_int hi hM W)
  rw [hy,hx,coe_toNNReal _ hR] at hh
  exact (cut_lower hj hM W).trans (hh.trans (add_le_add (cut_upper hi hM hu W) le_rfl))
end EllipsoidFitting.CriticalCLT.Offset.Score
