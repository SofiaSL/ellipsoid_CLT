import roadmap.ellipsoid_clt_spectral_support

/-!
# A deterministic supporting functional for translated mean support

Extend the functional on the scalar axis by Hahn-Banach, with the
expected support of a translated and rescaled random matrix as the
sublinear majorant. This avoids making a measurable choice of maximizers.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
open private block_majorant from roadmap.ellipsoid_clt_spectral_moment

variable {d m : ℕ}

theorem raw_meas (d : ℕ) (w : Fin m → ℝ) (c : ℝ) :
    Measurable (sampleMatrix (d:=d) w c) := by
  unfold sampleMatrix
  apply Continuous.measurable
  fun_prop

theorem raw_norm (w : Fin m → ℝ) (b : ℝ) (v : Fin m → Fin d → ℝ) :
    ‖ofMat (sampleMatrix w b v)‖ ≤ ∑ i, |w i / √2| * (radiusSq (v i) + ‖ofMat (b • (1 : Mat d))‖) := by
  unfold sampleMatrix
  apply (norm_total (fun i => (w i / √2) • (vecMulVec (v i) (v i) - b • (1 : Mat d)))).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_scalar]
  exact mul_le_mul_of_nonneg_left ((norm_sub (vecMulVec (v i) (v i)) (b • (1 : Mat d))).trans
    (add_le_add (rank_norm (v i)).le le_rfl)) (abs_nonneg _)

theorem raw_int (w : Fin m → ℝ) (c : ℝ) :
    Integrable (fun v => ‖ofMat (sampleMatrix w c v)‖) (pilotLawMeasure d m) := by
  have hc : Continuous (ofMat (d:=d)) := by unfold ofMat; fun_prop
  refine (block_majorant w c d).mono'
    ((hc.measurable.comp (raw_meas d w c)).norm.aestronglyMeasurable)
    (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact raw_norm w c v

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem dominated_form (N : E × ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hn : ∀ x, 0 ≤ N x) (hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (hadd : ∀ x y, N (x+y) ≤ N x + N y) (hb : ∀ X, N (X,0) ≤ R * ‖X‖) :
    ∃ A : E, ‖A‖ ≤ R ∧ ∀ X, ⟪X,A⟫ + N (0,1) ≤ N (X,1) := by
  let F := LinearMap.fst ℝ E ℝ
  let G := N (0,1) • LinearMap.snd ℝ E ℝ
  have h : ∀ p : F.ker, G p ≤ N p := by
    rintro ⟨⟨x,t⟩,hx⟩
    change x = 0 at hx
    subst x
    change N (0,1) * t ≤ N (0,t)
    rcases le_or_gt t 0 with ht|ht
    · exact (mul_nonpos_of_nonneg_of_nonpos (hn _) ht).trans (hn _)
    · have ht' := hom t ht (0,1)
      simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one] at ht'
      rw [ht',mul_comm]
  obtain ⟨g,he,hg⟩ := exists_extension_of_le_sublinear (G.toPMap F.ker) N hom hadd h
  have h1 : g (0,1) = N (0,1) := by
    have hh := he (show F.ker from ⟨(0,1),rfl⟩)
    change g (0,1) = N (0,1) * 1 at hh
    rwa [mul_one] at hh
  let l := (g.comp (LinearMap.inl ℝ E ℝ)).toContinuousLinearMap
  let A := (InnerProductSpace.toDual ℝ E).symm l
  have heq (X : E) : ⟪X,A⟫ = g (X,0) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨A,?_,fun X => ?_⟩
  · have hn' := (hg (A,0)).trans (hb A)
    rw [← heq,real_inner_self_eq_norm_sq,sq] at hn'
    rcases (norm_nonneg A).eq_or_lt with h0|h0
    · exact h0.symm.le.trans hR
    · exact le_of_mul_le_mul_right hn' h0
  · rw [heq,← h1,← map_add]
    simpa using hg (X,1)
end

variable {T : Set (MatE d)} {R : ℝ}
  (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
  (w : Fin m → ℝ) (c : ℝ)

def meanShift (T : Set (MatE d)) (w : Fin m → ℝ) (c : ℝ) (X : Mat d) :=
  ∫ v, support T (X + sampleMatrix w c v) ∂pilotLawMeasure d m

include hT hz in
theorem scaled_shift_int (D : Mat d) (a : ℝ) :
    Integrable (fun v => support T (D + a • sampleMatrix w c v)) (pilotLawMeasure d m) := by
  have hm : Measurable (fun v => support T (D + a • sampleMatrix w c v)) := by
    apply Continuous.measurable
    apply (support_continuous hT hz).comp (f:=fun v => D + a • sampleMatrix w c v)
    unfold sampleMatrix
    fun_prop
  refine ((integrable_const ‖ofMat D‖).fun_add ((raw_int w c).const_mul |a|)).mono'
    hm.aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (support_bounds hT hz _).1]
  refine (support_bounds hT hz _).2.trans ((norm_add_le (ofMat D)
    (ofMat (a • sampleMatrix w c v))).trans_eq ?_)
  rw [norm_scalar]

include hT hz in
theorem shift_int (D : Mat d) :
    Integrable (fun v => support T (D + sampleMatrix w c v)) (pilotLawMeasure d m) := by
  simpa only [one_smul] using scaled_shift_int hT hz w c D 1

include hT hz in
theorem support_add (A B : Mat d) : support T (A+B) ≤ support T A + support T B := by
  refine csSup_le ⟨_,0,hz,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  change ⟪ofMat A + ofMat B,v⟫ ≤ _
  rw [inner_add_left]
  exact add_le_add (le_supOnE hT _ hv) (le_supOnE hT _ hv)

include hT hz in
theorem meanShift_minorant (hR : 0 ≤ R) (hb : ∀ B ∈ T, ‖B‖ ≤ R) :
    ∃ A : MatE d, ‖A‖ ≤ R ∧ ∀ X : Mat d,
      ⟪ofMat X,A⟫ + (∫ v, support T (sampleMatrix w c v) ∂pilotLawMeasure d m) ≤
        meanShift T w c X := by
  let N (p : MatE d × ℝ) := ∫ v, support T (toMat p.1 + p.2 • sampleMatrix w c v)
    ∂pilotLawMeasure d m
  have hn (p) : 0 ≤ N p := integral_nonneg fun _ => (support_bounds hT hz _).1
  have hom (a : ℝ) (ha : 0 < a) (p) : N (a • p) = a * N p := by
    unfold N
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    change support T (a • toMat p.1 + (a*p.2) • sampleMatrix w c v) = _
    rw [← smul_smul,← smul_add,support_scale hT hz a ha.le]
  have hadd (p q) : N (p+q) ≤ N p + N q := by
    unfold N
    rw [← integral_add (scaled_shift_int hT hz w c _ _) (scaled_shift_int hT hz w c _ _)]
    refine integral_mono (scaled_shift_int hT hz w c _ _)
      ((scaled_shift_int hT hz w c _ _).fun_add (scaled_shift_int hT hz w c _ _)) fun v => ?_
    change support T (toMat p.1 + toMat q.1 + (p.2+q.2) • sampleMatrix w c v) ≤ _
    rw [add_smul,add_add_add_comm]
    exact support_add hT hz _ _
  have hb' (X) : N (X,0) ≤ R * ‖X‖ := by
    simp only [N,zero_smul,add_zero,integral_const,probReal_univ,one_smul,support,ofMat_toMat]
    refine csSup_le ⟨_,0,hz,rfl⟩ ?_
    rintro _ ⟨B,hB,rfl⟩
    refine (real_inner_le_norm X B).trans ?_
    rw [mul_comm R]
    exact
      mul_le_mul_of_nonneg_left (hb _ hB) (norm_nonneg _)
  obtain ⟨A,hA,ha⟩ := dominated_form N hR hn hom hadd hb'
  refine ⟨A,hA,fun X => ?_⟩
  have hh : toMat (0 : MatE d) = 0 := rfl
  simpa only [N,hh,one_smul,zero_add,toMat_ofMat,meanShift] using ha (ofMat X)

end EllipsoidFitting.CriticalCLT.Spectral
