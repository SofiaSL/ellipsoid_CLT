import model.invariance

/-! # Almost-sure strict feasibility

For any sample law absolutely continuous in the point coordinates, a feasible
system almost surely admits a positive definite solution. Rescaling point
`vᵢ` by `(1 + t ‖vᵢ‖²)^(−1/2)` shifts its original quadratic constraint by
`t ‖vᵢ‖²`. Increasing `t` therefore turns any feasible matrix at the earlier
parameter into a positive definite one at the later parameter. Only one
parameter per sample can give a fit that requires a singular matrix.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- All interpolation equations hold for a positive definite matrix. -/
def HasStrictEllipsoidFit (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ Q : Mat d, Q.PosDef ∧ ∀ i, v i ⬝ᵥ (Q *ᵥ v i) = 1

theorem HasStrictEllipsoidFit.hasEllipsoidFit {v : Fin m → Fin d → ℝ} :
    HasStrictEllipsoidFit v → HasEllipsoidFit v :=
  fun ⟨Q, hQ, h⟩ => ⟨Q, hQ.posSemidef, h⟩

open private isSigmaCompact_measurableSet from model.invariance

/-- An auxiliary matrix variable expresses invertibility by a closed equation. -/
theorem measurableSet_hasStrictEllipsoidFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | HasStrictEllipsoidFit v} := by
  let C : Set ((Fin m → Fin d → ℝ) × (Mat d × Mat d)) :=
    {z | z.2.1.PosSemidef} ∩ {z | z.2.1 * z.2.2 = 1} ∩
      ⋂ i, {z | z.1 i ⬝ᵥ (z.2.1 *ᵥ z.1 i) = 1}
  have hc : IsClosed C :=
    ((Matrix.posSemidef_is_closed.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_iInter fun i =>
        isClosed_eq (by fun_prop) continuous_const)
  have he : {v : Fin m → Fin d → ℝ | HasStrictEllipsoidFit v} = Prod.fst '' C := by
    ext v
    constructor
    · rintro ⟨Q, hQ, h⟩
      refine ⟨(v,Q,Q⁻¹), ⟨⟨hQ.posSemidef, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)⟩, ?_⟩, rfl⟩
      exact Set.mem_iInter.mpr h
    · rintro ⟨⟨v',Q,B⟩, ⟨⟨hQ,hB⟩,h⟩, rfl⟩
      apply Exists.intro Q
      exact ⟨hQ.posDef_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨B,hB⟩), fun i => (Set.mem_iInter.mp h i : _)⟩
  rw [he]
  exact isSigmaCompact_measurableSet ((isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ _)).image continuous_fst)

private def rowSquare (x : Fin d → ℝ) : ℝ := x ⬝ᵥ x

private theorem rowSquare_nonneg (x : Fin d → ℝ) : 0 ≤ rowSquare x := by
  simpa [rowSquare] using dotProduct_star_self_nonneg x

private noncomputable def tilt (t : ℝ) (v : Fin m → Fin d → ℝ) (i : Fin m) : Fin d → ℝ :=
  (Real.sqrt (1 + t * rowSquare (v i)))⁻¹ • v i

private theorem tilt_constraint {t : ℝ} (ht : 0 ≤ t) (v : Fin m → Fin d → ℝ) (Q : Mat d) (i : Fin m) :
    tilt t v i ⬝ᵥ (Q *ᵥ tilt t v i) = 1 ↔ v i ⬝ᵥ (Q *ᵥ v i) = 1 + t * rowSquare (v i) := by
  have hpos : 0 < 1 + t * rowSquare (v i) := by linarith [mul_nonneg ht (rowSquare_nonneg (v i))]
  simp only [tilt, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]
  exact div_eq_one_iff_eq hpos.ne'

private theorem strict_tilt_of_fit {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) (v : Fin m → Fin d → ℝ)
    (h : HasEllipsoidFit (tilt t v)) : HasStrictEllipsoidFit (tilt s v) := by
  obtain ⟨Q, hQ, h⟩ := h
  refine ⟨Q + (s-t) • 1, Matrix.PosDef.posSemidef_add hQ (Matrix.PosDef.one.smul (sub_pos.mpr hs)), fun i => ?_⟩
  apply (tilt_constraint (ht.trans hs.le) _ _ i).mpr
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, (tilt_constraint ht v Q i).mp (h i)]
  unfold rowSquare
  ring

private theorem tilt_hits (t : ℝ) (y : Fin m → Fin d → ℝ)
    (hy : ∀ i, t * rowSquare (y i) < 1) : ∃ x, tilt t x = y := by
  refine ⟨fun i => (Real.sqrt (1 - t * rowSquare (y i)))⁻¹ • y i, ?_⟩
  funext i
  let a := Real.sqrt (1 - t * rowSquare (y i))
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr (hy i))
  have ha2 : a^2 = 1 - t * rowSquare (y i) := Real.sq_sqrt (sub_pos.mpr (hy i)).le
  have he : 1 + t * rowSquare (a⁻¹ • y i) = (a⁻¹)^2 := by
    unfold rowSquare
    rw [smul_dotProduct, dotProduct_smul]
    change 1 + t * (a⁻¹ * (a⁻¹ * rowSquare (y i))) = (a⁻¹)^2
    field_simp [ha.ne']
    linarith only [ha2]
  change (Real.sqrt (1+t*rowSquare (a⁻¹ • y i)))⁻¹ • a⁻¹ • y i = y i
  rw [he, Real.sqrt_sq (inv_pos.mpr ha).le, inv_inv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

/-- Strict feasibility and feasibility agree outside a Lebesgue-null set of samples. -/
theorem ae_hasStrictEllipsoidFit_iff_volume (d m : ℕ) :
    ∀ᵐ v : Fin m → Fin d → ℝ ∂volume, HasStrictEllipsoidFit v ↔ HasEllipsoidFit v := by
  let E := Fin m → Fin d → ℝ
  let bad : Set E := {v | HasEllipsoidFit v} \ {v | HasStrictEllipsoidFit v}
  have hb : MeasurableSet bad := (measurableSet_hasEllipsoidFit _ _).diff (measurableSet_hasStrictEllipsoidFit _ _)
  have ht : Measurable (fun z : E × ℝ => tilt z.2 z.1) := by
    unfold tilt rowSquare dotProduct
    fun_prop
  have good : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : E ∂volume, ¬(0 < t ∧ tilt t x ∈ bad) := by
    have hm : MeasurableSet {z : E × ℝ | ¬(0 < z.2 ∧ tilt z.2 z.1 ∈ bad)} := by
      convert ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
        (hb.preimage ht)).compl using 1
      ext z
      simp [imp_iff_not_or]
    apply (Measure.ae_ae_comm hm).mp
    apply Filter.Eventually.of_forall
    intro x
    rw [ae_iff]
    simp only [not_not]
    apply Set.Subsingleton.measure_zero
    intro s hs t ht'
    rcases lt_trichotomy s t with h | rfl | h
    · exact (ht'.2.2 (strict_tilt_of_fit hs.1.le h x hs.2.1)).elim
    · rfl
    · exact (hs.2.2 (strict_tilt_of_fit ht'.1.le h x ht'.2.1)).elim
  have hnull (n : ℕ) :
      volume (bad ∩ {v | ∀ i, rowSquare (v i) ≤ n}) = 0 := by
    let I := Set.Ioo (0 : ℝ) (1 / (n+1 : ℝ))
    have hI : volume I ≠ 0 := isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr (by positivity))
    obtain ⟨t, htI, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI (ae_restrict_of_ae good)
    have ht0 : 0 < t := htI.1
    have hbad : volume ((tilt t) ⁻¹' bad) = 0 := by
      have h : ∀ᵐ x : E ∂volume, x ∉ tilt t ⁻¹' bad :=
        hgood.mono fun x hx hx' => hx ⟨ht0, hx'⟩
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h
    have hdiff : Differentiable ℝ (tilt t : E → E) := by
      apply differentiable_pi.mpr
      intro i
      have hp (x : E) : 0 < 1 + t * rowSquare (x i) := by
        linarith [mul_nonneg ht0.le (rowSquare_nonneg (x i))]
      have hD : Differentiable ℝ (fun v : E => 1 + t * rowSquare (v i)) := by
        unfold rowSquare dotProduct
        fun_prop
      exact ((hD.sqrt fun x => (hp x).ne').inv fun x => (Real.sqrt_pos.mpr (hp x)).ne').smul (by fun_prop)
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn hbad)
    intro y hy
    obtain ⟨x,hx⟩ := tilt_hits t y (fun i => by
      have hn : t * (n+1 : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp htI.2
      have hi := mul_le_mul_of_nonneg_left (hy.2 i) ht0.le
      linarith only [hn,hi,ht0])
    exact ⟨x, by simpa [hx] using hy.1, hx⟩
  have hall : volume bad = 0 := by
    apply measure_mono_null _ (measure_iUnion_null hnull)
    intro v hv
    obtain ⟨n,hn⟩ := exists_nat_ge (∑ i, rowSquare (v i))
    exact Set.mem_iUnion.mpr ⟨n,hv, fun i =>
      (Finset.single_le_sum (fun j _ => rowSquare_nonneg (v j)) (Finset.mem_univ i)).trans hn⟩
  have hae : ∀ᵐ v : E ∂volume, v ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hall
  filter_upwards [hae] with v hv
  exact ⟨HasStrictEllipsoidFit.hasEllipsoidFit, fun h => Classical.byContradiction fun hn => hv ⟨h,hn⟩⟩

/-- A joint density in the sample coordinates suffices, with no independence assumption. -/
theorem ae_hasStrictEllipsoidFit_iff_of_absolutelyContinuous
    {μ : Measure (Fin m → Fin d → ℝ)} (hμ : μ ≪ volume) :
    ∀ᵐ v ∂μ, HasStrictEllipsoidFit v ↔ HasEllipsoidFit v :=
  (ae_hasStrictEllipsoidFit_iff_volume d m).filter_mono hμ.ae_le

private theorem pi_const_absolutelyContinuous {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), Measure.pi_of_empty (fun _ : Fin 0 => ν)]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
    rw [← hm.map_eq, ← hn.map_eq]
    exact e.symm.measurableEmbedding.absolutelyContinuous_map (h.prod ih)

/-- For independent Gaussian points, requiring a positive definite fit gives the same event almost surely. -/
theorem ae_hasStrictEllipsoidFit_iff (d m : ℕ) :
    ∀ᵐ v ∂gaussianSample d m, HasStrictEllipsoidFit v ↔ HasEllipsoidFit v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact .of_forall fun v => ⟨HasStrictEllipsoidFit.hasEllipsoidFit, fun ⟨Q,_,h⟩ =>
      ⟨Q, Subsingleton.elim Q 1 ▸ Matrix.PosDef.one, h⟩⟩
  have hreal := gaussianReal_absolutelyContinuous 0 (by simpa using hd.ne' : (d : ℝ≥0)⁻¹ ≠ 0)
  have hg : gaussianSample d m ≪ volume := pi_const_absolutelyContinuous _ _
    (pi_const_absolutelyContinuous _ _ hreal d) m
  exact ae_hasStrictEllipsoidFit_iff_of_absolutelyContinuous hg

/-- In every finite dimension the probabilities of a positive definite fit and of a possibly
degenerate fit coincide. -/
theorem gaussianSample_strict_fit_eq (d m : ℕ) :
    gaussianSample d m {v | HasStrictEllipsoidFit v} = fitProb d m :=
  measure_congr ((ae_hasStrictEllipsoidFit_iff d m).mono fun _ h => by simpa using h)

open private gaussianSampleE_preimage from model.invariance

/-- The same probability identity for independent multivariate Gaussian vectors. -/
theorem gaussianSampleE_strict_fit_eq (d m : ℕ) :
    gaussianSampleE d m {v | HasStrictEllipsoidFit (fun i => (v i).ofLp)} = fitProb d m :=
  (gaussianSampleE_preimage d m (measurableSet_hasStrictEllipsoidFit d m)).trans
    (gaussianSample_strict_fit_eq d m)

end EllipsoidFitting
