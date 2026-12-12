import tighter.ks_mean_generic

/-!
# Constants of the KS mean bound: (37) via the reference comparison, and the final comparison
(worker A02)

* `integral_trace_featG_four`: `E ⟨G, I⟩⁴ = 12` for a Gaussian design row `G = √(2/d) symPart X`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-- The diagonal indicator `a = ∑ⱼ e_{(j,j)}` in `MatE d`. -/
noncomputable def diagVec (d : ℕ) : MatE d := ∑ j : Fin d, EuclideanSpace.single (j, j) (1 : ℝ)

theorem inner_diagVec (X : MatE d) : ⟪diagVec d, X⟫ = ∑ j : Fin d, X (j, j) := by
  simp [diagVec, sum_inner, EuclideanSpace.inner_single_left]

theorem norm_sq_diagVec : ‖diagVec d‖ ^ 2 = d := by
  rw [← real_inner_self_eq_norm_sq, inner_diagVec]
  simp [diagVec, Pi.single_apply, Prod.ext_iff]

theorem trace_featG_row (X : MatE d) :
    TighterWindow.frobPair (KSMean.rowFeatG d X) 1 = Real.sqrt (2 / d) * ⟪diagVec d, X⟫ := by
  rw [frobPair_right_one, inner_diagVec]
  unfold KSMean.rowFeatG
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [symPart, toMat, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _; ring

/-- `E ⟪a, X⟫⁴ = 3 ‖a‖⁴` under the standard Gaussian. -/
theorem integral_inner_four (a : MatE d) :
    ∫ X, ⟪a, X⟫ ^ 4 ∂stdGaussian (MatE d) = 3 * ‖a‖ ^ 4 := by
  set L : StrongDual ℝ (MatE d) := innerSL ℝ a
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (MatE d)) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hmap
  have h := integral_map (μ := stdGaussian (MatE d)) (f := fun y : ℝ => y ^ 4)
    L.continuous.measurable.aemeasurable (by fun_prop)
  rw [hmap, Graph.gaussian_moment_four] at h
  have hL : ‖L‖ = ‖a‖ := innerSL_apply_norm ℝ a
  simp only [L, innerSL_apply_apply] at h
  rw [← h, hL]
  simp [Real.coe_toNNReal _ (sq_nonneg ‖a‖), ← pow_mul]

theorem integral_trace_featG_four (hd : 0 < d) :
    ∫ X, (TighterWindow.frobPair (KSMean.rowFeatG d X) 1) ^ 4 ∂stdGaussian (MatE d) = 12 := by
  simp_rw [trace_featG_row, mul_pow]
  rw [integral_const_mul, integral_inner_four]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h4 : Real.sqrt (2 / d) ^ 4 = (2 / d) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have hn4 : ‖diagVec d‖ ^ 4 = (d : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, norm_sq_diagVec]
  rw [h4, hn4]
  field_simp
  ring

/-! ### (37): second moment of the reference anchor -/

theorem integrable_trace_featG_four :
    Integrable (fun X => (TighterWindow.frobPair (KSMean.rowFeatG d X) 1) ^ 4)
      (stdGaussian (MatE d)) := by
  have h4 : Integrable (fun X : MatE d => ‖X‖ ^ 4) (stdGaussian (MatE d)) := by
    have := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    simpa using this
  refine (h4.const_mul ((Real.sqrt (2 / d)) ^ 4 * ‖diagVec d‖ ^ 4)).mono'
    (by
      have : Continuous fun X : MatE d => (TighterWindow.frobPair (KSMean.rowFeatG d X) 1) ^ 4 :=
        ((continuous_frobPair_left _).comp KSMean.continuous_rowFeatG).pow 4
      exact this.aestronglyMeasurable)
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), trace_featG_row, mul_pow]
  have h := abs_real_inner_le_norm (diagVec d) X
  have h1 : ⟪diagVec d, X⟫ ^ 4 ≤ (‖diagVec d‖ * ‖X‖) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : 0 ≤ Real.sqrt (2 / d) ^ 4 := by positivity
  calc Real.sqrt (2 / d) ^ 4 * ⟪diagVec d, X⟫ ^ 4 ≤ Real.sqrt (2 / d) ^ 4 * (‖diagVec d‖ * ‖X‖) ^ 4 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- Pointwise: `F(I,0;β)² ≤ (1/(2n)) ∑ⱼ tⱼ⁴ + 8β²` with `tⱼ = ⟨Zⱼ, I⟩`, for `d > 0`. -/
theorem objF_one_sq_le (hd : 0 < d) (hn : 0 < n) (β : ℝ) (Z : Fin n → SqMat d) :
    (objF TighterWindow.frobPair frobRidge Z β 1 0) ^ 2 ≤
      (1 / (2 * (n : ℝ))) * ∑ j, (TighterWindow.frobPair (Z j) 1) ^ 4 + 8 * β ^ 2 := by
  unfold objF
  rw [frobRidge_one hd]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A := 1 / (2 * (n : ℝ)) * ∑ j, ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have e4 : ∀ j, (((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2) ^ 2 =
      (TighterWindow.frobPair (Z j) 1) ^ 4 := fun j => by ring
  simp only [e4] at hcs
  have hA : A ^ 2 ≤ 1 / (4 * (n : ℝ)) * ∑ j, (TighterWindow.frobPair (Z j) 1) ^ 4 := by
    have : A ^ 2 = (1 / (2 * (n : ℝ))) ^ 2 *
        (∑ j, ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2) ^ 2 := by simp only [A]; ring
    rw [this]
    calc (1 / (2 * (n : ℝ))) ^ 2 * (∑ j, ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2) ^ 2
        ≤ (1 / (2 * (n : ℝ))) ^ 2 * (n * ∑ j, (TighterWindow.frobPair (Z j) 1) ^ 4) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp; ring
  have : (A + β * (2 + 0 ^ 2)) ^ 2 ≤ 2 * A ^ 2 + 2 * (2 * β) ^ 2 := by
    nlinarith [sq_nonneg (A - β * (2 + 0 ^ 2))]
  have e2 : 2 * (1 / (4 * (n : ℝ)) * ∑ j, (TighterWindow.frobPair (Z j) 1) ^ 4) =
      1 / (2 * (n : ℝ)) * ∑ j, (TighterWindow.frobPair (Z j) 1) ^ 4 := by field_simp; ring
  nlinarith

theorem integrable_eval_comp {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (f : KSMean.Row d → ℝ) (hf : Integrable f (rowLawG P)) (j : Fin n) :
    Integrable (fun x : Fin n → KSMean.Row d => f (x j)) (Measure.pi fun _ : Fin n => rowLawG P) :=
  (measurePreserving_eval (fun _ : Fin n => rowLawG P) j).integrable_comp_of_integrable hf

theorem integral_eval_comp {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (f : KSMean.Row d → ℝ) (hf : Integrable f (rowLawG P)) (j : Fin n) :
    ∫ x : Fin n → KSMean.Row d, f (x j) ∂(Measure.pi fun _ : Fin n => rowLawG P) =
      ∫ y, f y ∂rowLawG P :=
  integral_comp_eval (μ := fun _ : Fin n => rowLawG P) (i := j) hf.aestronglyMeasurable

/-- **(37) for the hybrid reference anchor**: `E F(I,0;β)² ≤ (M_W + 12)/2 + 8β²`, where
`M_W ≥ E ⟨φ(w), I⟩⁴`. -/
theorem integral_anchor_hyb_sq_le {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P] {φ : (Fin d → ℝ) → SqMat d} (hg : GenData D B P φ) (hd : 0 < d)
    (hn : 0 < n) {MW : ℝ} (hW4 : Integrable (fun w => (TighterWindow.frobPair (φ w) 1) ^ 4) P)
    (hMW : ∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P ≤ MW) (β : ℝ) (i : ℕ) :
    Integrable (fun x : Fin n → KSMean.Row d =>
        (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2)
      (Measure.pi fun _ : Fin n => rowLawG P) ∧
    ∫ x, (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2
      ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ (MW + 12) / 2 + 8 * β ^ 2 := by
  have hW' : Integrable (fun y : KSMean.Row d => (TighterWindow.frobPair (φ y.1) 1) ^ 4)
      (rowLawG P) := by
    unfold rowLawG; exact hW4.comp_fst _
  have hG' : Integrable (fun y : KSMean.Row d =>
      (TighterWindow.frobPair (KSMean.rowFeatG d y.2) 1) ^ 4) (rowLawG P) := by
    unfold rowLawG; exact integrable_trace_featG_four.comp_snd _
  have iW : ∀ j : Fin n, Integrable (fun x : Fin n → KSMean.Row d =>
      (TighterWindow.frobPair (φ (x j).1) 1) ^ 4) (Measure.pi fun _ : Fin n => rowLawG P) :=
    fun j => integrable_eval_comp _ hW' j
  have iG : ∀ j : Fin n, Integrable (fun x : Fin n → KSMean.Row d =>
      (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4)
      (Measure.pi fun _ : Fin n => rowLawG P) :=
    fun j => integrable_eval_comp _ hG' j
  have eW : ∀ j : Fin n, ∫ x, (TighterWindow.frobPair (φ (x j).1) 1) ^ 4
      ∂(Measure.pi fun _ : Fin n => rowLawG P) = ∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P := by
    intro j
    rw [integral_eval_comp _ hW' j]
    have h2 := integral_fun_fst (μ := P) (ν := stdGaussian (MatE d))
      (fun w => (TighterWindow.frobPair (φ w) 1) ^ 4)
    simp only [probReal_univ, one_smul] at h2
    unfold rowLawG; exact h2
  have eG : ∀ j : Fin n, ∫ x, (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4
      ∂(Measure.pi fun _ : Fin n => rowLawG P) = 12 := by
    intro j
    rw [integral_eval_comp _ hG' j]
    have h2 := integral_fun_snd (μ := P) (ν := stdGaussian (MatE d))
      (fun X => (TighterWindow.frobPair (KSMean.rowFeatG d X) 1) ^ 4)
    simp only [probReal_univ, one_smul] at h2
    unfold rowLawG; rw [h2]; exact integral_trace_featG_four hd
  let g : (Fin n → KSMean.Row d) → ℝ := fun x =>
    (1 / (2 * (n : ℝ))) * ∑ j, ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 + (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4) + 8 * β ^ 2
  have ig : Integrable g (Measure.pi fun _ : Fin n => rowLawG P) :=
    ((integrable_finsetSum _ fun j _ => (iW j).add (iG j)).const_mul _).add (integrable_const _)
  have hpt : ∀ x, (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2 ≤ g x := by
    intro x
    refine (objF_one_sq_le hd hn β _).trans ?_
    have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    have : ∑ j, (TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 4 ≤ ∑ j, ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 + (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hybRowsG, hybrid]
      split_ifs
      · nlinarith [pow_two_nonneg ((TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 2)]
      · nlinarith [pow_two_nonneg ((TighterWindow.frobPair (φ (x j).1) 1) ^ 2)]
    have := mul_le_mul_of_nonneg_left this hc
    simp only [g]; linarith
  have hmeas : Continuous fun x : Fin n → KSMean.Row d =>
      (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2 := by
    have hh : Continuous fun x : Fin n → KSMean.Row d => hybRowsG φ x i := by
      refine continuous_pi fun j => ?_
      simp only [hybRowsG, hybrid]
      split_ifs
      · exact hg.feat_cont.comp (continuous_fst.comp (continuous_apply j))
      · exact KSMean.continuous_rowFeatG.comp (continuous_snd.comp (continuous_apply j))
    have hs : Continuous fun x : Fin n → KSMean.Row d =>
        ∑ j, ((0 : ℝ) - TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2 :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        ((continuous_apply j).comp hh))).pow 2
    show Continuous fun x : Fin n → KSMean.Row d => ((1 / (2 * (n : ℝ))) *
      ∑ j, ((0 : ℝ) - TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2 +
        β * (frobRidge (1 : SqMat d) + (0 : ℝ) ^ 2)) ^ 2
    exact ((continuous_const.mul hs).add continuous_const).pow 2
  have iF : Integrable (fun x : Fin n → KSMean.Row d =>
      (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2) (Measure.pi fun _ : Fin n => rowLawG P) :=
    ig.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨iF, (integral_mono iF ig hpt).trans ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : Integrable (fun x : Fin n → KSMean.Row d => ∑ j,
      ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 +
        (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4))
      (Measure.pi fun _ : Fin n => rowLawG P) :=
    integrable_finsetSum _ fun j _ => (iW j).add (iG j)
  have h3 : ∀ j : Fin n, ∫ x, ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 +
      (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4)
        ∂(Measure.pi fun _ : Fin n => rowLawG P) =
      ∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P + 12 := by
    intro j; rw [integral_add (iW j) (iG j), eW j, eG j]
  have key : ∫ x, (1 / (2 * (n : ℝ)) * ∑ j,
      ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 +
        (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4) + 8 * β ^ 2)
        ∂(Measure.pi fun _ : Fin n => rowLawG P) =
      1 / (2 * (n : ℝ)) * (n * (∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P + 12)) + 8 * β ^ 2 := by
    rw [integral_add (hsum.const_mul (1 / (2 * (n : ℝ))))
      (integrable_const (8 * β ^ 2))]
    rw [integral_const_mul]
    rw [integral_finsetSum (f := fun (j : Fin n) (x : Fin n → KSMean.Row d) =>
      (TighterWindow.frobPair (φ (x j).1) 1) ^ 4 +
        (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4) _
      (fun j _ => (iW j).add (iG j))]
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul]
  show ∫ x, (1 / (2 * (n : ℝ)) * ∑ j,
      ((TighterWindow.frobPair (φ (x j).1) 1) ^ 4 +
        (TighterWindow.frobPair (KSMean.rowFeatG d (x j).2) 1) ^ 4) + 8 * β ^ 2)
        ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ _
  rw [key]
  have : (1 / (2 * (n : ℝ))) * (n * (∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P + 12)) =
      (∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P + 12) / 2 := by field_simp
  rw [this]
  linarith

/-! ### Final comparison: the per-row error is `Cm/β² ((nγ)^{-1/2} + d√d/n)/n` -/

theorem rowStepG_mono {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → SqMat d} {β γ e e' : ℝ} (h : RowStepG D B P φ n β γ e) (he : e ≤ e') :
    RowStepG D B P φ n β γ e' := fun i hi => (h i hi).trans he

/-- The explicit constant. -/
noncomputable def cmOf (C8 MW cV : ℝ) : ℝ :=
  4 * (1 + 2 * C8 * ((MW + 12) / 2 + 8 + 1)) + cV * Real.sqrt C8 * (Real.sqrt ((MW + 12) / 2 + 8) + 1)

/-- Scalar part of the final comparison. -/
theorem final_error_le {n d : ℝ} (hn : 0 < n) (hd : 1 ≤ d) {β γ V Q C8 cV : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hQ : 0 ≤ Q) (hC8 : 0 ≤ C8) (hcV : 0 ≤ cV)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d)) :
    2 * (2 * (1 + 2 * (C8 * (Q / β ^ 2 + 1))) / (√γ * n * √n)) +
        Real.sqrt V * (Real.sqrt C8 * (Real.sqrt Q / β + 1)) / n ^ 2 ≤
      (4 * (1 + 2 * C8 * (Q + 1)) + cV * Real.sqrt C8 * (Real.sqrt Q + 1)) / β ^ 2 *
        ((Real.sqrt (n * γ))⁻¹ + d * Real.sqrt d / n) / n := by
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hsg : 0 < √γ := Real.sqrt_pos.2 hγ
  have hb2 : 0 < β ^ 2 := by positivity
  have hb21 : β ^ 2 ≤ 1 := by nlinarith
  have hsnγ : Real.sqrt (n * γ) = √n * √γ := Real.sqrt_mul hn.le γ
  have hden : √γ * n * √n = n * Real.sqrt (n * γ) := by rw [hsnγ]; ring
  -- term 1
  have t1 : 2 * (2 * (1 + 2 * (C8 * (Q / β ^ 2 + 1))) / (√γ * n * √n)) ≤
      4 * (1 + 2 * C8 * (Q + 1)) / β ^ 2 * (Real.sqrt (n * γ))⁻¹ / n := by
    rw [hden]
    have hnum : 1 + 2 * (C8 * (Q / β ^ 2 + 1)) ≤ (1 + 2 * C8 * (Q + 1)) / β ^ 2 := by
      rw [le_div_iff₀ hb2]
      have : (1 + 2 * (C8 * (Q / β ^ 2 + 1))) * β ^ 2 = β ^ 2 + 2 * C8 * Q + 2 * C8 * β ^ 2 := by
        field_simp; ring
      rw [this]; nlinarith [mul_nonneg hC8 hQ]
    have hpos : 0 < n * Real.sqrt (n * γ) := by positivity
    calc 2 * (2 * (1 + 2 * (C8 * (Q / β ^ 2 + 1))) / (n * Real.sqrt (n * γ)))
        = 4 * (1 + 2 * (C8 * (Q / β ^ 2 + 1))) / (n * Real.sqrt (n * γ)) := by ring
      _ ≤ 4 * ((1 + 2 * C8 * (Q + 1)) / β ^ 2) / (n * Real.sqrt (n * γ)) := by gcongr
      _ = _ := by field_simp
  -- term 2
  have t2 : Real.sqrt V * (Real.sqrt C8 * (Real.sqrt Q / β + 1)) / n ^ 2 ≤
      cV * Real.sqrt C8 * (Real.sqrt Q + 1) / β ^ 2 * (d * Real.sqrt d / n) / n := by
    have hsc : 0 ≤ Real.sqrt C8 * (Real.sqrt Q / β + 1) := by positivity
    have hq : Real.sqrt Q / β + 1 ≤ (Real.sqrt Q + 1) / β := by
      rw [div_add_one hβ.ne']
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    calc Real.sqrt V * (Real.sqrt C8 * (Real.sqrt Q / β + 1)) / n ^ 2
        ≤ (cV / β * (d * Real.sqrt d)) * (Real.sqrt C8 * ((Real.sqrt Q + 1) / β)) / n ^ 2 := by
          gcongr
      _ = _ := by field_simp
  have := add_le_add t1 t2
  refine this.trans ?_
  set A := 4 * (1 + 2 * C8 * (Q + 1))
  set Bc := cV * Real.sqrt C8 * (Real.sqrt Q + 1)
  set u := (Real.sqrt (n * γ))⁻¹
  set w := d * Real.sqrt d / n
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ Bc := by positivity
  have hu : 0 ≤ u := by positivity
  have hw : 0 ≤ w := by positivity
  have e : (A + Bc) / β ^ 2 * (u + w) / n =
      A / β ^ 2 * u / n + Bc / β ^ 2 * w / n + (A / β ^ 2 * w / n + Bc / β ^ 2 * u / n) := by ring
  rw [e]
  have : 0 ≤ A / β ^ 2 * w / n + Bc / β ^ 2 * u / n := by positivity
  linarith

/-- **Per-row step with explicit constant** (generic domain). Inputs: the leave-one-out scale `S`
with `β S ≤ F(I,0;β)` (reference comparison, KS (65)), the per-row structure `RowLocalG` with
`M₄ = C₈ (S² + 1)` (Prop. 2.14 (38) gives `C₈ = 8 max(1, K⁴)`), and `√V ≤ c_V β⁻¹ d^{3/2}`
(Prop. 2.16). -/
theorem rowStepG_of_scale {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P] {φ : (Fin d → ℝ) → SqMat d} (hg : GenData D B P φ) (hd : 0 < d)
    (hn : 0 < n) {β γ V MW C8 cV : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hV : 0 < V)
    (hC8 : 0 < C8) (hcV : 0 ≤ cV) (hMW0 : 0 ≤ MW)
    (hW4 : Integrable (fun w => (TighterWindow.frobPair (φ w) 1) ^ 4) P)
    (hMW : ∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P ≤ MW)
    (S : Fin n → (Fin n → KSMean.Row d) → ℝ) (hSm : ∀ i, Measurable (S i))
    (hS0 : ∀ i x, 0 ≤ S i x)
    (hSle : ∀ (i : Fin n) x, β * S i x ≤ objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d))
    (hloc : RowLocalG D B P φ n β γ (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    RowStepG D B P φ n β γ (cmOf C8 MW cV / β ^ 2 *
      ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n) / n) := by
  set Q : ℝ := (MW + 12) / 2 + 8
  have hQ : 0 < Q := by positivity
  set μ := Measure.pi fun _ : Fin n => rowLawG P
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- second moment of S
  have hF := fun i : Fin n => integral_anchor_hyb_sq_le (n := n) hg hd hn hW4 hMW β i
  have hS2le : ∀ (i : Fin n) x, S i x ^ 2 ≤
      (objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0) ^ 2 / β ^ 2 := by
    intro i x
    rw [le_div_iff₀ (by positivity)]
    have h1 := hSle i x
    have h0 := hS0 i x
    nlinarith [mul_nonneg hβ.le h0]
  have iS2 : ∀ i : Fin n, Integrable (fun x => S i x ^ 2) μ := fun i =>
    ((hF i).1.div_const (β ^ 2)).mono' ((hSm i).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hS2le i x)
  have hS2b : ∀ i : Fin n, ∫ x, S i x ^ 2 ∂μ ≤ Q / β ^ 2 := by
    intro i
    refine (integral_mono (iS2 i) ((hF i).1.div_const _) (hS2le i)).trans ?_
    rw [integral_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := (hF i).2
    have : β ^ 2 ≤ 1 := by nlinarith
    simp only [Q]; nlinarith
  have iS : ∀ i : Fin n, Integrable (S i) μ := fun i =>
    (((iS2 i).add (integrable_const 1)).div_const 2).mono' (hSm i).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hS0 i x)]
        show S i x ≤ (S i x ^ 2 + 1) / 2
        nlinarith [sq_nonneg (S i x - 1)])
  -- the two integrals
  set t : ℝ := Real.sqrt Q / β
  have ht : 0 < t := by positivity
  have htt : t ^ 2 = Q / β ^ 2 := by simp only [t]; rw [div_pow, Real.sq_sqrt hQ.le]
  have hSb : ∀ i : Fin n, ∫ x, S i x ∂μ ≤ t := by
    intro i
    have hpt : ∀ x, S i x ≤ (S i x ^ 2 / t + t) / 2 := fun x => by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : (S i x ^ 2 / t + t) * t = S i x ^ 2 + t ^ 2 := by field_simp
      nlinarith [sq_nonneg (S i x - t)]
    have ib : Integrable (fun x => (S i x ^ 2 / t + t) / 2) μ :=
      (((iS2 i).div_const t).add (integrable_const t)).div_const 2
    refine (integral_mono (iS i) ib hpt).trans ?_
    rw [integral_div, integral_add ((iS2 i).div_const t) (integrable_const t), integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    have := hS2b i
    have h2 : (∫ x, S i x ^ 2 ∂μ) / t ≤ t := by
      rw [div_le_iff₀ ht]; nlinarith [htt]
    linarith
  have hM : ∀ i x, 0 < C8 * (S i x ^ 2 + 1) := fun i x => by positivity
  have hMi : ∀ i : Fin n, Integrable (fun x => C8 * (S i x ^ 2 + 1)) μ := fun i =>
    ((iS2 i).add (integrable_const 1)).const_mul C8
  have hsq : ∀ (i : Fin n) x, Real.sqrt (C8 * (S i x ^ 2 + 1)) ≤ Real.sqrt C8 * (S i x + 1) := by
    intro i x
    rw [Real.sqrt_mul hC8.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc Real.sqrt (S i x ^ 2 + 1) ≤ Real.sqrt ((S i x + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hS0 i x])
      _ = S i x + 1 := Real.sqrt_sq (by linarith [hS0 i x])
  have hSi : ∀ i : Fin n, Integrable (fun x => Real.sqrt (C8 * (S i x ^ 2 + 1))) μ := fun i =>
    (((iS i).add (integrable_const 1)).const_mul (Real.sqrt C8)).mono'
      (by
        have : Measurable fun x => Real.sqrt (C8 * (S i x ^ 2 + 1)) :=
          ((((hSm i).pow_const 2).add measurable_const).const_mul C8).sqrt
        exact this.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsq i x)
  have hMb : ∀ i : Fin n, ∫ x, C8 * (S i x ^ 2 + 1) ∂μ ≤ C8 * (Q / β ^ 2 + 1) := by
    intro i
    rw [integral_const_mul, integral_add (iS2 i) (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [hS2b i]) hC8.le
  have hSqb : ∀ i : Fin n, ∫ x, Real.sqrt (C8 * (S i x ^ 2 + 1)) ∂μ ≤
      Real.sqrt C8 * (Real.sqrt Q / β + 1) := by
    intro i
    have iS1 : Integrable (fun x => S i x + 1) μ := (iS i).add (integrable_const 1)
    refine (integral_mono (hSi i) (iS1.const_mul (Real.sqrt C8)) (hsq i)).trans ?_
    rw [integral_const_mul, integral_add (iS i) (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [hSb i]) (Real.sqrt_nonneg _)
  have h0 := rowStepG_of_local hg hd hn hβ.le hγ hV (fun i x => C8 * (S i x ^ 2 + 1)) hM hMi hSi
    hMb hSqb hloc
  refine rowStepG_mono h0 ?_
  have := final_error_le hn' hd1 hβ hβ1 hγ hQ.le hC8.le hcV hVb
  unfold cmOf
  simpa [Q] using this

/-- **KS (25), generic domain, explicit constant.** -/
theorem ksMeanBoundG_of_scale {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P] {φ : (Fin d → ℝ) → SqMat d} (hg : GenData D B P φ) (hd : 0 < d)
    (hn : 0 < n) {β γ V MW C8 cV : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hV : 0 < V)
    (hC8 : 0 < C8) (hcV : 0 ≤ cV) (hMW0 : 0 ≤ MW)
    (hW4 : Integrable (fun w => (TighterWindow.frobPair (φ w) 1) ^ 4) P)
    (hMW : ∫ w, (TighterWindow.frobPair (φ w) 1) ^ 4 ∂P ≤ MW)
    (S : Fin n → (Fin n → KSMean.Row d) → ℝ) (hSm : ∀ i, Measurable (S i))
    (hS0 : ∀ i x, 0 ≤ S i x)
    (hSle : ∀ (i : Fin n) x, β * S i x ≤ objF TighterWindow.frobPair frobRidge (hybRowsG φ x i) β 1 0)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d))
    (hloc : RowLocalG D B P φ n β γ (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    KSMeanBound (Measure.pi fun _ : Fin n => P) (designMeasure (MatE d) n) D B β γ
      (fun v i => φ (v i)) (fun X => featG (d := d) X)
      (cmOf C8 MW cV / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)) := by
  have h := ksMeanBound_of_rowStepG hg hd hβ.le hγ.le
    (rowStepG_of_scale hg hd hn hβ hβ1 hγ hV hC8 hcV hMW0 hW4 hMW S hSm hS0 hSle hVb hloc)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [mul_div_cancel₀ _ hn'] at h

end EllipsoidFitting.TighterWindow.KSMeanGen
