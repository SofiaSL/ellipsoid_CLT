import Ellipsoid.CLT.light_width_base
import Ellipsoid.CLT.initial_uncap
import Ellipsoid.CLT.offset_spectral
import Ellipsoid.CLT.spectral_moment

/-! # Width after imposing the head equations

The dual bound uses the full symmetric adjoint. We can take the symmetric
part of a Gaussian probe after projecting away the span of the head rows.
Reflection in that span preserves the Gaussian law, so the operator norm
estimate for the original probe also bounds that of the projection.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open TighterWindow
open private initial_probe_small from Ellipsoid.CLT.initial_uncap
open private spectral_norm from Ellipsoid.CLT.offset_spectral

variable {d m : ℕ}

private def spanHead (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) :=
  Submodule.span ℝ (Set.range fun i : H => Offset.feature (v i))

private lemma rank_le (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) :
    Module.finrank ℝ (spanHead v H) ≤ H.card := by
  have h := finrank_range_le_card (R:=ℝ) (fun i : H => Offset.feature (v i))
  rwa [Fintype.card_coe] at h

private def sym (g : MatE d) := ofMat (symPart (toMat g))

private lemma sym_pair (g : MatE d) :
    ⟪g, sym g⟫ = ‖sym g‖^2 := by
  rw [sym,inner_ofMat,norm_sq_ofMat,frobInner_symPart _ (symPart_isHermitian _).isSymm]

private lemma sym_orthogonal (v : Fin m → Fin d → ℝ) (H : Finset (Fin m))
    (g : MatE d) :
    let U := spanHead v H
    ∀ y ∈ U, ⟪y, sym (g - U.starProjection g)⟫ = 0 := by
  intro U y hy
  refine Submodule.span_induction
    (p := fun y _ => ⟪y, sym (g - U.starProjection g)⟫ = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i,rfl⟩
    have hs : (rankOneRow (v i)).IsSymm := by
      unfold IsSymm rankOneRow
      rw [transpose_smul, transpose_sub, transpose_vecMulVec, transpose_one]
    change ⟪ofMat (rankOneRow (v i)), sym (g - U.starProjection g)⟫ = 0
    rw [real_inner_comm,sym,inner_ofMat,toMat_ofMat,frobInner_symPart _ hs,
      ← inner_ofMat]
    exact U.starProjection_inner_eq_zero g _ (Submodule.subset_span ⟨i,rfl⟩)
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left,hx,hy,zero_add]
  · intro a x _ hx
    rw [real_inner_smul_left,hx,mul_zero]

private lemma op_norm (g : MatE d) (h : OpBound (symPart (toMat g)) (3/2 * √d)) :
    ‖symPart (toMat g)‖ ≤ 3/2 * √d := by
  have hS := symPart_isHermitian (toMat g)
  rw [eq_specMat_eigenvalues hS, spectral_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨e1,e2⟩ := eigenvalue_eq_quad hS i
  have hi := h ⇑(hS.eigenvectorBasis i)
  rw [e2,mul_one,← e1] at hi
  rwa [Real.norm_eq_abs]

private lemma projected_op (U : Submodule ℝ (MatE d)) (g : MatE d)
    (hg : OpBound (symPart (toMat g)) (3/2 * √d))
    (hr : OpBound (symPart (toMat (U.reflection g))) (3/2 * √d)) :
    ‖toMat (sym (g - U.starProjection g))‖ ≤ 3/2 * √d := by
  have he : g - U.starProjection g = (1/2:ℝ) • (g - U.reflection g) := by
    rw [Submodule.reflection_apply,two_smul]
    module
  have hs : symPart (toMat ((1/2:ℝ) • (g - U.reflection g))) =
      (1/2:ℝ) • (symPart (toMat g) - symPart (toMat (U.reflection g))) := by
    ext i j
    simp [symPart,toMat]
    ring
  rw [sym,toMat_ofMat,he,hs,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hb := (norm_sub_le _ _).trans (add_le_add (op_norm g hg) (op_norm _ hr))
  linarith only [hb]

private lemma projected_large (U : Submodule ℝ (MatE d)) (g : MatE d)
    (hg : 12/25 * (d:ℝ) ≤ coneSup g) (hn : 12/25 * (d:ℝ) ≤ coneSup (-g))
    (hp : ‖U.starProjection g‖^2 < (d:ℝ)^2/1024) :
    16 * (d:ℝ) / 25 ≤ ‖sym (g - U.starProjection g)‖ := by
  have h0 : 27 * (d:ℝ)/40 ≤ ‖sym g‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sym,norm_sq_ofMat,← coneSup_sq_add_neg]
    nlinarith only [pow_le_pow_left₀ (by positivity) hg 2, pow_le_pow_left₀ (by positivity) hn 2,
      sq_nonneg (d:ℝ)]
  have h1 : ‖sym (U.starProjection g)‖ ≤ (d:ℝ)/32 := by
    refine (Spectral.symPart_norm _).trans (le_of_sq_le_sq ?_ (by positivity))
    linarith only [hp]
  have he : sym (g - U.starProjection g) = sym g - sym (U.starProjection g) :=
    ofMat_symPart_sub _ _
  rw [he]
  linarith only [h0,h1, norm_sub_norm_le (sym g) (sym (U.starProjection g)),Nat.cast_nonneg (α:=ℝ) d]

private theorem find_test (hd : 0 < d) (v : Fin m → Fin d → ℝ) (H : Finset (Fin m))
    (g : MatE d) (hg : 12/25 * (d:ℝ) ≤ coneSup g) (hn : 12/25 * (d:ℝ) ≤ coneSup (-g))
    (hop : OpBound (symPart (toMat g)) (3/2 * √d))
    (hr : OpBound (symPart (toMat ((spanHead v H).reflection g))) (3/2 * √d))
    (hp : ‖(spanHead v H).starProjection g‖^2 < (d:ℝ)^2/1024) :
    ∃ B ∈ tests v H, 16 * (d:ℝ) / 25 ≤ ⟪g,B⟫ := by
  let U := spanHead v H
  let X := sym (g - U.starProjection g)
  have hx : 16 * (d:ℝ) / 25 ≤ ‖X‖ := projected_large U g hg hn hp
  have hpos : 0 < ‖X‖ := lt_of_lt_of_le (by positivity) hx
  have hpair : ⟪g,X⟫ = ‖X‖^2 := by
    have h := sym_pair (g - U.starProjection g)
    rw [inner_sub_left, sym_orthogonal v H g _ (U.starProjection_apply_mem g), sub_zero] at h
    exact h
  have he : toMat (‖X‖⁻¹ • X) = ‖X‖⁻¹ • toMat X := rfl
  refine ⟨‖X‖⁻¹ • X,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne']
  · rw [he]
    have hX : (toMat X).IsHermitian := by
      rw [show X = ofMat _ from rfl, toMat_ofMat]
      apply symPart_isHermitian
    exact hX.smul (by rfl)
  · rw [he,norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hpos,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h0 := mul_le_mul_of_nonneg_right (projected_op U g hop hr) (sqrt_nonneg (d:ℝ))
    rw [mul_assoc (3/2:ℝ),mul_self_sqrt (by positivity)] at h0
    change ‖toMat X‖ * √d ≤ _
    linarith only [h0,hx,Nat.cast_nonneg (α:=ℝ) d]
  · intro i hi
    rw [real_inner_smul_right,sym_orthogonal v H g _
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩),mul_zero]
  · rw [real_inner_smul_right,hpair,sq,← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
    exact hx

/-- The expected squared length lost in removing a span is its dimension. -/
private lemma projection_moment (U : Submodule ℝ (MatE d)) :
    Integrable (fun g => ‖U.starProjection g‖^2) (stdGaussian (MatE d)) ∧
    (∫ g, ‖U.starProjection g‖^2 ∂stdGaussian (MatE d)) = Module.finrank ℝ U := by
  let b := stdOrthonormalBasis ℝ U
  let e := fun i => (b i : MatE d)
  have he (g : MatE d) : ‖U.starProjection g‖^2 = ∑ i, ⟪e i,g⟫ * ⟪e i,g⟫ := by
    change ‖U.orthogonalProjectionOnto g‖^2 = _
    rw [← b.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,sq,e]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_inner_mul_inner _ _,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_inner_mul_inner _ _)]
  have hn (i) : ⟪e i,e i⟫ = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    change ‖b i‖^2 = _
    rw [b.orthonormal.1 i,one_pow]
  simp only [integral_inner_mul_inner,hn]
  simp

private def bad (U : Submodule ℝ (MatE d)) : Set (MatE d) :=
  let A := {g : MatE d | coneSup g < 12/25 * d}
  let B := {g : MatE d | ¬ OpBound (symPart (toMat g)) (3/2 * √d)}
  (A ∪ ((fun g => -g) ⁻¹' A)) ∪ (B ∪ (U.reflection ⁻¹' B)) ∪
    {g | (d:ℝ)^2/1024 ≤ ‖U.starProjection g‖^2}

private lemma bad_measurable (U : Submodule ℝ (MatE d)) : MeasurableSet (bad U) := by
  have hA := measurableSet_lt (continuous_coneSup (d:=d)).measurable
    (measurable_const (a:=12/25 * (d:ℝ)))
  have hB := (isClosed_opBound (d:=d) (3/2 * √d)).measurableSet.compl
  exact ((hA.union (hA.preimage measurable_neg)).union
    (hB.union (hB.preimage U.reflection.continuous.measurable))).union
    (measurableSet_le measurable_const (U.starProjection.continuous.norm.pow 2).measurable)

private lemma bad_probability {U : Submodule ℝ (MatE d)} (hd : 50 ≤ d)
    (he : exp (-(d/12500:ℝ)) ≤ 1/1024)
    (hu : (Module.finrank ℝ U : ℝ) ≤ (d:ℝ)^2 / 32768) :
    (stdGaussian (MatE d)).real (bad U) ≤ 1/16 := by
  let μ := stdGaussian (MatE d)
  let A := {g : MatE d | coneSup g < 12/25 * d}
  let B := {g : MatE d | ¬ OpBound (symPart (toMat g)) (3/2 * √d)}
  have hA : MeasurableSet A := measurableSet_lt continuous_coneSup.measurable measurable_const
  have hB : MeasurableSet B := (isClosed_opBound _).measurableSet.compl
  have ha : μ.real A ≤ 2 * exp (-(d/12500:ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (initial_probe_small hd)
  have hb : μ.real B ≤ 6 * exp (-(d/12500:ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (initial_probe_op_tail d)
  have ha' : μ.real ((fun g => -g) ⁻¹' A) = μ.real A := by
    rw [measureReal_def,← Measure.map_apply measurable_neg hA,stdGaussian_map_neg]
    rfl
  have hb' : μ.real (U.reflection ⁻¹' B) = μ.real B := by
    rw [measureReal_def,← Measure.map_apply U.reflection.continuous.measurable hB,
      stdGaussian_map]
    rfl
  have hp := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (projection_moment U).1 ((d:ℝ)^2/1024)
  rw [(projection_moment U).2] at hp
  have hc : μ.real {g | (d:ℝ)^2/1024 ≤ ‖U.starProjection g‖^2} ≤ 1/32 := by
    have hd' : 0 < d := by omega
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)^2/1024)
    exact hp.trans (hu.trans_eq (by ring))
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _))) hc).trans ?_)
  rw [ha',hb']
  linarith only [ha,hb,he]

private lemma width_of_bad (hd : 0 < d) (v : Fin m → Fin d → ℝ) (H : Finset (Fin m))
    (hb : (stdGaussian (MatE d)).real (bad (spanHead v H)) ≤ 1/16) :
    (tests v H).Nonempty ∧ 3 * (d:ℝ) / 5 ≤ gaussWidth (tests v H) := by
  let μ := stdGaussian (MatE d)
  let E := (bad (spanHead v H))ᶜ
  let T := tests v H
  let a := 16 * (d:ℝ) / 25
  have hE : MeasurableSet E := (bad_measurable _).compl
  have hm : 15/16 ≤ μ.real E := by
    rw [measureReal_compl (bad_measurable _),probReal_univ]
    linarith only [hb]
  have htest (g : MatE d) (hg : g ∈ E) : ∃ B ∈ T, a ≤ ⟪g,B⟫ := by
    simp only [E,bad,Set.mem_compl_iff,Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,
      not_or,not_not,not_le,not_lt] at hg
    exact find_test hd v H g hg.1.1.1 hg.1.1.2 hg.1.2.1 hg.1.2.2 hg.2
  have hn : T.Nonempty := by
    have hne : E.Nonempty := by
      by_contra! h
      rw [h,measureReal_empty] at hm
      norm_num at hm
    obtain ⟨g,hg⟩ := hne
    obtain ⟨B,hB,_⟩ := htest g hg
    exact ⟨B,hB⟩
  have hu : ∀ B ∈ T, ‖B‖ ≤ 1 := fun _ h => h.1.le
  have hsupport (g : MatE d) : E.indicator (fun _ => a) g ≤ supOnE T g := by
    by_cases h : g ∈ E
    · obtain ⟨B,hB,hg⟩ := htest g h
      rw [Set.indicator_of_mem h]
      exact hg.trans (le_supOnE hu g hB)
    · rw [Set.indicator_of_notMem h]
      obtain ⟨B,hB⟩ := hn
      have hB' : -B ∈ T := by
        have he : toMat (-B) = -toMat B := rfl
        refine ⟨by rw [norm_neg,hB.1],he.symm ▸ hB.2.1.neg,?_,?_⟩
        · rw [he,norm_neg]
          exact hB.2.2.1
        · intro i hi
          rw [inner_neg_right,hB.2.2.2 i hi,neg_zero]
      have hf := le_supOnE hu g hB'
      rw [inner_neg_right] at hf
      linarith only [hf,le_supOnE hu g hB]
  have hi : Integrable (supOnE T) μ := integrable_of_lipschitz (supOnE_lipschitz hu hn)
  refine ⟨hn,le_trans ?_ (integral_mono ((integrable_const a).indicator hE) hi hsupport)⟩
  rw [integral_indicator_const _ hE,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (show 0 ≤ a by unfold a; positivity))
  unfold a
  exact le_of_eq (by ring)

/-- The full symmetric test space retains a positive width gap over the
weight sphere, uniformly in the data on the head. Paper: Proposition 3.14 (related estimate). -/
theorem tests_width : ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : Finset (Fin m)), (H.card:ℝ) ≤ (d:ℝ) * log d ^ 2 →
      (tests v H).Nonempty ∧ 3 * (d:ℝ) / 5 ≤ gaussWidth (tests v H) := by
  have he : Tendsto (fun d : ℕ => exp (-(d/12500:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num : (0:ℝ)<12500)))
  have hl : Tendsto (fun d : ℕ => log d ^ 2 / d) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 50,he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/1024)),
    hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/32768))] with d hd he' hl' m v H hH
  have hd' : 0 < d := by omega
  refine width_of_bad hd' v H (bad_probability hd he' ?_)
  refine (Nat.cast_le.mpr (rank_le v H)).trans (hH.trans ?_)
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<d)).mp hl'
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans_eq (by ring)

end EllipsoidFitting.CriticalCLT.Separator.Light
