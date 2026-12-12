import tighter.ks_mean_v_adapter
import tighter.ks_prop_2_16_hessian
import tighter.ks_row_input_integrability
import tighter.gaussian_matrix_concentration

/-!
# KS Prop. 2.16 under the Gaussian row law `lawG` (worker A14)

The Gaussian row feature is `rowFeatG X = √(2/d) symPart X`, `X ∼ stdGaussian (MatE d)`.
Writing `X = embedMat y` with `y ∼ stdGaussianPi (d*d)` (`stdGaussianPi_map_embedMat`), the
coordinates of `rowFeatG X` in an orthonormal family of symmetric matrices `b` are
`⟨rowFeatG X, bⱼ⟩ = σ (B y)ⱼ` with `σ = √(2/d)` and `Bⱼₖ = bⱼ(matIdx k)`, `B Bᵀ = I`
(`coordZ_rowFeatG_embedMat`, `gB_mul_transpose`). Hence A02's `prop_2_16_gauss_hessian` applies
with `σ² = 2/d`:

* `prop_2_16_lawG`: `∫ (ℓ - Eℓ)² d lawG ≤ 2β⁻² N (√2 + 1)²`;
* `integrable_ellZ_sub_sq_lawG`, `integrable_ellZ_sub_sq_lawW`: integrability of `(ℓ - m)²`;
* `integral_ellZ_lawW_eq_lawG`: the two leverage means coincide (covariance matching);
* `V_bound_both`: with `ℓbar := E_W ℓ` and
  `V := 2β⁻² N (√(30000/d)/(2/d) + 1)²`, both `∫ (ℓ - ℓbar)² ≤ V` (W and G sides), together with
  the integrabilities, and (`sqrt_V_le`) `√V ≤ c_V β⁻¹ d √d`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow KS216 KS214

variable {d N : ℕ}

/-- The coordinate matrix `Bⱼₖ = bⱼ(matIdx k)` of an orthonormal family. -/
def gB (b : Fin N → Mat d) : Matrix (Fin N) (Fin (d * d)) ℝ :=
  Matrix.of fun j k => b j ((matIdx d) k).1 ((matIdx d) k).2

theorem gB_mul_transpose (b : Fin N → Mat d)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0) :
    gB b * (gB b)ᵀ = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply, ← hb j l]
  simp only [gB, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (matIdx d) (fun p => b j p.1 p.2 * b l p.1 p.2)

theorem inner_embedMat_ofMat (y : Fin (d * d) → ℝ) (R : Mat d) :
    ⟪embedMat y, ofMat R⟫ = ∑ k, R ((matIdx d) k).1 ((matIdx d) k).2 * y k := by
  rw [PiLp.inner_apply]
  simp only [embedMat, ofMat, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply]
  rw [← Equiv.sum_comp (matIdx d) (fun p : Fin d × Fin d => _)]
  simp

theorem coordZ_rowFeatG_embedMat (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (y : Fin (d * d) → ℝ) :
    coordZ b (KSMean.rowFeatG d (embedMat y)) = gaussY (Real.sqrt (2 / d)) (gB b) y := by
  funext j
  simp only [coordZ, gaussY, Pi.smul_apply, smul_eq_mul]
  rw [frobPair_rowFeatG _ (hsym j), inner_embedMat_ofMat]
  simp [gB, Matrix.mulVec, dotProduct]

theorem ellZ_rowFeatG_embedMat (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ) :
    (fun y => ellZ b Q v c (KSMean.rowFeatG d (embedMat y))) =
      ell (gaussY (Real.sqrt (2 / d)) (gB b)) Q v c := by
  funext y
  simp only [ellZ, ell, quadY, linY, coordZ_rowFeatG_embedMat b hsym y]

/-- `lawG` as an image of the standard Gaussian on `Fin (d*d) → ℝ`. -/
theorem lawG_eq_map (d : ℕ) :
    KSMean.lawG d = (stdGaussianPi (d * d)).map (fun y => KSMean.rowFeatG d (embedMat y)) := by
  rw [KSMean.lawG, ← stdGaussianPi_map_embedMat, Measure.map_map
    KSMean.continuous_rowFeatG.measurable measurable_embedMat]
  rfl

theorem measurable_rowFeatG_embedMat :
    Measurable (fun y : Fin (d * d) → ℝ => KSMean.rowFeatG d (embedMat y)) :=
  (KSMean.continuous_rowFeatG.comp continuous_embedMat).measurable

theorem integral_ellZ_sub_sq_lawG (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ) :
    ∫ z, (ellZ b Q v c z - ∫ z', ellZ b Q v c z' ∂KSMean.lawG d) ^ 2 ∂KSMean.lawG d =
      variance (ell (gaussY (Real.sqrt (2 / d)) (gB b)) Q v c) (stdGaussianPi (d * d)) := by
  have hm := (continuous_ellZ b Q v c).measurable
  rw [← variance_eq_integral hm.aemeasurable, lawG_eq_map,
    variance_map hm.aemeasurable measurable_rowFeatG_embedMat.aemeasurable]
  exact congrArg (fun f => variance f (stdGaussianPi (d * d))) (ellZ_rowFeatG_embedMat b hsym Q v c)

/-- **KS Prop. 2.16 under the Gaussian row law `lawG`** (Hessian form, `λ = σ² = 2/d`). -/
theorem prop_2_16_lawG (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    ∫ z, (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z' ∂KSMean.lawG d) ^ 2
          ∂KSMean.lawG d ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt 2 + 1) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hσ : 0 < Real.sqrt (2 / d) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (2 / d) ^ 2 = 2 / d := Real.sq_sqrt (by positivity)
  refine (integral_ellZ_sub_sq_lawG b hsym (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)).le.trans ?_
  exact prop_2_16_gauss_hessian hσ hβ hN (gB b) (gB_mul_transpose b hb) H hHs
    (by rw [hsq]; exact hH)

/-! ### Integrability and the common mean -/

theorem memLp_coordZ_lawG (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian) (j : Fin N) :
    MemLp (fun z => coordZ b z j) 4 (KSMean.lawG d) := by
  have hc : AEStronglyMeasurable (fun z => coordZ b z j)
      ((stdGaussianPi (d * d)).map (fun y => KSMean.rowFeatG d (embedMat y))) :=
    (continuous_frobPair_left (b j)).aestronglyMeasurable
  rw [lawG_eq_map, memLp_map_measure_iff hc measurable_rowFeatG_embedMat.aemeasurable]
  have e : (fun z => coordZ b z j) ∘ (fun y => KSMean.rowFeatG d (embedMat y)) =
      fun y => gaussY (Real.sqrt (2 / d)) (gB b) y j := by
    funext y; simp only [Function.comp_apply, coordZ_rowFeatG_embedMat b hsym y]
  rw [e]; exact memLp_gaussY _ _ j

theorem memLp_coordZ_lawW (b : Fin N → Mat d) (j : Fin N) :
    MemLp (fun z => coordZ b z j) 4 (lawWg (stdGaussianPoint d) quadFeature) := by
  unfold lawWg
  have hc : AEStronglyMeasurable (fun z => coordZ b z j)
      ((stdGaussianPoint d).map quadFeature) :=
    (continuous_frobPair_left (b j)).aestronglyMeasurable
  rw [memLp_map_measure_iff hc continuous_quadFeature.measurable.aemeasurable]
  exact memLp_actualY b j

theorem memLp_ellZ_of {μ : Measure (SqMat d)} [IsProbabilityMeasure μ] (b : Fin N → Mat d)
    (hY : ∀ j, MemLp (fun z => coordZ b z j) 4 μ) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (c : ℝ) : MemLp (ellZ b Q v c) 2 μ := by
  have h1 : MemLp (quadY (fun z => coordZ b z) Q) 2 μ := memLp_quadY hY Q
  have h2 : MemLp (fun z => 2 * linY (fun z => coordZ b z) v z) 2 μ :=
    (memLp_linY hY v).const_mul 2
  have h3 : MemLp (fun _ : SqMat d => c) 2 μ := memLp_const c
  have e : ellZ b Q v c = (quadY (fun z => coordZ b z) Q - fun z => 2 * linY (fun z => coordZ b z) v z) +
      fun _ => c := by
    funext z; simp only [ellZ, ell, Pi.add_apply, Pi.sub_apply]
  rw [e]; exact (h1.sub h2).add h3

theorem integrable_ellZ_sub_sq_lawG (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c m : ℝ) :
    Integrable (fun z => (ellZ b Q v c z - m) ^ 2) (KSMean.lawG d) :=
  ((memLp_ellZ_of b (memLp_coordZ_lawG b hsym) Q v c).sub (memLp_const m)).integrable_sq

theorem integrable_ellZ_sub_sq_lawW (b : Fin N → Mat d)
    (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c m : ℝ) :
    Integrable (fun z => (ellZ b Q v c z - m) ^ 2) (lawWg (stdGaussianPoint d) quadFeature) :=
  ((memLp_ellZ_of b (memLp_coordZ_lawW b) Q v c).sub (memLp_const m)).integrable_sq

/-- Polarization: mixed second moments from the second moments `E⟨z,R⟩² = frobRidge R`. -/
theorem integral_frobPair_mul_of {μ : Measure (SqMat d)} {θ η : SqMat d}
    (hθ : θ.IsHermitian) (hη : η.IsHermitian)
    (h2 : ∀ R : SqMat d, R.IsHermitian →
      ∫ z, TighterWindow.frobPair z R ^ 2 ∂μ = frobRidge R)
    (hi : ∀ R : SqMat d, R.IsHermitian → Integrable (fun z => TighterWindow.frobPair z R ^ 2) μ) :
    ∫ z, TighterWindow.frobPair z θ * TighterWindow.frobPair z η ∂μ =
      (frobRidge (θ + η) - frobRidge θ - frobRidge η) / 2 := by
  have hθη : (θ + η).IsHermitian := hθ.add hη
  have e : (fun z => TighterWindow.frobPair z θ * TighterWindow.frobPair z η) = fun z =>
      (TighterWindow.frobPair z (θ + η) ^ 2 - TighterWindow.frobPair z θ ^ 2 -
        TighterWindow.frobPair z η ^ 2) / 2 := by
    funext z; rw [map_add]; ring
  rw [e, integral_div,
    integral_sub (f := fun z => TighterWindow.frobPair z (θ + η) ^ 2 - TighterWindow.frobPair z θ ^ 2)
      (g := fun z => TighterWindow.frobPair z η ^ 2) ((hi _ hθη).sub (hi _ hθ)) (hi _ hη),
    integral_sub (f := fun z => TighterWindow.frobPair z (θ + η) ^ 2)
      (g := fun z => TighterWindow.frobPair z θ ^ 2) (hi _ hθη) (hi _ hθ), h2 _ hθη, h2 _ hθ, h2 _ hη]

theorem sq_integrable_lawW (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) :
    Integrable (fun z => TighterWindow.frobPair z R ^ 2) (lawWg (stdGaussianPoint d) quadFeature) :=
  (KSRowInputA10.r2_lawW hd hR 0).1.congr (Filter.Eventually.of_forall fun z => by simp)

theorem sq_integrable_lawG {R : SqMat d} (hR : R.IsHermitian) :
    Integrable (fun z => TighterWindow.frobPair z R ^ 2) (KSMean.lawG d) :=
  (KSRowInputA10.r2_lawG hR 0).1.congr (Filter.Eventually.of_forall fun z => by simp)

/-- **Common leverage mean** (covariance matching): `E_W ℓ = E_G ℓ`. -/
theorem integral_ellZ_lawW_eq_lawG (hd : 0 < d) (b : Fin N → Mat d)
    (hsym : ∀ j, (b j).IsHermitian) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ) :
    ∫ z, ellZ b Q v c z ∂lawWg (stdGaussianPoint d) quadFeature =
      ∫ z, ellZ b Q v c z ∂KSMean.lawG d := by
  have hW := memLp_coordZ_lawW (d := d) b
  have hG := memLp_coordZ_lawG b hsym
  have e : ∀ z, ellZ b Q v c z = ∑ j, ∑ k, Q j k * (coordZ b z j * coordZ b z k) +
      ∑ j, (-2 * v j) * coordZ b z j + c := by
    intro z
    simp only [ellZ, ell, quadY, linY]
    rw [show (∑ j, (-2 * v j) * coordZ b z j) = -(2 * ∑ j, v j * coordZ b z j) by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring,
      show (∑ j, ∑ k, Q j k * (coordZ b z j * coordZ b z k)) =
          ∑ j, ∑ k, Q j k * coordZ b z j * coordZ b z k from
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring]
    ring
  simp_rw [e]
  refine integral_quadratic_eq_of_moments (fun z => coordZ b z) (fun z => coordZ b z)
    (fun j => (hW j).integrable (by norm_num)) (fun j => (hG j).integrable (by norm_num))
    (fun j k => ?_) (fun j k => ?_) (fun j => ?_) (fun j k => ?_) Q (fun j => -2 * v j) c
  · have := ((hW j).mul (hW k) (r := 2)).integrable one_le_two
    exact this.congr (Filter.Eventually.of_forall fun z => by simp)
  · have := ((hG j).mul (hG k) (r := 2)).integrable one_le_two
    exact this.congr (Filter.Eventually.of_forall fun z => by simp)
  · show ∫ z, TighterWindow.frobPair z (b j) ∂_ = ∫ z, TighterWindow.frobPair z (b j) ∂_
    rw [(KSRowInputA10.moments_lawW hd (hsym j)).1, (KSRowInputA10.moments_lawG (hsym j)).1]
  · show ∫ z, TighterWindow.frobPair z (b j) * TighterWindow.frobPair z (b k) ∂_ =
      ∫ z, TighterWindow.frobPair z (b j) * TighterWindow.frobPair z (b k) ∂_
    rw [integral_frobPair_mul_of (hsym j) (hsym k)
        (fun R hR => (KSRowInputA10.moments_lawW hd hR).2) (fun R hR => sq_integrable_lawW hd hR),
      integral_frobPair_mul_of (hsym j) (hsym k)
        (fun R hR => (KSRowInputA10.moments_lawG hR).2) (fun R hR => sq_integrable_lawG hR)]

/-- `√2 ≤ √(30000/d)/(2/d)` for `d ≥ 1`. -/
theorem sqrt_two_le_ratio (hd : 0 < d) : Real.sqrt 2 ≤ Real.sqrt (30000 / d) / (2 / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX : 0 ≤ Real.sqrt (30000 / d) / (2 / d) := by positivity
  have hsq : (Real.sqrt (30000 / d) / (2 / d)) ^ 2 = 7500 * d := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  calc Real.sqrt 2 ≤ Real.sqrt ((Real.sqrt (30000 / d) / (2 / d)) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [hsq]; nlinarith)
    _ = _ := Real.sqrt_sq hX

/-- **The `V` input of `KSRowInput`, both row laws.** With `ℓ = ellZ b (blocks of H⁻¹)`,
`ℓbar = E_W ℓ` and `V = 2β⁻² N (√(30000/d)/(2/d) + 1)²` (so `sqrt_V_le` gives
`√V ≤ c_V β⁻¹ d √d` when `N ≤ d²`): the integrabilities of `(ℓ - ℓbar)²` and
`∫ (ℓ - ℓbar)² ≤ V` under both `lawW` and `lawG`. -/
theorem V_bound_both (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    let ℓ := ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)
    let ℓbar := ∫ z, ℓ z ∂lawWg (stdGaussianPoint d) quadFeature
    Integrable (fun z => (ℓ z - ℓbar) ^ 2) (lawWg (stdGaussianPoint d) quadFeature) ∧
    Integrable (fun z => (ℓ z - ℓbar) ^ 2) (KSMean.lawG d) ∧
    ∫ z, (ℓ z - ℓbar) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2 ∧
    ∫ z, (ℓ z - ℓbar) ^ 2 ∂KSMean.lawG d ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2 := by
  intro ℓ ℓbar
  have hm : ℓbar = ∫ z, ℓ z ∂KSMean.lawG d :=
    integral_ellZ_lawW_eq_lawG hd b hsym (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)
  refine ⟨integrable_ellZ_sub_sq_lawW b _ _ _ _, integrable_ellZ_sub_sq_lawG b hsym _ _ _ _,
    prop_2_16_lawW hd hβ hN b hsym hb H hHs hH, ?_⟩
  rw [hm]
  refine (prop_2_16_lawG hd hβ hN b hsym hb H hHs hH).trans ?_
  have h := sqrt_two_le_ratio hd
  gcongr

/-- **Packaged form for `KSRowInput`**: `ℓbar = E_W ℓ`, the bounds under both laws, and
`√V ≤ c_V β⁻¹ d √d` with `c_V = √2 (√7500 + 1)` when `N ≤ d²`. -/
theorem V_input_rowG (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hN : 1 ≤ N)
    (hNd : (N : ℝ) ≤ (d : ℝ) ^ 2)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    ∃ V : ℝ, 0 < V ∧
      Real.sqrt V ≤ Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d) ∧
      Integrable (fun z => (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z'
          ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2) (lawWg (stdGaussianPoint d) quadFeature) ∧
      Integrable (fun z => (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z'
          ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2) (KSMean.lawG d) ∧
      ∫ z, (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z'
          ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature ≤ V ∧
      ∫ z, (ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z -
        ∫ z', ellZ b (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z'
          ∂lawWg (stdGaussianPoint d) quadFeature) ^ 2 ∂KSMean.lawG d ≤ V := by
  obtain ⟨h1, h2, h3, h4⟩ := V_bound_both hd hβ hN b hsym hb H hHs hH
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨_, by positivity, sqrt_V_le hd hβ hNd, h1, h2, h3, h4⟩

end EllipsoidFitting.TighterWindow.KSMeanGen
