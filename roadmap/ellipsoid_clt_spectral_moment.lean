import roadmap.ellipsoid_clt_spectral_mean
import tighter.gaussian_width_fit
import random_matrix.gaussian

/-!
# Removing integrability hypotheses in the spectral comparison

A sixth moment of the unprojected Gaussian matrix controls the second
moment of the cubic polynomial perturbation. This rough estimate suffices
to discard exceptional spectra of probability of order d to the minus ten.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

open scoped Matrix.Norms.Frobenius in
private theorem ofMat_norm (A : Mat d) : ‖ofMat A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg (ofMat A)),
    norm_sq_ofMat, frobInner_eq_sum]
  simp [sq]

open scoped Matrix.Norms.Frobenius in
theorem product_norm (A B : Mat d) :
    ‖ofMat (A * B)‖ ≤ ‖ofMat A‖ * ‖ofMat B‖ := by
  rw [ofMat_norm, ofMat_norm, ofMat_norm]
  exact Matrix.frobenius_norm_mul _ _

open scoped Matrix.Norms.Frobenius in
theorem transpose_norm (A : Mat d) : ‖ofMat Aᵀ‖ = ‖ofMat A‖ := by
  rw [ofMat_norm, ofMat_norm,Matrix.frobenius_norm_transpose]

theorem identity_norm (d : ℕ) : ‖ofMat (1 : Mat d)‖ = √d := by
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sq_ofMat,frobInner_one_left,trace_one,Fintype.card_fin]

theorem symPart_norm (g : MatE d) : ‖ofMat (symPart (toMat g))‖ ≤ ‖g‖ := by
  change ‖(1/2:ℝ) • (ofMat (toMat g) + ofMat (toMat g)ᵀ)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [transpose_norm, ofMat_toMat]
  linarith

theorem center_norm (A : Mat d) : ‖ofMat (centerSpectrum A)‖ ≤ ‖ofMat A‖ := by
  by_cases hd : d = 0
  · subst d; simp [centerSpectrum]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_ofMat,norm_sq_ofMat,centerSpectrum,frobInner_sub_right,frobInner_smul_right,
    frobInner_sub_left,frobInner_sub_left,frobInner_smul_left,frobInner_smul_left,
    frobInner_one_left,frobInner_one_left,frobInner_comm A 1,frobInner_one_left,trace_one,
    Fintype.card_fin]
  have hd' : 0 < (d:ℝ) := by positivity
  field_simp
  nlinarith [sq_nonneg A.trace]

private theorem sixth_scalar (g : MatE d) :
    ‖g‖^6 ≤ (d:ℝ)^4 * ∑ i, g i^6 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i => g i ^ 2) (by norm_num : (1:ℝ) ≤ 3) (fun i _ => sq_nonneg _)
  rw [show (6:ℕ) = 2*3 by decide, pow_mul,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  norm_num [Fintype.card_prod,Real.rpow_ofNat] at h
  convert h using 1 ; ring_nf

private lemma coordinate_sixth (i : Fin d × Fin d) :
    (∫ g : MatE d, g i ^ 6 ∂stdGaussian (MatE d)) = 15 ∧
      Integrable (fun g : MatE d => g i^6) (stdGaussian (MatE d)) := by
  have hp : MeasurePreserving (fun x : MatE d => x i) (stdGaussian (MatE d)) (gaussianReal 0 1) := by
    refine ⟨(PiLp.continuous_apply _ _ _).measurable,?_⟩
    rw [← map_pi_eq_stdGaussian,Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin d × Fin d => ℝ) i).measurable (show Measurable (WithLp.toLp 2 : (Fin d × Fin d → ℝ) → MatE d) by fun_prop)]
    exact (measurePreserving_eval (fun _ => gaussianReal 0 1) i).map_eq
  have hi := Graph.gaussian_pow_integrable 1 6
  refine ⟨?_,hp.integrable_comp_of_integrable hi⟩
  have he : (∫ g : MatE d, g i^6 ∂stdGaussian (MatE d)) =
      ∫ t, t^6 ∂gaussianReal 0 1 := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
  rw [he,integral_gaussian_pow_add_two 1 4,integral_gaussian_pow_add_two 1 2,
    integral_gaussian_pow_add_two 1 0]
  norm_num

theorem sixth_moment (d : ℕ) :
    (∫ g : MatE d, ‖g‖^6 ∂stdGaussian (MatE d)) ≤ 15*(d:ℝ)^6 := by
  have hi (i : Fin d × Fin d) := (coordinate_sixth i).2
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 6 (by norm_num)).integrable_norm_pow
    (p := 6) (by norm_num)
  apply (integral_mono h ((integrable_finsetSum univ (fun i _ => hi i)).const_mul ((d:ℝ)^4))
    sixth_scalar).trans
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [fun i => (coordinate_sixth i).1, sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem norm_add (X Y : Mat d) :
    ‖ofMat (X + Y)‖ ≤ ‖ofMat X‖ + ‖ofMat Y‖ := norm_add_le (ofMat X) (ofMat Y)

theorem norm_sub (X Y : Mat d) :
    ‖ofMat (X - Y)‖ ≤ ‖ofMat X‖ + ‖ofMat Y‖ := norm_sub_le (ofMat X) (ofMat Y)

theorem norm_scalar (s : ℝ) (X : Mat d) :
    ‖ofMat (s • X)‖ = |s| * ‖ofMat X‖ := norm_smul s (ofMat X)

private theorem poly_norm {s t x : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ s)
    (hx : 0 ≤ x) :
    (x + t * (x*x + s) + t * (x*x*x + 2*x))^2 ≤ 200*s^2*(s^2+x^6) := by
  have hs' : 0 ≤ s := by linarith
  have h1 : x ≤ 1+x^3 := by nlinarith [mul_nonneg hx (sq_nonneg (x-1))]
  have h2 : x*x ≤ 1+x^3 := by
    rcases le_total x 1 with h|h
    · nlinarith [pow_nonneg hx 3]
    · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  apply le_trans (b := (s*(5*s + 5*x^3))^2)
  · apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ s*x + s*(x*x+s)+s*(x*x*x+2*x) := by gcongr; nlinarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hs',mul_le_mul_of_nonneg_left h2 hs']
  · nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (s-x^3)),
      mul_nonneg (sq_nonneg s) (sq_nonneg (s+x^3))]

theorem corrected_norm {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) (g : MatE d) :
    ‖ofMat (correctedGOE q p g)‖^2 ≤ 200*(d:ℝ)*((d:ℝ)+‖g‖^6) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  let G := symPart (toMat g)
  let H := √(2 / (d:ℝ)) • G
  have hG : ‖ofMat G‖ ≤ ‖g‖ := symPart_norm _
  have hH : ‖ofMat H‖ ≤ ‖g‖ := by
    rw [show H = _ from rfl,norm_scalar,abs_of_nonneg (sqrt_nonneg _)]
    apply le_trans _ hG
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr ((div_le_one hd0).mpr hd'))
  have h2 : ‖ofMat (H*H)‖ ≤ ‖g‖*‖g‖ :=
    (product_norm H H).trans (by gcongr)
  have h3 : ‖ofMat (H*H*H)‖ ≤ ‖g‖*‖g‖*‖g‖ :=
    (product_norm _ H).trans (by gcongr)
  have hcoeff (a t : ℝ) (ha : |a| ≤ 1) (ht : 1 ≤ t) : |a*√((d:ℝ)/2)/t| ≤ √((d:ℝ)/2) := by
    rw [abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (show 0 < t by linarith)]
    exact (div_le_self (by positivity) ht).trans (mul_le_of_le_one_left (sqrt_nonneg _) ha)
  have h := poly_norm (Real.one_le_sqrt.mpr (by linarith : (1:ℝ) ≤ d))
    (sqrt_nonneg ((d:ℝ)/2)) (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg g)
  rw [Real.sq_sqrt hd0.le] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (center_norm _).trans
  unfold corrected
  apply (norm_add _ _).trans
  apply add_le_add
  · apply (norm_add _ _).trans
    refine add_le_add hG ?_
    rw [norm_scalar]
    refine mul_le_mul (hcoeff _ 3 hq (by norm_num)) ?_ (norm_nonneg _) (sqrt_nonneg _)
    exact (norm_sub _ _).trans (add_le_add h2 (identity_norm d).le)
  · rw [norm_scalar]
    refine mul_le_mul (hcoeff _ 4 hp (by norm_num)) ?_ (norm_nonneg _) (sqrt_nonneg _)
    apply (norm_sub _ _).trans
    apply add_le_add h3
    rw [norm_scalar,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)

theorem corrected_moment {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => ‖ofMat (correctedGOE q p g)‖^2) (stdGaussian (MatE d)) ∧
    (∫ g, ‖ofMat (correctedGOE q p g)‖^2 ∂stdGaussian (MatE d)) ≤ 3200*(d:ℝ)^7 := by
  have h : Integrable (fun g => ‖g‖^6) (stdGaussian (MatE d)) :=
    (IsGaussian.memLp_id (stdGaussian (MatE d)) 6 (by norm_num)).integrable_norm_pow
      (p := 6) (by norm_num)
  have hh := ((integrable_const (d:ℝ)).add h).const_mul (200*(d:ℝ))
  have hc : Continuous (ofMat (d:=d)) := by unfold ofMat; fun_prop
  have h1 : Integrable (fun g => ‖ofMat (correctedGOE q p g)‖^2) (stdGaussian (MatE d)) :=
    hh.mono' (((hc.measurable.comp (corrected_meas d q p)).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact corrected_norm hd hq hp g)
  refine ⟨h1,(integral_mono h1 hh (corrected_norm hd hq hp)).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h, integral_const,probReal_univ, one_smul]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h6 : (d:ℝ) ≤ (d:ℝ)^6 := le_self_pow₀ hd' (by decide)
  nlinarith [mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left (sixth_moment d) (Nat.cast_nonneg (α:=ℝ) d)]

open scoped Matrix.Norms.Frobenius in
theorem norm_total {ι : Type} [Fintype ι] (X : ι → Mat d) :
    ‖ofMat (∑ i, X i)‖ ≤ ∑ i, ‖ofMat (X i)‖ := by
  simp only [ofMat_norm]
  exact norm_sum_le _ _

theorem rank_norm (g : Fin d → ℝ) : ‖ofMat (vecMulVec g g)‖ = radiusSq g := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofMat]
  have hR : 0 ≤ radiusSq g := sum_nonneg fun _ _ => sq_nonneg _
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq hR)
  simp only [frobInner_eq_sum, vecMulVec_apply, radiusSq, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem block_norm (w : Fin m → ℝ) (b : ℝ) (v : Fin m → Fin d → ℝ) :
    ‖ofMat (blockMatrix w b v)‖ ≤ ∑ i, |w i / √2| * (radiusSq (v i) + ‖ofMat (b • (1 : Mat d))‖) := by
  apply (center_norm _).trans
  unfold sampleMatrix
  apply (norm_total (fun i => (w i / √2) • (vecMulVec (v i) (v i) - b • (1 : Mat d)))).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_scalar]
  exact mul_le_mul_of_nonneg_left ((norm_sub (vecMulVec (v i) (v i)) (b • (1 : Mat d))).trans
    (add_le_add (rank_norm (v i)).le le_rfl)) (abs_nonneg _)

private theorem rad_int (d : ℕ) : Integrable (@radiusSq d) (standardPointLaw d) := by
  unfold radiusSq standardPointLaw
  exact integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).integrable_comp_of_integrable
      (Graph.gaussian_pow_integrable 1 2)

private theorem block_majorant (w : Fin m → ℝ) (b : ℝ) (d : ℕ) :
    Integrable (fun v => ∑ i, |w i / √2| * (radiusSq (v i) + ‖ofMat (b • (1 : Mat d))‖))
      (pilotLawMeasure d m) := by
  have hR := rad_int d
  have he (i : Fin m) : Integrable (fun v : Fin m → Fin d → ℝ => radiusSq (v i))
      (pilotLawMeasure d m) := integrable_comp_eval (μ := fun _ : Fin m => standardPointLaw d) hR
  refine integrable_finsetSum univ ?_
  intro i _
  exact Integrable.const_mul (Integrable.add (he i) (integrable_const _)) _

theorem block_integrable (w : Fin m → ℝ) (b : ℝ) :
    Integrable (fun v => ‖ofMat (blockMatrix w b v)‖) (pilotLawMeasure d m) := by
  have hi := block_majorant w b d
  have hc : Continuous (ofMat (d:=d)) := by unfold ofMat; fun_prop
  refine hi.mono' ((hc.measurable.comp (sample_meas d w b)).norm.aestronglyMeasurable) ?_
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact block_norm w b v

end EllipsoidFitting.CriticalCLT.Spectral
