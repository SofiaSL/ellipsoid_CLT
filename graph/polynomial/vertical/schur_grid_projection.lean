import graph.polynomial.vertical.diagonal
import graph.middle.tail_envelope
import graph.gaussian.centered_quadratic_moment
import random_matrix.trace_method
import Mathlib.MeasureTheory.Integral.Pi
import graph.polynomial.vertical.haar
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import graph.projected.identity

/-!
# Schur grid projection

This module collects the following parts, each in its own section:

- `schur_grid`: Finite quadratic tests for a rotated diagonal projection
- `wishart_laplace`: Gaussian quadratic exponential moments for a random coordinate subspace
- `haar_tail`: A two-sided exponential test for each rotated coordinate subspace
- `haar_net`: One rotation controls every coordinate subset and every physical grid probe
- `schur_grid_projection`: A rotated diagonal basis tested against the genuine sample projection
-/

/-! ## `schur_grid` -/

section

/-! # Finite quadratic tests for a rotated diagonal projection -/
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.SchurRotation
open CompressedLiftGram.PolynomialDiagonal

abbrev Grid (d : ℕ) := Fin d → Fin (16*d+1)

noncomputable def gridPoint {d : ℕ} (g : Grid d) (i : Fin d) : ℝ := (g i:ℝ)/(8*d)-1

noncomputable def gridProbe {d : ℕ} (g : Grid d) : Fin d → ℝ :=
  if euclidean (gridPoint g)≤2 then (1/2:ℝ) • gridPoint g else 0

theorem gridProbe_le_one {d : ℕ} (g : Grid d) : euclidean (gridProbe g)≤1 := by
  unfold gridProbe
  split_ifs with h
  · rw [euclidean_smul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)];linarith only [h]
  · simp [euclidean]

private theorem grid_approx {d : ℕ} (hd : 0< d) (x : Fin d → ℝ) (hx : euclidean x=1) :
    ∃g : Grid d,euclidean (x-gridPoint g)≤1/8 ∧ euclidean (gridPoint g)≤2 := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hi (i : Fin d) : -1≤ x i ∧ x i≤1 := abs_le.mp ((abs_coord_le_euclidean x i).trans_eq hx)
  let t (i : Fin d) := 8*(d:ℝ)*(x i+1)
  have ht i : 0≤ t i := mul_nonneg (by positivity) (by linarith only [(hi i).1])
  have hu i : t i≤(16*d:ℕ) := by
    push_cast
    dsimp only [t]
    nlinarith only [mul_le_mul_of_nonneg_left (hi i).2 hd'.le]
  let g : Grid d := fun i => ⟨⌊t i⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (hu i))⟩
  have hc (i : Fin d) : |x i-gridPoint g i|≤1/(8*d) := by
    have hh := Nat.floor_le (ht i)
    have hh' := Nat.lt_floor_add_one (t i)
    change |x i-((⌊t i⌋₊:ℝ)/(8*d)-1)|≤_
    rw [abs_le]
    dsimp only [t] at hh hh'
    constructor <;> apply (le_of_sub_nonneg ?_) <;> field_simp <;> linarith
  have hn : euclidean (x-gridPoint g)≤1/8 := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by norm_num : (0:ℝ)≤1/8)).mp
    rw [euclidean_sq]
    change (∑i, (x i-gridPoint g i)*(x i-gridPoint g i))≤_
    apply (Finset.sum_le_sum fun i _ => (show (x i-gridPoint g i)*(x i-gridPoint g i)≤(1/(8*d:ℝ))^2 by
      simpa only [sq_abs,←sq] using pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hd'.le]
  refine ⟨g,hn,?_⟩
  have he : x-(x-gridPoint g)=gridPoint g := by abel
  have hz := euclidean_sub x (x-gridPoint g)
  rw [he,hx] at hz
  linarith only [hz,hn]

private theorem abs_bilinear {d : ℕ} (M : Mat d) (x y : Fin d → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)|≤ euclidean x*(‖M‖*euclidean y) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (euclidean_mulVec M y) (euclidean_nonneg x))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidean_nonneg _) (euclidean_nonneg _))).mp
  simp only [sq_abs,mul_pow,euclidean_sq,dotProduct,←sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem qf_of_unit {d : ℕ} (M : Mat d) (hM : M.IsSymm) (r : ℝ)
    (hu : ∀x : Fin d → ℝ,euclidean x=1 → |x ⬝ᵥ (M *ᵥ x)|≤ r) : QFBound M r := by
  refine ⟨hM,fun x => ?_⟩
  by_cases hz : euclidean x=0
  · have hx : x=0 := by
      funext i
      have hi := (abs_coord_le_euclidean x i).trans_eq hz
      exact abs_nonpos_iff.mp hi
    simp [hx]
  let a := (euclidean x)⁻¹
  have ha : 0< a := inv_pos.mpr (lt_of_le_of_ne (euclidean_nonneg _) (Ne.symm hz))
  have hn : euclidean (a • x)=1 := by rw [euclidean_smul,abs_of_pos ha];exact inv_mul_cancel₀ hz
  have hh := hu _ hn
  simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos ha] at hh
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg (euclidean x))
  dsimp only [a] at he
  rw [←euclidean_sq]
  field_simp [hz] at he
  rw [mul_div_cancel_left₀ _ hz] at he
  linarith only [he]

/-- A net of rank-one probes controls a symmetric operator in every direction. -/
theorem qfBound_of_grid {d : ℕ} (hd : 0< d) (M : Mat d) (hM : M.IsSymm) {r : ℝ} (hr : 0≤ r)
    (ht : ∀g : Grid d, |gridProbe g ⬝ᵥ (M *ᵥ gridProbe g)|≤ r) : QFBound M (8*r) := by
  have hb : QFBound M (4*r+‖M‖/2) := by
    apply qf_of_unit M hM
    intro x hx
    obtain ⟨g,hg,hn⟩ := grid_approx hd x hx
    let y := gridPoint g
    have hp := ht g
    simp only [gridProbe,ite_eq_left hn,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hp
    have hy : |y ⬝ᵥ (M *ᵥ y)|≤4*r := by dsimp only [y];linarith only [hp]
    have h1 : |(x-y) ⬝ᵥ (M *ᵥ x)|≤‖M‖/8 := by
      apply (abs_bilinear M _ _).trans
      rw [hx,mul_one]; linarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg M)]
    have h2 : |y ⬝ᵥ (M *ᵥ (x-y))|≤‖M‖/4 := by
      apply (abs_bilinear M _ _).trans
      exact (mul_le_mul hn (mul_le_mul_of_nonneg_left hg (norm_nonneg M))
        (mul_nonneg (norm_nonneg _) (euclidean_nonneg _)) (by norm_num)).trans_eq (by ring)
    have he : x ⬝ᵥ (M *ᵥ x)=(x-y) ⬝ᵥ (M *ᵥ x)+y ⬝ᵥ (M *ᵥ (x-y))+y ⬝ᵥ (M *ᵥ y) := by
      rw [sub_dotProduct,Matrix.mulVec_sub,dotProduct_sub];ring
    rw [he]
    have htri (a b c : ℝ) : |a+b+c|≤|a|+|b|+|c| := (abs_add_le _ _).trans (add_le_add (abs_add_le a b) (le_refl |c|))
    apply (htri _ _ _).trans
    linarith only [h1,h2,hy,norm_nonneg M]
  have hOp := MiddleTailSourceVariance.norm_le_of_qfBound hb (by positivity)
  exact hb.mono (by linarith only [hOp])

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `wishart_laplace` -/

section

/-! # Gaussian quadratic exponential moments for a random coordinate subspace -/

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation

private theorem scalar_laplace_eq (l : ℝ) (hl : |l|≤1) :
    (∫x : ℝ,Real.exp (l/8*x^2) ∂gaussianReal 0 1)=(Real.sqrt (1-l/4))⁻¹ := by
  have h := (abs_le.mp hl).2
  have hb : 0<1/2-l/8 := by linarith
  have ha : 0<1-l/4 := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (l/8*x^2)=
      (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(1/2-l/8)*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian]
  have heq : Real.pi/(1/2-l/8)=(2*Real.pi)/(1-l/4) := by
    apply (div_eq_div_iff hb.ne' ha.ne').mpr;ring
  rw [heq,Real.sqrt_div (by positivity),←mul_div_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',one_div]

private theorem scalar_laplace (l : ℝ) (hl : |l|≤1) :
    (∫x : ℝ,Real.exp (l/8*x^2) ∂gaussianReal 0 1)≤ Real.exp (l/8+l^2/8) := by
  have hh := abs_le.mp hl
  have ha : 0<1-l/4 := by linarith only [hh.2]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hlog
  rw [scalar_laplace_eq l hl,←Real.log_le_log_iff (inv_pos.mpr (Real.sqrt_pos.mpr ha)) (Real.exp_pos _),
    Real.log_inv,Real.log_sqrt ha.le,Real.log_exp]
  have hdiv : (1-l/4)⁻¹-1≤ l/4+l^2/4 := by
    rw [←one_div,sub_le_iff_le_add,div_le_iff₀ ha]
    nlinarith only [sq_nonneg l,mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hh.2)]
  linarith only [hlog,hdiv]

private theorem diagonal_laplace {d : ℕ} (h : Fin d → ℝ) (hh : ∀i,|h i|≤1) :
    (∫x : Fin d → ℝ,Real.exp (∑i,h i/8*x i^2) ∂Measure.pi (fun _ : Fin d=>gaussianReal 0 1)) ≤
      Real.exp ((∑i,h i)/8+(∑i,h i^2)/8) := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x:ℝ) => Real.exp (h i/8*x^2)),Finset.sum_div,Finset.sum_div,←Finset.sum_add_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le
  · exact fun i _ => scalar_laplace _ (hh i)

/-- A single signed Gaussian quadratic retains the squared Frobenius norm in its exponential moment. -/
theorem single_quadratic_laplace_energy {d : ℕ} (hd : 0< d) (F : Mat d) (hs : F.IsSymm)
    (hF : frobInner F F≤1) :
    let f := fun x : Fin d → ℝ => Real.exp ((d:ℝ)/8*(x ⬝ᵥ (F *ᵥ x)))
    Integrable f (gaussianPoint d) ∧ (∫x,f x ∂gaussianPoint d) ≤ Real.exp ((F.trace+frobInner F F)/8) := by
  intro f
  let h := isHermitian_iff_isSymm.mpr hs
  let l := h.eigenvalues
  let U : Rotation d := h.eigenvectorUnitary
  have het : (∑i,l i)=F.trace := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.trace_eq_sum_eigenvalues.symm
  have he2 : (∑i,l i^2)=frobInner F F := by
    rw [←trace_pow_eq_sum_eigenvalues h 2,pow_two,frobInner,hs.eq]
  have hl (i : Fin d) : |l i|≤1 := by
    have hh := (Finset.single_le_sum (f:=fun i=>l i^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (he2.le.trans hF)
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using hh)
  have heF : F=conjugate U (diagonal l) := by
    simpa only [Unitary.conjStarAlgAut_apply,conjugate,U,l,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.comp_id,Function.id_comp,id_eq] using h.spectral_theorem
  have he : (∫x,f x ∂gaussianPoint d)=
      ∫x : Fin d → ℝ,Real.exp (∑i,l i/8*x i^2) ∂Measure.pi (fun _ : Fin d=>gaussianReal 0 1) := by
    have hf : Measurable f := by dsimp only [f,Matrix.mulVec,dotProduct];fun_prop
    have hrot : (∫x,f x ∂gaussianPoint d)=∫x,f (rotatePoint U x) ∂gaussianPoint d := by
      conv_lhs => rw [←gaussianPoint_map_rotate U]
      rw [integral_map (measurable_rotatePoint U).aemeasurable hf.aestronglyMeasurable]
    rw [hrot]
    rw [gaussianPoint_eq_map_smul,integral_map (by fun_prop) (by dsimp only [f,rotatePoint,Matrix.mulVec,dotProduct,Function.comp_def];fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp ((d:ℝ)/8*(rotatePoint U _ ⬝ᵥ (F *ᵥ rotatePoint U _)))=_
    rw [heF,conjugate_mulVec_rotatePoint,rotatePoint_dotProduct]
    congr 1
    have hd' : (Real.sqrt (d:ℝ))≠0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    simp only [dotProduct,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hd']
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  have hp : 0<∫x,f x ∂gaussianPoint d := by
    rw [he]
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i (x:ℝ) => Real.exp (l i/8*x^2))]
    exact Finset.prod_pos fun i _ => by rw [scalar_laplace_eq (l i) (hl i)];exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [(abs_le.mp (hl i)).2]))
  refine ⟨of_not_not (fun hn => hp.ne' (integral_undef hn)),?_⟩
  rw [he]
  apply (diagonal_laplace l hl).trans
  apply Real.exp_le_exp.mpr
  linarith only [he2,het]

private theorem single_quadratic_laplace {d : ℕ} (hd : 0< d) (F : Mat d) (hs : F.IsSymm)
    (hF : frobInner F F≤1) :
    let f := fun x : Fin d → ℝ => Real.exp ((d:ℝ)/8*(x ⬝ᵥ (F *ᵥ x)))
    Integrable f (gaussianPoint d) ∧ (∫x,f x ∂gaussianPoint d) ≤ Real.exp ((F.trace+1)/8) := by
  obtain ⟨hi,he⟩ := single_quadratic_laplace_energy hd F hs hF
  exact ⟨hi,he.trans (Real.exp_le_exp.mpr (by linarith only [hF]))⟩

/-- The exponential test at scale d/8 for any fixed symmetric Frobenius-unit probe
of a rectangular Gaussian Wishart matrix, including its trace. -/
theorem wishart_laplace_le {d k : ℕ} (hd : 0< d) (F : Mat d) (hs : F.IsSymm) (hF : frobInner F F≤1) :
    (∫⁻x : Fin k → Fin d → ℝ,ENNReal.ofReal (Real.exp ((d:ℝ)/8*∑r,x r ⬝ᵥ (F *ᵥ x r))) ∂gaussianSample d k) ≤
      ENNReal.ofReal (Real.exp ((k:ℝ)*((F.trace+1)/8))) := by
  let f := fun x : Fin d → ℝ => Real.exp ((d:ℝ)/8*(x ⬝ᵥ (F *ᵥ x)))
  obtain ⟨hi,hb⟩ := single_quadratic_laplace hd F hs hF
  have hX (x : Fin k → Fin d → ℝ) : Real.exp ((d:ℝ)/8*∑r,x r ⬝ᵥ (F *ᵥ x r))=∏r,f (x r) := by
    rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [hX]
  have his : Integrable (fun x : Fin k → Fin d → ℝ => ∏r,f (x r)) (gaussianSample d k) :=
    Integrable.fintype_prod (fun _ => hi)
  rw [←ofReal_integral_eq_lintegral_ofReal his (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [show gaussianSample d k=Measure.pi (fun _ : Fin k => gaussianPoint d) from rfl,
    integral_fintype_prod_eq_prod (fun _ : Fin k => f),Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hb k

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `haar_tail` -/

section

/-! # A two-sided exponential test for each rotated coordinate subspace -/
open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation
variable {d : ℕ}

private theorem haar_subset_upper {R : ℝ} (hd : 0< d) (F : Mat d) (hs : F.IsSymm)
    (hb : frobInner F F≤1) (ht : F.trace≤64) (S : Finset (Fin d)) :
    haarRotation d {U | R< frobInner F (conjugate U (subsetProjection S))} ≤
      ENNReal.ofReal (Real.exp ((d:ℝ)*((65-R)/8))) := by
  let t := (d:ℝ)/8
  let f (U : Rotation d) := orbitTest F t U (subsetProjection S)
  let E (x : ℝ) := ENNReal.ofReal (Real.exp x)
  have ht0 : 0< t := by dsimp only [t];positivity
  have hE : Measurable E := ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  have hf : Measurable f := ((continuous_orbitTest F t).comp (continuous_id.prodMk continuous_const)).measurable
  have hi := (haar_wishart_laplace_le hd F t S).trans (wishart_laplace_le hd F hs hb)
  have hμ := meas_ge_le_lintegral_div (μ:=haarRotation d) (hE.comp hf).aemeasurable
    (show E (t*R)≠0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
  have hsub : {U | R< frobInner F (conjugate U (subsetProjection S))} ⊆ {U | E (t*R)≤ E (f U)} := by
    intro U h
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht0.le))
  apply ((measure_mono hsub).trans hμ).trans
  apply (ENNReal.div_le_div_right hi _).trans
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos _),←Real.exp_sub]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hk : (S.card:ℝ)≤ d := by exact_mod_cast (show S.card≤ d by simpa using Finset.card_le_univ S)
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_right ht 1) (Nat.cast_nonneg (α:=ℝ) S.card)
  dsimp only [t]
  linarith only [h1,hk]

theorem haar_subset_tail {R : ℝ} (hd : 0< d) (F : Mat d) (hs : F.IsSymm)
    (hb : frobInner F F≤1) (ht : |F.trace|≤64) (S : Finset (Fin d)) :
    haarRotation d {U | R < |frobInner F (conjugate U (subsetProjection S))| } ≤
      ENNReal.ofReal (2*Real.exp ((d:ℝ)*((65-R)/8))) := by
  let A (M : Mat d) := {U : Rotation d | R< frobInner M (conjugate U (subsetProjection S))}
  have hp := haar_subset_upper (R:=R) hd F hs hb (abs_le.mp ht).2 S
  have hm := haar_subset_upper (R:=R) hd (-F) hs.neg (by simpa [frobInner_eq_sum] using hb)
    (by rw [Matrix.trace_neg];linarith only [(abs_le.mp ht).1]) S
  have hsub : {U | R < |frobInner F (conjugate U (subsetProjection S))| } ⊆ A F ∪ A (-F) := by
    intro U h
    change R < |frobInner F (conjugate U (subsetProjection S))| at h
    rw [lt_abs] at h
    rcases h with h|h
    · exact Or.inl h
    · right
      change R< frobInner (-F) _
      simpa only [frobInner_eq_sum,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib] using h
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  exact (add_le_add hp hm).trans_eq (by rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,two_mul])

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `haar_net` -/

section

/-! # One rotation controls every coordinate subset and every physical grid probe -/
open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation
variable {d : ℕ}

noncomputable def haarGridRadius (d : ℕ) : ℝ := 73+8*Real.log (2*(16*(d:ℝ)+1))

theorem haar_grid_failure_le (hd : 0< d) (F : Grid d→ Mat d)
    (hs : ∀g,(F g).IsSymm) (hb : ∀g,frobInner (F g) (F g)≤1)
    (ht : ∀g,|(F g).trace|≤64) :
    haarRotation d {U | ¬∀ (g : Grid d) (S : Finset (Fin d)),
      |frobInner (F g) (conjugate U (subsetProjection S))|≤ haarGridRadius d} ≤
      ENNReal.ofReal (2*Real.exp (-(d:ℝ))) := by
  let I := Grid d × Finset (Fin d)
  let R := haarGridRadius d
  let q := 2*Real.exp ((d:ℝ)*((65-R)/8))
  let E (p : I) := {U : Rotation d | R < |frobInner (F p.1) (conjugate U (subsetProjection p.2))| }
  have hsub : {U | ¬∀(g : Grid d) (S : Finset (Fin d)), |frobInner (F g) (conjugate U (subsetProjection S))|≤ R} ⊆ ⋃p,E p := by
    intro U h
    by_contra! hh
    apply h
    intro g S
    exact le_of_not_gt (fun hgt=>hh (Set.mem_iUnion.mpr ⟨(g,S),hgt⟩))
  apply ((measure_mono hsub).trans (measure_iUnion_le (μ:=haarRotation d) E)).trans
  rw [tsum_fintype]
  have hcost (i : I) : haarRotation d (E i)≤ ENNReal.ofReal q := haar_subset_tail (R:=R) hd (F i.1) (hs i.1) (hb i.1) (ht i.1) i.2
  apply (Finset.sum_le_sum (fun p _=>hcost p)).trans_eq
  change (∑_p : I,ENNReal.ofReal q)=_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hcard : (Fintype.card I:ℝ)=(2*(16*(d:ℝ)+1))^d := by
    simp only [I,Grid,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,←mul_pow]
    ring
  let a : ℝ := 2*(16*(d:ℝ)+1)
  have ha : 0< a := by dsimp only [a];positivity
  have he : a^d=Real.exp ((d:ℝ)*Real.log a) := by rw [Real.exp_nat_mul,Real.exp_log ha]
  rw [hcard,show 2*(16*(d:ℝ)+1)=a from rfl,he]
  change Real.exp ((d:ℝ)*Real.log a)*(2*Real.exp ((d:ℝ)*((65-(73+8*Real.log a))/8)))=_
  rw [←mul_left_comm,←Real.exp_add]
  congr 2
  ring

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `schur_grid_projection` -/

section

/-! # A rotated diagonal basis tested against the genuine sample projection -/

open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation CompressedLiftGram.PolynomialDiagonal

variable {d m : ℕ}

private theorem perp_symmetric (v : Fin m → Fin d → ℝ) (M : Mat d) (hM : M.IsSymm) :
    (projPerp v M).IsSymm := by rw [projPerp_apply];exact hM.sub (projS_isSymm ..)

private theorem perp_comm (v : Fin m → Fin d → ℝ) (hv : IsUnit (gramMatrix v).det) (X Y : Mat d) :
    frobInner (projPerp v X) Y=frobInner X (projPerp v Y) := by
  rw [projPerp_apply,projPerp_apply,frobInner_sub_right,frobInner_comm (X-_),
    frobInner_sub_right,frobInner_comm Y X,frobInner_comm Y _,frobInner_projS_comm v hv]

theorem haarGridRadius_nonneg (d : ℕ) : 0≤ haarGridRadius d := by
  unfold haarGridRadius
  have h : 1≤2*(16*(d:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) d]
  linarith only [Real.log_nonneg h]

theorem rotated_subsets_failure_le (hd : 0< d) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (gramMatrix v).det) (hI : QFBound (projPerp v (1:Mat d)) 64) :
    haarRotation d {U | ¬∀S : Finset (Fin d),QFBound (projPerp v (conjugate U (subsetProjection S))) (8*haarGridRadius d)} ≤
      ENNReal.ofReal (2*Real.exp (-(d:ℝ))) := by
  let Y (g : Grid d) := vecMulVec (gridProbe g) (gridProbe g)
  let F (g : Grid d) := projPerp v (Y g)
  have hy (g : Grid d) : (gridProbe g ⬝ᵥ gridProbe g)≤1 := by
    rw [←euclidean_sq];simpa only [one_pow] using pow_le_pow_left₀ (euclidean_nonneg _) (gridProbe_le_one g) 2
  have hs (g : Grid d) : (F g).IsSymm :=
    perp_symmetric _ _ (Matrix.IsSymm.ext fun i j => mul_comm _ _)
  have he (g : Grid d) : frobInner (F g) (F g)≤1 := by
    have hh := frobInner_pythagoras v hG (Y g)
    rw [show frobInner (Y g) (Y g)=(gridProbe g ⬝ᵥ gridProbe g)^2 from frobInner_vecMulVec_self_same _] at hh
    have h2 := pow_le_pow_left₀ (show 0≤ gridProbe g ⬝ᵥ gridProbe g by rw [←euclidean_sq];positivity) (hy g) 2
    dsimp only [F]
    linarith only [hh,h2,frobInner_self_nonneg (projS v (Y g))]
  have ht (g : Grid d) : |(F g).trace|≤64 := by
    dsimp only [F]
    rw [←frobInner_one_right,perp_comm v hG,frobInner_comm,frobInner_vecMulVec_same_eq_quadratic]
    exact (hI.2 _).trans ((mul_le_mul_of_nonneg_left (hy g) (by norm_num : (0:ℝ)≤64)).trans_eq (mul_one _))
  apply le_trans (measure_mono ?_) (haar_grid_failure_le hd F hs he ht)
  intro U hb h
  apply hb
  intro S
  let M := conjugate U (subsetProjection S)
  have hM : M.IsSymm := by
    change (conjugate U _)ᵀ=_
    rw [conjugate_transpose,show (subsetProjection S)ᵀ=subsetProjection S from (isSymm_diagonal _).eq]
  apply qfBound_of_grid hd _ (perp_symmetric v M hM) (haarGridRadius_nonneg _)
  intro g
  have heq : frobInner (F g) M = gridProbe g ⬝ᵥ (projPerp v M *ᵥ gridProbe g) := by
    dsimp only [F,Y]
    rw [perp_comm v hG,frobInner_comm,frobInner_vecMulVec_same_eq_quadratic]
  exact heq ▸ h g S

/-- Testing diagonal coordinate subsets controls every diagonal input, including
vectors computed from the same sample. -/
theorem diagonal_of_subsets (v : Fin m → Fin d → ℝ) (hG : IsUnit (gramMatrix v).det)
    {R b : ℝ} (hb : 0≤ b) (h : ∀S : Finset (Fin d), QFBound (projPerp v (subsetProjection S)) R)
    (x : Fin d → ℝ) (hx : ∀i,|x i|≤ b) :
    QFBound (projPerp v (diagonal x)) (2*R*b) := by
  refine ⟨perp_symmetric v _ (isSymm_diagonal _),fun y => ?_⟩
  let F := projPerp v (vecMulVec y y)
  have hdiag (z : Fin d → ℝ) : y ⬝ᵥ (projPerp v (diagonal z) *ᵥ y)=∑i,F i i*z i := by
    rw [←frobInner_vecMulVec_same_eq_quadratic,perp_comm v hG,frobInner_comm]
    simp [F,frobInner_eq_sum,Matrix.diagonal_apply]
  have hsub (S : Finset (Fin d)) : |∑i∈S,F i i|≤ R*(y ⬝ᵥ y) := by
    have hh := (h S).2 y
    rw [subsetProjection,hdiag] at hh
    simpa [mul_ite,←Finset.sum_filter] using hh
  let P := Finset.univ.filter (fun i => 0≤ F i i)
  let N := Finset.univ.filter (fun i => ¬0≤ F i i)
  have habs : ∑i,|F i i|=(∑i∈P,F i i)-(∑i∈N,F i i) := by
    dsimp only [P,N]
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [abs_of_nonneg,abs_of_neg,lt_of_not_ge,h]
  have hcost : ∑i,|F i i|≤2*(R*(y ⬝ᵥ y)) := by
    rw [habs]
    linarith only [(abs_le.mp (hsub P)).2,(abs_le.mp (hsub N)).1]
  rw [hdiag]
  calc
    _ ≤ ∑i,|F i i*x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i,|F i i| *b := Finset.sum_le_sum fun i _ => by rw [abs_mul];gcongr;exact hx i
    _ = (∑i,|F i i|)*b := (Finset.sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcost hb).trans_eq (by ring)

end EllipsoidFitting.Graph.SchurRotation

end
