import tighter.gaussian_matrix_concentration

/-!
# The corrected FIT_G width bound (proved, except for the operator-norm tail)

For `d ≥ 90000`, `0 < f ≤ 1`, `s = f/16`:

`gaussWidth (boxSphere d f) ≥ (1/2 - s) d - 4 s √d - 2`

provided that the operator-norm event has `P(‖(X + Xᵀ)/2‖_op > 3√d) ≤ 1/(40 d²)`
(`fit_width_lower`). The other three parts of the good event are proved here from Gaussian
concentration: `|Tr S| ≤ d`, `‖S₊‖_F ≥ d/4` and `d/2 ≤ ‖S‖_F ≤ 4d/5`. Their means come from
the exact second moments (`E‖S₊‖_F² = μ_d`, `E‖S‖_F² = D_d`) and the variance bound `5/2`. The
proof takes the expectation of the pointwise bound `⟨Z, P_s⟩ ≥ ‖Z₊‖_F - s d - 4 s √d`
(`witness_mem_T`) on the good event. Off the good event it uses `sup ≥ -‖g‖`, and the error is
`2 E[‖g‖ 1_B] ≤ 2 (E‖g‖²/M + M P(B))` with `M = 4d²`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Real
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-! ## Suprema of unit linear functionals -/

/-- `supOnE T g = sup_{v ∈ T} ⟨g, v⟫`. -/
noncomputable def supOnE (T : Set (MatE d)) (g : MatE d) : ℝ := sSup ((fun v => ⟪g, v⟫) '' T)

section supOnE
variable {T : Set (MatE d)} (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hne : T.Nonempty)
include hT

theorem supOnE_bdd (g : MatE d) : BddAbove ((fun v => ⟪g, v⟫) '' T) :=
  ⟨‖g‖, by
    rintro _ ⟨v, hv, rfl⟩
    exact (real_inner_le_norm g v).trans (mul_le_of_le_one_right (norm_nonneg g) (hT v hv))⟩

theorem le_supOnE (g : MatE d) {v : MatE d} (hv : v ∈ T) : ⟪g, v⟫ ≤ supOnE T g :=
  le_csSup (supOnE_bdd hT g) ⟨v, hv, rfl⟩

include hne

theorem neg_norm_le_supOnE (g : MatE d) : -‖g‖ ≤ supOnE T g := by
  obtain ⟨v, hv⟩ := hne
  have h1 := le_supOnE hT g hv
  have h2 := abs_real_inner_le_norm g v
  have h3 : ‖g‖ * ‖v‖ ≤ ‖g‖ := mul_le_of_le_one_right (norm_nonneg g) (hT v hv)
  have := neg_abs_le ⟪g, v⟫
  linarith

theorem supOnE_lipschitz : LipschitzWith 1 (supOnE T) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  obtain ⟨v0, hv0⟩ := hne
  refine csSup_le ⟨_, v0, hv0, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have h1 := le_supOnE hT y hv
  have h2 : ⟪x - y, v⟫ ≤ ‖x - y‖ :=
    (real_inner_le_norm _ v).trans (mul_le_of_le_one_right (norm_nonneg _) (hT v hv))
  have : ⟪x, v⟫ = ⟪y, v⟫ + ⟪x - y, v⟫ := by rw [inner_sub_left]; ring
  show ⟪x, v⟫ ≤ _
  rw [this, dist_eq_norm]; linarith

end supOnE

theorem boxSphere_norm_le {f : ℝ} : ∀ v ∈ boxSphere d f, ‖v‖ ≤ 1 := fun _ hv => hv.2.le

/-! ## The functionals of the good event -/

/-- `‖S‖_F` for `S = (X + Xᵀ)/2`. -/
noncomputable def frobS (g : MatE d) : ℝ := ‖ofMat (symPart (toMat g))‖

/-- `Tr S / √d`. -/
noncomputable def traceS (g : MatE d) : ℝ := (toMat g).trace / Real.sqrt d

theorem ofMat_symPart_sub (g g' : MatE d) :
    ofMat (symPart (toMat (g - g'))) = ofMat (symPart (toMat g)) - ofMat (symPart (toMat g')) := by
  ext p; simp [ofMat, symPart, toMat]; ring

theorem frobS_le_norm (g : MatE d) : frobS g ≤ ‖g‖ := by
  have h1 : frobS g ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [frobS, norm_sq_ofMat, frob_symPart_eq]
    have hx : ‖g‖ ^ 2 = ∑ i, ∑ j, g (i, j) * g (i, j) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fintype.sum_prod_type]
      simp [sq]
    rw [hx]
    have hsw : ∑ i, ∑ j, g (j, i) * g (j, i) = ∑ i, ∑ j, g (i, j) * g (i, j) := Finset.sum_comm
    have : ∑ i, ∑ j, g (i, j) * g (j, i) ≤ ∑ i, ∑ j, g (i, j) * g (i, j) := by
      have h2 : ∑ i, ∑ j, 2 * (g (i, j) * g (j, i)) ≤
          ∑ i, ∑ j, (g (i, j) * g (i, j) + g (j, i) * g (j, i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          nlinarith [sq_nonneg (g (i, j) - g (j, i))]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsw] at h2
      linarith
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1

theorem frobS_lipschitz : LipschitzWith 1 (frobS (d := d)) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  have h := frobS_le_norm (x - y)
  rw [frobS, ofMat_symPart_sub] at h
  have := norm_sub_norm_le (ofMat (symPart (toMat x))) (ofMat (symPart (toMat y)))
  rw [dist_eq_norm]; unfold frobS; linarith

theorem frobS_nonneg (g : MatE d) : 0 ≤ frobS g := norm_nonneg _

theorem frobS_sq (g : MatE d) : frobS g ^ 2 = frobInner (symPart (toMat g)) (symPart (toMat g)) :=
  norm_sq_ofMat _

theorem traceS_eq (g : MatE d) :
    traceS g = ⟪(1 / Real.sqrt d) • ofMat (1 : Mat d), g⟫ := by
  rw [real_inner_smul_left, real_inner_comm, inner_ofMat, traceS]
  simp only [frobInner, Matrix.mul_one, trace_transpose]
  ring

theorem norm_ofMat_one : ‖ofMat (1 : Mat d)‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofMat]
  congr 1
  rw [frobInner, transpose_one, Matrix.mul_one, trace_one, Fintype.card_fin]

theorem traceS_lipschitz (hd : 0 < d) : LipschitzWith 1 (traceS (d := d)) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  have hr := Real.sqrt_pos.mpr (show (0 : ℝ) < d by exact_mod_cast hd)
  rw [traceS_eq, traceS_eq, dist_eq_norm]
  have hu : ‖(1 / Real.sqrt d) • ofMat (1 : Mat d)‖ = 1 := by
    rw [norm_smul, norm_ofMat_one, Real.norm_of_nonneg (by positivity)]; field_simp
  have := real_inner_le_norm ((1 / Real.sqrt d) • ofMat (1 : Mat d)) (x - y)
  rw [hu, one_mul, inner_sub_right] at this
  linarith

theorem integral_traceS : ∫ g, traceS g ∂(stdGaussian (MatE d)) = 0 := by
  simp_rw [traceS_eq, real_inner_smul_left]
  rw [integral_const_mul]
  have h0 : ∫ x : MatE d, ⟪ofMat (1 : Mat d), x⟫ ∂(stdGaussian (MatE d)) = 0 := by
    simpa using integral_strongDual_stdGaussian (E := MatE d) (innerSL ℝ (ofMat (1 : Mat d)))
  rw [h0, mul_zero]

theorem trace_symPart (A : Mat d) : (symPart A).trace = A.trace := by
  simp only [symPart, trace_smul, trace_add, trace_transpose, smul_eq_mul]; ring

/-- `coneSup g = ‖S₊‖_F` with Mathlib's spectral data of `S`. -/
theorem coneSup_eq_posPart (g : MatE d) :
    coneSup g = Real.sqrt (frobInner (posPart (symPart_isHermitian (toMat g)))
      (posPart (symPart_isHermitian (toMat g)))) := by
  set S := symPart (toMat g)
  have hS := symPart_isHermitian (toMat g)
  set lam := hS.eigenvalues
  set φ : Fin d → ℝ := fun i => max (lam i) 0
  set ψ : Fin d → ℝ := fun i => max (-lam i) 0
  have hφψ : ∀ i, φ i * ψ i = 0 := by
    intro i; rcases le_total (lam i) 0 with h | h
    · simp [φ, max_eq_right h]
    · simp [ψ, max_eq_right (neg_nonpos.mpr h)]
  have hdiff : (fun i => φ i - ψ i) = lam := by
    funext i; rcases le_total (lam i) 0 with h | h
    · simp [φ, ψ, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [φ, ψ, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hSeq : S = specMat hS φ - specMat hS ψ := by
    rw [← specMat_sub, hdiff]; exact eq_specMat_eigenvalues hS
  have h1 : coneSup g = Real.sqrt (∑ i, φ i ^ 2) :=
    coneSup_eq_of_spec g hS φ ψ (fun i => le_max_right _ _) (fun i => le_max_right _ _) hφψ
      fun v hv => by
        conv_lhs => rw [← ofMat_toMat v]
        have hSeq' : symPart (toMat g) = specMat hS φ - specMat hS ψ := hSeq
        have h3 : frobInner (symPart (toMat g)) (toMat v) =
            frobInner (specMat hS φ - specMat hS ψ) (toMat v) :=
          congrArg (fun X => frobInner X (toMat v)) hSeq'
        rw [inner_ofMat, ← frobInner_symPart _ hv, h3, frobInner_sub_left]
  rw [h1, posPart, frobInner_specMat]
  simp only [sq]; rfl

/-! ## Moments -/

theorem integrable_norm_sq_matE : Integrable (fun g : MatE d => ‖g‖ ^ 2) (stdGaussian (MatE d)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow (by norm_num)

theorem integral_norm_sq_matE :
    ∫ g : MatE d, ‖g‖ ^ 2 ∂(stdGaussian (MatE d)) = (d : ℝ) ^ 2 := by
  have e : ∀ g : MatE d, ‖g‖ ^ 2 = ∑ p, g p * g p := by
    intro g; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [sq]
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_coord_mul p p]
  simp [integral_coord_mul, Fintype.card_prod, sq]

theorem mean_coneSup_ge (hd : 10 ≤ d) :
    (d : ℝ) / 2 - 1 / 2 ≤ ∫ g, coneSup g ∂(stdGaussian (MatE d)) := by
  have h := sq_mean_ge_matE (coneSup_lipschitz (d := d))
  rw [integral_coneSup_sq] at h
  have hm0 : 0 ≤ ∫ g, coneSup g ∂(stdGaussian (MatE d)) :=
    integral_nonneg coneSup_nonneg
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  unfold muD at h
  nlinarith [sq_nonneg (∫ g, coneSup g ∂(stdGaussian (MatE d)) - ((d : ℝ) / 2 - 1 / 2))]

theorem integral_frobS_sq :
    ∫ g, frobS g ^ 2 ∂(stdGaussian (MatE d)) = (d * (d + 1) / 2 : ℝ) := by
  simp_rw [frobS_sq]; exact integral_frob_symPart

theorem mean_frobS_bounds (hd : 10 ≤ d) :
    7 / 10 * (d : ℝ) ≤ ∫ g, frobS g ∂(stdGaussian (MatE d)) ∧
      ∫ g, frobS g ∂(stdGaussian (MatE d)) ≤ 3 / 4 * d := by
  set m := ∫ g, frobS g ∂(stdGaussian (MatE d))
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have h := sq_mean_ge_matE (frobS_lipschitz (d := d))
  rw [integral_frobS_sq] at h
  have hm0 : 0 ≤ m := integral_nonneg frobS_nonneg
  constructor
  · nlinarith [sq_nonneg (m - 7 / 10 * d)]
  · set c : ℝ := 3 / 4 * d
    have hc : 0 < c := by positivity
    have hpt : ∀ g : MatE d, frobS g ≤ (frobS g ^ 2 + c ^ 2) / (2 * c) := by
      intro g; rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (frobS g - c)]
    have hi2 : Integrable (fun g : MatE d => frobS g ^ 2) (stdGaussian (MatE d)) :=
      integrable_sq_of_lipschitz frobS_lipschitz
    calc m ≤ ∫ g, (frobS g ^ 2 + c ^ 2) / (2 * c) ∂(stdGaussian (MatE d)) :=
          integral_mono (integrable_of_lipschitz frobS_lipschitz)
            ((hi2.add (integrable_const _)).div_const _) hpt
      _ = ((d * (d + 1) / 2 : ℝ) + c ^ 2) / (2 * c) := by
          rw [integral_div, integral_add hi2 (integrable_const _), integral_frobS_sq,
            integral_const]
          simp
      _ ≤ c := by
          rw [div_le_iff₀ (by positivity)]
          simp only [c]; nlinarith

/-! ## Tails -/

theorem two_exp_neg_le {x D : ℝ} (hD : 0 < D) (h : 80 * D ≤ exp x) :
    2 * exp (-x) ≤ 1 / (40 * D) := by
  rw [exp_neg, le_div_iff₀ (by positivity)]
  have hx : 0 < exp x := exp_pos x
  calc 2 * (exp x)⁻¹ * (40 * D) = 80 * D / exp x := by field_simp; norm_num
    _ ≤ 1 := by rw [div_le_one hx]; exact h

theorem exp_ge_of_quadratic {x D : ℝ} (hx : 0 ≤ x) (h : 80 * D ≤ x ^ 2 / 2) : 80 * D ≤ exp x := by
  have := quadratic_le_exp_of_nonneg hx; nlinarith

theorem exp_ge_of_cubic {x D : ℝ} (hx : 0 ≤ x) (h : 80 * D ≤ x ^ 3 / 6) : 80 * D ≤ exp x := by
  have := pow_div_factorial_le_exp x hx 3
  norm_num [Nat.factorial] at this
  linarith

theorem pi_sq_lt_ten : π ^ 2 < 10 := by
  have := pi_lt_d2; nlinarith [pi_pos]

theorem prob_le_of_concentration {f : MatE d → ℝ} (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t)
    {D : ℝ} (hD : 0 < D) (h : 80 * D ≤ exp (2 * t ^ 2 / (π ^ 2 * 1 ^ 2))) :
    stdGaussian (MatE d) {x | t ≤ |f x - ∫ y, f y ∂(stdGaussian (MatE d))|} ≤
      ENNReal.ofReal (1 / (40 * D)) :=
  (concentration_matE hf ht).trans (ENNReal.ofReal_le_ofReal (two_exp_neg_le hD h))

/-! ## The good event -/

/-- The operator-norm condition `|xᵀ S x| ≤ r xᵀx`. -/
def OpBound (S : Mat d) (r : ℝ) : Prop := ∀ x : Fin d → ℝ, |x ⬝ᵥ (S *ᵥ x)| ≤ r * (x ⬝ᵥ x)

theorem isClosed_opBound (r : ℝ) :
    IsClosed {g : MatE d | OpBound (symPart (toMat g)) r} := by
  simp only [OpBound, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  simp only [quadForm_eq_sum, symPart, toMat, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, of_apply, smul_eq_mul]
  fun_prop

/-- The bad event `B`. -/
noncomputable def badSet (d : ℕ) : Set (MatE d) :=
  {g | ¬ OpBound (symPart (toMat g)) (3 * Real.sqrt d)} ∪
    {g | Real.sqrt d ≤ |traceS g - ∫ y, traceS y ∂(stdGaussian (MatE d))|} ∪
    {g | (d : ℝ) / 5 ≤ |coneSup g - ∫ y, coneSup y ∂(stdGaussian (MatE d))|} ∪
    {g | (d : ℝ) / 20 ≤ |frobS g - ∫ y, frobS y ∂(stdGaussian (MatE d))|}

theorem measurableSet_badSet (hd : 0 < d) : MeasurableSet (badSet d) := by
  have hc : ∀ {f : MatE d → ℝ}, Continuous f → ∀ t : ℝ,
      MeasurableSet {g : MatE d | t ≤ |f g - ∫ y, f y ∂(stdGaussian (MatE d))|} := fun hf t =>
    measurableSet_le (f := fun _ : MatE d => t) measurable_const
      ((hf.sub continuous_const).abs.measurable)
  refine (((isClosed_opBound _).measurableSet.compl.union ?_).union ?_).union ?_
  · exact hc (traceS_lipschitz hd).continuous _
  · exact hc continuous_coneSup _
  · exact hc frobS_lipschitz.continuous _

/-- **The good event implies `GoodZ`.** -/
theorem goodZ_of_not_bad (hd : 10 ≤ d) {g : MatE d} (hg : g ∉ badSet d) :
    GoodZ (symPart_isHermitian (toMat g)) := by
  have hd0 : 0 < d := by omega
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [badSet, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hg
  obtain ⟨⟨⟨hop, htr⟩, hcone⟩, hF⟩ := hg
  set hS := symPart_isHermitian (toMat g)
  have hr := Real.sqrt_pos.mpr (show (0 : ℝ) < d by exact_mod_cast hd0)
  have hrr : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := eigenvalue_eq_quad hS i
    have := hop ⇑(hS.eigenvectorBasis i)
    rw [e2, mul_one, ← e1] at this
    exact this
  · rw [integral_traceS, sub_zero] at htr
    rw [trace_symPart]
    have : |(toMat g).trace| = |traceS g| * Real.sqrt d := by
      rw [traceS, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
    rw [this]
    nlinarith [abs_nonneg (traceS g)]
  · rw [← coneSup_eq_posPart]
    have hm := mean_coneSup_ge hd
    have := (abs_lt.mp hcone).1
    nlinarith
  · have hm := (mean_frobS_bounds hd).1
    have := (abs_lt.mp hF).1
    rw [← frobS_sq, Real.sqrt_sq (frobS_nonneg g)]
    nlinarith
  · have hm := (mean_frobS_bounds hd).2
    have := (abs_lt.mp hF).2
    rw [← frobS_sq, Real.sqrt_sq (frobS_nonneg g)]
    nlinarith

/-- **`P(B) ≤ 1/(8 d²)`** given the operator-norm tail `≤ 1/(40 d²)`, for `d ≥ 90000`. -/
theorem prob_badSet_le (hd : 90000 ≤ d)
    (hop : stdGaussian (MatE d) {g | ¬ OpBound (symPart (toMat g)) (3 * Real.sqrt d)} ≤
      ENNReal.ofReal (1 / (40 * (d : ℝ) ^ 2))) :
    stdGaussian (MatE d) (badSet d) ≤ ENNReal.ofReal (1 / (8 * (d : ℝ) ^ 2)) := by
  have hd0 : 0 < d := by omega
  have hd' : (90000 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hπ := pi_sq_lt_ten
  have hπ0 : 0 < π ^ 2 := by positivity
  -- trace tail: `x = 2d/π² ≥ d/5`
  have htr := prob_le_of_concentration (traceS_lipschitz hd0) (Real.sqrt_nonneg d) hD (by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), one_pow, mul_one]
    have hx : (d : ℝ) / 5 ≤ 2 * d / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hπ0]; nlinarith
    refine le_trans ?_ (exp_le_exp.mpr hx)
    refine exp_ge_of_cubic (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (d : ℝ))])
  -- cone tail: `x = 2 (d/5)²/π² ≥ d²/125`
  have hcone := prob_le_of_concentration (coneSup_lipschitz (d := d))
    (by positivity : (0 : ℝ) ≤ d / 5) hD (by
    rw [one_pow, mul_one]
    have hx : (d : ℝ) ^ 2 / 125 ≤ 2 * (d / 5) ^ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hπ0]; nlinarith
    refine le_trans ?_ (exp_le_exp.mpr hx)
    refine exp_ge_of_quadratic (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (d : ℝ)),
      mul_le_mul_of_nonneg_left hd' (pow_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) 3)])
  -- Frobenius tail: `x = 2 (d/20)²/π² ≥ d²/2000`
  have hfro := prob_le_of_concentration (frobS_lipschitz (d := d))
    (by positivity : (0 : ℝ) ≤ d / 20) hD (by
    rw [one_pow, mul_one]
    have hx : (d : ℝ) ^ 2 / 2000 ≤ 2 * (d / 20) ^ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hπ0]; nlinarith
    refine le_trans ?_ (exp_le_exp.mpr hx)
    refine exp_ge_of_quadratic (by positivity) ?_
    have h4 : (90000 : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd' 2) (sq_nonneg _)
    nlinarith)
  unfold badSet
  refine le_trans (measure_union_le _ _) ?_
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (add_le_add hop htr) hcone) hfro) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 1 / (40 * (d : ℝ) ^ 2) + 1 / (40 * (d : ℝ) ^ 2) + 1 / (40 * (d : ℝ) ^ 2) +
    1 / (40 * (d : ℝ) ^ 2) = 1 / (10 * (d : ℝ) ^ 2) by field_simp; ring]
  apply one_div_le_one_div_of_le (by positivity); nlinarith

/-! ## The width bound -/

/-- **Corrected FIT_G width bound** (`s = f/16`). The only remaining input is the operator-norm
tail `P(‖S‖_op > 3√d) ≤ 1/(40 d²)`. -/
theorem fit_width_lower (hd : 90000 ≤ d) {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1)
    (hop : stdGaussian (MatE d) {g | ¬ OpBound (symPart (toMat g)) (3 * Real.sqrt d)} ≤
      ENNReal.ofReal (1 / (40 * (d : ℝ) ^ 2))) :
    (1 / 2 - f / 16) * d - 4 * (f / 16) * Real.sqrt d - 2 ≤ gaussWidth (boxSphere d f) := by
  have hd0 : 0 < d := by omega
  have hd' : (90000 : ℝ) ≤ d := by exact_mod_cast hd
  set μ := stdGaussian (MatE d)
  set s := f / 16
  set c0 := s * d + 4 * s * Real.sqrt d
  have hc0 : 0 ≤ c0 := by positivity
  set B := badSet d
  have hB := measurableSet_badSet hd0
  set M : ℝ := 4 * (d : ℝ) ^ 2
  have hM : 0 < M := by positivity
  have hT := boxSphere_norm_le (d := d) (f := f)
  have hne := boxSphere_nonempty hd0 hf0
  have hr300 : 300 ≤ Real.sqrt d := by
    rw [show (300 : ℝ) = Real.sqrt 90000 by
      rw [show (90000 : ℝ) = 300 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd'
  -- the lower function
  set L : MatE d → ℝ := fun g => coneSup g - c0 - 2 * (‖g‖ ^ 2 / M + M * B.indicator 1 g)
  have hpt : ∀ g, L g ≤ supOnE (boxSphere d f) g := by
    intro g
    have hind0 : 0 ≤ B.indicator (1 : MatE d → ℝ) g := Set.indicator_nonneg (fun _ _ => zero_le_one) g
    have hq : 0 ≤ ‖g‖ ^ 2 / M := by positivity
    show coneSup g - c0 - 2 * (‖g‖ ^ 2 / M + M * B.indicator 1 g) ≤ _
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem hg, Pi.one_apply]
      have h1 := neg_norm_le_supOnE hT hne g
      have h2 := coneSup_le_norm g
      have h3 : ‖g‖ ≤ ‖g‖ ^ 2 / M + M := by
        rw [div_add' _ _ _ hM.ne', le_div_iff₀ hM]; nlinarith [sq_nonneg (‖g‖ - M), norm_nonneg g]
      linarith
    · have hgood := goodZ_of_not_bad (by omega) hg
      set hS := symPart_isHermitian (toMat g)
      obtain ⟨hmem, hval⟩ := witness_mem_T hS (s := s) (by positivity) (by
        simp only [s]; linarith) hr300 hgood
      have hmemB : ofMat (witnessP hS s) ∈ boxSphere d f :=
        ofMat_targetT_subset hd0 hf0 ⟨witnessP hS s, hmem, rfl⟩
      have h1 := le_supOnE hT g hmemB
      have hsym : (witnessP hS s).IsSymm := by
        obtain ⟨-, ⟨m, -, hLB, -⟩, -⟩ := hmem; exact hLB.1
      rw [inner_ofMat, ← frobInner_symPart _ hsym] at h1
      rw [← coneSup_eq_posPart] at hval
      have hc0' : c0 = s * d + 4 * s * Real.sqrt d := rfl
      have hz : ‖g‖ ^ 2 / M + M * B.indicator (1 : MatE d → ℝ) g = ‖g‖ ^ 2 / M := by
        rw [Set.indicator_of_notMem hg]; ring
      rw [hz]
      linarith
  -- integrability
  have hi1 : Integrable (fun g => coneSup g) μ := integrable_of_lipschitz coneSup_lipschitz
  have hi3 : Integrable (fun g => B.indicator (1 : MatE d → ℝ) g) μ :=
    (integrable_indicator_iff hB).mpr (integrable_const _)
  have hi2 : Integrable (fun g : MatE d => ‖g‖ ^ 2 / M + M * B.indicator 1 g) μ :=
    (integrable_norm_sq_matE.div_const M).add (hi3.const_mul M)
  have hLi : Integrable L μ := (hi1.sub (integrable_const c0)).sub (hi2.const_mul 2)
  have hWi : Integrable (supOnE (boxSphere d f)) μ :=
    integrable_of_lipschitz (supOnE_lipschitz hT hne)
  have hmono := integral_mono hLi hWi hpt
  -- compute `∫ L`
  have hPB := prob_badSet_le hd hop
  have hPBr : μ.real B ≤ 1 / (8 * (d : ℝ) ^ 2) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hPB
  have hIL : ∫ g, L g ∂μ = ∫ g, coneSup g ∂μ - c0 - 2 * ((d : ℝ) ^ 2 / M + M * μ.real B) := by
    show ∫ g, (coneSup g - c0 - 2 * (‖g‖ ^ 2 / M + M * B.indicator 1 g)) ∂μ = _
    have hA : Integrable (fun g => coneSup g - c0) μ := hi1.sub (integrable_const c0)
    have hC : Integrable (fun g : MatE d => 2 * (‖g‖ ^ 2 / M + M * B.indicator 1 g)) μ :=
      hi2.const_mul 2
    have hD : Integrable (fun g : MatE d => M * B.indicator 1 g) μ := hi3.const_mul M
    rw [integral_sub hA hC, integral_sub hi1 (integrable_const _), integral_const_mul,
      integral_add (integrable_norm_sq_matE.div_const M) hD,
      integral_div, integral_norm_sq_matE, integral_const_mul, integral_indicator_one hB,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hmean : (d : ℝ) / 2 - 1 / 2 ≤ ∫ g, coneSup g ∂μ := mean_coneSup_ge (d := d) (by omega)
  have hW : gaussWidth (boxSphere d f) = ∫ g, supOnE (boxSphere d f) g ∂μ := rfl
  rw [hW]
  have hMd : (d : ℝ) ^ 2 / M = 1 / 4 := by simp only [M]; field_simp
  have hMB : M * μ.real B ≤ 1 / 2 := by
    calc M * μ.real B ≤ M * (1 / (8 * (d : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hPBr hM.le
      _ = 1 / 2 := by simp only [M]; field_simp; ring
  rw [hIL, hMd] at hmono
  have hc0' : c0 = s * d + 4 * s * Real.sqrt d := rfl
  rw [hc0'] at hmono
  have e : (1 / 2 - s) * (d : ℝ) - 4 * s * Real.sqrt d - 2 =
      (d / 2 - 1 / 2) - (s * d + 4 * s * Real.sqrt d) - 2 * (1 / 4 + 1 / 2) := by ring
  rw [e]
  nlinarith

end EllipsoidFitting.TighterWindow
