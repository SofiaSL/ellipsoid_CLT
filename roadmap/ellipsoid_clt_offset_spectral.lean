import roadmap.ellipsoid_clt_offset_frame

/-!
# Spectral separation of a large-eigenvalue frame

Record the eigenvectors above the cap and their eigenvalue multiples.
These two arrays determine both the discarded part and the orthogonal
projection. Their entries are bounded by one, and the number of columns
is controlled by the squared cap.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d : ℕ} {J : Finset (Fin d)}

abbrev Frame (J : Finset (Fin d)) := V (Bool × Fin d × J)

def frameMat (x : Frame J) (b : Bool) : Mat d :=
  Matrix.of fun i j => ∑ k : J, x (b,i,k) * x (true,j,k)

def valid (x : Frame J) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ (frameMat x true)ᵀ = frameMat x true ∧
    frameMat x true * frameMat x true = frameMat x true ∧
    (frameMat x false).IsHermitian ∧ ‖ofMat (frameMat x false)‖ ≤ 1 ∧
    frameMat x true * frameMat x false = frameMat x false

def SeparatedFrame (c : ℝ) (x : Frame J) (B : Mat d) : Prop :=
  valid x ∧ B.PosSemidef ∧ frameMat x true * B = 0 ∧ ‖B‖ ≤ c ∧
    ‖ofMat (frameMat x false)‖^2 + ‖ofMat B‖^2 = 1

/-! ## Spectral algebra -/

variable {R : Mat d}

private theorem spectral_mul (h : R.IsHermitian) (f g : Fin d → ℝ) :
    specMat h f * specMat h g = specMat h (fun i => f i * g i) := by
  unfold specMat
  calc
    _ = eigU h * diagonal f * ((eigU h)ᵀ * eigU h) * diagonal g * (eigU h)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [eigU_transpose_mul,Matrix.mul_one,Matrix.mul_assoc (eigU h),
      diagonal_mul_diagonal]

private theorem spectral_norm (h : R.IsHermitian) (f : Fin d → ℝ) :
    ‖specMat h f‖ = ‖f‖ := by
  have hu : (eigU h)ᵀ = ((star h.eigenvectorUnitary : Matrix.unitaryGroup (Fin d) ℝ) : Mat d) := by
    simp [eigU,star_eq_conjTranspose]
  rw [specMat,hu,CStarRing.norm_mul_coe_unitary,eigU,CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

private def saved (h : R.IsHermitian) (J : Finset (Fin d)) : Frame J :=
  toLp 2 fun p => eigU h p.2.1 p.2.2 * (if p.1 then 1 else h.eigenvalues p.2.2)

private theorem saved_eval (h : R.IsHermitian) (J : Finset (Fin d)) (b : Bool) :
    frameMat (saved h J) b =
      specMat h (fun i => if i ∈ J then (if b then 1 else h.eigenvalues i) else 0) := by
  ext i j
  rw [frameMat,Matrix.of_apply,specMat,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,mul_ite,mul_zero,ite_mul,zero_mul,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_subtype J (p := fun k => k ∈ J) (fun _ => Iff.rfl)]
  simp [saved]
  infer_instance

private theorem norm_spectral (h : R.IsHermitian) (f : Fin d → ℝ) :
    ‖ofMat (specMat h f)‖^2 = ∑ i, f i ^ 2 := by
  rw [norm_sq_ofMat,frobInner_specMat]
  simp only [sq]

private theorem eigensum (h : R.IsHermitian) (hr : ‖ofMat R‖ = 1) :
    ∑ i, h.eigenvalues i ^ 2 = 1 := by
  rw [← norm_spectral h,← eq_specMat_eigenvalues,hr,one_pow]

private theorem saved_bound (h : R.IsHermitian) (hr : ‖ofMat R‖ = 1) (J : Finset (Fin d)) :
    ∀ i, |saved h J i| ≤ 1 := by
  rintro ⟨b,i,k⟩
  have hu : |eigU h i k| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact entry_norm_bound_of_unitary h.eigenvectorUnitary.property _ _
  have hk : |h.eigenvalues k| ≤ 1 := by
    have ha : h.eigenvalues k ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun i => h.eigenvalues i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k.val)).trans_eq (eigensum h hr)
    nlinarith [sq_abs (h.eigenvalues k)]
  cases b <;> simp [saved,abs_mul,hu]
  exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans hu


private lemma small_tail (hR : R.PosSemidef) {c : ℝ} (hc : 0 < c)
    (b : Fin d → ℝ) (hb : ∀ i, b i = if c < hR.isHermitian.eigenvalues i then 0 else
        hR.isHermitian.eigenvalues i) :
    (specMat hR.isHermitian b).PosSemidef ∧ ‖specMat hR.isHermitian b‖ ≤ c := by
  have he (i) : 0 ≤ b i ∧ b i ≤ c := by
    rw [hb i]
    split_ifs with hi
    · exact ⟨le_rfl,hc.le⟩
    · exact ⟨hR.eigenvalues_nonneg i, le_of_not_gt hi⟩
  rw [spectral_norm]
  constructor
  · have h := (Matrix.posSemidef_diagonal_iff.mpr fun i => (he i).1).mul_mul_conjTranspose_same
      (eigU hR.isHermitian)
    simpa [specMat] using h
  · exact (pi_norm_le_iff_of_nonneg hc.le).mpr fun i => by
      rw [Real.norm_of_nonneg (he i).1]
      exact (he i).2

private lemma split_card (h : R.IsHermitian) (hr : ‖ofMat R‖ = 1) {c : ℝ} (hc : 0 < c)
    (hJ : ∀ i ∈ J, c < h.eigenvalues i) : (J.card:ℝ)*(c)^2 ≤ 1 := by
  rw [← eigensum h hr]
  have he := Finset.sum_le_sum (s := J) (f := fun _ => (c)^2)
    (g := fun i => h.eigenvalues i^2) fun i hi => pow_le_pow_left₀ hc.le (hJ i hi).le 2
  simp only [Finset.sum_const,nsmul_eq_mul] at he
  exact he.trans (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _))


private lemma split_matrix (h : R.IsHermitian) (hr : ‖ofMat R‖ = 1)
    (t b : Fin d → ℝ) (ht : ∀ i, t i + b i = h.eigenvalues i)
    (hb : ∀ i, t i*b i = 0) :
    R = specMat h t + specMat h b ∧
    ‖ofMat (specMat h t)‖^2 + ‖ofMat (specMat h b)‖^2 = 1 := by
  constructor
  · unfold specMat
    rw [← add_mul,← mul_add,Matrix.diagonal_add,show (fun i => t i + b i) = h.eigenvalues
      from funext ht]
    exact eq_specMat_eigenvalues h
  · rw [norm_spectral,norm_spectral,← Finset.sum_add_distrib,← eigensum h hr]
    exact Finset.sum_congr rfl fun i _ => by rw [← ht i]; nlinarith [hb i]

private lemma split_saved (h : R.IsHermitian) (hr : ‖ofMat R‖ = 1)
    (J : Finset (Fin d)) (b : Fin d → ℝ)
    (hb : ∀ i, b i = if i ∈ J then 0 else h.eigenvalues i) :
    let x := saved h J
    let B := specMat h b
    valid x ∧ frameMat x true * B = 0 ∧
    ‖ofMat (frameMat x false)‖^2 + ‖ofMat B‖^2 = 1 ∧ R = frameMat x false + B := by
  let t (i) := if i ∈ J then h.eigenvalues i else 0
  obtain ⟨hR,hn⟩ := split_matrix h hr t b (by intro i; rw [hb]; simp [t]; split <;> simp)
    (by intro i; rw [hb]; simp [t]; tauto)
  have he : ‖ofMat (specMat h t)‖ ≤ 1 := by nlinarith [sq_nonneg ‖ofMat (specMat h b)‖]
  dsimp only
  unfold valid
  rw [saved_eval,saved_eval]
  simp only [Bool.false_eq_true,↓reduceIte]
  refine ⟨⟨saved_bound h hr J,(specMat_isSymm h _).eq,?_,
    Matrix.isHermitian_iff_isSymm.mpr (specMat_isSymm h _),he,?_⟩,?_,hn,hR⟩
  · rw [spectral_mul]
    congr 1
    ext i
    split <;> simp
  · rw [spectral_mul]
    congr 1
    ext i
    split <;> simp
  · rw [spectral_mul,show (fun i => (if i ∈ J then (1:ℝ) else 0)*b i) = (fun _ => 0) by
      ext i; rw [hb i]; split <;> simp]
    simp [specMat]

/-- Separate a unit PSD matrix into an orthogonally supported pair. -/
theorem spectral_split (hR : R.PosSemidef) (hr : ‖ofMat R‖ = 1) {c : ℝ} (hc : 0 < c) :
    ∃ J : Finset (Fin d), (J.card:ℝ)*c^2 ≤ 1 ∧
      ∃ (x : Frame J) (B : Mat d), SeparatedFrame c x B ∧ R = frameMat x false + B := by
  unfold SeparatedFrame
  let h := hR.isHermitian
  let J := Finset.univ.filter fun i => c < h.eigenvalues i
  have hJ (i) : i ∈ J ↔ c < h.eigenvalues i := by simp [J]
  let b (i) := if i ∈ J then (0:ℝ) else h.eigenvalues i
  obtain ⟨hx,hP,hn,he⟩ := split_saved h hr J b (fun _ => rfl)
  obtain ⟨hB,hcB⟩ := small_tail hR hc b (fun i => by simp [b,hJ])
  exact ⟨J,split_card h hr hc (fun i => (hJ i).mp),saved h J,specMat h b,
    ⟨hx,hB,hP,hcB,hn⟩,he⟩

/-! ## Quantitative stability of the frame -/

private lemma frame_entry {x y : Frame J} (hx : valid x) (hy : valid y) (b : Bool)
    (i j : Fin d) :
    |frameMat x b i j - frameMat y b i j| ≤ d * (2 * ‖x-y‖) := by
  have hd (k) : |x k - y k| ≤ ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x-y) k
  rw [frameMat,frameMat,Matrix.of_apply,Matrix.of_apply,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : J, 2*‖x-y‖)
    (Finset.sum_le_sum fun k _ => ?_) ?_)
  · generalize (b,i,k) = p
    generalize (true,j,k) = q
    rw [show x p*x q - y p*y q = (x p-y p)*x q + y p*(x q-y q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hx.1 q)).trans (hd p))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy.1 p)).trans (hd q))
  · have hc : J.card ≤ d := by simpa using J.card_le_univ
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem frame_bound {x y : Frame J} (hx : valid x) (hy : valid y) (b : Bool) :
    ‖ofMat (frameMat x b) - ofMat (frameMat y b)‖ ≤ 2*(d:ℝ)^2*‖x-y‖ := by
  change ‖ofMat (frameMat x b - frameMat y b)‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_ofMat,frobInner_eq_sum]
  refine le_trans (b := ∑ _ : Fin d, ∑ _ : Fin d, ((d:ℝ)*(2*‖x-y‖))^2)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) ?_
  · rw [Matrix.sub_apply,← sq]
    exact sq_le_sq.mpr ((frame_entry hx hy b i j).trans (le_abs_self _))
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem frame_radius {x : Frame J} (hx : valid x) : ‖x‖ ≤ 2*(d:ℝ) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Bool × Fin d × J, (1:ℝ)^2) (Finset.sum_le_sum fun i _ =>
    sq_le_sq.mpr ((hx.1 i).trans (le_abs_self _))) ?_
  have hc : (J.card:ℝ) ≤ d := by exact_mod_cast (show J.card ≤ d by simpa using J.card_le_univ)
  simp
  nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (d:ℝ))]

open scoped Matrix.Norms.Frobenius in
private theorem frob_norm (A : Mat d) : ‖A‖ = ‖ofMat A‖ := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,← Real.sqrt_sq (norm_nonneg (ofMat A)),
    norm_sq_ofMat,frobInner_eq_sum]
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← sq]

open scoped Matrix.Norms.Frobenius in
theorem frob_product (A B : Mat d) : ‖ofMat (A*B)‖ ≤ ‖ofMat A‖*‖ofMat B‖ := by
  simpa only [frob_norm] using norm_mul_le A B

end EllipsoidFitting.CriticalCLT.Offset
