import roadmap.ellipsoid_clt_empirical_rates
import roadmap.ellipsoid_clt_offset_comparison

/-!
# Gaussian orthogonal ensemble edge comparison

Adding one common scalar Gaussian makes the quadratic process on the
unit sphere comparable to a linear Gaussian process by Slepian's
inequality, the single-row case of Gordon's comparison.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix WithLp
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {σ u : ℝ}

abbrev Augmented (d : ℕ) := (Fin d × Fin d) ⊕ Unit
def readMatrix (x : Augmented d → ℝ) : MatE d := toLp 2 fun p => x (.inl p)
def extra (x : Augmented d → ℝ) : ℝ := x (.inr ())
def ray (σ : ℝ) (g : MatE d) (v : Fin d → ℝ) := σ * (v ⬝ᵥ (toMat g *ᵥ v))

private theorem finite_threshold (hσ : σ^2 = 1) {n : ℕ} [Nonempty (Fin n)] (v : Fin n → Fin d → ℝ)
    (hv : ∀ j, ∑ i, v j i ^ 2 = 1) (u : ℝ) :
    stdGaussianOn (Augmented d)
      {x | ∃ j, u ≤ ray σ (readMatrix x) (v j) - extra x} ≤
      stdGaussianPi d {g | ∃ j, u ≤ √2 * (v j ⬝ᵥ g)} := by
  classical
  let A : Matrix (Unit × Fin n) (Fin d) ℝ := Matrix.of fun q i => √2 * v q.2 i
  let B : Matrix (Unit × Fin n) (Augmented d) ℝ :=
    Matrix.of fun q => Sum.elim (fun p => σ * v q.2 p.1 * v q.2 p.2) (fun _ => -1)
  have ha (j k) : (A*Aᵀ) ((),j) ((),k) = 2*(v j ⬝ᵥ v k) := by
    rw [Matrix.mul_apply,dotProduct,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [A,of_apply,transpose_apply]
    rw [mul_mul_mul_comm,← sq,sq_sqrt (by norm_num)]
  have hb (j k) : (B*Bᵀ) ((),j) ((),k) = (v j ⬝ᵥ v k)^2 + 1 := by
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,dotProduct,sq,sum_mul_sum]
    simp only [B,transpose_apply,of_apply,Sum.elim_inl,Sum.elim_inr,univ_unique,
      sum_singleton,neg_mul_neg,one_mul]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    linear_combination v j i * v k i * v j l * v k l * hσ
  have hax (x) (j) : (A *ᵥ x) ((),j) = √2*(v j ⬝ᵥ x) := by
    simp only [A,mulVec,dotProduct,of_apply,Finset.mul_sum,mul_assoc]
  have hbx (x) (j) : (B *ᵥ x) ((),j) = ray σ (readMatrix x) (v j) - extra x := by
    rw [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [B,of_apply,Sum.elim_inl,Sum.elim_inr,univ_unique,sum_singleton,neg_one_mul,ray,
      toMat,readMatrix,extra,mulVec,dotProduct,WithLp.ofLp_toLp,Finset.mul_sum,sub_eq_add_neg]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  let e := Fintype.equivFin (Augmented d)
  have h := gordon_comparison A (reindexMat e B)
    (by
      rw [mul_transpose_reindex]
      rintro ⟨⟨⟩,j⟩
      rw [ha,hb,show v j ⬝ᵥ v j = 1 by simpa only [dotProduct,← sq] using hv j]
      norm_num)
    (by
      rw [mul_transpose_reindex]
      rintro ⟨⟩ j k
      rw [ha,hb]
      nlinarith only [sq_nonneg (v j ⬝ᵥ v k - 1)])
    (fun i i' _ _ h => False.elim (h (Subsingleton.elim _ _))) (fun _ => u)
  rw [measure_reindex e]
  simpa only [← mulVec_reindex,(show ∀ p : Unit → Prop, (∀ i, p i) ↔ p () from fun _ => ⟨fun h => h (),fun h _ => h⟩),hax,hbx,Set.mem_ofPred_eq] using h

private theorem threshold (hd : 0 < d) (hσ : σ^2 = 1) (u : ℝ) :
    stdGaussianOn (Augmented d)
      {x | ∃ v : Fin d → ℝ, (∑ i, v i^2) = 1 ∧ u < ray σ (readMatrix x) v - extra x} ≤
      stdGaussianPi d {g | u ≤ √2 * √(chiSq d g)} := by
  let S := {v : Fin d → ℝ | (∑ i, v i^2) = 1}
  have : Nonempty S := ⟨⟨Pi.single ⟨0,hd⟩ 1, by simp [S,Pi.single_apply]⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq S
  let E (m : ℕ) := {x : Augmented d → ℝ | ∃ j : Fin (m+1),
    u ≤ ray σ (readMatrix x) (v j.val) - extra x}
  have hm : Monotone E := by
    rintro m k h x ⟨j,hj⟩
    exact ⟨⟨j.val,by omega⟩,hj⟩
  refine le_trans (measure_mono ?_) (hm.measure_iUnion.le.trans (iSup_le ?_))
  · rintro x ⟨y,hy,h⟩
    have ho : IsOpen {w : S | u < ray σ (readMatrix x) w - extra x} :=
      isOpen_lt continuous_const ((show Continuous (fun w : Fin d → ℝ => ray σ (readMatrix x) w - extra x) by
        unfold ray mulVec dotProduct; fun_prop).comp continuous_subtype_val)
    obtain ⟨j,hj⟩ := hv.exists_mem_open ho ⟨⟨y,hy⟩,h⟩
    exact Set.mem_iUnion.mpr ⟨j,⟨j,by omega⟩,le_of_lt hj⟩
  · intro m
    refine (finite_threshold hσ (fun j : Fin (m+1) => (v j.val).val)
      (fun j => (v j.val).property) u).trans (measure_mono ?_)
    rintro g ⟨j,hj⟩
    exact hj.trans (mul_le_mul_of_nonneg_left
      ((Real.sum_mul_le_sqrt_mul_sqrt univ (v j.val).val g).trans_eq (by
        rw [(show ∑ i, (v j.val).val i ^2 = 1 from (v j.val).property),sqrt_one,one_mul]; rfl))
      (by positivity))

private theorem extra_tail {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussianOn (Augmented d)).real {x | 2*t ≤ extra x} ≤ exp (-t) := by
  have hp : MeasurePreserving extra (stdGaussianOn (Augmented d)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Augmented d => gaussianReal 0 1) (.inr ())
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (hp.measure_preimage_le {x | 2*t ≤ x})).trans ?_
  refine (measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (2*t)
    (by linarith only [ht] : 0 ≤ 2*t) (integrable_exp_mul_gaussianReal (2*t))).trans ?_
  rw [mgf_gaussianReal (μ := 0) (v := 1) (X := id) HasLaw.id,← Real.exp_add]
  simp only [zero_mul,NNReal.coe_one,one_mul]
  exact exp_le_exp.mpr (by nlinarith only [ht])

private theorem sphere_tail (d : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussianPi d).real {g | √2 * (√d + 2*t) ≤ √2 * √(chiSq d g)} ≤ exp (-t) := by
  have ht' : 0 ≤ t := by linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (chiSq_upper_tail d ht')
  intro g hg
  have hh : √d + 2*t ≤ √(chiSq d g) := le_of_mul_le_mul_left hg (by positivity : 0 < √(2:ℝ))
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_sqrt (by unfold chiSq; positivity)] at hu
  change (d:ℝ) + 2*√(d*t) + 2*t ≤ chiSq d g
  rw [sqrt_mul (by positivity)]
  have hx : √t ≤ t := sqrt_le_iff.mpr ⟨ht',le_self_pow₀ ht (by decide)⟩
  nlinarith only [hu,sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_left hx (sqrt_nonneg d),
    ht,mul_nonneg (sqrt_nonneg d) ht']

private def rayEvent (d : ℕ) (σ t : ℝ) :=
  {g : MatE d | ∃ v : Fin d → ℝ, (∑ i, v i^2) = 1 ∧ √2 * (√d + 2*t) + 2*t < ray σ g v}

private theorem ray_tail (hd : 0 < d) (hσ : σ^2 = 1) {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussian (MatE d)).real (rayEvent d σ t) ≤ 2*exp (-t) := by
  have hm : MeasurableSet (rayEvent d σ t) := by
    unfold rayEvent
    simp only [Set.ofPred_exists]
    apply IsOpen.measurableSet
    refine isOpen_iUnion fun v => ?_
    rw [Set.ofPred_and]
    by_cases hh : (∑ i, v i^2) = 1
    · simp only [hh,Set.ofPred_true,Set.univ_inter]
      exact isOpen_lt continuous_const (by unfold ray toMat mulVec dotProduct; fun_prop)
    · simp [hh]
  have hp : MeasurePreserving readMatrix (stdGaussianOn (Augmented d)) (stdGaussian (MatE d)) :=
    (show MeasurePreserving (toLp 2) (stdGaussianOn (Fin d × Fin d))
      (stdGaussian (MatE d)) from ⟨by fun_prop,map_pi_eq_stdGaussian⟩).comp
      measurePreserving_comp_inl
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  have hu := (ENNReal.toReal_mono (measure_ne_top _ _)
    (threshold hd hσ (√2 * (√d + 2*t)))).trans (sphere_tail _ ht)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    ((add_le_add hu (extra_tail ht)).trans_eq (by ring)))
  rintro x ⟨v,hv,hx⟩
  by_cases h : 2*t ≤ extra x
  · exact .inr h
  exact .inl ⟨v,hv,by linarith only [hx,h]⟩

private theorem ray_eigen (g : MatE d) (i : Fin d) (σ : ℝ) :
    ∃ v : Fin d → ℝ, (∑ j, v j^2) = 1 ∧
      σ*goeSpectrum g i = √2/√d * ray σ g v := by
  let h := symPart_isHermitian (toMat g)
  let v := ⇑(h.eigenvectorBasis i)
  obtain ⟨ha,hv⟩ := eigenvalue_eq_quad h i
  refine ⟨v,by simpa only [v,dotProduct,← sq] using hv,?_⟩
  have he : h.eigenvalues i = v ⬝ᵥ (toMat g *ᵥ v) := by
    refine ha.trans ?_
    change v ⬝ᵥ (symPart (toMat g) *ᵥ v) = _
    rw [symPart,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,dotProduct_add,
      mulVec_transpose,dotProduct_comm _ (_ ᵥ* _),← dotProduct_mulVec]
    change (1/2:ℝ) * (v ⬝ᵥ _ + v ⬝ᵥ _) = _
    ring
  change σ * (√2/√d*h.eigenvalues i) = _
  rw [he,ray]; ring

private theorem ray_cost {η t : ℝ} (h : Rates d η t) :
    (√2 / √d)*(√2 * (√d + 2*t) + 2*t) ≤ 2+η := by
  have hd := h.hd
  have ht := h.ht
  have he := h.pos
  have hu : 100*t/√d ≤ η := by
    have hh : 100*t/√d ≤ budget d η t := le_add_of_nonneg_left (by unfold error; positivity)
    refine (hh.trans h.budget_small).trans ?_
    have hp := pow_le_pow_of_le_one h.pos.le h.small (show (1:ℕ) ≤ 4 by decide)
    rw [pow_one] at hp
    linarith only [hp,he]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_add,← mul_assoc,
    ← sq,sq_sqrt (by norm_num)]
  have h2 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  linarith only [(div_le_iff₀ (by positivity)).mp hu,mul_le_mul_of_nonneg_right h2 ht,ht]

theorem edge_tail {η t : ℝ} (h : Rates d η t) :
    (stdGaussian (MatE d)).real {g | ∃ i, 2+η < |goeSpectrum g i|} ≤ 1/(d:ℝ)^14 := by
  have hd := h.hd
  have hh (σ : ℝ) (g : MatE d) (i : Fin d) (hi : 2+η < σ*goeSpectrum g i) :
      g ∈ rayEvent d σ t := by
    obtain ⟨v,hv,he⟩ := ray_eigen g i σ
    rw [he] at hi
    exact ⟨v,hv,lt_of_mul_lt_mul_left (lt_of_le_of_lt (ray_cost h) hi) (by positivity)⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (ray_tail hd (by norm_num : (1:ℝ)^2 = 1) h.tail)
      (ray_tail hd (by norm_num : (-1:ℝ)^2 = 1) h.tail)).trans (le_trans ?_ h.tiny)))
  · rintro g ⟨i,hi⟩
    rw [abs_eq_max_neg] at hi
    rcases lt_max_iff.mp hi with h'|h'
    · exact .inl (hh _ _ i (by simpa using h'))
    · exact .inr (hh _ _ i (by simpa using h'))
  · rw [← add_mul]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hx := one_le_pow₀ (n:=2) hd1
    have hy : 1 ≤ (2*(10*(d:ℝ))+1)^2 := one_le_pow₀ (by linarith only [hd1])
    linarith only [one_le_mul_of_one_le_of_one_le hy hx]
end EllipsoidFitting.CriticalCLT.Spectral.Green
