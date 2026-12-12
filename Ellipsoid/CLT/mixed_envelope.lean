import Ellipsoid.CLT.mixed_scalar
import Ellipsoid.CLT.row_inversion

/-!
# Coefficient bounds for the scalar mixed-trace test

The probe has bounded operator norm and the normalized endpoint has
Frobenius norm √d. These suffice for all trace words, including at uncapped
projections. The width window keeps the inverse probe radius below d.
-/

noncomputable section
open Real Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow PilotWidth RowVariation
open private PilotWidth.dim_bound from Ellipsoid.CLT.row_tail
open private PilotWidth.length_range PilotWidth.norm_eigenvalues from Ellipsoid.CLT.row_shift
open private PilotWidth.cutoff_size from Ellipsoid.CLT.row_typical
open private expansion from Ellipsoid.CLT.mixed_scalar

variable {d : ℕ} {K : SectionCone (MatE d)} {x : MatE d} {a : ℝ}

/-- Common hypotheses for capped and uncapped signed contour tests. -/
structure ContourData (K : SectionCone (MatE d)) (x : MatE d) : Prop where
  dim : (d:ℝ)*log d^126 ≤ K.dimension
  large : 64000 ≤ log d
  dpos : 4 ≤ d
  length : x ∈ lengthWindow K
  symmetric : (toMat (K.proj x)).IsSymm
  op : ‖traceMatrix (symPart (toMat x))‖ ≤ 2

theorem ContourData.ofSample (h : SampleData K x) : ContourData K x := by
  obtain ⟨_,hv⟩ := h.test
  exact ⟨h.dim,h.large,h.dpos,h.length,h.symmetric,hv.powers.1⟩

theorem ContourData.parameters (h : ContourData K x) :
    0 < K.dimension ∧ log d^2 ≤ d ∧ 0 < cutoffTime K ∧ 0 < ‖K.proj x‖ ∧
    3*log d/4 ≤ probeRadius K x*cutoffTime K ∧ probeRadius K x*cutoffTime K ≤ 2*log d := by
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hd' : 0 < (d:ℝ) := by linarith
  have hp : 0 < log d := by linarith only [h.large]
  have hδ := lt_of_lt_of_le (by positivity : 0 < (d:ℝ)*log d^126) h.dim
  obtain ⟨hn,hu,hl⟩ := PilotWidth.length_range K hd' hp hδ h.length
  obtain ⟨h2,ht,_⟩ := PilotWidth.cutoff_size (by linarith : 1 ≤ (d:ℝ))
    (by linarith only [h.large] : 4 ≤ log d) h.dim (PilotWidth.dim_bound K)
  refine ⟨hδ,h2,ht,hn,?_,hl⟩
  rw [probeRadius,div_mul_eq_mul_div,le_div_iff₀ hd']
  linarith only [hu]

theorem probeRadius_floor (h : ContourData K x) : 1 ≤ (d:ℝ)*probeRadius K x := by
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hl : 1 ≤ log d := by linarith only [h.large]
  have hu : 4 ≤ K.dimension :=
    hd.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hl)).trans h.dim)
  have hs : 2 ≤ √K.dimension :=
    Real.le_sqrt_of_sq_le (by linarith only [hu])
  have he : |‖K.proj x‖-√K.dimension| ≤ √K.dimension/4 := h.length
  rw [probeRadius,mul_div_cancel₀ _ (by linarith : (d:ℝ) ≠ 0)]
  linarith only [hs,(abs_le.mp he).1]

theorem probeRadius_inv_le (h : ContourData K x) : (probeRadius K x)⁻¹ ≤ (d:ℝ) := by
  have hn := h.parameters.2.2.2.1
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hp : 0 < probeRadius K x := by unfold probeRadius; positivity
  exact (inv_le_iff_one_le_mul₀ hp).mpr (probeRadius_floor h)

private lemma probeRadius_upper (h : ContourData K x) : probeRadius K x ≤ 2 := by
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hs : √K.dimension ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity,PilotWidth.dim_bound K⟩
  have he : |‖K.proj x‖-√K.dimension| ≤ √K.dimension/4 := h.length
  rw [probeRadius,div_le_iff₀ (by positivity)]
  linarith only [hd,hs,(abs_le.mp he).2]

private lemma trace_bounds (h : ContourData K x) :
    let X := traceMatrix (endpointMatrix K x)
    let G := traceMatrix (symPart (toMat x))
    (∀ i ≤ 10, ‖measured G X i‖ ≤ (d:ℝ)^2) ∧
    (∀ i ≤ 4, ‖ordinary G i‖ ≤ (d:ℝ)^2) := by
  intro X G
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.dpos
  have hD : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hX : ‖X‖ ≤ √d := by
    have hs : (endpointMatrix K x).IsHermitian :=
      (isHermitian_iff_isSymm.mpr h.symmetric).smul (IsSelfAdjoint.all _)
    change ‖(√d)⁻¹ • endpointMatrix K x‖ ≤ √d
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),
      ← sq,sq_sqrt (by positivity),← endpoint_norm K x h.parameters.2.2.2.1,
      PilotWidth.norm_eigenvalues hs,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_ofMat,
      frobInner_self_eq_sum_eigenvalues_sq hs,Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun j => hs.eigenvalues j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  have hG : ‖G‖ ≤ √d := h.op.trans (Real.le_sqrt_of_sq_le (by linarith only [hD]))
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpow {n : ℕ} (hn : n ≤ 4) : (√d)^n ≤ (d:ℝ)^2 := by
    refine (pow_le_pow_right₀ (one_le_sqrt.mpr (by linarith only [hD])) hn).trans_eq ?_
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity)]
  constructor
  · intro i hi
    rw [measured,Complex.norm_real,Real.norm_eq_abs]
    exact (trace_operator hd _).trans ((word_norm hd hG hX _).trans (hpow (shape_length hi)))
  intro i hi
  rw [ordinary,Complex.norm_real,Real.norm_eq_abs,div_eq_inv_mul]
  exact (trace_operator hd _).trans ((norm_pow_le G i).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hG i).trans (hpow hi)))

/-! ## Polynomial arithmetic

Count one power of the dimension per addition and add exponents at
products. This avoids expanding a large numerical bound for every term.
-/

private def Growth (D : ℝ) (z : ℂ) (n : ℕ) : Prop := 2 ≤ D ∧ ‖z‖ ≤ D^n

namespace Growth
variable {D : ℝ} {z w : ℂ} {m n : ℕ}

private lemma weaken (hz : Growth D z m) (k : ℕ) (hk : m ≤ k := by decide) :
    Growth D z k :=
  ⟨hz.1,hz.2.trans (pow_le_pow_right₀ (by linarith only [hz.1]) hk)⟩

private lemma neg (hz : Growth D z m) : Growth D (-z) m :=
  ⟨hz.1,by rw [norm_neg]; exact hz.2⟩

private lemma mul (hz : Growth D z m) (hw : Growth D w n) : Growth D (z*w) (m+n) := by
  refine ⟨hz.1,?_⟩
  rw [norm_mul,pow_add]
  exact mul_le_mul hz.2 hw.2 (norm_nonneg _) ((norm_nonneg _).trans hz.2)

private lemma sq (hz : Growth D z m) : Growth D (z^2) (m+m) := by
  rw [pow_two]
  exact hz.mul hz

private lemma add (hz : Growth D z m) (hw : Growth D w n) :
    Growth D (z+w) (max m n + 1) := by
  have h₁ := (hz.weaken _ (le_max_left m n)).2
  have h₂ := (hw.weaken _ (le_max_right m n)).2
  refine ⟨hz.1,(norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)⟩
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right hz.1 ((norm_nonneg _).trans h₁)

private lemma sub (hz : Growth D z m) (hw : Growth D w n) :
    Growth D (z-w) (max m n + 1) := by
  rw [sub_eq_add_neg]
  exact hz.add hw.neg

private lemma div (hz : Growth D z m) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    Growth D (z/c) m := by
  refine ⟨hz.1,?_⟩
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hc).trans hz.2

end Growth

private lemma expansion_bound {D : ℝ} (hd : 15 ≤ D) {h e c m b f r t n u v : ℂ}
    (hh : Growth D h 10) (he : Growth D e 10) (hc : Growth D c 10)
    (hm : Growth D m 10) (hb : Growth D b 10) (hf : Growth D f 10)
    (hr : Growth D r 10) (ht : Growth D t 10) (hn : Growth D n 10)
    (hu : Growth D u 10) (hv : Growth D v 10) :
    ((expansion h e c m b f r t n u v).map (fun z => ‖z.1‖)).sum ≤ D^100 := by
  have h2 : Growth D 2 1 := ⟨hh.1,by norm_num; linarith⟩
  refine (List.sum_le_length_nsmul _ (D^99) ?_).trans ?_
  swap
  · rw [List.length_map,nsmul_eq_mul,pow_succ' D 99]
    exact mul_le_mul_of_nonneg_right (by norm_num [expansion]; exact hd)
      (by have := hh.1; positivity)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  simp only [expansion,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hh.sq.weaken 99).2
  · exact (((h2.mul hh).mul he).weaken 99).2
  · exact (he.sq.weaken 99).2
  · exact ((hr.add ((h2.mul hh).mul hc)).weaken 99).2
  · exact (((ht.add ((h2.mul he).mul hc)).sub ((h2.mul hh).mul hm)).weaken 99).2
  · exact (((hn.add ((h2.mul hh).mul hb)).sub ((h2.mul he).mul hm)).weaken 99).2
  · exact (((hu.add ((h2.mul hh).mul hf)).add ((h2.mul he).mul hb)).weaken 99).2
  · exact ((hv.add ((h2.mul he).mul hf)).weaken 99).2
  · exact (hc.sq.weaken 99).2
  · exact (((h2.neg.mul hc).mul hm).weaken 99).2
  · exact ((hm.sq.add ((h2.mul hc).mul hb)).weaken 99).2
  · exact ((((h2.mul hc).mul hf).sub ((h2.mul hm).mul hb)).weaken 99).2
  · exact ((hb.sq.sub ((h2.mul hm).mul hf)).weaken 99).2
  · exact (((h2.mul hb).mul hf).weaken 99).2
  · exact (hf.sq.weaken 99).2

private lemma Growth.quot {D : ℝ} {z w : ℂ} {m n : ℕ}
    (hz : Growth D z m) (hw : Growth D w⁻¹ n) : Growth D (z/w) (m+n) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw

private theorem coefficient_sum {D : ℝ} {a p : ℂ} {M P : ℕ → ℂ} (hd : 15 ≤ D)
    (ha : ‖a‖ ≤ D) (hp : ‖p‖ ≤ D) (hi : ‖p⁻¹‖ ≤ D)
    (hm : ∀ i ≤ 10, ‖M i‖ ≤ D^2) (hr : ∀ i ≤ 4, ‖P i‖ ≤ D^2) :
    ((scalarTerms a p M P).map (fun z => ‖z.1‖)).sum ≤ D^100 := by
  have atom {z : ℂ} (h : ‖z‖ ≤ D) : Growth D z 1 := ⟨by linarith,by rwa [pow_one]⟩
  have A := atom ha
  have B := atom hp
  have I := atom hi
  have I₂ : Growth D (p^2)⁻¹ 2 := by rw [← inv_pow]; exact I.sq
  have H := atom (show ‖(2:ℂ)‖ ≤ D by norm_num; linarith)
  have U := atom (show ‖(1:ℂ)‖ ≤ D by norm_num; linarith)
  have two : 1 ≤ ‖(2:ℂ)‖ := by norm_num
  have three : 1 ≤ ‖(3:ℂ)‖ := by norm_num
  have four : 1 ≤ ‖(4:ℂ)‖ := by norm_num
  have X (i : ℕ) (hi : i ≤ 10) : Growth D (M i) 2 := ⟨A.1,hm i hi⟩
  have Y (i : ℕ) (hi : i ≤ 4) : Growth D (P i) 2 := ⟨A.1,hr i hi⟩
  have x := X 0 (by decide)
  have y := Y 1 (by decide)
  have h₂ := ((X 2 (by decide)).sub (x.div two)).quot I
  have h₃ := ((X 3 (by decide)).sub B).quot I
  have n := (((H.mul (X 9 (by decide))).add (X 10 (by decide))).sub U).sub (x.sq.div two)
  have v := ((((Y 4 (by decide)).div two).sub (Y 2 (by decide))).add (U.div four)).sub
    (y.sq.div two)
  unfold scalarTerms traceN traceH2 traceH3
  exact expansion_bound hd
    ((((A.mul B).mul x).div two).weaken 10)
    (((A.neg.mul y).div two).weaken 10)
    (((B.mul (X 5 (by decide))).div three).weaken 10)
    ((X 7 (by decide)).weaken 10)
    (h₂.weaken 10)
    ((((y.div two).sub ((Y 3 (by decide)).div three)).quot I₂).weaken 10)
    (((B.sq.mul (X 6 (by decide))).div two).weaken 10)
    (((H.neg.mul B).mul (X 8 (by decide))).weaken 10)
    (n.weaken 10)
    (((H.neg.mul h₃).add ((x.mul y).quot I)).weaken 10)
    ((v.quot I₂).weaken 10)

theorem scalarTerms_degree (a p : ℂ) (M P : ℕ → ℂ) :
    ∀ t ∈ scalarTerms a p M P, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6 := by
  simp only [scalarTerms,expansion,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

/-- A uniform envelope for the polynomial before dividing by the squared
probe radius. Paper: Which traces can matter near the end, equation (9). -/
theorem scalarTerms_bound (h : ContourData K x) (ha : |a|+4 ≤ log d) :
    let p := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    let L := scalarTerms a p (measured (traceMatrix G) (traceMatrix X)) (ordinary (traceMatrix G))
    (L.map (fun t => ‖t.1‖)).sum ≤ (d:ℝ)^100 ∧ ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6 := by
  intro p X G L
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hd' := Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))
  have hp : 0 ≤ probeRadius K x := by unfold probeRadius; positivity
  obtain ⟨hM,hP⟩ := trace_bounds h
  refine ⟨coefficient_sum (by linarith only [hd',h.large]) ?_ ?_ ?_ hM hP,scalarTerms_degree _ _ _ _⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [ha,hd']
  · rw [Complex.norm_real,Real.norm_of_nonneg hp]
    exact (probeRadius_upper h).trans (by linarith)
  rw [← Complex.ofReal_inv,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp)]
  exact probeRadius_inv_le h

end EllipsoidFitting.CriticalCLT.GOE.Mixed
