import roadmap.ellipsoid_clt_level_middle

/-!
# Fixed-level late correction

The possibly large time parameter in the linear term multiplies the
small trace of the probe. The residual comparison permits a coefficient
as large as log d, covering any prescribed constant level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral GOE GOE.Mixed PilotWidth.Late
open RowVariation (line line_norm_sq signedPolynomial tau CMat angularR)
open PilotWidth (offset band cutoffTime probeRadius)
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
variable {d m j : ℕ} {a L r : ℝ} {K : SectionCone (MatE d)} {g : MatE d}
  {M P : ℕ → ℂ} {s v : ℂ}

private def thirdAt (a : ℝ) (M P : ℕ → ℂ) (s v : ℂ) :=
  (a:ℂ)/2*s*M 0 + (a:ℂ)/2*v*P 1 + s^3*M 5/3 + s^2*v*M 7 +
    s*v^2*(M 2-M 0) + v^3*(P 3/3-P 1)

private lemma collect_level (a : ℝ) (M P : ℕ → ℂ) (w s t v : ℂ) (hw : w^2=2) (ht : t^2=2*v^2) :
    2*w*blend1 s v M P + w*blend3 s v M P/3 - t^2*blend1 s v M P/w +
    ((a:ℂ)-4)*w*blend1 s v M P/2 = w * thirdAt a M P s v := by
  rw [collect_third _ _ _ _ _ _ hw ht]
  unfold thirdAt PilotWidth.Late.third blend1
  ring

private lemma third_at_le (ha : |a| ≤ L) (h : Control M P r L) (hs : ‖s‖ ≤ 40*L) (hv : ‖v‖ ≤ 20*L/r) :
    ‖thirdAt a M P s v‖ ≤ 10^8*L^3*(L^23)⁻¹/r := by
  have hp := h.pos
  have hl : 0 < L := by linarith only [h.one]
  unfold thirdAt
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl)
    le_rfl) le_rfl) le_rfl).trans
  rw [norm_div]
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ L*(40*L)*20 + L*(20*L/r)*(r^2*(L^23)⁻¹) + (40*L)^3*20/3 +
        (40*L)^2*(20*L/r)*(L^23)⁻¹ + (40*L)*(20*L/r)^2*(10*r*(L^23)⁻¹) +
        (20*L/r)^3*(2*r^2*(L^23)⁻¹) := by
      have hu : ‖(a:ℂ)/2‖ ≤ L := by rw [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs];linarith
      have := h.m0;have := h.m5;have := h.m7;have := h.p1;have := h.second;have := h.p3
      gcongr
    _ ≤ _ := by
      field_simp
      have h1 : L^23*r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact h.small)
      have h2 : r^2 ≤ 1 := pow_le_one₀ hp.le h.le_one
      nlinarith only [h.one,h1,h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_le_mul_of_nonneg_left h2 hl.le,
        mul_le_mul_of_nonneg_left h1 hl.le,
        one_le_pow₀ h.one (n:=2),sq_nonneg (L-1)]

private lemma signed_level (ha : |a| ≤ L) {z y : ℂ} (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (hy : ‖y‖ ≤ L^2) :
    ‖signedPolynomial beta a z y‖ ≤ L^44 := by
  have h2 := Close.const (x:=2) hl (by norm_num)
  have h8 := Close.const (x:=8) hl (by norm_num)
  have hu := Close.same hl hz
  have ht := Close.same hl hy
  have h1 := (h2.mul hu.sq).mul (hu.sub (h2.mul ht)).sq
  have h2 := ((h8.mul (Close.const hl beta_norm).sq).mul hu.sq).mul ht.sq
  have h3 := (Close.same hl (levelCubic_bound ha hl hz hy)).sq.div 2 (by norm_num)
  have hh := (((h1.sub h2).add h3).weaken (j:=44) (by decide)).right
  simpa only [signedPolynomial,levelCubic] using hh

private lemma level_algebra (ha : |a| ≤ L) (h : Control M P r L) (hr : r ≤ (L^80)⁻¹) {z y : ℂ}
    (hz : ‖z‖ ≤ 2*L) (hy : ‖y‖ ≤ L^2) (T : ℝ) (ht : |T| ≤ L/r)
    {X Y : Mat d} (hM : M = measured X Y) (hP : P = ordinary X) {A : CMat d}
    (he : A = ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix Y +
      (-((√2:ℂ)/2*T)) • Complex.ofRealHom.mapMatrix X) :
    ‖angularR A T + (angularP a A T)^2/2 - signedPolynomial beta a z y‖ ≤ 1/(L^18*r^2) := by
  have hl : 20 ≤ L := by linarith only [h.large]
  have hp : 0 < L := by linarith
  have hr' := h.pos
  let s := (√2:ℂ)*z
  let v := -((√2:ℂ)/2*T)
  have hv : (T:ℂ)^2 = 2*v^2 := by
    unfold v;rw [neg_sq,mul_pow,div_pow,root_sq];ring
  have hs : ‖s‖ ≤ 40*L := by
    rw [show s = _ from rfl,norm_mul]
    linarith only [mul_le_mul root_norm hz (norm_nonneg _) (by norm_num)]
  have hu : ‖v‖ ≤ 20*L/r := by
    unfold v
    rw [norm_neg,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real T,Real.norm_eq_abs]
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith [GOE.Mixed.root_norm]) ht (abs_nonneg _) (by norm_num)
  have he₁ : tau A = blend1 s v M P := by rw [he,hM,hP,← blend1_eq,pow_one]
  have he₂ : tau (A^2) = blend2 s v M P := by rw [he,hM,hP,← blend2_eq]
  have he₃ : tau (A^3) = blend3 s v M P := by rw [he,hM,hP,← blend3_eq]
  have he₄ : tau (A^4) = blend4 s v M P := by rw [he,hM,hP,← blend4_eq]
  rw [angularR,angularP,linearTerm,RowVariation.angularP,he₁,he₂,he₃,he₄,collect_level a M P _ _ _ _ root_sq hv,
    collect_fourth M P _ _ _ hv]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_div,Complex.norm_ofNat,norm_pow,norm_mul]
  have hq := mul_le_mul GOE.Mixed.root_norm (third_at_le ha h hs hu) (norm_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add (h.fourth_le hs hu)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2) (by norm_num)))
    (signed_level ha hl (hz.trans (by nlinarith : 2*L ≤ L^2)) hy)).trans (sum_cost h.large h.pos hr)

private lemma late_gap (ha : |a| ≤ log d) (hd : 0 < d) (hl : 10^20 ≤ log d)
    (hδ : (d:ℝ)*log d^126 ≤ K.dimension) (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (hg : ∀ b, g ∉ miss K b) (hn : |‖K.proj g‖-√K.dimension| ≤ log d+10)
    (hp : PurePowers g)
    (hw : ∀ i ≤ 10, |value (shape i) (normalized g) (scaled (unitProj K g)) -
      GOE.Mixed.reference 0 (-1) i| ≤ (log (d:ℝ)^50)⁻¹) :
    GapBound a K g ((d:ℝ)^2/(log d^18*K.dimension)) := by
  let r := √K.dimension/d
  have hL : 1 ≤ log d := by linarith
  have hL' : 0 < log d := by linarith
  have hK : 0 < K.dimension := lt_of_lt_of_le (by positivity) hδ
  have hD : 0 < (d:ℝ) := by positivity
  have hr' : 0 < r := by unfold r;positivity
  have hh := from_scores hd K g hg
  have hc := control hl hr' (hr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))))
    (M:=measured (normalized g) (scaled (unitProj K g))) (P:=ordinary (normalized g))
    (fun n h => by rw [measured,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact hw n h)
    (ordinary_late hd hl hδ hp) hh.1 hh.2
  intro t ht u hu
  have hz : ‖line u‖ ≤ 2*log d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [line_norm_sq]
    nlinarith only [hl,pow_le_pow_left₀ (abs_nonneg _) hu 2,sq_abs u]
  have ht' : |t| ≤ log d/r := by rw [abs_of_pos ht.1];exact ht.2
  have hy : ‖((t*probeRadius K g:ℝ):ℂ)‖ ≤ log d^2 := by
    have hv := width_lower (by exact_mod_cast hd : (1:ℝ) ≤ d) hl hδ
    have hb : probeRadius K g ≤ 2*r := by
      unfold probeRadius r
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hn).2]) hD.le
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold probeRadius;positivity :
      0 ≤ probeRadius K g)]
    apply (mul_le_mul ht' hb (by unfold probeRadius;positivity) (by positivity)).trans
    rw [show log d / r * (2*r) = 2*log d by field_simp]
    nlinarith only [hl]
  unfold polynomialGap evenCorrection limitPoly
  apply (level_algebra ha hc hr hz hy t ht' rfl rfl (mixed_argument hd K g t (line u))).trans_eq
  unfold r
  rw [div_pow,sq_sqrt hK.le]
  field_simp

theorem late_polynomial (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, start d ≤ j →
      ∀ v : Fin m → Fin d → ℝ, history a v ∉ PilotWidth.Late.rare d m j → |offset j (history a v)| ≤ band d →
      let K := cone a v j
      (d:ℝ)*log d^126 ≤ K.dimension → MixedBound K (log d^23)⁻¹ →
      TypicalGap a K ((d:ℝ)^2/(log d^18*K.dimension)) := by
  filter_upwards [Offset.large_log |a|,GOE.Mixed.tail_rate,miss_prob,Offset.large_log (10^20),Offset.log_eventually 240,
    eventually_ge_atTop 100] with d ha ht hm hl hL hd
  intro m j hj v hv ho K hδ hmixed
  have hd' : 0 < d := by omega
  have hu := PilotWidth.Radial.dim_upper (K:=K) hd' (fun x hx => ((mem_prefixCone (history a v) j x).mp hx).1)
  have he := score_set hd hv ht (hm K hu hδ hmixed)
  refine ⟨(PilotWidth.Late.failure j (history a v) ∪ (miss K false ∪ miss K true))ᶜ,
    ((PilotWidth.Late.failure_meas j (history a v)).union ((miss_meas _ _).union (miss_meas _ _))).compl,by
      rw [compl_compl];exact he,?_⟩
  intro g hg hn hp _
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hK : 0 ≤ K.dimension := by have : 0 < log d := by linarith
                                  exact le_trans (by positivity) hδ
  have hr := width_upper (by positivity : 0 < (d:ℝ)) hl hL hK hj (abs_le.mp ho).2
  have hb : ∀ b, g ∉ miss K b := by
    rintro (_|_) h
    · exact hg (Or.inr (Or.inl h))
    · exact hg (Or.inr (Or.inr h))
  refine late_gap ha hd' hl hδ hr hb hn hp ?_
  have hx : ‖K.proj g‖ ≠ 0 := by
    have h1 : log d+11 ≤ √K.dimension := by
      have hL' : 1 ≤ log d := by linarith
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hδ,hl,pow_le_pow_right₀ hL' (by decide : 3 ≤ 126),
        le_mul_of_one_le_left (by positivity : 0 ≤ log d^126) hD,
        mul_le_mul_of_nonneg_right hl (sq_nonneg (log d)),show log d ≤ log d^2 by nlinarith only [hl]]
    linarith [(abs_le.mp hn).1]
  have hn' : K.energy g ≠ 0 := by rw [K.energy_eq];exact pow_ne_zero _ hx
  exact outside (j:=j) (v:=history a v) (fun h => hg (Or.inl h))
    ((mem_prefixCone (history a v) j _).mp (unitProj_mem K g)) (unitProj_norm _ _ hn')

end EllipsoidFitting.CriticalCLT.Level
