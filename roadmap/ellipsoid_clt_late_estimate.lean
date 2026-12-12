import roadmap.ellipsoid_clt_late_control

/-!
# Uniform late correction assuming the two mixed width estimates
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot

lemma width_upper {L D δ a : ℝ} (hd : 0 < D) (hl : 10^20 ≤ L) (hp : L^240 ≤ D)
    (hδ : 0 ≤ δ) (ha : D^2/4 - D^2/L^200 ≤ a)
    (hh : δ - (D*(D+1)/4 - a) ≤ D*L^70) : √δ/D ≤ (L^80)⁻¹ := by
  have h1 : 1 ≤ L := by linarith
  have h2 : 0 < L := by linarith
  have h₁ : D^2/L^200 ≤ D^2/L^161 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have h₂ : D*L^70 ≤ D^2/L^161 := by
    field_simp
    exact (pow_le_pow_right₀ h1 (by decide : 231 ≤ 240)).trans hp
  have h₃ : D ≤ D*L^70 := le_mul_of_one_le_right hd.le (one_le_pow₀ h1)
  have h₄ : 3*(D^2/L^161) ≤ D^2/L^160 := by field_simp;linarith
  rw [div_le_iff₀ hd,inv_mul_eq_div,Real.sqrt_le_iff,div_pow,← pow_mul]
  exact ⟨by positivity,by linarith only [hh,ha,h₁,h₂,h₃,h₄,hδ]⟩

lemma width_lower {L D δ : ℝ} (hd : 1 ≤ D) (hl : 10^20 ≤ L) (hδ : D*L^126 ≤ δ) :
    L+10 ≤ √δ := by
  apply Real.le_sqrt_of_sq_le
  have h1 : 1 ≤ L := by linarith
  have hh : L^3 ≤ L^126 := pow_le_pow_right₀ h1 (by decide)
  nlinarith only [hδ,hh,le_mul_of_one_le_left (by positivity : 0 ≤ L^126) hd,
    mul_le_mul_of_nonneg_right hl (sq_nonneg L),hl,show L ≤ L^2 by nlinarith]

lemma score_set {v : Offset.Cloud d m} (hd : 100 ≤ d) (hv : v ∉ rare d m j)
    (ht : (d:ℝ)^2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18)
    (hm : ∀ b, (stdGaussian (MatE d)).real (miss (prefixCone v j) b) ≤ 10/(d:ℝ)^40) :
    let K := prefixCone v j
    (stdGaussian (MatE d)).real (failure j v ∪ (miss K false ∪ miss K true)) ≤ 1/(d:ℝ)^18 := by
  have hd' : 100 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) := by linarith
  have h2 : 0 < (d:ℝ) := by positivity
  have hf : (stdGaussian (MatE d)).real (failure j v) ≤ exp (-((d:ℝ)/50000)) := le_of_not_ge hv
  refine (measureReal_union_le _ _).trans ((add_le_add hf ((measureReal_union_le _ _).trans
    (add_le_add (hm false) (hm true)))).trans ?_)
  have h3 : 2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ (d:ℝ)^2) (by positivity)).trans ht
  have h4 : 40/(d:ℝ)^40 ≤ 1/(d:ℝ)^18 := by
    field_simp
    linarith [le_self_pow₀ h1 (by decide : (22:ℕ) ≠ 0)]
  rw [show 40/(d:ℝ)^40 = 4*(10/(d:ℝ)^40) by ring] at h4
  linarith

lemma apply_gap (hd : 0 < d) (hl : 10^20 ≤ log d)
    (hδ : (d:ℝ)*log d^126 ≤ K.dimension) (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (hg : ∀ b, g ∉ miss K b) (hn : |‖K.proj g‖-√K.dimension| ≤ log d+10)
    (hp : PurePowers g)
    (hw : ∀ i ≤ 10, |value (shape i) (normalized g) (scaled (unitProj K g)) -
      GOE.Mixed.reference 0 (-1) i| ≤ (log (d:ℝ)^50)⁻¹) :
    GapBound K g ((d:ℝ)^2/(log d^18*K.dimension)) := by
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
  unfold polynomialGap
  apply (algebra hc hr hz hy t ht' rfl rfl (mixed_argument hd K g t (line u))).trans_eq
  unfold r
  rw [div_pow,sq_sqrt hK.le]
  field_simp

theorem late_polynomial :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, start d ≤ j →
      ∀ v : Fin m → Fin d → ℝ, v ∉ rare d m j → |offset j v| ≤ band d →
      let K := prefixCone v j
      (d:ℝ)*log d^126 ≤ K.dimension → MixedBound K (log d^23)⁻¹ →
      TypicalGap K ((d:ℝ)^2/(log d^18*K.dimension)) := by
  filter_upwards [GOE.Mixed.tail_rate,miss_prob,Offset.large_log (10^20),Offset.log_eventually 240,
    eventually_ge_atTop 100] with d ht hm hl hL hd
  intro m j hj v hv ho K hδ hmixed
  have hd' : 0 < d := by omega
  have hu := Radial.dim_upper (K:=K) hd' (fun x hx => ((mem_prefixCone v j x).mp hx).1)
  have he := score_set hd hv ht (hm K hu hδ hmixed)
  refine ⟨(failure j v ∪ (miss K false ∪ miss K true))ᶜ,
    ((failure_meas j v).union ((miss_meas _ _).union (miss_meas _ _))).compl,by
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
  refine apply_gap hd' hl hδ hr hb hn hp ?_
  have hx : ‖K.proj g‖ ≠ 0 := by
    have h1 : log d+11 ≤ √K.dimension := by
      have hL' : 1 ≤ log d := by linarith
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hδ,hl,pow_le_pow_right₀ hL' (by decide : 3 ≤ 126),
        le_mul_of_one_le_left (by positivity : 0 ≤ log d^126) hD,
        mul_le_mul_of_nonneg_right hl (sq_nonneg (log d)),show log d ≤ log d^2 by nlinarith only [hl]]
    linarith [(abs_le.mp hn).1]
  have hn' : K.energy g ≠ 0 := by rw [K.energy_eq];exact pow_ne_zero _ hx
  exact outside (j:=j) (v:=v) (fun h => hg (Or.inl h))
    ((mem_prefixCone v j _).mp (unitProj_mem K g)) (unitProj_norm _ _ hn')

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
