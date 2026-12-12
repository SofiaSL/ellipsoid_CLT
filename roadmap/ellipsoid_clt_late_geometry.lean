import roadmap.ellipsoid_clt_mixed_projection

/-!
# Uniform words in the late range

Here the auxiliary positive part can use an independent Gaussian. Its
width exceeds that of the pilot constraints by a vanishing fraction.
This allows a lower precision than in the middle, with no lower bound
on the support of the selected direction.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
open private GOE.Mixed.target_close GOE.Mixed.scaled_value from roadmap.ellipsoid_clt_mixed_geometry

def start (d : ℕ) := (d:ℝ)^2/4 - (d:ℝ)^2/log (d:ℝ)^200

def exceptional (d : ℕ) :=
  {p : MatE d × MatE d | ∃ n ≤ 10, (log (d:ℝ)^50)⁻¹ ≤
    |value (shape n) (normalized p.1) (scaled p.2) - reference 0 (-1) n|}

theorem closed (d : ℕ) : IsClosed (exceptional d) := by
  have he : exceptional d =
      ⋃ n ∈ Finset.range 11, {p : MatE d × MatE d | (log (d:ℝ)^50)⁻¹ ≤
        |value (shape n) (normalized p.1) (scaled p.2) - reference 0 (-1) n|} := by
    ext p;simp [exceptional,Nat.lt_succ_iff]
  rw [he]
  refine isClosed_biUnion_finset fun n _ => isClosed_le continuous_const ?_
  have hn : Continuous (@normalized d) := by
    have ht := continuous_toMat (d:=d);unfold normalized symPart;fun_prop
  exact (((value_cont d (shape n)).comp ((hn.comp continuous_fst).prodMk
    ((scaled_cont d).comp continuous_snd))).sub continuous_const).abs

lemma near_end {D L u : ℝ} (hd : 0 < D) (hl : 1000000 ≤ L)
    (hj : D^2/4 - D^2/L^200 ≤ u) :
    D^2/L^200 ≤ u ∧ D/2 - 2*((L^60)⁻¹)^2*D ≤ √u - D/L^1100 := by
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have h₀ : 8 ≤ L^200 := by linarith [le_self_pow₀ hL (by decide : (200:ℕ) ≠ 0)]
  have h₁ : D^2/L^200 ≤ D^2/8 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h₀
  have hu : 0 ≤ u := by linarith [sq_nonneg D]
  have h₂ : D/2 - √u ≤ 2*D/L^200 := by
    apply le_of_mul_le_mul_right _ (show 0 < D/2 by positivity)
    rw [show 2*D/L^200*(D/2) = D^2/L^200 by ring]
    rcases le_total (√u) (D/2) with h|h
    · nlinarith [sq_sqrt hu,mul_nonneg (sqrt_nonneg u) (sub_nonneg.mpr h)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans (by positivity)
  have h₃ : 2*D/L^200 ≤ D/L^120 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),show (200:ℕ)=120+80 by decide,pow_add]
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ L^80 by
      linarith [le_self_pow₀ hL (by decide : (80:ℕ) ≠ 0)]) (by positivity : 0 ≤ D*L^120)]
  have h₄ : D/L^1100 ≤ D/L^120 := div_le_div_of_nonneg_left hd.le
    (by positivity) (pow_le_pow_right₀ hL (by decide))
  rw [inv_pow,← pow_mul,show 60*2 = (120:ℕ) by decide,mul_assoc (2:ℝ),
    inv_mul_eq_div]
  constructor <;> linarith [sq_nonneg D]

lemma endpoint {t a b : ℝ} (hgy : (g,y) ∈ regular d a b t) (hab : a^2+b^2=1)
    (n : ℕ) (hn : n ≤ 10) :
    a • g+b • y ∈ Good d ∧ |‖goePositive d (a • g+b • y)‖/d - 1/2| ≤ t ∧
    |value (shape n) (normalized g) (Resolvent.positive (a • g+b • y)) - reference a (-b) n| ≤ t := by
  refine ⟨hgy.2.1,hgy.2.2.1,?_⟩
  rw [← turn_back hab g y]
  exact hgy.2.2.2 n hn

set_option maxRecDepth 16384 in
lemma price {L : ℝ} (hl : 1000000 ≤ L) :
    800000*(L^60)⁻¹+(L^120)⁻¹ < (L^50)⁻¹ := by
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hc : 800001*(L^60)⁻¹ < (L^50)⁻¹ := by
    field_simp
    linarith [le_self_pow₀ hL (by decide : (10:ℕ) ≠ 0)]
  linarith only [hc,inv_anti₀ (by positivity : 0 < L^60) (pow_le_pow_right₀ hL (by decide : 60 ≤ 120))]

set_option maxRecDepth 16384 in
lemma blocked (hd : 0 < d) (hl : 1000000 ≤ log d) (hj : start d ≤ j)
    (hgy : (g,y) ∈ regular d 0 1 (log (d:ℝ)^120)⁻¹)
    (hx : Offset.CappedUnit x) (he : (g,x) ∈ exceptional d) :
    ⟪y,x⟫ ≤ √j - d / log (d:ℝ)^1100 := by
  by_contra! hy
  obtain ⟨n,hn,hp'⟩ := he
  have heq := endpoint hgy (by norm_num) n hn
  simp only [zero_smul,one_smul,zero_add] at heq
  obtain ⟨hy',hw,hh⟩ := heq
  have hL : 1 ≤ log d := by linarith only [hl]
  let t := (log (d:ℝ)^60)⁻¹
  have ht : 0 ≤ t := by have : 0 < log d := by linarith only [hl]
                        unfold t;positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  rw [show (log (d:ℝ)^120)⁻¹ = t^2 by unfold t;rw [inv_pow,← pow_mul]] at hw
  have hm := (near_end (by positivity : (0:ℝ) < d) hl hj).2
  have hc := (GOE.Mixed.target_close hd hx ht ht' hw (hm.trans hy.le)).1
  have hv := GOE.Mixed.scaled_value hd hgy.1 hx hy' hc hn
  exact (price hl).not_ge (hp'.trans ((abs_sub_le _ _ _).trans (add_le_add hv hh)))

def failure (j : ℕ) (v : Offset.Cloud d m) :=
  Prod.mk v ⁻¹' Offset.Violation j m (exceptional d)

def rare (d m j : ℕ) :=
  {v : Offset.Cloud d m | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (failure j v)}

theorem failure_meas (j : ℕ) (v : Offset.Cloud d m) : MeasurableSet (failure j v) :=
  (Offset.violation_meas _ _ (closed d)).preimage (by fun_prop)

theorem forced_words :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m → start d ≤ j → j < d^2 →
      (pilotLawMeasure d m).real (rare d m j) ≤ exp (-((d:ℝ)/50000)) := by
  filter_upwards [Offset.forced,regular_tail 120,Offset.large_log 1000000,
    eventually_gt_atTop (0:ℕ)] with d hf ht hL hd
  intro j m hj hm hhi
  refine hf j m hj (near_end (by positivity : (0:ℝ) < d) hL hm).1
    (by exact_mod_cast hhi.le) _ _ (closed _) (regular_meas _ 0 1 _).compl
    (ht _ _ (by norm_num)) ?_
  exact fun g y hg x => blocked hd hL hm (notMem_compl_iff.mp hg)

theorem outside {v : Offset.Cloud d m} (hg : g ∉ failure j v)
    (hx : InSectionCone v j (toMat x)) (hn : ‖x‖ = 1) :
    ∀ i ≤ 10, |value (shape i) (normalized g) (scaled x) -
      reference 0 (-1) i| ≤ (log (d:ℝ)^50)⁻¹ := by
  exact fun i hi => (lt_of_not_ge fun h => hg ⟨x,hn,hx,i,hi,h⟩).le

theorem simultaneous (m : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (pilotLawMeasure d (m d)).real
        {v | ∃ j ≤ m d, start d ≤ j ∧ j < d^2 ∧ v ∈ rare d (m d) j} ≤ 1/(d:ℝ)^18 := by
  filter_upwards [GOE.Mixed.tail_rate,forced_words] with d ht hf
  classical
  let s := (Finset.range (d^2)).filter fun j => j ≤ m d ∧ start d ≤ j
  have hs : (s.card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu (j : ℕ) (hj : j ∈ s) := hf j (m d) (Finset.mem_filter.mp hj).2.1
    (Finset.mem_filter.mp hj).2.2 (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (rare d (m d))).trans ((Finset.sum_le_sum hu).trans ?_))
  · rintro v ⟨j,hj,hm,hhi,hv⟩
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi,hj,hm⟩,hv⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ht

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
