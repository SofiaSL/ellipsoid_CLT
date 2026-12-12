import roadmap.ellipsoid_clt_level_free_base

/-!
# Normalized projections in the uncapped and capped sections

The projection inequality compares a shifted maximizer of the larger
cone directly with an unshifted unit direction in the smaller cone.
The support loss involves the size of the perturbation on the cone.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (cutoffTime offset band inverseWidth)
open PilotWidth.Shift (Regime D Pair clipped unit_mem support_attain ordinary)
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

variable {d m l : ℕ} {a r q : ℝ} {v : Fin m → Fin d → ℝ}
  {K C : SectionCone (MatE d)}

def spread (K : SectionCone (MatE d)) (q : ℝ) :=
  log (d:ℝ)^36 * inverseWidth K + √q / log d^39

structure Widths (C K : SectionCone (MatE d)) (r : ℝ) : Prop where
  reg : Regime d (log d) C.dimension r
  sub : ∀ x ∈ C, x ∈ K
  distance : K.dimension - C.dimension ≤ d * log (d:ℝ)^70
  order : C.dimension ≤ K.dimension

theorem widths (hd : 4 < (d:ℝ)) (ha : a < d) (hl : 10^20 ≤ log d)
    (hr : (d:ℝ)*log d^900 ≤ D d l) (hb : Band a v l) :
    Widths (cone a v l) (free a v l) (D d l) :=
  ⟨PilotWidth.Shift.regime (by exact_mod_cast (show (1:ℝ) ≤ d by linarith)) hl hr hb.1,
    fun _ => cone_subset_free hd ha v l,hb.2,sub_nonneg.mp (gap_nonneg hd ha _ _)⟩

namespace Widths
variable (h : Widths C K r)
include h

theorem dpos : 0 < K.dimension := h.reg.dpos.trans_le h.order

theorem high : d * log (d:ℝ)^890 ≤ K.dimension := by
  have he : 2*log (d:ℝ)^890 ≤ log d^900 := by
    rw [show 900 = 10+890 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by have := h.reg.log0;positivity)
    exact (show 2 ≤ log d by linarith only [h.reg.large]).trans
      (le_self_pow₀ h.reg.log1 (by decide))
  linarith only [mul_le_mul_of_nonneg_left he h.reg.pos.le,h.reg.late,h.reg.between.1,h.order]

theorem between : r/2 ≤ K.dimension ∧ K.dimension ≤ 2*r := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.reg.log1
    (show 70 ≤ 126 by decide)) h.reg.pos.le
  exact ⟨h.reg.between.1.trans h.order,by
    linarith only [he,h.reg.high,(abs_le.mp h.reg.band).2,h.distance,h.reg.rpos]⟩

theorem wide : Regime d (log d) K.dimension (max r K.dimension) := by
  refine ⟨h.reg.dim,h.reg.large,max_le h.reg.upper (PilotWidth.dim_bound K),
    h.reg.late.trans (le_max_left _ _),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _)),neg_sub,sub_le_iff_le_add]
  exact max_le (by linarith only [(abs_le.mp h.reg.band).1,h.order])
    (le_add_of_nonneg_left (by have := h.reg.log0; positivity))

theorem spread_small (hq : q ∈ Icc (0:ℝ) 1) : spread K q ≤ (log d^38)⁻¹ := by
  have hl := h.reg.log0
  have hd := h.reg.pos
  have hδ := h.dpos
  have he : inverseWidth K ≤ (log d^80)⁻¹ := by
    rw [← sq_le_sq₀ (by unfold inverseWidth;positivity) (by positivity),
      inverseWidth,sq_sqrt (by positivity),inv_pow,← pow_mul]
    field_simp
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.reg.log1
      (show 160 ≤ 890 by decide)) hd.le).trans h.high
  have h1 : √q ≤ 1 := by rw [Real.sqrt_le_iff];exact ⟨zero_le_one,by simpa using hq.2⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ log d^36 by positivity))
    (div_le_div_of_nonneg_right h1 (show 0 ≤ log d^39 by positivity))).trans
  field_simp
  linarith only [one_le_pow₀ h.reg.log1 (n:=5),
    mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ log d^5 by positivity)]

theorem capped_pos {g : MatE d} (hg : |‖C.proj g‖-√C.dimension| ≤ log d+10) :
    0 < ‖C.proj g‖ := by
  linarith only [h.reg.big,(abs_le.mp hg).1,h.reg.log0]

theorem deviation : √K.dimension - √C.dimension ≤ (d:ℝ)*log d^70/√K.dimension := by
  have hp := Real.sqrt_pos.mpr h.dpos
  rw [le_div_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h.order) (sqrt_nonneg C.dimension)
  rw [← sq,sq_sqrt h.reg.dpos.le] at hh
  linarith only [h.distance,hh,Real.sq_sqrt h.dpos.le]

theorem absorb (hq : q ∈ Icc (0:ℝ) 1) :
    4/√K.dimension*(4*(log d+10) + 2*((d:ℝ)*log d^70/√K.dimension) +
      2*(q*(√K.dimension/log d^79))) ≤ (spread K q)^2 := by
  have hL := h.reg.log0
  have hD := h.reg.pos
  have hδ := h.dpos
  have hq' := hq.1
  have hu : √K.dimension ≤ d := Real.sqrt_le_iff.mpr ⟨hD.le,PilotWidth.dim_bound K⟩
  have hc : 4/√K.dimension*(4*(log d+10) + 2*((d:ℝ)*log d^70/√K.dimension)) ≤
      (log (d:ℝ)^36 * inverseWidth K)^2 := by
    rw [inverseWidth,mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
    conv_rhs => rw [← Real.sq_sqrt hδ.le]
    have hb := Real.sqrt_pos.mpr hδ
    generalize √K.dimension = b at hu hb ⊢
    field_simp
    have he : 16*(log d+10)+8*log d^70 ≤ log d^72 := by
      linarith only [h.reg.large,le_self_pow₀ h.reg.log1 (show (70:ℕ) ≠ 0 by decide),
        mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ log d^70 by positivity),
        pow_le_pow_right₀ h.reg.log1 (show 71 ≤ 72 by decide)]
    rw [show (36:ℕ)*2=72 by decide]
    linarith only [mul_le_mul_of_nonneg_right he hD.le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ log d+10 by positivity)]
  have hd : 4/√K.dimension*(2*(q*(√K.dimension/log d^79))) ≤ (√q/log d^39)^2 := by
    rw [div_pow,Real.sq_sqrt hq',← pow_mul]
    field_simp
    rw [show (39:ℕ)*2=78 by decide]
    linarith only [mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ q*log d^78 by positivity),
      show 0 ≤ q*log d^78 by positivity]
  rw [mul_add,spread,add_sq]
  have hh : 0 ≤ inverseWidth K := by unfold inverseWidth;positivity
  linarith only [hc,hd,show 0 ≤ log d^36*inverseWidth K*(√q/log d^39) by positivity]


private theorem unit_support_bound {x z : MatE d} (hx : 0 < ‖C.proj x‖)
    (hz : 0 < ‖K.proj z‖) :
    ‖unitProj K z-unitProj C x‖^2 * ‖K.proj z‖ ≤
      2*(‖K.proj z‖-⟪z,unitProj C x⟫) := by
  have hn := unitProj_norm K z (by rw [K.energy_eq];exact (pow_pos hz 2).ne')
  have hm := unitProj_norm C x (by rw [C.energy_eq];exact (pow_pos hx 2).ne')
  have hp := K.proj_polar z _ (h.sub _ (unitProj_mem C x))
  rw [inner_sub_left] at hp
  have he : ‖K.proj z‖ • unitProj K z = K.proj z := by
    rw [unitProj,smul_inv_smul₀ hz.ne']
  have hh := congrArg (fun v => ⟪v,unitProj C x⟫) he
  rw [real_inner_smul_left] at hh
  rw [norm_sub_sq_real,hn,hm]
  linarith only [hp,hh]

theorem spread_bound {x z : MatE d} (hq : q ∈ Icc (0:ℝ) 1)
    (hx : |‖C.proj x‖-√C.dimension| ≤ log d+10)
    (hz : |‖K.proj z‖-√(1+q^2)*√K.dimension| ≤ 2*(log d+10)+q*(√K.dimension/log d^79))
    (he : √(1+q^2)*‖C.proj x‖ - q*(√K.dimension/log d^79) ≤ ⟪z,unitProj C x⟫) :
    0 < ‖K.proj z‖ ∧ ‖unitProj K z-unitProj C x‖ ≤ spread K q := by
  have hL := h.reg.log0
  have hδ := h.dpos
  have hq' := hq.1
  have h1 : 1 ≤ √(1+q^2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg q))
  have h2 : √(1+q^2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hq.1,hq.2]⟩
  have h3 : √K.dimension/2 ≤ ‖K.proj z‖ := by
    have h4 := mul_le_of_le_one_left
      (show 0 ≤ √K.dimension/log d^79 by positivity) hq.2
    have h5 := div_le_div_of_nonneg_left (Real.sqrt_nonneg K.dimension)
      (show 0 < log d ^ 31 by positivity)
      (pow_le_pow_right₀ h.reg.log1 (show 31 ≤ 79 by decide))
    linarith only [(abs_le.mp hz).1,h4,h5,h.wide.tiny,h.wide.big,
      le_mul_of_one_le_left (sqrt_nonneg K.dimension) h1,sqrt_nonneg K.dimension]
  have hn : 0 < ‖K.proj z‖ := lt_of_lt_of_le (by positivity) h3
  have hy := h.unit_support_bound (h.capped_pos hx) hn
  have hr := mul_le_mul h2 h.deviation (sub_nonneg.mpr (sqrt_le_sqrt h.order)) (by norm_num)
  have hc := mul_le_mul h2 hx (abs_nonneg _) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (neg_le_abs (‖C.proj x‖-√C.dimension))
    (Real.sqrt_nonneg (1+q^2))
  refine ⟨hn,le_of_sq_le_sq ?_ (by unfold spread inverseWidth;positivity)⟩
  apply le_trans _ (h.absorb hq)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hy,hr,hc,hh,he,(abs_le.mp hz).2,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖unitProj K z-unitProj C x‖)]

/-- A normalized projected direction in the uncapped cone is close to
the corresponding capped direction.
Paper: Removing the operator cap, equation (U4). -/
theorem unshifted {x : MatE d}
    (hx : |‖C.proj x‖-√C.dimension| ≤ log d+10)
    (hz : |‖K.proj x‖-√K.dimension| ≤ log d+10) :
    0 < ‖K.proj x‖ ∧ ‖unitProj K x-unitProj C x‖ ≤ log d^36 * inverseWidth K := by
  have hn := h.spread_bound (z:=x) (q:=0) ⟨le_rfl,zero_le_one⟩ hx
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sqrt_one,one_mul,zero_mul,
    sub_zero,support_attain,le_refl,spread,sqrt_zero,zero_div] at hn
  exact hn (by linarith only [hz,abs_nonneg (‖K.proj x‖-√K.dimension)]) trivial

end Widths

open PilotWidth.Shift (Typical scaled_ordinary support_pair perturb_support)
open private PilotWidth.Shift.score_pair from roadmap.ellipsoid_clt_shift_geometry
open GOE.Mixed (Good)

private theorem perturb_pair {g v : MatE d} (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    (hg : DirectionalPowers K g) (hpw : PurePowers g) (hv : v ∈ coneDirections K)
    (i s : Bool) : |⟪weight d s • clipped i g,v⟫| ≤ √K.dimension/log d^79 := by
  have hL : 0 < log d := by linarith
  rw [real_inner_smul_left,abs_mul,abs_weight,clipped]
  by_cases h : g ∈ Good d
  · rw [indicator_of_mem h]
    refine (mul_le_mul_of_nonneg_left (PilotWidth.Shift.score_pair hd hp hl hg hpw hv i)
      (by positivity)).trans_eq ?_
    field_simp
  rw [indicator_of_notMem h,inner_zero_left,abs_zero,mul_zero]
  positivity

theorem near_support (hd : 4 ≤ d) (hp : 10^20 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    {p : Pair d} (ht : Typical K q p) (hq : q ∈ Icc (0:ℝ) 1) (i s : Bool) :
    let z := probe i s q p
    |‖K.proj z‖ - √(1+q^2)*√K.dimension| ≤
      2*(log d+10) + q*(√K.dimension/log d^79) ∧
    ‖K.proj z‖^2 - ⟪p.1,K.proj z⟫ ≤
      q*(√K.dimension+(log d+10)+√K.dimension/log d^79)*‖K.proj z‖ := by
  intro z
  obtain ⟨_,_,hg,hpw,hy,ho⟩ := ht
  have hpert := fun v hv => perturb_pair hd hp hl hg hpw (v:=v) hv i s
  have hs : √(1+q^2) ≤ 2 := by
    rw [Real.sqrt_le_iff];exact ⟨by norm_num,by nlinarith only [hq.1,hq.2]⟩
  constructor
  · have he : z = √(1+q^2) • ordinary q p + q • (weight d s • clipped i p.2) := by
      rw [scaled_ordinary,add_assoc,← smul_add]
      rfl
    rw [he]
    have hh := perturb_support hpert (√(1+q^2) • ordinary q p) hq.1
    rw [K.proj_smul _ (sqrt_nonneg _),norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at hh
    have h1 := mul_le_mul hs ho (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self
      (‖K.proj (ordinary q p)‖ - √K.dimension)) (sqrt_nonneg (1+q^2))
    have h3 := mul_le_mul_of_nonneg_left (neg_le_abs
      (‖K.proj (ordinary q p)‖ - √K.dimension)) (sqrt_nonneg (1+q^2))
    rw [abs_le];constructor <;> linarith only [h1,h2,h3,(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hu := unit_mem K z
  have ha : ⟪Z i s p.2,unitProj K z⟫ ≤ √K.dimension+(log d+10)+√K.dimension/log d^79 := by
    rw [Z,inner_add_left]
    linarith only [support_pair K p.2 hu,(abs_le.mp (hpert _ hu)).2,(abs_le.mp hy).2]
  have hb : ‖K.proj z‖ • unitProj K z = K.proj z := by
    by_cases hn : K.proj z = 0
    · simp [hn]
    rw [unitProj,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  have he := K.inner_proj z
  conv_lhs at he => lhs;rw [show z = p.1 + q • Z i s p.2 by rfl]
  rw [inner_add_left,real_inner_smul_left] at he
  have hc := mul_le_mul_of_nonneg_left ha (norm_nonneg (K.proj z))
  rw [← real_inner_smul_right,hb] at hc
  linarith only [he,mul_le_mul_of_nonneg_left hc hq.1]

/-- Closeness to the ordinary capped projection survives the polynomial
shift, with error proportional to the square root of the shift scale.
Paper: Removing the operator cap, equation (U5). -/
theorem Widths.shifted (h : Widths C K r) (hd : 4 ≤ d)
    {p : Pair d} (ht : Typical K q p) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : |‖C.proj (ordinary q p)‖-√C.dimension| ≤ log d+10) (i s : Bool) :
    0 < ‖K.proj (probe i s q p)‖ ∧
    ‖unitProj K (probe i s q p)-unitProj C (ordinary q p)‖ ≤ spread K q := by
  refine h.spread_bound hq hc (near_support hd h.reg.large h.wide.width ht hq i s).1 ?_
  have hu := unit_mem C (ordinary q p)
  have hu' : unitProj C (ordinary q p) ∈ coneDirections K := ⟨h.sub _ hu.1,hu.2⟩
  have hh := perturb_pair hd h.reg.large h.wide.width ht.2.2.1 ht.2.2.2.1 hu' i s
  have he : probe i s q p =
      √(1+q^2) • ordinary q p + q • (weight d s • clipped i p.2) := by
    rw [scaled_ordinary,add_assoc,← smul_add]
    rfl
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left,support_attain]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hq.1]

end EllipsoidFitting.CriticalCLT.Level.Free
