import roadmap.ellipsoid_clt_shift_segment
import roadmap.ellipsoid_clt_late_concentration

/-!
# Geometry of the shifted Gaussian objective

The perturbation may be very large in ambient norm. Its pairings with
unit directions of the cone are controlled by the simultaneous power
estimates. This yields a much smaller displacement of the support value.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE.Mixed
open Graph.OriginalEstimatesProof
variable {d m : ℕ} {K : SectionCone (MatE d)} {q : ℝ} {g x y v : MatE d}

theorem abs_weight (d : ℕ) (s : Bool) : |weight d s| = (log d^32)⁻¹ := by
  cases s <;> simp [weight, sign,abs_div,abs_of_nonneg (pow_nonneg (log_nonneg d) 32),one_div]

theorem test_pair (A : Mat d) (h : A.IsHermitian) (v : MatE d) :
    ⟪ofMat A,v⟫ = (toMat v*A).trace := by
  conv => lhs;rhs;rw [← ofMat_toMat v]
  rw [inner_ofMat,toMat_ofMat,frobInner,(isHermitian_iff_isSymm.mp h).eq,trace_mul_comm]

private theorem score_pair (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    (hg : DirectionalPowers K g) (hpw : PurePowers g) (hv : v ∈ coneDirections K)
    (i : Bool) :
    |⟪test i g,v⟫| ≤ log d*√K.dimension := by
  have h := probeScale hd (by linarith) hl
  have hL : 0 < log d := by linarith
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hη := inverseWidth_identity K hδ
  have hk : inverseWidth K*(√K.dimension+2*log d+1) ≤ 4*√d := by
    linarith only [h.tiny,h.upper,h.root,hη]
  have ht := direction_trace h.hd h.pos hk (by linarith only [h.tiny,h.root]) hg hpw hv
  have hr (n : ℕ) (hn : n ≤ 3) :
      |(toMat v*GOE.normalized g^n).trace - (toMat v).trace*unitSemicircleMoment n| ≤
        log d / inverseWidth K := by
    refine (ht n).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [hp,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128) hn]) h.pos.le
  have he : √((d:ℝ)/2) ≤ √d := sqrt_le_sqrt (by linarith)
  have hn := normalized_hermitian g
  have heq : √d * (log d / inverseWidth K) = log d*√K.dimension := by
    nth_rw 1 [← hη]
    have hh := h.pos
    field_simp
  cases i
  · have h2 : (secondTest g).IsHermitian :=
      ((hn.pow 2).sub isHermitian_one).smul (IsSelfAdjoint.all _)
    have ht' := hr 2 (by decide)
    rw [semicircle_second,mul_one] at ht'
    simp only [test,Bool.false_eq_true,ite_false]
    rw [test_pair _ h2,secondTest,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,trace_smul,
      smul_eq_mul,trace_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/3),← heq]
    exact mul_le_mul (by linarith [sqrt_nonneg (d:ℝ)]) ht' (abs_nonneg _) (by positivity)
  · have h3 : (thirdTest g).IsHermitian :=
      ((hn.pow 3).sub (hn.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)
    have ht' := hr 3 (by decide)
    have ht'' := hr 1 (by decide)
    rw [semicircle_third,mul_zero,sub_zero] at ht'
    rw [semicircle_first,mul_zero,sub_zero,pow_one] at ht''
    simp only [test,ite_true]
    rw [test_pair _ h3,thirdTest,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,trace_smul,
      smul_eq_mul,trace_sub,trace_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/4),← heq]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := h.pos
    nlinarith only [mul_le_mul he (show |(toMat v*GOE.normalized g^3).trace| +
        2*|(toMat v*GOE.normalized g).trace| ≤ 4*(log d / inverseWidth K) by
      linarith [abs_nonneg (toMat v*GOE.normalized g).trace])
      (by positivity) (by positivity)]

theorem perturb_pair (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    (hg : DirectionalPowers K g) (hpw : PurePowers g) (hv : v ∈ coneDirections K)
    (i s : Bool) : |⟪weight d s • clipped i g,v⟫| ≤ √K.dimension/log d^31 := by
  have hL : 0 < log d := by linarith
  rw [real_inner_smul_left,abs_mul,abs_weight,clipped]
  by_cases h : g ∈ Good d
  · rw [indicator_of_mem h]
    refine (mul_le_mul_of_nonneg_left (score_pair hd hp hl hg hpw hv i)
      (by positivity)).trans_eq ?_
    field_simp
  rw [indicator_of_notMem h,inner_zero_left,abs_zero,mul_zero]
  positivity

theorem support_pair (K : SectionCone (MatE d)) (x : MatE d) {v : MatE d}
    (hv : v ∈ coneDirections K) : ⟪x,v⟫ ≤ ‖K.proj x‖ := by
  have h := K.proj_polar x v hv.1
  rw [inner_sub_left] at h
  exact (sub_nonpos.mp h).trans ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv.2))

theorem support_attain (K : SectionCone (MatE d)) (x : MatE d) :
    ⟪x,unitProj K x⟫ = ‖K.proj x‖ := by
  rw [unitProj,real_inner_smul_right,K.inner_proj]
  by_cases h : ‖K.proj x‖ = 0
  · simp [h]
  field_simp

theorem unit_mem (K : SectionCone (MatE d)) (x : MatE d) : unitProj K x ∈ coneDirections K :=
  ⟨unitProj_mem _ _,unitProj_le _ _⟩

theorem perturb_support {e : ℝ} (h : ∀ v ∈ coneDirections K, |⟪y,v⟫| ≤ e)
    (x : MatE d) (hq : 0 ≤ q) :
    |‖K.proj (x+q • y)‖ - ‖K.proj x‖| ≤ q*e := by
  have ha := support_pair K (x+q • y) (unit_mem K x)
  rw [inner_add_left,real_inner_smul_left,support_attain] at ha
  have hb := support_attain K (x+q • y)
  rw [inner_add_left,real_inner_smul_left] at hb
  rw [abs_le]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left (abs_le.mp (h _ (unit_mem K x))).1 hq]
  linarith only [hb,mul_le_mul_of_nonneg_left (abs_le.mp (h _ (unit_mem K (x+q • y)))).2 hq,
    support_pair K x (unit_mem K (x+q • y))]

def ordinary (q : ℝ) (p : Pair d) :=
  (1 / √(1+q^2)) • p.1 + (q / √(1+q^2)) • p.2

theorem unit_sum (q : ℝ) : (1 / √(1+q^2))^2 + (q / √(1+q^2))^2 = 1 := by
  rw [div_pow,div_pow,sq_sqrt (by positivity),← add_div,one_pow,div_self (by positivity)]

theorem ordinary_preserving (q : ℝ) :
    MeasurePreserving (ordinary q) (law d) (stdGaussian (MatE d)) :=
  GaussianPath.mix_preserving _ _ (unit_sum q)

theorem scaled_ordinary (q : ℝ) (p : Pair d) :
    √(1+q^2) • ordinary q p = p.1 + q • p.2 := by
  have hn : 0 < √(1+q^2) := by positivity
  rw [ordinary,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ hn.ne',one_smul]


def Typical (K : SectionCone (MatE d)) (q : ℝ) (p : Pair d) : Prop :=
  DirectionalPowers K p.1 ∧ PurePowers p.1 ∧ DirectionalPowers K p.2 ∧ PurePowers p.2 ∧
  |‖K.proj p.2‖-√K.dimension| ≤ log d+10 ∧
  |‖K.proj (ordinary q p)‖-√K.dimension| ≤ log d+10

theorem typical (K : SectionCone (MatE d)) (q : ℝ) (hd : 1000000 ≤ d) (hl : 10^20 ≤ log d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    ∃ S : Set (Pair d), MeasurableSet S ∧ (law d).real S ≤ 10/(d:ℝ)^18 ∧
      ∀ p ∉ S, Typical K q p := by
  obtain ⟨A,hA,ha,h⟩ := typical_powers K hd (by linarith) hk
  let B := {x | log d + 10 ≤ |‖K.proj x‖-√K.dimension|}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    ((K.continuous_proj.norm.sub continuous_const).abs.measurable)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hb : (stdGaussian (MatE d)).real B ≤ 2/(d:ℝ)^18 := by
    apply (K.projection_length_tail (log_nonneg d)).trans
    rw [div_eq_mul_one_div (2:ℝ) ((d:ℝ)^18)]
    refine mul_le_mul_of_nonneg_left ((Late.log_tail (D:=(d:ℝ)) (by positivity) (by linarith only [hl])).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd' (by decide)))) (by norm_num)
  let C : Set (Pair d) := (Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Aᶜ)
  let D : Set (Pair d) := (Prod.snd ⁻¹' B) ∪ (ordinary q ⁻¹' B)
  refine ⟨C ∪ D,((hA.compl.preimage measurable_fst).union (hA.compl.preimage measurable_snd)).union
    ((hB.preimage measurable_snd).union (hB.preimage (ordinary_preserving q).measurable)),?_,?_⟩
  · apply (measureReal_union_le C D).trans
    unfold C D
    refine (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans ?_
    rw [measurePreserving_fst.measureReal_preimage hA.compl.nullMeasurableSet,
      measurePreserving_snd.measureReal_preimage hA.compl.nullMeasurableSet,
      measurePreserving_snd.measureReal_preimage hB.nullMeasurableSet,
      (ordinary_preserving q).measureReal_preimage hB.nullMeasurableSet]
    apply (add_le_add (add_le_add ha ha) (add_le_add hb hb)).trans
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ ((d:ℝ)^18)⁻¹ by positivity]
  intro p hp
  have h1 := h p.1 (notMem_compl_iff.mp fun hx => hp (.inl (.inl hx)))
  have h2 := h p.2 (notMem_compl_iff.mp fun hx => hp (.inl (.inr hx)))
  exact ⟨h1.1,h1.2,h2.1,h2.2,(lt_of_not_ge fun hx => hp (.inr (.inl hx))).le,
    (lt_of_not_ge fun hx => hp (.inr (.inr hx))).le⟩

theorem near_support (hd : 4 ≤ d) (hp : 10^20 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    {p : Pair d} (ht : Typical K q p) (hq : q ∈ Icc (0:ℝ) 1) (i s : Bool) :
    let z := probe i s q p
    |‖K.proj z‖ - √(1+q^2)*√K.dimension| ≤
      2*(log d+10) + q*(√K.dimension/log d^31) ∧
    ‖K.proj z‖^2 - ⟪p.1,K.proj z⟫ ≤
      q*(√K.dimension+(log d+10)+√K.dimension/log d^31)*‖K.proj z‖ := by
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
  have ha : ⟪Z i s p.2,unitProj K z⟫ ≤ √K.dimension+(log d+10)+√K.dimension/log d^31 := by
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

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
