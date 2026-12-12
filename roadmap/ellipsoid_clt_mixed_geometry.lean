import roadmap.ellipsoid_clt_offset_forced
import roadmap.ellipsoid_clt_goe_mixed_extra

/-!
# The geometry of two probes over the positive semidefinite cone

When a unit positive semidefinite matrix has almost maximal pairing with
the rotated probe, the distance to twice its positive part divided by
the dimension is small. This controls every short trace word.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent Offset
open private goePositive_residual from roadmap.ellipsoid_clt_goe_gradient
open private Resolvent.norm_scale Resolvent.norm_sub from roadmap.ellipsoid_clt_goe_resolvent
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net

variable {d j : ℕ} {a b t : ℝ} {g y x : MatE d}

def turn (a b : ℝ) (p : MatE d × MatE d) :=
  (a • p.1 + b • p.2, (-b) • p.1 + a • p.2)

def regular (d : ℕ) (a b t : ℝ) :=
  (Prod.fst ⁻¹' Good d) ∩ (turn a b ⁻¹' Certified d a (-b) t)

theorem turn_back (h : a^2+b^2=1) (g y : MatE d) :
    rotated a (-b) (a • g + b • y) ((-b) • g + a • y) = normalized g := by
  rw [rotated,neg_smul b (normalized _),← sub_eq_add_neg,← Resolvent.norm_scale,
    ← Resolvent.norm_scale,← Resolvent.norm_sub]
  congr 1
  conv_rhs => rw [← one_smul ℝ g,← h]
  module

theorem regular_meas (d : ℕ) (a b t : ℝ) : MeasurableSet (regular d a b t) :=
  ((good_meas d).preimage measurable_fst).inter
    ((certified_meas _ _ _ _).preimage (by unfold turn;fun_prop))

theorem regular_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ a b : ℝ, a^2+b^2=1 →
    (GaussianPath.pairLaw (MatE d)).real (regular d a b (log (d:ℝ)^k)⁻¹)ᶜ ≤
      200*exp (-((d:ℝ)/12500)) := by
  filter_upwards [certified_tail k,eventually_gt_atTop (0:ℕ)] with d ht hd
  intro a b hab
  have ha : |a| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg b]
  have hb : |-b| ≤ 1 := by rw [abs_neg,abs_le]; constructor <;> nlinarith [sq_nonneg a]
  let μ := GaussianPath.pairLaw (MatE d)
  have hm : MeasurePreserving Prod.fst μ (stdGaussian (MatE d)) := measurePreserving_fst
  have hn : MeasurePreserving (turn a b) μ μ := GaussianPath.rotate_preserving _ _ hab
  rw [regular,compl_inter,← preimage_compl,← preimage_compl]
  refine (measureReal_union_le _ _).trans ?_
  rw [Measure.real,Measure.real,hm.measure_preimage (good_meas d).compl.nullMeasurableSet,
    hn.measure_preimage (certified_meas _ _ _ _).compl.nullMeasurableSet]
  exact (add_le_add (good_tail hd) (ht a (-b) ha hb)).trans
    (by linarith [Real.exp_pos (-((d:ℝ)/12500))])

def scaled (x : MatE d) := (√d/√2) • toMat x

theorem scaled_cont (d : ℕ) : Continuous (@scaled d) :=
  by have ht := continuous_toMat (d:=d); unfold scaled; fun_prop

private theorem scaled_bound (hd : 0 < d) (hx : CappedUnit x) : ‖scaled x‖ ≤ 10 := by
  rw [scaled,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hx.2.2 (by positivity : 0 ≤ √d/√2)).trans ?_
  field_simp
  nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)]

def target (g : MatE d) := (2/(d:ℝ)) • goePositive d g

private theorem scaled_target (hd : 0 < d) (g : MatE d) :
    scaled (target g) = positive g := by
  rw [target,scaled,show toMat ((2/(d:ℝ)) • goePositive d g) =
      (2/(d:ℝ)) • toMat (goePositive d g) by rfl,smul_smul,positive,scale]
  congr 1
  field_simp
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

private theorem scaled_dist (x z : MatE d) :
    ‖ofMat (scaled x-scaled z)‖ ≤ √d * ‖x-z‖ := by
  rw [scaled,scaled,← smul_sub,Spectral.norm_scalar,abs_of_nonneg (by positivity)]
  change √d/√2 * ‖ofMat (toMat (x-z))‖ ≤ _
  rw [ofMat_toMat]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity)
    (Real.one_le_sqrt.mpr (by norm_num))) (norm_nonneg _)

private theorem scaled_value (hd : 0 < d) (hg : g ∈ Good d) (hx : CappedUnit x)
    {u : MatE d} (hu : u ∈ Good d) (he : ‖x-target u‖ ≤ 5*t)
    {n : ℕ} (hn : n ≤ 10) :
    |value (shape n) (normalized g) (scaled x) -
      value (shape n) (normalized g) (positive u)| ≤ 800000*t := by
  have ht := (norm_nonneg _).trans he
  have h1 := (normalized_norm hg).trans (by norm_num : (4:ℝ) ≤ 10)
  have h2 : ‖positive u‖ ≤ 10 := (positive_norm u).trans ((normalized_norm hu).trans (by norm_num))
  have h3 : ‖ofMat (scaled x-positive u)‖ ≤ √d * (5*t) := by
    rw [← scaled_target hd]
    exact (scaled_dist _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine (value_difference hd h1 (scaled_bound hd hx) h1 h2 ?_ h3
    _ (shape_length hn)).trans_eq ?_
  · rw [sub_self,show ofMat (0:Mat d) = 0 by rfl,norm_zero]
    exact mul_nonneg (by positivity) ht
  · field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring

private theorem target_close (hd : 0 < d) (hx : CappedUnit x)
    {w : MatE d} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : |‖goePositive d w‖/d - 1/2| ≤ t^2)
    (hpair : (d:ℝ)/2 - 2*t^2*d ≤ ⟪w,x⟫) :
    ‖x-target w‖ ≤ 5*t ∧ ⟪w,x⟫ ≤ (d:ℝ)/2 + t^2*d := by
  have hD : 0 < (d:ℝ) := by positivity
  have hr := (goePositive_residual w).2 x hx.2.1
  rw [inner_sub_left,sub_nonpos] at hr
  have hn : ‖goePositive d w‖/d ≤ 1/2+t^2 := by linarith only [(abs_le.mp hw).2]
  have hpa : 1/2-2*t^2 ≤ ⟪goePositive d w,x⟫/d := by
    rw [le_div_iff₀ hD]; linarith only [hr,hpair]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real,hx.1,target,norm_smul,Real.norm_of_nonneg (by positivity),
      real_inner_comm,real_inner_smul_left]
    have hh := pow_le_pow_left₀ (by positivity) hn 2
    have hv : (t^2)^2 ≤ t^2 := by nlinarith [show t^2 ≤ 1 by nlinarith,sq_nonneg t]
    have he : (2/(d:ℝ)*‖goePositive d w‖)^2 = 4*(‖goePositive d w‖/d)^2 := by ring
    rw [he,show 2/(d:ℝ)*⟪goePositive d w,x⟫ = 2*(⟪goePositive d w,x⟫/d) by ring]
    linarith only [hh,hv,hpa,sq_nonneg t]
  · have hu := real_inner_le_norm (goePositive d w) x
    rw [hx.1,mul_one] at hu
    linarith only [(div_le_iff₀ hD).mp hn,hu,hr]

private theorem combined {D s e u v : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) (hes : s ≤ e*D)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a^2+b^2=1)
    (hu : D*a/2 - s ≤ u) (hv : D*b/2 - e*D ≤ v) :
    D/2-2*e*D ≤ a*u+b*v ∧
    (a*u+b*v ≤ D/2+e*D → a*(u-D*a/2) ≤ 2*e*D) := by
  have hh : D/2 = D*a^2/2+D*b^2/2 := by linarith only [congrArg (fun t => D*t) hab]
  have he' : 0 ≤ e*D := by positivity
  have hx := mul_le_mul_of_nonneg_left ((sub_le_sub_left hes _).trans hu) ha.1
  have hy := mul_le_mul_of_nonneg_left hv hb.1
  have hw := mul_le_of_le_one_left he' hb.2
  constructor
  · linarith only [hh,hx,hy,hw,mul_le_of_le_one_left he' ha.2]
  · intro hz;linarith only [hh,hy,hw,hz]

set_option maxRecDepth 16384 in
private theorem scalar_cost {D L : ℝ} (hD : 0 < D) (hL : 1000000 ≤ L)
    (hLD : L^1400 ≤ √D) (ha : (L^100)⁻¹ ≤ a) :
    L^300 * √D ≤ ((L^550)⁻¹)^2*D ∧
    2*((L^550)⁻¹)^2*D < a*(D/L^600) ∧
    800000*(L^550)⁻¹ + ((L^550)⁻¹)^2 < (L^500)⁻¹ := by
  have h : 1 ≤ L := by linarith
  have h' : 0 < L := by linarith
  have hp : ((L^550)⁻¹)^2 = (L^1100)⁻¹ := by rw [inv_pow,← pow_mul]
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact (mul_le_mul_of_nonneg_right hLD (by positivity)).trans_eq (Real.mul_self_sqrt hD.le)
  · have hm := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ D/L^600)
    have hu : (2:ℝ) < L^400 := lt_of_lt_of_le (by linarith) (le_self_pow₀ h (by decide))
    have he : 2*(L^1100)⁻¹*D < (L^100)⁻¹*(D/L^600) := by
      field_simp
      exact hu
    exact he.trans_le hm
  · have hu : (800001:ℝ) < L^50 := lt_of_lt_of_le (by linarith) (le_self_pow₀ h (by decide))
    have hw : (L^1100)⁻¹ ≤ (L^550)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by decide))
    have hx : 800000*(L^550)⁻¹+(L^1100)⁻¹ ≤ 800001*(L^550)⁻¹ := by linarith only [hw]
    have he : 800001*(L^550)⁻¹ < (L^500)⁻¹ := by
      field_simp
      exact hu
    exact hx.trans_lt he

def supportThreshold (d : ℕ) (a : ℝ) := (d:ℝ)*a/2 - log d ^ 300 * √d

def exceptional (d : ℕ) (a b : ℝ) :=
  {p : MatE d × MatE d | supportThreshold d a ≤ ⟪p.1,p.2⟫ ∧
    ((d:ℝ)*a/2 + d / log (d:ℝ)^600 ≤ ⟪p.1,p.2⟫ ∨
    ∃ n ≤ 10, (log (d:ℝ)^500)⁻¹ ≤
      |value (shape n) (normalized p.1) (scaled p.2) - reference a (-b) n|)}

theorem exceptional_closed (d : ℕ) (a b : ℝ) : IsClosed (exceptional d a b) := by
  have he : exceptional d a b =
      {p : MatE d × MatE d | supportThreshold d a ≤ ⟪p.1,p.2⟫} ∩
      ({p | (d:ℝ)*a/2+d/log (d:ℝ)^600 ≤ ⟪p.1,p.2⟫} ∪
      ⋃ n ∈ Finset.range 11, {p | (log (d:ℝ)^500)⁻¹ ≤
        |value (shape n) (normalized p.1) (scaled p.2) - reference a (-b) n|}) := by
    ext p; simp [exceptional,Nat.lt_succ_iff]
  rw [he]
  refine (isClosed_le continuous_const (continuous_fst.inner continuous_snd)).inter
    ((isClosed_le continuous_const (continuous_fst.inner continuous_snd)).union
      (isClosed_biUnion_finset fun n _ => isClosed_le continuous_const ?_))
  have hn : Continuous (@normalized d) := by
    have ht := continuous_toMat (d:=d);unfold normalized symPart;fun_prop
  have hs := scaled_cont d
  exact (((value_cont d (shape n)).comp ((hn.comp continuous_fst).prodMk
    (hs.comp continuous_snd))).sub continuous_const).abs

set_option maxRecDepth 16384 in
private theorem blocked (hd : 0 < d) (hL : 1000000 ≤ log d) (hLD : log d ^ 1400 ≤ √d)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a^2+b^2=1)
    (hal : (log (d:ℝ)^100)⁻¹ ≤ a) (hbj : √j = (d:ℝ)*b/2)
    (hgy : (g,y) ∈ regular d a b (log (d:ℝ)^1100)⁻¹)
    (hx : CappedUnit x) (he : (g,x) ∈ exceptional d a b) :
    ⟪y,x⟫ ≤ √j - d / log (d:ℝ)^1100 := by
  by_contra! hy
  let t := (log (d:ℝ)^550)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have ht2 : (log (d:ℝ)^1100)⁻¹ = t^2 := by unfold t; rw [inv_pow,← pow_mul]
  have hD : 0 < (d:ℝ) := by positivity
  obtain ⟨hc,hu,hv⟩ := scalar_cost hD hL hLD hal
  rw [hbj,div_eq_inv_mul (d:ℝ) (log (d:ℝ)^1100),ht2] at hy
  have hw : ⟪a • g+b • y,x⟫ = a*⟪g,x⟫+b*⟪y,x⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  obtain ⟨hw1,hw2⟩ := combined hD.le (sq_nonneg t) hc ha hb hab he.1 hy.le
  rw [ht2] at hgy
  obtain ⟨hw3,hw4⟩ := target_close hd hx ht ht'
    (w:=a • g+b • y) hgy.2.2.1 (by rw [hw];exact hw1)
  rcases he.2 with hp|⟨n,hn,hp⟩
  · rw [hw] at hw4
    have he' : (d:ℝ)/log (d:ℝ)^600 ≤ ⟪g,x⟫ - d*a/2 := by
      change (d:ℝ)*a/2 + d/log (d:ℝ)^600 ≤ ⟪g,x⟫ at hp
      linarith only [hp]
    exact hu.not_ge ((mul_le_mul_of_nonneg_left he' ha.1).trans (hw2 hw4))
  · have hb' : |value (shape n) (normalized g) (positive (a • g+b • y)) -
        reference a (-b) n| ≤ t^2 := by
      rw [← turn_back hab g y]
      exact hgy.2.2.2 n hn
    have hx' := scaled_value hd hgy.1 hx hgy.2.1 hw3 hn
    exact hv.not_ge (hp.trans ((abs_sub_le _ _ _).trans (add_le_add hx' hb')))

def first (d j : ℕ) := 2*√((d:ℝ)^2/4-j)/d
def second (d j : ℕ) := 2*√j/(d:ℝ)

def Middle (d j : ℕ) : Prop :=
  (d:ℝ)^2 / log (d:ℝ)^200 ≤ j ∧ (j:ℝ) ≤ (d:ℝ)^2/4 - (d:ℝ)^2/log (d:ℝ)^200

set_option maxRecDepth 4096 in
theorem coefficients (hd : 0 < d) (hL : 0 < log d) (hj : Middle d j) :
    first d j ∈ Icc (0:ℝ) 1 ∧ second d j ∈ Icc (0:ℝ) 1 ∧
    first d j ^2 + second d j ^2 = 1 ∧ (log (d:ℝ)^100)⁻¹ ≤ first d j ∧
    √j = (d:ℝ)*second d j/2 ∧ (j:ℝ) ≤ (d:ℝ)^2 := by
  have hD : 0 < (d:ℝ) := by positivity
  have h0 : (d:ℝ)^2/log (d:ℝ)^200 ≤ (d:ℝ)^2/4-j := by linarith only [hj.2]
  have h : 0 ≤ (d:ℝ)^2/4-j := (by positivity : (0:ℝ) ≤ (d:ℝ)^2/log (d:ℝ)^200).trans h0
  have he : first d j ^2 + second d j ^2 = 1 := by
    rw [first,second,div_pow,div_pow,mul_pow,mul_pow,sq_sqrt h,sq_sqrt (by positivity)]
    field_simp
    ring
  have hh : 0 ≤ first d j := by unfold first;positivity
  have hk : 0 ≤ second d j := by unfold second;positivity
  refine ⟨⟨hh,by nlinarith only [he,sq_nonneg (second d j)]⟩,⟨hk,by nlinarith only [he,sq_nonneg (first d j)]⟩,
    he,?_,?_,by linarith only [h,sq_nonneg (d:ℝ)]⟩
  · have hu : (d:ℝ) / log (d:ℝ)^100 ≤ √((d:ℝ)^2/4-j) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,← pow_mul]
      exact h0
    rw [first,le_div_iff₀ hD,inv_mul_eq_div]
    linarith only [hu,sqrt_nonneg ((d:ℝ)^2/4-j)]
  · rw [second];field_simp

def failure (j : ℕ) {m : ℕ} (v : Offset.Cloud d m) :=
  Prod.mk v ⁻¹' Violation j m (exceptional d (first d j) (second d j))

def rare (d m j : ℕ) :=
  {v : Offset.Cloud d m | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (failure j v)}

/-- Uniform through the middle range of prefixes. The inner and outer
probabilities both decay exponentially.
Paper: Diameter of the capped cone, equation (8). -/
theorem forced_words :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m → Middle d j →
      (pilotLawMeasure d m).real (rare d m j) ≤ exp (-((d:ℝ)/50000)) := by
  filter_upwards [forced,regular_tail 1100,Offset.large_log 1000000,
    Offset.large_sqrt 1400,eventually_gt_atTop (0:ℕ)] with d hf ht hL hLD hd
  intro j m hj hm
  obtain ⟨ha,hb,hab,hal,hbj,hhi⟩ := coefficients hd (by linarith) hm
  refine hf j m hj hm.1 hhi _ _ (exceptional_closed _ _ _) (regular_meas _ _ _ _).compl
    (ht _ _ hab) ?_
  intro g y hg x hx he
  exact blocked hd hL hLD ha hb hab hal hbj (notMem_compl_iff.mp hg) hx he

set_option maxRecDepth 16384 in
theorem outside_failure {m : ℕ} {v : Offset.Cloud d m} (hg : g ∉ failure j v)
    (hx : InSectionCone v j (toMat x)) (hn : ‖x‖ = 1)
    (hs : supportThreshold d (first d j) ≤ ⟪g,x⟫) :
    ⟪g,x⟫ < (d:ℝ)*first d j/2 + d / log (d:ℝ)^600 ∧
    ∀ i ≤ 10, |value (shape i) (normalized g) (scaled x) -
      reference (first d j) (-second d j) i| < (log (d:ℝ)^500)⁻¹ := by
  refine ⟨lt_of_not_ge fun h => hg ⟨x,hn,hx,hs,Or.inl h⟩,?_⟩
  exact fun i hi => lt_of_not_ge fun h => hg ⟨x,hn,hx,hs,Or.inr ⟨i,hi,h⟩⟩

end EllipsoidFitting.CriticalCLT.GOE.Mixed
