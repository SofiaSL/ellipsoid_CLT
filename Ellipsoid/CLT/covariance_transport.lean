import Ellipsoid.CLT.covariance_inputs
import Ellipsoid.CLT.covariance_max
import Ellipsoid.CLT.covariance_replicas

/-! # Covariance along two histories of common cuts

The current cone and the next level may both depend on the old rows.
The fresh-row drift of C+B is the single-cut covariance identity. We
sum its error bounds separately from the martingale fluctuations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Covariance
open PilotWidth CenteredLoss CovarianceCut TighterWindow

variable {d n : ℕ}

/-- One history of cones, with the level of each cut chosen before the row. -/
structure History (d n : ℕ) where
  cone : ℕ → Sample d n → SectionCone (MatE d)
  level : ℕ → Sample d n → ℝ
  past : ∀ k v (i : Fin n), k ≤ i.val → ∀ g, cone k (Function.update v i g) = cone k v
  known : ∀ k v (i : Fin n), k ≤ i.val → ∀ g, level k (Function.update v i g) = level k v

/-- Take the next cut on the active set and freeze after stopping. -/
structure Follows (X : History d n) (A : ℕ → Set (Sample d n)) (j : ℕ) : Prop where
  cut : ∀ (i : Fin n), i.val < j → ∀ v ∈ A i.val, ∀ g,
    X.cone (i.val+1) (Function.update v i g) =
      (X.cone i.val v).cut (Level.rowVector (X.level i.val v) g)
  frozen : ∀ i < j, ∀ v ∉ A i, X.cone (i+1) v = X.cone i v

section SingleStep

variable (X Y : History d n) (A : ℕ → Set (Sample d n)) (c : ℝ)

/-- The predictable covariance of the two dimension losses through cut k.
Paper: Companion Proposition 8.3. -/
def bracketCov (k : ℕ) (v : Sample d n) :=
  ∑ l ∈ range k, (A l).indicator (fun w =>
    covariance (dimensionLoss (X.level l w) (X.cone l w))
      (dimensionLoss (Y.level l w) (Y.cone l w)) (standardPointLaw d)) v

/-- C+B before dividing by d².
Paper: Companion Proposition 8.3. -/
def unscaled (k : ℕ) (v : Sample d n) :=
  probeCov c (X.cone k v) (Y.cone k v) + bracketCov X Y A k v

/-- The process U at correlation c.
Paper: Companion Proposition 8.3. -/
def transport (k : ℕ) (v : Sample d n) := unscaled X Y A c k v / (d:ℝ)^2

variable {X Y A c} {j : ℕ}

private lemma bracketCov_update (X Y : History d n)
    (hp : ∀ l v (i : Fin n), l ≤ i.val → ∀ g, Function.update v i g ∈ A l ↔ v ∈ A l)
    (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) {k : ℕ} (hk : k ≤ i.val + 1) :
    bracketCov X Y A k (Function.update v i g) = bracketCov X Y A k v := by
  refine sum_congr rfl fun l hl => ?_
  have h : l ≤ i.val := Nat.le_of_lt_succ ((mem_range.mp hl).trans_le hk)
  by_cases hv : v ∈ A l
  · rw [indicator_of_mem ((hp l v i h g).mpr hv), indicator_of_mem hv,
      X.known l v i h, Y.known l v i h, X.past l v i h, Y.past l v i h]
  rw [indicator_of_notMem (mt (hp l v i h g).mp hv), indicator_of_notMem hv]

lemma change_row (hx : Follows X A j) (hy : Follows Y A j)
    (h : Adapted (unscaled X Y A c) A) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) (g : Fin d → ℝ) :
    unscaled X Y A c (i.val+1) (Function.update v i g) -
      unscaled X Y A c i.val (Function.update v i g) =
      CovarianceCut.increment c (X.level i.val v) (Y.level i.val v)
        (X.cone i.val v) (Y.cone i.val v) g := by
  unfold CovarianceCut.increment
  rw [h.past _ v i le_rfl, unscaled, unscaled, hx.cut i hi v hv, hy.cut i hi v hv,
    bracketCov_update X Y h.pastA v i g le_rfl, bracketCov, sum_range_succ, indicator_of_mem hv,
    bracketCov]
  ring

/-- Each fresh drift equals the joint loss covariance less the two mixed
covariances. The predictable bracket restores the covariance of the means.
Paper: Companion Proposition 8.3. -/
theorem drift_eq_step (hc : c ∈ Icc (0:ℝ) 1) (hx : Follows X A j) (hy : Follows Y A j)
    (h : Adapted (unscaled X Y A c) A) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) :
    drift (unscaled X Y A c) i.val v =
      step c (X.level i.val v) (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v) := by
  rw [drift, fresh, dite_eq_left i.isLt]
  simp_rw [change_row hx hy h hi hv]
  exact integral_increment hc _ _ _ _

def leading (c : ℝ) (K M : SectionCone (MatE d)) :=
  2 * overlap c K M ^ 2 - 2 * c * (radius M / radius K + radius K / radius M) * overlap c K M

theorem scaled_drift (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : Follows X A j) (hy : Follows Y A j)
    (h : Adapted (unscaled X Y A c) A) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) :
    (d:ℝ)^2 * drift (transport X Y A c) i.val v =
      step c (X.level i.val v) (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v) := by
  have he : drift (transport X Y A c) i.val v =
      drift (unscaled X Y A c) i.val v / (d:ℝ)^2 := by
    simp only [drift, transport, fresh, dite_eq_left i.isLt, ← sub_div, integral_div]
  rw [he, mul_div_cancel₀ _ (by positivity), drift_eq_step hc hx hy h hi hv]

/-- Equation (8.6) with the absolute errors of (8.4) and both instances
of (8.5) kept explicit, so it also controls the bounded initial interval.
Paper: Companion Proposition 8.3. -/
theorem transport_step (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : Follows X A j) (hy : Follows Y A j)
    (h : Adapted (unscaled X Y A c) A) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) :
    |(d:ℝ)^2 * drift (transport X Y A c) i.val v -
      leading c (X.cone i.val v) (Y.cone i.val v)| ≤
      localError c (X.level i.val v) (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v) := by
  rw [scaled_drift hd hc hx hy h hi hv]
  exact step_bound hc _ _ _ _

/-- On the initial interval the two mixed terms need only be bounded.
No asymptotic approximation is used there.
Paper: Companion Proposition 8.3. -/
theorem initial_bound (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : Follows X A j) (hy : Follows Y A j)
    (h : Adapted (unscaled X Y A c) A) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) :
    |(d:ℝ)^2 * drift (transport X Y A c) i.val v| ≤
      |lossCov c (X.level i.val v) (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v)| +
      |mixedLeft c (X.level i.val v) (X.cone i.val v) (Y.cone i.val v)| +
      |mixedRight c (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v)| := by
  rw [scaled_drift hd hc hx hy h hi hv, step_eq hc]
  exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)

end SingleStep

/-- Uniformity of (8.4) and of (8.5) in both orders passes to (8.6) on
the same interval of active histories. A lower cutoff can exclude the
initial rows where only a bounded estimate is available.
Paper: Companion Proposition 8.3. -/
theorem interior_drift {n l j : ℕ → ℕ} {X Y : ∀ d, History d (n d)}
    {A : ∀ d, ℕ → Set (Sample d (n d))} {c : ℝ} {r : ℕ → ℝ}
    (hc : c ∈ Icc (0:ℝ) 1)
    (h : ∀ᶠ d in atTop, Follows (X d) (A d) (j d) ∧ Follows (Y d) (A d) (j d) ∧
      Adapted (unscaled (X d) (Y d) (A d) c) (A d))
    (hr : ∀ᶠ d in atTop, ∀ i : Fin (n d), l d ≤ i.val → i.val < j d → ∀ v ∈ A d i.val,
      localError c ((X d).level i.val v) ((Y d).level i.val v)
        ((X d).cone i.val v) ((Y d).cone i.val v) ≤ r d)
    (hs : Tendsto r atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ i : Fin (n d), l d ≤ i.val → i.val < j d → ∀ v ∈ A d i.val,
      |(d:ℝ)^2 * drift (transport (X d) (Y d) (A d) c) i.val v -
        leading c ((X d).cone i.val v) ((Y d).cone i.val v)| < ε := by
  filter_upwards [h,hr,hs.eventually_lt_const hε,eventually_gt_atTop (0:ℕ)] with d hd he hs' hp
  intro i hl hi v hv
  exact (transport_step hp hc hd.1 hd.2.1 hd.2.2 hi hv).trans_lt ((he i hl hi v hv).trans_lt hs')

/-- Choose an active history in each dimension. It suffices to check
the hypotheses separately for each cone. The resulting error in (8.6)
is uniform in the probe correlation.
Paper: Companion Proposition 8.3, equation (8.6). -/
theorem drift_of_rays {n k j : ℕ → ℕ} {X Y : ∀ d, History d (n d)}
    {A : ∀ d, ℕ → Set (Sample d (n d))} {v : ∀ d, Sample d (n d)}
    {r : ℕ → ℝ} {p : ℝ}
    (h : ∀ᶠ d in atTop, k d < n d ∧ k d < j d ∧ v d ∈ A d (k d) ∧
      Follows (X d) (A d) (j d) ∧ Follows (Y d) (A d) (j d) ∧
      ∀ c ∈ Icc (0:ℝ) 1, Adapted (unscaled (X d) (Y d) (A d) c) (A d))
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (hx : SingleInputs p r (fun d => (X d).level (k d) (v d))
      (fun d => (X d).cone (k d) (v d)))
    (hy : SingleInputs p r (fun d => (Y d).level (k d) (v d))
      (fun d => (Y d).cone (k d) (v d)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ c ∈ Icc (0:ℝ) 1,
      |(d:ℝ)^2 * drift (transport (X d) (Y d) (A d) c) (k d) (v d) -
        leading c ((X d).cone (k d) (v d)) ((Y d).cone (k d) (v d))| < ε := by
  filter_upwards [h, eventually_gt_atTop (0:ℕ),
    single_inputs_uniform hp hr hx hy ε hε] with d hh hd he
  obtain ⟨hn,hk,hv,hX,hY,ha⟩ := hh
  intro c hc
  exact (transport_step (i := ⟨k d,hn⟩) hd hc hX hY (ha c hc) hk hv).trans_lt (he c hc)

/-! ## Uniform control of the martingale -/

section Fluctuations

/-- The two L² loss approximations, with the fourth moments and the
squared conditional mixed covariances in their original units. -/
def Approximation (c a b : ℝ) (K M : SectionCone (MatE d)) (r : ℝ) : Prop :=
  ∃ H T : Joint d → ℝ, MemLp H 2 (jointLaw d) ∧ MemLp T 2 (jointLaw d) ∧
    4 * (cost (standardPointLaw d) (probes d) (leftLoss a K) H
      (fun z => M.energy (mix c z)) (4*M.dimension) +
      cost (standardPointLaw d) (probes d) (rightLoss c b M) T
        (fun z => K.energy z.1) (4*K.dimension)) ≤ r

/-- An alternative way to obtain the mixed-pairing input from the conditional
fourth moments in the proof of (8.4). Average the product of the squared
statistics at two independent probes over the common row. The comparison
constant can be any number since the old energies are centered. -/
def momentCost (F H : Joint d → ℝ) (D k : ℝ) :=
  (∫ p, F p ^ 4 ∂jointLaw d) + 2 * (4 * D) *
    ((∫ p, (F p - H p)^2 ∂jointLaw d) +
      Real.sqrt (∫ z, (replica (standardPointLaw d) H z - k)^2 ∂(probes d).prod (probes d)))

open private CovarianceCut.first_preserving from Ellipsoid.CLT.covariance_cut
open private CovarianceCut.probe_variance from Ellipsoid.CLT.covariance_fluctuation

/-- A fourth moment bound and vanishing errors for the squared statistic
and its conditional product suffice for the fluctuation estimate. This
version does not require differentiating the projection.
Paper: Companion Proposition 8.3. -/
theorem Approximation.of_moments {c a b k l r : ℝ} {K M : SectionCone (MatE d)}
    {H T : Joint d → ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hh : MemLp H 4 (jointLaw d)) (ht : MemLp T 4 (jointLaw d))
    (hb : 4 * (momentCost (leftLoss a K) H M.dimension k +
      momentCost (rightLoss c b M) T K.dimension l) ≤ r) :
    Approximation c a b K M r := by
  have h₁ := mix_preserving (d := d) hc
  have h₂ := CovarianceCut.first_preserving (d := d)
  refine ⟨H,T,hh.mono_exponent (by norm_num),ht.mono_exponent (by norm_num),?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)) hb
  · exact cost_le_replica _ hh ((energy_lp M).comp_measurePreserving h₁)
      (CovarianceCut.probe_variance M h₁) k
  · exact cost_le_replica _ ht ((energy_lp K).comp_measurePreserving h₂)
      (CovarianceCut.probe_variance K h₂) l

/-- A uniform subquadratic error in the mixed-pairing estimate makes
the entire martingale part of U negligible up to the common cutoff.
Paper: Companion Proposition 8.3. -/
theorem transport_max {n j : ℕ → ℕ} {X Y : ∀ d, History d (n d)}
    {A : ∀ d, ℕ → Set (Sample d (n d))} {c B : ℝ} {r : ℕ → ℝ}
    (hc : c ∈ Icc (0:ℝ) 1)
    (hj : ∀ᶠ d in atTop, j d ≤ n d ∧ (j d : ℝ) ≤ B * (d:ℝ)^2)
    (h : ∀ᶠ d in atTop, Follows (X d) (A d) (j d) ∧ Follows (Y d) (A d) (j d) ∧
      Adapted (unscaled (X d) (Y d) (A d) c) (A d))
    (hr : ∀ᶠ d in atTop, 0 ≤ r d ∧ ∀ i < j d, ∀ v ∈ A d i, Approximation c
      ((X d).level i v) ((Y d).level i v) ((X d).cone i v) ((Y d).cone i v) (r d))
    (hs : Tendsto (fun d => r d / (d:ℝ)^2) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ k ≤ j d, ε ≤ |martingale (unscaled (X d) (Y d) (A d) c) (A d) k v /
        (d:ℝ)^2|}) atTop (𝓝 0) := by
  refine martingale_small (U := fun d => unscaled (X d) (Y d) (A d) c)
    (h.mono fun _ hd => hd.2.2) hj ?_ hs ε hε
  filter_upwards [h,hr,hj] with d hd he hn
  refine ⟨he.1, fun i hi v hv => ?_⟩
  obtain ⟨H,T,hh,ht,hb⟩ := he.2 i hi v hv
  have hi' : i < n d := hi.trans_le hn.1
  rw [fresh, dite_eq_left hi']
  simp_rw [change_row hd.1 hd.2.1 hd.2.2 (i := ⟨i,hi'⟩) hi hv]
  exact (increment_second hc _ _ _ _ hh ht).2.trans hb

end Fluctuations

/-! ## One system -/

section One

variable {j m : ℕ} {X : History d n} {A : ℕ → Set (Sample d n)} {v : Sample d n}

private lemma self_cov (K : SectionCone (MatE d)) :
    0 ≤ probeCov 1 K K ∧ probeCov 1 K K ≤ 4 * K.dimension := by
  rw [probeCov_one, covariance_self (energy_lp K).aemeasurable]
  exact ⟨variance_nonneg _ _, K.energy_variance_le⟩

private lemma telescope (hd : 0 < d) (hj : j ≤ n) (hx : Follows X A j)
    (h : Adapted (unscaled X X A 1) A) (hv : ∀ i < j, v ∈ A i)
    (hp : ∀ i < j, 0 < (X.cone i v).dimension) :
    |unscaled X X A 1 j v - probeCov 1 (X.cone 0 v) (X.cone 0 v) +
      2 * j - martingale (unscaled X X A 1) A j v| ≤
      ∑ i ∈ range j, localError 1 (X.level i v) (X.level i v) (X.cone i v) (X.cone i v) := by
  let U := unscaled X X A 1
  have eq : unscaled X X A 1 j v - probeCov 1 (X.cone 0 v) (X.cone 0 v) +
      2 * j - martingale U A j v = ∑ i ∈ range j, (drift U i v + 2) := by
    have he : martingale U A j v =
        ∑ i ∈ range j, (U (i+1) v - U i v - drift U i v) := by
      refine sum_congr rfl fun l hl => ?_
      exact indicator_of_mem (hv _ (mem_range.mp hl)) _
    have h0 : U 0 v = probeCov 1 (X.cone 0 v) (X.cone 0 v) := by
      simp [U, unscaled, bracketCov]
    rw [he, sum_sub_distrib, sum_range_sub (fun k => U k v), h0, sum_add_distrib, sum_const,
      card_range, nsmul_eq_mul]
    change U j v - _ + _ - _ = _
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  have hl' := mem_range.mp hl
  unfold U
  rw [drift_eq_step (c := 1) (by simp) hx hx h (i := ⟨l,hl'.trans_le hj⟩) hl' (hv l hl')]
  exact step_diag_bound _ hd (hp l hl')

private lemma tail_eq (hj : j ≤ m) (hv : ∀ i < m, v ∈ A i) :
    bracketCov X X A m v - bracketCov X X A j v =
      ∑ i ∈ Finset.Ico j m, Var[dimensionLoss (X.level i v) (X.cone i v); standardPointLaw d] := by
  rw [bracketCov, ← sum_range_add_sum_Ico _ hj, bracketCov, add_sub_cancel_left]
  refine sum_congr rfl fun i hi => ?_
  rw [indicator_of_mem (hv i (Finset.mem_Ico.mp hi).2)]
  exact covariance_self (dimensionLoss_lp _ _).aemeasurable

/-- Choose a common interior cutoff j close to ρd². The first sum allows
bounded errors on the initial interval and small errors in the interior.
Only the variances of dimension losses are needed in the tail.
Paper: Companion Proposition 8.3. -/
structure Interior (X : History d n) (A : ℕ → Set (Sample d n)) (j m : ℕ) (ρ δ : ℝ) : Prop where
  before : j ≤ m
  length : m ≤ n
  time : |(j:ℝ) - ρ * (d:ℝ)^2| ≤ δ * (d:ℝ)^2
  cuts : Follows X A j
  adapted : Adapted (unscaled X X A 1) A
  positive : ∀ v, (∀ i < m, v ∈ A i) → ∀ i < j, 0 < (X.cone i v).dimension
  remaining : ∀ v, (∀ i < m, v ∈ A i) → (X.cone j v).dimension ≤ δ * (d:ℝ)^2
  errors : ∀ v, (∀ i < m, v ∈ A i) →
    (∑ i ∈ range j, localError 1 (X.level i v) (X.level i v) (X.cone i v) (X.cone i v)) ≤
      δ * (d:ℝ)^2
  tail : ∀ v, (∀ i < m, v ∈ A i) →
    (∑ i ∈ Finset.Ico j m, Var[dimensionLoss (X.level i v) (X.cone i v); standardPointLaw d]) ≤
      δ * (d:ℝ)^2

theorem Interior.bound {ρ δ : ℝ} (h : Interior X A j m ρ δ) (hd : 0 < d)
    (hv : ∀ i < m, v ∈ A i) (hm : |martingale (unscaled X X A 1) A j v / (d:ℝ)^2| < δ) :
    |bracketCov X X A m v / (d:ℝ)^2 - (probeCov 1 (X.cone 0 v) (X.cone 0 v) / (d:ℝ)^2 -
      2 * ρ)| < 9 * δ := by
  have ht := abs_le.mp ((telescope hd (h.before.trans h.length) h.cuts h.adapted
    (fun i hi => hv i (hi.trans_le h.before)) (h.positive v hv)).trans (h.errors v hv))
  have he := tail_eq (X := X) h.before hv
  have hu := he.le.trans (h.tail v hv)
  have hl := (sum_nonneg (fun _ _ => variance_nonneg _ _)).trans he.ge
  obtain ⟨hc,hc'⟩ := self_cov (X.cone j v)
  have hp : 0 < (d:ℝ)^2 := by positivity
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt] at hm
  rw [sub_sub_eq_add_sub, ← sub_add_eq_add_sub, ← sub_div, div_add' _ _ _ hp.ne',
    abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
  unfold unscaled at ht hm
  constructor <;> linarith only [ht, hl, hu, hc, hc', h.remaining v hv, hm, abs_le.mp h.time]

/-- The diagonal variance formula for any history admitting the interior
estimates. For each tolerance choose the interior cutoff first, then send d
to infinity. No estimate of a mixed covariance is needed in the tail.
Paper: Companion Proposition 8.3. -/
theorem one_system {n m : ℕ → ℕ} {ρ : ℝ} {X : ∀ d, History d (n d)}
    {A : ∀ d, ℕ → Set (Sample d (n d))}
    (hexit : Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ i < m d, v ∉ A d i}) atTop (𝓝 0))
    (h : ∀ δ > 0, ∃ (j : ℕ → ℕ) (r : ℕ → ℝ),
      (∀ᶠ d in atTop, Interior (X d) (A d) (j d) (m d) ρ δ) ∧
      (∀ᶠ d in atTop, 0 ≤ r d ∧ ∀ i < j d, ∀ v ∈ A d i, Approximation 1
        ((X d).level i v) ((X d).level i v) ((X d).cone i v) ((X d).cone i v) (r d)) ∧
      Tendsto (fun d => r d / (d:ℝ)^2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |bracketCov (X d) (X d) (A d) (m d) v / (d:ℝ)^2 -
        (probeCov 1 ((X d).cone 0 v) ((X d).cone 0 v) / (d:ℝ)^2 - 2 * ρ)|}) atTop (𝓝 0) := by
  have hδ : 0 < ε/9 := by positivity
  obtain ⟨j,r,hi,hr,hs⟩ := h _ hδ
  have hj : ∀ᶠ d in atTop, j d ≤ n d ∧ (j d:ℝ) ≤ (ρ + ε/9) * (d:ℝ)^2 := by
    filter_upwards [hi] with d hd
    exact ⟨hd.before.trans hd.length, by linarith only [(abs_le.mp hd.time).2]⟩
  have hu := transport_max (X := X) (Y := X) (c := 1) (by simp) hj
    (hi.mono fun _ hd => ⟨hd.cuts, hd.cuts, hd.adapted⟩) hr hs _ hδ
  have ht := hexit.add hu
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hi, eventually_gt_atTop (0:ℕ)] with d hd hp
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro v hv
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hn
  have hb := hd.bound hp hn.1 (hn.2 (j d) le_rfl)
  rw [show 9 * (ε/9) = ε by ring] at hb
  exact hb.not_ge hv

end One

end EllipsoidFitting.CriticalCLT.Covariance
