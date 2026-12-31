import Ellipsoid.CLT.covariance_speed_bound
import Ellipsoid.CLT.covariance_original
import Ellipsoid.CLT.covariance_shifted
import Ellipsoid.CLT.covariance_ray_tail
import Ellipsoid.CLT.covariance_decay

/-! # Pairing the loss with an old energy

The translated integral contributes b²/2. The original ray contributes
2bq − b²/2. The two quadratic terms cancel before taking limits. We also
bound the pairing near time zero without using the local expansion of the
speed or the energy difference.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open PilotWidth.Radial (noise)

variable {d : ℕ} {K M : SectionCone (MatE d)} {a b c r u p R T C δ ε : ℝ}

/-! ## The interior ray expansion -/

/-- The ray expansion on the good probes and the exceptional-probe error.
The constant absorbs the drift since the old energy is centered. Near
zero ε may stay bounded. In the interior it tends to zero.
Paper: Companion Section 8.1, equation (8.2). -/
def RayWindow (c a T ε : ℝ) (K M : SectionCone (MatE d)) : Prop :=
  ∃ (S : Set (MatE d)) (m : ℝ), MeasurableSet S ∧
    (∀ x ∈ S, K.dimension / 2 ≤ K.energy x) ∧
    (∀ x ∈ S, |noise x| ≤ ε * (d:ℝ)^2) ∧
    (∀ x ∈ S, |2 * rayJ a K T x - m - noise x / (4 * K.energy x)| ≤ ε / d) ∧
    badPair c K M (fun x => 2 * rayJ a K T x) m S ≤ ε

def windowError (p ε : ℝ) := 2 * (ε + ε / p^3) + ε

private lemma window_scale {D x y : ℝ}
    (hd : 0 < D) (hp : 0 < p) (he : 0 ≤ ε)
    (hx : p * D ≤ Real.sqrt x) (hy : Real.sqrt y ≤ D) :
    (ε / D + ε * D^2 * Real.sqrt x / x^2) * (2 * Real.sqrt y) ≤ 2 * (ε + ε/p^3) := by
  have hs := (mul_pos hp hd).trans_le hx
  have hx' := Real.sqrt_pos.mp hs
  have h : ε * D^2 * Real.sqrt x / x^2 = ε * D^2 / (Real.sqrt x)^3 := by
    have h4 : (Real.sqrt x)^4 = x^2 := by
      rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx'.le]
    field_simp
    rw [h4]
  rw [h]
  refine le_trans (b := (ε / D + ε * D^2 / (p * D)^3) * (2 * D)) ?_ (le_of_eq ?_)
  · gcongr
  field_simp

/-- The translated contribution after replacing the denominator by Dᵢ.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem shifted_estimate (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : Regular r a K) (hy : Regular r b M) (hp : 0 < p)
    (hk : p ≤ radius K) (hT : 0 ≤ T) (he : 0 ≤ ε) (hw : RayWindow c a T ε K M) :
    |shiftedPair c a T K M - ratio c K M ^ 2 / 2| ≤ windowError p ε := by
  obtain ⟨S,m,hS,hq,hn,hj,hb⟩ := hw
  refine (shifted_pair_window (F := fun x => 2 * rayJ a K T x) hd hc K M hx.dim hy.sym
    (shiftedPair_integrable hc a K M hT) hS he (by positivity : 0 ≤ ε * (d:ℝ)^2)
    hq hn hj).trans (add_le_add ?_ hb)
  have hd' : 0 < (d:ℝ) := by positivity
  exact window_scale hd' hp he ((le_div_iff₀ hd').mp hk) (sqrt_dimension_le M)

/-! ## Splitting the two rays at a fixed time -/

/-- Tail estimates at the cutoff and along the ray.
Paper: Companion Lemma 8.2. -/
structure RayTails (a T C u δ : ℝ) (K : SectionCone (MatE d)) : Prop where
  cutoff : Level.escapeProbability a K T ≤ C / (d:ℝ)^9
  escape : ∀ t ∈ Ioc 0 T, Level.escapeProbability a K t ≤ Real.exp (-u*t) + δ^2

private lemma combine_pair {x y z w B q e f g h : ℝ}
    (hx : |x - B^2/2| ≤ e) (hy : |y - z| ≤ f)
    (hz : |z - (2*B*q - B^2/2)| ≤ g) (hw : |w| ≤ h) :
    |x + y + w - 2*B*q| ≤ e + f + g + h := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx, abs_le.mp hy, abs_le.mp hz, abs_le.mp hw]

def tailConstant : ℝ := 300000

private lemma tail_bound (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) (hRT : R ≤ T)
    (hs : RayTails a T C u δ K) :
    |originalPair c a T K M - originalPair c a R K M| ≤
      tailIntegral tailConstant u δ R T :=
  originalPair_tail hc a K M hR hRT (by unfold tailConstant; norm_num)
    (fun _ ht _ hσ => rayDifference_second hd hr hx hy hc (hR.trans ht.1.le) hσ)
    (fun t ht => hs.escape t ⟨hR.trans_lt ht.1,ht.2⟩)

/-- Finite-dimensional form of (8.5). R is fixed first and the full ray
is cut off at T. The two b²/2 terms have already canceled.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem mixed_estimate (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1)
    (hp : 0 < p) (hk : p ≤ radius K) (hm : p ≤ radius M)
    (hR : 0 < R) (hRT : R ≤ T) (he : 0 ≤ ε) (hw : RayWindow c a T ε K M)
    (hs : RayTails a T C u δ K) :
    |mixedLeft c a K M - 2 * ratio c K M * overlap c K M| ≤
      windowError p ε + tailIntegral tailConstant u δ R T +
      (compactCost c a b R K M + momentRemainder p r R) + 11 * Real.sqrt (C / (d:ℝ)) := by
  have ht := hR.le.trans hRT
  rw [mixedLeft_ray hc a K M ht]
  exact combine_pair (shifted_estimate hd hc hx hy hp hk ht he hw)
    (tail_bound hd hr hx hy hc hR.le hRT hs) (original_compact hd hr hx hy hc hR hp hk hm)
    (missedPair_bound hc a K M hd ht hs.cutoff)

/-- Near zero, integrate the absolute bound from time zero. No quadratic
approximation on a compact interval is needed here.
Paper: Companion Lemma 8.2, near zero. -/
theorem mixed_bounded (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hp : 0 < p) (hk : p ≤ radius K)
    (hu : 0 < u) (ht : 0 ≤ T) (he : 0 ≤ ε) (hw : RayWindow c a T ε K M)
    (hs : RayTails a T C u δ K) :
    |mixedLeft c a K M| ≤ windowError p ε + (1/p)^2/2 +
      4*tailConstant*(exponentialTail (u/2) 0 + |δ| * (T + T^3/3)) +
        11 * Real.sqrt (C / (d:ℝ)) := by
  have hz := (tail_bound hd hr hx hy hc le_rfl ht hs).trans
    (rayTail_integral_le δ le_rfl ht (by unfold tailConstant; norm_num) hu)
  rw [show originalPair c a 0 K M = 0 by simp [originalPair], sub_zero] at hz
  have hi := (abs_le.mp (shifted_estimate hd hc hx hy hp hk ht he hw))
  have hj := pow_le_pow_left₀ (abs_nonneg _) (ratio_bound (M := M) hd hc hp hk) 2
  rw [sq_abs] at hj
  rw [mixedLeft_ray hc a K M ht]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hz))
    (missedPair_bound hc a K M hd ht hs.cutoff))
  rw [abs_le]
  constructor <;> linarith only [hi, hj, sq_nonneg (ratio c K M)]

end EllipsoidFitting.CriticalCLT.CovarianceCut
