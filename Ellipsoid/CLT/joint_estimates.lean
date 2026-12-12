import Ellipsoid.CLT.joint_scalar
import Ellipsoid.CLT.level_free_drift
import Ellipsoid.CLT.level_free_late
import Ellipsoid.CLT.level_free_middle

/-! # Summable bias errors for the two types of section -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (offset band cutoffTime inverseWidth)
open PilotWidth.Shift (D D_mono Regime regime)
variable {l : ℕ}

lemma Stage.regular {v : Offset.Cloud d m} (h : Stage d j l) (hv : Regular a v l) :
    Regime d (log d) (cone a v l).dimension (D d l) :=
  regime h.hd h.highLog h.reserve hv.banded

theorem capControl (a : ℝ) : CapControl a := by
  filter_upwards [tail_est a,bias_bound a,truncation a,refined a,middle_polynomial a,
    late_scalar a] with d ht hb hu hr hm hl
  intro m j l v h hv
  let K := cone a v l
  let I := ∫ g, loss a K (cutoffTime K) g ∂standardPointLaw d
  have hK := h.regular hv
  have hδ : 0 < K.dimension := hK.dpos
  have hp := h.pos
  have hw := hK.width
  have hc : |Mean a K - (1 - 2*I)| ≤ 4/(d:ℝ)^6 :=
    inc_mean h.toLarge (ht (history a v) l hw)
  apply h.bound (TypicalWindow a K) K hK.between.1 hw
  · have h1 : |1-2*I| ≤ log d^60*d/K.dimension := (hu (history a v) l hw).1
    change |Mean a K - bias a d| ≤ _
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp hb
    have h4 := abs_le.mp hc
    rw [abs_le]
    rw [show 2*log d^60*d/K.dimension = 2*(log d^60*d/K.dimension) by ring]
    constructor <;> linarith
  · intro B hB hgap
    have h1 : |I - (1/2 + Level.drift a/d)| ≤
        log d^2*B/d + log d^21*(inverseWidth K)^3 := hr (history a v) l hw B hB hgap
    have h2 : log d^21*(inverseWidth K)^3 ≤ log d^60*(inverseWidth K)^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide))
        (by unfold inverseWidth;positivity)
    change |Mean a K - bias a d| ≤ _
    rw [bias,abs_le]
    rw [abs_le] at hc h1
    rw [show -2*Level.drift a/d = -2*(Level.drift a/d) by ring]
    constructor <;> linarith
  · intro hmid
    exact (hm hmid v (hv.mid hmid) hv.banded).window (by positivity)
  · intro hlate
    exact hl hlate v (hv.late hlate).1 hv.banded hw (hv.late hlate).2

theorem freeControl (a : ℝ) : FreeControl a := by
  have hh : ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Offset.Cloud d m),
      (d:ℝ)*log d^900 ≤ D d l → Free.Band a v l →
      let K := free a v l
      Mean a K ≤ 2*log d^60*d/K.dimension + 4/(d:ℝ)^6 ∧
      ∀ B : ℝ, 0 ≤ B → TypicalWindow a K B →
        Mean a K ≤ bias a d + 4*(log d^2*B/d + log d^60*(inverseWidth K)^3) + 4/(d:ℝ)^6 :=
    Free.driftEstimate a
  filter_upwards [hh,bias_bound a,Free.middle_polynomial a,Free.late_scalar a,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop a),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 4)]
    with d hd hb hm hl ha h4
  intro m j l v h hv hv' hx
  have hw := Free.widths h4 ha h.highLog h.reserve hv'
  obtain ⟨h1,h2⟩ := hd l v h.reserve hv'
  rw [← sub_le_iff_le_add']
  apply h.bound (TypicalWindow a (free a v l)) (free a v l) hw.between.1 (hw.reg.width.trans hw.order)
  · linarith [(abs_le.mp hb).1]
  · intro B hB hg
    linarith [h2 B hB hg]
  · intro hmid
    exact (hm hmid v (hv.mid hmid) hv' h.reserve).window (by positivity)
  · intro hlate
    exact hl hlate v (hv.late hlate).1 hv' h.reserve (hx hlate)

end EllipsoidFitting.CriticalCLT.Level.Joint
