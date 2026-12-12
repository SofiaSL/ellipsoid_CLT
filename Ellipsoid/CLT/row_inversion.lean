import Ellipsoid.CLT.late_polynomial
import Ellipsoid.CLT.row_normal_moment
import Ellipsoid.CLT.row_radial_moment

/-! # Shared probe hypotheses for inversion at every level -/

noncomputable section
open Real Set MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {g : MatE d}

namespace PilotWidth

open private PilotWidth.length_range from Ellipsoid.CLT.row_shift
open private PilotWidth.cutoff_size from Ellipsoid.CLT.row_typical
open private PilotWidth.dim_bound from Ellipsoid.CLT.row_tail

structure SampleData (K : SectionCone (MatE d)) (g : MatE d) : Prop where
  dim : (d:ℝ)*log d^126 ≤ K.dimension
  large : 64000 ≤ log d
  dpos : 4 ≤ d
  length : g ∈ lengthWindow K
  symmetric : (toMat (K.proj g)).IsSymm
  test : ∃ v, DirectionData K g v (endpointMatrix K g) (inverseWidth K)

theorem sample_of_powers {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 4 ≤ d) (hp : 64000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hx : g ∈ lengthWindow (prefixCone v l))
    (hg : DirectionalPowers (prefixCone v l) g) (hpw : PurePowers g) :
    SampleData (prefixCone v l) g := by
  let C := prefixCone v l
  let w := ‖C.proj g‖⁻¹ • C.proj g
  let X := endpointMatrix C g
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hn : 0 < ‖C.proj g‖ := (PilotWidth.length_range C hD hL hδ hx).1
  have hw : w ∈ coneDirections C := by
    refine ⟨C.smul_mem _ (C.proj_mem g) _ (by positivity),?_⟩
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hX : X = (d:ℝ) • toMat w := by
    change _ = (d:ℝ) • ‖C.proj g‖⁻¹ • toMat (C.proj g)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have hs := ((mem_prefixCone v l _).mp (C.proj_mem g)).1.isHermitian
  exact ⟨hl,hp,hd,hx,isHermitian_iff_isSymm.mp hs,w,
    scaled_direction hd (by linarith) hl hg hpw hw hX (hs.smul (IsSelfAdjoint.all _))
      (prefix_endpoint_op v l g hn)⟩

namespace SampleData
variable (h : SampleData K g)
include h

theorem parameters :
    0 < K.dimension ∧ log d^2 ≤ d ∧ 0 < cutoffTime K ∧ 0 < ‖K.proj g‖ ∧
    3*log d/4 ≤ probeRadius K g*cutoffTime K ∧ probeRadius K g*cutoffTime K ≤ 2*log d := by
  obtain ⟨v,hv⟩ := h.test
  have hd := hv.dim
  have hp := hv.ppos
  have hδ := lt_of_lt_of_le (by positivity : 0 < (d:ℝ)*log d^126) h.dim
  obtain ⟨hn,hu,hl⟩ := PilotWidth.length_range K hd hp hδ h.length
  obtain ⟨h2,ht,_⟩ := PilotWidth.cutoff_size (by exact_mod_cast hv.hd : 1 ≤ (d:ℝ))
    (by linarith [h.large] : 4 ≤ log d) h.dim (PilotWidth.dim_bound K)
  refine ⟨hδ,h2,ht,hn,?_,hl⟩
  rw [probeRadius,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

theorem deviation_le : |probeDeviation K g| ≤ 1 := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,_,ht,hn,hb,_⟩ := h.parameters
  have h0 := tilt_bound hv.hd (by norm_num : (1:ℝ)^2=1) hδ ht.le le_rfl
  rw [one_mul] at h0
  have hu := hv.variance_small h0
  have he := hv.pos
  have hp := hv.ppos
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold probeRadius;positivity
  have hj := hu.trans (pow_le_pow_left₀ (by positivity) hv.small_six 2)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ cutoffTime K^2/2)] at hj
  rw [probeDeviation,abs_div,abs_of_pos (by positivity : 0 < (probeRadius K g)^2),
    div_le_one (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < cutoffTime K^2)
  have hh : 1 ≤ probeRadius K g*cutoffTime K := by linarith [h.large]
  linarith only [hj,one_le_pow₀ (n := 2) hh]

end SampleData
end PilotWidth
end EllipsoidFitting.CriticalCLT
