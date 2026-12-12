import Ellipsoid.CLT.late_scalar
import Ellipsoid.CLT.mixed_envelope

/-! # From normalized GOE traces to the late scalar test

Each Gaussian letter of a trace word contributes a factor of 1/√2 and
each projection letter contributes √2. This rescaling preserves their
mixed pair and doubles the second moment of the projection.
-/

noncomputable section
open Matrix Real
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral GOE GOE.Mixed

variable {d : ℕ}

private lemma word_scale (A B : Mat d) (a b : ℝ) (w : List Bool) :
    word (a • A) (b • B) w = (a^(w.count true) * b^(w.count false)) • word A B w := by
  induction w with
  | nil => simp [word]
  | cons c w ih =>
    cases c <;> simp [word,ih,smul_smul,pow_succ]
      <;> congr 1 <;> ring

private lemma rescale (A B : Mat d) :
    measured ((√2)⁻¹ • A) (√2 • B) = scaledWords (measured A B) ∧
      ordinary ((√2)⁻¹ • A) = scaledPure (ordinary A) := by
  constructor
  · funext n
    rw [measured,value,word_scale,trace_smul,smul_eq_mul,inv_pow,scaledWords,measured,value]
    push_cast
    ring
  · funext n
    rw [ordinary,_root_.smul_pow,trace_smul,smul_eq_mul,inv_pow,scaledPure,ordinary]
    push_cast
    ring

/-- The probes in the signed integral and the normalized late trace bounds
are the same two matrices after rescaling. The exact pair and projection
moments are inherited from the projection identities. -/
theorem trace_rescale {K : SectionCone (MatE d)} {g : MatE d} (h : ContourData K g) :
    let G := symPart (toMat g)
    let X := endpointMatrix K g
    let M := measured (normalized g) (scaled (unitProj K g))
    let P := ordinary (normalized g)
    measured (traceMatrix G) (traceMatrix X) = scaledWords M ∧
      ordinary (traceMatrix G) = scaledPure P ∧ M 1 = (probeRadius K g:ℂ) ∧ M 4 = 1/2 := by
  intro G X M P
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.dpos
  have hn := h.parameters.2.2.2.1
  have hg : traceMatrix G = (√2)⁻¹ • normalized g := by
    rw [traceMatrix,normalized,smul_smul]
    unfold G
    congr 1
    field_simp
  have hx : traceMatrix X = √2 • scaled (unitProj K g) := by
    rw [traceMatrix,scaled,unitProj,show toMat (‖K.proj g‖⁻¹ • K.proj g) =
      ‖K.proj g‖⁻¹ • toMat (K.proj g) by rfl]
    unfold X endpointMatrix
    simp only [smul_smul]
    congr 1
    field_simp
    rw [sq_sqrt (by positivity)]
  have hw := rescale (normalized g) (scaled (unitProj K g))
  rw [← hg,← hx] at hw
  refine ⟨hw.1,hw.2,?_⟩
  have hp := measured_endpoint K g hd h.symmetric hn
  change measured (traceMatrix G) (traceMatrix X) 1 = (probeRadius K g:ℂ) ∧
    measured (traceMatrix G) (traceMatrix X) 4 = 1 at hp
  rw [hw.1] at hp
  have hz : (√2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2:ℝ) ≠ 0)
  have h2 : (√2:ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  change (√2:ℂ)^1 * M 1 / (√2:ℂ)^1 = _ ∧ (√2:ℂ)^2 * M 4 / (√2:ℂ)^0 = 1 at hp
  rw [pow_one,mul_div_cancel_left₀ _ hz,h2,pow_zero,div_one] at hp
  exact ⟨hp.1,by linear_combination hp.2 / 2⟩

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
