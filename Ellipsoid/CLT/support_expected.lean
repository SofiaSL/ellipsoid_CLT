import Ellipsoid.CLT.support_mesh

/-!
# Mean comparison at the binned light weights
-/
noncomputable section
open Real Finset MeasureTheory
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
variable {m d : ℕ}

/-- Mean support lower bound for a fixed light direction, as in equation (8). -/
def MeanBound (T : Set (MatE d)) (D K a h : ℝ) (s : Finset (Fin m)) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i ∉ s, w i = 0) → (∑ i, w i^2 = 1) → (∀ i, |√d * w i| ≤ 8*a) →
    √D * (1 - K * SupportAlignment.loss (2*a) h (√d) w) ≤
      ∫ v, support T (sampleMatrix w (1-4/(d:ℝ)) v) ∂pilotLawMeasure d m

theorem sample_scale (w : Fin m → ℝ) (a c : ℝ) (v : Fin m → Fin d → ℝ) :
    sampleMatrix (a • w) c v = a • sampleMatrix w c v := by
  unfold sampleMatrix
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul]

theorem MeanBound.homogeneous {T : Set (MatE d)} {s : Finset (Fin m)} {D K a h : ℝ}
    (hm : MeanBound T D K a h s) (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T)
    (w : Fin m → ℝ) (hs : ∀ i ∉ s, w i = 0) (hl : 0 < length w)
    (hw : ∀ i, |√d * direction w i| ≤ 8*a) :
    length w * (√D * (1 - K * loss (2*a) h (√d) (direction w))) ≤
      ∫ v, support T (sampleMatrix w (1-4/(d:ℝ)) v) ∂pilotLawMeasure d m := by
  have he : length w • direction w = w := by
    ext i; simp only [Pi.smul_apply,smul_eq_mul,direction]; field_simp
  have h₁ := hm (direction w) (fun i hi => by simp [direction,hs i hi]) (normed w hl) hw
  apply (mul_le_mul_of_nonneg_left h₁ hl.le).trans
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [← support_scale hT hz _ hl.le,← sample_scale,he]))

private theorem price {L M B h x y K V : ℝ}
    (hl : 1/4 ≤ L) (_hm : 0 ≤ M) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hx : h^2 ≤ x) (hy : 0 ≤ y) (hc : y ≤ 128*x) (he : |L-M| ≤ 3*h^2)
    (hv : 0 ≤ V) (hv' : M*(B*(1-K*y)) ≤ V) :
    L*B*(1-(12+128*K)*x) ≤ V := by
  have hl' : 0 ≤ L := by linarith
  have hx' : 0 ≤ x := (sq_nonneg _).trans hx
  by_cases hh : 0 ≤ 1-K*y
  · have hm' : L - 12*L*x ≤ M := by nlinarith [(abs_le.mp he).2]
    have hp : L*(1-(12+128*K)*x) ≤ M*(1-K*y) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hm' hh)
      have h1 : 0 ≤ L*x := mul_nonneg hl' hx'
      linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hl' hk),mul_nonneg h1 (mul_nonneg hk hy)]
    linarith only [mul_le_mul_of_nonneg_right hp hb,hv']
  · have h1 : 1-(12+128*K)*x ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hc hk]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl' hb) h1).trans hv

lemma loss_floor (a h R : ℝ) (ha : 0 ≤ a) (x : Fin m → ℝ) : h^2 ≤ loss a h R x := by
  have hp : 0 ≤ fourth R x := by unfold fourth; positivity
  exact le_add_of_nonneg_left (by positivity)

theorem Rounded.mean {T : Set (MatE d)} {s : Finset (Fin m)} {D K a : ℝ}
    {x w z : Fin m → ℝ} {b : Fin m → labels d} (h : Rounded s d a x w z b)
    (hm : MeanBound T D K a (unitScale d) s) (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T)
    (hk : 0 ≤ K) (hd : 0 < d) (ha : 0 < a) (ha' : 8*a ≤ 1)
    (hu : unitScale d ≤ 1/24) (hl : 1/4 ≤ lightLength d a x) :
    lightLength d a x * √D * (1-(12+128*K)*loss (2*a) (unitScale d) (√d) (lightDirection d a x)) ≤
      ∫ v, support T (sampleMatrix (binMean b w) (1-4/(d:ℝ)) v) ∂pilotLawMeasure d m := by
  have huv : 0 ≤ unitScale d := by unfold unitScale; positivity
  have hx (i) : |√d * (-(light (a/√d) x)) i| ≤ a := by
    rw [Pi.neg_apply,mul_neg,abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
    apply (le_div_iff₀ (by positivity)).mp
    unfold light; split
    · rw [abs_zero]; positivity
    · linarith
  have hl' : 1/4 ≤ length (-light (a/√d) x) := by rw [length_neg]; exact hl
  obtain ⟨h1,h2,h3,h4⟩ := change_direction ha.le ha' huv (by linarith) hx h.small hl'
    (by positivity) (by nlinarith) h.error
  rw [length_neg] at h2
  rw [direction_neg,loss_neg] at h4
  apply price hl (length_nonneg _) (sqrt_nonneg _) hk (loss_floor _ _ _ (by positivity) _)
    ((sq_nonneg _).trans (loss_floor _ _ _ (by positivity) _)) h4 h2
  · exact integral_nonneg fun v => (support_bounds hT hz _).1
  · exact hm.homogeneous hT hz _ h.vanish (by linarith) h3

end EllipsoidFitting.CriticalCLT.Spectral
