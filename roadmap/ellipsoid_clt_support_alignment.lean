import roadmap.ellipsoid_clt_last_block

/-!
# Signed moment control for the final block

Alignment with the negative residual direction controls the signed cubic
and the quartic of a flat test vector. Flatness also bounds the square
of the signed cubic by a small multiple of its absolute value.
-/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
namespace SupportAlignment

variable {m d : ℕ}

def cubic (R : ℝ) (x : Fin m → ℝ) := ∑ i, R * x i ^ 3
def fourth (R : ℝ) (x : Fin m → ℝ) := ∑ i, R ^ 2 * x i ^ 4
def gap (x y : Fin m → ℝ) := ∑ i, (y i - x i)^2

private theorem pointwise {R x y : ℝ} (hx : |R*x| ≤ 1) (hy : |R*y| ≤ 1) :
    |R*y^3 - R*x^3| ≤ 2*(R^2*x^4) + 5*(y-x)^2 ∧
    R^2*y^4 ≤ 2*(R^2*x^4) + 8*(y-x)^2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have hl : -3 * (y-x)^2 ≤ (R*y+2*(R*x)) * (y-x)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hu : (R*y+2*(R*x)) * (y-x)^2 ≤ 3 * (y-x)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hs : ((R*y+R*x)*(y-x))^2 ≤ 4 * (y-x)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [show -2 ≤ R*y+R*x by linarith, show R*y+R*x ≤ 2 by linarith]
  constructor
  · apply abs_le.mpr
    constructor
    · linarith only [hl, sq_nonneg (R*x^2), sq_nonneg (y-x), sq_nonneg (R*x^2+(y-x))]
    · linarith only [hu, sq_nonneg (R*x^2), sq_nonneg (y-x), sq_nonneg (R*x^2-(y-x))]
  · linarith only [hs, sq_nonneg (R*y^2-2*(R*x^2))]

/-- The loss from aligning the light coordinates is quadratic in distance.
The signed cubic of the residual is allowed to be much smaller than its
absolute third moment.
Paper: Completing a narrow pilot cone, Section 5. -/
theorem moment_bounds {R a h M : ℝ} {x y : Fin m → ℝ}
    (ha : 2*a ≤ 1) (hh : 0 ≤ h) (hM : 1 ≤ M)
    (hx : ∀ i, |R*x i| ≤ 2*a) (hy : ∀ i, |R*y i| ≤ 2*a)
    (hu : ∑ i, y i ^ 2 = 1) (hc : |cubic R x| ≤ h) (hp : fourth R x ≤ M*h) :
    |cubic R y| ≤ 2*a ∧ |cubic R y| ≤ 3*(M*h) + 5*gap x y ∧
    fourth R y ≤ 2*(M*h) + 8*gap x y := by
  have he (i) := pointwise ((hx i).trans ha) ((hy i).trans ha)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, |R*y i^3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2*a*y i^2 := Finset.sum_le_sum fun i _ => by
        rw [show R*y i^3 = (R*y i)*y i^2 by ring, abs_mul, abs_of_nonneg (sq_nonneg (y i))]
        exact mul_le_mul_of_nonneg_right (hy i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hu, mul_one]
  · have hb : |cubic R y - cubic R x| ≤ 2*fourth R x + 5*gap x y := by
      unfold cubic fourth gap
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (he i).1)
    linarith [abs_sub_abs_le_abs_sub (cubic R y) (cubic R x), le_mul_of_one_le_left hh hM]
  · have hb : fourth R y ≤ 2*fourth R x + 8*gap x y := by
      unfold fourth gap
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (he i).2
    linarith

def loss (a h R : ℝ) (y : Fin m → ℝ) :=
  a*(|cubic R y| + fourth R y) + 2*a*fourth R y + cubic R y ^ 2 + h^2

theorem loss_bound {R a h M : ℝ} {x y : Fin m → ℝ}
    (ha : 2*a ≤ 1) (hh : 0 ≤ h) (hha : h ≤ a) (hM : 1 ≤ M)
    (hx : ∀ i, |R*x i| ≤ 2*a) (hy : ∀ i, |R*y i| ≤ 2*a)
    (hu : ∑ i, y i ^ 2 = 1) (hc : |cubic R x| ≤ h) (hp : fourth R x ≤ M*h) :
    loss a h R y ≤ 40*a*M*(h + gap x y) := by
  obtain ⟨h1,h2,h3⟩ := moment_bounds ha hh hM hx hy hu hc hp
  have hg : 0 ≤ gap x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha0 := hh.trans hha
  have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (cubic R y))
  rw [← sq, sq_abs] at h4
  unfold loss
  linarith only [h4, mul_le_mul_of_nonneg_left h2 ha0, mul_le_mul_of_nonneg_left h3 ha0,
    mul_le_mul_of_nonneg_right hha hh, mul_le_mul_of_nonneg_right hM (mul_nonneg ha0 hh),
    mul_le_mul_of_nonneg_right hM (mul_nonneg ha0 hg), mul_nonneg ha0 hh, mul_nonneg ha0 hg]

/-! ## Putting together the two support bounds -/

theorem unit_gap {x y : Fin m → ℝ} (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    gap x y = 2 - 2 * (x ⬝ᵥ y) ∧ gap x y ≤ 4 := by
  have he : gap x y = 2 - 2 * (x ⬝ᵥ y) := by
    simp only [gap, dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hx, hy, mul_assoc, mul_comm (y _) (x _), ← Finset.mul_sum]
    ring
  have h : 0 ≤ ∑ i, (x i+y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, Finset.sum_add_distrib, hx, hy, mul_assoc, ← Finset.mul_sum] at h
  refine ⟨he, ?_⟩
  rw [he, dotProduct]
  linarith

private theorem margin {s g u B : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hg : 0 ≤ g) (hg4 : g ≤ 4)
    (hu : u ≤ g/8 + s/12) (hB : 1 + s/3 ≤ B) :
    1 - g/2 + s/12 < B * (1-u) := by
  have hpos : 0 ≤ 1-u := by linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hB hpos)
  nlinarith [mul_le_mul_of_nonneg_left hu hs.le, mul_le_mul_of_nonneg_right hs1 hg,
    mul_le_mul_of_nonneg_left hs1 hs.le]

/-- The support in the direction opposite a proposed separating weight.
On the trace-one slice this is a negative multiple of the separator score. -/
def response (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (X : Mat d) : ℝ :=
  -(∑ i, w i * (v i ⬝ᵥ (X *ᵥ v i) - (1-4/(d:ℝ))*X.trace)) / Real.sqrt 2

private theorem normalize {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ} {X : Mat d}
    (hx : InSectionCone v (pilotCount d m) X) (hp : 0 < response v w X) :
    ∃ Y, InSectionCone v (pilotCount d m) Y ∧ Y.trace = 1 ∧ lastScore v w Y < 0 := by
  unfold response at hp
  have hn := neg_pos.mp ((lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mp hp
    |> fun h => by rwa [zero_mul] at h)
  have hx0 : X ≠ 0 := by rintro rfl; simp at hn
  have ht : 0 < X.trace :=
    lt_of_le_of_ne hx.1.trace_nonneg (Ne.symm (mt hx.1.trace_eq_zero_iff.mp hx0))
  have hi := inv_pos.mpr ht
  have he : (X.trace⁻¹ • X).trace = 1 := by simp [Matrix.trace_smul, ht.ne']
  refine ⟨X.trace⁻¹ • X, ⟨hx.1.smul hi.le, ?_, ?_⟩, he, ?_⟩
  · have h := hx.2.1.smul hi.le
    rw [smul_sub, smul_smul, mul_left_comm, inv_mul_cancel₀ ht.ne',
      smul_comm X.trace⁻¹ (d : ℝ)] at h
    rwa [he]
  · intro i h
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hx.2.2 i h, mul_left_comm,
      inv_mul_cancel₀ ht.ne', he]
  · apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg hi hn)
    rw [lastScore, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm X.trace⁻¹, mul_sub X.trace⁻¹,
      mul_left_comm X.trace⁻¹ _ X.trace, inv_mul_cancel₀ ht.ne', mul_one]

/-- A simultaneous support and pairing estimate before absorbing angular losses.
Here x is the negative residual direction, y the normalized light coefficients,
S the product of their unnormalized length and the square root of the block size.
Paper: Completing a narrow pilot cone, equations (9) and (10). -/
def FlatBounds (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (ε M K a : ℝ) : Prop :=
  let h := (d : ℝ) / lastBlockSize d
  let R := Real.sqrt d
  ∃ (x y : Fin m → ℝ) (S : ℝ) (X₀ X : Mat d),
    0 < S ∧ (∑ i, x i^2) = 1 ∧ (∑ i, y i^2) = 1 ∧
    (∀ i, |R*x i| ≤ 2*a) ∧ (∀ i, |R*y i| ≤ 2*a) ∧
    |cubic R x| ≤ h ∧ fourth R x ≤ M*h ∧
    InSectionCone v (pilotCount d m) X ∧
    -(response v w X₀) / S ≤ x ⬝ᵥ y + ε*h/24 ∧
    Real.sqrt (pilotDimension v / lastBlockSize d) * (1 - K * loss a h R y) - ε*h/24 ≤
      (response v w X - response v w X₀) / S

theorem support_of_flat {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ} {ε M K a : ℝ}
    (hM : 1 ≤ M) (hK : 0 < K) (ha : 2*a ≤ 1)
    (hc : K*(40*a*M) ≤ min (1/8) (ε/12))
    (hh : (d:ℝ) / lastBlockSize d ≤ a)
    (hs : 0 < ε*((d:ℝ) / lastBlockSize d)) (hs1 : ε*((d:ℝ) / lastBlockSize d) ≤ 1)
    (hv : v ∈ pilotSurplus d m ε) (hb : FlatBounds v w ε M K a) :
    ∃ X, InSectionCone v (pilotCount d m) X ∧ X.trace = 1 ∧ lastScore v w X < 0 := by
  let h := (d:ℝ) / lastBlockSize d
  have hn : 0 ≤ h := by unfold h; positivity
  obtain ⟨x,y,S,X₀,X,hS,hx,hy,hfx,hfy,h3,h4,hX,hp,hl⟩ := hb
  have hg := unit_gap hx hy
  have hg0 : 0 ≤ gap x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : K * loss a h (Real.sqrt d) y ≤ gap x y / 8 + ε*h/12 := by
    apply (mul_le_mul_of_nonneg_left (loss_bound ha hn hh hM hfx hfy hy h3 h4) hK.le).trans
    obtain ⟨c₁,c₂⟩ := le_min_iff.mp hc
    linarith only [mul_le_mul_of_nonneg_right c₁ hg0, mul_le_mul_of_nonneg_right c₂ hn]
  have hr : 0 < (lastBlockSize d:ℝ) := by
    by_contra! hh'
    have hz := le_antisymm hh' (Nat.cast_nonneg _)
    simp [hz] at hs
  have hsqrt : 1+ε*h/3 ≤ Real.sqrt (pilotDimension v / lastBlockSize d) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans (b := 1 + ε*h)
    · change 0 < ε*h at hs
      change ε*h ≤ 1 at hs1
      nlinarith [mul_le_mul_of_nonneg_right hs1 hs.le]
    · rw [show 1 + ε*h = (lastBlockSize d + ε*d)/(lastBlockSize d:ℝ) by
            unfold h; field_simp]
      exact div_le_div_of_nonneg_right hv hr.le
  have hm := margin hs hs1 hg0 hg.2 he hsqrt
  rw [hg.1] at hm
  apply normalize hX
  have hh' : -(response v w X₀) / S < (response v w X - response v w X₀) / S := by
    dsimp [h] at hm
    linarith only [hm, hl, hp]
  linarith only [(div_lt_div_iff_of_pos_right hS).mp hh']

theorem block_ratio : Tendsto (fun d : ℕ => (lastBlockSize d : ℝ)/d) atTop atTop := by
  have hl := (tendsto_pow_atTop (by decide : (1000:ℕ) ≠ 0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hl.eventually_ge_atTop (b+1), eventually_ge_atTop (1:ℕ)] with d hb hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  change b+1 ≤ Real.log (d:ℝ)^1000 at hb
  rw [le_div_iff₀ (by linarith : (0:ℝ) < d)]
  unfold lastBlockSize
  linarith [Nat.lt_floor_add_one ((d:ℝ)*Real.log (d:ℝ)^1000),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)]

end SupportAlignment

open SupportAlignment

/-- The constants controlling the fourth moment and the support loss can
depend on the surplus and the bulk bound, but must be uniform as a shrinks. -/
def FlatSupportEstimate (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∃ M K : ℝ, 1 ≤ M ∧ 0 < K ∧
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Tendsto (fun d =>
      (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
        {v | v ∈ pilotSurplus d (m d) ε ∧ ∃ w, RegularWeight d C a w ∧
          ¬ FlatBounds v w ε M K a}) atTop (𝓝 0)

/-- The two simultaneous estimates at a sufficiently small fixed cutoff
rule out every regular separator on a pilot surplus.
Paper: Completing a narrow pilot cone, Section 5. -/
theorem pilotSupport_of_flat {m : ℕ → ℕ} (h : FlatSupportEstimate m) : PilotSupport m := by
  intro ε hε C hC
  obtain ⟨M,K,hM,hK,he⟩ := h ε hε C hC
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 2*a ≤ 1 ∧ K*(40*a*M) ≤ min (1/8) (ε/12) := by
    have h₁ : Continuous (fun a : ℝ => 2*a) := by fun_prop
    have h₂ : Continuous (fun a : ℝ => K*(40*a*M)) := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    exact ((h₁.tendsto 0).eventually_le_const (by norm_num)).and
      ((h₂.tendsto 0).eventually_le_const (by simp; positivity))
  obtain ⟨a,ha,⟨ha1,ha2⟩,hl⟩ := ((eventually_mem_nhdsWithin).and (hsmall.and he)).exists
  change 0 < a at ha
  refine ⟨a,ha,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => measureReal_nonneg) ?_⟩
  have ht : Tendsto (fun d : ℕ => (d:ℝ) / lastBlockSize d) atTop (𝓝 0) := by
    simpa [Pi.inv_def] using block_ratio.inv_tendsto_atTop
  have ht' := ht.const_mul ε
  rw [mul_zero] at ht'
  filter_upwards [ht.eventually_le_const ha, ht'.eventually_le_const zero_lt_one,
    block_ratio.eventually_gt_atTop 0] with d hd hd' hr
  have hpos : 0 < ε*((d:ℝ) / lastBlockSize d) :=
    mul_pos hε (by simpa using inv_pos.mpr hr)
  refine measureReal_mono ?_
  rintro v ⟨hv,w,hw,hn⟩
  exact ⟨hv,w,hw,fun hb => hn (support_of_flat hM hK ha1 ha2 hd hpos hd' hv hb)⟩

end EllipsoidFitting.CriticalCLT
