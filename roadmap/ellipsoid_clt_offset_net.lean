import roadmap.ellipsoid_clt_offset_rank_one

/-!
# Excluding an atypical pilot fit on a fixed frame

A finite remainder family of entropy at most a constant times
`d² log d` obeys the pilot loss bound for the original rank-one sample.
All comparisons are uniform over the choice of frame.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private log_eventually large_log from roadmap.ellipsoid_clt_offset_pilot

variable {d j : ℕ} {m : ℕ → ℕ} {α : ℝ}

def cap (d : ℕ) := log (d:ℝ)^200000 / √d
def invTemp (d : ℕ) := log (d:ℝ)^240001

/-! ## Error and entropy budgets -/

private lemma large_sqrt (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, log (d:ℝ)^k ≤ √d := by
  filter_upwards [log_eventually (k*2)] with d hd
  rw [pow_mul] at hd
  exact Real.le_sqrt_of_sq_le hd

private lemma error_bound {K x L : ℝ} (hK : 0 ≤ K) (hx : 0 < x)
    (h : 1 ≤ L) (hk : 32*K ≤ L) (hp : L^1200003 ≤ √x) :
    K * (1+(L^240001)^2) * x * (L^200000 / √x)^3 ≤ ((L^20000)⁻¹)^6 / 16 := by
  have hL : 0 < L := by linarith
  have hu : 1+(L^240001)^2 ≤ 2*(L^240001)^2 := by
    linarith only [one_le_pow₀ (one_le_pow₀ h (n := 240001)) (n := 2)]
  have he : 32*K*L^1200002 ≤ √x := by
    refine le_trans (mul_le_mul_of_nonneg_right hk (by positivity)) ?_
    rw [← pow_succ']
    exact hp
  have he' : x = (√x)^2 := (Real.sq_sqrt hx.le).symm
  let y := √x
  change K * (1+(L^240001)^2) * x * (L^200000 / y)^3 ≤ _
  rw [show x = y^2 from he']
  refine le_trans (b := K * (2*(L^240001)^2) * y^2 * (L^200000 / y)^3)
    (by gcongr) ?_
  have hy : 0 < y := by unfold y; positivity
  field_simp
  change 32*K*L^1200002 ≤ y at he
  linarith only [he]

private lemma entropy_bound {C x n L : ℝ} (hx : 0 ≤ n) (hn : x^2/8 ≤ n)
    (h : 1 ≤ L) (hc : 128*C ≤ L) :
    C*x^2*L ≤ n * (((L^20000)⁻¹)^6/16) * L^240001 := by
  have hL : 0 < L := by linarith
  have hu : C*x^2*L ≤ n * L^2 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg x) hL.le)
    have h2 := mul_le_mul_of_nonneg_right hn (sq_nonneg L)
    linarith only [h1,h2]
  refine hu.trans ?_
  field_simp
  exact le_mul_of_one_le_right hx (one_le_pow₀ h)

theorem budgets (hm : CriticalScale m α) (C K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      0 ≤ cap d ∧ 0 < invTemp d ∧
      K*(1+invTemp d^2)*d*cap d^3 ≤ η d^6/16 ∧
      C*(d:ℝ)^2*log d ≤ j*(η d^6/16)*invTemp d := by
  filter_upwards [eventually_gt_atTop (0:ℕ),large_log 1,large_log (32*K),
    large_log (128*C),large_sqrt 1200003,hm.pilotCount_div_sq.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/8 < 1/4))] with d hd hL hk hc hp hj
  have hpos : 0 < log (d:ℝ) := by linarith
  have hn : (d:ℝ)^2/8 ≤ pilotCount d (m d) := by
    linarith only [(lt_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)).mp hj]
  refine ⟨by unfold cap; positivity,by unfold invTemp; positivity,?_,?_⟩
  · exact error_bound hK (by positivity : (0:ℝ) < d) hL hk hp
  exact entropy_bound (Nat.cast_nonneg _) hn hL hc


/-! ## Uniform probability estimate -/

/-- Atypical PSD directions in a finite family over one frame have
large empirical loss under the original rank-one sample. No comparison
estimate remains as a hypothesis.
Paper: From three fixed levels to an unrestricted upper bound, (S2), fixed frame. -/
theorem pilot_net (hm : CriticalScale m α) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      ∀ (P T : Mat d), Pᵀ = P → P*P = P → T.IsHermitian → ‖ofMat T‖ ≤ 1 → P*T = T →
      ∀ (S : Set (MatE d)) [Fintype S], S.Nonempty →
      log (Fintype.card S) ≤ C*(d:ℝ)^2*log d →
      (∀ B ∈ S, atypical (ofMat T) B ∧ P * toMat B = 0 ∧ ‖toMat B‖ ≤ cap d) →
      (pilotLawMeasure d j).real (lowTrue T S (j*(η d^6/16))) ≤
        exp (-(j:ℝ)*η d^2) + exp (-(j:ℝ)*η d^12/512) := by
  obtain ⟨K,hK,hcmp⟩ := quadratic_one_row
  filter_upwards [pilot_fixed_frame hm,budgets hm C K hK.le] with d hf hb
  dsimp only at hb hf ⊢
  generalize pilotCount d (m d) = j at hf hb ⊢
  generalize η d = x at hf hb ⊢
  generalize cap d = a at hb ⊢
  generalize invTemp d = β at hb
  intro P T hP h2 hT ht hPT S _ hS hn hs
  exact hf P T hP h2 hT ht hPT S hS (fun B hB => ⟨(hs B hB).1,(hs B hB).2.1⟩)
    β _ hb.2.1 hb.2.2.1 (hn.trans hb.2.2.2)
    (hcmp S hS a β hb.1 hb.2.1 (fun B hB => ⟨(hs B hB).1.1.isHermitian,(hs B hB).2.2⟩))

end EllipsoidFitting.CriticalCLT.Offset
