import roadmap.ellipsoid_clt_offset_net
import tighter.exact_lighttail

/-!
# Uniform pilot exclusion over a fixed frame

A volumetric net in the full matrix space reduces an arbitrary family
to the finite trial family of the one-row comparison. The restriction to
bounded sample norms is common to every frame.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private log_eventually large_log from roadmap.ellipsoid_clt_offset_pilot

variable {d j : ℕ} {m : ℕ → ℕ} {α : ℝ}

/-! ## Internal nets -/

theorem euclidean_net {κ : Type} [Fintype κ] (S : Set (V κ)) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hS : ∀ x ∈ S, ‖x‖ ≤ r) :
    ∃ s : Finset (V κ), (s : Set (V κ)) ⊆ S ∧
      (s.card:ℝ) ≤ (1+2*r/δ)^Fintype.card κ ∧
      ∀ x ∈ S, ∃ y ∈ s, ‖x-y‖ ≤ δ := by
  classical
  let n := Fintype.card κ
  let e : V κ ≃ₗᵢ[ℝ] V (Fin n) :=
    (EuclideanSpace.basisFun κ ℝ).equiv (EuclideanSpace.basisFun _ ℝ) (Fintype.equivFin κ)
  let u (x : V κ) := (e (r⁻¹ • x)).ofLp
  let v (x : Fin n → ℝ) := r • e.symm (toLp 2 x)
  have hleft (x : V κ) : v (u x) = x := by
    simp [u,v,smul_smul,hr.ne']
  have hu : ∀ x ∈ u '' S, sqSum x ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have h : ‖(toLp 2 (u x) : V (Fin n))‖ ≤ 1 := by
      simp only [u,toLp_ofLp,LinearIsometryEquiv.norm_map,norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hS x hx)
    rw [show sqSum (u x) = ‖(toLp 2 (u x) : V (Fin n))‖^2 from
      (EuclideanSpace.real_norm_sq_eq _).symm]
    exact pow_le_one₀ (norm_nonneg _) h
  obtain ⟨F,hF,hc,hnet⟩ := exists_l2_net _ hu (div_pos hδ hr)
  refine ⟨F.image v,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := hF hy
    rwa [hleft]
  · refine le_trans (b := (F.card:ℝ)) (by exact_mod_cast Finset.card_image_le) (hc.trans_eq ?_)
    rw [div_div_eq_mul_div]
  intro x hx
  obtain ⟨y,hy,huv⟩ := hnet _ ⟨x,hx,rfl⟩
  refine ⟨v y,Finset.mem_image_of_mem v hy,?_⟩
  have he : ‖v (u x) - v y‖ = r * l2 (u x - y) := by
    rw [← dist_toLp_eq_l2,dist_eq_norm]
    unfold v
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg hr.le,
      LinearIsometryEquiv.norm_map]
  rw [hleft] at he
  rw [he,mul_comm]
  exact (le_div_iff₀ hr).mp huv

private theorem remainder_net (hd : 5 ≤ d) (S : Set (MatE d)) (hS : S.Nonempty)
    (hb : ∀ B ∈ S, ‖B‖ ≤ 2) :
    ∃ s : Finset (MatE d), (s : Set (MatE d)) ⊆ S ∧ s.Nonempty ∧
      log (s.card:ℝ) ≤ 4*(d:ℝ)^2*log d ∧ ∀ B ∈ S, ∃ B' ∈ s, ‖B-B'‖ ≤ ε d := by
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d := by linarith
  obtain ⟨s,hs,hc,hnet⟩ := euclidean_net S (by norm_num : (0:ℝ) < 2)
    (by unfold ε; positivity : 0 < ε d) hb
  obtain ⟨B,hB⟩ := hS
  obtain ⟨B',hB',_⟩ := hnet B hB
  have hn : s.Nonempty := ⟨B',hB'⟩
  refine ⟨s,hs,hn,?_,hnet⟩
  have hp : 1 + 2*2 / ε d ≤ (d:ℝ)^4 := by
    rw [ε,div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (d:ℝ)^3),
      one_le_pow₀ (by linarith : (1:ℝ) ≤ d) (n := 3)]
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  have h := hc.trans (pow_le_pow_left₀ (by unfold ε; positivity) hp _)
  refine (Real.log_le_log (by exact_mod_cast hn.card_pos : (0:ℝ) < s.card) h).trans_eq ?_
  rw [Real.log_pow,Real.log_pow]
  push_cast
  ring


/-! ## Measurement stability -/

theorem feature_norm (hd : 1 ≤ d) (x : Point d) (hx : x ⬝ᵥ x ≤ 2*d) :
    ‖feature x‖ ≤ 3*(d:ℝ) := by
  have hu : ‖ofMat (vecMulVec x x)‖ = x ⬝ᵥ x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (dot_self_nonneg _)).mp
    rw [norm_sq_ofMat,frobInner_vecMulVec_vecMulVec]
  have hm : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : √(d:ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have he : feature x = (√2)⁻¹ • (ofMat (vecMulVec x x) - ofMat 1) := rfl
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√2)⁻¹)]
  have h1 : (√(2:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by norm_num))
  refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_sub_le _ _).trans ?_)
  rw [hu,norm_ofMat_one]
  linarith

theorem perturbation (hd : 1 ≤ d) (x : Point d) (hx : x ⬝ᵥ x ≤ 2*d)
    (B U : MatE d) (hb : ‖B-U‖ ≤ ε d) :
    |⟪feature x,B⟫ - ⟪feature x,U⟫| ≤ 3 / √d := by
  have hm : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : √(d:ℝ) ≤ (d:ℝ)^2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,(by nlinarith : (d:ℝ) ≤ (d:ℝ)^2)⟩).trans
      (by nlinarith)
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (feature_norm hd x hx) hb (norm_nonneg _) (by positivity)).trans ?_)
  have hp : (0:ℝ) < d := by linarith
  unfold ε
  field_simp
  linarith

private lemma small_loss {X : ℝ} (hd : 1 ≤ d) (hη : 5776*log (d:ℝ)^120000 ≤ d)
    (hlog : 0 < log (d:ℝ)) (h : |X| ≤ 19/√d) :
    loss X ≤ η d^6/16 := by
  have hd' : (0:ℝ) < d := by positivity
  have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow,Real.sq_sqrt (by positivity)] at hu
  refine (loss_le_sq _).trans (hu.trans ?_)
  rw [η,inv_pow,← pow_mul]
  field_simp
  rw [show (20000:ℕ)*6 = 120000 by decide]
  linarith

theorem net_loss (hd : 1 ≤ d) (hη : 5776*log (d:ℝ)^120000 ≤ d)
    (hlog : 0 < log (d:ℝ)) (T : Mat d) {v : Cloud d j} (hv : NormGood v)
    (B U : MatE d) (hb : ‖B-U‖ ≤ ε d)
    (h : ∀ i, |frobInner (rankOneRow (v i)) (T + toMat B)| ≤ 16 / √d) :
    trueLoss T v U ≤ j*(η d^6/16) := by
  refine le_trans (b := ∑ _ : Fin j, η d^6/16) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  refine small_loss hd hη hlog ?_
  have hp := perturbation hd (v i) (hv i) B U hb
  rw [feature_inner,feature_inner] at hp
  have hu := h i
  rw [frobInner_add_right] at hu ⊢
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp hp
  rw [show (19:ℝ)/√d = 16/√d + 3/√d by ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ## Frame estimate -/

def remainderSet (P T : Mat d) : Set (MatE d) :=
  {B | atypical (ofMat T) B ∧ P * toMat B = 0 ∧ ‖toMat B‖ ≤ cap d}

def frameEvent (P T : Mat d) (j : ℕ) : Set (Cloud d j) :=
  {v | NormGood v ∧ ∃ B ∈ remainderSet P T,
    ∀ i, |frobInner (rankOneRow (v i)) (T + toMat B)| ≤ 16 / √d}

private lemma remainder_bound (hd : 1 ≤ d) (P T : Mat d) :
    ∀ B ∈ remainderSet P T, ‖B‖ ≤ 2 := by
  intro B hB
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : ε d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hu := (abs_le.mp hB.1.2.1).2
  nlinarith [sq_nonneg ‖ofMat T‖]

/-- Probability of any atypical direction for one fixed frame. The
trial set may be uncountable. The norm restriction in `frameEvent`
only needs to be removed once after taking the union over frames.
Paper: From three fixed levels to an unrestricted upper bound, (S2), fixed frame. -/
theorem pilot_frame (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      ∀ (P T : Mat d), Pᵀ = P → P*P = P → T.IsHermitian → ‖ofMat T‖ ≤ 1 → P*T = T →
      (pilotLawMeasure d j).real (frameEvent P T j) ≤
        exp (-(j:ℝ)*η d^2) + exp (-(j:ℝ)*η d^12/512) := by
  filter_upwards [pilot_net hm 4,eventually_ge_atTop (5:ℕ),large_log 5776,
    log_eventually 120001] with d hn hd hL hu
  have hd' : 1 ≤ d := by omega
  have hlog : 0 < log (d:ℝ) := by linarith
  have hη : 5776*log (d:ℝ)^120000 ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_right hL (by positivity)) ?_
    rw [← pow_succ']
    exact hu
  intro j P T hP h2 hT ht hPT
  by_cases hS : (remainderSet P T).Nonempty
  · obtain ⟨s,hs,hs',hc,hnet⟩ := remainder_net hd _ hS (remainder_bound hd' P T)
    have hu := hn P T hP h2 hT ht hPT (s : Set (MatE d)) hs'.to_set
      (by simpa using hc) (fun _ hB => hs hB)
    refine (measureReal_mono ?_).trans hu
    rintro v ⟨hv,B,hB,h⟩
    obtain ⟨U,hU,he⟩ := hnet B hB
    exact ⟨U,hU,net_loss hd' hη hlog T hv B U he h⟩
  have he : frameEvent P T j = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨_,B,hB,_⟩
    exact hS ⟨B,hB⟩
  rw [he,measureReal_empty]
  positivity

end EllipsoidFitting.CriticalCLT.Offset
