import Mathlib
import tighter.lower_exactifier
import tighter.gaussian_linalg

/-!
# KS Lemma 2.2 (duality for minimum-operator-norm interpolation), proved (worker A03)

`ksDualityLemma : KSDualityLemma`. Route: the set `K_T = {Δ : QFBound Δ T}` is compact and convex
(entries bounded by `T`), so A04's convex-separation lemma
`exists_common_zero_of_forall_exists_nonneg`, applied to `(Δ, s) ↦ A_W Δ − s y` on `K_T × {1}`,
gives `A_W Δ = y` once every direction `z` has some `Δ ∈ K_T` with `⟨z, A_W Δ⟩ ≥ ⟨z, y⟩`. With
`μ = P_{1⊥} z`, `⟨z, A_W Δ⟩ = ⟨L*μ, Δ⟩` and `⟨z, y⟩ = ⟨μ, y⟩`; maximizing `⟨L*μ, Δ⟩` over
`K_T` and rescaling `μ` gives the claim from the hypothesis. The case `T = 0` forces `y = 0`.
-/

open Matrix Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

theorem single_quad (Δ : Mat d) (i j : Fin d) :
    Pi.single i (1 : ℝ) ⬝ᵥ (Δ *ᵥ Pi.single j 1) = Δ i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem single_dot (i j : Fin d) :
    Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
  simp [dotProduct, Pi.single_apply, eq_comm]

/-- Entries of a matrix with `‖Δ‖_op ≤ T` are bounded by `T`. -/
theorem abs_entry_le_of_qfBound {Δ : Mat d} {T : ℝ} (h : QFBound Δ T) (i j : Fin d) :
    |Δ i j| ≤ T := by
  obtain ⟨hs, hq⟩ := h
  have hsym : Δ j i = Δ i j := by
    have := congrFun (congrFun hs i) j
    simpa [transpose_apply] using this
  by_cases hij : i = j
  · subst hij
    have := hq (Pi.single i 1)
    rw [single_quad, single_dot, if_pos rfl, mul_one] at this
    exact this
  · set u : Fin d → ℝ := Pi.single i 1
    set w : Fin d → ℝ := Pi.single j 1
    have e1 : (u + w) ⬝ᵥ (Δ *ᵥ (u + w)) = Δ i i + Δ i j + Δ j i + Δ j j := by
      simp only [mulVec_add, dotProduct_add, add_dotProduct, u, w, single_quad]; ring
    have e2 : (u - w) ⬝ᵥ (Δ *ᵥ (u - w)) = Δ i i - Δ i j - Δ j i + Δ j j := by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, u, w, single_quad]; ring
    have n1 : (u + w) ⬝ᵥ (u + w) = 2 := by
      simp only [dotProduct_add, add_dotProduct, u, w, single_dot, if_pos rfl, if_neg hij,
        if_neg (Ne.symm hij)]; norm_num
    have n2 : (u - w) ⬝ᵥ (u - w) = 2 := by
      simp only [dotProduct_sub, sub_dotProduct, u, w, single_dot, if_pos rfl, if_neg hij,
        if_neg (Ne.symm hij)]; norm_num
    have h1 := hq (u + w)
    have h2 := hq (u - w)
    rw [e1, n1] at h1
    rw [e2, n2] at h2
    rw [hsym] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

/-- `K_T = {Δ : QFBound Δ T}`. -/
def qfBall (d : ℕ) (T : ℝ) : Set (Mat d) := {Δ | QFBound Δ T}

theorem isClosed_qfBall (T : ℝ) : IsClosed (qfBall d T) := by
  have : qfBall d T = {Δ : Mat d | Δᵀ = Δ} ∩
      ⋂ x : Fin d → ℝ, {Δ : Mat d | |x ⬝ᵥ (Δ *ᵥ x)| ≤ T * (x ⬝ᵥ x)} := by
    ext Δ; simp [qfBall, QFBound, Matrix.IsSymm]
  rw [this]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le (by simp only [dotProduct, mulVec]; fun_prop) continuous_const

theorem isCompact_qfBall (T : ℝ) : IsCompact (qfBall d T) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Set.Icc (-T) T :
      Set (Fin d → Fin d → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (hbox : IsCompact (_ : Set (Mat d))) (isClosed_qfBall T) ?_
  intro Δ hΔ i _ j _
  exact abs_le.mp (abs_entry_le_of_qfBound hΔ i j)

theorem convex_qfBall (T : ℝ) : Convex ℝ (qfBall d T) := by
  intro Δ₁ h₁ Δ₂ h₂ s t hs ht hst
  refine ⟨(h₁.1.smul s).add (h₂.1.smul t), fun x => ?_⟩
  have e : x ⬝ᵥ ((s • Δ₁ + t • Δ₂) *ᵥ x) = s * (x ⬝ᵥ (Δ₁ *ᵥ x)) + t * (x ⬝ᵥ (Δ₂ *ᵥ x)) := by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [e]
  have a1 := h₁.2 x
  have a2 := h₂.2 x
  calc |s * (x ⬝ᵥ (Δ₁ *ᵥ x)) + t * (x ⬝ᵥ (Δ₂ *ᵥ x))|
      ≤ s * |x ⬝ᵥ (Δ₁ *ᵥ x)| + t * |x ⬝ᵥ (Δ₂ *ᵥ x)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * (T * (x ⬝ᵥ x)) + t * (T * (x ⬝ᵥ x)) :=
        add_le_add (mul_le_mul_of_nonneg_left a1 hs) (mul_le_mul_of_nonneg_left a2 ht)
    _ = T * (x ⬝ᵥ x) := by rw [← add_mul, hst, one_mul]

theorem continuous_frobInner_right' (Z : Mat d) : Continuous fun R : Mat d => frobInner Z R := by
  simp only [frobInner_eq_sum]
  fun_prop

/-! ### Adjoint identities -/

theorem sum_mul_centerMap (z w : Fin m → ℝ) :
    ∑ i, z i * centerMap m w i = ∑ i, centerMap m z i * w i := by
  simp only [centerMap_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

theorem centerMap_centerMap (z : Fin m → ℝ) : centerMap m (centerMap m z) = centerMap m z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext i; exact i.elim0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext i
  simp only [centerMap_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem sum_centerMap (z : Fin m → ℝ) : ∑ i, centerMap m z i = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [centerMap_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem frobInner_adjMap (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) (Δ : Mat d) :
    frobInner (adjMap v x) Δ = ∑ i, x i * frobInner (features v i) Δ := by
  unfold adjMap
  simp only [frobInner, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

theorem sum_mul_centeredMap (v : Fin m → Fin d → ℝ) (z : Fin m → ℝ) (Δ : Mat d) :
    ∑ i, z i * centeredMap (features v) Δ i = frobInner (adjMap v (centerMap m z)) Δ := by
  rw [frobInner_adjMap]
  exact sum_mul_centerMap z _

theorem adjMap_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    adjMap v (c • x) = c • adjMap v x := by
  simp [adjMap, Finset.smul_sum, smul_smul]

/-! ### The duality lemma -/

theorem ksDuality_pos (v : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {T : ℝ} (hT : 0 < T)
    (hy : y ∈ LinearMap.range (centeredMap (features v)))
    (h : ∀ x : Fin m → ℝ, ∑ i, x i = 0 → NucLe (adjMap v x) 1 → ∑ i, x i * y i ≤ T) :
    ∃ Δ : Mat d, centeredMap (features v) Δ = y ∧ QFBound Δ T := by
  obtain ⟨w, rfl⟩ := hy
  set y := centeredMap (features v) w
  -- the affine map on `Mat d × ℝ`
  let Ã : Mat d × ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    (centeredMap (features v)).comp (LinearMap.fst ℝ (Mat d) ℝ) -
      (LinearMap.smulRight (LinearMap.snd ℝ (Mat d) ℝ) y)
  have hÃ : ∀ p : Mat d × ℝ, Ã p = centeredMap (features v) p.1 - p.2 • y := fun p => rfl
  have hcont : Continuous Ã := LinearMap.continuous_of_finiteDimensional Ã
  set K := qfBall d T ×ˢ ({1} : Set ℝ)
  have hKc : IsCompact K := (isCompact_qfBall T).prod isCompact_singleton
  have hKv : Convex ℝ K := (convex_qfBall T).prod (convex_singleton 1)
  have h0 : (0 : Mat d) ∈ qfBall d T := QFBound.zero hT.le
  have hKn : K.Nonempty := ⟨(0, 1), h0, rfl⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := exists_common_zero_of_forall_exists_nonneg Ã hcont hKc hKv hKn
    (by
      intro z _
      set μ := centerMap m z
      have hy' : ∑ i, z i * y i = ∑ i, μ i * y i := by
        have e : y = centerMap m (fun i => frobInner (features v i) w) := rfl
        rw [e, sum_mul_centerMap z, sum_mul_centerMap μ, centerMap_centerMap]
      -- maximize `⟨L*μ, Δ⟩` over `K_T`
      obtain ⟨Δs, hΔs, hmax⟩ := (isCompact_qfBall (d := d) T).exists_isMaxOn ⟨0, h0⟩
        ((continuous_frobInner_right' (adjMap v μ))).continuousOn
      set s := frobInner (adjMap v μ) Δs
      have hs0 : 0 ≤ s := by
        have := hmax h0
        simp only [Set.mem_setOf_eq] at this
        rw [show frobInner (adjMap v μ) 0 = 0 by simp [frobInner]] at this
        exact this
      have key : ∑ i, μ i * y i ≤ s := by
        have hsum : ∑ i, μ i = 0 := sum_centerMap z
        rcases hs0.lt_or_eq with hs | hs
        · have hx := h ((T / s) • μ) (by
            simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, hsum, mul_zero]) (by
            intro Δ hΔ
            have hTΔ : T • Δ ∈ qfBall d T := by
              have := hΔ.smul T; rwa [abs_of_pos hT, mul_one] at this
            have := hmax hTΔ
            simp only [Set.mem_setOf_eq] at this
            rw [adjMap_smul, frobInner_smul_left]
            rw [frobInner_smul_right'] at this
            rw [div_mul_eq_mul_div, div_le_one hs]
            linarith)
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hx
          rw [div_mul_eq_mul_div, div_le_iff₀ hs] at hx
          nlinarith
        · by_contra hlt
          push Not at hlt
          set a := ∑ i, μ i * y i
          have ha : 0 < a := hs ▸ hlt
          have hx := h ((2 * T / a) • μ) (by
            simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, hsum, mul_zero]) (by
            intro Δ hΔ
            have hTΔ : T • Δ ∈ qfBall d T := by
              have := hΔ.smul T; rwa [abs_of_pos hT, mul_one] at this
            have := hmax hTΔ
            simp only [Set.mem_setOf_eq] at this
            rw [frobInner_smul_right'] at this
            rw [adjMap_smul, frobInner_smul_left]
            have hle : frobInner (adjMap v μ) Δ ≤ 0 := by
              by_contra hc; push Not at hc
              have : 0 < T * frobInner (adjMap v μ) Δ := mul_pos hT hc
              linarith
            have : 0 ≤ 2 * T / a := by positivity
            nlinarith)
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hx
          rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hx
          nlinarith
      refine ⟨(Δs, 1), ⟨hΔs, rfl⟩, ?_⟩
      rw [hÃ]
      simp only [one_smul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [sum_mul_centeredMap, hy']
      linarith)
  refine ⟨p.1, ?_, hp1⟩
  have := hp
  rw [hÃ, Set.mem_singleton_iff.mp hp2, one_smul, sub_eq_zero] at this
  exact this

theorem frobInner_le_entrySum (M Δ : Mat d) (h : QFBound Δ 1) :
    frobInner M Δ ≤ ∑ i, ∑ j, |M i j| := by
  rw [frobInner_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc M i j * Δ i j ≤ |M i j * Δ i j| := le_abs_self _
    _ = |M i j| * |Δ i j| := abs_mul _ _
    _ ≤ |M i j| * 1 := mul_le_mul_of_nonneg_left (abs_entry_le_of_qfBound h i j) (abs_nonneg _)
    _ = |M i j| := mul_one _

/-- **KS Lemma 2.2, proved.** -/
theorem ksDualityLemma : KSDualityLemma := by
  intro d m v y T hy hT h
  rcases hT.lt_or_eq with hT | hT
  · exact ksDuality_pos v y hT hy h
  · subst hT
    obtain ⟨w, rfl⟩ := hy
    set y := centeredMap (features v) w
    have hsum : ∑ i, y i = 0 := sum_centerMap _
    set N := ∑ i, ∑ j, |adjMap v y i j|
    have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    set c := 1 / (N + 1)
    have hc : 0 < c := by positivity
    have hx := h (c • y) (by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, hsum, mul_zero]) (by
      intro Δ hΔ
      rw [adjMap_smul, frobInner_smul_left]
      have := frobInner_le_entrySum (adjMap v y) Δ hΔ
      have hcN : c * N ≤ 1 := by
        simp only [c]; rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
      have hf : frobInner (adjMap v y) Δ ≤ N := this
      nlinarith)
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hx
    have hsq : ∑ i, y i * y i ≤ 0 := by
      by_contra hc'; push Not at hc'; nlinarith
    have hy0 : y = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (y j))).mp
        (le_antisymm hsq (Finset.sum_nonneg fun j _ => mul_self_nonneg (y j))) i (Finset.mem_univ _)
      exact mul_self_eq_zero.mp this
    refine ⟨0, ?_, QFBound.zero le_rfl⟩
    rw [map_zero]; exact hy0.symm

end EllipsoidFitting.TighterWindow
