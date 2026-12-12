import tighter.ks_prop_2_14_generic

/-!
# KS Proposition 2.14 (39) on the spectral box (worker A05)

`ks_row_local_box` : `hloc` and (36) for the leave-one-out objective on the spectral box
`{mI ≺ R ≺ MI, Tr R = d}` (`0 < m < 1 < M`) with the barrier `B_{m,M}`, by
`ks_row_local_generic` with the line data `barrierLineData_box` and the minimizer
`exists_minimizer_box`.
-/

open Matrix Real Set Filter Topology

set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d n : ℕ}

local notation "Iy" d => Fin (dirDim d) ⊕ Unit

section Box

variable {m M : ℝ}

theorem box_det_le {R : SqMat d} (hR : R ∈ boxDomain d m M) :
    (R - m • (1 : SqMat d)).det ≤ (M - m) ^ d ∧ (M • (1 : SqMat d) - R).det ≤ (M - m) ^ d := by
  have hev := eigenvalues_mem_box hR
  have hH := hR.1
  have e1 : R - m • (1 : SqMat d) = (-m) • (1 : SqMat d) + (1 : ℝ) • R := by module
  have e2 : M • (1 : SqMat d) - R = M • (1 : SqMat d) + (-1 : ℝ) • R := by module
  rw [e1, e2, det_smul_one_add_smul_eq_prod hH, det_smul_one_add_smul_eq_prod hH]
  constructor
  · calc ∏ i, (-m + 1 * hH.eigenvalues i) ≤ ∏ _i : Fin d, (M - m) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [(hev i).1])
            (fun i _ => by linarith [(hev i).2])
      _ = (M - m) ^ d := by simp
  · calc ∏ i, (M + -1 * hH.eigenvalues i) ≤ ∏ _i : Fin d, (M - m) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [(hev i).2])
            (fun i _ => by linarith [(hev i).1])
      _ = (M - m) ^ d := by simp

theorem coordDomG_box_iff (c : Fin (dirDim d) → ℝ) :
    c ∈ coordDomG (boxDomain d m M) ↔
      (coordθ c - m • 1).PosDef ∧ (M • 1 - coordθ c).PosDef := by
  constructor
  · rintro ⟨_, h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hH : (coordθ c).IsHermitian := by
      have := h1.1.add (isHermitian_one.smul (IsSelfAdjoint.all m))
      simpa using this
    exact ⟨hH, h1, h2, coordθ_trace c⟩

theorem continuousOn_coordBG_box :
    ContinuousOn (fun p : (Iy d) → ℝ => coordBG (boxBarrier m M) (pV p))
      {p | pV p ∈ coordDomG (boxDomain d m M)} := by
  intro p hp
  have hc1 : Continuous fun p : (Iy d) → ℝ => (coordθ (pV p) - m • (1 : SqMat d)).det :=
    (continuous_coordθ_pV.sub continuous_const).matrix_det
  have hc2 : Continuous fun p : (Iy d) → ℝ => (M • (1 : SqMat d) - coordθ (pV p)).det :=
    (continuous_const.sub continuous_coordθ_pV).matrix_det
  have h1 := (hc1.continuousAt (x := p)).log hp.2.1.det_pos.ne'
  have h2 := (hc2.continuousAt (x := p)).log hp.2.2.1.det_pos.ne'
  exact ((h1.neg.sub h2).add continuousAt_const).continuousWithinAt

theorem exists_minimizer_box (hm : m < 1) (hM : 1 < M) {A : Matrix (Iy d) (Iy d) ℝ}
    {β lam γ : ℝ} (hβ : 0 < β) (hl : 0 < lam) (hγ : 0 < γ)
    (hA : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (g : (Iy d) → ℝ) (c₀ : ℝ) :
    ∃ pstar : (Iy d) → ℝ, pV pstar ∈ coordDomG (boxDomain d m M) ∧
      ∀ p, pV p ∈ coordDomG (boxDomain d m M) →
        looObj A g c₀ γ (coordBG (boxBarrier m M)) pstar ≤
          looObj A g c₀ γ (coordBG (boxBarrier m M)) p := by
  set Dc := coordDomG (boxDomain d m M)
  set G := looObj A g c₀ γ (coordBG (boxBarrier m M))
  have hBnn : ∀ c ∈ Dc, 0 ≤ coordBG (boxBarrier m M) c := fun c hc => boxBarrier_nonneg hm hM hc
  have h0 : pV (0 : (Iy d) → ℝ) ∈ Dc := by
    show coordθ (pV 0) ∈ boxDomain d m M
    have : coordθ (pV (0 : (Iy d) → ℝ)) = 1 := by simp [coordθ, pV]
    rw [this]; exact one_mem_boxDomain hm hM
  have hcont : ContinuousOn G {p | pV p ∈ Dc} :=
    (continuous_quadPart A g c₀).continuousOn.add (continuousOn_const.mul continuousOn_coordBG_box)
  refine exists_minimizerG hβ hl hγ.le hA g c₀ hBnn h0 hcont fun Mv => ?_
  -- lower bound of the quadratic part
  set w := 2 * β * min lam 1
  have hw : 0 < w := by have := lt_min hl one_pos; positivity
  set g2 := √(∑ k, g k ^ 2)
  set Qmin := c₀ - g2 ^ 2 / (2 * w)
  have hQ : ∀ p, Qmin ≤ quadPart A g c₀ p := by
    intro p
    have := quadPart_lower hβ hl hA g c₀ p
    have hs := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k) :
      (0:ℝ) ≤ ∑ k, p k ^ 2)
    set x := √(∑ k, p k ^ 2)
    rw [← hs] at this
    have : g2 ^ 2 / (2 * w) ≥ g2 * x - w / 2 * x ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w * x - g2)]
    simp only [Qmin]
    linarith
  have hMm : 0 < M - m := by linarith
  set cB := (d : ℝ) * Real.log ((1 - m) * (M - 1))
  set T1 := (Mv - Qmin) / γ - cB + d * Real.log (M - m)
  set δ := Real.exp (-T1)
  set C := {p : (Iy d) → ℝ | (coordθ (pV p) - m • 1).PosSemidef ∧
    (M • 1 - coordθ (pV p)).PosSemidef ∧ δ ≤ (coordθ (pV p) - m • 1).det ∧
    δ ≤ (M • 1 - coordθ (pV p)).det}
  have hCfeas : ∀ p ∈ C, pV p ∈ Dc := by
    intro p hp
    rw [coordDomG_box_iff]
    exact ⟨(hp.1.posDef_iff_det_ne_zero).mpr (by linarith [hp.2.2.1, Real.exp_pos (-T1)]),
      (hp.2.1.posDef_iff_det_ne_zero).mpr (by linarith [hp.2.2.2, Real.exp_pos (-T1)])⟩
  have hset : {p | pV p ∈ Dc ∧ G p ≤ Mv} = C ∩ G ⁻¹' Set.Iic Mv := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨hp, hGp⟩
      have hbox : coordθ (pV p) ∈ boxDomain d m M := hp
      obtain ⟨hd1, hd2⟩ := box_det_le hbox
      have hp1 := hbox.2.1
      have hp2 := hbox.2.2.1
      have hpos1 := hp1.det_pos
      have hpos2 := hp2.det_pos
      have hB : γ * boxBarrier m M (coordθ (pV p)) ≤ Mv - Qmin := by
        have := hQ p; simp only [G, looObj, coordBG] at hGp; linarith
      have hB' : boxBarrier m M (coordθ (pV p)) ≤ (Mv - Qmin) / γ := by
        rw [le_div_iff₀ hγ]; linarith
      have hlog1 : Real.log (coordθ (pV p) - m • 1).det ≤ d * Real.log (M - m) := by
        rw [← Real.log_pow]; exact Real.log_le_log hpos1 hd1
      have hlog2 : Real.log (M • 1 - coordθ (pV p)).det ≤ d * Real.log (M - m) := by
        rw [← Real.log_pow]; exact Real.log_le_log hpos2 hd2
      unfold boxBarrier at hB'
      have e1 : -T1 ≤ Real.log (coordθ (pV p) - m • 1).det := by simp only [T1, cB]; linarith
      have e2 : -T1 ≤ Real.log (M • 1 - coordθ (pV p)).det := by simp only [T1, cB]; linarith
      refine ⟨⟨hp1.posSemidef, hp2.posSemidef, ?_, ?_⟩, hGp⟩
      · have := Real.exp_le_exp.mpr e1; rwa [Real.exp_log hpos1] at this
      · have := Real.exp_le_exp.mpr e2; rwa [Real.exp_log hpos2] at this
    · rintro ⟨hC, hGp⟩; exact ⟨hCfeas p hC, hGp⟩
  rw [hset]
  have hCcl : IsClosed C := by
    refine ((isClosed_posSemidef.preimage (continuous_coordθ_pV.sub continuous_const)).inter
      ((isClosed_posSemidef.preimage (continuous_const.sub continuous_coordθ_pV)).inter
      ((isClosed_le continuous_const (continuous_coordθ_pV.sub continuous_const).matrix_det).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_coordθ_pV).matrix_det))))
  exact (hcont.mono fun p hp => hCfeas p hp).preimage_isClosed_of_isClosed hCcl isClosed_Iic

/-- **`hloc` and (36) on the spectral box** (`0 < m < 1 < M`, barrier `B_{m,M}`). -/
theorem ks_row_local_box (hm : m < 1) (hM : 1 < M) (hd : 0 < d) (hn : 0 < n)
    (Z : Fin n → SqMat d) (i : Fin n) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (θs : SqMat d) (bs : ℝ) (H : Matrix (Iy d) (Iy d) ℝ),
      θs ∈ boxDomain d m M ∧
      looValue (boxDomain d m M) TighterWindow.frobPair frobRidge (boxBarrier m M) Z i β γ =
        looF TighterWindow.frobPair frobRidge Z i β θs bs + γ * boxBarrier m M θs ∧
      H.IsSymm ∧ (∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) ∧
      (∀ z, 0 ≤ alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)) ∧
      (∀ z, 0 ≤ insertionCost (boxDomain d m M) TighterWindow.frobPair frobRidge (boxBarrier m M)
        Z i β γ z) ∧
      (∀ z, insertionCost (boxDomain d m M) TighterWindow.frobPair frobRidge (boxBarrier m M)
        Z i β γ z ≤ (bs - TighterWindow.frobPair z θs) ^ 2 / (2 * n)) ∧
      (64 ≤ n * γ → ∀ z, (bs - TighterWindow.frobPair z θs) ^ 4 ≤ n * γ →
        |insertionCost (boxDomain d m M) TighterWindow.frobPair frobRidge (boxBarrier m M)
            Z i β γ z -
          (bs - TighterWindow.frobPair z θs) ^ 2 /
            (2 * (n + alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)))| ≤
          2 * |bs - TighterWindow.frobPair z θs| ^ 3 / (√γ * n * √n)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (0 : ℝ) < 2 / d := by positivity
  exact ks_row_local_generic (D := boxDomain d m M) (Bm := boxBarrier m M)
    (fun θ (hθ : θ ∈ boxDomain d m M) => ⟨hθ.1, hθ.2.2.2⟩)
    (fun θ hθ => boxBarrier_nonneg hm hM hθ) convex_coordDomBox
    (fun c => hessKBox m M (coordθ c)) (fun c => hessKBox_isSymm m M _)
    (fun c hc v => hessKBox_psd hc v) (fun c hc => barrierLineData_box hc) hd hn Z i hβ hγ
    (exists_minimizer_box hm hM hβ hl hγ (quadA_ridge Z i β) (quadG Z i) (quadC Z i β))

end Box

end EllipsoidFitting.TighterWindow.KS214
