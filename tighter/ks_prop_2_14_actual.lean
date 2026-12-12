import tighter.ks_prop_2_14_matrix

/-!
# KS Proposition 2.14 (39) for the actual leave-one-out objective (worker A05)

`ks_row_local_actual` discharges the per-row hypothesis `hloc` (with the sandwich (36)) for the
objective of `comparison_lindeberg` on `R_d°` with `B₊ = -log det`, `ρ = frobRidge`, pairing
`frobPair`: the leave-one-out minimizer exists, its value is `looValue`, and with
`r(z) = b⋆ - ⟨z, θ⋆⟩`, `ℓ(z) = a(z)ᵀ H⁻¹ a(z)` (`H` the Hessian in orthonormal coordinates),

  `|Δᵢ(z) - r²/(2(n+ℓ))| ≤ 2|r|³/(√γ n √n)`  whenever `nγ ≥ 64`, `r⁴ ≤ nγ`.
-/

open Matrix Real Set Filter Topology

set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d n : ℕ}

local notation "Iy" d => Fin (dirDim d) ⊕ Unit

section Link

variable (Z : Fin n → SqMat d) (i : Fin n) (β γ : ℝ)

theorem value_coordPt (q : traceDomain d × ℝ) :
    looF TighterWindow.frobPair frobRidge Z i β q.1.1 q.2 + γ * logDetBarrier q.1.1 =
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB (coordPt q.1.1 q.2) :=
  looObj_coordPt Z i β γ q.1.2 q.2

theorem feas_coordPt (q : traceDomain d × ℝ) : pV (coordPt q.1.1 q.2) ∈ coordDom d := by
  show coordθ (coordOf q.1.1) ∈ traceDomain d
  rw [coordθ_coordOf q.1.2]; exact q.1.2

theorem resid_coordPt (z : SqMat d) (q : traceDomain d × ℝ) :
    q.2 - TighterWindow.frobPair z q.1.1 = alphaZ z ⬝ᵥ coordPt q.1.1 q.2 - z.trace := by
  have h := resid_coord z (coordPt q.1.1 q.2)
  rw [pV_coordPt, coordPt_inr, coordθ_coordOf q.1.2] at h
  exact h

variable {Z i β γ}

theorem looValue_eq_min (_hβ : 0 ≤ β) (_hγ : 0 ≤ γ) {pstar : (Iy d) → ℝ}
    (hfeas : pV pstar ∈ coordDom d)
    (hmin : ∀ p, pV p ∈ coordDom d → looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB pstar ≤
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB p) :
    looValue (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z i β γ =
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB pstar := by
  have hne : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  have hbdd : BddBelow (Set.range fun q : traceDomain d × ℝ =>
      looF TighterWindow.frobPair frobRidge Z i β q.1.1 q.2 + γ * logDetBarrier q.1.1) := by
    refine ⟨looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB pstar, ?_⟩
    rintro _ ⟨q, rfl⟩
    show _ ≤ looF TighterWindow.frobPair frobRidge Z i β q.1.1 q.2 + γ * logDetBarrier q.1.1
    rw [value_coordPt]
    exact hmin _ (feas_coordPt q)
  unfold looValue
  apply le_antisymm
  · have h := ciInf_le hbdd (⟨coordθ (pV pstar), hfeas⟩, pstar (Sum.inr ()))
    rw [value_coordPt] at h
    simp only [coordPt_eq] at h
    exact h
  · exact le_ciInf fun q => by rw [value_coordPt]; exact hmin _ (feas_coordPt q)

theorem insertionCost_eq_insertion (hn : 0 < n) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {pstar : (Iy d) → ℝ}
    (hfeas : pV pstar ∈ coordDom d)
    (hmin : ∀ p, pV p ∈ coordDom d → looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB pstar ≤
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB p) (z : SqMat d) :
    insertionCost (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z i β γ z =
      insertion (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB (coordDom d) pstar (alphaZ z)
        (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  have hne' : Nonempty {p : (Iy d) → ℝ // pV p ∈ coordDom d} := ⟨⟨pstar, hfeas⟩⟩
  set G := looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordB (d := d))
  have hr : pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar)) =
      alphaZ z ⬝ᵥ pstar - z.trace := resid_coord z pstar
  have hins : ∀ p : (Iy d) → ℝ,
      (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar)) +
        alphaZ z ⬝ᵥ (p - pstar)) = alphaZ z ⬝ᵥ p - z.trace := by
    intro p; rw [hr, dotProduct_sub]; ring
  -- the value of the inserted objective at `q`
  have hq : ∀ q : traceDomain d × ℝ,
      objF TighterWindow.frobPair frobRidge (Function.update Z i z) β q.1.1 q.2 + γ * logDetBarrier q.1.1 =
        G (coordPt q.1.1 q.2) + (alphaZ z ⬝ᵥ coordPt q.1.1 q.2 - z.trace) ^ 2 / (2 * n) := by
    intro q
    rw [objF_update, ← resid_coordPt z q]
    have := value_coordPt Z i β γ q
    simp only [G]
    linarith
  have hbddΦ := bddBelow_barrier (pair := TighterWindow.frobPair) (ρ := frobRidge)
    (Z := Function.update Z i z) (D := traceDomain d) (B := logDetBarrier) hβ hγ frobRidge_nonneg
    (fun θ hθ => logDetBarrier_nonneg hθ)
  have hbddI := insertion_bddBelow hmin (a := alphaZ z)
    (r := pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) hn'
  have hlv := looValue_eq_min hβ hγ hfeas hmin
  unfold insertionCost barrierPhi
  rw [hlv]
  apply le_antisymm
  · -- `Φ - G⋆ ≤ insertion`
    unfold insertion
    refine le_ciInf fun p => ?_
    have h := ciInf_le hbddΦ (⟨coordθ (pV p.1), p.2⟩, p.1 (Sum.inr ()))
    rw [hq] at h
    simp only [coordPt_eq] at h
    rw [hins]
    linarith
  · -- `insertion ≤ Φ - G⋆`
    have : insertion (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB (coordDom d) pstar (alphaZ z)
        (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) n + G pstar ≤
        ⨅ q : traceDomain d × ℝ, objF TighterWindow.frobPair frobRidge (Function.update Z i z) β
          q.1.1 q.2 + γ * logDetBarrier q.1.1 := by
      refine le_ciInf fun q => ?_
      have h := ciInf_le hbddI ⟨coordPt q.1.1 q.2, feas_coordPt q⟩
      rw [hq]
      simp only at h
      rw [hins] at h
      unfold insertion
      linarith
    linarith

end Link

/-- **The hypothesis `hloc` (and the sandwich (36)) for the actual objective.** For the
leave-one-out objective on `R_d°` with `B₊ = -log det` there are a minimizer `(θ⋆, b⋆)` (value
`looValue`) and a symmetric `H ⪰ 2β diag(λ, …, λ, 1)` (`λ = 2/d`, orthonormal coordinates) such
that, with `r(z) = b⋆ - ⟨z, θ⋆⟩` and `ℓ(z) = a(z)ᵀ H⁻¹ a(z)`: `ℓ ≥ 0`, `0 ≤ Δ ≤ r²/(2n)`, and
`|Δ - r²/(2(n+ℓ))| ≤ 2|r|³/(√γ n √n)` whenever `nγ ≥ 64` and `r⁴ ≤ nγ`. -/
theorem ks_row_local_actual (hd : 0 < d) (hn : 0 < n) (Z : Fin n → SqMat d) (i : Fin n)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (θs : SqMat d) (bs : ℝ) (H : Matrix (Iy d) (Iy d) ℝ),
      θs ∈ traceDomain d ∧
      looValue (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z i β γ =
        looF TighterWindow.frobPair frobRidge Z i β θs bs + γ * logDetBarrier θs ∧
      H.IsSymm ∧ (∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) ∧
      (∀ z, 0 ≤ alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)) ∧
      (∀ z, 0 ≤ insertionCost (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        Z i β γ z) ∧
      (∀ z, insertionCost (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        Z i β γ z ≤ (bs - TighterWindow.frobPair z θs) ^ 2 / (2 * n)) ∧
      (64 ≤ n * γ → ∀ z, (bs - TighterWindow.frobPair z θs) ^ 4 ≤ n * γ →
        |insertionCost (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z i β γ z -
          (bs - TighterWindow.frobPair z θs) ^ 2 /
            (2 * (n + alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)))| ≤
          2 * |bs - TighterWindow.frobPair z θs| ^ 3 / (√γ * n * √n)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (0 : ℝ) < 2 / d := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨pstar, hfeas, hmin⟩ := exists_minimizer hβ hl hγ (quadA_ridge Z i β) (quadG Z i)
    (quadC Z i β)
  have hK := hessK_psd hfeas
  have hHs := hess_isSymm (γ := γ) (quadA_isSymm Z i β) (hessK_isSymm (coordθ (pV pstar)))
  have hHr := hess_lower (quadA_ridge Z i β) hγ.le hK
  refine ⟨coordθ (pV pstar), pstar (Sum.inr ()),
    quadA Z i β + γ • liftK (hessK (coordθ (pV pstar))), hfeas, ?_, hHs, hHr, ?_, ?_, ?_, ?_⟩
  · rw [looValue_eq_min hβ.le hγ.le hfeas hmin, looObj_coordPt Z i β γ hfeas, coordPt_eq]
  · intro z; exact inv_quad_nonneg hβ hl hHs hHr (alphaZ z)
  · intro z
    rw [insertionCost_eq_insertion hn hβ.le hγ.le hfeas hmin]
    exact insertion_nonneg hmin hfeas hn'
  · intro z
    rw [insertionCost_eq_insertion hn hβ.le hγ.le hfeas hmin]
    exact insertion_le hmin hfeas hn'
  · intro hnγ z hr
    rw [insertionCost_eq_insertion hn hβ.le hγ.le hfeas hmin]
    exact insertion_quadratic_approx (quadA_isSymm Z i β) (hessK_isSymm _) hK (quadA_ridge Z i β)
      hβ hl convex_coordDom hfeas hmin (barrierLineData_logDet hfeas) hn' hγ hnγ (alphaZ z) hr

end EllipsoidFitting.TighterWindow.KS214
