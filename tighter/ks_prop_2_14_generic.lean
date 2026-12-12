import tighter.ks_box_line

/-!
# KS Proposition 2.14 (39) for a general domain and barrier on the trace-`d` slice (worker A05)

For a domain `D` of symmetric trace-`d` matrices and a barrier `Bm ≥ 0` on `D`:

* `exists_minimizerG` : the leave-one-out objective attains its infimum, given continuity on the
  feasible set and closed sublevel sets;
* `insertionCost_eq_insertionG`, `looValue_eq_minG` : the link between A06's `insertionCost`
  and the coordinate `insertion` of `tighter.ks_prop_2_14_objective`;
* `ks_row_local_generic` : `hloc` and (36), given `BarrierLineData` at every feasible point.
-/

open Matrix Real Set Filter Topology

set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d n : ℕ}

local notation "Iy" d => Fin (dirDim d) ⊕ Unit

theorem coordθ_coordOf_of {θ : SqMat d} (hH : θ.IsHermitian) (htr : θ.trace = d) :
    coordθ (coordOf θ) = θ := by
  have hH' : (θ - 1).IsHermitian := hH.sub isHermitian_one
  have htr' : (θ - 1).trace = 0 := by rw [Matrix.trace_sub, htr, Matrix.trace_one]; simp
  unfold coordθ coordOf
  rw [← dirE_span hH' htr']
  abel

/-- Feasible coordinates of a domain `D`. -/
def coordDomG (D : Set (SqMat d)) : Set (Fin (dirDim d) → ℝ) := {c | coordθ c ∈ D}

/-- A barrier in coordinates. -/
noncomputable def coordBG (Bm : SqMat d → ℝ) (c : Fin (dirDim d) → ℝ) : ℝ := Bm (coordθ c)

/-! ## Existence of the minimizer -/

theorem exists_minimizerG {A : Matrix (Iy d) (Iy d) ℝ} {β lam γ : ℝ} (hβ : 0 < β) (hl : 0 < lam)
    (hγ : 0 ≤ γ) (hA : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (g : (Iy d) → ℝ) (c₀ : ℝ)
    {Dc : Set (Fin (dirDim d) → ℝ)} {Bc : (Fin (dirDim d) → ℝ) → ℝ}
    (hBnn : ∀ c ∈ Dc, 0 ≤ Bc c) (h0 : pV (0 : (Iy d) → ℝ) ∈ Dc)
    (hcont : ContinuousOn (looObj A g c₀ γ Bc) {p | pV p ∈ Dc})
    (hcl : ∀ Mv : ℝ, IsClosed {p | pV p ∈ Dc ∧ looObj A g c₀ γ Bc p ≤ Mv}) :
    ∃ pstar : (Iy d) → ℝ, pV pstar ∈ Dc ∧
      ∀ p, pV p ∈ Dc → looObj A g c₀ γ Bc pstar ≤ looObj A g c₀ γ Bc p := by
  set G := looObj A g c₀ γ Bc
  set w := 2 * β * min lam 1
  have hw : 0 < w := by have := lt_min hl one_pos; positivity
  set g2 := √(∑ k, g k ^ 2)
  have hg2 : 0 ≤ g2 := Real.sqrt_nonneg _
  set Mv := G 0
  set L := {p | pV p ∈ Dc ∧ G p ≤ Mv}
  set K := |Mv - c₀|
  set Rb := 4 * g2 / w + 4 * K / w + 1
  have hLbd : L ⊆ Metric.closedBall 0 Rb := by
    intro p hp
    have hGp : G p ≤ Mv := hp.2
    have hl' := quadPart_lower hβ hl hA g c₀ p
    have hB := hBnn _ hp.1
    have hs := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k) :
      (0:ℝ) ≤ ∑ k, p k ^ 2)
    set x := √(∑ k, p k ^ 2)
    have hq : w / 2 * x ^ 2 - g2 * x ≤ K := by
      rw [hs]
      have : quadPart A g c₀ p ≤ Mv := by
        simp only [G, looObj] at hGp; nlinarith [mul_nonneg hγ hB]
      have := le_abs_self (Mv - c₀)
      simp only [K]
      linarith
    have hx := sqrt_le_of_quadratic hw hg2 (abs_nonneg _) (Real.sqrt_nonneg _) hq
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ hx
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => p k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have hLc : IsCompact L := (ProperSpace.isCompact_closedBall _ _).of_isClosed_subset (hcl Mv) hLbd
  have hLne : L.Nonempty := ⟨0, h0, le_rfl⟩
  obtain ⟨pstar, hpL, hmin⟩ := hLc.exists_isMinOn hLne (hcont.mono fun p hp => hp.1)
  refine ⟨pstar, hpL.1, fun p hp => ?_⟩
  by_cases hGp : G p ≤ Mv
  · exact hmin ⟨hp, hGp⟩
  · push Not at hGp
    have : G pstar ≤ Mv := hpL.2
    show G pstar ≤ G p
    linarith

/-! ## The link to `insertionCost` -/

section Link

variable {D : Set (SqMat d)} {Bm : SqMat d → ℝ}
  (hD : ∀ θ ∈ D, θ.IsHermitian ∧ θ.trace = d)
include hD

theorem coordθ_coordOfD {θ : SqMat d} (hθ : θ ∈ D) : coordθ (coordOf θ) = θ :=
  coordθ_coordOf_of (hD θ hθ).1 (hD θ hθ).2

variable (Z : Fin n → SqMat d) (i : Fin n) (β γ : ℝ)

theorem value_coordPtG (q : D × ℝ) :
    looF TighterWindow.frobPair frobRidge Z i β q.1.1 q.2 + γ * Bm q.1.1 =
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) (coordPt q.1.1 q.2) := by
  have h := looF_coord Z i β (coordPt q.1.1 q.2)
  rw [pV_coordPt, coordPt_inr, coordθ_coordOfD hD q.1.2] at h
  unfold looObj
  rw [← h, pV_coordPt]
  simp only [coordBG, coordθ_coordOfD hD q.1.2]

theorem feas_coordPtG (q : D × ℝ) : pV (coordPt q.1.1 q.2) ∈ coordDomG D := by
  show coordθ (coordOf q.1.1) ∈ D
  rw [coordθ_coordOfD hD q.1.2]; exact q.1.2

theorem resid_coordPtG (z : SqMat d) (q : D × ℝ) :
    q.2 - TighterWindow.frobPair z q.1.1 = alphaZ z ⬝ᵥ coordPt q.1.1 q.2 - z.trace := by
  have h := resid_coord z (coordPt q.1.1 q.2)
  rw [pV_coordPt, coordPt_inr, coordθ_coordOfD hD q.1.2] at h
  exact h

variable {Z i β γ}

theorem looValue_eq_minG {pstar : (Iy d) → ℝ} (hfeas : pV pstar ∈ coordDomG D)
    (hmin : ∀ p, pV p ∈ coordDomG D →
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) pstar ≤
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) p) :
    looValue D TighterWindow.frobPair frobRidge Bm Z i β γ =
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) pstar := by
  have hne : Nonempty (D × ℝ) := ⟨(⟨coordθ (pV pstar), hfeas⟩, 0)⟩
  have hbdd : BddBelow (Set.range fun q : D × ℝ =>
      looF TighterWindow.frobPair frobRidge Z i β q.1 q.2 + γ * Bm q.1) := by
    refine ⟨looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) pstar, ?_⟩
    rintro _ ⟨q, rfl⟩
    show _ ≤ looF TighterWindow.frobPair frobRidge Z i β q.1.1 q.2 + γ * Bm q.1.1
    rw [value_coordPtG hD]
    exact hmin _ (feas_coordPtG hD q)
  unfold looValue
  apply le_antisymm
  · have h := ciInf_le hbdd (⟨coordθ (pV pstar), hfeas⟩, pstar (Sum.inr ()))
    rw [value_coordPtG hD] at h
    simp only [coordPt_eq] at h
    exact h
  · exact le_ciInf fun q => by rw [value_coordPtG hD]; exact hmin _ (feas_coordPtG hD q)

theorem insertionCost_eq_insertionG (hBnn : ∀ θ ∈ D, 0 ≤ Bm θ) (hn : 0 < n) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) {pstar : (Iy d) → ℝ} (hfeas : pV pstar ∈ coordDomG D)
    (hmin : ∀ p, pV p ∈ coordDomG D →
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) pstar ≤
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) p) (z : SqMat d) :
    insertionCost D TighterWindow.frobPair frobRidge Bm Z i β γ z =
      insertion (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) (coordDomG D) pstar
        (alphaZ z) (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : Nonempty (D × ℝ) := ⟨(⟨coordθ (pV pstar), hfeas⟩, 0)⟩
  have hne' : Nonempty {p : (Iy d) → ℝ // pV p ∈ coordDomG D} := ⟨⟨pstar, hfeas⟩⟩
  set G := looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm)
  have hr : pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar)) =
      alphaZ z ⬝ᵥ pstar - z.trace := resid_coord z pstar
  have hins : ∀ p : (Iy d) → ℝ,
      (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar)) +
        alphaZ z ⬝ᵥ (p - pstar)) = alphaZ z ⬝ᵥ p - z.trace := by
    intro p; rw [hr, dotProduct_sub]; ring
  have hq : ∀ q : D × ℝ,
      objF TighterWindow.frobPair frobRidge (Function.update Z i z) β q.1.1 q.2 + γ * Bm q.1.1 =
        G (coordPt q.1.1 q.2) + (alphaZ z ⬝ᵥ coordPt q.1.1 q.2 - z.trace) ^ 2 / (2 * n) := by
    intro q
    rw [objF_update, ← resid_coordPtG hD z q]
    have := value_coordPtG hD Z i β γ (Bm := Bm) q
    simp only [G]
    linarith
  have hbddΦ := bddBelow_barrier (pair := TighterWindow.frobPair) (ρ := frobRidge)
    (Z := Function.update Z i z) (D := D) (B := Bm) hβ hγ frobRidge_nonneg hBnn
  have hbddI := insertion_bddBelow hmin (a := alphaZ z)
    (r := pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) hn'
  have hlv := looValue_eq_minG hD hfeas hmin
  unfold insertionCost barrierPhi
  rw [hlv]
  apply le_antisymm
  · unfold insertion
    refine le_ciInf fun p => ?_
    have h := ciInf_le hbddΦ (⟨coordθ (pV p.1), p.2⟩, p.1 (Sum.inr ()))
    rw [hq] at h
    simp only [coordPt_eq] at h
    rw [hins]
    linarith
  · have : insertion (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) (coordDomG D) pstar
        (alphaZ z) (pstar (Sum.inr ()) - TighterWindow.frobPair z (coordθ (pV pstar))) n +
        G pstar ≤ ⨅ q : D × ℝ, objF TighterWindow.frobPair frobRidge (Function.update Z i z) β
          q.1 q.2 + γ * Bm q.1 := by
      refine le_ciInf fun q => ?_
      have h := ciInf_le hbddI ⟨coordPt q.1.1 q.2, feas_coordPtG hD q⟩
      rw [hq]
      simp only at h
      rw [hins] at h
      unfold insertion
      linarith
    linarith

end Link

/-- **`hloc` and (36) for a general barrier on the trace-`d` slice.** -/
theorem ks_row_local_generic {D : Set (SqMat d)} {Bm : SqMat d → ℝ}
    (hD : ∀ θ ∈ D, θ.IsHermitian ∧ θ.trace = d) (hBnn : ∀ θ ∈ D, 0 ≤ Bm θ)
    (hconv : Convex ℝ (coordDomG D)) (Kf : (Fin (dirDim d) → ℝ) → Matrix (Fin (dirDim d)) (Fin (dirDim d)) ℝ)
    (hKs : ∀ c, (Kf c).IsSymm) (hKpsd : ∀ c ∈ coordDomG D, ∀ v, 0 ≤ v ⬝ᵥ (Kf c *ᵥ v))
    (hBLD : ∀ c ∈ coordDomG D, BarrierLineData (coordBG Bm) (coordDomG D) c (Kf c))
    (hd : 0 < d) (hn : 0 < n) (Z : Fin n → SqMat d) (i : Fin n) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hexist : ∃ pstar : (Iy d) → ℝ, pV pstar ∈ coordDomG D ∧ ∀ p, pV p ∈ coordDomG D →
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) pstar ≤
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ (coordBG Bm) p) :
    ∃ (θs : SqMat d) (bs : ℝ) (H : Matrix (Iy d) (Iy d) ℝ),
      θs ∈ D ∧
      looValue D TighterWindow.frobPair frobRidge Bm Z i β γ =
        looF TighterWindow.frobPair frobRidge Z i β θs bs + γ * Bm θs ∧
      H.IsSymm ∧ (∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) ∧
      (∀ z, 0 ≤ alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)) ∧
      (∀ z, 0 ≤ insertionCost D TighterWindow.frobPair frobRidge Bm Z i β γ z) ∧
      (∀ z, insertionCost D TighterWindow.frobPair frobRidge Bm Z i β γ z ≤
        (bs - TighterWindow.frobPair z θs) ^ 2 / (2 * n)) ∧
      (64 ≤ n * γ → ∀ z, (bs - TighterWindow.frobPair z θs) ^ 4 ≤ n * γ →
        |insertionCost D TighterWindow.frobPair frobRidge Bm Z i β γ z -
          (bs - TighterWindow.frobPair z θs) ^ 2 /
            (2 * (n + alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)))| ≤
          2 * |bs - TighterWindow.frobPair z θs| ^ 3 / (√γ * n * √n)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (0 : ℝ) < 2 / d := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨pstar, hfeas, hmin⟩ := hexist
  have hK := hKpsd _ hfeas
  have hHs := hess_isSymm (γ := γ) (quadA_isSymm Z i β) (hKs (pV pstar))
  have hHr := hess_lower (quadA_ridge Z i β) hγ.le hK
  refine ⟨coordθ (pV pstar), pstar (Sum.inr ()), quadA Z i β + γ • liftK (Kf (pV pstar)),
    hfeas, ?_, hHs, hHr, ?_, ?_, ?_, ?_⟩
  · rw [looValue_eq_minG hD hfeas hmin]
    have := value_coordPtG hD Z i β γ (Bm := Bm) (⟨coordθ (pV pstar), hfeas⟩, pstar (Sum.inr ()))
    simp only [coordPt_eq] at this
    exact this.symm
  · intro z; exact inv_quad_nonneg hβ hl hHs hHr (alphaZ z)
  · intro z
    rw [insertionCost_eq_insertionG hD hBnn hn hβ.le hγ.le hfeas hmin]
    exact insertion_nonneg hmin hfeas hn'
  · intro z
    rw [insertionCost_eq_insertionG hD hBnn hn hβ.le hγ.le hfeas hmin]
    exact insertion_le hmin hfeas hn'
  · intro hnγ z hr
    rw [insertionCost_eq_insertionG hD hBnn hn hβ.le hγ.le hfeas hmin]
    exact insertion_quadratic_approx (quadA_isSymm Z i β) (hKs _) hK (quadA_ridge Z i β)
      hβ hl hconv hfeas hmin (hBLD _ hfeas) hn' hγ hnγ (alphaZ z) hr

end EllipsoidFitting.TighterWindow.KS214
