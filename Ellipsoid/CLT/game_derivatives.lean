import Ellipsoid.CLT.separator_soft_rows

/-! # Third derivatives of a finite affine game

Each payoff reads one coordinate, allowing arbitrary coincidences between
coordinates. Averaging the cubed slopes over both players gives the same
derivative estimate in either order of play.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset Offset.Gibbs

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Average over the minimizing player's soft choice and the maximizing
player's conditional soft choice. -/
def pairMean (β : ℝ) (u h : I → J → ℝ) :=
  ∑ i, (exp (-β * smooth (-β) (u i)) / (∑ r, exp (-β * smooth (-β) (u r)))) *
    ∑ j, (exp (β * u i j) / (∑ s, exp (β * u i s))) * h i j

/-- A common scale for the first three moments, exact at order three.
The inequality for the second moment follows by averaging
`(f - v)²(2f + v) ≥ 0` at the root mean square `v`. -/
private theorem moment_scale [Nonempty J] (S : J → SoftTest K) (β : ℝ) (x : K → ℝ)
    (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) (hu : ∀ j, f j ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ avg S β x f ≤ t ∧
      avg S β x (fun j => f j^2) ≤ t^2 ∧ t^3 = avg S β x (fun j => f j^3) := by
  have hm : avg S β x (fun j => f j^3) ∈ Set.Icc ((0:ℝ)^3) (1^3) := by
    rw [zero_pow (by decide : 3 ≠ 0),one_pow]
    exact ⟨avg_nonneg _ _ _ (fun j => pow_nonneg (hf j) _),
      (avg_mono _ _ _ (fun j => pow_le_one₀ (hf j) (hu j))).trans_eq (avg_const _ _ _ _)⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (f:=fun t : ℝ => t^3) zero_le_one
    (by fun_prop) hm
  let v := √(avg S β x (fun j => f j^2))
  have hv : 0 ≤ v := sqrt_nonneg _
  have hv2 : v^2 = avg S β x (fun j => f j^2) :=
    sq_sqrt (avg_nonneg _ _ _ (fun _ => sq_nonneg _))
  have hv3 : v^3 ≤ avg S β x (fun j => f j^3) := by
    have h : 0 ≤ avg S β x (fun j => 2*f j^3 - (3*v)*f j^2 + v^3) :=
      avg_nonneg _ _ _ fun j => by
        linarith only [mul_nonneg (sq_nonneg (f j-v)) (show 0 ≤ 2*f j+v by linarith [hf j])]
    rw [avg_add,avg_sub,avg_mul,avg_mul,avg_const,← hv2] at h
    linarith only [h]
  have hvt := (pow_le_pow_iff_left₀ hv ht.1 (by decide : (3:ℕ) ≠ 0)).mp (hv3.trans_eq he.symm)
  have h2 := hv2.symm.le.trans (pow_le_pow_left₀ hv hvt 2)
  exact ⟨t,ht.1,ht.2,(pow_le_pow_iff_left₀ (avg_nonneg _ _ _ hf) ht.1
    (by decide : (2:ℕ) ≠ 0)).mp ((avg_sq S β x f).trans h2),h2,he⟩

variable [Nonempty I] [Nonempty J]

private def payoff [DecidableEq K] (c a : ℝ) (j : K) : SoftTest K where
  F u := c + a * u j
  d1 _ k := if k=j then a else 0
  d2 _ _ _ := 0
  d3 _ _ _ _ := 0
  cont := by fun_prop
  cont1 _ := continuous_const
  cont2 _ _ := continuous_const
  cont3 _ _ _ := continuous_const
  chain := by
    intro v w t h
    simpa [ite_mul] using ((h j).const_mul a).const_add c
  chain1 := by
    intro i v w t h
    simp
    exact hasDerivAt_const _ _
  chain2 := by
    intro i k v w t h
    simp
    exact hasDerivAt_const _ _

/-- The total third derivative is bounded by a Gibbs average of the cubed
slopes. The coordinate and its slope may depend on both players' choices.
Paper: One comparison for two orders of play, derivative estimate for equation (24). -/
theorem game_derivatives [Nonempty K] [DecidableEq K] (w a : I → J → ℝ) (k : I → J → K) {β : ℝ}
    (hβ : 0 < β) (ha : ∀ i j, |a i j| ≤ 1) :
    ∃ D : Offset.Derivatives K (24*(1+β^2)),
      (∀ x, D.F x = minmax β (fun i j => w i j + a i j * x (k i j))) ∧
      ∀ x, D.m3 x ≤ 24*β^2*pairMean β (fun i j => w i j + a i j * x (k i j))
        (fun i j => |a i j|^3) := by
  let S (i : I) (j : J) := payoff (w i j) (a i j) (k i j)
  let T (i : I) := combine (S i) (-β) (neg_ne_zero.mpr hβ.ne')
  let D := combine T β hβ.ne'
  have bounds (x : K → ℝ) : D.m1 x ≤ 1 ∧ D.m2 x ≤ 4*β ∧ D.m3 x ≤ 24*β^2 ∧
      D.m3 x ≤ 24*β^2*pairMean β (fun i j => w i j + a i j * x (k i j))
        (fun i j => |a i j|^3) := by
    choose t ht hu h1 h2 h3 using fun i =>
      moment_scale (S i) (-β) x (fun j => |a i j|) (fun _ => abs_nonneg _) (ha i)
    have inner (i : I) : (T i).m1 x ≤ t i ∧ (T i).m2 x ≤ 2*β*t i^2 ∧
        (T i).m3 x ≤ 6*β^2*t i^3 := by
      have b := moment_bounds (S i) (-β) x (neg_ne_zero.mpr hβ.ne')
        (fun j => |a i j|) (fun _ => abs_nonneg _) (b:=0) (c:=0) le_rfl (by
          intro j
          simp [S,payoff,SoftTest.m1,SoftTest.m2,SoftTest.m3,apply_ite abs])
      simp only [abs_neg,abs_of_pos hβ,zero_add,mul_zero,zero_mul] at b
      exact ⟨b.1.trans (h1 i),b.2.1.trans (mul_le_mul_of_nonneg_left (h2 i) (by positivity)),
        b.2.2.trans_eq (by rw [h3 i])⟩
    have b := moment_bounds T β x hβ.ne' t ht (b:=2*β) (c:=6*β^2) (by positivity) inner
    rw [abs_of_pos hβ,show 2*β+2*β = 4*β by ring,
      show 6*β^2+6*(2*β)*β+6*β^2 = 24*β^2 by ring] at b
    have unit (n : ℕ) : avg T β x (fun i => t i^n) ≤ 1 :=
      (avg_mono _ _ _ (fun i => pow_le_one₀ (ht i) (hu i))).trans_eq (avg_const _ _ _ _)
    refine ⟨b.1.trans ((avg_mono _ _ _ hu).trans_eq (avg_const _ _ _ _)),
      b.2.1.trans (mul_le_of_le_one_right (by positivity) (unit 2)),
      b.2.2.trans (mul_le_of_le_one_right (by positivity) (unit 3)),b.2.2.trans_eq ?_⟩
    simp_rw [h3]
    simp only [pairMean,avg,prob,Z,wt,T,S,combine,payoff,neg_neg]
  refine ⟨D.withBounds (by positivity) ?_,fun _ => rfl,fun x => (bounds x).2.2.2⟩
  intro x
  obtain ⟨h1,h2,h3,_⟩ := bounds x
  exact ⟨h1.trans (by linarith only [sq_nonneg β]),
    h2.trans (by nlinarith only [sq_nonneg β,sq_nonneg (β-1)]),h3.trans (by linarith)⟩

end EllipsoidFitting.CriticalCLT.Separator.Soft
