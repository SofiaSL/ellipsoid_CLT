import proof.seed.families

/-!
# The seed collision response at the long cap

On the seed budget window the long cap is the logarithmic cap `⌈κ log d⌉₊`. The collision response
has radius `C d^(-1/2+η)` there for every fixed positive η. The original seed comparison uses its weaker consequence at
radius `C d^(-1/180)`. The estimate comes from the exact
decomposition of the response into `1 − Π` and `𝓡` applied to four first-order family sequences
and two second-order rests, minus the inverse-polynomial error: four family events, two Frobenius
events and a deterministic error bound, with total failure at most `(4/32) d^(-2)`.
-/

open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace RemainingScaffold

open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- On the seed budget the long cap is the logarithmic cap. -/
theorem longCap_eq_ceil_of_budget {κ : ℝ} (hκ : 1 ≤ κ) {d N : ℕ}
    (hbudget : (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ)) :
    MPInverse.mpLongInverseCap κ d N = ⌈κ * Real.log (d : ℝ)⌉₊ := by
  unfold MPInverse.mpLongInverseCap
  apply max_eq_right
  have hN : (N : ℝ) ≤ Real.log (d : ℝ) := by
    simp only [rawVertexBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_zero] at hbudget
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1 : Real.log (d : ℝ) ≤ κ * Real.log (d : ℝ) := by nlinarith
  exact_mod_cast hN.trans (h1.trans (Nat.le_ceil _))

/-- The bound at the long cap and the original seed radius, on the whole budget window, follows
from the N-free bound at the logarithmic cap and radius `C d^(-1/180)`. -/
theorem seed_collision_response_of_log_cap (κ : ℝ) (hκ : 1 ≤ κ) (f : ENNReal)
    (hmain : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) ⌈κ * Real.log (d : ℝ)⌉₊)
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ f * smallFailure d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) (MPInverse.mpLongInverseCap κ d N))
          (C * seedRadius ε d N seedMiddleRatio)} ≤ f * smallFailure d := by
  obtain ⟨C, hC, hev⟩ := hmain
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with d hd hd2 N hbudget
  rw [longCap_eq_ceil_of_budget hκ hbudget]
  have hr : C * (d : ℝ) ^ (-1 / 180 : ℝ) ≤ C * seedRadius ε d N seedMiddleRatio :=
    mul_le_mul_of_nonneg_left (rpow_neg_one_div_180_le_seedRadius hd2 hbudget) hC.le
  refine (measure_mono ?_).trans hd
  intro v hv
  exact ⟨hv.1, hv.2.1, fun hq => hv.2.2 (hq.mono hr)⟩

section

open PatternExpansion BipartiteShape

/-! ### Members of the seed families -/

/-- The traversal of a family member: the seed traversal of its first-order term. -/
private noncomputable def seedFamilyTraversal {n : ℕ} {rooted : Bool} (i : SeedFamily n rooted) :
    GeometricWord.Traversal (seedFamilyShape i).toShape :=
  seedFirstTraversal i.1.val (mem_seedFirst_of_mem_seedFirstOf i.2.property)

/-- A non-rooted member has no root: if a square meets each boundary circle once, then another
square meets a boundary circle. -/
private theorem not_rooted_of_free {n : ℕ} (i : SeedFamily n false)
    (t : Fin (seedFamilyShape i).toShape.squares)
    (hL : (seedFamilyShape i).toShape.index t (seedFamilyShape i).toShape.left = 1)
    (hR : (seedFamilyShape i).toShape.index t (seedFamilyShape i).toShape.right = 1) :
    ∃ u, u ≠ t ∧ ((seedFamilyShape i).toShape.index u (seedFamilyShape i).toShape.left ≠ 0 ∨
      (seedFamilyShape i).toShape.index u (seedFamilyShape i).toShape.right ≠ 0) := by
  have hfree : i.2.val ∈ seedFirst i.1.val \ seedFirstRooted i.1.val := i.2.property
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hfree
  by_contra hcon
  push Not at hcon
  exact h2 (Finset.mem_filter.mpr ⟨h1, t, hL, hR, fun u hu => hcon u hu⟩)

/-- The root of a rooted member, chosen from `seedFirstRooted`. -/
private noncomputable def seedFamilyRoot {n : ℕ} (i : SeedFamily n true) :
    Fin (seedFamilyShape i).toShape.squares :=
  Classical.choose
    (Finset.mem_filter.mp (show i.2.val ∈ seedFirstRooted i.1.val from i.2.property)).2

/-- Both boundary circles of a rooted member are `h₁`-leaves of its root and meet no other
square. -/
private theorem seedFamilyRoot_spec {n : ℕ} (i : SeedFamily n true) :
    (seedFamilyShape i).toShape.index (seedFamilyRoot i) (seedFamilyShape i).toShape.left = 1 ∧
      (seedFamilyShape i).toShape.index (seedFamilyRoot i)
          (seedFamilyShape i).toShape.right = 1 ∧
      ∀ u, u ≠ seedFamilyRoot i →
        (seedFamilyShape i).toShape.index u (seedFamilyShape i).toShape.left = 0 ∧
        (seedFamilyShape i).toShape.index u (seedFamilyShape i).toShape.right = 0 :=
  Classical.choose_spec
    (Finset.mem_filter.mp (show i.2.val ∈ seedFirstRooted i.1.val from i.2.property)).2

/-! ### The boundary members `M(3,1)` and `M(1,1)` -/

/-- The square of `M(3,1)` has index `3 ≠ 1` at the left boundary circle. -/
private theorem oneSquare31_index_left_ne_one
    (t : Fin (GeometricWord.oneSquareFramed 3 1).toShape.squares) :
    (GeometricWord.oneSquareFramed 3 1).toShape.index t
      (GeometricWord.oneSquareFramed 3 1).toShape.left ≠ 1 := by
  obtain rfl : t = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  decide

/-- The square of `M(1,1)` meets each boundary circle once. -/
private theorem oneSquare11_index (c : Fin (GeometricWord.oneSquareFramed 1 1).toShape.circles) :
    (GeometricWord.oneSquareFramed 1 1).toShape.index ⟨0, Nat.zero_lt_one⟩ c = 1 := by
  revert c
  decide

/-- The row of the square of `M(1,1)` sums to two, so it is not an inner pair. -/
private theorem oneSquare11_rowSum_ne_four
    (t : Fin (GeometricWord.oneSquareFramed 1 1).toShape.squares) :
    (∑ w, (GeometricWord.oneSquareFramed 1 1).toShape.index t w) ≠ 4 := by
  obtain rfl : t = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  decide

/-! ### The image families -/

/-- The shapes of an image family: its members and the boundary member. -/
private noncomputable abbrev imageFamilyShape (n : ℕ) (rooted : Bool) :
    SeedFamily n rooted ⊕ Unit → FramedShape :=
  Sum.elim (seedFamilyShape (n := n) (rooted := rooted)) fun _ : Unit => boundaryShape rooted

/-- The square-rooted traversal of the boundary member. -/
private noncomputable def boundaryTraversal :
    ∀ rooted : Bool, GeometricWord.Traversal (boundaryShape rooted).toShape
  | true => GeometricWord.baseTraversal 1 1 (by norm_num) (by norm_num)
  | false => GeometricWord.baseTraversal 3 1 (by norm_num) (by norm_num)

/-- The traversals of an image family. -/
private noncomputable def imageFamilyTraversal {n : ℕ} {rooted : Bool} :
    ∀ i : SeedFamily n rooted ⊕ Unit, GeometricWord.Traversal (imageFamilyShape n rooted i).toShape
  | .inl i => seedFamilyTraversal i
  | .inr _ => boundaryTraversal rooted

/-- The roots of the rooted image family; `M(1,1)` is rooted at its square. -/
private noncomputable def imageFamilyRoot {n : ℕ} :
    ∀ i : SeedFamily n true ⊕ Unit, Fin (imageFamilyShape n true i).toShape.squares
  | .inl i => seedFamilyRoot i
  | .inr _ => ⟨0, Nat.zero_lt_one⟩

/-! ### Failure and radius sums -/

/-- The union bound over six events. -/
private theorem measure_le_of_subset_union_six {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S S1 S2 S3 S4 S5 S6 : Set Ω} {x1 x2 x3 x4 x5 x6 : ENNReal}
    (hS : S ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) (h1 : μ S1 ≤ x1) (h2 : μ S2 ≤ x2)
    (h3 : μ S3 ≤ x3) (h4 : μ S4 ≤ x4) (h5 : μ S5 ≤ x5) (h6 : μ S6 ≤ x6) :
    μ S ≤ x1 + x2 + x3 + x4 + x5 + x6 := by
  refine (measure_mono hS).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ h6)
  refine (measure_union_le _ _).trans (add_le_add ?_ h5)
  refine (measure_union_le _ _).trans (add_le_add ?_ h4)
  refine (measure_union_le _ _).trans (add_le_add ?_ h3)
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- Eventual comparisons of the caps `⌈κ log d⌉₊` and `⌈8 log d⌉₊` with `log d`. -/
private theorem eventually_log_caps (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, 20 ≤ d ∧ 2 ≤ ⌈κ * Real.log (d : ℝ)⌉₊ ∧
      8 * Real.log (d : ℝ) ≤ ((⌈κ * Real.log (d : ℝ)⌉₊ - 2 : ℕ) : ℝ) ∧
      ((⌈κ * Real.log (d : ℝ)⌉₊ : ℕ) : ℝ) ≤ κ * Real.log (d : ℝ) + 1 ∧
      ((⌈8 * Real.log (d : ℝ)⌉₊ : ℕ) : ℝ) ≤ 9 * Real.log (d : ℝ) ∧
      1 ≤ Real.log (d : ℝ) := by
  filter_upwards [eventually_ge_atTop (20 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with d hd hlog
  have hlog1 : (1 : ℝ) ≤ Real.log (d : ℝ) := hlog
  have hκl : 1280 * Real.log (d : ℝ) ≤ κ * Real.log (d : ℝ) :=
    mul_le_mul_of_nonneg_right hκ (by linarith)
  have hc1 : κ * Real.log (d : ℝ) ≤ (⌈κ * Real.log (d : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈κ * Real.log (d : ℝ)⌉₊ : ℝ) < κ * Real.log (d : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hk1 : (⌈8 * Real.log (d : ℝ)⌉₊ : ℝ) < 8 * Real.log (d : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 ≤ ⌈κ * Real.log (d : ℝ)⌉₊ := by
    have h2r : (2 : ℝ) ≤ (⌈κ * Real.log (d : ℝ)⌉₊ : ℝ) := by linarith
    exact_mod_cast h2r
  refine ⟨hd, h2, ?_, hc2.le, by linarith, hlog1⟩
  rw [Nat.cast_sub h2]
  push_cast
  linarith

/-- At a logarithmic horizon the cubic loss uses only half of an arbitrarily small
positive exponent slack. -/
private theorem eventually_radius_sum_le (CP : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ K : ℕ, (K : ℝ) ≤ 9 * Real.log (d : ℝ) →
      2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ (-(1/2-η/2)) +
                2 * ((K : ℝ) + 3) * (d : ℝ) ^ (-(1/2-η/2)) +
              500001 * ((K : ℝ) + 3) ^ 3 * (d : ℝ) ^ (-(1/2-η/2)) +
            2101 * ((K : ℝ) + 3) ^ 2 * (d : ℝ) ^ (-(1/2-η/2)) +
          2 * (d : ℝ) ^ (-(1/2-η/2)) + 2000 * (d : ℝ) ^ (-(1/2-η/2)) +
        CP * (d : ℝ) ^ (-2 : ℝ) ≤ (506207*12^3+|CP|+1) * (d : ℝ) ^ (-(1/2-η)) := by
  have hlog := (isLittleO_log_rpow_atTop (by linarith : 0 < η/6)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.bound zero_lt_one,eventually_ge_atTop (1 : ℕ)] with d hl hd K hK
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hlog0 := Real.log_nonneg hd1
  have hlog' : Real.log (d : ℝ) ≤ (d : ℝ)^(η/6) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg hlog0,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _), one_mul] using hl
  have hpow := Real.one_le_rpow hd1 (show 0 ≤ η/6 by linarith)
  have hcube : ((K : ℝ)+3)^3 ≤ 12^3*(d : ℝ)^(η/2) := by
    calc _ ≤ (12*(d : ℝ)^(η/6))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
         _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hd0.le]; congr 2; push_cast; ring
  let ρ := (d : ℝ)^(-(1/2-η/2))
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hd0.le _
  have h2 := mul_le_mul_of_nonneg_right (show ((K : ℝ)+3)^2 ≤ ((K : ℝ)+3)^3 by nlinarith) hρ
  have h3 := mul_le_mul_of_nonneg_right (show (K : ℝ)+3 ≤ ((K : ℝ)+3)^3 by nlinarith) hρ
  have h0 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ((K : ℝ)+3)^3 by nlinarith) hρ
  have hprod : (d : ℝ)^(η/2)*ρ = (d : ℝ)^(-(1/2-η)) := by
    dsimp [ρ]; rw [←Real.rpow_add hd0]; congr 1; ring
  have htotal : ((K : ℝ)+3)^3*ρ ≤ 12^3*(d : ℝ)^(-(1/2-η)) := by
    rw [←hprod, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right hcube hρ
  have hCP : CP*(d : ℝ)^(-2 : ℝ) ≤ |CP| *(d : ℝ)^(-(1/2-η)) :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
      (Real.rpow_nonneg hd0.le _) (abs_nonneg _)
  change 2101*((K : ℝ)+3)^2*ρ + 2*((K : ℝ)+3)*ρ + 500001*((K : ℝ)+3)^3*ρ +
    2101*((K : ℝ)+3)^2*ρ + 2*ρ + 2000*ρ + _ ≤ _
  linarith [Real.rpow_nonneg hd0.le (-(1/2-η))]

/-- `ENNReal.ofReal` is additive on six nonnegative reals. -/
private theorem ofReal_add_six {a1 a2 a3 a4 a5 a6 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) :
    ENNReal.ofReal a1 + ENNReal.ofReal a2 + ENNReal.ofReal a3 + ENNReal.ofReal a4 +
        ENNReal.ofReal a5 + ENNReal.ofReal a6 =
      ENNReal.ofReal (a1 + a2 + a3 + a4 + a5 + a6) := by
  have h12 : 0 ≤ a1 + a2 := by linarith
  have h123 : 0 ≤ a1 + a2 + a3 := by linarith
  have h1234 : 0 ≤ a1 + a2 + a3 + a4 := by linarith
  have h12345 : 0 ≤ a1 + a2 + a3 + a4 + a5 := by linarith
  rw [ENNReal.ofReal_add h12345 h6, ENNReal.ofReal_add h1234 h5, ENNReal.ofReal_add h123 h4,
    ENNReal.ofReal_add h12 h3, ENNReal.ofReal_add h1 h2]

/-- `6 x^(-4) + (4K+14) x^(-5) ≤ (4/32) x^(-2)` once `K ≤ 9x` and `x ≥ 20`, in `ENNReal`. -/
private theorem failure_sum_le {x K : ℝ} (hx : 20 ≤ x) (hK0 : 0 ≤ K) (hK : K ≤ 9 * x) :
    ENNReal.ofReal ((K + 3) * x ^ (-5 : ℝ) + 2 * x ^ (-4 : ℝ)) +
            ENNReal.ofReal ((K + 3) * x ^ (-5 : ℝ) + x ^ (-4 : ℝ)) +
          ENNReal.ofReal ((K + 3) * x ^ (-5 : ℝ) + 2 * x ^ (-4 : ℝ)) +
        ENNReal.ofReal ((K + 3) * x ^ (-5 : ℝ) + x ^ (-4 : ℝ)) +
      ENNReal.ofReal (x ^ (-5 : ℝ)) + ENNReal.ofReal (x ^ (-5 : ℝ)) ≤
    (4 / 32 : ENNReal) * ENNReal.ofReal (x ^ (-2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h5 : 0 < x ^ (-5 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h4 : x ^ (-4 : ℝ) = x ^ (-5 : ℝ) * x := by
    rw [show (-4 : ℝ) = -5 + 1 by norm_num, Real.rpow_add_one hx0.ne']
  have h2 : x ^ (-2 : ℝ) = x ^ (-5 : ℝ) * x * x * x := by
    rw [show (-2 : ℝ) = -5 + 1 + 1 + 1 by norm_num, Real.rpow_add_one hx0.ne',
      Real.rpow_add_one hx0.ne', Real.rpow_add_one hx0.ne']
  have hc : (4 / 32 : ENNReal) = ENNReal.ofReal (4 / 32) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [ofReal_add_six (by positivity) (by positivity) (by positivity) (by positivity)
    h5.le h5.le, hc, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [h4, h2]
  have hxx : 4 * K + 14 + 6 * x ≤ x * x * x / 8 := by
    nlinarith [mul_nonneg (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ x - 20))
      (by linarith : (0 : ℝ) ≤ x + 20)]
  nlinarith [mul_le_mul_of_nonneg_left hxx h5.le]

end

/-- **The seed collision response at the logarithmic cap.** For an admissible family and `κ ≥ 1280`,
on the seed and off-diagonal windows the seed collision response at the cap `⌈κ log d⌉₊` has
quadratic-form radius `C d^(-1/2+η)` except with probability `(4/32) d^(-2)`, eventually in `d`.
With `L + 2 = ⌈κ log d⌉₊`, `K = ⌈8 log d⌉₊` and `ρ = d^(-1/2+η/2)`, the response is `1 − Π` and `𝓡`
applied to four family sequences and two rests, minus the polynomial error: the four family events
and the two rest events fail with probability at most `6 d^(-4) + (4K+14) d^(-5) ≤ (4/32) d^(-2)`,
and the radii add up to at most `506207 (K+3)³ ρ + C_P d^(-2) ≤ C d^(-1/2+η)`. -/
theorem seed_collision_response_log_cap_rate (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) ⌈κ * Real.log (d : ℝ)⌉₊)
          (C * (d : ℝ) ^ (-(1/2-η)))} ≤ (4 / 32 : ENNReal) * smallFailure d := by
  open PatternExpansion JacobiKernel CompressedLiftGram in
  obtain ⟨M, -, hM⟩ := seedFamily_mass_le 48
  obtain ⟨CP, -, hP⟩ := eventually_seed_polynomial_error_le h κ hκ
  have he : -(1/2) < -(1/2-η/2) := by linarith
  have hFk := GeometricWord.eventually_freeFamily_failure_le_rate 8 6 5 9 (3 * κ) 10 M 9 _ he
  have hFi := GeometricWord.eventually_freeFamily_failure_le_rate 8 6 5 9 (3 * κ) 10 (M + 6) 9 _ he
  have hRk := GeometricWord.eventually_rootedFamily_failure_le_rate 8 6 5 9 (3 * κ) 10 M 9 _ he
  have hRi := GeometricWord.eventually_rootedFamily_failure_le_rate 8 6 5 9 (3 * κ) 10 (M + 6) 9 _ he
  have hS := GeometricWord.eventually_seedRest_frob_failure_le_rate (2 * κ) 48 _ he
  refine ⟨506207*12^3+|CP|+1, by positivity, ?_⟩
  filter_upwards [hFk, hFi, hRk, hRi, hS, hP, h.calibrated, h.aspect_range,
    eventually_log_caps κ hκ, eventually_radius_sum_le CP hη] with
    d hFk hFi hRk hRi hS hP hcal hwin hnum hrad
  obtain ⟨hd20, hcap2, hL8, hcapLe, hK9, hlog1⟩ := hnum
  set L := ⌈κ * Real.log (d : ℝ)⌉₊ - 2
  set K := ⌈8 * Real.log (d : ℝ)⌉₊
  have hcap : ⌈κ * Real.log (d : ℝ)⌉₊ = L + 2 := by omega
  have hLle : (L : ℝ) + 2 ≤ κ * Real.log (d : ℝ) + 1 := by
    have hc : ((L + 2 : ℕ) : ℝ) = ((⌈κ * Real.log (d : ℝ)⌉₊ : ℕ) : ℝ) := by rw [hcap]
    push_cast at hc
    linarith
  have hγd : (m d : ℝ) / (d : ℝ) ^ 2 = γ d / 2 := by
    rw [hcal, aspect]
    ring
  have hK8 : 8 * Real.log (d : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hγ0 : 0 ≤ γ d := by linarith [hwin.1]
  -- the weights, in the forms `|w l| ≤ 48 (l + 1)` and `|δ i| ≤ 48 (L + 1)`
  have hkw : ∀ l : ℕ, |kernelWeight (γ d) l| ≤ 48 * ((l : ℝ) + 1) := fun l =>
    (abs_kernelWeight_le hwin.2 l).trans (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hiw : ∀ l : ℕ, |imageWeight (γ d) L l| ≤ 48 * ((l : ℝ) + 1) := fun l =>
    (abs_imageWeight_le hγ0 hwin.2 L l).trans (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hkd : ∀ i, |kernelDeep (γ d) L i| ≤ 48 * ((L : ℝ) + 1) := fun i =>
    (abs_kernelDeep_le hγ0 hwin.2 L i).trans (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hid : ∀ i, |imageDeep (γ d) L i| ≤ 48 * ((L : ℝ) + 1) := fun i =>
    (abs_imageDeep_le hγ0 hwin.2 L i).trans (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  -- the image families' masses, with the boundary members (`boundary_mass_le`)
  have hmassI : ∀ rooted : Bool, ∑ i, |(Sum.elim (seedFamilyCoeff d (m d) (imageWeight (γ d) L))
        fun _ : Unit => boundaryCoeff d rooted) i| *
      GeometricWord.shapeWeight d (γ d) (imageFamilyShape (L + 3) rooted i).toShape ≤
      (M + 6) * (d : ℝ) ^ (-1 / 2 : ℝ) := by
    intro rooted
    rw [Fintype.sum_sum_type, add_mul]
    simp only [Sum.elim_inl, Sum.elim_inr, imageFamilyShape, Fintype.sum_unique]
    exact add_le_add (hM (L + 3) rooted (imageWeight (γ d) L) hγd hwin.1 hwin.2 hiw)
      (boundary_mass_le rooted hγ0 hwin.2)
  -- sizes of the seed members
  have hsizeS : ∀ {n : ℕ} {rooted : Bool}, n ≤ L + 3 → ∀ i : SeedFamily n rooted,
      (((seedFamilyShape i).squares + ((seedFamilyShape i).interior + 2) : ℕ) : ℝ) ≤
        3 * κ * Real.log (d : ℝ) + 10 := by
    intro n rooted hn i
    have h1 := seedFirst_size_le _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)
    have h2 : (seedFamilyShape i).squares + ((seedFamilyShape i).interior + 2) ≤
        3 * (L + 2) + 7 := le_trans h1 (by omega)
    calc (((seedFamilyShape i).squares + ((seedFamilyShape i).interior + 2) : ℕ) : ℝ)
        ≤ ((3 * (L + 2) + 7 : ℕ) : ℝ) := by exact_mod_cast h2
      _ ≤ 3 * κ * Real.log (d : ℝ) + 10 := by push_cast; nlinarith
  -- (1) kernel free family
  have e1 := hFk (m d) (γ d) hγd hwin.1 hwin.2 K hK8 (by linarith)
    (seedFamilyShape (n := L + 2) (rooted := false)) seedFamilyTraversal
    (seedFamilyCoeff d (m d) (kernelWeight (γ d)))
    (fun i => seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
    (fun i t hL hR => not_rooted_of_free i t hL hR)
    (fun i π b hv hnd => admissible_termShape_of_detach _
      (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
      (seedFirst_detach _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) π b hv hnd)
    (fun i k π b hv hnd => admissible_termShape_stem _
      (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
      (seedFirst_ci _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) k π b hv hnd)
    (fun i x => seedFirst_activeDegree_le _
      (mem_seedFirst_of_mem_seedFirstOf i.2.property) x)
    (fun i s t => seedFirst_index_le _
      (mem_seedFirst_of_mem_seedFirstOf i.2.property) s t)
    (fun i => hsizeS (by omega) i)
    (fun i => seedFirstTraversal_exceptionalCount_le _ _)
    (fun i => seedFirstTraversal_roots_card_le _ _)
    (hM (L + 2) false (kernelWeight (γ d)) hγd hwin.1 hwin.2 hkw)
  -- (2) image free family, with the boundary member `M(3,1)`
  have e2 := hFi (m d) (γ d) hγd hwin.1 hwin.2 K hK8 (by linarith)
    (imageFamilyShape (L + 3) false) imageFamilyTraversal
    (Sum.elim (seedFamilyCoeff d (m d) (imageWeight (γ d) L)) fun _ : Unit => boundaryCoeff d false)
    (fun i => match i with
      | .inl i => seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => FramedShape.oneSquare_admissible 3 1 (by norm_num) (by norm_num))
    (fun i t hL hR => match i, t, hL, hR with
      | .inl i, t, hL, hR => not_rooted_of_free i t hL hR
      | .inr _, t, hL, _ => absurd hL (oneSquare31_index_left_ne_one t))
    (fun i π b hv hnd => match i, π, b, hv, hnd with
      | .inl i, π, b, hv, hnd => admissible_termShape_of_detach _
        (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
        (seedFirst_detach _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) π b hv hnd
      | .inr _, π, b, hv, hnd => admissible_termShape_of_detach _
        (FramedShape.oneSquare_admissible 3 1 (by norm_num) (by norm_num))
        (oneSquare_detach 3 1 ⟨1, rfl⟩ ⟨0, rfl⟩) π b hv hnd)
    (fun i k π b hv hnd => match i, k, π, b, hv, hnd with
      | .inl i, k, π, b, hv, hnd => admissible_termShape_stem _
        (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
        (seedFirst_ci _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) k π b hv hnd
      | .inr _, k, π, b, hv, hnd => admissible_termShape_stem _
        (FramedShape.oneSquare_admissible 3 1 (by norm_num) (by norm_num))
        (oneSquare_ci 3 1) k π b hv hnd)
    (fun i x => match i, x with
      | .inl i, x => seedFirst_activeDegree_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property) x
      | .inr _, x => (FramedShape.oneSquare_activeDegree_le 3 1 x).trans (by norm_num))
    (fun i s t => match i, s, t with
      | .inl i, s, t => seedFirst_index_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property) s t
      | .inr _, s, t => (FramedShape.oneSquare_index_le 3 1 s t).trans (by norm_num))
    (fun i => match i with
      | .inl i => hsizeS le_rfl i
      | .inr _ => by
        show (((1 + (0 + 2) : ℕ)) : ℝ) ≤ 3 * κ * Real.log (d : ℝ) + 10
        push_cast; nlinarith)
    (fun i => match i with
      | .inl i => seedFirstTraversal_exceptionalCount_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => (GeometricWord.baseTraversal_spec 3 1 (by norm_num) (by norm_num)).1.le.trans
          (by norm_num))
    (fun i => match i with
      | .inl i => seedFirstTraversal_roots_card_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => (GeometricWord.baseTraversal_spec 3 1 (by norm_num) (by norm_num)).2.le.trans
          (by norm_num))
    (hmassI false)
  -- (3) kernel rooted family
  have e3 := hRk (m d) (γ d) hγd hwin.1 hwin.2 K hK8 (by linarith)
    (seedFamilyShape (n := L + 2) (rooted := true)) seedFamilyTraversal
    (seedFamilyCoeff d (m d) (kernelWeight (γ d))) seedFamilyRoot
    (fun i => seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
    (fun i => (seedFamilyRoot_spec i).1) (fun i => (seedFamilyRoot_spec i).2.1)
    (fun i u hu => (seedFamilyRoot_spec i).2.2 u hu)
    (fun i => seedFirstRooted_inner _
      (show i.2.val ∈ seedFirstRooted i.1.val from i.2.property)
      (seedFamilyRoot i) (seedFamilyRoot_spec i).1)
    (fun i π b hv hnd => admissible_termShape_of_detach _
      (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
      (seedFirst_detach _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) π b hv hnd)
    (fun i k π b hv hnd => admissible_termShape_stem _
      (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
      (seedFirst_ci _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) k π b hv hnd)
    (fun i x => seedFirst_activeDegree_le _
      (mem_seedFirst_of_mem_seedFirstOf i.2.property) x)
    (fun i s t => seedFirst_index_le _
      (mem_seedFirst_of_mem_seedFirstOf i.2.property) s t)
    (fun i => hsizeS (by omega) i)
    (fun i => seedFirstTraversal_exceptionalCount_le _ _)
    (fun i => seedFirstTraversal_roots_card_le _ _)
    (hM (L + 2) true (kernelWeight (γ d)) hγd hwin.1 hwin.2 hkw)
  -- (4) image rooted family, with the boundary member `M(1,1)` rooted at `0`
  have e4 := hRi (m d) (γ d) hγd hwin.1 hwin.2 K hK8 (by linarith)
    (imageFamilyShape (L + 3) true) imageFamilyTraversal
    (Sum.elim (seedFamilyCoeff d (m d) (imageWeight (γ d) L)) fun _ : Unit => boundaryCoeff d true)
    imageFamilyRoot
    (fun i => match i with
      | .inl i => seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => FramedShape.oneSquare_admissible 1 1 (by norm_num) (by norm_num))
    (fun i => match i with
      | .inl i => (seedFamilyRoot_spec i).1
      | .inr _ => oneSquare11_index _)
    (fun i => match i with
      | .inl i => (seedFamilyRoot_spec i).2.1
      | .inr _ => oneSquare11_index _)
    (fun i u hu => match i, u, hu with
      | .inl i, u, hu => (seedFamilyRoot_spec i).2.2 u hu
      | .inr _, u, hu => absurd (Subsingleton.elim (α := Fin 1) u _) hu)
    (fun i => match i with
      | .inl i => seedFirstRooted_inner _
          (show i.2.val ∈ seedFirstRooted i.1.val from i.2.property)
          (seedFamilyRoot i) (seedFamilyRoot_spec i).1
      | .inr _ => Or.inl (oneSquare11_rowSum_ne_four _))
    (fun i π b hv hnd => match i, π, b, hv, hnd with
      | .inl i, π, b, hv, hnd => admissible_termShape_of_detach _
        (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
        (seedFirst_detach _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) π b hv hnd
      | .inr _, π, b, hv, hnd => admissible_termShape_of_detach _
        (FramedShape.oneSquare_admissible 1 1 (by norm_num) (by norm_num))
        (oneSquare_detach 1 1 ⟨0, rfl⟩ ⟨0, rfl⟩) π b hv hnd)
    (fun i k π b hv hnd => match i, k, π, b, hv, hnd with
      | .inl i, k, π, b, hv, hnd => admissible_termShape_stem _
        (seedFirst_admissible _ (mem_seedFirst_of_mem_seedFirstOf i.2.property))
        (seedFirst_ci _ (mem_seedFirst_of_mem_seedFirstOf i.2.property)) k π b hv hnd
      | .inr _, k, π, b, hv, hnd => admissible_termShape_stem _
        (FramedShape.oneSquare_admissible 1 1 (by norm_num) (by norm_num))
        (oneSquare_ci 1 1) k π b hv hnd)
    (fun i x => match i, x with
      | .inl i, x => seedFirst_activeDegree_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property) x
      | .inr _, x => (FramedShape.oneSquare_activeDegree_le 1 1 x).trans (by norm_num))
    (fun i s t => match i, s, t with
      | .inl i, s, t => seedFirst_index_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property) s t
      | .inr _, s, t => (FramedShape.oneSquare_index_le 1 1 s t).trans (by norm_num))
    (fun i => match i with
      | .inl i => hsizeS le_rfl i
      | .inr _ => by
        show (((1 + (0 + 2) : ℕ)) : ℝ) ≤ 3 * κ * Real.log (d : ℝ) + 10
        push_cast; nlinarith)
    (fun i => match i with
      | .inl i => seedFirstTraversal_exceptionalCount_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => (GeometricWord.baseTraversal_spec 1 1 (by norm_num) (by norm_num)).1.le.trans
          (by norm_num))
    (fun i => match i with
      | .inl i => seedFirstTraversal_roots_card_le _
          (mem_seedFirst_of_mem_seedFirstOf i.2.property)
      | .inr _ => (GeometricWord.baseTraversal_spec 1 1 (by norm_num) (by norm_num)).2.le.trans
          (by norm_num))
    (hmassI true)
  -- (5), (6) the two rests (`2κ` because `L + 3 = ⌈κ log d⌉₊ + 1`)
  have e5 := hS (m d) (γ d) hγd hwin.1 hwin.2 (L + 2) L (kernelWeight (γ d)) (kernelDeep (γ d) L)
    (by push_cast; nlinarith) hL8 (by nlinarith) hkw hkd
  have e6 := hS (m d) (γ d) hγd hwin.1 hwin.2 (L + 3) L (imageWeight (γ d) L) (imageDeep (γ d) L)
    (by push_cast; nlinarith) hL8 (by nlinarith) hiw hid
  refine (measure_le_of_subset_union_six _ ?_ e1 e3 e2 e4 e5 e6).trans ?_
  · intro v hv
    obtain ⟨hsw, how, hnot⟩ := hv
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h5⟩, h6⟩ := hno
    have hG : IsUnit (offdiagGram v).det := MPInverse.isUnit_det_of_mp_window hwin.1 hwin.2 how
    have hγ1 : γ d ≠ 1 := (by linarith [hwin.2] : γ d < 1).ne
    have hρ : (0 : ℝ) ≤ (d : ℝ) ^ (-(1/2-η/2)) := by positivity
    have q1 := (not_not.mp fun hq => h1 ⟨how, hq⟩).1
    have q3 := (not_not.mp fun hq => h3 ⟨how, hq⟩).1
    have q2 := (not_not.mp fun hq => h2 ⟨how, hq⟩).2
    have q4 := (not_not.mp fun hq => h4 ⟨how, hq⟩).2
    have q5 := qfBound_sub_offdiagInverseProjection v hG (seedRest_isSymm v (γ d) (L + 2) L _ _)
      (seedRest_offDiag v (γ d) (L + 2) L _ _) hρ (not_not.mp h5)
    have q6 := qfBound_offdiagReceiver v hwin.1 hwin.2 how
      (seedRest_offDiag v (γ d) (L + 3) L _ _) hρ (not_not.mp h6)
    have q7 := hP 0 v hsw how
    rw [show MPInverse.mpLongInverseCap κ d 0 = L + 2 by rw [MPInverse.mpLongInverseCap, max_eq_right (Nat.zero_le _)]; omega] at q7
    apply hnot
    rw [hcap, seedCollisionResponse_eq_families v hG hγ1 L]
    exact ((((((q1.add q3).add q2).add q4).add q5).add q6).sub q7).mono (by
      have hr := hrad K hK9
      linarith)
  · have hx20 : (20 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20
    have hx0 : (0 : ℝ) < (d : ℝ) := by linarith
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hx0
    exact failure_sum_le hx20 (Nat.cast_nonneg K) (by linarith)

/-- The fixed radius used by the polynomial witness. -/
theorem seed_collision_response_log_cap_polynomial (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) ⌈κ * Real.log (d : ℝ)⌉₊)
          (C * (d : ℝ) ^ (-1 / 60 : ℝ))} ≤ (4 / 32 : ENNReal) * smallFailure d := by
  convert seed_collision_response_log_cap_rate h κ hκ (η := 29/60) (by norm_num) using 1
  norm_num

/-- The collision estimate at the original seed comparison radius. -/
theorem seed_collision_response_log_cap (h : AdmissibleFamily ε a m γ) (κ : ℝ)
    (hκ : 1280 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (seedCollisionResponse v (γ d) ⌈κ * Real.log (d : ℝ)⌉₊)
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ (4 / 32 : ENNReal) * smallFailure d := by
  obtain ⟨C, hC, hf⟩ := seed_collision_response_log_cap_polynomial h κ hκ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with d hp hd
  refine (measure_mono ?_).trans hp
  rintro v ⟨hs, ho, hbad⟩
  refine ⟨hs, ho, fun hb => hbad (hb.mono ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d) (by norm_num)) hC.le

end RemainingScaffold

end EllipsoidFitting.Graph
