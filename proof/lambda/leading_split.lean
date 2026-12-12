import proof.initial.pair_beta_geometry
import proof.beta.insertion_leading_polynomial
import proof.beta.insertion_lift

/-!
# Leading split

This module collects the following parts, each in its own section:

- `leading_geometry`: The leading lambda term attaches two fresh output leaves to an existing sample row. On `zLead` the root row has degree six, so the D0 no-zeroable-row hypothesis follows from its unique contact with th
- `rooted_lift`: A lift on a specified existing sample row. The coefficient belongs to the actual source calculation; no extra H₂ or coordinate projector is introduced.
- `output_expansion`: Exact two-output expansion on a specified existing sample row. The coefficients consist only of the two linear Hermite factors and pruning.
- `leading_split`: The two fresh outputs contribute exactly the literal lambda graph. Every other term retains at least one output among the old circles.
-/

/-! ## `leading_geometry` -/

section

/-! The leading lambda term attaches two fresh output leaves to an existing
sample row. On `zLead` the root row has degree six, so the D0 no-zeroable-row
hypothesis follows from its unique contact with the left output. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

/-- Two fresh output leaves on a specified existing sample vertex. -/
abbrev lambdaRaw (σ : BipartiteShape) (u : Fin σ.squares) : BipartiteShape where
  squares := σ.squares
  circles := σ.circles + 1 + 1
  index s := Fin.cases (if s = u then 1 else 0)
    (Fin.cases (if s = u then 1 else 0) (σ.index s))
  left := 0
  right := 1

@[simp] theorem lambdaRaw_index_zero (σ : BipartiteShape) (u s : Fin σ.squares) :
    (lambdaRaw σ u).index s 0 = if s = u then 1 else 0 := rfl

@[simp] theorem lambdaRaw_index_one (σ : BipartiteShape) (u s : Fin σ.squares) :
    (lambdaRaw σ u).index s 1 = if s = u then 1 else 0 := rfl

@[simp] theorem lambdaRaw_index_succ_succ (σ : BipartiteShape) (u s : Fin σ.squares)
    (w : Fin σ.circles) : (lambdaRaw σ u).index s w.succ.succ = σ.index s w := rfl

theorem lambdaRaw_row_sum (σ : BipartiteShape) (u s : Fin σ.squares) :
    (∑ w, (lambdaRaw σ u).index s w) =
      (if s = u then 2 else 0) + ∑ w, σ.index s w := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  split_ifs <;> omega

theorem lambdaRaw_left_ne_right (σ : BipartiteShape) (u : Fin σ.squares) :
    (lambdaRaw σ u).left ≠ (lambdaRaw σ u).right := by
  change (0 : Fin (σ.circles + 1 + 1)) ≠ 1
  norm_num

theorem lambdaRaw_admissible (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) : GeometricWord.Admissible (lambdaRaw σ u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨w, hw⟩ := hσ.square_active s
    exact ⟨w.succ.succ, hw⟩
  · intro w
    refine Fin.cases ⟨u, by simp⟩ (fun w => Fin.cases
      ⟨u, by change (if u = u then 1 else 0 : ℕ) ≠ 0; simp⟩ (fun w => ?_) w) w
    obtain ⟨s, hs⟩ := hσ.circle_active w
    exact ⟨s, hs⟩
  · exact Reach.step u Reach.base (by simp)
      (by change 0 < (if u = u then 1 else 0 : ℕ); simp)

/-- Only the selected sample touches either output. In particular the D0
row hypothesis needs no assumption on the other source rows. -/
theorem lambdaRaw_noZeroableRow (σ : BipartiteShape) (u : Fin σ.squares)
    (hu : 4 ≤ ∑ w, σ.index u w) :
    ∀ (s : Fin (lambdaRaw σ u).squares) (c : Fin (lambdaRaw σ u).circles),
      (∀ w, w ≠ (lambdaRaw σ u).left → w ≠ (lambdaRaw σ u).right →
        w ≠ c → (lambdaRaw σ u).index s w = 0) →
      Odd ((lambdaRaw σ u).index s (lambdaRaw σ u).left) →
      Odd ((lambdaRaw σ u).index s (lambdaRaw σ u).right) →
      6 ≤ ∑ w, (lambdaRaw σ u).index s w := by
  intro s c _ hL _
  have hsu : s = u := by
    by_contra hsu
    simp [hsu] at hL
  subst s
  rw [lambdaRaw_row_sum, ite_eq_left rfl]
  omega

theorem lambdaRaw_totalIndex (σ : BipartiteShape) (u : Fin σ.squares) :
    totalIndex (lambdaRaw σ u) = totalIndex σ + 2 := by
  unfold totalIndex
  simp [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib,
    add_comm ]
  omega

theorem lambdaRaw_twiceExponent (σ : BipartiteShape) (u : Fin σ.squares) :
    twiceExponent (lambdaRaw σ u) = twiceExponent σ := by
  rw [twiceExponent, lambdaRaw_totalIndex, twiceExponent]
  change (2 * (σ.squares : ℤ) + (σ.circles + 1 + 1 : ℕ) - 1 - (totalIndex σ + 2 : ℕ)) = _
  push_cast
  ring

theorem lambdaRaw_hermiteFactorialWeight (σ : BipartiteShape) (u : Fin σ.squares) :
    hermiteFactorialWeight (lambdaRaw σ u) = hermiteFactorialWeight σ := by
  unfold hermiteFactorialWeight
  apply Finset.prod_congr rfl
  intro s _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  split_ifs <;> simp

theorem lambdaRaw_shapeWeight (σ : BipartiteShape) (u : Fin σ.squares) (d : ℕ) (γ : ℝ) :
    shapeWeight d γ (lambdaRaw σ u) = shapeWeight d γ σ := by
  simp only [shapeWeight, lambdaRaw_twiceExponent, lambdaRaw_hermiteFactorialWeight]

theorem lambdaRaw_evenRows (σ : BipartiteShape) (u : Fin σ.squares) (hσ : EvenRows σ) :
    EvenRows (lambdaRaw σ u) := by
  intro s
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  by_cases hsu : s = u
  · subst s
    norm_num [hσ u]
    decide
  · simp [hsu, hσ s]

theorem lambdaRaw_boundaryColumns (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : ∀ w, ∑ s, (σ.index s w : ZMod 2) = 0) :
    BoundaryColumns (lambdaRaw σ u) (lambdaRaw σ u).left (lambdaRaw σ u).right := by
  intro w
  refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun w => ?_) w) w
  · change (∑ s, ((if s = u then 1 else 0 : ℕ) : ZMod 2)) = _
    simp
  · change (∑ s, ((if s = u then 1 else 0 : ℕ) : ZMod 2)) = _
    simp
  · change (∑ s, (σ.index s w : ZMod 2)) =
      (if w.succ.succ = 0 then 1 else 0) + (if w.succ.succ = 1 then 1 else 0)
    have hw1 : w.succ.succ ≠ (1 : Fin (σ.circles + 1 + 1)) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_one] at hv
      omega
    simp [hσ w, hw1, Fin.succ_ne_zero]

/-- The positive-depth leading lambda on the original source. -/
abbrev lambdaLead (σ : BipartiteShape) : BipartiteShape := lambdaRaw (zLead σ) 0

theorem lambdaLead_admissible (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    GeometricWord.Admissible (lambdaLead σ) :=
  lambdaRaw_admissible _ _ (zLead_admissible σ hσ)

theorem lambdaLead_row_sum_zero (σ : BipartiteShape) :
    ∑ w, (lambdaLead σ).index 0 w = 6 := by
  rw [lambdaRaw_row_sum, ite_eq_left rfl, zLead_row_sum_zero]

theorem lambdaLead_twiceExponent (σ : BipartiteShape) :
    twiceExponent (lambdaLead σ) = twiceExponent σ - 1 := by
  rw [lambdaRaw_twiceExponent, zLead_twiceExponent]

theorem lambdaLead_hermiteFactorialWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) :
    hermiteFactorialWeight (lambdaLead σ) = 2 * hermiteFactorialWeight σ := by
  rw [lambdaRaw_hermiteFactorialWeight, zLead_hermiteFactorialWeight σ hLR]

theorem lambdaLead_boundaryParity (σ : BipartiteShape) (hrow : EvenRows σ)
    (hcol : BoundaryColumns σ σ.left σ.right) :
    EvenRows (lambdaLead σ) ∧
      BoundaryColumns (lambdaLead σ) (lambdaLead σ).left (lambdaLead σ).right :=
  ⟨lambdaRaw_evenRows _ _ (zLead_evenRows σ hrow),
    lambdaRaw_boundaryColumns _ _ (zLead_columnParity σ hcol)⟩

theorem lambdaLead_shapeWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    {d : ℕ} {γ : ℝ} (hd : 0 < (d : ℝ)) (hγ : 0 < γ) :
    shapeWeight d γ (lambdaLead σ) =
      Real.sqrt 2 * γ ^ (1 / 2 : ℝ) * shapeWeight d γ σ *
        (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold shapeWeight
  rw [lambdaLead_twiceExponent, lambdaLead_hermiteFactorialWeight σ hLR]
  have he : ((twiceExponent σ - 1 : ℤ) : ℝ) / 2 =
      (twiceExponent σ : ℝ) / 2 + (-(1 / 2 : ℝ)) := by push_cast; ring
  have hs : ((lambdaLead σ).squares : ℝ) / 2 =
      (σ.squares : ℝ) / 2 + (1 / 2 : ℝ) := by
    change ((σ.squares + 1 : ℕ) : ℝ) / 2 = _
    push_cast
    ring
  have hw : Real.sqrt ((2 * hermiteFactorialWeight σ : ℕ) : ℝ) =
      Real.sqrt 2 * Real.sqrt (hermiteFactorialWeight σ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (2 : ℕ))]
    norm_num
  rw [he, hs, hw, Real.rpow_add hd, Real.rpow_add hγ]
  ring

theorem lambdaLead_d0EffTwice_le (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (d m : ℕ) (π : D0Pattern (lambdaLead σ)) (β : Fin 3) (b : Fin 2 → Bool)
    (hc : d0Coeff (lambdaLead σ) d m π β b ≠ 0) :
    d0EffTwice (lambdaLead σ) π β b ≤
      twiceExponent σ - 2 - (if π.2 = none then 0 else 1) := by
  have h := d0EffTwice_le_of_noZeroableRow (lambdaLead σ) (lambdaLead_admissible σ hσ)
    (lambdaRaw_left_ne_right _ _)
    (lambdaRaw_noZeroableRow _ _ (zLead_row_sum_zero σ).ge) π β b hc
  rw [lambdaLead_twiceExponent] at h
  omega

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `rooted_lift` -/

section

/-! A lift on a specified existing sample row. The coefficient belongs to the
actual source calculation; no extra H₂ or coordinate projector is introduced. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion CompressedLiftGram

variable {d m : ℕ}

/-- Literal sample coordinates obtained by summing all coordinate labels of a
shape and retaining the label of one specified sample vertex. -/
noncomputable def rootedLiftCoordinates (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑ S : Fin σ.squares ↪ Fin m,
    if S u = r then ∑ C : Fin σ.circles ↪ Fin d, σ.labelingWeight v S C else 0

noncomputable def rootedLift (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v (rootedLiftCoordinates σ u v)

/-- The two old boundary factors in the fresh diagonal closure are distinct.
The coincident-boundary case would instead contain a second Hermite factor. -/
theorem zLead_labelingWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right)
    (v : Fin m → Fin d → ℝ) (S : Fin (σ.squares + 1) ↪ Fin m)
    (C : Fin (σ.circles + 1) ↪ Fin d) :
    (zLead σ).labelingWeight v S C =
      (sampleHermite d 2).eval (v (S 0) (C 0)) *
        v (S 0) (C σ.left.succ) * v (S 0) (C σ.right.succ) *
        σ.labelingWeight v (Fin.Embedding.tail S) (Fin.Embedding.tail C) := by
  have hfactor (w : Fin σ.circles) :
      (sampleHermite d ((if w = σ.left then 1 else 0) +
        (if w = σ.right then 1 else 0))).eval (v (S 0) (C w.succ)) =
      (if w = σ.left then v (S 0) (C σ.left.succ) else 1) *
        (if w = σ.right then v (S 0) (C σ.right.succ) else 1) := by
    by_cases hL : w = σ.left <;> by_cases hR : w = σ.right <;>
      simp_all [sampleHermite_zero, sampleHermite_one]
  have hnew : (∏ w, (sampleHermite d ((zLead σ).index 0 w)).eval
      (v (S 0) (C w))) =
      (sampleHermite d 2).eval (v (S 0) (C 0)) *
        (v (S 0) (C σ.left.succ) * v (S 0) (C σ.right.succ)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, hfactor, Finset.prod_mul_distrib]
    simp
  have hold (u : Fin σ.squares) :
      (∏ w, (sampleHermite d ((zLead σ).index u.succ w)).eval (v (S u.succ) (C w))) =
      ∏ w : Fin σ.circles, (sampleHermite d (σ.index u w)).eval
        (v ((Fin.Embedding.tail S) u) ((Fin.Embedding.tail C) w)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, sampleHermite_zero, eval_one, one_mul]
    rfl
  unfold labelingWeight
  rw [Fin.prod_univ_succ, hnew]
  simp_rw [hold]
  ring

/-- A one-coordinate extension, indexed with the retained old labeling first. -/
theorem sum_cons_eq_compl {n : ℕ} (G : Fin d → (Fin n ↪ Fin d) → ℝ) :
    (∑ C : Fin (n + 1) ↪ Fin d, G (C 0) (Fin.Embedding.tail C)) =
      ∑ c : Fin n ↪ Fin d, ∑ a : ↥(Set.range c)ᶜ, G a.val c := by
  rw [sum_cons_eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun a => a ∉ Set.range c)
    (by intro a; simp) (fun a => G a c)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `output_expansion` -/

section

/-! Exact two-output expansion on a specified existing sample row.
The coefficients consist only of the two linear Hermite factors and pruning. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion CompressedLiftGram

variable {d m : ℕ}

noncomputable def lambdaOutputMatrix (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ s : Fin (decorated σ π).shape.squares ↪ Fin m,
    ∑ c : Fin (decorated σ π).shape.circles ↪ Fin d,
      if c (decorated σ π).shape.left = i ∧ c (decorated σ π).shape.right = j then
        v (s (decorated σ π).sq) (c (decorated σ π).shape.left) *
          v (s (decorated σ π).sq) (c (decorated σ π).shape.right) *
          (decorated σ π).shape.labelingWeight v s c else 0

private theorem rootedLiftCoordinates_eq_single_sum (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) :
    rootedLiftCoordinates σ u v =
      ∑ S : Fin σ.squares ↪ Fin m, ∑ C : Fin σ.circles ↪ Fin d,
        Pi.single (S u) (σ.labelingWeight v S C) := by
  funext r
  simp only [rootedLiftCoordinates, Finset.sum_apply, Pi.single_apply]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S u = r
  · simp only [ite_eq_left h, ite_eq_left h.symm]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), Finset.sum_const_zero]

private theorem lambda_offdiagLift_single (v : Fin m → Fin d → ℝ) (r : Fin m) (a : ℝ) :
    offdiagLift v (Pi.single r a) = a • offdiagFeature v r := by
  rw [offdiagLift_eq_sum]
  simp [Pi.single_apply]

 theorem rootedLift_apply (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    rootedLift σ u v i j =
      ∑ S : Fin σ.squares ↪ Fin m, ∑ C : Fin σ.circles ↪ Fin d,
        v (S u) i * v (S u) j * σ.labelingWeight v S C := by
  rw [rootedLift, rootedLiftCoordinates_eq_single_sum, map_sum]
  simp only [map_sum, lambda_offdiagLift_single, Matrix.sum_apply, Matrix.smul_apply,
    offdiagFeature, offdiagProjection_apply, SeedAlgebra.seedOffDiag, ite_eq_right hij,
    vecMulVec_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro C _
  ring

private noncomputable def LT1 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ C : Fin (n + 1 + 1) ↪ Fin d, if C 0 = i ∧ C 1 = j then
    W (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0

private noncomputable def LT2 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ y : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i ∧ C y.succ = j then
    W (Fin.Embedding.tail C) else 0

private noncomputable def LT3 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C x.succ = i ∧ C 0 = j then
    W (Fin.Embedding.tail C) else 0

private noncomputable def LT4 {n : ℕ} (i j : Fin d) (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i ∧ c y = j then W c else 0

private theorem lambda_sum_circle_stage {n : ℕ} (i j : Fin d) (hij : i ≠ j) (a : Fin n)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, W c) = LT1 i j W + LT2 i j W + LT3 i j W + LT4 i j W := by
  simpa only [T1, T2, T3, T4, LT1, LT2, LT3, LT4, one_mul] using
    sum_circle_stage i j hij a a (fun _ => 1) W

private theorem lambdaOutputMatrix_snn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    lambdaOutputMatrix σ (some t, none, none) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, LT1 i j
        (fun c => v (s t) i * v (s t) j * σ.labelingWeight v s c) := by
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1 + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j then
      v (s t) (C (0 : Fin (σ.circles + 1 + 1))) * v (s t) (C (1 : Fin (σ.circles + 1 + 1))) *
        σ.addCircle.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle, labelingWeight_addCircle]
  by_cases hb : C (0 : Fin (σ.circles + 1 + 1)) = i ∧ C (1 : Fin (σ.circles + 1 + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

private theorem lambdaOutputMatrix_ssn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ x : Fin σ.circles, lambdaOutputMatrix σ (some t, some x, none) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, LT3 i j
        (fun c => v (s t) i * v (s t) j * σ.labelingWeight v s c) := by
  unfold LT3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j then
      v (s t) (C x.succ) * v (s t) (C (0 : Fin (σ.circles + 1))) *
        σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle]
  by_cases hb : C x.succ = i ∧ C (0 : Fin (σ.circles + 1)) = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

private theorem lambdaOutputMatrix_sns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ y : Fin σ.circles, lambdaOutputMatrix σ (some t, none, some y) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, LT2 i j
        (fun c => v (s t) i * v (s t) j * σ.labelingWeight v s c) := by
  unfold LT2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
    if C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j then
      v (s t) (C (0 : Fin (σ.circles + 1))) * v (s t) (C y.succ) *
        σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  erw [labelingWeight_addCircle]
  by_cases hb : C (0 : Fin (σ.circles + 1)) = i ∧ C y.succ = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

private theorem lambdaOutputMatrix_sss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ x : Fin σ.circles, ∑ y : Fin σ.circles, lambdaOutputMatrix σ (some t, some x, some y) v i j =
      ∑ s : Fin (σ.squares) ↪ Fin m, LT4 i j
        (fun c => v (s t) i * v (s t) j * σ.labelingWeight v s c) := by
  unfold LT4
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  show (∑ s : Fin (σ.squares) ↪ Fin m, ∑ C : Fin (σ.circles) ↪ Fin d,
    if C x = i ∧ C y = j then
      v (s t) (C x) * v (s t) (C y) *
        σ.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  by_cases hb : C x = i ∧ C y = j
  · simp only [ite_eq_left hb]
    rw [hb.1, hb.2]
  · simp only [ite_eq_right hb]

/-- Partition both free output labels into fresh labels and old shape circles. -/
theorem rootedLift_eq_outputPatterns (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) :
    rootedLift σ u v = SeedAlgebra.seedOffDiag
      (∑ x : Option (Fin σ.circles), ∑ y : Option (Fin σ.circles),
        lambdaOutputMatrix σ (some u, x, y) v) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rootedLift, offdiagLift_apply, SeedAlgebra.seedOffDiag]
  rw [rootedLift_apply σ u v i j hij]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, Matrix.sum_apply]
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  simp only [lambda_sum_circle_stage i j hij σ.left, Finset.sum_add_distrib]
  rw [lambdaOutputMatrix_snn, lambdaOutputMatrix_ssn,
    lambdaOutputMatrix_sns, lambdaOutputMatrix_sss]
  ring

/-- Two output decorations, without the artificial H₂ and trace factors of AT. -/
def lambdaTermRow (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool) :
    Fin (decorated σ π).shape.circles → ℕ :=
  linIndex 2 ((decorated σ π).shape.index (decorated σ π).sq)
    ![(decorated σ π).shape.left, (decorated σ π).shape.right] b

def lambdaTermRaw (σ : BipartiteShape) (π : Pattern σ) (b : Fin 2 → Bool) : BipartiteShape :=
  (decorated σ π).shape.setRow (decorated σ π).sq (lambdaTermRow σ π b)

noncomputable def lambdaTermShape (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 2 → Bool) : BipartiteShape := (lambdaTermRaw σ π b).prune

noncomputable def lambdaTermCoeff (σ : BipartiteShape) (d m : ℕ) (π : Pattern σ)
    (b : Fin 2 → Bool) : ℝ :=
  if (decorated σ π).shape.left = (decorated σ π).shape.right then 0 else
    linCoeff d 2 ((decorated σ π).shape.index (decorated σ π).sq)
      ![(decorated σ π).shape.left, (decorated σ π).shape.right] b *
      ((lambdaTermRaw σ π b).pruneFactor d m : ℝ)

private theorem lambda_seedOffDiag_sum {ι : Type*} [Fintype ι] (X : ι → Mat d) :
    SeedAlgebra.seedOffDiag (∑ i, X i) = ∑ i, SeedAlgebra.seedOffDiag (X i) := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
  split_ifs <;> simp

private theorem lambdaOutputMatrix_eq_dmatrix (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) :
    lambdaOutputMatrix σ π v = (decorated σ π).shape.dmatrix (decorated σ π).sq
      ![(decorated σ π).shape.left, (decorated σ π).shape.right] v := by
  ext i j
  simp only [lambdaOutputMatrix, dmatrix, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

 theorem lambdaOutputMatrix_eq_terms (σ : BipartiteShape) (π : Pattern σ)
    (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (lambdaOutputMatrix σ π v) =
      ∑ b : Fin 2 → Bool, lambdaTermCoeff σ d m π b • (lambdaTermShape σ π b).matrix v := by
  rw [lambdaOutputMatrix_eq_dmatrix]
  by_cases h : (decorated σ π).shape.left = (decorated σ π).shape.right
  · rw [seedOffDiag_dmatrix_of_left_eq _ _ _ h]
    symm
    exact Finset.sum_eq_zero (fun b _ => by simp [lambdaTermCoeff, h])
  · rw [seedOffDiag_dmatrix_of_left_ne _ _ _ h, dmatrix_eq_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [matrix_eq_prune, smul_smul]
    simp only [lambdaTermCoeff, ite_eq_right h]
    rfl

 theorem rootedLift_eq_terms (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) :
    rootedLift σ u v = ∑ x : Option (Fin σ.circles), ∑ y : Option (Fin σ.circles),
      ∑ b : Fin 2 → Bool,
        lambdaTermCoeff σ d m (some u, x, y) b •
          (lambdaTermShape σ (some u, x, y) b).matrix v := by
  rw [rootedLift_eq_outputPatterns, lambda_seedOffDiag_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [lambda_seedOffDiag_sum]
  exact Finset.sum_congr rfl (fun y _ => lambdaOutputMatrix_eq_terms σ (some u, x, y) v)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `leading_split` -/

section

/-! The two fresh outputs contribute exactly the literal lambda graph.
Every other term retains at least one output among the old circles. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord

variable {d m : ℕ}

theorem lambdaTermRaw_fresh_true (σ : BipartiteShape) (u : Fin σ.squares) :
    lambdaTermRaw σ (some u, none, none) (fun _ => true) = lambdaRaw σ u := by
  refine shape_eq_of_fields rfl rfl (heq_of_eq ?_) (heq_of_eq rfl) (heq_of_eq rfl)
  funext s w
  by_cases hsu : s = u
  · subst s
    change (if u = u then lambdaTermRow σ (some u, none, none) (fun _ => true) w
      else (decorated σ (some u, none, none)).shape.index u w) =
      Fin.cases (if u = u then 1 else 0) (Fin.cases (if u = u then 1 else 0) (σ.index u)) w
    simp only
    have h01 : (0 : Fin (σ.circles + 1 + 1)) ≠ 1 := by norm_num
    refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun w => ?_) w) w
    · simp [lambdaTermRow, decorated, addCircle, withBoundary, linIndex,
        Fin.tail, h01, h01.symm]
    · change lambdaTermRow σ (some u, none, none) (fun _ => true)
        (1 : Fin (σ.circles + 1 + 1)) = 1
      simp [lambdaTermRow, decorated, addCircle, withBoundary, linIndex,
        Fin.tail, h01.symm]; rfl
    · have hw1 : w.succ.succ ≠ (1 : Fin (σ.circles + 1 + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_one] at hv
        omega
      simp [lambdaTermRow, decorated, addCircle, withBoundary, linIndex,
        Fin.tail, hw1, Fin.succ_ne_zero]
  · change (if s = u then lambdaTermRow σ (some u, none, none) (fun _ => true) w
      else Fin.cases 0 (Fin.cases 0 (σ.index s)) w) =
      Fin.cases (if s = u then 1 else 0) (Fin.cases (if s = u then 1 else 0) (σ.index s)) w
    simp only [ite_eq_right hsu]

private theorem lambdaFresh_linCoeff (σ : BipartiteShape) (u : Fin σ.squares)
    (d : ℕ) (b : Fin 2 → Bool) :
    linCoeff d 2 ((decorated σ (some u, none, none)).shape.index u)
      ![(decorated σ (some u, none, none)).shape.left,
        (decorated σ (some u, none, none)).shape.right] b =
      if b = (fun _ => true) then 1 else 0 := by
  have hb : b = (fun _ => true) ↔ b 0 = true ∧ b 1 = true := by
    constructor
    · intro h; simp [h]
    · rintro ⟨h0, h1⟩
      funext t
      fin_cases t <;> assumption
  have h10 : (1 : Fin (σ.circles + 1 + 1)) ≠ 0 := by norm_num
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [linCoeff, decorated, addCircle, withBoundary, Fin.tail,
      h0, h1, hb, h10 ]

theorem lambdaRaw_pruneFactor (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) (d m : ℕ) :
    (lambdaRaw σ u).pruneFactor d m = 1 := by
  have hactive := lambdaRaw_admissible σ u hσ
  have hs : (lambdaRaw σ u).keptSquares = Finset.univ :=
    Finset.eq_univ_of_forall (fun s =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactive.square_active s⟩)
  have hc : (lambdaRaw σ u).keptCircles = Finset.univ :=
    Finset.eq_univ_of_forall (fun c =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hactive.circle_active c)⟩)
  simp [pruneFactor, hs, hc]

theorem lambdaFresh_termCoeff (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) (d m : ℕ) (b : Fin 2 → Bool) :
    lambdaTermCoeff σ d m (some u, none, none) b =
      if b = (fun _ => true) then 1 else 0 := by
  have hLR : (decorated σ (some u, none, none)).shape.left ≠
      (decorated σ (some u, none, none)).shape.right := lambdaRaw_left_ne_right σ u
  rw [lambdaTermCoeff, ite_eq_right hLR]
  change linCoeff d 2 ((decorated σ (some u, none, none)).shape.index u) _ b * _ = _
  rw [lambdaFresh_linCoeff]
  by_cases hb : b = (fun _ => true)
  · subst b
    rw [ite_eq_left rfl, lambdaTermRaw_fresh_true, lambdaRaw_pruneFactor σ u hσ]
    norm_num
  · simp [hb]

theorem lambdaFresh_sum (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) (v : Fin m → Fin d → ℝ) :
    (∑ b : Fin 2 → Bool, lambdaTermCoeff σ d m (some u, none, none) b •
      (lambdaTermShape σ (some u, none, none) b).matrix v) = (lambdaRaw σ u).matrix v := by
  simp only [lambdaFresh_termCoeff σ u hσ]
  rw [Finset.sum_eq_single (fun _ : Fin 2 => true)]
  · rw [ite_eq_left rfl, one_smul, lambdaTermShape, lambdaTermRaw_fresh_true,
      matrix_eq_prune (σ := lambdaRaw σ u), lambdaRaw_pruneFactor σ u hσ]
    simp
  · intro b _ hb
    simp [hb]
  · simp

noncomputable def lambdaRemainder (σ : BipartiteShape) (u : Fin σ.squares)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  (∑ y : Fin σ.circles, ∑ b : Fin 2 → Bool,
    lambdaTermCoeff σ d m (some u, none, some y) b •
      (lambdaTermShape σ (some u, none, some y) b).matrix v) +
  (∑ x : Fin σ.circles, ∑ b : Fin 2 → Bool,
    lambdaTermCoeff σ d m (some u, some x, none) b •
      (lambdaTermShape σ (some u, some x, none) b).matrix v) +
  ∑ x : Fin σ.circles, ∑ y : Fin σ.circles, ∑ b : Fin 2 → Bool,
    lambdaTermCoeff σ d m (some u, some x, some y) b •
      (lambdaTermShape σ (some u, some x, some y) b).matrix v

theorem rootedLift_eq_leading_add_remainder (σ : BipartiteShape) (u : Fin σ.squares)
    (hσ : GeometricWord.Admissible σ) (v : Fin m → Fin d → ℝ) :
    rootedLift σ u v = (lambdaRaw σ u).matrix v + lambdaRemainder σ u v := by
  rw [rootedLift_eq_terms]
  simp only [Fintype.sum_option, Finset.sum_add_distrib, lambdaFresh_sum σ u hσ]
  unfold lambdaRemainder
  abel

end EllipsoidFitting.Graph.BetaInsertion

end
