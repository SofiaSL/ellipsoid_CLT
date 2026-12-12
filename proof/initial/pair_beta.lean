import proof.initial.pair_beta_d0_remainder_family
import proof.beta.insertion_transport
import proof.geometric.word_branch_events
import graph.vertical.finite.forcing_eventual

/-!
# Pair beta

This module collects the following parts, each in its own section:

- `pair_beta_d0_remainder_mass`: Second-order mass of the actual fresh-D0 old-output remainder
- `pair_beta_remainder_mass`: The actual beta AT remainder has second-order weighted mass
- `pair_beta_remainder_transport`: Deterministic transport of the two beta remainders to rho3
- `pair_beta_remainder_events`: Concrete q=128 events for rho3
-/

/-! ## `pair_beta_d0_remainder_mass` -/

section

/-! # Second-order mass of the actual fresh-D0 old-output remainder -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion

variable {d m : ℕ}

theorem initialStem_weighted_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) (j : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ (FramedShape.stem j τ).toShape * (12 : ℝ)^τ.toShape.vertexCount ≤ 16^Dv := by
  rw [FramedShape.shapeWeight_stem d j hγ0, mul_assoc]
  have hp : γ^((j : ℝ)/2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
  have hw := horizontal_shapeWeight_mul_twelve_le (d := d) hτ hsize hγ0.le hγ1
  exact (mul_le_mul hp hw (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by positivity))
    (by norm_num)).trans_eq (one_mul _)

noncomputable def freshD0RestMassConstant : ℝ := (8 : ℝ)^4 * (Nat.factorial 5 : ℝ)^2

theorem freshD0RestMassConstant_nonneg : 0 ≤ freshD0RestMassConstant := by
  unfold freshD0RestMassConstant
  positivity

theorem initialBetaD0Rest_term_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) {γ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (p : InitialBetaD0RestIndex H T) :
    |initialBetaD0RestCoefficient H T d m p| *
      geometricMass d γ (initialBetaD0RestShape H T p)
        (initialBetaD0RestTraversal H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p)
        (initialBetaD0RestWeights H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p) ≤
      |H p.1.2.val| * (freshD0RestMassConstant * initialZLeadBranchConstant *
        16^Dv * (d : ℝ)^(-(1 : ℝ))) := by
  let hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH.1 τ hτ
  have hτ := hgrammar p.1.2.val p.1.2.property
  have hI : ∀ s c, (initialStemFamilyShape H T p.1).index s c ≤ 2 :=
    fun s c => FramedShape.stem_boundedIndex p.1.1.val hτ.boundedIndex s.val c.val
  have hmass := d0Fresh_old_mass_le (initialStemFamilyShape H T p.1)
    (FramedShape.admissible_stem p.1.1.val hτ.admissible) (by exact Fin.zero_ne_one)
    hI hd hm hγ0 hγ1 p.2.1 p.2.2.1 p.2.2.2
  change |initialBetaD0RestLocalCoefficient H T d m p| *
      shapeWeight d γ (initialBetaD0RestShape H T p) ≤
    freshD0RestMassConstant * shapeWeight d γ (initialStemFamilyShape H T p.1) *
      (d : ℝ)^(-(1 : ℝ)) at hmass
  have hbranch : ((initialBetaD0RestWeights H hgrammar T p).factor : ℝ) ≤
      initialZLeadBranchConstant * (12 : ℝ)^p.1.2.val.toShape.vertexCount := by
    exact_mod_cast initialBetaD0RestWeights_factor_le H hgrammar T p
  have hsource := initialStem_weighted_mass_le (d := d) hτ
    (hH.2.1 p.1.2.val p.1.2.property) p.1.1.val hγ0 hγ1
  have hK := freshD0RestMassConstant_nonneg
  have hsw := shapeWeight_nonneg d hγ0.le (initialStemFamilyShape H T p.1)
  rw [geometricMass_eq_shapeWeight_mul_factor, initialBetaD0RestCoefficient, abs_mul,
    initialBetaSourceCoefficient, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    _ = |H p.1.2.val| * ((|initialBetaD0RestLocalCoefficient H T d m p| *
          shapeWeight d γ (initialBetaD0RestShape H T p)) *
            (initialBetaD0RestWeights H hgrammar T p).factor) := by ring
    _ ≤ |H p.1.2.val| * ((freshD0RestMassConstant *
          shapeWeight d γ (initialStemFamilyShape H T p.1) * (d : ℝ)^(-(1 : ℝ))) *
            (initialZLeadBranchConstant * (12 : ℝ)^p.1.2.val.toShape.vertexCount)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hmass hbranch (Nat.cast_nonneg _) (by positivity))
        (abs_nonneg _)
    _ = |H p.1.2.val| * (freshD0RestMassConstant * initialZLeadBranchConstant *
        (shapeWeight d γ (initialStemFamilyShape H T p.1) *
          (12 : ℝ)^p.1.2.val.toShape.vertexCount) * (d : ℝ)^(-(1 : ℝ))) := by ring
    _ ≤ _ := by
      gcongr
      exact hsource

noncomputable def initialBetaD0RestMassConstant : ℝ :=
  12 * freshD0RestMassConstant * initialZLeadBranchConstant

theorem initialBetaD0Rest_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : InitialBetaD0RestIndex H T, |initialBetaD0RestCoefficient H T d m p| *
      geometricMass d γ (initialBetaD0RestShape H T p)
        (initialBetaD0RestTraversal H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p)
        (initialBetaD0RestWeights H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p)) ≤
      initialBetaD0RestMassConstant * A * 16^Dv * (Dv + 3*T + 1 : ℝ)^2 *
        (d : ℝ)^(-(1 : ℝ)) := by
  let C : ℝ := freshD0RestMassConstant * initialZLeadBranchConstant *
    16^Dv * (d : ℝ)^(-(1 : ℝ))
  have hC : 0 ≤ C := by
    have := freshD0RestMassConstant_nonneg
    dsimp [C]
    positivity
  have hcount (p : InitialBetaIndex H T) :
      (Fintype.card (FreshD0RestTerm (initialStemFamilyShape H T p)) : ℝ) ≤
        12 * (Dv + 3*T + 1 : ℝ) := by
    have hv := initialStemFamilyShape_vertexCount H T p
    have hs := hH.2.1 p.2.val p.2.property
    have hj := p.1.isLt
    have hc : (initialStemFamilyShape H T p).circles ≤ Dv + 3*T + 1 := by
      unfold vertexCount at hv hs
      omega
    have hcR : ((initialStemFamilyShape H T p).circles : ℝ) ≤ (Dv + 3*T + 1 : ℝ) := by
      exact_mod_cast hc
    simp only [FreshD0RestTerm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  have hsum : (∑ p : InitialBetaIndex H T, |H p.2.val|) ≤ ((T + 1 : ℕ) : ℝ) * A := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hT : ((T + 1 : ℕ) : ℝ) ≤ (Dv + 3*T + 1 : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg Dv (α := ℝ), Nat.cast_nonneg T (α := ℝ)]
  calc
    _ ≤ ∑ p : InitialBetaD0RestIndex H T, |H p.1.2.val| * C :=
      Finset.sum_le_sum fun p _ => initialBetaD0Rest_term_mass_le H Dv T A hH hd hm hγ0 hγ1 p
    _ = ∑ p : InitialBetaIndex H T,
        (Fintype.card (FreshD0RestTerm (initialStemFamilyShape H T p)) : ℝ) * (|H p.2.val| * C) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ _t : FreshD0RestTerm (initialStemFamilyShape H T p), |H p.2.val| * C) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ p : InitialBetaIndex H T, (12 * (Dv + 3*T + 1 : ℝ)) * (|H p.2.val| * C) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hcount p)
        (mul_nonneg (abs_nonneg _) hC)
    _ = (12 * (Dv + 3*T + 1 : ℝ)) * (∑ p : InitialBetaIndex H T, |H p.2.val|) * C := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (12 * (Dv + 3*T + 1 : ℝ)) * (((T + 1 : ℕ) : ℝ) * A) * C := by gcongr
    _ ≤ (12 * (Dv + 3*T + 1 : ℝ)) * ((Dv + 3*T + 1 : ℝ) * A) * C := by gcongr
    _ = _ := by unfold initialBetaD0RestMassConstant; dsimp [C]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_remainder_mass` -/

section

/-! # The actual beta AT remainder has second-order weighted mass -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion

variable {d m : ℕ}

theorem zLead_shapeWeight (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ : 0 < γ) :
    shapeWeight d γ (zLead σ) = Real.sqrt 2 * γ^((1 : ℝ)/2) *
      shapeWeight d γ σ * (d : ℝ)^(-(1 : ℝ)/2) := by
  unfold shapeWeight
  rw [zLead_twiceExponent, zLead_squares, zLead_hermiteFactorialWeight σ hLR]
  have he : ((twiceExponent σ - 1 : ℤ) : ℝ) / 2 =
      (twiceExponent σ : ℝ) / 2 + (-(1 : ℝ)/2) := by push_cast; ring
  have hs : ((σ.squares + 1 : ℕ) : ℝ) / 2 = (σ.squares : ℝ)/2 + (1 : ℝ)/2 := by
    push_cast; ring
  rw [he, hs, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_add hd, Real.rpow_add hγ]
  ring

theorem zLead_shapeWeight_le (σ : BipartiteShape) (hLR : σ.left ≠ σ.right) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ (zLead σ) ≤ 2 * shapeWeight d γ σ * (d : ℝ)^(-(1 : ℝ)/2) := by
  rw [zLead_shapeWeight σ hLR hd hγ0]
  have hpow : γ^((1 : ℝ)/2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by norm_num)
  have htwo : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hw := shapeWeight_nonneg d hγ0.le σ
  calc Real.sqrt 2 * γ^((1 : ℝ)/2) * shapeWeight d γ σ * (d : ℝ)^(-(1 : ℝ)/2)
      ≤ (2 * 1) * shapeWeight d γ σ * (d : ℝ)^(-(1 : ℝ)/2) := by gcongr
    _ = _ := by ring

theorem initialZLeadStem_weighted_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) (j : ℕ) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ (zLead (FramedShape.stem j τ).toShape) * (12 : ℝ)^τ.toShape.vertexCount ≤
      2 * 16^Dv * (d : ℝ)^(-(1 : ℝ)/2) := by
  have hz := zLead_shapeWeight_le (FramedShape.stem j τ).toShape
    (by exact Fin.zero_ne_one) hd hγ0 hγ1
  have hs := horizontal_shapeWeight_mul_twelve_le (d := d) hτ hsize hγ0.le hγ1
  have hp : γ^((j : ℝ)/2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
  calc
    _ ≤ (2 * shapeWeight d γ (FramedShape.stem j τ).toShape * (d : ℝ)^(-(1 : ℝ)/2)) *
          (12 : ℝ)^τ.toShape.vertexCount := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = (2 * γ^((j : ℝ)/2)) *
          (shapeWeight d γ τ.toShape * (12 : ℝ)^τ.toShape.vertexCount) *
            (d : ℝ)^(-(1 : ℝ)/2) := by rw [FramedShape.shapeWeight_stem d j hγ0]; ring
    _ ≤ (2 * 1) * 16^Dv * (d : ℝ)^(-(1 : ℝ)/2) := by
      gcongr
      exact mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by positivity)
    _ = _ := by ring

theorem initialZLeadFamily_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (_hA : 0 ≤ A) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : InitialBetaIndex H T, |initialBetaSourceCoefficient H T p| *
      shapeWeight d γ (initialZLeadFamilyShape H T p) * initialBetaFamilyFactor H T p) ≤
      2 * ((T + 1 : ℕ) : ℝ) * A * 16^Dv * (d : ℝ)^(-(1 : ℝ)/2) := by
  let B : ℝ := 2 * 16^Dv * (d : ℝ)^(-(1 : ℝ)/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hper (j : Fin (T + 1)) (τ : {τ // τ ∈ H.support}) :
      |initialBetaSourceCoefficient H T (j, τ)| *
        shapeWeight d γ (initialZLeadFamilyShape H T (j, τ)) *
          initialBetaFamilyFactor H T (j, τ) ≤ |H τ.val| * B := by
    simp only [initialBetaSourceCoefficient, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, initialZLeadFamilyShape, initialBetaFamilyFactor]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (initialZLeadStem_weighted_mass_le (horizontalSpace_support hH.1 τ.val τ.property)
        (hH.2.1 τ.val τ.property) j.val hd hγ0 hγ1) (abs_nonneg _)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| * B :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ => hper j τ
    _ = ((T + 1 : ℕ) : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * B) := by
      rw [← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((T + 1 : ℕ) : ℝ) * (A * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hB) (Nat.cast_nonneg _)
    _ = _ := by dsimp [B]; ring

/-- A fixed local constant; it has no source-size or stem-depth exponent. -/
noncomputable def initialBetaATRestMassConstant : ℝ :=
  24 * atMassConst 2 * initialBetaATRestBranchConstant

theorem initialBetaATRest_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : InitialBetaATRestIndex H T, |initialBetaATRestCoefficient H T d m p| *
      geometricMass d γ (initialBetaATRestShape H T p)
        (initialBetaATRestTraversal H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p)
        (initialBetaATRestWeights H (fun τ hτ => horizontalSpace_support hH.1 τ hτ) T p)) ≤
      initialBetaATRestMassConstant * A * 16^Dv * (Dv + 3*T + 5 : ℝ)^5 *
        (d : ℝ)^(-(1 : ℝ)) := by
  let hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH.1 τ hτ
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by norm_num) hd
  have hK := atMassConst_nonneg 2
  have hsource := initialZLeadFamily_mass_le H Dv T A hH hA hd0 hγ0 hγ1
  have hrest := atRestFamily_mass_le (initialZLeadFamilyShape H T)
    (initialBetaSourceCoefficient H T) (initialBetaFamilyFactor H T)
    (fun p => ((initialBetaATRestWeights H hgrammar T p).factor : ℝ))
    (I := 2) (N := Dv + 3*T + 2) (F := (initialBetaATRestBranchConstant : ℝ))
    (fun p => zLead_admissible _ (FramedShape.admissible_stem p.1.val
      (hgrammar p.2.val p.2.property).admissible))
    (fun p => initialZLeadStem_index_le (hgrammar p.2.val p.2.property) p.1.val)
    (fun p => by
      change (zLead (FramedShape.stem p.1.val p.2.val).toShape).vertexCount ≤ _
      rw [initialZLeadStem_vertexCount]
      have hs := hH.2.1 p.2.val p.2.property
      have hj := p.1.isLt
      omega)
    (fun p => by unfold initialBetaFamilyFactor; positivity)
    (fun p => Nat.cast_nonneg _) (Nat.cast_nonneg _) (fun p => by
      unfold initialBetaFamilyFactor
      exact_mod_cast initialBetaATRestWeights_factor_le H hgrammar T p)
    hd hm hγ0 hγ1
  have hdprod : (d : ℝ)^(-(1 : ℝ)/2) * (d : ℝ)^(-(1 : ℝ)/2) =
      (d : ℝ)^(-(1 : ℝ)) := by rw [← Real.rpow_add hd0]; norm_num
  have hn : ((T + 1 : ℕ) : ℝ) ≤ (Dv + 3*T + 5 : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg Dv (α := ℝ), Nat.cast_nonneg T (α := ℝ)]
  have hn0 : 0 ≤ (Dv + 3*T + 5 : ℝ) := by positivity
  simp only [geometricMass_eq_shapeWeight_mul_factor]
  have heq : ((Dv + 3*T + 2 + 3 : ℕ) : ℝ) = (Dv + 3*T + 5 : ℝ) := by push_cast; ring
  rw [heq] at hrest
  calc
    _ = ∑ p : InitialBetaATRestIndex H T, |initialBetaATRestCoefficient H T d m p| *
        shapeWeight d γ (initialBetaATRestShape H T p) *
          (initialBetaATRestWeights H hgrammar T p).factor := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (12 * (Dv + 3*T + 5 : ℝ)^4) * atMassConst 2 * initialBetaATRestBranchConstant *
        (∑ p : InitialBetaIndex H T, |initialBetaSourceCoefficient H T p| *
          shapeWeight d γ (initialZLeadFamilyShape H T p) * initialBetaFamilyFactor H T p) *
            (d : ℝ)^(-(1 : ℝ)/2) := hrest
    _ ≤ (12 * (Dv + 3*T + 5 : ℝ)^4) * atMassConst 2 * initialBetaATRestBranchConstant *
        (2 * ((T + 1 : ℕ) : ℝ) * A * 16^Dv * (d : ℝ)^(-(1 : ℝ)/2)) *
          (d : ℝ)^(-(1 : ℝ)/2) := by gcongr
    _ = initialBetaATRestMassConstant * A * 16^Dv *
        ((Dv + 3*T + 5 : ℝ)^4 * ((T + 1 : ℕ) : ℝ)) * (d : ℝ)^(-(1 : ℝ)) := by
      rw [← hdprod]
      unfold initialBetaATRestMassConstant
      ring
    _ ≤ initialBetaATRestMassConstant * A * 16^Dv *
        ((Dv + 3*T + 5 : ℝ)^4 * (Dv + 3*T + 5 : ℝ)) * (d : ℝ)^(-(1 : ℝ)) := by
      have hC : 0 ≤ initialBetaATRestMassConstant := by
        unfold initialBetaATRestMassConstant
        positivity
      gcongr
    _ = _ := by ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_remainder_transport` -/

section

/-! # Deterministic transport of the two beta remainders to rho3 -/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion

variable {d m : ℕ}

theorem matrixDiagonal_energy_le_frob (X : Mat d) :
    (matrixDiagonalLinearMap d X) ⬝ᵥ (matrixDiagonalLinearMap d X) ≤ frobInner X X := by
  simp only [matrixDiagonalLinearMap, LinearMap.coe_mk, dotProduct,
    frobInner_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (X i j)) (Finset.mem_univ i)

/-- AT sends arbitrary diagonal coordinates to a Frobenius field with a fixed
window/H2 cost. It requires no information about the origin of those coordinates. -/
theorem frobInner_diagonalLift_le (v : Fin m → Fin d → ℝ) (hd : d ≠ 0) {γ : ℝ}
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (z : Fin d → ℝ) :
    frobInner (diagonalLift v z) (diagonalLift v z) ≤ 8 * (z ⬝ᵥ z) := by
  have hT : ‖traceFreeDiagonalCoordinates v‖^2 ≤ 2 := by
    simpa only [realMatrix_l2_opNorm_transpose] using
      traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 hd v hH2
  have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  calc
    _ ≤ 4 * ((traceFreeDiagonalCoordinates v *ᵥ z) ⬝ᵥ
        (traceFreeDiagonalCoordinates v *ᵥ z)) :=
      offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG _
    _ ≤ 4 * (‖traceFreeDiagonalCoordinates v‖^2 * (z ⬝ᵥ z)) :=
      mul_le_mul_of_nonneg_left (rectangular_mulVec_energy_le_l2_opNorm _ _) (by norm_num)
    _ ≤ 4 * (2 * (z ⬝ᵥ z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hz) (by norm_num)
    _ = _ := by ring

private theorem frobInner_add_le_two (X Y : Mat d) :
    frobInner (X + Y) (X + Y) ≤ 2 * frobInner X X + 2 * frobInner Y Y := by
  simp only [frobInner_eq_sum, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith [sq_nonneg (X i j - Y i j)]

/-- The actual beta receiver remainder is bounded from just the two explicit
second-order Frobenius fields. The source QF gate is not used. -/
theorem qfBound_initialBetaRemainder (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (v : Fin m → Fin d → ℝ) (hd : d ≠ 0) {γ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hAT : frobInner (initialBetaATRestField H v (T + 1))
      (initialBetaATRestField H v (T + 1)) ≤ ρ^2)
    (hD0 : frobInner (initialBetaD0RestField H v (T + 1))
      (initialBetaD0RestField H v (T + 1)) ≤ ρ^2) :
    QFBound (offdiagReceiver v (initialBetaSource H v (T + 1) -
      initialBetaFamilySequence H T d v 0)) (10000 * ρ) := by
  have he : initialBetaSource H v (T + 1) - initialBetaFamilySequence H T d v 0 =
      initialBetaATRestField H v (T + 1) +
        diagonalLift v (matrixDiagonalLinearMap d (initialBetaD0RestField H v (T + 1))) := by
    rw [initialBetaSource_eq_lead_add_rests H hH (T + 1) hd v,
      ← initialBetaLeadField_eq_family H T v]
    module
  have hL := frobInner_diagonalLift_le v hd hγ0 hγ1 hG hH2
    (matrixDiagonalLinearMap d (initialBetaD0RestField H v (T + 1)))
  have hdiag := matrixDiagonal_energy_le_frob (initialBetaD0RestField H v (T + 1))
  have hF := frobInner_add_le_two (initialBetaATRestField H v (T + 1))
    (diagonalLift v (matrixDiagonalLinearMap d (initialBetaD0RestField H v (T + 1))))
  have hrad : frobInner (initialBetaSource H v (T + 1) - initialBetaFamilySequence H T d v 0)
      (initialBetaSource H v (T + 1) - initialBetaFamilySequence H T d v 0) ≤ (5 * ρ)^2 := by
    rw [he]
    nlinarith [sq_nonneg ρ]
  have hoff : offdiagProjection d (initialBetaSource H v (T + 1) -
      initialBetaFamilySequence H T d v 0) =
      initialBetaSource H v (T + 1) - initialBetaFamilySequence H T d v 0 := by
    rw [he, map_add, initialBetaATRestField_offDiag H hH (T + 1) hd v]
    congr 1
    exact offdiagProjection_idempotent _
  convert qfBound_offdiagReceiver v hγ0 hγ1 hG hoff (mul_nonneg (by norm_num) hρ) hrad using 1; 
    ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_remainder_events` -/

section

/-! # Concrete q=128 events for rho3

All source geometry and masses are instantiated from the original horizontal
budget. The only sample gates are the MP window and the existing H2 gate.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport OriginalEstimatesProof CompressedLiftGram JacobiKernel
open VerticalLongFiniteCoefficients ProperRecursion

/-- A source-polynomial mass is absorbed in the fixed threshold of the q=128
Frobenius event. The positive source scale remains quantified afterwards. -/
theorem eventually_sourcePolynomial_frob_failure_le (Δ I r p B : ℕ) (C κ : ℝ)
    (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ {J : Type} [Fintype J] (σ : J → BipartiteShape)
      (U : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (U j)) (c : J → ℝ)
      (S : ℝ) (Dv T : ℕ), 0 < S → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      (∀ v : Fin m → Fin d → ℝ, (∑ j, c j • (σ j).matrix v).IsSymm) →
      (∀ j, c j ≠ 0 → GeometricWord.Admissible (σ j)) →
      (∀ j x, activeDegree (σ j) x ≤ Δ) → (∀ j s t, (σ j).index s t ≤ I) →
      (∀ j, (σ j).vertexCount ≤ Dv + 3*T + B) → (∀ j, (U j).roots.card ≤ r) →
      (∑ j, |c j| * geometricMass d γ (σ j) (U j) (W j)) ≤
        C * S * (Dv + 3*T + B : ℝ)^p * (d : ℝ)^(-(1 : ℝ)) →
      gaussianSample d m {v | ¬frobInner (∑ j, c j • (σ j).matrix v)
        (∑ j, c j • (σ j).matrix v) ≤ (S * (d : ℝ)^(-15/32 : ℝ))^2} ≤
          ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := by
  let L : ℝ := |1 + 3*κ| + B
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_combination_frob_failure_le_scaled Δ I r 128 p (by norm_num)
    (1 + 3*κ) B (C * L^p) 1 (15/32) 5 (by norm_num), eventually_ge_atTop (1 : ℕ)]
    with d htail hd m γ hcal hγ hγ1 J _ σ U W c S Dv T hS hDv hT hsym hadm hdeg hidx hsize hroots hmass
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hN : (Dv + 3*T + B : ℝ) ≤ L * (Real.log (d : ℝ) + 1) := by
    have ha := le_abs_self (1 + 3*κ)
    have habs := abs_nonneg (1 + 3*κ)
    have hB := Nat.cast_nonneg B (α := ℝ)
    dsimp [L]
    nlinarith
  have hsR (j : J) : (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤
      (1 + 3*κ) * Real.log (d : ℝ) + B := by
    have hs : (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ (Dv + 3*T + B : ℝ) := by
      exact_mod_cast hsize j
    nlinarith
  suffices (∑ j, |c j| * geometricMass d γ (σ j) (U j) (W j)) ≤
      S * (C * L^p * (Real.log (d : ℝ) + 1)^p * (d : ℝ)^(-1 : ℝ)) by
    simpa only [neg_div] using htail m γ hcal hγ hγ1 σ U W c S hS hsym hadm hdeg hidx hsR hroots this
  calc
    _ ≤ C * S * (Dv + 3*T + B : ℝ)^p * (d : ℝ)^(-(1 : ℝ)) := hmass
    _ ≤ C * S * (L * (Real.log (d : ℝ) + 1))^p * (d : ℝ)^(-(1 : ℝ)) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

theorem eventually_initialBetaATRest_frob_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v | ¬frobInner (initialBetaATRestField H v (T + 1))
        (initialBetaATRestField H v (T + 1)) ≤ ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} ≤
          ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := by
  have hC : 0 ≤ initialBetaATRestMassConstant := by
    have := atMassConst_nonneg 2
    unfold initialBetaATRestMassConstant
    positivity
  filter_upwards [eventually_sourcePolynomial_frob_failure_le 10 6 15 5 6
    initialBetaATRestMassConstant κ hC, eventually_ge_atTop (1 : ℕ)]
    with d htail hd m γ hcal hγ hγ1 H Dv T A hH hA hDv hT
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hdn : d ≠ 0 := by omega
  have hm : (m : ℝ) = γ/2*(d : ℝ)^2 :=
    (div_eq_iff (pow_ne_zero 2 hd0.ne')).mp hcal
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | ¬frobInner (initialBetaATRestField H v (T + 1))
        (initialBetaATRestField H v (T + 1)) ≤ ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} = ∅ := by
      ext v
      simp [hHz, hAz, frobInner_eq_sum]
    rw [he, measure_empty]
    exact bot_le
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hmeta := initialBetaATRestShape_metadata H hp T
  have hmass := initialBetaATRest_mass_le H Dv T A hH hA hd1 hm
    (by linarith : 0 < γ) (by linarith : γ ≤ 1)
  have hm' : (∑ p : InitialBetaATRestIndex H T, |initialBetaATRestCoefficient H T d m p| *
      geometricMass d γ (initialBetaATRestShape H T p) (initialBetaATRestTraversal H hp T p)
        (initialBetaATRestWeights H hp T p)) ≤
      initialBetaATRestMassConstant * (A * 16^Dv) * (Dv + 3*T + 6 : ℝ)^5 *
        (d : ℝ)^(-(1 : ℝ)) := by
    apply hmass.trans
    calc initialBetaATRestMassConstant * A * 16^Dv * (Dv + 3*T + 5 : ℝ)^5 *
        (d : ℝ)^(-(1 : ℝ)) = initialBetaATRestMassConstant * (A * 16^Dv) *
          (Dv + 3*T + 5 : ℝ)^5 * (d : ℝ)^(-(1 : ℝ)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have he := htail m γ hcal hγ hγ1 (initialBetaATRestShape H T)
    (initialBetaATRestTraversal H hp T) (initialBetaATRestWeights H hp T)
    (initialBetaATRestCoefficient H T d m) (A * 16^Dv) Dv T (by positivity) hDv hT
    (fun v => by rw [initialBetaATRest_combination]; exact initialBetaATRestField_isSymm H hp _ hdn v)
    (initialBetaATRestShape_admissible H hp T) (fun p => (hmeta p).1)
    (fun p => (hmeta p).2.1) (fun p => by
      have hs := (hmeta p).2.2
      have hτ := hH.2.1 p.1.2.val p.1.2.property
      omega) (initialBetaATRestTraversal_roots_card_le H hp T) hm'
  simpa only [initialBetaATRest_combination] using he

theorem eventually_initialBetaD0Rest_frob_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v | ¬frobInner (initialBetaD0RestField H v (T + 1))
        (initialBetaD0RestField H v (T + 1)) ≤ ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} ≤
          ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := by
  have hC : 0 ≤ initialBetaD0RestMassConstant := by
    have := freshD0RestMassConstant_nonneg
    unfold initialBetaD0RestMassConstant
    positivity
  filter_upwards [eventually_sourcePolynomial_frob_failure_le 7 5 7 2 2
    initialBetaD0RestMassConstant κ hC, eventually_ge_atTop (1 : ℕ)]
    with d htail hd m γ hcal hγ hγ1 H Dv T A hH hA hDv hT
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hm : (m : ℝ) = γ/2*(d : ℝ)^2 :=
    (div_eq_iff (pow_ne_zero 2 hd0.ne')).mp hcal
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | ¬frobInner (initialBetaD0RestField H v (T + 1))
        (initialBetaD0RestField H v (T + 1)) ≤ ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ))^2} = ∅ := by
      ext v
      simp [hHz, hAz, frobInner_eq_sum]
    rw [he, measure_empty]
    exact bot_le
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hmeta := initialBetaD0RestShape_metadata H hp T
  have hmass := initialBetaD0Rest_mass_le H Dv T A hH hA hd1 hm
    (by linarith : 0 < γ) (by linarith : γ ≤ 1)
  have hm' : (∑ p : InitialBetaD0RestIndex H T, |initialBetaD0RestCoefficient H T d m p| *
      geometricMass d γ (initialBetaD0RestShape H T p) (initialBetaD0RestTraversal H hp T p)
        (initialBetaD0RestWeights H hp T p)) ≤
      initialBetaD0RestMassConstant * (A * 16^Dv) * (Dv + 3*T + 2 : ℝ)^2 *
        (d : ℝ)^(-(1 : ℝ)) := by
    apply hmass.trans
    calc initialBetaD0RestMassConstant * A * 16^Dv * (Dv + 3*T + 1 : ℝ)^2 *
        (d : ℝ)^(-(1 : ℝ)) = initialBetaD0RestMassConstant * (A * 16^Dv) *
          (Dv + 3*T + 1 : ℝ)^2 * (d : ℝ)^(-(1 : ℝ)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have he := htail m γ hcal hγ hγ1 (initialBetaD0RestShape H T)
    (initialBetaD0RestTraversal H hp T) (initialBetaD0RestWeights H hp T)
    (initialBetaD0RestCoefficient H T d m) (A * 16^Dv) Dv T (by positivity) hDv hT
    (initialBetaD0Rest_combination_isSymm H T) (initialBetaD0RestShape_admissible H hp T)
    (fun p => (hmeta p).1) (fun p => (hmeta p).2.1) (fun p => by
      have hs := (hmeta p).2.2
      have hτ := hH.2.1 p.1.2.val p.1.2.property
      omega) (initialBetaD0RestTraversal_roots_card_le H hp T) hm'
  simpa only [initialBetaD0Rest_combination] using he

/-- The actual rho3 endpoint. The two second-order fields cost two d^-5
failures; the existing MP and H2 gates supply the deterministic receiver bound. -/
theorem eventually_initialBetaRemainder_qf_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (offdiagReceiver v (initialBetaSource H v (T + 1) -
          initialBetaFamilySequence H T d v 0))
            (10000 * ((A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ)))} ≤
        ENNReal.ofReal (2 * (d : ℝ)^(-5 : ℝ)) := by
  filter_upwards [eventually_initialBetaATRest_frob_failure_le κ,
    eventually_initialBetaD0Rest_frob_failure_le κ, eventually_ge_atTop (1 : ℕ)]
    with d hAT hD0 hd m γ hcal hγ hγ1 H Dv T A hH hA hDv hT
  let ρ : ℝ := (A * 16^Dv) * (d : ℝ)^(-15/32 : ℝ)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have ha := hAT m γ hcal hγ hγ1 H Dv T A hH hA hDv hT
  have hb := hD0 m γ hcal hγ hγ1 H Dv T A hH hA hDv hT
  let E := {v : Fin m → Fin d → ℝ | ¬frobInner (initialBetaATRestField H v (T + 1))
    (initialBetaATRestField H v (T + 1)) ≤ ρ^2}
  let F := {v : Fin m → Fin d → ℝ | ¬frobInner (initialBetaD0RestField H v (T + 1))
    (initialBetaD0RestField H v (T + 1)) ≤ ρ^2}
  have hs : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬QFBound (offdiagReceiver v (initialBetaSource H v (T + 1) -
        initialBetaFamilySequence H T d v 0)) (10000 * ρ)} ⊆ E ∪ F := by
    intro v hv
    by_contra hn
    have he : v ∉ E := fun he => hn (Or.inl he)
    have hf : v ∉ F := fun hf => hn (Or.inr hf)
    apply hv.2.2
    exact qfBound_initialBetaRemainder H (horizontalSpace_support hH.1) T v (by omega)
      hρ hγ hγ1 hv.1 hv.2.1 (not_not.mp he) (not_not.mp hf)
  calc
    _ ≤ gaussianSample d m (E ∪ F) := measure_mono hs
    _ ≤ gaussianSample d m E + gaussianSample d m F := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) + ENNReal.ofReal ((d : ℝ)^(-5 : ℝ)) := add_le_add ha hb
    _ = ENNReal.ofReal (2 * (d : ℝ)^(-5 : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end EllipsoidFitting.Graph.BetaInsertion

end
