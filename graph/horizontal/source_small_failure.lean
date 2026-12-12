import graph.horizontal.scaling
import graph.coefficient_bounds
import graph.semicircle.recurrence
import graph.semicircle.bias
import graph.vertical.root.pair.small_failure

/-!
# Source small failure

This module collects the following parts, each in its own section:

- `envelope`: Coefficient bounds for the actual horizontal polynomial
- `collision_mean`: Exact centering of horizontal collisions after the first step
- `source_small_failure`: The actual canonical horizontal-source radius at a smaller failure budget, using the SAME original moment and zero-radius argument.
-/

/-! ## `envelope` -/

section

/-!
# Coefficient bounds for the actual horizontal polynomial

These bounds apply after collecting identical framed shapes. Every ordered
tuple is included, and collecting its coefficient can only decrease absolute
coefficient mass. The resulting envelope is exponential in the total child
size, as required by the original uniform graph estimates.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

open Quantitative

namespace ProperRecursion

/-- The exact ordered-tuple coefficient envelope, valid even when graph
encodings collide or signed coefficients cancel. -/
theorem properHorizontalChain_l1_le (f : DerivationTree →₀ ℝ) (j : ℕ) :
    finiteCoefficientL1 (properHorizontalChain f j) ≤ finiteCoefficientL1 f ^ j := by
  calc
    _ ≤ ∑ children : Fin j → f.support, |∏ i, f (children i).val| := by
      simpa only [properHorizontalChain, finiteCoefficientL1_single] using
        finiteCoefficientL1_sum_le Finset.univ (fun children : Fin j → f.support =>
          Finsupp.single (FramedShape.chain
            (List.ofFn (fun i => Cactus.encode (children i).val)))
              (∏ i, f (children i).val))
    _ = (∑ t : f.support, |f t.val|) ^ j := by
      simp only [Finset.abs_prod]
      exact (Fintype.sum_pow (fun t : f.support => |f t.val|) j).symm
    _ = _ := by
      congr 1
      exact Finset.sum_attach f.support (fun t => |f t|)

theorem properHorizontalPolynomial_l1_le (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, |b j| ≤ B) :
    finiteCoefficientL1 (properHorizontalPolynomial b D f) ≤
      (D + 1 : ℝ) * B * max 1 (finiteCoefficientL1 f) ^ D := by
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
        finiteCoefficientL1 (b j.val • properHorizontalChain f j.val) :=
      finiteCoefficientL1_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
        B * max 1 (finiteCoefficientL1 f) ^ D := by
      apply Finset.sum_le_sum
      intro j hj
      rw [finiteCoefficientL1_smul]
      have hpow : finiteCoefficientL1 f ^ j.val ≤ max 1 (finiteCoefficientL1 f) ^ D :=
          (pow_le_pow_left₀ (finiteCoefficientL1_nonneg _) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ j.isLt))
      exact mul_le_mul (hb _) ((properHorizontalChain_l1_le f _).trans hpow)
          (finiteCoefficientL1_nonneg _) hB
    _ ≤ ∑ _j : Fin (D + 1), B * max 1 (finiteCoefficientL1 f) ^ D := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj hnot
      positivity
    _ = _ := by simp; ring

/-- A uniform exponential bound for the concrete retained child expansion. -/
theorem retained_l1_le_exp (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5) :
    max 1 (finiteCoefficientL1 (retained b L D S)) ≤ Real.exp (85 * (S + 1 : ℝ)) := by
  have he := tree_coefficient_envelope _ S (retained_support_cost b L D S)
    (retained_coefficient_abs_le b L D S hb)
  apply max_le
  · exact Real.one_le_exp (by positivity)
  · have hnon := finiteCoefficientL1_nonneg (retained b L D S)
    exact (show finiteCoefficientL1 (retained b L D S) ≤
      3 * (((2 * S + 1 : ℕ) : ℝ) * 80 ^ S) by nlinarith).trans
        (three_coefficient_bound_le_exp S)

/-- The horizontal polynomial has exponential, rather than iterated,
coefficient growth in the total child size.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem retained_horizontal_l1_le_exp (b c : ℕ → ℝ) (L D S : ℕ)
    (hb : ∀ j, |b j| ≤ 5) (hc : ∀ j, |c j| ≤ 5) :
    finiteCoefficientL1 (properHorizontalPolynomial b D (retained c L D S)) ≤
      Real.exp (100 * (D + 1 : ℝ) * (S + 1 : ℝ)) := by
  have hp : max 1 (finiteCoefficientL1 (retained c L D S)) ^ D ≤
      Real.exp ((D : ℝ) * (85 * (S + 1 : ℝ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (retained_l1_le_exp c L D S hc) D
  have hD : (D + 1 : ℝ) ≤ Real.exp (D + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (D + 1 : ℝ)]
  have h5 : (5 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  calc
    _ ≤ (D + 1 : ℝ) * 5 * max 1 (finiteCoefficientL1 (retained c L D S)) ^ D :=
      properHorizontalPolynomial_l1_le b D _ (by norm_num) hb
    _ ≤ Real.exp (D + 1 : ℝ) * Real.exp 5 *
        Real.exp ((D : ℝ) * (85 * (S + 1 : ℝ))) := by gcongr
    _ = Real.exp ((D + 1 : ℝ) + 5 + (D : ℝ) * (85 * (S + 1 : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D),
        (Nat.cast_nonneg S : (0 : ℝ) ≤ S)])

end ProperRecursion
end EllipsoidFitting.Graph

end

/-! ## `collision_mean` -/

section

/-! # Exact centering of horizontal collisions after the first step

The two boundary columns of a cactus have identical incidence. In a horizontal
join they touch different squares. Gaussian Hermite orthogonality therefore
annuls the covariance between a cactus and a chain of length at least two.
-/

open MeasureTheory Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph
open Quantitative ProperRecursion

private theorem cactus_not_iso_join (t u : DerivationTree) (σ : FramedShape) :
    ¬ Nonempty (BipartiteShape.Iso (Cactus.encode t).toShape
      ((Cactus.encode u).join σ).toShape) := by
  rintro ⟨e⟩
  let τ := Cactus.encode u
  obtain ⟨a,ha⟩ := Cactus.encode_circle_not_isolated u (Cactus.encode u).toShape.left
  have hal : a.val < τ.squares := a.isLt
  let a' : Fin (τ.join σ).toShape.squares := ⟨a.val, by
    change a.val < τ.squares + σ.squares
    omega⟩
  let b := e.square.symm a'
  have h₁ := e.edge b (Cactus.encode t).toShape.left
  have h₂ := e.edge b (Cactus.encode t).toShape.right
  have hbb : e.square b = a' := Equiv.apply_symm_apply _ _
  rw [hbb, e.left] at h₁
  rw [hbb, e.right] at h₂
  have hh := (h₁.trans (Cactus.encode_boundarySymmetric t b.val)).trans h₂.symm
  change (τ.join σ).edge a.val 0 = (τ.join σ).edge a.val 1 at hh
  change τ.edge a.val 0 ≠ 0 at ha
  simp [FramedShape.join, FramedShape.value, hal, ha] at hh

private theorem integral_cactus_mul_chain_entry {d m : ℕ} (t : DerivationTree)
    (ts : List DerivationTree) (hn : 2 ≤ ts.length) (i j k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (Cactus.encode t).toShape.matrix v i j *
      (FramedShape.chain (ts.map Cactus.encode)).toShape.matrix v j k ∂gaussianSample d m) = 0 := by
  let τ := Cactus.encode t
  let σ := FramedShape.chain (ts.map Cactus.encode)
  have hne : ts.map Cactus.encode ≠ [] := by simp; intro he; simp [he] at hn
  have hσcol : σ.RegularColumns := FramedShape.chain_regularColumns hne (by
    intro a ha; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha; exact Cactus.encode_regularColumns a)
  have hσidx : σ.BoundedIndex := FramedShape.chain_boundedIndex _ (by
    intro a ha; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha; exact Cactus.encode_boundedIndex a)
  change (∫ v : Fin m → Fin d → ℝ, τ.toShape.matrix v i j * σ.toShape.matrix v j k ∂gaussianSample d m) = 0
  by_cases hik : i = k
  · subst k
    have hsym (v : Fin m → Fin d → ℝ) : τ.toShape.matrix v i j = τ.toShape.matrix v j i :=
      (Cactus.encode_matrix_isSymm t v).apply j i
    simp_rw [hsym]
    apply BipartiteShape.integral_matrix_entry_mul_eq_zero _ _
      (Cactus.encode_index_le_two t) (fun a b => hσidx a b)
      (Cactus.encode_square_not_isolated t) (Cactus.encode_circle_not_isolated t)
    · have hi : σ.SquareIncidence := FramedShape.chain_squareIncidence hne (by
        intro a ha; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha; exact Cactus.encode_squareIncidence a)
      intro a
      obtain ⟨c, hc, he⟩ := hi a a.isLt
      have ha : a.val < σ.squares := a.isLt
      exact ⟨⟨c,hc⟩, by simpa [FramedShape.value, FramedShape.toShape, ha, hc] using he⟩
    · intro c
      have h := hσcol c
      have hc : c.val < σ.interior + 2 := c.isLt
      have hpos : 0 < σ.column c := by rw [h]; split_ifs <;> omega
      obtain ⟨a,_, ha⟩ := Finset.sum_pos_iff.mp hpos
      exact ⟨a, by simpa [FramedShape.value, FramedShape.toShape, a.isLt, hc] using ha.ne'⟩
    · cases ts with
      | nil => simp at hn
      | cons u ts =>
        cases ts with
        | nil => simp at hn
        | cons v vs => exact cactus_not_iso_join t u _
  · let ε : Fin d → ℝ := fun x => if x = i then -1 else 1
    have hε (x : Fin d) : ε x ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
    have hμ := measurePreserving_signSample d m ε hε
    let F := fun v : Fin m → Fin d → ℝ => τ.toShape.matrix v i j * σ.toShape.matrix v j k
    have hf : IsPolyFn F := (τ.toShape.matrix_isPolyFn i j).mul (σ.toShape.matrix_isPolyFn j k)
    have hmap := integral_map (μ := gaussianSample d m) hμ.measurable.aemeasurable
      (hμ.map_eq.symm ▸ hf.integrable.aestronglyMeasurable)
    rw [hμ.map_eq] at hmap
    have hflip (v : Fin m → Fin d → ℝ) :
        F (fun a x => ε x * v a x) = -F v := by
      unfold F
      rw [τ.matrix_sign (Cactus.encode_regularColumns t) (Cactus.encode_boundedIndex t) ε hε,
        σ.matrix_sign hσcol hσidx ε hε]
      have hi : ε i = -1 := by simp [ε]
      have hk : ε k = 1 := by simp [ε, Ne.symm hik]
      rw [hi,hk]
      linear_combination -τ.toShape.matrix v i j * σ.toShape.matrix v j k * hε j
    change (∫ v, F v ∂gaussianSample d m) = ∫ v, F (fun a x => ε x * v a x) ∂gaussianSample d m at hmap
    simp_rw [hflip] at hmap
    rw [integral_neg] at hmap
    change (∫ v, F v ∂gaussianSample d m) = 0
    linarith

namespace OriginalEstimatesProof

/-- The actual uncentered product of an arbitrary signed cactus expansion and an
injective chain of arity at least two has zero entrywise Gaussian mean. -/
theorem integral_evaluate_mul_horizontal {d m s : ℕ} (f g : DerivationTree →₀ ℝ)
    (hs : 2 ≤ s) (i k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (evaluate v f * evaluateFramed v (properHorizontalChain g s)) i k ∂gaussianSample d m) = 0 := by
  let H (v : Fin m → Fin d → ℝ) := evaluateFramed v (properHorizontalChain g s)
  have hp (j : Fin d) (t : DerivationTree) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (Cactus.encode t).toShape.matrix v i j * H v j k) :=
    ((Cactus.encode t).toShape.matrix_isPolyFn i j).mul (evaluateFramed_isPolyFn _ j k)
  have hterm (j : Fin d) (t : DerivationTree) :
      (∫ v : Fin m → Fin d → ℝ, (Cactus.encode t).toShape.matrix v i j * H v j k
        ∂gaussianSample d m) = 0 := by
    simp only [H, properHorizontalChain, map_sum, evaluateFramed, Finsupp.linearCombination_single,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro w _
      simp_rw [mul_left_comm ((Cactus.encode t).toShape.matrix _ i j), integral_const_mul]
      have hlen : 2 ≤ (List.ofFn (fun a : Fin s => (w a).val)).length := by simpa
      have hz := integral_cactus_mul_chain_entry (d:=d) (m:=m) t _ hlen i j k
      simp only [List.map_ofFn, Function.comp_def] at hz
      rw [hz, mul_zero]
    · intro w _
      exact (((Cactus.encode t).toShape.matrix_isPolyFn i j).mul
        (((FramedShape.chain (List.ofFn (fun a => Cactus.encode (w a).val))).toShape.matrix_isPolyFn
          j k).smul _)).integrable
  change (∫ v, (evaluate v f * H v) i k ∂gaussianSample d m) = 0
  simp only [Matrix.mul_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j _
    simp_rw [evaluate_entry, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hterm, mul_zero, Finset.sum_const_zero]
    · intro t _
      exact ((hp j t).smul _).integrable
  · intro j _
    exact ((evaluate_isPolyFn f i j).mul (evaluateFramed_isPolyFn _ j k)).integrable

/-- All collision levels after the first have exactly zero Gaussian mean, in
every finite dimension and at every degree. -/
theorem semicircleCollision_mean_eq_zero {d m s : ℕ} (f : DerivationTree →₀ ℝ) (hs : 2 ≤ s)
    (i k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, semicircleCollision f s v i k ∂gaussianSample d m) = 0 := by
  simp_rw [semicircleCollision, horizontalRecurrenceLevel_pos f (show 0 < s by omega),
    horizontalRecurrenceLevel_pos f (show 0 < s+1 by omega),
    horizontalRecurrenceLevel_pos f (show 0 < s-1 by omega), Matrix.sub_apply]
  have hprod : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (evaluate v f * evaluateFramed v (properHorizontalChain f s)) i k) := by
    simp only [Matrix.mul_apply]
    exact IsPolyFn.sum _ (fun j _ => (evaluate_isPolyFn f i j).mul (evaluateFramed_isPolyFn _ j k))
  have hnext := evaluateFramed_isPolyFn (d:=d) (m:=m) (properHorizontalChain f (s+1)) i k
  have hprev := evaluateFramed_isPolyFn (d:=d) (m:=m) (properHorizontalChain f (s-1)) i k
  let A := fun v : Fin m → Fin d → ℝ => (evaluate v f * evaluateFramed v (properHorizontalChain f s)) i k
  let B := fun v : Fin m → Fin d → ℝ => evaluateFramed v (properHorizontalChain f (s+1)) i k
  let C := fun v : Fin m → Fin d → ℝ => evaluateFramed v (properHorizontalChain f (s-1)) i k
  rw [integral_sub (f := fun v => A v-B v) (g := C) (hprod.integrable.sub hnext.integrable) hprev.integrable]
  dsimp only [A,B,C]
  rw [integral_sub hprod.integrable hnext.integrable, integral_evaluate_mul_horizontal f f hs,
    integral_horizontal_entry_eq_zero f (by omega : 0 < s+1),
    integral_horizontal_entry_eq_zero f (by omega : 0 < s-1)]
  simp

/-- Entrywise Gaussian mean of a complete collision matrix. -/
noncomputable def collisionMean (d m : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ) : Mat d :=
  fun i k => ∫ v, semicircleCollision f s v i k ∂gaussianSample d m

theorem collisionMean_one (d m : ℕ) (f : DerivationTree →₀ ℝ) :
    collisionMean d m f 1 = semicircleBias d m f 2 := by
  have he (v : Fin m → Fin d → ℝ) : semicircleCollision f 1 v = semicircleError f 2 v := by
    rw [semicircleCollision_one, semicircleError]
    have hp : Polynomial.aeval (evaluate v f) (varianceChebyshev 1 2) = evaluate v f ^ 2-1 := by
      simp [varianceChebyshev, pow_two]
    rw [hp]
    abel
  ext i k
  simp only [collisionMean, semicircleBias, he]

theorem collisionMean_eq_zero (d m : ℕ) (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 2 ≤ s) :
    collisionMean d m f s = 0 := by
  ext i k
  exact semicircleCollision_mean_eq_zero f hs i k

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `source_small_failure` -/

section

/-! The actual canonical horizontal-source radius at a smaller failure
budget, using the SAME original moment and zero-radius argument. -/
open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion OriginalEstimatesProof VerticalMPCollision

end EllipsoidFitting.Graph.HorizontalSourceMoments

end
