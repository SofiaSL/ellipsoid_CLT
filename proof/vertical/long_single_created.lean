import proof.boundary_parity
import proof.horizontal_source
import proof.vertical.long_single_created_family_mass
import proof.vertical.long_single_ward
import graph.vertical.tail_variance
import proof.geometric.word_branch

/-!
# Long single created

This module collects the following parts, each in its own section:

- `long_single_created_parity`
- `long_single_created_signed_family`
- `long_single_created_family_budget`
- `long_single_created_family_free`
- `long_single_created_metadata`
- `long_single_created_weight`
-/

/-! ## `long_single_created_parity` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
namespace GeometricWord
open HorizontalSpaceSupport

theorem ProperHorizontalShape.boundaryParity {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    EvenRows τ.toShape ∧ BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right := by
  constructor
  · intro s
    have h := congrArg (fun z : ℕ => (z : ZMod 2)) (hτ.row_sum s)
    simpa only [Nat.cast_sum,show ((4 : ℕ) : ZMod 2)=0 from rfl] using h
  · intro c
    have h := congrArg (fun z : ℕ => (z : ZMod 2)) (hτ.column_sum c)
    rw [Nat.cast_sum] at h
    rw [h]
    have hL : c=τ.toShape.left ↔ c.val=0 := Fin.ext_iff
    have hR : c=τ.toShape.right ↔ c.val=1 := Fin.ext_iff
    simp only [hL,hR,Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat,
      show (2 : ZMod 2)=0 from rfl]
    split_ifs <;> norm_num at * <;> omega

end GeometricWord
namespace PatternExpansion
open GeometricWord HorizontalSpaceSupport

/-- Every retained valid created graph inherits parity, including its canonical framing. -/
theorem singleCreatedFramed_boundaryParity (τ : FramedShape)
    (hrow : EvenRows τ.toShape) (hcol : BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right)
    (p : SingleCreatedIndex τ)
    (hv : TermValid τ.toShape (none,some p.1,p.2.1) p.2.2)
    (hnd : (decorated τ.toShape (none,some p.1,p.2.1)).shape.left ≠
      (decorated τ.toShape (none,some p.1,p.2.1)).shape.right) :
    EvenRows (singleCreatedFramed τ p).toShape ∧
    BoundaryColumns (singleCreatedFramed τ p).toShape
      (singleCreatedFramed τ p).toShape.left (singleCreatedFramed τ p).toShape.right := by
  obtain ⟨hr,hc⟩ := boundaryParity_termShape τ.toShape hrow hcol _ _ hv
  let e := (termShape τ.toShape (none,some p.1,p.2.1) p.2.2).toFramedIso
    (termShape_left_ne_right _ _ _ hnd)
  exact ⟨hr.of_iso e,hc.of_iso e⟩

/-- The first expansion and every further lift of every wrapped created source are admissible. -/
theorem singleCreatedFramed_all_pattern_admissible (τ : FramedShape)
    (hrow : EvenRows τ.toShape) (hcol : BoundaryColumns τ.toShape τ.toShape.left τ.toShape.right)
    (p : SingleCreatedIndex τ)
    (hv : TermValid τ.toShape (none,some p.1,p.2.1) p.2.2)
    (hnd : (decorated τ.toShape (none,some p.1,p.2.1)).shape.left ≠
      (decorated τ.toShape (none,some p.1,p.2.1)).shape.right)
    (k : ℕ) (π : Pattern (FramedShape.stem k (singleCreatedFramed τ p)).toShape)
    (b : Fin 4→ Bool) (hv' : TermValid _ π b)
    (hnd' : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem k (singleCreatedFramed τ p)).toShape π b) := by
  obtain ⟨hr,hc⟩ := singleCreatedFramed_boundaryParity τ hrow hcol p hv hnd
  obtain ⟨hr',hc'⟩ := boundaryParity_stem (singleCreatedFramed τ p) hr hc k
  exact admissible_termShape_of_boundaryParity _ hr' hc' π b hv' hnd'

end PatternExpansion
end EllipsoidFitting.Graph

end

/-! ## `long_single_created_signed_family` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.PatternExpansion
open MPInsertion.GaussianIBP ProperRecursion RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- Valid, noncollapsed members; the omitted terms have identically zero coefficient. -/
noncomputable def singleCreatedActiveTerms (τ : FramedShape) : Finset (SingleCreatedIndex τ) :=
  (singleCreatedTerms τ).filter fun p =>
    TermValid τ.toShape (none, some p.1, p.2.1) p.2.2 ∧
      (decorated τ.toShape (none, some p.1, p.2.1)).shape.left ≠
        (decorated τ.toShape (none, some p.1, p.2.1)).shape.right

theorem termCoeff_eq_zero_of_not_active (τ : FramedShape) (p : SingleCreatedIndex τ)
    (hp : p ∈ singleCreatedTerms τ) (hn : p ∉ singleCreatedActiveTerms τ) :
    termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 = 0 := by
  by_contra hc
  exact hn (Finset.mem_filter.mpr ⟨hp,
    termValid_and_left_ne_right_of_termCoeff_ne_zero τ.toShape _ _ hc⟩)

theorem principalCreatedSource_eq_activeFamily (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    principalCreatedSource H v j =
      ∑ τ ∈ H.support, ∑ p ∈ singleCreatedActiveTerms (FramedShape.stem j τ),
        (-2 * H τ * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2) •
          framedWrap v (singleCreatedFramed (FramedShape.stem j τ) p) 0 := by
  rw [principalCreatedSource_eq_framedFamily H hrow hcol]
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  rw [termCoeff_eq_zero_of_not_active _ p hp hn, mul_zero, zero_smul]

abbrev SignedCreatedIndex (H : FramedCombination) (T : ℕ) :=
  Σ j : Fin (T + 1), Σ τ : {τ // τ ∈ H.support},
    {p : SingleCreatedIndex (FramedShape.stem j.val τ.val) //
      p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ.val)}

noncomputable def signedCreatedFrame (H : FramedCombination) (T : ℕ)
    (p : SignedCreatedIndex H T) : FramedShape :=
  singleCreatedFramed (FramedShape.stem p.1.val p.2.1.val) p.2.2.val

noncomputable def signedCreatedCoefficient (H : FramedCombination) (T d m : ℕ)
    (p : SignedCreatedIndex H T) : ℝ :=
  (-1 : ℝ)^p.1.val * (-2 * H p.2.1.val *
    termCoeff (FramedShape.stem p.1.val p.2.1.val).toShape d m
      (none, some p.2.2.val.1, p.2.2.val.2.1) p.2.2.val.2.2)

/-- The finite family preserves the original signs at both the source and stem levels. -/
theorem familyWrap_signedCreated_eq_sum (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 =
      ∑ j : Fin (T + 1), ∑ τ ∈ H.support, ∑ p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ),
        ((-1 : ℝ)^j.val * (-2 * H τ *
          termCoeff (FramedShape.stem j.val τ).toShape d m (none, some p.1, p.2.1) p.2.2)) •
            framedWrap v (singleCreatedFramed (FramedShape.stem j.val τ) p) 0 := by
  simp only [familyWrap, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_subtype H.support (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  exact (Finset.sum_subtype (singleCreatedActiveTerms (FramedShape.stem j.val τ.val))
    (fun _ => Iff.rfl) (fun p =>
      ((-1 : ℝ)^j.val * (-2 * H τ.val *
        termCoeff (FramedShape.stem j.val τ.val).toShape d m (none, some p.1, p.2.1) p.2.2)) •
          framedWrap v (singleCreatedFramed (FramedShape.stem j.val τ.val) p) 0)).symm

/-- Exact matching to the signed field in the collapsed principal kernel. -/
theorem familyWrap_signedCreated_eq_actual (H : FramedCombination) (T : ℕ)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 =
      evalPolyMatrix (fun rc => v rc.1 rc.2)
        (jointCreatedOperator (-finiteSignedActualStemPolynomial H T)) := by
  rw [familyWrap_signedCreated_eq_sum,
    ← sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [principalCreatedSource_eq_activeFamily H hrow hcol]
  simp only [Finset.smul_sum, smul_smul]

end EllipsoidFitting.Graph.PatternExpansion

end

/-! ## `long_single_created_family_budget` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.PatternExpansion
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport GeometricWord
  GeometricWord.BranchWeighted
variable {d m : ℕ}

noncomputable def createdMassConstant : ℝ := 128 * (4 : ℝ)^4 * (720 : ℝ)^2

noncomputable def signedCreatedFactor (H : FramedCombination) (T : ℕ)
    (p : SignedCreatedIndex H T) : ℝ :=
  (12 : ℝ) ^ p.2.1.val.toShape.vertexCount

theorem signedCreatedCoefficient_abs (H : FramedCombination) (T d m : ℕ)
    (p : SignedCreatedIndex H T) :
    |signedCreatedCoefficient H T d m p| =
      |H p.2.1.val| * |2 * termCoeff (FramedShape.stem p.1.val p.2.1.val).toShape d m
        (none, some p.2.2.val.1, p.2.2.val.2.1) p.2.2.val.2.2| := by
  simp only [signedCreatedCoefficient, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  norm_num
  ring

/-- One original source and any literal stem have a uniform family mass bound. -/
theorem activeCreated_stem_mass_le (τ : FramedShape) (hτ : ProperHorizontalShape τ)
    (Dv T j : ℕ) (hsize : τ.toShape.vertexCount ≤ Dv) (hj : j ≤ T) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p ∈ singleCreatedActiveTerms (FramedShape.stem j τ),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape *
          (12 : ℝ)^τ.toShape.vertexCount)) ≤
      createdMassConstant * 16^Dv * (Dv + T + 3 : ℝ)^2 * (d : ℝ)^(-(1/2 : ℝ)) := by
  have hrow := InitialWrapHermite.degreeFourRows_of_horizontalShape hτ
  have hadm := FramedShape.admissible_stem j hτ.admissible
  have hbal : twiceExponent (FramedShape.stem j τ).toShape = 0 := by
    rw [FramedShape.twiceExponent_stem, hτ.twiceExponent]
  have hI := FramedShape.stem_boundedIndex j hτ.boundedIndex
  have hmass := singleCreated_totalFramedMass_le (FramedShape.stem j τ) hadm hbal (I := 2) (fun u w => hI u.val w.val) hd hm hγ0 hγ1
  rw [FramedShape.hermiteFactorialWeight_stem] at hmass
  have hb : τ.interior + 1 = 2 * τ.squares := VerticalRootPairGramWick.properHorizontalShape_balanced hτ
  have hs3 : 3 * τ.squares ≤ τ.toShape.vertexCount := by
    change 3 * τ.squares ≤ τ.squares + (τ.interior + 2)
    omega
  have hh : (hermiteFactorialWeight τ.toShape : ℝ) ≤ (4 : ℝ)^τ.squares := by
    exact_mod_cast FramedShape.hermiteFactorialWeight_le hrow hτ.boundedIndex
  have hherm : (12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape) ≤
      16^Dv := by
    calc
      _ ≤ (12 : ℝ)^τ.toShape.vertexCount * 2^τ.squares :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_pow_of_le_four_pow hh) (by positivity)
      _ ≤ 16^τ.toShape.vertexCount := twelve_pow_mul_two_pow_le_sixteen_pow hs3
      _ ≤ 16^Dv := pow_le_pow_right₀ (by norm_num) hsize
  have hpow : γ ^ (((((FramedShape.stem j τ).toShape.squares : ℕ) : ℝ) - 1) / 2) ≤ 1 := by
    apply Real.rpow_le_one hγ0.le hγ1
    have hs : 1 ≤ (FramedShape.stem j τ).toShape.squares := by
      change 1 ≤ (FramedShape.stem j τ).squares
      rw [FramedShape.stem_squares]
      omega
    have hs' : (1 : ℝ) ≤ (FramedShape.stem j τ).toShape.squares := by exact_mod_cast hs
    linarith
  have hcnat : (FramedShape.stem j τ).toShape.circles + 1 ≤ 2 * (Dv + T + 3) := by
    change (FramedShape.stem j τ).interior + 2 + 1 ≤ _
    rw [FramedShape.stem_interior]
    change τ.squares + (τ.interior + 2) ≤ Dv at hsize
    omega
  have hc1 : ((FramedShape.stem j τ).toShape.circles : ℝ) + 1 ≤ 2 * (Dv + T + 3 : ℝ) := by
    exact_mod_cast hcnat
  have hc : ((FramedShape.stem j τ).toShape.circles : ℝ) ≤ 2 * (Dv + T + 3 : ℝ) := by linarith
  calc
    _ = (∑ p ∈ singleCreatedActiveTerms (FramedShape.stem j τ),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape) *
          (12 : ℝ)^τ.toShape.vertexCount := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ (∑ p ∈ singleCreatedTerms (FramedShape.stem j τ),
      |2 * termCoeff (FramedShape.stem j τ).toShape d m (none, some p.1, p.2.1) p.2.2| *
        shapeWeight d γ (singleCreatedFramed (FramedShape.stem j τ) p).toShape) *
          (12 : ℝ)^τ.toShape.vertexCount := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => mul_nonneg (abs_nonneg _) (shapeWeight_nonneg d hγ0.le _))
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ (12 : ℝ)^τ.toShape.vertexCount)
      apply he.trans
      calc
        _ = 32 * ((FramedShape.stem j τ).toShape.circles : ℝ) *
            ((FramedShape.stem j τ).toShape.circles + 1) * ((4 : ℝ)^4 * (720 : ℝ)^2) *
            ((12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape)) *
            γ ^ (((((FramedShape.stem j τ).toShape.squares : ℕ) : ℝ) - 1) / 2) *
              (d : ℝ)^(-(1/2 : ℝ)) := by norm_num; ring
        _ ≤ 32 * (2 * (Dv + T + 3 : ℝ)) * (2 * (Dv + T + 3 : ℝ)) *
            ((4 : ℝ)^4 * (720 : ℝ)^2) * 16^Dv * 1 * (d : ℝ)^(-(1/2 : ℝ)) := by
          gcongr
        _ = _ := by unfold createdMassConstant; ring

/-- The complete signed family is controlled by the original coefficient budget and one cubic
source-size factor. The bound is uniform over the number and signs of the source shapes. -/
theorem signedCreated_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (_hA : 0 ≤ A) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : SignedCreatedIndex H T,
      |signedCreatedCoefficient H T d m p| *
        (shapeWeight d γ (signedCreatedFrame H T p).toShape * signedCreatedFactor H T p)) ≤
      (A * 16^Dv * (Dv + T + 3 : ℝ)^3) *
        (createdMassConstant * (d : ℝ)^(-(1/2 : ℝ))) := by
  let W : ℝ := Dv + T + 3
  let B : ℝ := createdMassConstant * 16^Dv * W^2 * (d : ℝ)^(-(1/2 : ℝ))
  have hB : 0 ≤ B := by unfold B createdMassConstant; positivity
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hjW : ((T + 1 : ℕ) : ℝ) ≤ W := by dsimp [W]; push_cast; linarith [Nat.cast_nonneg Dv (α := ℝ)]
  have hper (j : Fin (T + 1)) (τ : {τ // τ ∈ H.support}) :
      (∑ p : {p : SingleCreatedIndex (FramedShape.stem j.val τ.val) //
          p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ.val)},
        |2 * termCoeff (FramedShape.stem j.val τ.val).toShape d m
          (none, some p.val.1, p.val.2.1) p.val.2.2| *
          (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j.val τ.val) p.val).toShape *
            (12 : ℝ)^τ.val.toShape.vertexCount)) ≤ B := by
    have hh := activeCreated_stem_mass_le τ.val (horizontalSpace_support hH.1 _ τ.property)
      Dv T j.val (hH.2.1 _ τ.property) (by omega) hd hm hγ0 hγ1
    rw [Finset.sum_subtype (singleCreatedActiveTerms (FramedShape.stem j.val τ.val))
      (fun _ => Iff.rfl)] at hh
    exact hh
  simp only [Fintype.sum_sigma, signedCreatedCoefficient_abs, signedCreatedFrame, signedCreatedFactor]
  calc
    _ = ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| *
      (∑ p : {p : SingleCreatedIndex (FramedShape.stem j.val τ.val) //
          p ∈ singleCreatedActiveTerms (FramedShape.stem j.val τ.val)},
        |2 * termCoeff (FramedShape.stem j.val τ.val).toShape d m
          (none, some p.val.1, p.val.2.1) p.val.2.2| *
          (shapeWeight d γ (singleCreatedFramed (FramedShape.stem j.val τ.val) p.val).toShape *
            (12 : ℝ)^τ.val.toShape.vertexCount)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| * B := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left (hper j τ) (abs_nonneg _)
    _ = ((T + 1 : ℕ) : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * B) := by
      rw [← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ W * (A * B) := by
      apply mul_le_mul hjW (mul_le_mul_of_nonneg_right hL hB)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB)
        (by dsimp [W]; positivity)
    _ = _ := by dsimp [B, W]; ring

end EllipsoidFitting.Graph.PatternExpansion

end

/-! ## `long_single_created_family_free` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.PatternExpansion
open BipartiteShape GeometricWord

/-- The hypothesis used by the free-family Jacobi estimate. -/
def CreatedFree (σ : BipartiteShape) : Prop :=
  ∀ t, σ.index t σ.left = 1 → σ.index t σ.right = 1 →
    ∃ u, u ≠ t ∧ (σ.index u σ.left ≠ 0 ∨ σ.index u σ.right ≠ 0)

private structure CreatedEmbedding (A B : BipartiteShape) where
  square : Fin A.squares → Fin B.squares
  circle : Fin A.circles → Fin B.circles
  index : ∀ u w, B.index (square u) (circle w) = A.index u w
  left : circle A.left = B.left
  right : circle A.right = B.right
  square_range : ∀ u c, B.index u c ≠ 0 → ∃ u', square u' = u

private def CreatedEmbedding.ofIso {A B : BipartiteShape} (e : Iso A B) : CreatedEmbedding A B where
  square := e.square
  circle := e.circle
  index := e.edge
  left := e.left
  right := e.right
  square_range u _ _ := ⟨e.square.symm u, e.square.apply_symm_apply u⟩

private noncomputable def CreatedEmbedding.prune (ρ : BipartiteShape) :
    CreatedEmbedding ρ.prune ρ where
  square := ρ.keptSquares.orderEmbOfFin rfl
  circle := ρ.keptCircles.orderEmbOfFin rfl
  index _ _ := rfl
  left := orderEmbOfFin_keptCircles_prune_left ρ
  right := orderEmbOfFin_keptCircles_prune_right ρ
  square_range _u c hc := (Finset.range_orderEmbOfFin ρ.keptSquares rfl).ge
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc⟩)

private theorem CreatedEmbedding.free {A B : BipartiteShape} (e : CreatedEmbedding A B)
    (h : CreatedFree B) : CreatedFree A := by
  intro t hL hR
  have hL' : B.index (e.square t) B.left = 1 := by rw [← e.left, e.index]; exact hL
  have hR' : B.index (e.square t) B.right = 1 := by rw [← e.right, e.index]; exact hR
  obtain ⟨u, hut, hu | hu⟩ := h (e.square t) hL' hR'
  · obtain ⟨u', rfl⟩ := e.square_range u B.left hu
    refine ⟨u', fun h => hut (by rw [h]), Or.inl ?_⟩
    rw [← e.left, e.index] at hu
    exact hu
  · obtain ⟨u', rfl⟩ := e.square_range u B.right hu
    refine ⟨u', fun h => hut (by rw [h]), Or.inr ?_⟩
    rw [← e.right, e.index] at hu
    exact hu

private theorem regular_column_eq (τ : FramedShape) (hcol : τ.RegularColumns)
    (c : Fin τ.toShape.circles) :
    (∑ u : Fin τ.toShape.squares, τ.toShape.index u c) =
      if c = τ.toShape.left ∨ c = τ.toShape.right then 1 else 2 := by
  have hc := hcol c.val
  have hsum : τ.column c.val = ∑ u : Fin τ.toShape.squares, τ.toShape.index u c := by
    unfold FramedShape.column
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact ite_eq_left (show u.val < τ.squares ∧ c.val < τ.interior + 2 from ⟨u.isLt, c.isLt⟩)
  rw [hsum] at hc
  have hcsize : c.val < τ.interior + 2 := c.isLt
  have hbd : c.val < 2 ↔ c = τ.toShape.left ∨ c = τ.toShape.right := by
    change c.val < 2 ↔ c = ⟨0, _⟩ ∨ c = ⟨1, _⟩
    simp only [Fin.ext_iff]
    omega
  by_cases hl : c.val < 2
  · rw [ite_eq_left hl] at hc
    rw [ite_eq_left (hbd.mp hl)]
    exact hc
  · rw [ite_eq_right hl, ite_eq_left hcsize] at hc
    rw [ite_eq_right (fun h => hl (hbd.mpr h))]
    exact hc

private theorem boundary_of_column_root (τ : FramedShape) (hcol : τ.RegularColumns)
    (t : Fin τ.toShape.squares) (c : Fin τ.toShape.circles)
    (ht : τ.toShape.index t c = 1)
    (hu : ∀ u, u ≠ t → τ.toShape.index u c = 0) :
    c = τ.toShape.left ∨ c = τ.toShape.right := by
  have he : (∑ u : Fin τ.toShape.squares, τ.toShape.index u c) = 1 := by
    rw [Finset.sum_eq_single t (fun u _ hut => hu u hut) (fun h => (h (Finset.mem_univ _)).elim), ht]
  rw [regular_column_eq τ hcol c] at he
  split_ifs at he with hc
  · exact hc
  · omega

private theorem termRaw_nsn_old (τ : FramedShape) (x : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (u : Fin τ.toShape.squares) (w : Fin τ.toShape.circles) :
    (termRaw τ.toShape (none, some x, none) b).index u.succ w.succ = τ.toShape.index u w := by
  erw [termRaw_index_of_ne _ _ _ _ _ (Fin.succ_ne_zero u)]

private theorem termRaw_nsn_right_old (τ : FramedShape) (x : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (u : Fin τ.toShape.squares) :
    (termRaw τ.toShape (none, some x, none) b).index u.succ
      (termRaw τ.toShape (none, some x, none) b).right = 0 := by
  erw [termRaw_index_of_ne _ _ _ _ _ (Fin.succ_ne_zero u)]
  rfl

private theorem termRaw_nss_old (τ : FramedShape) (x y : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (u : Fin τ.toShape.squares) (w : Fin τ.toShape.circles) :
    (termRaw τ.toShape (none, some x, some y) b).index u.succ w = τ.toShape.index u w := by
  erw [termRaw_index_of_ne _ _ _ _ _ (Fin.succ_ne_zero u)]

/-- Before pruning, a retained created graph has no isolated boundary root. -/
theorem singleCreated_raw_free (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hcol : τ.RegularColumns) (p : SingleCreatedIndex τ)
    (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2)
    (hnd : (decorated τ.toShape (none, some p.1, p.2.1)).shape.left ≠
      (decorated τ.toShape (none, some p.1, p.2.1)).shape.right) :
    CreatedFree (termRaw τ.toShape (none, some p.1, p.2.1) p.2.2) := by
  rcases p with ⟨x, _ | y, b⟩
  · intro t hL hR
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
    · obtain ⟨u, hu⟩ := hσ.circle_active x
      refine ⟨u.succ, Fin.succ_ne_zero u, Or.inl ?_⟩
      exact fun h => hu ((termRaw_nsn_old τ x b u x).symm.trans h)
    · have hz := termRaw_nsn_right_old τ x b t
      exact (Nat.zero_ne_one (hz.symm.trans hR)).elim
  · intro t hL hR
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
    · obtain ⟨u, hu⟩ := hσ.circle_active x
      refine ⟨u.succ, Fin.succ_ne_zero u, Or.inl ?_⟩
      exact fun h => hu ((termRaw_nss_old τ x y b u x).symm.trans h)
    · by_contra hn
      push Not at hn
      have htx : τ.toShape.index t x = 1 := (termRaw_nss_old τ x y b t x).symm.trans hL
      have hty : τ.toShape.index t y = 1 := (termRaw_nss_old τ x y b t y).symm.trans hR
      have hx := boundary_of_column_root τ hcol t x htx (fun u hut =>
        (termRaw_nss_old τ x y b u x).symm.trans (hn u.succ (fun h => hut (Fin.succ_inj.mp h))).1)
      have hy := boundary_of_column_root τ hcol t y hty (fun u hut =>
        (termRaw_nss_old τ x y b u y).symm.trans (hn u.succ (fun h => hut (Fin.succ_inj.mp h))).2)
      have hzx : termRow τ.toShape (none, some x, some y) b x = 0 := by
        exact (termRaw_index_of_eq τ.toShape (none, some x, some y) b rfl x).symm.trans
          (hn (0 : Fin (τ.squares + 1)) (Fin.succ_ne_zero t).symm).1
      have hzy : termRow τ.toShape (none, some x, some y) b y = 0 := by
        exact (termRaw_index_of_eq τ.toShape (none, some x, some y) b rfl y).symm.trans
          (hn (0 : Fin (τ.squares + 1)) (Fin.succ_ne_zero t).symm).2
      have hxyn : x ≠ y := hnd
      have hpair : (x = τ.toShape.left ∧ y = τ.toShape.right) ∨
          (x = τ.toShape.right ∧ y = τ.toShape.left) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxyn rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxyn rfl).elim
      have hrow : ∀ w, termRow τ.toShape (none, some x, some y) b w = 0 := by
        intro w
        by_cases hwx : w = x
        · simpa [hwx] using hzx
        by_cases hwy : w = y
        · simpa [hwy] using hzy
        have hne : ∀ i : Fin 4, (decorated τ.toShape (none, some x, some y)).dec i ≠ w := by
          intro i
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            fin_cases i <;> first | exact fun h => hwx h.symm | exact fun h => hwy h.symm
        exact linIndex_of_forall_ne 4 _ _ b w hne
      exact singleCreated_not_leading τ hσ (x, some y, b) hp hv
        (Or.inr (Or.inl ⟨rfl, Option.some_ne_none _, Option.some_ne_none _,
          (removedSquares_eq_one_iff τ.toShape hσ _ b).mpr hrow⟩))

/-- Pruning isolated vertices preserves the absence of a boundary root. -/
theorem singleCreated_shape_free (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hcol : τ.RegularColumns) (p : SingleCreatedIndex τ)
    (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2)
    (hnd : (decorated τ.toShape (none, some p.1, p.2.1)).shape.left ≠
      (decorated τ.toShape (none, some p.1, p.2.1)).shape.right) :
    CreatedFree (termShape τ.toShape (none, some p.1, p.2.1) p.2.2) :=
  (CreatedEmbedding.prune _).free (singleCreated_raw_free τ hσ hcol p hp hv hnd)

/-- Canonical boundary renumbering also preserves the free-family condition. -/
theorem singleCreated_framed_free_of_valid (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hcol : τ.RegularColumns) (p : SingleCreatedIndex τ)
    (hp : p ∈ singleCreatedTerms τ)
    (hv : TermValid τ.toShape (none, some p.1, p.2.1) p.2.2)
    (hnd : (decorated τ.toShape (none, some p.1, p.2.1)).shape.left ≠
      (decorated τ.toShape (none, some p.1, p.2.1)).shape.right) :
    CreatedFree (singleCreatedFramed τ p).toShape :=
  (CreatedEmbedding.ofIso
    ((termShape τ.toShape (none, some p.1, p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right τ.toShape (none, some p.1, p.2.1) p.2.2 hnd))).free
        (singleCreated_shape_free τ hσ hcol p hp hv hnd)

/-- Every nonzero member of the exact created family satisfies the free-family hypothesis. -/
theorem singleCreated_framed_free (τ : FramedShape) (hσ : GeometricWord.Admissible τ.toShape)
    (hcol : τ.RegularColumns) (p : SingleCreatedIndex τ)
    (hp : p ∈ singleCreatedTerms τ) {d m : ℕ}
    (hc : termCoeff τ.toShape d m (none, some p.1, p.2.1) p.2.2 ≠ 0) :
    CreatedFree (singleCreatedFramed τ p).toShape := by
  obtain ⟨hv, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero
    τ.toShape (none, some p.1, p.2.1) p.2.2 hc
  exact singleCreated_framed_free_of_valid τ hσ hcol p hp hv hnd

/-- The whole exact signed family lies in the free-family branch of the Jacobi theorem. -/
theorem signedCreatedFrame_free (H : ProperRecursion.FramedCombination) (T : ℕ)
    (hadm : ∀ τ ∈ H.support, ∀ j, GeometricWord.Admissible (FramedShape.stem j τ).toShape)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns) (p : SignedCreatedIndex H T) :
    CreatedFree (signedCreatedFrame H T p).toShape := by
  have hp := Finset.mem_filter.mp p.2.2.property
  exact singleCreated_framed_free_of_valid _ (hadm _ p.2.1.property p.1.val)
    (FramedShape.stem_regularColumns p.1.val (hcol _ p.2.1.property)) p.2.2.val
      hp.1 hp.2.1 hp.2.2

end EllipsoidFitting.Graph.PatternExpansion

end

/-! ## `long_single_created_metadata` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.PatternExpansion
open GeometricWord HorizontalSpaceSupport ProperRecursion

/-- Uniform structural data for every retained created graph of every literal source stem. -/
theorem singleCreatedFramed_metadata {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) (p : SingleCreatedIndex (FramedShape.stem j τ))
    (hp : p ∈ singleCreatedActiveTerms (FramedShape.stem j τ)) :
    GeometricWord.Admissible (singleCreatedFramed (FramedShape.stem j τ) p).toShape ∧
    (∀ x, activeDegree (singleCreatedFramed (FramedShape.stem j τ) p).toShape x ≤ 8) ∧
    (∀ s c, (singleCreatedFramed (FramedShape.stem j τ) p).toShape.index s c ≤ 6) ∧
    (singleCreatedFramed (FramedShape.stem j τ) p).toShape.squares +
      (singleCreatedFramed (FramedShape.stem j τ) p).toShape.circles ≤
      τ.toShape.vertexCount+3*j+3 := by
  obtain ⟨_,hv,hnd⟩ := Finset.mem_filter.mp hp
  let σ := (FramedShape.stem j τ).toShape
  let π : Pattern σ := (none,some p.1,p.2.1)
  let e := (termShape σ π p.2.2).toFramedIso (termShape_left_ne_right σ π p.2.2 hnd)
  obtain ⟨hr,hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hrj,hcj⟩ := boundaryParity_stem τ hr hc j
  have hrow := FramedShape.stem_degreeFourRows j
    (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
  have hcol := FramedShape.stem_regularColumns j
    (InitialRootedWick.horizontal_source_regularColumns hτ)
  have hdeg : ∀ x, activeDegree σ x ≤ 4 := by
    rintro (s|c)
    · exact FramedShape.row_activeDegree_le hrow s
    · exact (FramedShape.column_activeDegree_le hcol c).trans (by omega)
  have hidx : ∀ s c, σ.index s c ≤ 2 :=
    fun s c => FramedShape.stem_boundedIndex j hτ.boundedIndex s.val c.val
  refine ⟨e.symm.admissible (admissible_termShape_of_boundaryParity σ hrj hcj π p.2.2 hv hnd),
    e.symm.activeDegree_le (termShape_activeDegree_le σ hdeg π p.2.2),
    e.symm.index_le (termShape_index_le σ hidx π p.2.2),?_⟩
  have hs : (singleCreatedFramed (FramedShape.stem j τ) p).toShape.squares =
      (termShape σ π p.2.2).squares := by simpa only [Fintype.card_fin,singleCreatedFramed,σ,π] using Fintype.card_congr e.square
  have hc' : (singleCreatedFramed (FramedShape.stem j τ) p).toShape.circles =
      (termShape σ π p.2.2).circles := by simpa only [Fintype.card_fin,singleCreatedFramed,σ,π] using Fintype.card_congr e.circle
  rw [hs,hc']
  apply (termShape_size_le σ π p.2.2).trans_eq
  dsimp [σ,BipartiteShape.vertexCount,FramedShape.toShape]
  rw [FramedShape.stem_squares,FramedShape.stem_interior]
  omega

/-- All members of the finite signed family meet the graph-word hypotheses with fixed degrees. -/
theorem signedCreatedFrame_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T Dv : ℕ)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    (p : SignedCreatedIndex H T) :
    GeometricWord.Admissible (signedCreatedFrame H T p).toShape ∧
    (∀ x, activeDegree (signedCreatedFrame H T p).toShape x ≤ 8) ∧
    (∀ s c, (signedCreatedFrame H T p).toShape.index s c ≤ 6) ∧
    (signedCreatedFrame H T p).toShape.squares+(signedCreatedFrame H T p).toShape.circles ≤
      Dv+3*T+3 := by
  obtain ⟨ha,hd,hi,hs⟩ := singleCreatedFramed_metadata
    (hH p.2.1.val p.2.1.property) p.1.val p.2.2.val p.2.2.property
  refine ⟨ha,hd,hi,hs.trans ?_⟩
  have hτ := hsize p.2.1.val p.2.1.property
  have hj := p.1.isLt
  omega

/-- Admissibility remains uniform through every further Jacobi lift and every stem depth. -/
theorem signedCreatedFrame_all_pattern_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ)
    (p : SignedCreatedIndex H T) (k : ℕ)
    (π : Pattern (FramedShape.stem k (signedCreatedFrame H T p)).toShape)
    (b : Fin 4→ Bool) (hv : TermValid _ π b)
    (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem k (signedCreatedFrame H T p)).toShape π b) := by
  obtain ⟨_,hvp,hndp⟩ := Finset.mem_filter.mp p.2.2.property
  obtain ⟨hr,hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity (hH p.2.1.val p.2.1.property)
  obtain ⟨hrj,hcj⟩ := boundaryParity_stem p.2.1.val hr hc p.1.val
  exact singleCreatedFramed_all_pattern_admissible _ hrj hcj p.2.2.val hvp hndp k π b hv hnd

end EllipsoidFitting.Graph.PatternExpansion

end

/-! ## `long_single_created_weight` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PatternExpansion
open GeometricWord GeometricWord.BranchWeighted HorizontalSpaceSupport ProperRecursion

noncomputable def singleCreatedTraversal {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) (p : SingleCreatedIndex (FramedShape.stem j τ))
    (hp : p∈singleCreatedActiveTerms (FramedShape.stem j τ)) :
    Traversal (singleCreatedFramed (FramedShape.stem j τ) p).toShape :=
  (termTraversal _ (stemTraversal τ hτ.traversal j) (none,some p.1,p.2.1) p.2.2).ofIso
    ((termShape _ (none,some p.1,p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right _ _ _ (Finset.mem_filter.mp hp).2.2)).symm

noncomputable def singleCreatedWeights {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) (p : SingleCreatedIndex (FramedShape.stem j τ))
    (hp : p∈singleCreatedActiveTerms (FramedShape.stem j τ)) :
    BranchWeights (singleCreatedTraversal hτ j p hp) :=
  (termWeights
    (FramedShape.stem_degreeFourRows j (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ))
    (FramedShape.stem_regularColumns j (InitialRootedWick.horizontal_source_regularColumns hτ))
    (stemTraversal τ hτ.traversal j) (none,some p.1,p.2.1) p.2.2).ofIso
    ((termShape _ (none,some p.1,p.2.1) p.2.2).toFramedIso
      (termShape_left_ne_right _ _ _ (Finset.mem_filter.mp hp).2.2)).symm

theorem singleCreatedTraversal_roots_card_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) (p : SingleCreatedIndex (FramedShape.stem j τ))
    (hp : p∈singleCreatedActiveTerms (FramedShape.stem j τ)) :
    (singleCreatedTraversal hτ j p hp).roots.card≤9 := by
  apply (Traversal.ofIso_roots_card_le _ _).trans
  apply (termTraversal_roots_card_le _ _ _ _).trans
  have h := stemTraversal_roots_card_le τ hτ.traversal j
  rw [hτ.traversal_roots_card] at h
  omega

theorem singleCreatedWeights_factor_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) (p : SingleCreatedIndex (FramedShape.stem j τ))
    (hp : p∈singleCreatedActiveTerms (FramedShape.stem j τ)) :
    (singleCreatedWeights hτ j p hp).factor≤
      (12^7*Nat.factorial 8^5)*12^τ.toShape.vertexCount := by
  apply (BranchWeights.factor_ofIso_le _ _).trans
  apply (termWeights_factor_le _ _ _ _ _).trans
  have he : (stemTraversal τ hτ.traversal j).exceptionalCount+5≤τ.toShape.vertexCount+7 := by
    have h := stemTraversal_exceptionalCount_le τ hτ.traversal j
    have hτ' := hτ.traversal_exceptionalCount_le
    omega
  calc 12^((stemTraversal τ hτ.traversal j).exceptionalCount+5)*Nat.factorial 8^5
      ≤12^(τ.toShape.vertexCount+7)*Nat.factorial 8^5 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he)
    _ = _ := by rw [pow_add]; ring

noncomputable def signedCreatedTraversal (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (T : ℕ) (p : SignedCreatedIndex H T) :
    Traversal (signedCreatedFrame H T p).toShape :=
  singleCreatedTraversal (hH p.2.1.val p.2.1.property) p.1.val p.2.2.val p.2.2.property

noncomputable def signedCreatedWeights (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (T : ℕ) (p : SignedCreatedIndex H T) :
    BranchWeights (signedCreatedTraversal H hH T p) :=
  singleCreatedWeights (hH p.2.1.val p.2.1.property) p.1.val p.2.2.val p.2.2.property

theorem signedCreatedTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (T : ℕ) (p : SignedCreatedIndex H T) :
    (signedCreatedTraversal H hH T p).roots.card≤9 :=
  singleCreatedTraversal_roots_card_le _ _ _ _

theorem signedCreatedWeights_factor_le (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (T : ℕ) (p : SignedCreatedIndex H T) :
    ((signedCreatedWeights H hH T p).factor:ℝ)≤
      ((12^7*Nat.factorial 8^5:ℕ):ℝ)*(12:ℝ)^p.2.1.val.toShape.vertexCount := by
  exact_mod_cast singleCreatedWeights_factor_le
    (hH p.2.1.val p.2.1.property) p.1.val p.2.2.val p.2.2.property

end EllipsoidFitting.Graph.PatternExpansion

end
