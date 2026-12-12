import graph.vertical.gaussian.cubic_tensor_moment
import graph.polynomial.vertical.diagonal
import graph.vertical.gaussian.linear_hilbert_moment
import graph.vertical.fresh.split_coefficient_measurable

/-!
# Column

This module collects the following parts, each in its own section:

- `column_cubic`: The cubic and linear contractions in a single-column Gram update
- `column_update`: Positive one-column update for the inverse pin
- `column_fiber`: Conditional probability for an inverse Gram column update
- `column_sample`: The one-column update on the full Gaussian sample
- `column_hilbert_tests`: Fresh Gaussian tests of a matrix-valued deleted response
-/

/-! ## `column_cubic` -/

section

/-! # The cubic and linear contractions in a single-column Gram update -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment GaussianCreationMoment CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
variable {d m : ℕ}

/-- The rank-at-most-d feature matrix for one physical column. Its retained
matrix has zero in that column. -/
def columnCross (Z : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun r j => x r*Z r j

noncomputable def centeredColumnSquare (d : ℕ) (x : Fin m → ℝ) : Fin m → ℝ := fun r => x r^2-(d:ℝ)⁻¹

def crossTensor (Z : Fin m → Fin d → ℝ) (A : Mat m) : Fin d → Fin m → Fin m → Fin m → ℝ :=
  fun j r s t => if s=t then Z r j*A r s else 0

noncomputable def crossCubic (Z : Fin m → Fin d → ℝ) (A : Mat m) (x : Fin m → ℝ) : Fin d → ℝ :=
  cubicTensorValue d (crossTensor Z A) x

noncomputable def crossLinearCoeff (Z : Fin m → Fin d → ℝ) (A : Mat m) (r : Fin m) (j : Fin d) : ℝ :=
  (2/d)*(Z r j*A r r)

theorem cross_cubic_split (Z : Fin m → Fin d → ℝ) (A : Mat m) (x : Fin m → ℝ) (j : Fin d) :
    ((columnCross Z x)ᵀ *ᵥ (A *ᵥ centeredColumnSquare d x)) j =
      crossCubic Z A x j + linearForm (fun r => crossLinearCoeff Z A r j) x := by
  simp only [columnCross,Matrix.mulVec,Matrix.transpose_apply,dotProduct,centeredColumnSquare,
    crossCubic,cubicTensorValue,crossTensor,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,linearForm,crossLinearCoeff,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have he (s : Fin m) : x r*(x s^2-(d:ℝ)⁻¹)=cubicHermiteFeature d x r s s+
      (if s=r then (2/d)*x r else 0) := by
    by_cases h : s=r
    · subst s
      simp only [cubicHermiteFeature,ite_true]
      ring
    · simp only [cubicHermiteFeature,ite_true,ite_eq_right h,ite_eq_right (Ne.symm h),zero_add,add_zero]
      ring
  rw [Finset.mul_sum]
  simp_rw [show ∀s,x r*Z r j*(A r s*(x s^2-(d:ℝ)⁻¹))=Z r j*A r s*(x r*(x s^2-(d:ℝ)⁻¹)) by intros;ring,he,mul_add,mul_ite,mul_zero]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ r)]
  ring

private theorem weighted_col_sq (Z : Fin m → Fin d → ℝ) (A : Mat m) {B R : ℝ}
    (hA : ∀r,∑s,(A r s)^2≤ B) (hZ : ∀r,∑j,(Z r j)^2≤ R) :
    (∑j,∑r,∑s,(Z r j*A r s)^2)≤(m:ℝ)*R*B := by
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (fun r _ => ?_)).trans_eq (b:=∑_r : Fin m,R*B) (by simp;ring)
  simp only [mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  exact mul_le_mul (hZ r) (hA r) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hZ r))

theorem cross_cubic_energy_moment (Z : Fin m → Fin d → ℝ) (A : Mat m) {B R : ℝ}
    (hA : ∀r,∑s,(A r s)^2≤ B) (hZ : ∀r,∑j,(Z r j)^2≤ R) (q : ℕ) :
    (∫x,(∑j,crossCubic Z A x j^2)^q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      (13824*(q:ℝ)^3/(d:ℝ)^3*((m:ℝ)*R*B))^q := by
  apply (integral_cubicTensorEnergy_pow_le d (crossTensor Z A) q).trans
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [crossTensor,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq,Finset.mem_univ,ite_true] using weighted_col_sq Z A hA hZ

private theorem linear_coeff_sq (Z : Fin m → Fin d → ℝ) (A : Mat m) {B R : ℝ}
    (hA : ∀r,∑s,(A r s)^2≤ B) (hZ : ∀r,∑j,(Z r j)^2≤ R) :
    coefficientEnergy (crossLinearCoeff Z A)≤(2/d:ℝ)^2*((m:ℝ)*R*B) := by
  simp only [coefficientEnergy,crossLinearCoeff,mul_pow,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (b:=∑j,∑r,∑s,(Z r j*A r s)^2) _ (weighted_col_sq Z A hA hZ)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro r _
  simpa only [mul_pow] using Finset.single_le_sum (f:=fun s => (Z r j*A r s)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

theorem cross_linear_energy_moment (Z : Fin m → Fin d → ℝ) (A : Mat m) {B R : ℝ}
    (hA : ∀r,∑s,(A r s)^2≤ B) (hZ : ∀r,∑j,(Z r j)^2≤ R) (q : ℕ) :
    (∫x,hilbertEnergy (crossLinearCoeff Z A) x^q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      (8*(q:ℝ)/(d:ℝ)^3*((m:ℝ)*R*B))^q := by
  apply (integral_iid_hilbertEnergy_pow_le (d:ℝ≥0)⁻¹ (crossLinearCoeff Z A) q).trans
  simp only [NNReal.coe_inv,NNReal.coe_natCast,←mul_pow]
  apply pow_le_pow_left₀ (by dsimp [coefficientEnergy];positivity)
  apply (mul_le_mul_of_nonneg_left (linear_coeff_sq Z A hA hZ) (by positivity)).trans_eq
  ring

/-- The other side of the update is a Gaussian linear test with no output
dimension factor. -/
theorem cross_weight_energy_moment (Z : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {R U : ℝ}
    (hZ : ∀r,∑j,(Z r j)^2≤ R) (hy : ∑r,y r^2≤ U) (hR : 0≤ R) (q : ℕ) :
    (∫x,(∑j,((columnCross Z x)ᵀ *ᵥ y) j^2)^q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      (2*(q:ℝ)/(d:ℝ)*(R*U))^q := by
  let C := fun r j => Z r j*y r
  have he (x : Fin m → ℝ) (j : Fin d) : ((columnCross Z x)ᵀ *ᵥ y) j=linearForm (fun r => C r j) x := by
    simp only [columnCross,Matrix.transpose_apply,Matrix.mulVec,dotProduct,linearForm,C]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hc : coefficientEnergy C≤ R*U := by
    rw [coefficientEnergy,Finset.sum_comm]
    refine le_trans (b:=∑r,R*y r^2) (Finset.sum_le_sum (fun r _ => ?_)) ?_
    · simp only [C,mul_pow,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hZ r) (sq_nonneg _)
    · rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hy hR
  simp_rw [he]
  apply (integral_iid_hilbertEnergy_pow_le (d:ℝ≥0)⁻¹ C q).trans
  simp only [NNReal.coe_inv,NNReal.coe_natCast,←mul_pow]
  apply pow_le_pow_left₀ (by dsimp [coefficientEnergy];positivity)
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
  ring

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_update` -/

section

/-! # Positive one-column update for the inverse pin -/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
variable {d m : ℕ}

private theorem sum_erase_one (i : Fin d) (f : Fin d → ℝ) :
    (∑j,if j=i then 0 else f j)=(∑j,f j)-f i := by
  have h (j : Fin d) : f j=(if j=i then f i else 0)+(if j=i then 0 else f j) := by
    by_cases hj : j=i <;> simp_all
  have h' := Finset.sum_congr rfl (fun j (_ : j∈(Finset.univ : Finset (Fin d))) => h j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h'
  linarith only [h']

/-- Restoring a physical column adds exactly its cross-feature Gram matrix. -/
theorem offdiagGram_eq_singleColumn_update (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let Z := erasePhysicalPair v i i
    let E := columnCross Z (fun r => v r i)
    offdiagGram v = offdiagGram Z + (2:ℝ) • (E * Eᵀ) := by
  dsimp only
  let Z := erasePhysicalPair v i i
  let E := columnCross Z (fun r => v r i)
  change offdiagGram v=offdiagGram Z + (2:ℝ) • (E*Eᵀ)
  ext r s
  have he (j : Fin d) : Z r j*Z s j=if j=i then 0 else v r j*v s j := by
    by_cases h : j=i <;> simp [Z,erasePhysicalPair,h]
  have h1 : Z r ⬝ᵥ Z s = v r ⬝ᵥ v s-v r i*v s i := by
    simp only [dotProduct,he,sum_erase_one]
  have h2 : (∑j,(Z r j*Z s j)^2)=(∑j,(v r j*v s j)^2)-(v r i*v s i)^2 := by
    simp only [he,ite_pow,zero_pow (by decide : 2≠0),sum_erase_one]
  have h3 : (E*Eᵀ) r s = v r i*v s i*(Z r ⬝ᵥ Z s) := by
    simp only [Matrix.mul_apply,transpose_apply,E,columnCross,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,offdiagGram_entry_inner_square,h2,h3,h1]
  ring

theorem abs_dot_euclidean {n : ℕ} (x y : Fin n → ℝ) :
    |x ⬝ᵥ y|≤ euclidean x*euclidean y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidean_nonneg _) (euclidean_nonneg _))).mp
  rw [sq_abs,mul_pow,euclidean_sq,euclidean_sq]
  simpa only [dotProduct,←sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Testing through a positive Gram update can only shrink the Euclidean norm
of the cross-feature coordinates. -/
theorem cross_inverse_contract (G B : Mat m) (E : Matrix (Fin m) (Fin d) ℝ)
    (hG : IsUnit G.det) (hB : IsUnit B.det) (hpos : B.PosSemidef)
    (hupdate : G=B+(2:ℝ) • (E*Eᵀ)) (h : Fin m → ℝ) :
    euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ h)) ≤ euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h)) := by
  let t := G⁻¹ *ᵥ h
  let w := Eᵀ *ᵥ t
  have hsolve : G *ᵥ t=h := by rw [show t=G⁻¹ *ᵥ h by rfl,mulVec_mulVec,mul_nonsing_inv _ hG,one_mulVec]
  rw [hupdate,add_mulVec,smul_mulVec,←mulVec_mulVec] at hsolve
  have hh := congrArg (fun z => Eᵀ *ᵥ (B⁻¹ *ᵥ z)) hsolve
  simp only [mulVec_add,mulVec_smul] at hh
  have hi : B⁻¹ *ᵥ (B *ᵥ t)=t := by rw [mulVec_mulVec,nonsing_inv_mul _ hB,one_mulVec]
  rw [hi] at hh
  change w+(2:ℝ) • (Eᵀ *ᵥ (B⁻¹ *ᵥ (E *ᵥ w)))=Eᵀ *ᵥ (B⁻¹ *ᵥ h) at hh
  have hdot := congrArg (fun z => w ⬝ᵥ z) hh
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_transpose_mulVec E,
    dotProduct_comm (B⁻¹ *ᵥ (E *ᵥ w))] at hdot
  have hp : 0 ≤ (E *ᵥ w) ⬝ᵥ (B⁻¹ *ᵥ (E *ᵥ w)) := by
    simpa using hpos.inv.dotProduct_mulVec_nonneg (E *ᵥ w)
  have hl : euclidean w^2 ≤ w ⬝ᵥ (Eᵀ *ᵥ (B⁻¹ *ᵥ h)) := by
    rw [euclidean_sq,dotProduct_transpose_mulVec E w (B⁻¹ *ᵥ h)]
    nlinarith only [hdot,hp]
  have hu := hl.trans ((le_abs_self _).trans (abs_dot_euclidean w _))
  change euclidean w≤_
  by_cases hw : euclidean w=0
  · rw [hw];exact euclidean_nonneg _
  · rw [sq] at hu
    exact le_of_mul_le_mul_left hu (lt_of_le_of_ne (euclidean_nonneg _) (Ne.symm hw))

/-- The part of a centered column pin contributed by changing the inverse
Gram is bounded by two tests against the erased environment. -/
theorem cross_inverse_pin_le (G B : Mat m) (E : Matrix (Fin m) (Fin d) ℝ)
    (hG : IsUnit G.det) (hB : IsUnit B.det) (hpos : B.PosSemidef) (hsym : G.IsSymm)
    (hupdate : G=B+(2:ℝ) • (E*Eᵀ)) (h y : Fin m → ℝ) :
    |h ⬝ᵥ (G⁻¹ *ᵥ (B *ᵥ y)-y)| ≤
      2*euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h))*euclidean (Eᵀ *ᵥ y) := by
  have hGy : G⁻¹ *ᵥ (G *ᵥ y)=y := by rw [mulVec_mulVec,nonsing_inv_mul _ hG,one_mulVec]
  nth_rw 2 [←hGy]
  have hBy : B *ᵥ y - G *ᵥ y = -(2:ℝ) • (E *ᵥ (Eᵀ *ᵥ y)) := by
    rw [hupdate,add_mulVec,smul_mulVec,←mulVec_mulVec]
    module
  rw [←mulVec_sub,hBy,mulVec_smul,dotProduct_smul,smul_eq_mul,abs_mul]
  have hs : (G⁻¹)ᵀ=G⁻¹ := by rw [transpose_nonsing_inv,hsym.eq]
  have hswap (z : Fin m → ℝ) : h ⬝ᵥ (G⁻¹ *ᵥ z)=z ⬝ᵥ (G⁻¹ *ᵥ h) := by
    simpa only [hs] using Matrix.dotProduct_transpose_mulVec G⁻¹ h z
  rw [hswap,dotProduct_comm,←dotProduct_transpose_mulVec,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hb := abs_dot_euclidean (Eᵀ *ᵥ y) (Eᵀ *ᵥ (G⁻¹ *ᵥ h))
  have hc := cross_inverse_contract G B E hG hB hpos hupdate h
  nlinarith only [hb,mul_le_mul_of_nonneg_left hc (euclidean_nonneg (Eᵀ *ᵥ y))]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_fiber` -/

section

/-! # Conditional probability for an inverse Gram column update -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GaussianLinearHilbertMoment GaussianCreationMoment
variable {d m : ℕ}

private theorem vector_moment_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Fin d → ℝ) (q : ℕ) {B R : ℝ} (hR : 0< R)
    (hi : Integrable (fun x => (∑i,f x i^2)^q) μ)
    (hb : (∫x,(∑i,f x i^2)^q ∂μ) ≤ B) :
    μ {x | R < euclidean (f x)} ≤ ENNReal.ofReal (B/R^(2*q)) := by
  refine ((hi.div_const (R^(2*q))).measure_le_integral (s := {x | R < euclidean (f x)})
    (.of_forall fun _ => by positivity) (fun x (hx : R < euclidean (f x)) => ?_)).trans ?_
  · apply (one_le_div (pow_pos hR _)).mpr
    change R^(2*q)≤ (∑i,f x i^2)^q
    simpa only [pow_mul,euclidean_sq,dotProduct,←sq] using pow_le_pow_left₀ hR.le (le_of_lt hx) (2*q)
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hb (by positivity))

private theorem weight_linear_eq (Z : Fin m → Fin d → ℝ) (y x : Fin m → ℝ) (j : Fin d) :
    ((columnCross Z x)ᵀ *ᵥ y) j = linearForm (fun r => Z r j*y r) x := by
  simp only [columnCross,Matrix.transpose_apply,Matrix.mulVec,dotProduct,linearForm]
  apply Finset.sum_congr rfl
  intros
  ring

/-- Simultaneous tests of the cubic inverse weight and the linear erased source
on one fresh Gaussian column. The exponents allow a union over all columns. -/
theorem cross_fiber_tail (Z : Fin m → Fin d → ℝ) (A : Mat m) (y : Fin m → ℝ)
    {B R U s t : ℝ} (hA : ∀r,∑j,(A r j)^2≤ B) (hZ : ∀r,∑j,(Z r j)^2≤ R)
    (hy : ∑r,y r^2≤ U) (hR : 0≤ R) (hs : 0< s) (ht : 0< t) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹ {x |
      2*s < euclidean ((columnCross Z x)ᵀ *ᵥ (A *ᵥ centeredColumnSquare d x)) ∨
      t < euclidean ((columnCross Z x)ᵀ *ᵥ y)} ≤ ENNReal.ofReal
      ((13824*8^3/(d:ℝ)^3*((m:ℝ)*R*B))^8/s^16+
       (8*8/(d:ℝ)^3*((m:ℝ)*R*B))^8/s^16+(2*12/(d:ℝ)*(R*U))^12/t^24) := by
  let C := crossCubic Z A
  let L := fun x j => linearForm (fun r => crossLinearCoeff Z A r j) x
  let W := fun x => (columnCross Z x)ᵀ *ᵥ y
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hsub : {x | 2*s < euclidean ((columnCross Z x)ᵀ *ᵥ (A *ᵥ centeredColumnSquare d x)) ∨
      t < euclidean (W x)} ⊆ ({x | s< euclidean (C x)} ∪ {x | s< euclidean (L x)}) ∪ {x | t< euclidean (W x)} := by
    intro x hx
    rcases hx with hx | hx
    · left
      by_contra! hn
      have he : (columnCross Z x)ᵀ *ᵥ (A *ᵥ centeredColumnSquare d x)=C x+L x := funext (cross_cubic_split Z A x)
      rw [he] at hx
      have ht' : euclidean (C x+L x)≤ euclidean (C x)+euclidean (L x) :=
        norm_add_le (WithLp.toLp 2 (C x)) (WithLp.toLp 2 (L x))
      have hn' : euclidean (C x) ≤ s ∧ euclidean (L x) ≤ s := by simpa using hn
      linarith only [hx,ht',hn'.1,hn'.2]
    · exact Or.inr hx
  have hC := vector_moment_tail (μ:=μ) C 8 hs (integrable_cubicTensorEnergy_pow d (crossTensor Z A) 8)
    (cross_cubic_energy_moment Z A hA hZ 8)
  have hL := vector_moment_tail (μ:=μ) L 8 hs
    (integrable_hilbertEnergy_pow (d:ℝ≥0)⁻¹ (crossLinearCoeff Z A) 8)
    (cross_linear_energy_moment Z A hA hZ 8)
  have hi : Integrable (fun x => (∑j,W x j^2)^12) μ := by
    simpa only [W,weight_linear_eq,hilbertEnergy] using
      integrable_hilbertEnergy_pow (d:ℝ≥0)⁻¹ (fun r j => Z r j*y r) 12
  have hW := vector_moment_tail (μ:=μ) W 12 ht hi (cross_weight_energy_moment Z y hZ hy hR 12)
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  apply (add_le_add ((measure_union_le _ _).trans (add_le_add hC hL)) hW).trans_eq
  simp only [Nat.cast_ofNat,Nat.reduceMul]
  symm
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_sample` -/

section

/-! # The one-column update on the full Gaussian sample -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GaussianLinearHilbertMoment
variable {d m : ℕ}

noncomputable def erasedCross (v : Fin m → Fin d → ℝ) (i : Fin d) :=
  columnCross (erasePhysicalPair v i i) (fun r => v r i)

def rowEnergiesWithin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (R : ℝ) :=
  ∀r,∑j,A r j^2≤ R

private theorem within_measurable {Ω : Type*} [MeasurableSpace Ω] {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℝ} (hA : Measurable A) (R : ℝ) :
    MeasurableSet {v | rowEnergiesWithin (A v) R} := by
  have h (r : Fin a) : MeasurableSet {v | ∑j,A v r j^2≤ R} := by
    apply measurableSet_le _ measurable_const
    fun_prop (disch := assumption)
  change MeasurableSet {v | ∀r,∑j,A v r j^2≤ R}
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter h

private theorem testNorm_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : Measurable f) : Measurable (fun v => euclidean (f v)) := by
  have h (x : Fin n → ℝ) : euclidean x=Real.sqrt (∑i,x i^2) := by
    rw [show (∑i,x i^2)=euclidean x^2 by rw [euclidean_sq];simp [dotProduct,sq],Real.sqrt_sq (euclidean_nonneg _)]
  simp only [h]
  fun_prop (disch := assumption)

def columnUpdateFailure (W : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (U s t : ℝ) (i : Fin d) : Set (Fin m → Fin d → ℝ) := {v |
    let Z := erasePhysicalPair v i i
    let A := (offdiagGram Z)⁻¹
    let E := erasedCross v i
    rowEnergiesWithin A 40000 ∧ rowEnergiesWithin Z 2 ∧
    (2*s < euclidean (Eᵀ *ᵥ (A *ᵥ centeredColumnSquare d (fun r => v r i))) ∨
      t < euclidean (Eᵀ *ᵥ erasedColumnWeight W U v i))}

private theorem failure_measurable (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    (U s t : ℝ) (i : Fin d) : MeasurableSet (columnUpdateFailure W U s t i) := by
  let Z := fun v : Fin m → Fin d → ℝ => erasePhysicalPair v i i
  let A := fun v => (offdiagGram (Z v))⁻¹
  let E := fun v : Fin m → Fin d → ℝ => erasedCross v i
  let h := fun v : Fin m → Fin d → ℝ => centeredColumnSquare d (fun r => v r i)
  let y := fun v => erasedColumnWeight W U v i
  have hZ : Measurable Z := by
    apply Measurable.of_eval_matrix
    intro r j
    by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj]
    fun_prop
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    intro r j
    exact (RadialRowDecoupling.measurable_split_offdiagGram_inv_entry r j).comp hZ
  have hE : Measurable E := by
    apply Measurable.of_eval_matrix
    intro r j
    change Measurable fun v => v r i*Z v r j
    fun_prop (disch := assumption)
  have hh : Measurable h := by
    apply Measurable.of_eval
    intro r
    simp only [h,centeredColumnSquare]
    fun_prop
  have hy := erasedWeight_measurable W hW U i
  have hm {Y : (Fin m → Fin d → ℝ) → Fin m → ℝ} (hY : Measurable Y) :
      Measurable fun v => (E v)ᵀ *ᵥ Y v := by
    apply Measurable.of_eval
    intro j
    simp only [mulVec,dotProduct,transpose_apply]
    fun_prop (disch := assumption)
  have hm' : Measurable fun v => A v *ᵥ h v := by
    apply Measurable.of_eval
    intro r
    simp only [mulVec,dotProduct]
    fun_prop (disch := assumption)
  exact (within_measurable hA 40000).inter ((within_measurable hZ 2).inter
    ((measurableSet_lt measurable_const (testNorm_measurable (hm hm'))).union
      (measurableSet_lt measurable_const (testNorm_measurable (hm hy)))))

theorem single_update_tail (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    (U : ℝ) {s t : ℝ} (hs : 0< s) (ht : 0< t) (i : Fin d) :
    gaussianSample d m (columnUpdateFailure W U s t i) ≤ ENNReal.ofReal
      ((13824*8^3/(d:ℝ)^3*((m:ℝ)*2*40000))^8/s^16+
       (8*8/(d:ℝ)^3*((m:ℝ)*2*40000))^8/s^16+(2*12/(d:ℝ)*(2*U^2))^12/t^24) := by
  apply gaussianSample_probability_le_of_columnPair_fiber (failure_measurable W hW U s t i) i i (by positivity)
  intro w
  let v := (sampleColumnTranspose d m).symm w
  let Z := erasePhysicalPair v i i
  let A := (offdiagGram Z)⁻¹
  let y := erasedColumnWeight W U v i
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let F := {x | 2*s< euclidean ((columnCross Z x)ᵀ *ᵥ (A *ᵥ centeredColumnSquare d x)) ∨
    t< euclidean ((columnCross Z x)ᵀ *ᵥ y)}
  have he (x t' : Fin m → ℝ) :
      refreshPhysicalPair v i i x t' ∈ columnUpdateFailure W U s t i ↔
      rowEnergiesWithin A 40000 ∧ rowEnergiesWithin Z 2 ∧ t'∈F := by
    simp only [columnUpdateFailure,Set.mem_ofPred_eq,erasedCross,erasedColumnWeight,erasePhysicalPair_refresh,
      refreshPhysicalPair,Function.update_self,F,A,Z,y]
  change (μ.prod μ) {p | refreshPhysicalPair v i i p.1 p.2 ∈ columnUpdateFailure W U s t i}≤_
  simp_rw [he]
  by_cases hA : rowEnergiesWithin A 40000
  · by_cases hZ : rowEnergiesWithin Z 2
    · simp only [hA,hZ,true_and]
      have hy : ∑r,y r^2≤ U^2 := by simpa only [y,dotProduct,sq] using erasedWeight_energy W U v i
      apply (measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage_le F |>.trans
      exact cross_fiber_tail Z A y hA hZ hy (by norm_num) hs ht
    · simp [hZ]
  · simp [hA]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_hilbert_tests` -/

section

/-! # Fresh Gaussian tests of a matrix-valued deleted response -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram GaussianLinearHilbertMoment
variable {d m : ℕ} {J : Type*} [Fintype J]

private theorem normalized_linear_tail (hd : 0< d) (T : Fin m → J → ℝ) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹ {x | (d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy T)< hilbertEnergy T x}≤
      ENNReal.ofReal ((16:ℝ)^8/(d:ℝ)^2) := by
  have hd' : (0:ℝ)< d := Nat.cast_pos.mpr hd
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let R := (d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy T)
  have hT : 0≤ coefficientEnergy T := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hR : 0< R := by dsimp only [R];positivity
  have hi := integrable_hilbertEnergy_pow (d:ℝ≥0)⁻¹ T 8
  apply ((hi.div_const (R^8)).measure_le_integral (.of_forall fun _ => by positivity) (fun x hx => (one_le_div (pow_pos hR _)).mpr
    (pow_le_pow_left₀ hR.le (le_of_lt hx) 8))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right (integral_iid_hilbertEnergy_pow_le (d:ℝ≥0)⁻¹ T 8) (by positivity)).trans
  have hRs : R^8=((d:ℝ)^6)⁻¹*(1+coefficientEnergy T)^8 := by
    rw [show R=(d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy T) by rfl,mul_pow,←Real.rpow_mul_natCast hd'.le,show (-(3/4):ℝ)*(8:ℕ)= -6 by norm_num,
      Real.rpow_neg hd'.le,Real.rpow_ofNat]
  simp only [NNReal.coe_inv,NNReal.coe_natCast,Nat.cast_ofNat,hRs]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ hT (by linarith : coefficientEnergy T≤1+coefficientEnergy T) 8
  calc
    _ = 16^8*((d:ℝ)^6)⁻¹*coefficientEnergy T^8 := by field_simp;ring
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left he (by positivity)

private def linearFailure (T : (Fin m → Fin d → ℝ) → Fin m → J → ℝ) (i : Fin d) :
    Set (Fin m → Fin d → ℝ) := {v | let Q := T (erasePhysicalPair v i i)
      (d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy Q)< hilbertEnergy Q (fun r => v r i)}

private theorem linear_failure_measurable (T : (Fin m → Fin d → ℝ) → Fin m → J → ℝ)
    (hT : ∀ r j,Measurable (fun Z => T Z r j)) (i : Fin d) : MeasurableSet (linearFailure T i) := by
  let Z := fun v : Fin m → Fin d → ℝ => erasePhysicalPair v i i
  have hZ : Measurable Z := by
    apply Measurable.of_eval_matrix;intro r j
    by_cases h : j=i <;> simp [Z,erasePhysicalPair,h]
    fun_prop
  change MeasurableSet {v | (d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy (T (Z v)))< hilbertEnergy (T (Z v)) (fun r => v r i)}
  have h (r j) := (hT r j).comp hZ
  unfold coefficientEnergy hilbertEnergy linearForm
  apply measurableSet_lt <;> fun_prop (disch := first | exact h _ _ | assumption)

theorem erased_linear_test_failure (hd : 0< d)
    (T : (Fin m → Fin d → ℝ) → Fin m → J → ℝ) (hT : ∀ r j,Measurable (fun Z => T Z r j)) (i : Fin d) :
    gaussianSample d m (linearFailure T i)≤ ENNReal.ofReal ((16:ℝ)^8/(d:ℝ)^2) := by
  apply gaussianSample_probability_le_of_columnPair_fiber (linear_failure_measurable T hT i) i i (by positivity)
  intro w
  let v := (sampleColumnTranspose d m).symm w
  let Z := erasePhysicalPair v i i
  let Q := T Z
  let F := {x | (d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy Q)< hilbertEnergy Q x}
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have he (x y : Fin m → ℝ) : refreshPhysicalPair v i i x y∈linearFailure T i ↔ y∈F := by
    simp only [linearFailure,F,Q,Z,Set.mem_ofPred_eq,erasePhysicalPair_refresh,refreshPhysicalPair,Function.update_self]
  change (μ.prod μ) {p | refreshPhysicalPair v i i p.1 p.2∈linearFailure T i}≤_
  simp only [he]
  exact ((measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage_le F).trans (normalized_linear_tail hd Q)

theorem simultaneous_erased_linear_test_failure (hd : 0< d)
    (T : Fin d → (Fin m → Fin d → ℝ) → Fin m → J → ℝ) (hT : ∀i r j,Measurable (fun Z => T i Z r j)) :
    gaussianSample d m {v | ¬∀i,let Q := T i (erasePhysicalPair v i i)
      hilbertEnergy Q (fun r => v r i)≤(d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy Q)}≤
      ENNReal.ofReal ((16:ℝ)^8/(d:ℝ)) := by
  let S := fun i => linearFailure (T i) i
  have hs : {v | ¬∀i,let Q := T i (erasePhysicalPair v i i)
      hilbertEnergy Q (fun r => v r i)≤(d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy Q)}⊆⋃i,S i := by
    intro v h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Set.mem_iUnion.mpr ⟨i,lt_of_not_ge hi⟩
  apply (measure_mono hs).trans ((measure_iUnion_fintype_le _ S).trans ?_)
  apply (Finset.sum_le_sum fun i _ => erased_linear_test_failure hd (T i) (hT i) i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
