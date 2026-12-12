import roadmap.critical_intermediate_path
import roadmap.critical_vertical_unit_terminal
import proof.polynomial.vertical.scalar.mean

/-! # Terminal rows in signed native path moments

A single terminal Gram edge integrates to zero against a quartic native
receiver whenever the rest of the walk omits its terminal row. This holds
even when the receiver uses that row. The terminal trace-free feature lies
in the second Gaussian chaos of its row, and the receiver has only row
degrees zero and four. -/

open MeasureTheory Matrix Polynomial Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalLongNormalOccupied GramRankOne HorizontalMPEvolution VerticalRawEvaluation
open private framed_rowNumber_twice from proof.polynomial.vertical.scalar.mean
variable {d m : ℕ}

/-- A coordinate of the trace-free quadratic feature as a sample polynomial. -/
private noncomputable def terminalFeature (t : Fin m) (a b : Fin d) : SamplePoly d m :=
  MvPolynomial.X (t,a)*MvPolynomial.X (t,b) -
    if a = b then (d:ℝ)⁻¹ • ∑ j : Fin d, MvPolynomial.X (t,j)*MvPolynomial.X (t,j) else 0

private theorem feature_eval (t : Fin m) (a b : Fin d) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (terminalFeature t a b) = traceFreeRankOne v t a b := by
  by_cases hab : a = b <;> simp [terminalFeature,traceFreeRankOne,hab,Matrix.vecMulVec_apply,
    dotProduct,div_eq_mul_inv,mul_comm]

private theorem feature_row_free (t u : Fin m) (htu : t ≠ u) (a b i : Fin d) :
    MvPolynomial.pderiv (t,i) (terminalFeature u a b) = 0 := by
  by_cases hab : a = b <;> simp [terminalFeature,hab,MvPolynomial.pderiv_X,Derivation.map_smul,Ne.symm htu]

private theorem number_sub (t : Fin m) (P Q : SamplePoly d m) :
    rowNumberOperator t (P-Q) = rowNumberOperator t P - rowNumberOperator t Q := by
  rw [show P-Q=P+(-1:ℝ) • Q by simp [sub_eq_add_neg], rowNumberOperator_add,rowNumberOperator_smul]
  simp [sub_eq_add_neg]

private theorem feature_eigen (hd : 0 < d) (t : Fin m) (a b : Fin d) :
    rowNumberOperator t (terminalFeature t a b) = (2:ℝ) • terminalFeature t a b := by
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hab : a = b
  · subst b
    simp only [terminalFeature,ite_true,number_sub,rowNumberOperator_coordinate_product,
      rowNumberOperator_smul,rowNumberOperator_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_sub]
    simp only [two_smul,Finset.sum_add_distrib,smul_add,← Nat.cast_smul_eq_nsmul ℝ d,smul_smul]
    have he : (d:ℝ)*(2*(d:ℝ)⁻¹) = 2 := by field_simp
    rw [he]
    module
  · simp [terminalFeature,hab,rowNumberOperator_coordinate_product,two_smul]

/-- A quartic receiver has zero expectation against a terminal quadratic
feature even with an arbitrary polynomial weight in the other rows. -/
theorem quartic_terminal_feature_zero (hd : 0 < d) (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (i j : Fin d) (t : Fin m) (a b : Fin d)
    (Q : SamplePoly d m) (hq : ∀ k : Fin d, MvPolynomial.pderiv (t,k) Q = 0) :
    (∫ v : Fin m → Fin d → ℝ, (MvPolynomial.eval (fun rc => v rc.1 rc.2) Q *
      traceFreeRankOne v t a b) * evaluateFramed v H i j ∂gaussianSample d m) = 0 := by
  let X := Q * terminalFeature t a b
  let Y := framedPolynomial d m H i j
  have hq0 : rowNumberOperator t Q = 0 := by simp [rowNumberOperator,hq]
  have hx : rowNumberOperator t X = (2:ℝ) • X := by
    rw [show X = _ from rfl,rowNumberOperator_mul_of_disjoint _ _ _ (fun k => by rw [hq k,zero_mul]),
      hq0,zero_mul,zero_add,feature_eigen hd,mul_smul_comm]
  have hy := framed_rowNumber_twice H hH t i j
  have h₁ := expectation_rowNumber_mul t X Y
  have h₂ := expectation_rowNumber_mul t X (rowNumberOperator t Y)
  rw [hx,smul_mul_assoc,map_smul] at h₁
  rw [hx,smul_mul_assoc,map_smul,show rowNumberOperator t (rowNumberOperator t Y) = _ from hy,
    mul_smul_comm,map_smul] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  have he : expectation d m (X*Y) = 0 := by linarith only [h₁,h₂]
  simpa only [X,Y,expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul,feature_eval,
    framedPolynomial_eval] using he

/-- The final row only has to be absent from the rest of the walk. The
quartic receiver may depend on every row of the Gaussian sample. -/
theorem quartic_terminal_edge_zero (hd : 0 < d) (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (i j : Fin d) (r t : Fin m) (hrt : r ≠ t)
    (Q : SamplePoly d m) (hq : ∀ k : Fin d, MvPolynomial.pderiv (t,k) Q = 0) :
    (∫ v : Fin m → Fin d → ℝ, (MvPolynomial.eval (fun rc => v rc.1 rc.2) Q *
      traceFreeGram v r t) * evaluateFramed v H i j ∂gaussianSample d m) = 0 := by
  let term := fun (a b : Fin d) (v : Fin m → Fin d → ℝ) =>
    ((MvPolynomial.eval (fun rc => v rc.1 rc.2) (Q * terminalFeature r a b)) *
      traceFreeRankOne v t a b) * evaluateFramed v H i j
  have he (v : Fin m → Fin d → ℝ) : (MvPolynomial.eval (fun rc => v rc.1 rc.2) Q * traceFreeGram v r t) * evaluateFramed v H i j =
      ∑ a, ∑ b, term a b v := by
    rw [traceFreeGram_apply_eq_frob hd.ne',frobInner_eq_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by simp only [term,map_mul,feature_eval]; ring
  have hi (a b : Fin d) : Integrable (term a b) (gaussianSample d m) := by
    apply IsPolyFn.integrable
    exact ((IsPolyFn.mul ⟨_,fun _ => rfl⟩ ⟨terminalFeature t a b,fun v => (feature_eval t a b v).symm⟩).mul
      (evaluateFramed_isPolyFn H i j))
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  exact Finset.sum_eq_zero fun b _ => quartic_terminal_feature_zero hd H hH i j t a b
    (Q * terminalFeature r a b) (fun k => by simp [hq,feature_row_free t r (Ne.symm hrt)])

open HorizontalSpaceSupport HorizontalPins
open private piece_as_word from roadmap.critical_vertical_native_band
open private traceFreeGram_poly from roadmap.angular
open private gram_rows from roadmap.critical_vertical_path_mean
open private feature_poly from roadmap.critical_vertical_unit_terminal

private theorem native_cost_two {N : ℕ} {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (o : Option (Fin (N+1))) : 2 ≤ nativePieceCost τ o := by
  have hs : 2 ≤ τ.squares := by
    obtain ⟨k,hk,ts,_,rfl⟩ := hτ
    have hh : k ≤ ∑ i, (ts i).cost := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 1)
        (g := fun i => (ts i).cost) (fun i _ => (ts i).cost_pos)
    simpa only [FramedShape.chain_squares,List.map_ofFn,List.sum_ofFn,
      FramedShape.toShape_squares,Cactus.encode_squares,Function.comp_def] using hk.trans hh
  cases o <;> simp only [nativePieceCost] <;> omega

/-- Every row-labeled term in the expectation of the linear Gram mode vanishes.
For equal labels its test sees one row and each native word uses at least two.
For distinct labels the terminal feature is orthogonal to the receiver. -/
theorem native_first_gram_term_mean_zero {N : ℕ} (hd : 0 < d) {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (o : Option (Fin (N+1))) (i j : Fin d) (r t : Fin m) :
    (∫ v : Fin m → Fin d → ℝ, (traceFreeRankOne v r i j * traceFreeGram v r t) *
      (nativePieceShape τ o).toShape.matrix v i j ∂gaussianSample d m) = 0 := by
  by_cases hrt : r = t
  · subst t
    obtain ⟨k,f,w,hk,hw,hcost⟩ := piece_as_word hτ o
    let Q := fun v : Fin m → Fin d → ℝ => traceFreeRankOne v r i j * traceFreeGram v r r
    have hp : IsPolyFn Q := (feature_poly r i j).mul (by
      exact traceFreeGram_poly hd r r)
    have hz := word_sparse_row_mean_zero hk w i j {r} Q hp (by
      intro v u hv
      have hr := hv r (Finset.mem_singleton_self r)
      simp only [Q,gram_rows hd r r v u hr hr,traceFreeRankOne,hr]) (by
        rw [hcost,Finset.card_singleton]; exact native_cost_two hτ o)
    rw [hw] at hz
    simpa only [Q,mul_comm ((nativePieceShape τ o).toShape.matrix _ i j)] using hz
  · let σ := nativePieceShape τ o
    have hrow : σ.DegreeFourRows := by
      cases o with
      | none => exact InitialWrapHermite.degreeFourRows_of_horizontalShape hτ
      | some l => exact FramedShape.stem_degreeFourRows _ (FramedShape.wrap_degreeFourRows
          (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ))
    have hz := quartic_terminal_edge_zero hd (Finsupp.single σ 1) (by
      intro z hz
      have he : z = σ := by simpa using hz
      exact he ▸ hrow) i j r t hrt (terminalFeature r i j) (feature_row_free t r (Ne.symm hrt) i j)
    simpa only [feature_eval,evaluateFramed,Finsupp.linearCombination_single,one_smul] using hz

end EllipsoidFitting.Roadmap.VerticalPolynomial
