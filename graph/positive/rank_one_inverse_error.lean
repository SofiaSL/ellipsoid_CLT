import graph.sparse
import graph.greedy.actual_terminal_mass
import graph.ideal.trace_decomposition
import graph.trace.free
import graph.mp.inverse
import graph.lifted_inverse_energy_event

/-!
# Rank one inverse error

This module collects the following parts, each in its own section:

- `deficit_word_sum`: Actual positive-deficit coefficients grouped by their original full word
- `rank_one_inverse`: Exact positive rank-one inverse transfer to the actual Gram matrix
- `rank_one_inverse_error`: Stable deterministic polynomial inverse transfer through the actual rank-one update
-/

/-! ## `deficit_word_sum` -/

section

/-!
# Actual positive-deficit coefficients grouped by their original full word

Zero Gaussian moments are omitted exactly. Every surviving overlap stays
in its actual integer deficit fiber before the sparse full-word encoding.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

noncomputable def actualDeficitCoefficientSum (f : DerivationTree →₀ ℝ)
    (d m k δ : ℕ) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, |f (ts i).val|) *
    ∑ p : GreedyNonzeroDeficitPattern (fun i => (ts i).val) d (δ : ℤ),
      overlapWeight d m p.val

theorem positiveDeficitTraceContribution_eq_deficit_fibers {k : ℕ}
    (ts : Fin k → DerivationTree) (d m D : ℕ)
    (hcap : ∀ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape),
      (dimensionDeficit ts p).toNat ≤ D) :
    positiveDeficitTraceContribution ts d m =
      ∑ δ ∈ Finset.Ico 1 (D+1),
        ∑ p : GreedyNonzeroDeficitPattern ts d (δ : ℤ), overlapWeight d m p.val := by
  let P := TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)
  let U : Finset P := Finset.univ.filter (fun p => overlapMoment d p ≠ 0 ∧ 0 < dimensionDeficit ts p)
  have hstart : positiveDeficitTraceContribution ts d m = ∑ p ∈ U, overlapWeight d m p := by
    unfold positiveDeficitTraceContribution
    symm
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.2⟩
    · intro p hp hnot
      have hpos := (Finset.mem_filter.mp hp).2
      have hm : overlapMoment d p = 0 := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hpos⟩)
      exact overlapWeight_eq_zero_of_moment_eq_zero d m p hm
  rw [hstart]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.Ico 1 (D+1))
    (g := fun p => (dimensionDeficit ts p).toNat) (by
      intro p hp
      have hpos := (Finset.mem_filter.mp hp).2.2
      exact Finset.mem_Ico.mpr ⟨by omega,by have := hcap p; omega⟩)
    (fun p => overlapWeight d m p)
  rw [← hpart]
  apply Finset.sum_congr rfl
  intro δ hδ
  have hδpos := (Finset.mem_Ico.mp hδ).1
  have hfilter : U.filter (fun p => (dimensionDeficit ts p).toNat = δ) =
      Finset.univ.filter (fun p : P => overlapMoment d p ≠ 0 ∧ dimensionDeficit ts p = (δ : ℤ)) := by
    ext p
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨hm,hp⟩,he⟩
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,he⟩
      exact ⟨⟨hm,by omega⟩,by omega⟩
  rw [hfilter]
  exact Finset.sum_subtype _ (by intro p; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _

theorem actualDeficitCoefficientSum_le_sparse_words {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (k δ : ℕ) :
    actualDeficitCoefficientSum f d m k δ ≤
      ∑ word ∈ sparseFRWords k δ,
        weightedGreedyDeficitMass d m (fun t : f.support => t.val)
          (fun t => |f t.val|) k word (δ : ℤ) := by
  unfold actualDeficitCoefficientSum weightedGreedyDeficitMass
  calc
    _ ≤ ∑ ts : Fin k → f.support, (∏ i, |f (ts i).val|) *
        ∑ word ∈ sparseFRWords k δ,
          ∑ z : GreedyDeficitWordCode d k (fun i => (ts i).val) word (δ : ℤ),
            greedyPeakWordWeight d m k _ word z.val := by
      apply Finset.sum_le_sum
      intro ts _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      apply sum_actual_deficit_weight_le_sparse_greedyPeakWordCodes hd _ (δ : ℤ) _
      intro p
      have hm := blockFRWord_mem_sparseFRWords (fun i => (ts i).val) d p.val p.property.1
      have he : (dimensionDeficit (fun i => (ts i).val) p.val).toNat = δ := by
        have hh := p.property.2
        omega
      simpa only [he] using hm
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rank_one_inverse` -/

section

/-! # Exact positive rank-one inverse transfer to the actual Gram matrix

All formulas use the genuine base B=traceFreeGram and the actual sample-norm
vector. Positivity controls the Sherman denominator deterministically.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

noncomputable def rankOneInverseDenominator (B : Mat m) (q : Fin m → ℝ) (α : ℝ) : ℝ :=
  1+α*(q ⬝ᵥ (B⁻¹ *ᵥ q))

noncomputable def rankOneInverseCoefficient (B : Mat m) (q : Fin m → ℝ) (α : ℝ) : ℝ :=
  α/rankOneInverseDenominator B q α

/-- The coefficient uses the actual base inverse denominator. Only its
matrix factors are replaced by S in this first deterministic approximant. -/
noncomputable def rankOneInverseApproximation (B : Mat m) (q : Fin m → ℝ) (α : ℝ)
    (S : Mat m) : Mat m :=
  S-rankOneInverseCoefficient B q α • (S*vecMulVec q q*S)

theorem rankOneInverseDenominator_ge_one {B : Mat m} (hB : B.PosSemidef)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) : 1≤ rankOneInverseDenominator B q α := by
  have hq : 0≤ q ⬝ᵥ (B⁻¹ *ᵥ q) := by simpa using hB.inv.dotProduct_mulVec_nonneg q
  dsimp only [rankOneInverseDenominator]
  exact le_add_of_nonneg_right (mul_nonneg hα hq)

theorem rankOneInverseDenominator_pos {B : Mat m} (hB : B.PosSemidef)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) : 0< rankOneInverseDenominator B q α :=
  zero_lt_one.trans_le (rankOneInverseDenominator_ge_one hB q hα)

theorem rankOneInverseCoefficient_bounds {B : Mat m} (hB : B.PosSemidef)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) :
    0≤ rankOneInverseCoefficient B q α ∧ rankOneInverseCoefficient B q α≤α := by
  refine ⟨div_nonneg hα (rankOneInverseDenominator_pos hB q hα).le,?_⟩
  exact div_le_self hα (rankOneInverseDenominator_ge_one hB q hα)

private theorem outer_inverse_outer (B : Mat m) (q : Fin m → ℝ) :
    vecMulVec q q*B⁻¹*vecMulVec q q=(q ⬝ᵥ (B⁻¹ *ᵥ q)) • vecMulVec q q := by
  rw [Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul]

/-- The Sherman right inverse, proved directly in the matrix ring. -/
theorem rankOne_mul_inverseApproximation {B : Mat m} (hB : B.PosSemidef)
    (hunit : IsUnit B.det) (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) :
    (B+α • vecMulVec q q)*rankOneInverseApproximation B q α B⁻¹=1 := by
  let T := B⁻¹
  let Q := vecMulVec q q
  let r := q ⬝ᵥ (B⁻¹ *ᵥ q)
  let β := rankOneInverseCoefficient B q α
  have hBT : B*T=1 := Matrix.mul_nonsing_inv B hunit
  have hBprod : B*(T*Q*T)=Q*T := by
    calc
      _ = (B*T)*Q*T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBT,Matrix.one_mul]
  have hQprod : Q*(T*Q*T)=r • (Q*T) := by
    calc
      _ = (Q*T*Q)*T := by simp only [Matrix.mul_assoc]
      _ = (r • Q)*T := by rw [outer_inverse_outer]
      _ = _ := Matrix.smul_mul _ _ _
  have hden : 1+α*r≠0 := (rankOneInverseDenominator_pos hB q hα).ne'
  have hcoef : -β+α-α*β*r=0 := by
    change -(α/(1+α*r))+α-α*(α/(1+α*r))*r=0
    field_simp [hden]
    ring
  change (B+α • Q)*(T-β • (T*Q*T))=1
  calc
    _ = (1 : Mat m)+(-β+α-α*β*r) • (Q*T) := by
      simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,hBT,hBprod,hQprod]
      module
    _ = _ := by rw [hcoef,zero_smul,add_zero]

/-- A positive rank-one update of an invertible positive base has this
actual inverse; the denominator has no extra nonzero assumption. -/
theorem rankOne_inverse_eq {B : Mat m} (hB : B.PosSemidef) (hunit : IsUnit B.det)
    (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α) :
    IsUnit (B+α • vecMulVec q q).det ∧
      (B+α • vecMulVec q q)⁻¹=rankOneInverseApproximation B q α B⁻¹ := by
  have hh := rankOne_mul_inverseApproximation hB hunit q hα
  exact ⟨Matrix.isUnit_det_of_right_inverse hh,Matrix.inv_eq_right_inv hh⟩

noncomputable def gramInverseCoefficient (v : Fin m → Fin d → ℝ) : ℝ :=
  rankOneInverseCoefficient (traceFreeGram v) (sampleNormVector v) (d : ℝ)⁻¹

noncomputable def gramInverseApproximant (v : Fin m → Fin d → ℝ) (S : Mat m) : Mat m :=
  rankOneInverseApproximation (traceFreeGram v) (sampleNormVector v) (d : ℝ)⁻¹ S

/-- This is an identity for the actual original Gram matrix M, using its
actual trace-free base B. -/
theorem gramMatrix_inv_eq_rankOne (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (hunit : IsUnit (traceFreeGram v).det) :
    IsUnit (gramMatrix v).det ∧ (gramMatrix v)⁻¹=gramInverseApproximant v (traceFreeGram v)⁻¹ := by
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd]
  exact rankOne_inverse_eq (traceFreeGram_posSemidef hd v) hunit _ (by positivity)

/-- The actual MP-window event on B supplies every invertibility premise
for the positive rank-one transfer to M. -/
theorem gramMatrix_inv_eq_rankOne_of_mp_window (hd : d≠0) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit (gramMatrix v).det ∧ (gramMatrix v)⁻¹=gramInverseApproximant v (traceFreeGram v)⁻¹ :=
  gramMatrix_inv_eq_rankOne hd v (MPInverse.isUnit_det_of_mp_window hγ hγ1 hB)

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `rank_one_inverse_error` -/

section

/-! # Stable deterministic polynomial inverse transfer through the actual rank-one update

The denominator is the genuine base-inverse denominator. Its positivity,
combined with the MP inverse lower bound, removes any sample-size loss from
the matrix approximation error. No random spectral confinement is asserted.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.GramRankOne

variable {d m : ℕ}

private theorem norm_le_of_qfBound {A : Mat m} {R : ℝ} (hA : QFBound A R) (hR : 0≤ R) :
    ‖A‖≤ R := by
  have hs : IsSelfAdjoint A := (Matrix.isHermitian_iff_isSymm.mpr hA.1).isSelfAdjoint
  rw [← cfc_id ℝ A hs]
  exact norm_cfc_le hR (fun x hx => by
    simpa only [id_eq,Real.norm_eq_abs] using abs_le.mpr (spectrum_subset_Icc_of_QFBound hA hx))

/-- The enlarged MP interval remains below four, hence its actual inverse
has a uniform positive lower bound one quarter. -/
theorem inverse_loewnerLB_of_mp_window {B : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (B-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    LoewnerLB B⁻¹ (1/4 : ℝ) := by
  have hs := MPInverse.isSymm_of_shifted_qfBound hB
  have hself : IsSelfAdjoint B := (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact MPInverse.isUnit_det_of_mp_window hγ hγ1 hB
  have hi : cfc (fun x : ℝ => x⁻¹) B=B⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using cfc_ringInverse_id (R := ℝ) B hu hself
  rw [← hi]
  apply loewnerLB_cfc hs
  intro x hx
  have hband := MPInverse.spectrum_abs_sub_le_of_shifted_qfBound hB hx
  have hl := MPInverse.mp_window_lower_bound hγ hγ1 hband
  have hxpos : 0< x := by linarith
  have hsqrt : Real.sqrt γ≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have hxh := (abs_le.mp hband).2
  have hx4 : x≤4 := by nlinarith
  have hh : (1/4 : ℝ)≤1/x := (le_div_iff₀ hxpos).mpr (by nlinarith)
  simpa only [one_div] using hh

/-- The rank-one norm is controlled by its actual Euclidean energy. -/
theorem norm_outer_self_le (q : Fin m → ℝ) : ‖vecMulVec q q‖≤ q ⬝ᵥ q :=
  norm_le_of_qfBound (VerticalInverse.rankOne_qfBound q)
    (by simpa using dotProduct_star_self_nonneg q)

/-- The true Sherman coefficient cancels the possible large sample-norm
direction: its product with the rank-one norm is uniformly bounded. -/
theorem rankOneInverseCoefficient_mul_outer_norm_le_four {B : Mat m}
    (hB : B.PosSemidef) (q : Fin m → ℝ) {α : ℝ} (hα : 0≤α)
    (hlower : LoewnerLB B⁻¹ (1/4 : ℝ)) :
    rankOneInverseCoefficient B q α*‖vecMulVec q q‖≤4 := by
  let r := q ⬝ᵥ (B⁻¹ *ᵥ q)
  let β := rankOneInverseCoefficient B q α
  have hβ0 : 0≤β := (rankOneInverseCoefficient_bounds hB q hα).1
  have hden := rankOneInverseDenominator_pos hB q hα
  have hβr : β*r≤1 := by
    change (α/rankOneInverseDenominator B q α)*r≤1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    dsimp only [rankOneInverseDenominator,r]
    linarith
  have hq4 : q ⬝ᵥ q≤4*r := by have hh := hlower.2 q;dsimp only [r];linarith
  calc
    _ ≤ β*(q ⬝ᵥ q) := mul_le_mul_of_nonneg_left (norm_outer_self_le q) hβ0
    _ ≤ β*(4*r) := mul_le_mul_of_nonneg_left hq4 hβ0
    _ = 4*(β*r) := by ring
    _ ≤ 4*1 := mul_le_mul_of_nonneg_left hβr (by norm_num)
    _ = 4 := by ring

/-- The exact-denominator matrix model is Lipschitz in its matrix factors,
with every amplification factor displayed explicitly. -/
theorem norm_rankOneInverseApproximation_sub (B : Mat m) (q : Fin m → ℝ) (α : ℝ)
    (S T : Mat m) :
    ‖rankOneInverseApproximation B q α S-rankOneInverseApproximation B q α T‖≤
      (1+|rankOneInverseCoefficient B q α| * ‖vecMulVec q q‖*(‖S‖+‖T‖))*‖S-T‖ := by
  let Q := vecMulVec q q
  let β := rankOneInverseCoefficient B q α
  have hprod : S*Q*S-T*Q*T=(S-T)*Q*S+T*Q*(S-T) := by noncomm_ring
  have hD : ‖S*Q*S-T*Q*T‖≤‖S-T‖*‖Q‖*‖S‖+‖T‖*‖Q‖*‖S-T‖ := by
    rw [hprod]
    apply (norm_add_le _ _).trans
    exact add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
  calc
    _ = ‖(S-T)-β • (S*Q*S-T*Q*T)‖ := by
      congr 1
      dsimp only [rankOneInverseApproximation,β,Q]
      module
    _ ≤ ‖S-T‖+‖β • (S*Q*S-T*Q*T)‖ := norm_sub_le _ _
    _ = ‖S-T‖+|β| * ‖S*Q*S-T*Q*T‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ ‖S-T‖+|β| * (‖S-T‖*‖Q‖*‖S‖+‖T‖*‖Q‖*‖S-T‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (abs_nonneg β))
    _ = _ := by dsimp only [Q,β];ring

/-- Under the actual MP-window event for B, a polynomial inverse error at
most one transfers to the actual positive rank-one inverse with constant805,
independent of the vector q and its dimension. -/
theorem rankOneInverseApproximation_error_of_mp_window {B : Mat m}
    (hpos : B.PosSemidef) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (B-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (q : Fin m → ℝ) {α η : ℝ} (hα : 0≤α) (_hη : 0≤η) (hη1 : η≤1)
    (S : Mat m) (hS : ‖S-B⁻¹‖≤η) :
    ‖rankOneInverseApproximation B q α S-(B+α • vecMulVec q q)⁻¹‖≤805*η := by
  have hunit := MPInverse.isUnit_det_of_mp_window hγ hγ1 hB
  have hInv := (rankOne_inverse_eq hpos hunit q hα).2
  have hT := MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hB
  have hSnorm : ‖S‖≤101 := by
    calc
      _ = ‖(S-B⁻¹)+B⁻¹‖ := by rw [sub_add_cancel]
      _ ≤ ‖S-B⁻¹‖+‖B⁻¹‖ := norm_add_le _ _
      _ ≤ 1+100 := add_le_add (hS.trans hη1) hT
      _ = 101 := by norm_num
  have hβ0 := (rankOneInverseCoefficient_bounds hpos q hα).1
  have hβQ := rankOneInverseCoefficient_mul_outer_norm_le_four hpos q hα
    (inverse_loewnerLB_of_mp_window hγ hγ1 hB)
  have hfactor : 1+|rankOneInverseCoefficient B q α| * ‖vecMulVec q q‖*(‖S‖+‖B⁻¹‖)≤805 := by
    rw [abs_of_nonneg hβ0]
    have hm := mul_le_mul_of_nonneg_right hβQ (add_nonneg (norm_nonneg S) (norm_nonneg B⁻¹))
    nlinarith
  have hh := norm_rankOneInverseApproximation_sub B q α S B⁻¹
  rw [← hInv] at hh
  exact hh.trans (mul_le_mul hfactor hS (norm_nonneg _) (by norm_num))

/-- This final norm comparison concerns the actual original Gram inverse M,
not the centered or trace-free inverse in isolation. -/
theorem gramInverseApproximant_error_of_mp_window (hd : d≠0) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    {η : ℝ} (hη : 0≤η) (hη1 : η≤1) (S : Mat m) (hS : ‖S-(traceFreeGram v)⁻¹‖≤η) :
    ‖gramInverseApproximant v S-(gramMatrix v)⁻¹‖≤805*η := by
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd]
  exact rankOneInverseApproximation_error_of_mp_window (traceFreeGram_posSemidef hd v)
    hγ hγ1 hB _ (by positivity) hη hη1 S hS

end EllipsoidFitting.Graph.GramRankOne

end
