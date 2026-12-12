import proof.seed.middle_moment
import proof.seed.window_rotations
import graph.mp.gram_primal_inverse_eventual
import proof.common
import proof.seed.diagonal
import graph.seed.leaf_bridge
import graph.lifted_inverse_energy_event
import graph.polynomial.matrix_norm_moments

/-!
# Middle

This module collects the following parts, each in its own section:

- `window`: The actual seed window probability
- `middle`: Seed graph obligation and completed middle-tail comparisons
-/

/-! ## `window` -/

section

/-!
# The actual seed window probability

The complete trace-free Gram window follows from a tighter off-diagonal
window and finite coordinate-rotation averaging. The actual sample-energy
tail is paid separately, with room inside the original quarter budget.
-/

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open OriginalEstimatesProof Quantitative

theorem measurableSet_tight_offdiagGram_failure {d m : ℕ} (γ : ℝ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | ¬QFBound
      (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} := by
  apply measurableSet_not_QFBound_of_continuous_entries
  · intro i j
    obtain ⟨P,hP⟩ := offdiagGram_isPolyFn (d:=d) (m:=m) i j
    have he : (fun v : Fin m → Fin d → ℝ => offdiagGram v i j) =
        (fun v => MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P) := funext hP
    have hc : Continuous (fun v : Fin m → Fin d → ℝ => offdiagGram v i j) := by
      rw [he]
      exact P.continuous_eval.comp (by fun_prop)
    show Continuous (fun v : Fin m → Fin d → ℝ => offdiagGram v i j - ((1+γ) • (1 : Mat m)) i j)
    exact hc.fun_sub continuous_const
  · intro v
    exact (offdiagGram_isSymm v).sub (Matrix.isSymm_one.smul (1+γ))

theorem traceFreeGram_failure_measure_le_of_count
    {d m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (R : J → Rotation d) (γ : ℝ)
    (hcount : ∀ v : Fin m → Fin d → ℝ,
      ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      (Fintype.card J : ℝ)/2 ≤ ∑j : J,
        if ¬QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(2001/2000 : ℝ)) then (1 : ℝ) else 0)
    (htight : gaussianSample d m {v | ¬QFBound
      (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤
        ENNReal.ofReal (1/(32*(d : ℝ)^2))) :
    gaussianSample d m {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
  have htransfer := gaussianSample_le_twice_of_finite_rotations R
    {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(2001/2000 : ℝ))}
    {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))}
    (measurableSet_tight_offdiagGram_failure γ) (fun v hv => by
      refine (hcount v hv).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(2001/2000 : ℝ)) <;> simp [hj])
  calc
    _ ≤ 2*gaussianSample d m {v | ¬QFBound
        (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} := htransfer
    _ ≤ 2*ENNReal.ofReal (1/(32*(d : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left htight (by norm_num)
    _ = _ := by
      rw [show (2 : ENNReal)=ENNReal.ofReal (2 : ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end EllipsoidFitting.Graph.RemainingScaffold

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open SeedWindowRotations SeedWindowAveraging
open OriginalEstimatesProof Quantitative

theorem eventually_traceFreeGram_window_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
  filter_upwards [eventually_offdiagGram_tight_window_failure_le,
    eventually_ge_atTop (80000 : ℕ)] with d htight hd m γ hcal hγ0 hγ1
  obtain ⟨k,hensemble⟩ := exists_plane_rotation_ensemble hd
  let p : PlanePair d := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by
    intro heq
    have hv := congrArg Fin.val heq
    norm_num at hv⟩
  have : Nonempty (PlanePair d) := ⟨p⟩
  let J := Fin k → PlanePair d
  let R : J → Rotation d := fun w => walkRotation pairRotation k w
  have hmean : ∀ F : Mat d, F.IsSymm → F.trace=0 →
      (∑j : J, ∑a : Fin d, (conjugate (R j) F a a)^2) ≤
        (Fintype.card J : ℝ)*(1/20000 : ℝ)*frobInner F F := by
    intro F hF ht
    simpa only [R,J,diagonalEnergy] using hensemble F hF ht
  exact traceFreeGram_failure_measure_le_of_count R γ
    (fun v hv => traceFreeGram_failure_rotation_count R hmean (by omega) hγ0 hγ1 v hv)
    (htight m γ hcal hγ0 hγ1)

end EllipsoidFitting.Graph.RemainingScaffold

namespace EllipsoidFitting.Graph.RemainingScaffold
open CompressedLiftGram GramRankOne ProjectedIdentityRotation
open OriginalEstimatesProof Quantitative

theorem eventually_seedWindow_failure_le_of_traceFree_window
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ)
    (hfull : ∀ᶠ d : ℕ in atTop, ∀ (s : ℕ) (z : ℝ),
      2*((s : ℝ)/(d : ℝ)^2)=z → 1/4 ≤ z → z ≤ 3/4 →
      gaussianSample d s {v | ¬QFBound (traceFreeGram v-(1+z) • (1 : Mat s))
        (2*Real.sqrt z*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬(
        QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ≤
          (1/4 : ENNReal)*smallFailure d := by
  filter_upwards [hfull,h.calibrated,h.aspect_range,eventually_ge_atTop (1 : ℕ)]
    with d hfull hcal hwindow hd
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hcal,aspect]
    ring
  have hmR : (m d : ℝ) ≤ (d : ℝ)^2/2 := by
    have hratio : (m d : ℝ)/(d : ℝ)^2 ≤ 1/2 := by
      linarith only [hcal',hwindow.2]
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hratio
    linarith only [hh]
  have hF := hfull (m d) (γ d) hcal' hwindow.1 hwindow.2
  have hE := VerticalInverse.sampleSquaredNormSum_tail_four_dimension_four hdpos hmR
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬(
      QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ⊆
      {v | ¬QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))} ∪
      {v | 4*(d : ℝ)^4 < VerticalInverse.sampleSquaredNormSum v} := by
    intro v hv
    by_cases hgood : QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))
    · exact Or.inr (lt_of_not_ge (fun he => hv ⟨hgood,he⟩))
    · exact Or.inl hgood
  calc
    _ ≤ gaussianSample d (m d) {v | ¬QFBound
        (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))} +
        gaussianSample d (m d) {v | 4*(d : ℝ)^4 < VerticalInverse.sampleSquaredNormSum v} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := add_le_add hF hE
    _ ≤ _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1/(16*(d : ℝ)^2))
        (by positivity)]
      have hquarter : (1/4 : ENNReal)=ENNReal.ofReal (1/4 : ℝ) := by
        symm
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      have hdim : (d : ℝ)^(-2 : ℝ)=1/(d : ℝ)^2 := by
        rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat]
        simp only [one_div]
      unfold smallFailure
      rw [hquarter,hdim,←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
      apply ENNReal.ofReal_le_ofReal
      have hleft : 1/(16*(d : ℝ)^2)+1/(8*(d : ℝ)^2)=(3/16 : ℝ)/(d : ℝ)^2 := by ring
      have hright : (1/4 : ℝ)*(1/(d : ℝ)^2)=(1/4 : ℝ)/(d : ℝ)^2 := by ring
      rw [hleft,hright]
      exact div_le_div_of_nonneg_right (by norm_num : (3/16 : ℝ) ≤ 1/4) (sq_nonneg _)

theorem eventually_seedWindow_failure_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬(
        QFBound (traceFreeGram v-(1+γ d) • (1 : Mat (m d)))
          (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
        VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4)} ≤
          (1/4 : ENNReal)*smallFailure d :=
  eventually_seedWindow_failure_le_of_traceFree_window h
    eventually_traceFreeGram_window_failure_le

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `middle` -/

section

/-!
# Seed graph obligation and completed middle-tail comparisons

The remaining seed graph defect is an explicit proposition input, not an
admitted theorem. The actual seed spectral window, lifted inverse approximation,
and joint diagonal estimate are proved and assemble with that input on one
sample event. No inhabitant of the graph-defect obligation is supplied here.

The seed uses the actual H2 terminal. Its inverse approximant retains the real
positive rank-one denominator and is not assigned ungated polynomial moments.
The whole signed middle-tail comparison is already proved; the obsolete
stronger scalar/collision component route is not part of this scaffold.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open HorizontalMPEvolution WrapTelescope
open CompressedLiftGram.SourceSchurBudget

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- A deliberately fixed ratio inside (0,1). The analytic window bounds
have a smaller geometric ratio; the spare gap pays fixed polynomial losses.
It remains dimension independent and is shared by the seed and middle route. -/
noncomputable def seedMiddleRatio : ℝ := 63/64

theorem seedMiddleRatio_pos : 0 < seedMiddleRatio := by
  norm_num [seedMiddleRatio]

theorem seedMiddleRatio_lt_one : seedMiddleRatio < 1 := by
  norm_num [seedMiddleRatio]

private theorem local_rawNoise_nonneg (d q N Dv : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ rawGraphNoise d q N Dv A := by
  unfold rawGraphNoise
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    (coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget; positivity) _)

private theorem local_seedRadius_nonneg (ε : ℝ) (d N : ℕ) :
    0 ≤ seedRadius ε d N seedMiddleRatio := by
  exact add_nonneg (local_rawNoise_nonneg _ _ _ _ (by norm_num))
    (by unfold tailEnvelope seedMiddleRatio; positivity)

/-! ## The actual seed and canonical long-bound witnesses -/

/-- The genuine full-Gram inverse approximant applied to the actual seed
vector eta, followed by the true d-by-d lift. No H1 replacement is made. -/
noncomputable def seedInverseApproximant {d s : ℕ}
    (v : Fin s → Fin d → ℝ) (z : ℝ) (L : ℕ) : Mat d :=
  liftMap v (GramRankOne.mpGramInverseApproximation v z L *ᵥ eta v)

/-- Literal spectral and sample-energy gates. Their probability estimate is
separate from every graph comparison. In particular this is not an assumed
"good event" containing the desired conclusion. -/
def SeedWindowGood {d s : ℕ} (z : ℝ) (v : Fin s → Fin d → ℝ) : Prop :=
  QFBound (GramRankOne.traceFreeGram v-(1+z) • (1 : Mat s))
    (2*Real.sqrt z*(1001/1000 : ℝ)) ∧
  VerticalInverse.sampleSquaredNormSum v ≤ 4*(d : ℝ)^4

/-- The actual H2 seed graph has zero diagonal at EVERY raw cap,
including caps zero and one. -/
theorem rawSeedLeading_diagonal_zero {d s : ℕ}
    (v : Fin s → Fin d → ℝ) (z : ℝ) (N : ℕ) :
    diagPart (rawSeedLeading v z N)=0 := by
  have hz (i : Fin d) : rawSeedLeading v z N i i=0 := by
    simp only [rawSeedLeading,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      SeedAlgebra.seedLevel_diag_eq_zero,mul_zero,Finset.sum_const_zero]
  simp [diagPart,hz]

theorem rawSeedLeading_offDiag_eq_self {d s : ℕ}
    (v : Fin s → Fin d → ℝ) (z : ℝ) (N : ℕ) :
    offDiagPart (rawSeedLeading v z N)=rawSeedLeading v z N := by
  rw [offDiagPart,rawSeedLeading_diagonal_zero,sub_zero]

/-- A genuine whole-seed statement. This does not require each Woodbury
lift to be small separately. -/
def SeedWholeLongBounds (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop,∀ N : ℕ,
    (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | ¬QFBound
      (rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N)-calR v)
      (C*seedRadius ε d N r)} ≤ smallFailure d

/-- **S1: actual seed window probability.** A tighter offdiagonal MP
window transfers to the SAME trace-free Gram through a fixed finite
ensemble of coordinate rotations. Its failure costs at most 1/(16*d^2);
the actual sample-energy tail costs 1/(8*d^2). Both fit the original
quarter budget without changing either gate. -/
theorem seed_window_good_failure (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬SeedWindowGood (γ d) v} ≤
        (1/4 : ENNReal)*smallFailure d := by
  simpa only [SeedWindowGood] using eventually_seedWindow_failure_le h

/-- Entrywise matrix error after applying the actual eta vector and lift,
with the full sample-energy and sample-count factors explicit. -/
theorem liftMap_eta_error_qfBound {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (E : Mat s) {t : ℝ} (ht : 0 ≤ t) (hE : ∀i j,|E i j| ≤ t) :
    QFBound (liftMap v (E *ᵥ eta v))
      (t*(VerticalInverse.sampleSquaredNormSum v+(s : ℝ))*
        VerticalInverse.sampleSquaredNormSum v) := by
  have heta (i : Fin s) : |eta v i| ≤ (v i ⬝ᵥ v i)+1 := by
    have hsq : 0 ≤ v i ⬝ᵥ v i := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
    simp only [eta,Pi.sub_apply,Pi.one_apply,constraintMap_apply,Matrix.one_mulVec]
    rw [abs_le]
    constructor <;> linarith only [hsq]
  have hsum : (∑i,|eta v i|) ≤ VerticalInverse.sampleSquaredNormSum v+(s : ℝ) := by
    calc
      _ ≤ ∑i,((v i ⬝ᵥ v i)+1) := Finset.sum_le_sum (fun i _=>heta i)
      _ = _ := by simp [VerticalInverse.sampleSquaredNormSum,Finset.sum_add_distrib]
  have hw (i : Fin s) : |(E *ᵥ eta v) i| ≤
      t*(VerticalInverse.sampleSquaredNormSum v+(s : ℝ)) := by
    change |∑j,E i j*eta v j| ≤ _
    calc
      _ ≤ ∑j,|E i j*eta v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑j,|E i j| * |eta v j| := by simp only [abs_mul]
      _ ≤ ∑j,t * |eta v j| := Finset.sum_le_sum (fun j _=>
        mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _))
      _ = t*(∑j,|eta v j|) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum ht
  exact VerticalInverse.liftMap_qfBound_of_abs_le v (E *ᵥ eta v) hw

/-- **S2:** the actual long-cap inverse error remains O(d^-2) after
applying eta and the full matrix lift, with the uniform constant 16100.
The existing Gram inverse theorem handles the actual rank-one denominator. -/
theorem seed_inverse_approximant_error_on_good (h : AdmissibleFamily ε a m γ)
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ d : ℕ in atTop,∀ (N : ℕ)
      (v : Fin (m d) → Fin d → ℝ),SeedWindowGood (γ d) v →
      QFBound (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N)-calR v)
        (C*(d : ℝ)^(-2 : ℝ)) := by
  refine ⟨16100,by norm_num,?_⟩
  filter_upwards [MPInverse.eventually_mp_inverse_tail_at_long_cap κ
    (by linarith : 640 ≤ κ),h.calibrated,h.aspect_range,
    eventually_ge_atTop (1 : ℕ)] with d hcap hcal hwindow hd N v hg
  have hdpos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hdpos.ne'
  let L:=MPInverse.mpLongInverseCap κ d N
  let η : ℝ := 1/(d : ℝ)^10
  let K:=GramRankOne.mpGramInverseApproximation v (γ d) L
  let E:=K-(gramMatrix v)⁻¹
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 :=
    div_le_self (by norm_num : (0 : ℝ)≤1) (one_le_pow₀ hdR)
  have htail : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L ≤ η := by
    have hh:=hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg d)] at hh
    simpa only [L,η,MPInverse.mpLongInverseCap,one_div,Real.rpow_ofNat] using hh
  have hK : ‖E‖ ≤ 805*η :=
    GramRankOne.mpGramInverseApproximation_error_of_window hdpos.ne' v
      hwindow.1 hwindow.2 hg.1 L hη0 hη1 htail
  have ht : 0 ≤ 805*η := mul_nonneg (by norm_num) hη0
  have hb:=liftMap_eta_error_qfBound v E ht (fun i j=>
    (VerticalInverse.abs_entry_le_l2_opNorm E i j).trans hK)
  have heq : seedInverseApproximant v (γ d) L-calR v=
      liftMap v (E *ᵥ eta v) := by
    simp only [seedInverseApproximant,calR,E,K,Matrix.sub_mulVec,map_sub]
  change QFBound (seedInverseApproximant v (γ d) L-calR v) _
  rw [heq]
  apply hb.mono
  have hm2 : (m d : ℝ) ≤ (d : ℝ)^2 := by
    have hu:=hwindow.2
    rw [hcal,aspect] at hu
    have hh:=(div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hu
    nlinarith only [hh,sq_nonneg (d : ℝ)]
  have hm4 : (m d : ℝ) ≤ (d : ℝ)^4 :=
    hm2.trans (pow_le_pow_right₀ hdR (by norm_num : (2 : ℕ)≤4))
  have hsum : VerticalInverse.sampleSquaredNormSum v+(m d : ℝ) ≤ 5*(d : ℝ)^4 := by
    linarith only [hg.2,hm4]
  calc
    _ ≤ (805*η)*(5*(d : ℝ)^4)*(4*(d : ℝ)^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum ht) hg.2
        (VerticalInverse.sampleSquaredNormSum_nonneg v) (by positivity)
    _ = 16100*(d : ℝ)^(-2 : ℝ) := by
      rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat]
      dsimp only [η]
      field_simp [hd0]
      ring

/-- Remaining seed graph estimate. It keeps the actual H2 terminal,
positive-denominator inverse approximant, literal padded cap, target N-budget,
and quarter failure reserve. The spectral window, inverse transfer, and joint
diagonal estimate are proved separately; this proposition has no supplied proof.

A proof must sum the whole signed leaf/wrap collision response before the
moment bound, retaining the endpoint multipliers and caps zero and one. -/
def SeedGraphDefectObligation (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (κ : ℝ), 1280 ≤ κ →
    ∃ C : ℝ,0 < C ∧ ∀ᶠ d : ℕ in atTop,∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ ¬QFBound
        (rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N)-
          offDiagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N)))
        (C*seedRadius ε d N seedMiddleRatio)} ≤
          (1/4 : ENNReal)*smallFailure d

/-- The full seed diagonal on the trace-free Gram window, at the radius
given by the Gaussian rotation moment before any graph coefficient estimates. -/
theorem seed_diagonal_at_rotation_radius (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧
      ¬QFBound (diagPart (calR v)) ((16*(sharpenedTraceOrder ε d : ℝ)+1) *
        Real.sqrt ((10^12 : ℝ)*(d : ℝ))/(d : ℝ))} ≤ (1/4 : ENNReal)*smallFailure d := by
  let B : ℝ := 10^12
  have hB : 0 < B := by norm_num [B]
  filter_upwards [h.calibrated, h.aspect_range, scaffold_eta_energy_failure_le,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε, eventually_ge_atTop (128 : ℕ)]
    with d hcal hwindow henergy hmarkov horder hd
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdpos
  have hq : 0< sharpenedTraceOrder ε d := horder.2.1
  have hcal' : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hcal,aspect]
    ring
  have hsample : (d : ℝ)^2/8≤(m d : ℝ) := by
    have hh : (1/8 : ℝ)≤(m d : ℝ)/(d : ℝ)^2 := by
      linarith only [hcal',hwindow.1]
    have hl:=(le_div_iff₀ (sq_pos_of_ne_zero hdR.ne')).mp hh
    nlinarith only [hl]
  let F : (Fin (m d) → Fin d → ℝ) → Mat d:=scaffoldTruncatedSeed B
  let A : Set (Fin (m d) → Fin d → ℝ):={v | 2*(d : ℝ)< eta v ⬝ᵥeta v}
  let D : Set (Fin (m d) → Fin d → ℝ):={v | ∃i : Fin d,
    16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ)< |F v i i|}
  have hAfail : gaussianSample d (m d) A≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)) :=
    henergy (m d) (γ d) hcal' (by linarith only [hwindow.1]) hwindow.2
  have hDfail : gaussianSample d (m d) D≤ ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
    exact (scaffold_rotation_diagonal_failure_le hdpos F
      (scaffold_measurable_truncatedSeed_entry B)
      (scaffoldTruncatedSeed_isSymm B) (scaffoldTruncatedSeed_trace B)
      (scaffoldTruncatedSeed_rotate B) (mul_pos hB hdR)
      (scaffoldTruncatedSeed_frob_le hB.le) (sharpenedTraceOrder ε d) hq).trans
      (ENNReal.ofReal_le_ofReal hmarkov)
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ ¬QFBound
      (diagPart (calR v)) ((16*(sharpenedTraceOrder ε d : ℝ)+1)*Real.sqrt (B*(d : ℝ))/(d : ℝ))}
      ⊆ A ∪ D := by
    intro v hv
    by_cases he : eta v ⬝ᵥeta v≤2*(d : ℝ)
    · by_cases hf : ∃i : Fin d,
          16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ)< |F v i i|
      · exact Or.inr hf
      · apply False.elim
        apply hv.2
        have hg : scaffoldSeedDiagonalGood B v :=
          seed_calR_energy_trace_bounds hd hsample v hwindow.1 hwindow.2 hv.1.1 he
        apply scaffold_diagPart_qfBound_of_entries
        intro i
        have hfi : |F v i i|≤
            16*(sharpenedTraceOrder ε d : ℝ)*Real.sqrt (B*(d : ℝ))/(d : ℝ) :=
          le_of_not_gt (fun hh=>hf ⟨i,hh⟩)
        have hdiag:=(scaffold_calR_diagonal_le_truncated v hg hdpos i).trans
          (add_le_add hfi le_rfl)
        exact hdiag.trans_eq (by ring)
    · exact Or.inl (lt_of_not_ge he)
  calc
    _ ≤ gaussianSample d (m d) A+gaussianSample d (m d) D :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
      add_le_add hAfail hDfail
    _ ≤ _ := by
      have h14 : (1/4 : ENNReal)=ENNReal.ofReal (1/4 : ℝ) := by
        symm
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      unfold smallFailure
      rw [h14,show (-2 : ℝ)=-(2 : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat,
        ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤1/4),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have heq : 1/(16*(d : ℝ)^2)+1/(8*(d : ℝ)^2)=(3/16 : ℝ)*((d : ℝ)^2)⁻¹ := by
        field_simp; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by norm_num : (3/16 : ℝ)≤1/4) (by positivity)

/-- **S4:** the combined inverse diagonal is small on its actual window.
The H2 covariance estimate supplies a rotation-invariant eta-energy gate.
On that gate and the trace-free Gram window, the actual seed has bounded
Frobenius energy and scalar trace at order d. Gaussian rotation moments
control its full coordinate diagonal, and the proved inverse approximation
transfers this to the actual approximant. Both radii fit the original N
budget uniformly, including N=0 and N=1. -/
theorem seed_joint_diagonal_on_good (h : AdmissibleFamily ε a m γ)
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ d : ℕ in atTop,∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ ¬QFBound
        (diagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N)))
        (C*seedRadius ε d N seedMiddleRatio)} ≤
          (1/4 : ENNReal)*smallFailure d := by
  obtain ⟨E,hE,happrox⟩:=seed_inverse_approximant_error_on_good h κ hκ
  let B : ℝ:=10^12
  let C : ℝ:=17*(B+1)+E
  have hB : 0< B := by dsimp [B]; positivity
  have hC : 0< C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [happrox, seed_diagonal_at_rotation_radius h, eventually_sharpenedTraceOrder ε,
    eventually_ge_atTop (1 : ℕ)] with d happ hdiag ho hd N _
  apply (measure_mono ?_).trans hdiag
  rintro v ⟨hgood, hbad⟩
  refine ⟨hgood, fun hv => hbad ?_⟩
  have herror := happ N v hgood
  apply scaffold_diagPart_qfBound_of_entries
  intro i
  have he : |seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N) i i - calR v i i| ≤
      E*(d : ℝ)^(-2 : ℝ) := by
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using herror.2 (Pi.single i 1)
  have hv' : |calR v i i| ≤ (16*(sharpenedTraceOrder ε d : ℝ)+1)*
      Real.sqrt (B*(d : ℝ))/(d : ℝ) := by
    simpa [diagPart, Matrix.mulVec, dotProduct, Pi.single_apply, B] using hv.2 (Pi.single i 1)
  calc
    _ = |(seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N) i i-calR v i i)+calR v i i| := by
      rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ E*(d : ℝ)^(-2 : ℝ) + _ := add_le_add he hv'
    _ ≤ C*rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 := by
      rw [add_comm]
      exact scaffold_seed_diagonal_radius_le_noise hd (by omega) hB.le hE.le N
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (tailEnvelope_nonneg seedMiddleRatio_pos.le N)) hC.le

/-- The whole actual seed error has an exact three-part decomposition. -/
theorem seed_whole_error_decomposition {d s : ℕ}
    (v : Fin s → Fin d → ℝ) (z : ℝ) (T : ℕ) :
    rawSeedLeading v z T-calR v=
      (rawSeedLeading v z T-offDiagPart (seedInverseApproximant v z T))-
        diagPart (seedInverseApproximant v z T)+
          (seedInverseApproximant v z T-calR v) := by
  unfold offDiagPart
  abel

/-- S1--S4 assemble on one sample. Only three quarter-budget events are
charged; the inverse estimate is pointwise on the same actual good event. -/
theorem seed_whole_long_from_leaves (h : AdmissibleFamily ε a m γ)
    (hseed : SeedGraphDefectObligation ε m γ) (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∃ C : ℝ,0 < C ∧ SeedWholeLongBounds ε m γ κ C seedMiddleRatio := by
  obtain ⟨Ci,hCi,hi⟩:=seed_inverse_approximant_error_on_good h κ hκ
  obtain ⟨Cg,hCg,hg⟩:=hseed κ hκ
  obtain ⟨Cd,hCd,hdg⟩:=seed_joint_diagonal_on_good h κ hκ
  let C:=Cg+Cd+Ci
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [seed_window_good_failure h,hi,hg,hdg,eventually_ge_atTop (2 : ℕ)]
    with d hgood hid hgd hdd hd N hbudget
  let R:=seedRadius ε d N seedMiddleRatio
  let G : Set (Fin (m d) → Fin d → ℝ):={v | ¬SeedWindowGood (γ d) v}
  let B : Set (Fin (m d) → Fin d → ℝ):={v | SeedWindowGood (γ d) v ∧ ¬QFBound
    (rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N)-
      offDiagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N))) (Cg*R)}
  let D : Set (Fin (m d) → Fin d → ℝ):={v | SeedWindowGood (γ d) v ∧ ¬QFBound
    (diagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N))) (Cd*R)}
  have hsmall : (d : ℝ)^(-2 : ℝ) ≤ R := by
    have ht:=inverse_error_absorbed_by_tail hd
      (by norm_num [seedMiddleRatio]) seedMiddleRatio_lt_one hbudget
    exact ht.trans (le_add_of_nonneg_left
      (local_rawNoise_nonneg d (sharpenedTraceOrder ε d) N 0 (by norm_num)))
  have hsub : {v | ¬QFBound (rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N)-calR v) (C*R)} ⊆
      G ∪ (B ∪ D) := by
    intro v hv
    by_cases hgv : SeedWindowGood (γ d) v
    · by_cases hbv : QFBound (rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N)-
          offDiagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N))) (Cg*R)
      · by_cases hdv : QFBound (diagPart (seedInverseApproximant v (γ d) (MPInverse.mpLongInverseCap κ d N))) (Cd*R)
        · apply False.elim
          apply hv
          have hiv:=(hid N v hgv).mono (mul_le_mul_of_nonneg_left hsmall hCi.le)
          rw [seed_whole_error_decomposition]
          convert (hbv.sub hdv).add hiv using 1
          dsimp [C]
          ring
        · exact Or.inr (Or.inr ⟨hgv,hdv⟩)
      · exact Or.inr (Or.inl ⟨hgv,hbv⟩)
    · exact Or.inl hgv
  calc
    _ ≤ gaussianSample d (m d) G+
        (gaussianSample d (m d) B+gaussianSample d (m d) D) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ (1/4 : ENNReal)*smallFailure d+
        ((1/4 : ENNReal)*smallFailure d+(1/4 : ENNReal)*smallFailure d) :=
      add_le_add hgood (add_le_add (hgd N hbudget) (hdd N hbudget))
    _ ≤ smallFailure d := by
      rw [←add_mul,←add_mul]
      apply mul_le_of_le_one_left zero_le
      rw [←ENNReal.add_div,←ENNReal.add_div]
      apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
      norm_num

/-- The allowed witnesses First=raw seed, Second=0 reduce all three
SeedLongBounds clauses to the whole-seed bound. This is an actual proved
reduction, not an additional probabilistic assumption. -/
theorem seed_long_of_whole {κ C : ℝ} (hC : 0 ≤ C)
    (hb : SeedWholeLongBounds ε m γ κ C seedMiddleRatio) :
    SeedLongBounds ε m γ κ C seedMiddleRatio := by
  filter_upwards [hb] with d hd N hbudget
  refine ⟨fun v=>rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N),fun _=>0,?_⟩
  have hR : 0 ≤ C*seedRadius ε d N seedMiddleRatio :=
    mul_nonneg hC (local_seedRadius_nonneg ε d N)
  refine (measure_mono ?_).trans (hd N hbudget)
  intro v hv hwhole
  apply hv
  refine ⟨?_,?_,?_⟩
  · simpa only [add_zero,seedRadius] using hwhole
  · simpa only [rawSeedLeading_offDiag_eq_self,sub_self,seedRadius] using
      (QFBound.zero hR : QFBound (0 : Mat d) (C*seedRadius ε d N seedMiddleRatio))
  · simpa only [rawSeedLeading_diagonal_zero,zero_add,seedRadius] using
      (QFBound.zero hR : QFBound (0 : Mat d) (C*seedRadius ε d N seedMiddleRatio))

/-- The original seed terminal target follows from the explicit graph-defect
input and the already proved spectral/inverse/diagonal estimates. -/
theorem seed_long_cap_from_leaves (h : AdmissibleFamily ε a m γ)
    (hseed : SeedGraphDefectObligation ε m γ) :
    ∃ κ₀ : ℝ,0 < κ₀ ∧ ∀ κ : ℝ,κ₀ ≤ κ →
      ∃ C r : ℝ,0 < C ∧ 0 < r ∧ r < 1 ∧ SeedLongBounds ε m γ κ C r := by
  refine ⟨1280,by norm_num,?_⟩
  intro κ hκ
  obtain ⟨C,hC,hwhole⟩:=seed_whole_long_from_leaves h hseed κ hκ
  exact ⟨C,seedMiddleRatio,hC,seedMiddleRatio_pos,seedMiddleRatio_lt_one,
    seed_long_of_whole hC.le hwhole⟩

/-! ## Actual whole signed middle tails -/

/-- Literal cap difference of the actual H2 seed, including both endpoint
multipliers. This is a polynomial random matrix, so its moments exist. -/
noncomputable def seedCapDifference {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (z : ℝ) (N T : ℕ) : Mat d := rawSeedLeading v z N-rawSeedLeading v z T

private theorem seed_difference_trace_integrable {d s : ℕ} (z : ℝ) (N T k : ℕ) :
    Integrable (fun v : Fin s → Fin d → ℝ=>(seedCapDifference v z N T^k).trace)
      (gaussianSample d s) := by
  have hentry (i j : Fin d) : IsPolyFn (fun v : Fin s → Fin d → ℝ=>
      seedCapDifference v z N T i j) := by
    simpa only [seedCapDifference,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul] using
      (rawSeedLeading_isPolyFn (d:=d) (m:=s) z N i j).add
        ((rawSeedLeading_isPolyFn (d:=d) (m:=s) z T i j).smul (-1))
  exact (IsPolyFn.trace_pow hentry k).integrable

private theorem local_trace_failure_le_small {d q : ℕ} (hd : 0 < d)
    (horder : 3*Real.log (d : ℝ) ≤ 2*(q : ℝ)) :
    ENNReal.ofReal ((d : ℝ)*Real.exp (-(2*(q : ℝ)*1))) ≤ smallFailure d := by
  apply ENNReal.ofReal_le_ofReal
  have hdR : (0 : ℝ)< d:=by exact_mod_cast hd
  calc
    _ ≤ d*Real.exp (-3*Real.log (d : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hdR.le
      exact Real.exp_le_exp.mpr (by linarith)
    _=Real.exp (Real.log (d : ℝ)+(-3*Real.log (d : ℝ))) := by
      rw [Real.exp_add,Real.exp_log hdR]
    _=(d : ℝ)^(-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hdR]
      congr 1
      ring

end EllipsoidFitting.Graph.RemainingScaffold

end
