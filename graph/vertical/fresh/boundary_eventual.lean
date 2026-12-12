import graph.vertical.finite.forcing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.tail_variance

/-!
# Boundary eventual

This module collects the following parts, each in its own section:

- `boundary_metadata`
- `boundary_unrestricted_probability`
- `boundary_eventual`
-/

/-! ## `boundary_metadata` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryMetadata
open Quantitative ProperRecursion HorizontalMPEvolution OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical CompressedLiftGram MPInverse
  VerticalLongFiniteCoefficients

/-- All finite numerical conditions of the actual unrestricted boundary
forcing follow from the original cap and source budget. -/
theorem eventually_freshBoundary_metadata (κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ(d : ℕ) in atTop,∀N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      0< d ∧ Dv+3*(mpLongInverseCap κ d N+2)+1≤ d ∧
      2*(fixedWordCoreBase (128*(Dv+mpLongInverseCap κ d N+2)) : ℝ)/(d : ℝ)≤1/2 ∧
      2304*primitiveFrobConstant^2*(mpLongInverseCap κ d N+1 : ℝ)^4≤(d : ℝ)^(1/32 : ℝ) ∧
      (2*(mpLongInverseCap κ d N : ℝ)+3)/(d : ℝ)^5≤1/(128*(d : ℝ)^2) :=by
  let Cdim : ℝ :=3*κ+14
  let Cgeom : ℝ :=2*(500*(128*(κ+5)+1))^300
  let Cnum : ℝ :=2304*primitiveFrobConstant^2*(κ+3)^4
  let Cfail : ℝ :=128*(2*κ+7)
  let C : ℝ :=Cdim+4*Cgeom+Cnum+Cfail
  have hCdim : 0≤ Cdim :=by dsimp [Cdim]; positivity
  have hCgeom : 0≤ Cgeom :=by dsimp [Cgeom]; positivity
  have hCnum : 0≤ Cnum :=by dsimp [Cnum]; positivity
  have hCfail : 0≤ Cfail :=by dsimp [Cfail]; positivity
  have hCd : Cdim≤ C :=
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hCgeom)).trans
      (le_add_of_nonneg_right hCnum)).trans (le_add_of_nonneg_right hCfail)
  have hCg : 4*Cgeom≤ C :=
    ((le_add_of_nonneg_left hCdim).trans (le_add_of_nonneg_right hCnum)).trans
      (le_add_of_nonneg_right hCfail)
  have hCn : Cnum≤ C :=
    (le_add_of_nonneg_left (add_nonneg hCdim (mul_nonneg (by norm_num) hCgeom))).trans
      (le_add_of_nonneg_right hCfail)
  have hCf : Cfail≤ C :=le_add_of_nonneg_left
    (add_nonneg (add_nonneg hCdim (mul_nonneg (by norm_num) hCgeom)) hCnum)
  have hs :=(((isLittleO_log_rpow_rpow_atTop (300 : ℝ)
    (by norm_num : (0 : ℝ)<1/32)).const_mul_left C).comp_tendsto
      tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ(d : ℕ) in atTop,1≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hbudget
  have hdR : (0 : ℝ)< d :=by exact_mod_cast (show 0< d by omega)
  have hd1 : (1 : ℝ)≤ d :=by exact_mod_cast hd
  have hlog : 0≤ Real.log (d : ℝ) :=by linarith only [hl]
  have hmaster : C*Real.log (d : ℝ)^300≤(d : ℝ)^(1/32 : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,Real.rpow_ofNat,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hdR.le _)] using hs)
  have hpowerD : (d : ℝ)^(1/32 : ℝ)≤(d : ℝ) :=by
    calc
      _ ≤ (d : ℝ)^(1 : ℝ) :=Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      _ = _ :=Real.rpow_one _
  have hpowerD3 : (d : ℝ)^(1/32 : ℝ)≤(d : ℝ)^3 :=by
    apply hpowerD.trans
    calc
      _ = (d : ℝ)*1 :=by ring
      _ ≤ (d : ℝ)*(d : ℝ)^2 :=mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) hdR.le
      _ = _ :=by ring
  have hcap :=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ)≤ Real.log (d : ℝ) :=by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith only [hbudget,Nat.cast_nonneg N (α:=ℝ)]
  have hL300 : Real.log (d : ℝ)≤ Real.log (d : ℝ)^300 :=
    (by simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1≤300))
  have hW : (Dv+3*(mpLongInverseCap κ d N+2) : ℝ)≤(3*κ+13)*Real.log (d : ℝ) :=by
    nlinarith only [hDv,hcap,hl]
  have hW1 : ((Dv+3*(mpLongInverseCap κ d N+2)+1 : ℕ) : ℝ)≤ Cdim*Real.log (d : ℝ) :=by
    push_cast
    dsimp [Cdim]
    nlinarith only [hW,hl]
  have hdimension : Dv+3*(mpLongInverseCap κ d N+2)+1≤ d :=by
    exact_mod_cast hW1.trans ((mul_le_mul_of_nonneg_left hL300 hCdim).trans
      ((mul_le_mul_of_nonneg_right hCd (pow_nonneg hlog 300)).trans (hmaster.trans hpowerD)))
  have hR : (128*(Dv+mpLongInverseCap κ d N+2)+1 : ℝ)≤
      (128*(κ+5)+1)*Real.log (d : ℝ) :=by
    nlinarith only [hDv,hcap,hl]
  have hbase : (fixedWordCoreBase (128*(Dv+mpLongInverseCap κ d N+2)) : ℝ)≤
      Cgeom*Real.log (d : ℝ)^300 :=by
    unfold fixedWordCoreBase
    push_cast
    calc
      _ ≤ 2*(500*((128*(κ+5)+1)*Real.log (d : ℝ)))^300 :=by gcongr
      _ = _ :=by
        dsimp [Cgeom]
        rw [show 500*((128*(κ+5)+1)*Real.log (d : ℝ))=
          (500*(128*(κ+5)+1))*Real.log (d : ℝ) by ring,mul_pow]
        simp only [mul_assoc]
  have hsmall : 2*(fixedWordCoreBase (128*(Dv+mpLongInverseCap κ d N+2)) : ℝ)/(d : ℝ)≤1/2 :=by
    apply (div_le_iff₀ hdR).mpr
    have hh : 4*Cgeom*Real.log (d : ℝ)^300≤(d : ℝ) :=
      (mul_le_mul_of_nonneg_right hCg (pow_nonneg hlog 300)).trans (hmaster.trans hpowerD)
    calc
      _ ≤ 2*(Cgeom*Real.log (d : ℝ)^300) :=mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = (1/2 : ℝ)*(4*Cgeom*Real.log (d : ℝ)^300) :=by
        simp only [←mul_assoc,show (1/2 : ℝ)*4=2 by norm_num]
      _ ≤ _ :=mul_le_mul_of_nonneg_left hh (by norm_num)
  have hcap1 : (mpLongInverseCap κ d N+1 : ℝ)≤(κ+3)*Real.log (d : ℝ) :=by
    nlinarith only [hcap,hl]
  have hnum : 2304*primitiveFrobConstant^2*(mpLongInverseCap κ d N+1 : ℝ)^4≤
      Cnum*Real.log (d : ℝ)^4 :=by
    calc
      _ ≤ 2304*primitiveFrobConstant^2*((κ+3)*Real.log (d : ℝ))^4 :=by gcongr
      _ = _ :=by dsimp [Cnum]; rw [mul_pow]; ring
  have hprimitive : 2304*primitiveFrobConstant^2*(mpLongInverseCap κ d N+1 : ℝ)^4≤
      (d : ℝ)^(1/32 : ℝ) :=by
    have hpow : Real.log (d : ℝ)^4≤ Real.log (d : ℝ)^300 :=pow_le_pow_right₀ hl (by decide)
    exact hnum.trans ((mul_le_mul_of_nonneg_left hpow hCnum).trans
      ((mul_le_mul_of_nonneg_right hCn (pow_nonneg hlog 300)).trans hmaster))
  have hfailure : 128*(2*(mpLongInverseCap κ d N : ℝ)+3)≤(d : ℝ)^3 :=by
    have hlin : 128*(2*(mpLongInverseCap κ d N : ℝ)+3)≤ Cfail*Real.log (d : ℝ) :=by
      dsimp [Cfail]
      nlinarith only [hcap,hl]
    exact hlin.trans ((mul_le_mul_of_nonneg_left hL300 hCfail).trans
      ((mul_le_mul_of_nonneg_right hCf (pow_nonneg hlog 300)).trans (hmaster.trans hpowerD3)))
  have hsourceunion : (2*(mpLongInverseCap κ d N : ℝ)+3)/(d : ℝ)^5≤1/(128*(d : ℝ)^2) :=by
    have hm :=mul_le_mul_of_nonneg_right hfailure (sq_nonneg (d : ℝ))
    apply (div_le_div_iff₀ (pow_pos hdR 5) (by positivity : 0<128*(d : ℝ)^2)).mpr
    nlinarith only [hm]
  exact ⟨by omega,hdimension,hsmall,hprimitive,hsourceunion⟩

end EllipsoidFitting.Graph.FreshBoundaryMetadata

end

/-! ## `boundary_unrestricted_probability` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied VerticalRepeatedRowSplit H2Covariance FreshBoundaryEntryProbability
  FreshBoundaryLinearProbability CompressedLiftGram
variable {d m : ℕ}

private theorem depth_bound {T n : ℕ} (hn : n≤ T) :
    ∀r, boundarySourceDepth n=some r → r≤ T := by
  cases n with
  | zero => intro r h; cases h
  | succ n =>
    intro r h
    have he : n=r := Option.some.inj h
    omega

private theorem stem_interior (n : ℕ) (τ : FramedShape) :
    (FramedShape.stem n τ).interior=τ.interior+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FramedShape.stem n τ).interior+2=τ.interior+2*(n+1)
    omega

private theorem depth_room {T Dv : ℕ} (H : FramedCombination)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount≤ Dv)
    (hdim : Dv+3*(T+2)+1≤ d) {n : ℕ} (hn : n≤ T) :
    ∀τ ∈ H.support, (sourceShape (boundarySourceDepth n) τ).interior+3≤ d := by
  intro τ hτ
  have hs := hsize τ hτ
  change τ.squares+(τ.interior+2)≤ Dv at hs
  cases n with
  | zero => change τ.interior+3≤ d; omega
  | succ n =>
    change (FramedShape.stem n τ.wrap).interior+3≤ d
    rw [stem_interior]
    change τ.interior+2+2*n+3≤ d
    omega

/-- Complete initial/later unrestricted boundary forcing has a proved
failure bound. The only remaining boundary term is its explicit used-row
subtraction; no independence of any source and covariance is assumed. -/
theorem unrestrictedBoundaryPairRawResponse_coarse_failure_le {T Dv : ℕ} (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support, τ.toShape.vertexCount≤ Dv)
    {A gamma : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hgamma : 1/4≤ gamma) (hgamma1 : gamma≤3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2=gamma/2)
    (hdim : Dv+3*(T+2)+1≤ d)
    (hsmall : (2*(OriginalEstimatesProof.CorePhysical.fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2)
    (hnumeric : 2304*primitiveFrobConstant^2*(T+1 : ℝ)^4≤(d : ℝ)^(1/32 : ℝ)) :
    gaussianSample d m {v | QFBound (offdiagGram v-(1+gamma) • (1 : Mat m))
        (2*Real.sqrt gamma*(1001/1000 : ℝ)) ∧
      ¬QFBound (unrestrictedBoundaryPairRawResponse H v gamma T)
        (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} ≤
      gaussianSample d m {v | ¬offdiagEntryGood v} +
      gaussianSample d m {v | ¬normalizedColumnGood v} +
      ENNReal.ofReal ((2*(T : ℝ)+3)/(d : ℝ)^5) := by
  let F : ℝ := 4*(A*4^Dv)
  let C : Set (Fin m → Fin d → ℝ) := {v | ¬offdiagEntryGood v}
  let L : Set (Fin m → Fin d → ℝ) := {v | ¬normalizedColumnGood v}
  let I : Set (Fin m → Fin d → ℝ) := {v | F^2*(d : ℝ)^(35/32 : ℝ)<
    frobInner (evaluateFramed v H) (evaluateFramed v H)}
  let S : Set (Fin m → Fin d → ℝ) := ⋃j : Fin (T+1), {v | F^2*(d : ℝ)^(35/32 : ℝ)<
    frobInner (evaluateFramed v (sourceMap H (some j.val)))
      (evaluateFramed v (sourceMap H (some j.val)))}
  let W : Set (Fin m → Fin d → ℝ) := ⋃j : Fin (T+1), {v | F^2*(d : ℝ)^(35/32 : ℝ)<
    frobInner (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth j.val)) (boundarySourceDepth j.val)))
      (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth j.val)) (boundarySourceDepth j.val)))}
  have hi : gaussianSample d m I≤ ENNReal.ofReal (1/(d : ℝ)^5) := by
    simpa only [I, F, sourceMap_none] using sourceMap_frob_gate_failure_le hd H hH hsize hA hL1
      (by linarith : 0≤ gamma) hgamma1 hcal hsmall none (by intro r h; cases h)
  have hs : gaussianSample d m S≤ ENNReal.ofReal ((T+1 : ℝ)/(d : ℝ)^5) := by
    have hp (j : Fin (T+1)) : gaussianSample d m {v | F^2*(d : ℝ)^(35/32 : ℝ)<
        frobInner (evaluateFramed v (sourceMap H (some j.val)))
          (evaluateFramed v (sourceMap H (some j.val)))} ≤ ENNReal.ofReal (1/(d : ℝ)^5) := by
      exact sourceMap_frob_gate_failure_le hd H hH hsize hA hL1
        (by linarith : 0≤ gamma) hgamma1 hcal hsmall (some j.val)
        (by intro r h; have he := Option.some.inj h; omega)
    apply (measure_iUnion_fintype_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => hp j)).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    congr 1
    push_cast
    ring
  have hw : gaussianSample d m W≤ ENNReal.ofReal ((T+1 : ℝ)/(d : ℝ)^5) := by
    have hp (j : Fin (T+1)) : gaussianSample d m {v | F^2*(d : ℝ)^(35/32 : ℝ)<
        frobInner (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth j.val)) (boundarySourceDepth j.val)))
          (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth j.val)) (boundarySourceDepth j.val)))} ≤
        ENNReal.ofReal (1/(d : ℝ)^5) := by
      exact rootBoundaryWeightedSource_frob_gate_failure_le hd H hH hsize hA hL1
        (by linarith : 0≤ gamma) hgamma1 hcal hsmall (boundarySourceDepth j.val)
        (depth_bound (by omega : j.val≤ T)) (depth_room H hsize hdim (by omega : j.val≤ T))
    apply (measure_iUnion_fintype_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => hp j)).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    congr 1
    push_cast
    ring
  have hsub : {v : Fin m → Fin d → ℝ | QFBound (offdiagGram v-(1+gamma) • (1 : Mat m))
        (2*Real.sqrt gamma*(1001/1000 : ℝ)) ∧
      ¬QFBound (unrestrictedBoundaryPairRawResponse H v gamma T)
        (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} ⊆ C ∪ (L ∪ (I ∪ (S ∪ W))) := by
    rintro v ⟨hG, hbad⟩
    by_cases hc : offdiagEntryGood v
    · by_cases hl : normalizedColumnGood v
      · by_cases hvI : v∈I
        · exact Or.inr (Or.inr (Or.inl hvI))
        · by_cases hvS : v∈S
          · exact Or.inr (Or.inr (Or.inr (Or.inl hvS)))
          · by_cases hvW : v∈W
            · exact Or.inr (Or.inr (Or.inr (Or.inr hvW)))
            · have hig : frobInner (evaluateFramed v H) (evaluateFramed v H)≤ F^2*(d : ℝ)^(35/32 : ℝ) := le_of_not_gt hvI
              have hsg (n : ℕ) (hn : n≤ T) :
                  frobInner (evaluateFramed v (sourceMap H (some n)))
                    (evaluateFramed v (sourceMap H (some n)))≤ F^2*(d : ℝ)^(35/32 : ℝ) := by
                apply le_of_not_gt
                intro hb
                exact hvS (Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, hb⟩)
              have hwg (n : ℕ) (hn : n≤ T) : frobInner
                  (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))
                  (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))≤
                  F^2*(d : ℝ)^(35/32 : ℝ) := by
                apply le_of_not_gt
                intro hb
                exact hvW (Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, hb⟩)
              apply (hbad ?_).elim
              apply QFBound_of_frobInner_self_le (unrestrictedBoundaryPairRawResponse_isSymm H v gamma T)
                (by positivity)
              exact unrestrictedBoundaryPairRawResponse_coarse_on_gates hd H v (by positivity : 0≤ A*4^Dv)
                hgamma hgamma1 hG hc hl T hig hsg hwg hnumeric
      · exact Or.inr (Or.inl hl)
    · exact Or.inl hc
  have hm := (measure_mono hsub).trans ((measure_union_le C (L ∪ (I ∪ (S ∪ W)))).trans
    (add_le_add le_rfl ((measure_union_le L (I ∪ (S ∪ W))).trans
      (add_le_add le_rfl ((measure_union_le I (S ∪ W)).trans (add_le_add hi
        ((measure_union_le S W).trans (add_le_add hs hw))))))))
  have he : ENNReal.ofReal (1/(d : ℝ)^5) +
      (ENNReal.ofReal ((T+1 : ℝ)/(d : ℝ)^5)+ENNReal.ofReal ((T+1 : ℝ)/(d : ℝ)^5)) =
      ENNReal.ofReal ((2*(T : ℝ)+3)/(d : ℝ)^5) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [he, ←add_assoc] using hm

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_eventual` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof CompressedLiftGram VerticalCoarseEnvelope MPInverse
  FreshBoundaryEntryProbability FreshBoundaryLinearProbability FreshBoundaryMetadata

/-- The whole actual unrestricted boundary-pair initial/later forcing
and its true primitive are bounded at the original source budget. The
literal used-row subtraction remains separate. -/
theorem eventually_unrestrictedBoundaryPairRawResponse_failure_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (unrestrictedBoundaryPairRawResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata κ hκ,
    eventually_gaussianSample_offdiagEntryGood_failure_small 256 (by norm_num),
    eventually_gaussianSample_normalizedColumnGood_failure_small 256 (by norm_num)]
    with d hd hcov hlinear H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos, hdim, hsmall, hprimitive, hsource⟩ := hd N Dv hbudget
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith only [hcal, hγ1]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr |>.trans_eq (one_mul _)
  have hcoarse := unrestrictedBoundaryPairRawResponse_coarse_failure_le hdpos H hH.1 hH.2.1
    hA hH.2.2 hγ hγ1 hcal hdim hsmall hprimitive
  have hradius : A*4^Dv*(d : ℝ)^(-3/8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (unrestrictedBoundaryPairRawResponse H v γ (mpLongInverseCap κ d N))
        (rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N)} ⊆
    {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (unrestrictedBoundaryPairRawResponse H v γ (mpLongInverseCap κ d N))
        (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} := by
    intro v hv
    exact ⟨hv.1, fun hh => hv.2 (hh.mono hradius)⟩
  have htotal := (measure_mono (μ := gaussianSample d m) hsub).trans
    (hcoarse.trans (add_le_add (add_le_add (hcov m hm) (hlinear m hm))
      (ENNReal.ofReal_le_ofReal hsource)))
  have hsum : (ENNReal.ofReal (1/(256*(d : ℝ)^2)) +
      ENNReal.ofReal (1/(256*(d : ℝ)^2))) + ENNReal.ofReal (1/(128*(d : ℝ)^2)) =
      ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hdR.ne']
    ring
  simpa only [hsum] using htotal

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
