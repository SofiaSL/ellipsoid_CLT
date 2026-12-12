import roadmap.critical_mixed_leaf_fresh
import roadmap.critical_horizontal_polynomial_levels
import graph.polynomial.critical_mass
import roadmap.critical_backtrack_low

/-!
# Critical remainder backtrack

This module collects the following parts, each in its own section:

- `critical_mixed_leaf_calibrated`: An absolute second moment for the distinct-row leaf sector
- `critical_mixed_leaf_complement`: Removing the bounded distinct-row leaf term from the upper mixed test
- `critical_nonback_moment`: Long paired trees in nonbacktracking trace moments
- `critical_remainder_backtrack`: Cost moments in the finite-backtrack polynomial remainder
-/

/-! ## `critical_mixed_leaf_calibrated` -/

section

/-! # An absolute second moment for the distinct-row leaf sector

The upper retained expansion is calibrated at the full sample size. Its
variance and cost moment only decrease on moving to the one-row-deleted
sample that supplies the fresh-leaf estimate. -/

open MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Quantitative.polynomialWitness Graph.VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- For the actual upper witness the variance bound is independent of
dimension, activation degree and tree cutoff. -/
theorem dual_fresh_leaf_second_moment {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) :
    let P := witness hε hu
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, P.samplePlus d = n+2 →
      let H := source ε P.dualCoefficients P.size d
      (∫ v : Fin (n+2) → Fin d → ℝ, freshLeafScore H v ^2 ∂gaussianSample d (n+2)) ≤
        2*leafConstant*(32+16*300000000) := by
  intro P
  have hfam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs hfam,feedback_dimensions P.endpointDualAdmissible]
    with d ⟨hd,_,hc,_,hV,hM⟩ hdim
  intro n hn
  let γ := aspect d (n+1)
  let Γ := aspect d (P.samplePlus d)
  let f := retainedWith ε P.dualCoefficients P.size d
  have hg : 0≤γ := by unfold γ aspect; positivity
  have hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect; ring
  have hh : γ≤Γ := by
    unfold γ Γ aspect
    rw [hn]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    push_cast
    linarith
  have hv : leadingVariance γ f ≤ 1 := by
    apply le_trans _ hV
    change leadingVariance γ (retained _ _ _ _) ≤ leadingVariance Γ (retained _ _ _ _)
    rw [retained_leadingVariance_eq _ _ _ _ hc,retained_leadingVariance_eq _ _ _ _ hc]
    exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hh _) (sq_nonneg _))
  have hm : FiniteForcing.costMoment γ f ≤ 300000000 := by
    apply le_trans _ hM
    exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hh _) (sq_nonneg _)) (sq_nonneg _))
  apply (retained_fresh_leaf_bound hd hg hcal (P.dualCoefficients d) (degree ε d) (12*degree ε d+2)
    (P.size d) (degree ε d) hc hv).trans
  have hnle : ((n+2:ℕ):ℝ)/(d:ℝ)^2≤1 := by
    rw [div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hd))]
    rw [←hn]
    exact_mod_cast hdim.2.1
  have hnoneg : 0 ≤ ((n+2:ℕ):ℝ)/(d:ℝ)^2 := by positivity
  have hM0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ 1*(2*leafConstant)*(32+16*FiniteForcing.costMoment γ f) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnle (mul_nonneg (by norm_num) leafConstant_nonneg)) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) leafConstant_nonneg)
      linarith only [hm]

/-- The one-node cactus with zero stem and no children. -/
abbrev leafTree : DerivationTree := .node 0 []

/-- Isolate the distinct-row term in the actual mixed score while retaining
the complete signed horizontal expansion in all three terms. -/
theorem mixedTrace_leaf_split {d n : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) (v : Fin (n+1) → Fin d → ℝ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    CriticalGram.mixedTrace f v K =
      f leafTree * freshLeafScore H v +
      f leafTree * ∑ r, frobInner (leafRow (v r)) (evaluateFramed v H -
        evaluateFramed (RemainingScaffold.FreshQuadraticGate.deleteRow r v) H) +
      frobInner (evaluate v (f.erase leafTree)) (evaluateFramed v H) := by
  intro H
  have ht : Cactus.encode leafTree = FramedShape.leaf := by rw [Cactus.encode]; rfl
  have he := congrArg (evaluate v) (Finsupp.single_add_erase leafTree f)
  rw [map_add] at he
  have hh : evaluate v (Finsupp.single leafTree (f leafTree)) =
      f leafTree • FramedShape.leaf.toShape.matrix v := by
    simp only [evaluate,Finsupp.linearCombination_single,ht]
  rw [hh] at he
  rw [←CriticalGram.mixed_eq]
  change frobInner (evaluate v f) (evaluateFramed v H) = _
  rw [←he,frobInner_add_left,frobInner_smul_left,leaf_pair_split,mul_add]

/-- Absolute second-moment bound for the actual coefficient-weighted
distinct-row summand in the calibrated mixed score. -/
theorem dual_weighted_fresh_leaf_second_moment {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) :
    let P := witness hε hu
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, P.samplePlus d = n+2 →
      let f := retainedWith ε P.dualCoefficients P.size d
      let H := source ε P.dualCoefficients P.size d
      (∫ v : Fin (n+2) → Fin d → ℝ, (f leafTree * freshLeafScore H v)^2 ∂gaussianSample d (n+2)) ≤
        4*(2*leafConstant*(32+16*300000000)) := by
  intro P
  have hfam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  filter_upwards [dual_fresh_leaf_second_moment hε hu hs,calibrated_backtrack_inputs hε hu hs hfam,
    feedback_dimensions P.endpointDualAdmissible] with d hleaf ⟨hd,_,hc,_,hv,_⟩ hdim
  intro n hn
  let f := retainedWith ε P.dualCoefficients P.size d
  let γ := aspect d (P.samplePlus d)
  have hγ : 1/4 ≤ γ := by
    unfold γ aspect
    rw [le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hd))]
    linarith only [hdim.1]
  have hγ0 : 0≤γ := le_trans (by norm_num) hγ
  have hsq : (f leafTree)^2 ≤ 4 := by
    by_cases h : leafTree ∈ f.support
    · have hm : orderedMass γ f ≤ 1 := by
        change leadingVariance γ (retained (P.dualCoefficients d) (degree ε d) (12*degree ε d+2) (P.size d)) ≤ 1 at hv
        rwa [retained_leadingVariance_eq _ _ _ _ hc] at hv
      have hterm : γ^leafTree.cost*(f leafTree)^2 ≤ orderedMass γ f :=
        Finset.single_le_sum (f:=fun t => γ^t.cost*(f t)^2) (fun _ _ => by positivity) h
      have hcost : leafTree.cost=1 := by simp [leafTree]
      rw [hcost,pow_one] at hterm
      nlinarith only [hterm,hm,mul_le_mul_of_nonneg_right hγ (sq_nonneg (f leafTree))]
    · have hz : f leafTree=0 := Finsupp.notMem_support_iff.mp h
      norm_num [hz]
  simp only [mul_pow,integral_const_mul]
  apply mul_le_mul hsq (hleaf n hn) (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

end EllipsoidFitting.Roadmap.MixedLeaf

end

/-! ## `critical_mixed_leaf_complement` -/

section

/-! # Removing the bounded distinct-row leaf term from the upper mixed test -/

open MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate Quantitative.polynomialWitness
open private freshTest_poly from roadmap.critical_mixed_leaf_fresh

/-- Contribution from the leaf against the horizontal labelings which share
its physical row. -/
noncomputable def sharedLeaf {d : ℕ} (H : FramedCombination) :
    {m : ℕ} → (Fin m → Fin d → ℝ) → ℝ
  | 0, _ => 0
  | n+1, v => ∑ r : Fin (n+1), frobInner (leafRow (v r))
      (evaluateFramed v H-evaluateFramed (deleteRow r v) H)

/-- Signed remainder after deleting the distinct-row leaf. The first term
retains the shared-row leaf; the second term retains every other head. -/
noncomputable def leafComplement {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
  f leafTree * sharedLeaf H v + frobInner (evaluate v (f.erase leafTree)) (evaluateFramed v H)

theorem mixedTrace_leaf_complement {d n : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin (n+1) → Fin d → ℝ) :
    CriticalGram.mixedTrace f v K =
      f leafTree * freshLeafScore (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) v +
        leafComplement f K v := by
  rw [mixedTrace_leaf_split]
  exact add_assoc ..

private theorem clipped_complement {d n : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let μ := gaussianSample d (n+1)
    (∫ v,min (CriticalGram.mixedTrace f v K ^2) ((d:ℝ)^2) ∂μ) ≤
      2*(∫ v,min (leafComplement f K v ^2) ((d:ℝ)^2) ∂μ) +
      2*(∫ v,(f leafTree * freshLeafScore H v)^2 ∂μ) := by
  intro H μ
  let X := fun v : Fin (n+1) → Fin d → ℝ => CriticalGram.mixedTrace f v K
  let Y := fun v : Fin (n+1) → Fin d → ℝ => f leafTree * freshLeafScore H v
  let R := fun v : Fin (n+1) → Fin d → ℝ => leafComplement f K v
  have hX : IsPolyFn X := CriticalGram.score_poly f K .mixed
  have hY : IsPolyFn Y := (IsPolyFn.sum Finset.univ (fun r _ =>
    freshTest_poly r _ (fun i j => evaluateFramed_isPolyFn H i j))).smul _
  have hsum (v) : X v = Y v + R v := mixedTrace_leaf_complement f K v
  have hR : IsPolyFn R := by
    have he : R = fun v => X v + (-1)*Y v := funext fun v => by rw [hsum]; ring
    rw [he]
    exact hX.add (hY.smul _)
  let T := (d:ℝ)^2
  have hi (Z : (Fin (n+1) → Fin d → ℝ) → ℝ) (hz : IsPolyFn Z) :
      Integrable (fun v => min (Z v^2) T) μ :=
    ((hz.pow 2).integrable).inf (integrable_const _)
  have h := integral_mono (hi X hX) (((hi R hR).const_mul 2).fun_add ((hY.pow 2).integrable.const_mul 2))
    (fun v => show min (X v^2) T ≤ 2*min (R v^2) T + 2*Y v^2 by
      by_cases hr : R v^2≤ T
      · rw [min_eq_left hr,hsum]
        exact (min_le_left ..).trans (by nlinarith only [sq_nonneg (Y v-R v)])
      · rw [min_eq_right (le_of_not_ge hr)]
        exact (min_le_right ..).trans (by dsimp only [T]; nlinarith only [sq_nonneg (d:ℝ),sq_nonneg (Y v)]))
  change (∫ v,min (X v^2) T ∂μ) ≤ ∫ v,2*min (R v^2) T+2*Y v^2 ∂μ at h
  rw [integral_add ((hi R hR).const_mul 2) ((hY.pow 2).integrable.const_mul 2),integral_const_mul,
    integral_const_mul] at h
  exact h

/-- Calibrated signed complement of the bounded distinct-row leaf term. -/
noncomputable def dualLeafComplement {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (d : ℕ)
    (v : Fin ((witness hε hu).samplePlus d) → Fin d → ℝ) : ℝ :=
  let P := witness hε hu
  leafComplement (retainedWith ε P.dualCoefficients P.size d) (degree ε d) v

/-- A quarter of the original clipped second-moment budget for the signed
complement implies the full calibrated mixed test at the same exponent. -/
theorem mixed_collision_trace_moment_of_leaf_complement {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hs : ε≤1/4) (hR : ∀ᶠ d : ℕ in atTop,
      (∫ v,min (dualLeafComplement hε hu d v ^2) ((d:ℝ)^2)
        ∂gaussianSample d ((witness hε hu).samplePlus d)) ≤ (d:ℝ)^(1+ε/2)/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .mixed) := by
  let P := witness hε hu
  let B := 4*(2*leafConstant*(32+16*300000000))
  have hl := (tendsto_rpow_atTop (by positivity : 0 < 1+ε/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hR,dual_weighted_fresh_leaf_second_moment hε hu hs,feedback_dimensions P.endpointDualAdmissible,
    hl.eventually_ge_atTop (4*B),eventually_ge_atTop (8:ℕ)] with d hr hy hm hlarge hd
  have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hm2 : 2 ≤ P.samplePlus d := by
    exact_mod_cast (show (2:ℝ) ≤ P.samplePlus d by nlinarith only [hm.1,hd8,sq_nonneg ((d:ℝ)-8)])
  obtain ⟨n,hn⟩ : ∃ n, P.samplePlus d=n+2 := ⟨P.samplePlus d-2,by omega⟩
  let f := retainedWith ε P.dualCoefficients P.size d
  let K := degree ε d
  change (∫ v,min (leafComplement f K v ^2) ((d:ℝ)^2) ∂gaussianSample d (P.samplePlus d)) ≤ _ at hr
  change (∫ v,min (CriticalGram.mixedTrace f v K ^2) ((d:ℝ)^2) ∂gaussianSample d (P.samplePlus d)) ≤ _
  rw [hn] at hr ⊢
  have hY := hy n hn
  have hy' : (∫ v : Fin (n+2) → Fin d → ℝ,(f leafTree*freshLeafScore
      (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) v)^2 ∂gaussianSample d (n+2)) ≤ B := hY
  apply (clipped_complement (d:=d) (n:=n+1) f K).trans
  change 4*B ≤ (d:ℝ)^(1+ε/2) at hlarge
  linarith only [hr,hy',hlarge]

end EllipsoidFitting.Roadmap.MixedLeaf

end

/-! ## `critical_nonback_moment` -/

section

/-! # Long paired trees in nonbacktracking trace moments

The exponential counting factor depends only on the total cost of the
unpaired trees in the selected marked quotient. This allows a polynomial
individual-tree cutoff in every even trace moment, including terms with
arbitrary bounded signed word multipliers. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

private abbrev Inputs (f : DerivationTree →₀ ℝ) (q n : ℕ) := SupportedOriginalWickInput f (2*q*(n+2))

private noncomputable def momentMarks (q n T : ℕ)
    (code : Fin (2*q) → LiteralIntervalMarkCode (n+1) (3*T+1)) :=
  rectangularEndpointMarkFamily (n:=n) (alternatingFlip q) code

/-- At deficit z, allow unpaired total cost at most L z in the quotient
chosen by the marked encoder. T is the maximum tree cost for the decoder. -/
def smallUnpaired {f : DerivationTree →₀ ℝ} {q n : ℕ} (d T L : ℕ) (X : Inputs f q n) : Prop :=
  ∃ (hd : 0< d) (z : ℕ) (hp : OrientedReferenceMarkedSurvivorProperty
    (q:=q) (n:=n) (flip:=alternatingFlip q) (d:=d) (δ:=z) (momentMarks q n T) X),
    markedSurvivorUnpairedCost (f:=f) (q:=q) (n:=n) (δ:=z) (flip:=alternatingFlip q)
      (marks:=momentMarks q n T) hd ⟨X,hp⟩ ≤ L*z

/-- Geometric summation parameter. The sole exponential factor involves the
unpaired cost per unit of deficit. -/
noncomputable def unpairedBase (q n T L : ℕ) : ℝ :=
  referenceMarkedMassConstant*((q:ℝ)+1)^16*(3*(T:ℝ)+2)^55*((n:ℝ)+3)^23*(2:ℝ)^L

private theorem unpairedBase_nonneg (q n T L : ℕ) : 0 ≤ unpairedBase q n T L := by
  have hc := zero_le_one.trans referenceMarkedMassConstant_one_le
  unfold unpairedBase
  positivity

private theorem stratum_unpaired {d m T L n q z : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (hz : q≤ z) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hT : ∀ t ∈ f.support, t.cost≤ T)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : unpairedBase q n T L/(d:ℝ)≤1/2) (C : Fin (2*q) → Bool) :
    (∑ X : Inputs f q n, @ite ℝ ((smallUnpaired d T L X ∧ signedCollisionTerm d m C X ≠ 0) ∧
      dimensionDeficit X.trees X.pattern=(z:ℤ)) (Classical.propDecidable _)
      (supportedOriginalWickWeight d m X) 0) ≤
      (d:ℝ)*(unpairedBase q n T L/(d:ℝ))^q*(1/2:ℝ)^(z-q) := by
  classical
  let M := OrientedReferenceMarkedSurvivorInput f q n d z (flip:=alternatingFlip q) (momentMarks q n T)
  let : Fintype M := orientedReferenceMarkedSurvivorInputFintype _ _ _ _ _ (flip:=alternatingFlip q) _
  let U := min (28*T*z) (L*z)
  let Q := fun X : Inputs f q n => ∃ hp : OrientedReferenceMarkedSurvivorProperty
    (q:=q) (n:=n) (flip:=alternatingFlip q) (d:=d) (δ:=z) (momentMarks q n T) X,
    markedSurvivorUnpairedCost (f:=f) (q:=q) (n:=n) (δ:=z) (flip:=alternatingFlip q) (marks:=momentMarks q n T) hd ⟨X,hp⟩ ≤ U
  let A := {X : M // markedSurvivorUnpairedCost hd X ≤ U}
  have hmono (X : Inputs f q n) (h : (smallUnpaired d T L X ∧ signedCollisionTerm d m C X ≠ 0) ∧
      dimensionDeficit X.trees X.pattern = (z:ℤ)) : Q X := by
    obtain ⟨_,z',hp,hc⟩ := h.1.1
    have he : z'=z := by exact_mod_cast hp.deficit.symm.trans h.2
    subst z'
    exact ⟨hp, Nat.le_min.mpr ⟨markedSurvivorUnpairedCost_le hd ⟨X,hp⟩ hT,hc⟩⟩
  let E : {X // Q X} ≃ A :=
    { toFun := fun X => ⟨⟨X.val,Classical.choose X.property⟩,Classical.choose_spec X.property⟩
      invFun := fun Y => ⟨Y.val.val,Y.val.property,Y.property⟩
      left_inv := by intro X; rfl
      right_inv := by intro Y; rfl }
  have vertex (t : DerivationTree) (ht : t ∈ f.support) : (Cactus.encode t).toShape.vertexCount ≤ 3*T+1 := by
    rw [Cactus.encode_vertexCount]
    have := hT t ht
    omega
  have hm := orientedReferenceLiteralMarkedSurvivor_mass_le_unpaired_cost (q:=q) (n:=n) (T:=T)
    (Dv:=3*T+1) (U:=U) (flip:=alternatingFlip q) hd hf hq hz (by omega) (by omega : n+1 ≤ n+2)
    (Nat.min_le_left _ _) vertex hT (.node 0 []) hcal hg hu hV (momentMarks q n T)
  have hsum := Fintype.sum_equiv E (fun X => supportedOriginalWickWeight d m X.val)
    (fun Y => supportedOriginalWickWeight d m Y.val.val) (fun _ => rfl)
  apply ((supportedWick_ite_sum_le_property _ Q hmono).trans (hsum.le.trans hm)).trans
  have hqpow : ((q:ℝ)+1)^(4*q+10*(z-q)+6) ≤ ((q:ℝ)+1)^(16*z) :=
    pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) q]) (by omega)
  have vcast : ((3*T+1:ℕ):ℝ)+1 = 3*(T:ℝ)+2 := by push_cast; ring
  have hnon := div_nonneg (unpairedBase_nonneg q n T L) (Nat.cast_nonneg d)
  rw [vcast]
  calc _ ≤ (d:ℝ)*referenceMarkedMassConstant^z*(3*(T:ℝ)+2)^(55*z)*
              ((n:ℝ)+3)^(23*z)*((q:ℝ)+1)^(16*z)*(2:ℝ)^(L*z)/(d:ℝ)^z := by
             have hc := zero_le_one.trans referenceMarkedMassConstant_one_le
             have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show U≤ L*z from Nat.min_le_right _ _)
             gcongr
       _ = (d:ℝ)*(unpairedBase q n T L/(d:ℝ))^z := by
             simp only [unpairedBase,div_pow,mul_pow,pow_mul]; ring
       _ = ((d:ℝ)*(unpairedBase q n T L/(d:ℝ))^q)*(unpairedBase q n T L/(d:ℝ))^(z-q) := by
             rw [mul_assoc,←pow_add,Nat.add_sub_of_le hz]
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hbase _) (by positivity)

/-- Absolute mass of the short-unpaired sector at any trace order. A mask can
remove any additional diagrams before taking the sum. -/
theorem smallUnpaired_sector_mass {d m T L n q : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hT : ∀ t ∈ f.support, t.cost≤ T)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : unpairedBase q n T L/(d:ℝ)≤1/2) (C : Fin (2*q) → Bool) :
    (∑ X : Inputs f q n, if smallUnpaired d T L X then |signedCollisionTerm d m C X| else 0) ≤
      2*((d:ℝ)*(unpairedBase q n T L/(d:ℝ))^q) := by
  let P := fun X : Inputs f q n => smallUnpaired d T L X ∧ signedCollisionTerm d m C X ≠ 0
  have hP (X) (hx : P X) : 0 ≤ dimensionDeficit X.trees X.pattern ∧ q ≤ (dimensionDeficit X.trees X.pattern).toNat := by
    have := deficit_of_nonzero hd f C X hx.2
    omega
  have hm := supportedWick_property_mass_eq_deficit_partition (d:=d) (m:=m) hT P hP
  apply le_trans _ (hm.le.trans ?_)
  · apply Finset.sum_le_sum
    intro X _
    by_cases ha : smallUnpaired d T L X <;> by_cases hb : signedCollisionTerm d m C X = 0 <;>
      simp only [P,ha,hb,ne_eq,not_true_eq_false,and_false,true_and,false_and,not_false_eq_true,ite_true,ite_false,abs_zero] <;> first | exact le_rfl | exact signedCollisionTerm_abs_le f C X
  apply finite_low_excess_mass_le (mul_nonneg (Nat.cast_nonneg d)
    (pow_nonneg (div_nonneg (unpairedBase_nonneg q n T L) (Nat.cast_nonneg d)) q)) q _
    (fun _ hz => (Finset.mem_Ico.mp hz).1)
  intro z hz
  apply le_trans _ (stratum_unpaired hd hq (Finset.mem_Ico.mp hz).1 f hf hT hcal hg hu hV hbase C)
  apply Finset.sum_le_sum
  intro X _
  split_ifs <;> exact le_rfl

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_remainder_backtrack` -/

section

/-! # Cost moments in the finite-backtrack polynomial remainder

The head and the tail are averaged separately. The head pays its bounded
second cost moment, and the horizontal word pays its own second cost moment.
Each additional order of inclusion–exclusion gains a uniform label hazard.
-/

open Matrix Polynomial MeasureTheory Filter
open scoped Polynomial BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.ProperRecursion Quantitative
  Graph.OriginalEstimatesProof Graph.BipartiteShape Graph.VerticalLongFiniteCoefficients Graph.VerticalTailVariance
open private occupiedCoefficient witness_hazard from roadmap.critical_horizontal_polynomial_levels
open private wordFrame level_poly from graph.polynomial.finite_forcing
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open Quantitative.polynomialWitness

private theorem weighted_remainder {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (N n : ℕ) (hN : 2*(N+S)+1 ≤ d) :
    let f := retained b L D S
    let U := 5*(S:ℝ)*(N+S+1)/d
    let A := 25*FiniteForcing.costMoment γ f*((N:ℝ)+S+1)/(d:ℝ)^2 * U^n
    ∃ P : ℝ[X], P.natDegree ≤ n+1 ∧ ∀ k≤ N,
      |occupiedCoefficient γ f d m k-P.eval (k:ℝ)| ≤ A*((k:ℝ)+S+1) := by
  intro f U A
  choose P hP using extension_ratio_polynomial hd hdm (r:=n+1)
  let q (t : DerivationTree) := γ^t.cost*(f t)^2
  have hq t : 0≤ q t := by dsimp [q]; positivity
  let Q := ∑ t ∈ f.support, C (q t)*P t.cost
  refine ⟨Q,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t _ =>
    (Polynomial.natDegree_C_mul_le ..).trans (hP t.cost).1),?_⟩
  intro k hk
  have he := retained_covariance γ b L D S hb (fun C => finiteExtensionRatio m k (graphClassCost C) *
    finiteExtensionRatio d (2*k+1) (2*graphClassCost C))
  change occupiedCoefficient γ f d m k = ∑ t∈f.support, q t*
    (finiteExtensionRatio m k t.cost * finiteExtensionRatio d (2*k+1) (2*t.cost)) at he
  rw [he]
  simp only [Q,Polynomial.eval_finsetSum,eval_mul,eval_C,←Finset.sum_sub_distrib,←mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  let W := 25*((N:ℝ)+S+1)/(d:ℝ)^2*U^n*((k:ℝ)+S+1)
  calc _ ≤ ∑ t∈f.support, q t*(t.cost:ℝ)^2*W := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' := retained_support_cost b L D S t ht
          have hk' : (k:ℝ)≤ N := by exact_mod_cast hk
          have htR : (t.cost:ℝ)≤ S := by exact_mod_cast ht'
          have h0 := (hP t.cost).2 k (by omega)
          rw [abs_mul,abs_of_nonneg (hq t),mul_assoc (q t)]
          apply mul_le_mul_of_nonneg_left (h0.trans ?_) (hq t)
          let x := 5*(t.cost:ℝ)*((k:ℝ)+t.cost+1)/d
          have hx : 0≤ x := by dsimp [x]; positivity
          have hxU : x≤ U := by dsimp [x,U]; gcongr
          have hpair : ((k:ℝ)+t.cost+1)^2 ≤ ((N:ℝ)+S+1)*((k:ℝ)+S+1) := by
            rw [sq]; gcongr
          change x^(n+1+1) ≤ _
          rw [show n+1+1=2+n by omega,pow_add]
          apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxU n) (sq_nonneg x)).trans
          dsimp only [x,W]
          have hz := mul_le_mul_of_nonneg_right hpair
            (by dsimp [U]; positivity : 0≤25*(t.cost:ℝ)^2/(d:ℝ)^2*U^n)
          convert hz using 1 <;> ring
       _ = _ := by rw [←Finset.sum_mul]; dsimp only [A,W,q,FiniteForcing.costMoment]; ring

private theorem native_cost_energy {d m j : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (hj : 0< j) (w : FramedShape → ℝ) {A T : ℝ}
    (hw : ∀ a : Fin j → f.support, |w (wordFrame a)| ≤ A*((∑ i, ((a i).val.cost:ℝ))+T)) :
    let X (v : Fin m → Fin d → ℝ) := weightedLevel v none w (properHorizontalChain f j)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      4*d*A^2*((j:ℝ)^2*FiniteForcing.costMoment γ f+T^2) := by
  intro X
  let coeff (a : Fin j → f.support) := (∏ i, f (a i).val)*w (wordFrame a)
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  let k (a : Fin j → f.support) := ∑ i, ((a i).val.cost:ℝ)
  have hq t : 0≤ q t := by dsimp [q]; positivity
  have hm' : ∑ t, q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hm
  have hmass : (∑ a : Fin j → f.support, ∏ i, q (a i)) ≤ 1 := by
    rw [←Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun t _ => hq t)) (fun i _ => hm')
  have hcost := FiniteForcing.word_cost_energy j q (fun t => (t.val.cost:ℝ)) hq hm'
  have hcost' : (∑ t, q t * (t.val.cost:ℝ)^2) = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  rw [hcost'] at hcost
  have hsum : ∑ a : Fin j → f.support, (∏ i,q (a i))*(k a^2+T^2) ≤
      (j:ℝ)^2*FiniteForcing.costMoment γ f+T^2 := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul]
    exact add_le_add hcost (mul_le_of_le_one_left (sq_nonneg _) hmass)
  have hprod (a : Fin j → f.support) : (coeff a)^2*(2*γ^(∑ i,(a i).val.cost)) ≤
      4*A^2*((∏ i,q (a i))*(k a^2+T^2)) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
    rw [sq_abs,mul_pow] at hh
    change (w (wordFrame a))^2 ≤ A^2*(k a+T)^2 at hh
    have hsc : (k a+T)^2 ≤ 2*(k a^2+T^2) := by nlinarith only [sq_nonneg (k a-T)]
    have hp := mul_nonneg (sq_nonneg (∏ i, f (a i).val)) (pow_nonneg hg (∑ i,(a i).val.cost))
    simp only [coeff,q,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hsc (sq_nonneg A))) hp]
  have hbound := (Finset.sum_le_sum (fun a _ => hprod a)).trans
    ((Finset.mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤4*A^2)))
  have he (v) (i l : Fin d) : X v i l = ∑ a, coeff a*(wordFrame a).toShape.matrix v i l := by
    simp only [X,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,frameOf,Option.elim_none,coeff,wordFrame,mul_assoc]
  have hi (i l : Fin d) := ((level_poly (m:=m) none w (properHorizontalChain f j) i l).pow 2).integrable
  have hE : (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) =
      ∑ i, ∑ l, ∫ v, (X v i l)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => hi i l)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun l _ => hi i l
  rw [hE]
  simp_rw [he]
  have h := (div_le_iff₀ (by exact_mod_cast hd : 0<(d:ℝ))).mp
    ((TerminalChain.arbitrary_word_second_moment hd hg hcal f hf hj coeff).trans hbound)
  exact h.trans_eq (by ring)

/-- The leading two powers of the exclusion hazard are charged to a second
child-cost moment at the head and a second word-cost moment in the tail. -/
theorem cost_polynomial_energy {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (b : ℕ → ℝ) (L D S J n : ℕ) (hb : b 1=0)
    (hJ : 2*(J*S+S)+1 ≤ d) :
    let f := retained b L D S
    let M := FiniteForcing.costMoment γ f
    let U := 5*(S:ℝ)*((J*S:ℕ)+S+1)/d
    let A := 25*M*((J*S:ℕ)+S+1)/(d:ℝ)^2 * U^n
    leadingVariance γ f ≤ 1 → ∃ P : ℝ[X], P.natDegree ≤ n+1 ∧
      (∀ k≤ J*S, |occupiedCoefficient γ f d m k-1-P.eval (k:ℝ)| ≤ A*((k:ℝ)+S+1)) ∧
      ∀ j, 0< j → j≤ J →
        (∫ v : Fin m → Fin d → ℝ,
          let X := backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v
          frobInner X X ∂gaussianSample d m) ≤ 4*d*A^2*((j:ℝ)^2*M+(S+1:ℝ)^2) := by
  intro f M U A hu
  obtain ⟨P,hP,hp⟩ := weighted_remainder hd hdm hg b L D S hb (J*S) n hJ
  refine ⟨P-1,(Polynomial.natDegree_sub_le ..).trans (max_le hP (by simp)),?_,?_⟩
  · intro k hk
    simpa only [eval_sub,eval_one,sub_sub_sub_cancel_right] using hp k hk
  intro j hj hj'
  let w (τ : FramedShape) := normTailCoefficient γ f τ d m - P.eval (τ.toShape.squares:ℝ)
  have hw (a : Fin j → f.support) : |w (wordFrame a)| ≤ A*((∑ i, ((a i).val.cost:ℝ))+(S+1:ℝ)) := by
    let k := ∑ i, (a i).val.cost
    obtain ⟨_,_,_,h₁,h₂⟩ := TerminalChain.word_fourier_geometry hj a
    change (wordFrame a).toShape.squares=k at h₁
    change (wordFrame a).toShape.circles=2*k+1 at h₂
    have hk : k≤ J*S := by
      calc k ≤ ∑ _i : Fin j, S := Finset.sum_le_sum fun i _ => retained_support_cost b L D S _ (a i).property
           _ = j*S := by simp
           _ ≤ _ := Nat.mul_le_mul_right _ hj'
    have eqW : normTailCoefficient γ f (wordFrame a) d m = occupiedCoefficient γ f d m k := by
      unfold normTailCoefficient classBacktrackRatio occupiedCoefficient
      rw [h₁,h₂]
    simpa only [w,eqW,h₁,k,Nat.cast_sum,add_assoc,A,M,U] using hp k hk
  have he := native_cost_energy hd hg hcal.le f (retained_support_proper b L D S hb)
    ((retained_leadingVariance_eq b L D S hb γ).symm.le.trans hu) hj w hw
  have hX (v : Fin m → Fin d → ℝ) : backtrackNormCorrection f (j+1) v-costWeightedLevel (P-1) f j v =
      weightedLevel v none w (properHorizontalChain f j) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [backtrackNormCorrection_firstTail hd (hd.trans_le hdm) hcal]
    simp only [costWeightedLevel,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      frameOf,Option.elim_none,smul_smul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [←sub_smul]
    congr 1
    simp only [w,eval_sub,eval_one]
    ring
  simp_rw [hX]
  exact he

private theorem witness_cubic_room {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, (10:ℝ)^30*(degree ε d:ℝ)^3 ≤ (d:ℝ)^(1/2:ℝ) := by
  have hp := ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*(10:ℝ)^30)
  filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with d hp hd
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 3
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  rw [mul_pow,cube_rpow hd'.le] at hh
  calc _ ≤ (8*(10:ℝ)^30)*(d:ℝ)^(1/2-ε) :=
          (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
       _ ≤ (d:ℝ)^ε*(d:ℝ)^(1/2-ε) := mul_le_mul_of_nonneg_right hp (by positivity)
       _ = _ := by rw [←Real.rpow_add hd']; congr 1; ring

private theorem numerical_budget {K M S J d U : ℝ} (hd : 0< d) (hk : 1≤ K)
    (hM0 : 0≤ M) (hM : M≤300000000) (hS0 : 0≤ S) (hS : S ≤ 10000000*K)
    (hJ0 : 0≤ J) (hJ : J≤28*K) (hc : (10:ℝ)^30*K^3 ≤ d^(1/2:ℝ))
    (hU0 : 0≤ U) (hU : U≤ d^(-(1/2:ℝ))) (n : ℕ) :
    4*d*(25*M*(J*S+S+1)/d^2 * U^n)^2*(J^2*M+(S+1)^2) ≤ d^(-2-(n:ℝ)) := by
  have hk0 := zero_le_one.trans hk
  have hJS := mul_le_mul hJ hS hS0 (by positivity : 0≤28*K)
  have hsize : J*S+S+1 ≤ 300000000*K^2 := by
    nlinarith only [hJS,hS,hk,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hk,
      mul_le_mul_of_nonneg_right hk (zero_le_one.trans hk)]
  have hlevel : J^2*M+(S+1)^2 ≤ 110000000000000*K^2 := by
    have htree : S+1 ≤ 10000001*K := by linarith
    nlinarith only [mul_le_mul (pow_le_pow_left₀ hJ0 hJ 2) hM hM0 (sq_nonneg _),
      pow_le_pow_left₀ (by positivity : 0≤ S+1) htree 2,sq_nonneg K]
  have hnum : 4*(25*M*(J*S+S+1))^2*(J^2*M+(S+1)^2) ≤ ((10:ℝ)^30*K^3)^2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤25))
      hsize (by positivity) (by positivity)
    have h' := mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) hlevel (by positivity) (sq_nonneg _)
    nlinarith only [h',pow_nonneg hk0 6]
  have hcc := pow_le_pow_left₀ (by positivity : 0≤(10:ℝ)^30*K^3) hc 2
  rw [←Real.rpow_mul_natCast hd.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one] at hcc
  have hmain := hnum.trans hcc
  have hdecay : (U^n)^2 ≤ d^(-(n:ℝ)) := by
    have h := pow_le_pow_left₀ (pow_nonneg hU0 n) (pow_le_pow_left₀ hU0 hU n) 2
    apply h.trans_eq
    rw [←Real.rpow_mul_natCast hd.le,←Real.rpow_mul_natCast hd.le]
    congr 1; push_cast; ring
  calc _ = (4*(25*M*(J*S+S+1))^2*(J^2*M+(S+1)^2))*(U^n)^2/d^3 := by field_simp
       _ ≤ d*d^(-(n:ℝ))/d^3 := div_le_div_of_nonneg_right (mul_le_mul hmain hdecay (sq_nonneg _) hd.le) (by positivity)
       _ = _ := by
          rw [show -2-(n:ℝ) = -(n:ℝ) + -(2:ℝ) by ring,Real.rpow_add hd,Real.rpow_neg hd.le 2,Real.rpow_two]
          field_simp

private theorem small_cost_budget {M N S d U : ℝ} (hd : 0< d) (hM : 0≤ M) (hS : 1≤ S)
    (hN : 0≤ N) (hU : U=5*S*(N+S+1)/d) (hu : U≤1) (n : ℕ) :
    (25*M*(N+S+1)/d^2*U^n)*(S+2) ≤ 15*M/d := by
  have hS0 := zero_le_one.trans hS
  have hU0 : 0≤ U := hU ▸ (by positivity)
  have hbound : S+2 ≤ 3*S := by linarith
  have hcoef : 0≤25*M*(N+S+1)/d^2*U^n := by positivity
  apply (mul_le_mul_of_nonneg_left hbound hcoef).trans
  calc _ = (15*M/d)*(U*U^n) := by rw [hU]; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left (pow_nonneg hU0 n) hu).trans (pow_le_one₀ hU0 hu))

/-- Each inclusion–exclusion order beyond the affine approximation gains
one further inverse power of d in squared Frobenius energy. Both endpoint
values of the approximating polynomial are of order d⁻¹. -/
theorem calibrated_cost_polynomial_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (n : ℕ) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∃ P : ℝ[X], P.natDegree ≤ n+1 ∧
      (∀ k : ℕ, k≤1 → |P.eval (k:ℝ)| ≤ (1+27*300000000)/(d:ℝ)) ∧
      ∀ j, 0< j → j≤2*(12*degree ε d+2) →
        (∫ v : Fin (m d) → Fin d → ℝ,
          let f := retainedWith ε c S d
          let X := backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v
          frobInner X X ∂gaussianSample d (m d)) ≤ (d:ℝ)^(-2-(n:ℝ)) := by
  intro S
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_hazard hε hu,
    witness_cubic_room hε hu,(degree_tendsto hu).eventually_ge_atTop 1] with d ⟨hd,hm,hc,hv0,hv,hM⟩ ⟨hN,hU⟩ hroom hk
  let γ := aspect d (m d)
  let K := degree ε d
  let J := 2*(12*K+2)
  let f := retainedWith ε c S d
  let M := FiniteForcing.costMoment γ f
  let U := 5*(S d:ℝ)*((J*S d:ℕ)+S d+1)/d
  let A := 25*M*((J*S d:ℕ)+S d+1)/(d:ℝ)^2*U^n
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect; ring
  have hM0 : 0≤ M := Finset.sum_nonneg (fun t _ => mul_nonneg
    (mul_nonneg (pow_nonneg hg _) (sq_nonneg _)) (sq_nonneg _))
  have hSS : 1≤ S d := by
    have hh := (localizedSizeCutoff_bounds witnessCutoff_pos.le (degree ε d)).1
    change witnessCutoff*(degree ε d:ℝ)≤(S d:ℝ) at hh
    have hk' : (1:ℝ)≤ degree ε d := by exact_mod_cast hk
    exact_mod_cast ((one_le_mul_of_one_le_of_one_le (by norm_num [witnessCutoff]) hk').trans hh)
  have hSmax : (S d:ℝ) ≤ 10000000*(K:ℝ) := (witness_size_le hε hu d).trans
    (mul_le_mul_of_nonneg_right (by norm_num [witnessCutoff]) (Nat.cast_nonneg _))
  have hk' : (1:ℝ)≤ K := by exact_mod_cast hk
  have hJmax : (J:ℝ)≤28*(K:ℝ) := by dsimp [J]; push_cast; linarith only [hk']
  change U≤(d:ℝ)^(-(1/2:ℝ)) at hU
  have hU1 := hU.trans (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))
  have hU0 : 0≤ U := by dsimp [U]; positivity
  have hA0 : 0≤ A := by dsimp [A]; positivity
  have ha := small_cost_budget hd' hM0 (by exact_mod_cast hSS : (1:ℝ)≤ S d)
    (Nat.cast_nonneg (J*S d)) (rfl : U=_) hU1 n
  obtain ⟨P,hP,hval,hE⟩ := cost_polynomial_energy hd hm hg hcal (c d) K (12*K+2) (S d) J n hc hN hv
  refine ⟨P,hP,?_,?_⟩
  · intro k hk1
    have hkR : (k:ℝ)≤1 := by exact_mod_cast hk1
    have hkJ : k≤ J*S d := hk1.trans (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp [J]; omega) (by omega)))
    have hdiff := hval k hkJ
    have hcoef := coefficient_loss hd hm hg (c d) K (12*K+2) (S d) hc k (2*k+1) hv0 hv
    change |occupiedCoefficient γ f d (m d) k-1| ≤ (1+((k:ℝ)+2*((2*k+1:ℕ):ℝ)+5)*M)/d at hcoef
    change |occupiedCoefficient γ f d (m d) k-1-eval (k:ℝ) P| ≤ A*((k:ℝ)+S d+1) at hdiff
    have hdiff' := hdiff.trans ((mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)+S d+1≤ S d+2) hA0).trans ha)
    have hcoe : |occupiedCoefficient γ f d (m d) k-1| ≤ (1+12*M)/d := by
      push_cast at hcoef
      apply hcoef.trans (div_le_div_of_nonneg_right ?_ hd'.le)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hM0) _
    have htri := abs_sub_le (eval (k:ℝ) P) (occupiedCoefficient γ f d (m d) k-1) 0
    rw [sub_zero,sub_zero,abs_sub_comm (eval (k:ℝ) P)] at htri
    apply (htri.trans (add_le_add hdiff' hcoe)).trans
    rw [←add_div,div_le_div_iff_of_pos_right hd']
    change M≤300000000 at hM
    linarith
  · intro j hj hj'
    have hnum := numerical_budget hd' hk' hM0 hM (Nat.cast_nonneg _) hSmax
      (Nat.cast_nonneg _) hJmax hroom hU0 hU n
    have hJ' : (j:ℝ)≤ J := by exact_mod_cast hj'
    apply (hE j hj hj').trans
    push_cast
    dsimp only [U] at hnum
    push_cast at hnum
    apply le_trans _ hnum
    gcongr <;> first | exact le_rfl | positivity | (unfold FiniteForcing.costMoment; positivity)

private theorem poly_tail {d m j : ℕ} (hd : 0< d) (hm : 0 < m) (P : ℝ[X])
    (f : DerivationTree →₀ ℝ) {ρ E : ℝ} (hρ : 0<ρ)
    (hE : (∫ v : Fin m → Fin d → ℝ, let X := backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v
      frobInner X X ∂gaussianSample d m) ≤ E) :
    gaussianSample d m {v | ρ < ‖backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v‖} ≤
      ENNReal.ofReal (E/ρ^2) := by
  let X := fun v : Fin m → Fin d → ℝ => backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v
  have hi (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    have hcal : (m:ℝ)/(d:ℝ)^2=aspect d m/2 := by unfold aspect; ring
    simpa only [X,costWeightedLevel,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul,Matrix.add_apply,Matrix.neg_apply] using
      (backtrackNormCorrection_isPolyFn hd hm hcal f (Nat.succ_pos j) i l).add
        ((level_poly none (fun τ => P.eval (τ.toShape.squares:ℝ)) (properHorizontalChain f j) i l).smul (-1))
  have hint : Integrable (fun v => frobInner (X v) (X v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ((hi i l).pow 2).integrable
  have hmark := (hint.div_const (ρ^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | ρ < ‖X v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hρ.le (show ρ<‖X v‖ from hv).le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at hmark
  exact hmark.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg _)))

/-- An affine approximation gives inverse-linear failure per level. A
quadratic reaches inverse-square failure at the same critical operator
radius. A single polynomial serves the whole block on each witness. -/
theorem calibrated_cost_polynomial_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (n : ℕ) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∃ P : ℝ[X], P.natDegree ≤ n+1 ∧
      (∀ k : ℕ, k≤1 → |P.eval (k:ℝ)| ≤ (1+27*300000000)/(d:ℝ)) ∧
      ∀ j, 0< j → j≤2*(12*degree ε d+2) →
        let f := retainedWith ε c S d
        gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/128 <
          ‖backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^(n+1))) := by
  intro S
  have hbig := ((tendsto_rpow_atTop (by positivity : 0<2*η)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16*128^2)
  filter_upwards [calibrated_cost_polynomial_energy hε hu hs fam n,calibrated_backtrack_inputs hε hu hs fam,hbig]
    with d ⟨P,hP,hz,hE⟩ ⟨hd,hm,_⟩ hbig
  refine ⟨P,hP,hz,?_⟩
  intro j hj hJ
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  apply (poly_tail hd (hd.trans_le hm) P _ (by positivity) (hE j hj hJ)).trans (ENNReal.ofReal_le_ofReal ?_)
  change 16*128^2 ≤ (d:ℝ)^(2*η) at hbig
  rw [div_pow,←Real.rpow_mul_natCast hd'.le,div_div_eq_mul_div]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd' _) (by positivity)]
  have hid : (d:ℝ)^(-2-(n:ℝ))*128^2*(16*(d:ℝ)^(n+1)) = (16*128^2)*(d:ℝ)^(-(1:ℝ)) := by
    rw [←Real.rpow_natCast (d:ℝ) (n+1)]
    have hh := Real.rpow_add hd' (-2-(n:ℝ)) ((n+1:ℕ):ℝ)
    rw [show (-2-(n:ℝ))+((n+1:ℕ):ℝ) = -(1:ℝ) by push_cast; ring] at hh
    rw [hh]; ring
  rw [hid,one_mul]
  apply (mul_le_mul_of_nonneg_right hbig (by positivity : 0≤ (d:ℝ)^(-(1:ℝ)))).trans_eq
  rw [←Real.rpow_add hd']; congr 1; push_cast; ring

private theorem weighted_affine {d m j : ℕ} (hj : 0< j) (a b : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    costWeightedLevel (C a*X+C b) f j v =
      a • costWeightedLevel X f j v+b • horizontalRecurrenceLevel f j v := by
  rw [horizontalRecurrenceLevel_pos f hj]
  simp only [costWeightedLevel,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
    frameOf,Option.elim_none,eval_mul,eval_X,eval_add,eval_C,Finset.smul_sum,smul_smul,
    evaluateFramed,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←add_smul]
  congr 1
  ring

/-- A single event controls the affine error simultaneously through the whole
activation and Gram block. The two remaining terms are the previous level
and the same level with one factor of total word cost. Both deterministic
coefficients are bounded independently of the length. -/
theorem calibrated_affine_backtrack_block {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∃ a b : ℝ,
      |a| ≤ (2*(1+27*300000000))/(d:ℝ) ∧ |b| ≤ (1+27*300000000)/(d:ℝ) ∧
      let J := 2*(12*degree ε d+2)
      let f := retainedWith ε c S d
      gaussianSample d (m d) {v | ∃ j ∈ Finset.Icc 1 J, (d:ℝ)^(-(1/2:ℝ)+η)/128 <
        ‖backtrackNormCorrection f (j+1) v-(a • costWeightedLevel X f j v+b • horizontalRecurrenceLevel f j v)‖} ≤
          ENNReal.ofReal ((J:ℝ)/(16*d)) := by
  intro S
  filter_upwards [calibrated_cost_polynomial_tail hε hu hs hη fam 0] with d ⟨P,hP,hz,ht⟩
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (by simpa using hP)
  have hb : |b| ≤ (1+27*300000000)/(d:ℝ) := by simpa using hz 0 (by decide)
  have hab : |a+b| ≤ (1+27*300000000)/(d:ℝ) := by simpa using hz 1 (by decide)
  refine ⟨a,b,?_,hb,?_⟩
  · have hh := (abs_sub (a+b) b).trans (add_le_add hab hb)
    simpa only [add_sub_cancel_right] using hh.trans_eq (by ring)
  intro J f
  let B (j : ℕ) := {v : Fin (m d) → Fin d → ℝ | (d:ℝ)^(-(1/2:ℝ)+η)/128 <
    ‖backtrackNormCorrection f (j+1) v-(a • costWeightedLevel X f j v+b • horizontalRecurrenceLevel f j v)‖}
  have hB j (hj : j∈Finset.Icc 1 J) : gaussianSample d (m d) (B j) ≤ ENNReal.ofReal (1/(16*(d:ℝ))) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    simpa only [B,weighted_affine h₁,Nat.zero_add,pow_one] using ht j h₁ h₂
  apply (measure_mono (t:=⋃ j∈Finset.Icc 1 J,B j) (by intro v hv; obtain ⟨j,hj,h⟩ := hv; exact Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem hj h))).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hB).trans ?_))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  simp [div_eq_mul_inv]

end EllipsoidFitting.Roadmap.Backtrack

end
