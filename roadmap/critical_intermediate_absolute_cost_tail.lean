import roadmap.critical_intermediate_mixed_moment
import roadmap.critical_intermediate_cost_tail
import roadmap.critical_intermediate_mixed_initial

/-! Exponential tilting commutes with the framed word pushforward, because
all words at a given frame have the same total cost. This controls the
absolute leading receiver on the high-cost part of each actual arity. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion Quantitative ProperRecursion InitialRootedWick.SourcePins InitialSourceDerivative
  InitialWrapHermite OriginalEstimatesProof HorizontalSpaceSupport HorizontalChainMoments

private theorem absolute_trace_of_domination {d m j : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) (H : FramedCombination) {a : ℝ} (ha : 0≤ a)
    (hw : ∀τ, |H τ| ≤ a*|(properHorizontalChain f j) τ|) :
    (∫v : Fin m → Fin d → ℝ, (leadAbsoluteField H v^4).trace ∂gaussianSample d m) ≤
      a^4*(∑k : Fin 4 → Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x) := by
  let P := properHorizontalChain f j
  have hsub : H.support ⊆ P.support := by
    intro τ hτ
    by_contra hn
    have hh := hw τ
    change _ ≤ a*|P τ| at hh
    rw [Finsupp.notMem_support_iff.mp hn,abs_zero,mul_zero] at hh
    exact (Finsupp.mem_support_iff.mp hτ) (abs_nonpos_iff.mp hh)
  let Z := fun (i : P.support) (v : Fin m→ Fin d→ℝ) => rawLead i.val v
  let b := fun i : P.support => |H i.val|
  have hlin (v : Fin m → Fin d → ℝ) : leadAbsoluteField H v=∑i : P.support,b i • Z i v := by
    rw [lead_absolute_eq,Finset.sum_coe_sort P.support (fun τ => |H τ| • rawLead τ v)]
    exact Finset.sum_subset hsub (fun τ _ h => by simp [Finsupp.notMem_support_iff.mp h])
  simp_rw [hlin]
  rw [integral_finite_sum_trace_pow_eq_words b Z (fun i => rawLead_poly i.val) 4]
  let G := fun (τ : Fin 4→ FramedShape) => initialTraceMass τ (fun _=>false) d m
  have hn τ : 0≤ G τ := initialTraceMass_nonneg τ (fun _=>false) d m
  have hp : ∀τ∈P.support,ProperHorizontalShape τ := horizontalSpace_support
    (properHorizontalChain_mem_horizontalSpace f j hf hj)
  apply le_trans (b:=a^4 * ∑ t : Fin 4 → P.support,(∏i,|P (t i).val|)*G (fun i => (t i).val))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have ht := (rawLead_trace_le (d:=d) (m:=m) (fun i => (t i).val) (fun i => hp _ (t i).property)).2
    have hc := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => abs_nonneg (H (t i).val)) (fun i _ => hw (t i).val)
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
    exact (mul_le_mul_of_nonneg_left ht (Finset.prod_nonneg fun i _ => abs_nonneg (H (t i).val))).trans
      ((mul_le_mul_of_nonneg_right hc (hn (fun i => (t i).val))).trans_eq (mul_assoc ..))
  · exact mul_le_mul_of_nonneg_left ((chain_pushforward (j:=j) (f:=f) G hn).trans_eq
      (word_price_sum (d:=d) (m:=m) (f:=f) (j:=j))) (pow_nonneg ha _)

private theorem absolute_frob_of_trace {d m : ℕ} (H : FramedCombination) {B : ℝ}
    (ht : (∫v : Fin m → Fin d → ℝ, (leadAbsoluteField H v^4).trace ∂gaussianSample d m) ≤ B) :
    let X := leadAbsoluteField (d:=d) (m:=m) H
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤ Real.sqrt ((d:ℝ)*B) := by
  intro X
  have hp (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    simp only [X,leadAbsoluteField,baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun u _ => ((rscLeadFrame H u).toShape.matrix_isPolyFn i l).smul _)
  have hs (v) : (X v).IsSymm := by
    change (∑u : RscLeadIndex H,|rscLeadCoefficient H d m u| • (rscLeadFrame H u).toShape.matrix v)ᵀ = _
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.transpose_smul]
    apply congrArg (_ • ·)
    obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H u
    apply matrix_isSymm_of_index_left_eq
    intro z
    by_cases he : z=rscLeadRoot H u
    · rw [he,hL,hR]
    · rw [(hu z he).1,(hu z he).2]
  let E := fun v => frobInner (X v) (X v)
  have hE : IsPolyFn E := by
    simp only [E,frobInner_eq_sum]
    exact IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (hp i j).mul (hp i j)))
  have hM : (∫v,E v^2 ∂gaussianSample d m) ≤ (d:ℝ)*B := by
    apply (integral_mono (hE.pow 2).integrable ((IsPolyFn.trace_pow hp 4).integrable.const_mul (d:ℝ))
      (fun v => by simpa only [E,Nat.reduceSubDiff,pow_one,Nat.reduceMul] using
        GeometricWord.frobInner_pow_le_trace_pow (hs v) 2 (by decide))).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hB := (integral_nonneg (μ:=gaussianSample d m) (fun v=>sq_nonneg (E v))).trans hM
  have he := RemainingScaffold.Progress.InitialInsertion.integral_mul_le_of_square_integral_le (gaussianSample d m)
    (f:=fun _ => (1:ℝ)) (g:=E) (A:=1) (B:=Real.sqrt ((d:ℝ)*B))
    aestronglyMeasurable_const hE.integrable.aestronglyMeasurable (fun _=>zero_le_one) (fun _=>frobInner_self_nonneg _)
    (integrable_const _) (hE.pow 2).integrable zero_le_one (Real.sqrt_nonneg _) (by simp) (by rwa [Real.sq_sqrt hB])
  simpa only [one_mul] using he

/-- Restricting the frames of a chain preserves its full positive raw budget. -/
theorem absolute_filtered_frob_of_budget {d m j : ℕ} {f : DerivationTree →₀ ℝ}
    (p : FramedShape → Prop) [DecidablePred p] (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) {B : ℝ}
    (hbudget : (∑k : Fin 4 → Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x) ≤ B) :
    let X := leadAbsoluteField (d:=d) (m:=m) ((properHorizontalChain f j).filter p)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤ Real.sqrt ((d:ℝ)*B) := by
  apply absolute_frob_of_trace
  have h := absolute_trace_of_domination (d:=d) (m:=m) hj hf ((properHorizontalChain f j).filter p)
    zero_le_one (fun τ => by rw [Finsupp.filter_apply,one_mul];split <;> simp)
  simpa only [one_pow,one_mul] using h.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalTailVariance
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients CompressedLiftGram
  InitialRootedWick.SourcePins DerivativeFourier.Secondary
open private child_mgf from roadmap.critical_remainder_word_mass

private noncomputable def tilt (f : DerivationTree →₀ ℝ) (u : ℝ) : DerivationTree →₀ ℝ where
  support := f.support
  toFun t := Real.exp (u*((t.cost:ℝ)/2-300000000))*f t
  mem_support_toFun t := by simp

private theorem tilt_mass {γ u V : ℝ} {f : DerivationTree →₀ ℝ} (hg : 0≤γ)
    (hu : 0≤ u) (hs : ∀t∈f.support,(t.cost:ℝ)≤ V)
    (hv : orderedMass γ f≤1) (hm : FiniteForcing.costMoment γ f≤300000000)
    (hsmall : u*Real.exp (u*V)≤1) : orderedMass γ (tilt f u) ≤ 1 := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  have hv' : (∑t,p t)≤1 := by rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)];exact hv
  have hm' : ∑t : f.support,p t*(t.val.cost:ℝ)^2 ≤ 300000000 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)];exact hm
  have he := child_mgf p (fun t => (t.val.cost:ℝ)) (fun t=> by dsimp only [p];positivity)
    (fun t=>by exact_mod_cast t.val.cost_pos) (fun t => hs t.val t.property) hv' hm' hu hsmall
  change (∑t∈f.support,γ^t.cost*(Real.exp (u*((t.cost:ℝ)/2-300000000))*f t)^2)≤1
  rw [←Finset.sum_coe_sort]
  calc
    _ = (∑t,p t*Real.exp (u*(t.val.cost:ℝ)))*Real.exp (-(2*300000000*u)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_pow,←Real.exp_nat_mul]
      push_cast
      rw [show (2:ℝ)*(u*((t.val.cost:ℝ)/2-300000000))=u*t.val.cost+ -(2*300000000*u) by ring,Real.exp_add]
      dsimp only [p];ring
    _ ≤ Real.exp (2*300000000*u)*Real.exp (-(2*300000000*u)) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add];simp

private theorem tilted_chain_apply (f : DerivationTree →₀ ℝ) (j : ℕ) (u : ℝ) (τ : FramedShape) :
    properHorizontalChain (tilt f u) j τ =
      Real.exp (u*((τ.squares:ℝ)/2-300000000*j))*properHorizontalChain f j τ := by
  unfold properHorizontalChain
  rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  let σ := framedWord (f:=f) w
  change (Finsupp.single σ (∏i,Real.exp (u*(((w i).val.cost:ℝ)/2-300000000))*f (w i).val)) τ= _ *
    (Finsupp.single σ (∏i,f (w i).val)) τ
  by_cases hs : σ=τ
  · subst τ
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same,Finset.prod_mul_distrib,←Real.exp_sum]
    congr 2
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hcost : (σ.squares:ℝ)=∑i,((w i).val.cost:ℝ) := by exact_mod_cast horizontalChain_squares f j w
    rw [hcost];ring
  · rw [Finsupp.single_eq_of_ne (Ne.symm hs),Finsupp.single_eq_of_ne (Ne.symm hs),mul_zero]

/-- Every nonlinear arity has arbitrarily small absolute fourth trace on
frames whose cost exceeds d^β for β larger than the degree exponent. -/
theorem calibrated_absolute_high_cost_trace {ε β : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) (hgap : exponent ε<β) {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {A : ℝ} (hA : 0< A) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀j, 2≤ j → j≤12*degree ε d+2 →
      let H := (properHorizontalChain f j).filter (fun τ => ¬(τ.squares:ℝ)≤(d:ℝ)^β)
      (∫v : Fin (m d) → Fin d → ℝ, (leadAbsoluteField H v^4).trace ∂gaussianSample d (m d)) ≤
        ((5:ℝ)^4*(12*lowProfileConstant+2))*(d:ℝ)^(-A) := by
  let B := A+1
  have hB : 0< B := by dsimp [B];linarith
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_linear_cost_budget hu hgap (2*B) (by positivity),
    ProfileEscape.calibrated_profile_inputs hε hu fam,feedback_dimensions ha,
    calibrated_created_profile_dimensions hε hu hκ fam,eventually_ge_atTop (512:ℕ)] with
    d hbudget ⟨hd,hlo,hdm,hf,hs,hv,hm⟩ hdim ⟨hNd,hvol,hlarge⟩ hd512 f j hj hjD H
  let V := (witnessCutoff+1)*(degree ε d:ℝ)
  let u := V⁻¹
  let g := tilt f u
  let γ := aspect d (m d)
  let S := (witness hε hu).size d
  let N := 2*((12*degree ε d+2)*S+⌈1280*Real.log (d:ℝ)⌉₊)+1
  let a := (d:ℝ)^(-B)
  obtain ⟨hV,hu',hprice⟩ := hbudget j hjD
  change 0< V at hV
  have hu0 : 0< u := inv_pos.mpr hV
  have hd1 : 1≤(d:ℝ) := Nat.one_le_cast.mpr hd
  have hd0 := zero_lt_one.trans_le hd1
  have hg : 0≤γ := by unfold γ aspect;positivity
  have hs' (t) (ht : t∈f.support) : (t.cost:ℝ)≤ V :=
    (Nat.cast_le.mpr (hs t ht)).trans (witness_size_le hε hu d)
  have hv' : orderedMass γ g≤1 := tilt_mass hg hu0.le hs' hv hm hu'
  have ha0 : 0≤ a := Real.rpow_nonneg hd0.le _
  let C := (5:ℝ)^4*(12*lowProfileConstant+2)
  have hC : 0≤ C := by dsimp only [C,lowProfileConstant];positivity
  have hraw : (∑k : Fin 4 → Fin 5,∑x : Raw g j d (m d),rawTerm k x) ≤ C*(d:ℝ)^(15/22:ℝ) := by
    have hh := Nat.mul_le_mul_right S hjD
    have hN : 2*(j*S)+1≤ N := by dsimp only [N];omega
    exact mixed_initial_raw_fourth (S:=S) hd512 (hd512.trans hdm) hlo hdim.2.1 hg
      (by unfold γ aspect;exact le_of_eq (by ring)) hf hs hv' hj (N:=N)
      hN (hNd.trans hdm) hNd hvol hlarge
  have hw (τ : FramedShape) : |H τ|≤ a*|properHorizontalChain g j τ| := by
    dsimp only [H]
    rw [Finsupp.filter_apply]
    by_cases he : ¬(τ.squares:ℝ)≤(d:ℝ)^β
    · rw [ite_eq_left he,tilted_chain_apply,abs_mul,abs_of_pos (Real.exp_pos _),←mul_assoc]
      apply le_mul_of_one_le_left (abs_nonneg _)
      dsimp only [a]
      rw [Real.rpow_def_of_pos hd0,←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hp : 2*300000000*(j:ℝ)+(2*B)*Real.log d*V ≤ (τ.squares:ℝ) :=
        hprice.trans (le_of_lt (lt_of_not_ge he))
      have hh : B*Real.log d*V ≤ (τ.squares:ℝ)/2-300000000*j := by linarith only [hp]
      have hdiv : B*Real.log d ≤ u*((τ.squares:ℝ)/2-300000000*j) := by
        rw [show u*((τ.squares:ℝ)/2-300000000*j)=((τ.squares:ℝ)/2-300000000*j)/V by dsimp [u];ring]
        exact (le_div_iff₀ hV).mpr hh
      linarith only [hdiv]
    · rw [ite_eq_right he,abs_zero];exact mul_nonneg ha0 (abs_nonneg _)
  apply (absolute_trace_of_domination (f:=g) (d:=d) (m:=m d) hj hf H ha0 hw).trans
  apply (mul_le_mul_of_nonneg_left hraw (pow_nonneg ha0 _)).trans
  have he : a^4*(C*(d:ℝ)^(15/22:ℝ))=C*(d:ℝ)^((-B)*4+15/22) := by
    dsimp only [a];rw [←Real.rpow_mul_natCast hd0.le,Real.rpow_add hd0];norm_num;ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp only [B];linarith)) hC

/-- Frobenius energy of the high-cost absolute field at a single arity. -/
theorem calibrated_absolute_high_cost_frob {ε β : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) (hgap : exponent ε<β) {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {A : ℝ} (hA : 0< A) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀j, 2≤ j → j≤12*degree ε d+2 →
      let H := (properHorizontalChain f j).filter (fun τ => ¬(τ.squares:ℝ)≤(d:ℝ)^β)
      let X := leadAbsoluteField (d:=d) (m:=m d) H
      (∫v,frobInner (X v) (X v) ∂gaussianSample d (m d)) ≤
        Real.sqrt ((d:ℝ)*(((5:ℝ)^4*(12*lowProfileConstant+2))*(d:ℝ)^(-A))) := by
  filter_upwards [calibrated_absolute_high_cost_trace hε hu hκ hgap fam hA] with d h f j hj hD H X
  exact absolute_frob_of_trace H (h j hj hD)

/-- At cutoff d^(1/40), each filtered chain obeys the corresponding
Frobenius bound uniformly over all nonlinear arities. -/
theorem calibrated_absolute_cost_frob {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {A : ℝ} (hA : 0< A) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀j, 2≤ j → j≤12*degree ε d+2 →
      let H := properHorizontalChain f j
      let X := leadAbsoluteField (d:=d) (m:=m d) (H.filter (fun τ => (τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ)))
      let Y := leadAbsoluteField (d:=d) (m:=m d) (H.filter (fun τ => ¬(τ.squares:ℝ)≤(d:ℝ)^(1/40:ℝ)))
      (∫v,frobInner (X v) (X v) ∂gaussianSample d (m d)) ≤
        Real.sqrt ((d:ℝ)*(mixedMomentConstant*(d:ℝ)^(-(21/44:ℝ)))) ∧
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d (m d)) ≤
        Real.sqrt ((d:ℝ)*(((5:ℝ)^4*(12*lowProfileConstant+2))*(d:ℝ)^(-A))) := by
  filter_upwards [calibrated_absolute_high_cost_frob hε hu hκ (lt_of_le_of_lt hκ (by norm_num : (1/45:ℝ)<1/40)) fam hA,
    calibrated_mixed_raw_fourth hε hu hκ fam,ProfileEscape.calibrated_profile_inputs hε hu fam] with d h r hdata f j hj hD H X Y
  exact ⟨absolute_filtered_frob_of_budget _ hj hdata.2.2.2.1 (r j hj hD),h j hj hD⟩

end EllipsoidFitting.Roadmap.VerticalPolynomial
