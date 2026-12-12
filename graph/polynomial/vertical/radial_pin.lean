import graph.polynomial.vertical.column_quadratic_score
import graph.polynomial.vertical.column_bias_common
import graph.polynomial.vertical.masked_coefficient_bound
import graph.polynomial.vertical.centered_pair_energy
import graph.radial.gaussian

/-!
# Radial pin

This module collects the following parts, each in its own section:

- `column_bias_mass`: The physical mask preserves the centered receiver's second moment
- `column_bias_estimate`: The sparse physical-column estimate for the actual measured coefficient field
- `radial_pin`: Centered radial multipliers on independent physical column pins
-/

/-! ## `column_bias_mass` -/

section

/-! # The physical mask preserves the centered receiver's second moment -/
open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

theorem maskedSquareResponse_representation (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ) (M : Fin d→ Bool) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,maskedSquareResponse H p M v x s r=
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  by_cases h : Nonempty (ActiveColumnPair M)
  · simpa only [maskedSquareResponse,dite_eq_left h] using
      projected_centered_pair_representation H hH p M (Classical.choice h).property.1 s r
  · refine ⟨0,fun v x => ?_⟩
    simp [maskedSquareResponse,h,columnFourierSum,centeredQuadraticVariance,trace,diag,mulVec,dotProduct]

theorem maskedSquareResponse_exterior (H : FramedCombination) (p : ℝ) (M : Fin d→ Bool)
    (v w : Fin m→ Fin d→ℝ) (he : ∀i,M i=false → ∀r,v r i=w r i) :
    maskedSquareResponse H p M v=maskedSquareResponse H p M w := by
  funext x s r
  unfold maskedSquareResponse
  split_ifs
  · exact maskProjectAt_congr he _
  · rfl

private theorem fourier_sum_integrable_sq (f : FourierIndex d m→ℝ) :
    Integrable (fun v => columnFourierSum f v^2) (gaussianSample d m) := by
  have hp : IsPolyFn (columnFourierSum f) :=
    IsPolyFn.sum _ fun t _ => (coordinateHermite_isPolyFn t).smul (f t)
  exact (hp.pow 2).integrable

theorem maskedSquareResponse_integrated_le (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (p C U : ℝ) (hC : 0≤ C) (hU : 0≤ U) (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C) (M : Fin d→ Bool)
    (hQ : Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (maskedSquareResponse H p M z.1 z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (hR : ∀i j : Fin d,i≠j → Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (centeredPairResponse H z.1 i j z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (he : ∀i j : Fin d,i≠j → (∫v,(∫x,receiverMass (centeredPairResponse H v i j x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) :
    (∫v,(∫x,receiverMass (maskedSquareResponse H p M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      ∂gaussianSample d m)≤ C^2*U := by
  by_cases h : Nonempty (ActiveColumnPair M)
  · let q := Classical.choice h
    let i := q.val.1
    let j := q.val.2
    have hij : i≠j := q.property.1
    let Q := maskedSquareResponse (m:=m) H p M
    let R := fun v : Fin m→ Fin d→ℝ => centeredPairResponse H v i j
    have hE (v x s r) : Q v x s r=maskProjectAt p M v (fun w => centeredPairResponse H w i j x s r) := by
      simp only [Q,maskedSquareResponse,dite_eq_left h,q,i,j]
    have hiQ (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => Q v x s r^2) (gaussianSample d m) := by
      simp_rw [hE]
      exact fourier_sum_integrable_sq _
    have hiR (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => R v x s r^2) (gaussianSample d m) := by
      obtain ⟨f,_,hf⟩ := centeredPairResponse_fourier H N hH hij x s r
      change Integrable (fun v => ((fun w => centeredPairResponse H w i j x s r) v)^2) _
      rw [hf]
      exact fourier_sum_integrable_sq _
    have hx (x : Fin m→ℝ) : (∫v,receiverMass (Q v x) ∂gaussianSample d m)≤
        C^2*(∫v,receiverMass (R v x) ∂gaussianSample d m) := by
      simp only [receiverMass]
      rw [integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiQ x s r),
        integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiR x s r),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      rw [integral_finsetSum _ (fun s _=>hiQ x s r),integral_finsetSum _ (fun s _=>hiR x s r),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      simp_rw [hE]
      exact projected_centered_pair_energy_le hd H N hH p C hC hinv M hij s r x
    apply le_trans _ (mul_le_mul_of_nonneg_left (he i j hij) (sq_nonneg C))
    rw [integral_integral_swap (f:=fun v x => receiverMass (Q v x)) hQ,
      integral_integral_swap (f:=fun v x => receiverMass (R v x)) (hR i j hij),←integral_const_mul]
    exact integral_mono hQ.integral_prod_right ((hR i j hij).integral_prod_right.const_mul _) hx
  · have hz (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) : maskedSquareResponse H p M v x=0 := by
      ext s r;simp [maskedSquareResponse,h]
    simp only [hz,receiverMass,Matrix.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero,integral_zero]
    exact mul_nonneg (sq_nonneg C) hU

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_estimate` -/

section

/-! # The sparse physical-column estimate for the actual measured coefficient field -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianLinearHilbertMoment GaussianProductQuadratic
variable {d m : ℕ}

theorem maskedSquareResponse_estimate (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (p C U : ℝ) (hp : p≠0) (hp' : 1-p≠0) (hC : 0≤ C) (hU : 0≤ U)
    (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C)
    (he : ∀i j : Fin d,i≠j → (∫v,(∫x,receiverMass (centeredPairResponse H v i j x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) :
    MaskedCoefficientEstimate (d:=d) (m:=m) H p (C^2*U) (maskedSquareResponse H p) := by
  have hrepr := maskedSquareResponse_representation (d:=d) (m:=m) H (fun τ hτ=>(hH τ hτ).1) p
  have hI (M : Fin d→ Bool) := fourier_quadratic_matrix_integrable (maskedSquareResponse H p M) (hrepr M)
  refine ⟨fun M => (hI M).1,maskedSquareResponse_exterior H p,?_,fun M=>(hI M).2.2,?_,?_⟩
  · intro M v
    choose B hB using hrepr M
    exact ⟨fun q a b=>columnFourierSum (B q.2 q.1 a b) v,fun x r s=>hB s r v x⟩
  · intro M
    apply maskedSquareResponse_integrated_le hd H N hH p C U hC hU hinv M (hI M).2.1 _ he
    intro i j hij
    exact (fourier_quadratic_matrix_integrable (fun v => centeredPairResponse H v i j)
      (centered_pair_representation hd H N hH hij)).2.1
  · exact maskedSquareResponse_reconstruct hd H (pairFourierSupported_of_regular H N hH) p hp hp'

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `radial_pin` -/

section

/-! # Centered radial multipliers on independent physical column pins -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal
open GramRankOne RemainingScaffold RemainingScaffold.GaussianRidgeMoments
  GaussianProductQuadratic PhysicalReceiverMoments RadialGaussianStein
variable {d m : ℕ}

noncomputable def radialPinRow (A : Mat d) (i : Fin d) (r : Fin m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (sqRadius (v r)-1)*activePinRow A i r v

private theorem radial_poly (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sqRadius (v r)-1) :=
  by
  simp only [sub_eq_add_neg,sqRadius]
  exact (IsPolyFn.sum _ fun i _ => (IsPolyFn.coord r i).pow 2).add (IsPolyFn.const _)

theorem radialPinRow_poly (A : Mat d) (i : Fin d) (r : Fin m) :
    IsPolyFn (radialPinRow A i r) := (radial_poly r).mul (activePinRow_poly A i r)

theorem radialPinRow_mean (A : Mat d) (hA : ∀i,A i i=0) (i : Fin d) (r : Fin m) :
    (∫v,radialPinRow A i r v ∂gaussianSample d m)=0 := by
  let μ := gaussianSample d m
  let F (a b : Fin d) (v : Fin m → Fin d → ℝ) :=
    (sqRadius (v r)-1)*centeredSquareCoordinate v (r,i)*(v r a*v r b)
  have hp a b : IsPolyFn (F a b) := ((radial_poly r).mul (centeredSquareCoordinate_isPolyFn (r,i))).mul
    ((IsPolyFn.coord r a).mul (IsPolyFn.coord r b))
  have he (v : Fin m → Fin d → ℝ) : radialPinRow A i r v=∑a,∑b,A a b*F a b v := by
    simp only [radialPinRow,activePinRow,Matrix.mulVec,dotProduct,Finset.mul_sum,F]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (hp a b).integrable.const_mul (A a b))]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ (fun b _ => (hp a b).integrable.const_mul (A a b))]
  apply Finset.sum_eq_zero
  intro b _
  rw [integral_const_mul]
  by_cases hab : a=b
  · subst b;rw [hA,zero_mul]
  suffices hz : (∫v,F a b v ∂μ)=0 by rw [hz,mul_zero]
  let ε : Fin d → ℝ := fun j => if j=a then -1 else 1
  have hε (j : Fin d) : ε j^2=1 := by simp only [ε];split_ifs <;> norm_num
  have hmp := measurePreserving_signSample d m ε hε
  have hmap := integral_map (μ:=μ) hmp.measurable.aemeasurable
    (f:=F a b) (hmp.map_eq.symm ▸ (hp a b).integrable.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hneg (v : Fin m → Fin d → ℝ) : F a b (fun s j => ε j*v s j) = -(F a b v) := by
    simp only [F,sqRadius,centeredSquareCoordinate,mul_pow,hε,one_mul,
      show ε a = -1 by simp [ε],show ε b=1 by simp [ε,Ne.symm hab]]
    ring
  simp_rw [hneg] at hmap
  rw [integral_neg] at hmap
  linarith

private theorem radial_fourth (hd : 0< d) (r : Fin m) :
    (∫v : Fin m → Fin d → ℝ,(sqRadius (v r)-1)^4 ∂gaussianSample d m) ≤
      8^4*((d:ℝ)⁻¹)^2 := by
  let ν := (d:ℝ≥0)⁻¹
  let g := fun x : Fin d → ℝ => (centeredQuadraticVariance ν (1:Mat d) x)^4
  have hF : frobInner (1:Mat d) 1=(d:ℝ) := by
    simp [frobInner_eq_sum,Matrix.one_apply]
  have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hform (x : Fin d → ℝ) : centeredQuadraticVariance ν (1:Mat d) x=sqRadius x-1 := by
    simp [centeredQuadraticVariance,ν,dotProduct,sqRadius,pow_two,hd']
  have hmp : MeasurePreserving (fun v : Fin m → Fin d → ℝ => v r) (gaussianSample d m) (gaussianPoint d) :=
    measurePreserving_eval (fun _ : Fin m => gaussianPoint d) r
  have hg : Continuous g := by unfold g centeredQuadraticVariance;fun_prop
  have he := integral_map (μ:=gaussianSample d m) (f:=g) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hg.aestronglyMeasurable (μ:=gaussianPoint d))
  rw [hmp.map_eq] at he
  have hp := integral_abs_centeredQuadraticVariance_even_le ν (1:Mat d) (Matrix.isSymm_one) 2
  simp only [pow_abs_two_mul,hF] at hp
  change (∫x,g x ∂gaussianPoint d)≤_ at hp
  rw [he] at hp
  simp only [g,hform] at hp
  refine hp.trans_eq ?_
  simp only [ν,NNReal.coe_inv,NNReal.coe_natCast]
  norm_num
  field_simp

theorem radialPinRow_second (hd : 0< d) (A : Mat d) (hs : A.IsSymm)
    (hA : ∀i,A i i=0) (i : Fin d) (r : Fin m) :
    (∫v,(radialPinRow A i r v)^2 ∂gaussianSample d m) ≤
      64*16^4*((d:ℝ)⁻¹)^5*frobInner A A := by
  let x := fun v : Fin m → Fin d → ℝ => sqRadius (v r)-1
  let y := activePinRow A i r
  have hx : IsPolyFn x := radial_poly r
  have hy : IsPolyFn y := activePinRow_poly A i r
  have hcs := integral_mul_sq_le (fun v => x v^2) (fun v => y v^2)
    ((hx.pow 2).pow 2).integrable ((hy.pow 2).pow 2).integrable ((hx.pow 2).mul (hy.pow 2)).integrable
  have h2 (t : ℝ) : (t^2)^2=t^4 := by ring
  simp_rw [h2] at hcs
  have h4y : (∫v,y v^4 ∂gaussianSample d m)≤16^8*(((d:ℝ)⁻¹)^4*frobInner A A)^2 := by
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,y] using activePin_fourth A hs hA i {r}
  have h4x := radial_fourth hd r
  have hF := frobInner_self_nonneg A
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  simp only [radialPinRow,mul_pow]
  exact hcs.trans ((mul_le_mul h4x h4y (integral_nonneg fun _ => by positivity) (by positivity)).trans_eq (by ring))

/-- The mean of each off-diagonal row test vanishes, so only the
same-row second moments enter the Euclidean norm of the radial pin. -/
theorem radialPin_energy (hd : 0< d) (A : Mat d) (hs : A.IsSymm) (hA : ∀i,A i i=0) (U : Finset (Fin m)) :
    (∫v,∑i : Fin d,(∑r∈U,radialPinRow A i r v)^2 ∂gaussianSample d m) ≤
      (d:ℝ)*(U.card:ℝ)*64*16^4*((d:ℝ)⁻¹)^5*frobInner A A := by
  let C := 64*16^4*((d:ℝ)⁻¹)^5*frobInner A A
  have h i : (∫v,(∑r∈U,radialPinRow A i r v)^2 ∂gaussianSample d m)≤(U.card:ℝ)*C := by
    let Y := radialPinRow A i (m:=m)
    have hInd : iIndepFun Y (gaussianSample d m) := by
      let f := fun x : Fin d → ℝ => (sqRadius x-1)*((x i^2-1/(d:ℝ))*(x ⬝ᵥ (A *ᵥ x)))
      exact iIndepFun_pi (X:=fun _ : Fin m => f)
        (fun _ => (by dsimp only [f,sqRadius];fun_prop : Continuous f).aemeasurable)
    have he (r s : Fin m) (hrs : r≠s) : (∫v,Y r v*Y s v ∂gaussianSample d m)=0 := by
      rw [(hInd.indepFun hrs).integral_fun_mul_eq_mul_integral
        (radialPinRow_poly A i r).integrable.aestronglyMeasurable (radialPinRow_poly A i s).integrable.aestronglyMeasurable,
        show (∫v,Y r v ∂gaussianSample d m)=0 from radialPinRow_mean A hA i r,zero_mul]
    have hi r s : Integrable (fun v => Y r v*Y s v) (gaussianSample d m) :=
      ((radialPinRow_poly A i r).mul (radialPinRow_poly A i s)).integrable
    change (∫v,(∑r∈U,Y r v)^2 ∂gaussianSample d m)≤_
    simp_rw [pow_two,Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => hi r s)]
    apply (Finset.sum_le_sum fun r hr => ?_).trans_eq (show ∑_r∈U,C=_ by simp)
    rw [integral_finsetSum _ (fun s _ => hi r s),Finset.sum_eq_single_of_mem r hr
      (fun s _ hsr => he r s hsr.symm)]
    simpa only [pow_two] using radialPinRow_second hd A hs hA i r
  rw [integral_finsetSum _ (fun i _ => ((IsPolyFn.sum U fun r _ => radialPinRow_poly A i r).pow 2).integrable)]
  apply (Finset.sum_le_sum fun i _ => h i).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.PolynomialDiagonal

end
