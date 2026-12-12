import proof.polynomial.vertical.recurrent.used
import proof.vertical.long_single_initial_used_source_moment
import proof.vertical.long_single_initial_inverse_reduction
import proof.vertical.long_single_image_probability
import graph.offdiag.lift

/-!
# Prefix bounds

This module collects the following parts, each in its own section:

- `used_source`: The signed used-column vector at each vertical depth
- `prefix`: Exact prefix and inverse decomposition for each newest-root depth
- `prefix_bounds`: Spectral and annular bounds for a genuine root prefix
-/

/-! ## `used_source` -/

section

/-! # The signed used-column vector at each vertical depth -/

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  HorizontalSourceMoments VerticalTailVariance VerticalLongFiniteCoefficients
  HomogeneousSourceSlices VerticalLongNormalOccupied FreshQuadraticGate
  GaussianPolynomialEnergy DoubleHitMoments MPInsertion.GaussianIBP
  UsedBoundaryMoments InitialRootedWick InitialInsertion FreshBoundaryCovariance

private theorem used_eval {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : Fin m)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
      (usedColumnConstraintPolynomial r (framedPolynomial d m (initialRootWeightedSource d H))) =
      initialUsedColumnCoordinates H v r := by
  have hlin : framedPolynomial d m (initialRootWeightedSource d H)=
      ∑τ∈H.support,(initialRootExclusionWeight d τ*H τ) • τ.toShape.matrixPolynomial d m := by
    simp only [initialRootWeightedSource,weightedSourceCombination,framedPolynomial,
      map_sum,Finsupp.linearCombination_single]
  rw [hlin,map_sum]
  simp only [map_smul,map_sum,MvPolynomial.smul_eval,initialUsedColumnCoordinates]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [usedColumnConstraintPolynomial_eval_source τ (hrow τ hτ) (hcol τ hτ)]
  ring

theorem used_source_integrable {d m : ℕ} (G : FramedCombination)
    (hg : ∀τ∈G.support,ProperHorizontalShape τ) (p : Option ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => ∑r,(initialUsedColumnCoordinates (sourceMap G p) v r)^2)
      (gaussianSample d m) := by
  let H := sourceMap G p
  have hrow := sourceMap_degreeFourRows G hg p
  have hcol (τ : FramedShape) (hτ : τ∈H.support) : τ.RegularColumns := by
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
    have hh := horizontal_source_regularColumns (hg _ hσ)
    cases p with
    | none => exact hh
    | some n => exact FramedShape.stem_regularColumns n (FramedShape.wrap_regularColumns hh)
  apply integrable_finsetSum
  intro r _
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ => initialUsedColumnCoordinates H v r) :=
    ⟨_,fun v => (used_eval H v r hrow hcol).symm⟩
  exact (hh.pow 2).integrable

private theorem used_slice_level {d m : ℕ} (H : FramedCombination) (p : Option ℕ) (n : ℕ)
    (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (framedSquareSlice (initialRootWeightedSource d (sourceMap H p)) n) =
      weightedLevel v p (fun τ => (if (frameOf p τ).squares=n then 1 else 0)*
        initialRootExclusionWeight d (frameOf p τ)) H := by
  rw [framedSquareSlice_eq_weightedSourceCombination,initialRootWeightedSource,
    weightedSourceCombination_compose,evaluate_weightedSourceCombination]
  unfold weightedHorizontalEvaluation sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  cases p <;> rfl

/-- The signed vector of exclusions at polynomial degree. The bound holds
also for stemmed sources whose matrices need not lie in the horizontal span. -/
theorem used_source_energy {d m D S : ℕ} (hd : 0< d) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) p
    let V := 3*(D*S)+1+sourceDepthCost p
    (∫v : Fin m → Fin d → ℝ,∑r,(initialUsedColumnCoordinates H v r)^2 ∂gaussianSample d m) ≤
      (V+1:ℝ)^2*(2:ℝ)^131*(V+2:ℝ)^10*(D+1:ℝ)^2*B^2/d := by
  intro H V
  let G := properHorizontalPolynomial b D f
  let W := initialRootWeightedSource d H
  let K := fun n => framedPolynomial d m (framedSquareSlice W n)
  let U := fun (n : ℕ) (r : Fin m) => usedColumnConstraintPolynomial r (K n)
  let P := fun r => usedColumnConstraintPolynomial r (framedPolynomial d m W)
  let E := 8*(D+1:ℝ)^2*B^2*d
  let M := ((2:ℝ)^64*(V+2:ℝ)^5)^2/(d:ℝ)^2 * E
  have hg := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hrow := sourceMap_degreeFourRows G hg p
  have hcol (τ : FramedShape) (hτ : τ∈H.support) : τ.RegularColumns := by
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
    have hh := horizontal_source_regularColumns (hg _ hσ)
    cases p with
    | none => exact hh
    | some n => exact FramedShape.stem_regularColumns n (FramedShape.wrap_regularColumns hh)
  have hmeta (τ : FramedShape) (hτ : τ∈W.support) : 0<τ.squares ∧ τ.squares≤ V := by
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (initialRootWeightedSource_support _ _ hτ))
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs σ hσ
    change σ.squares+(σ.interior+2)≤3*(D*S)+1 at h
    have hpos := (hg σ hσ).squares_pos
    cases p with
    | none => exact ⟨hpos,by dsimp only [V,sourceShape,sourceDepthCost]; omega⟩
    | some n =>
      change 0<(FramedShape.stem n σ.wrap).squares ∧ (FramedShape.stem n σ.wrap).squares≤3*(D*S)+1+(n+1)
      rw [FramedShape.stem_squares]
      change 0< n+(σ.squares+1) ∧ n+(σ.squares+1)≤_
      omega
  have hU (n : Fin (V+1)) : fieldEnergy (U n.val) ≤ M := by
    by_cases hz : n.val=0
    · have h0 : framedSquareSlice W n.val=0 := by
        apply Finsupp.support_eq_empty.mp
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro τ hτ
        obtain ⟨hτ,hn⟩ := Finset.mem_filter.mp hτ
        have := (hmeta τ hτ).1
        omega
      simp only [U,K,h0,framedPolynomial,map_zero,fieldEnergy,hilbertEnergyPolynomial,
        zero_pow (by decide : 2≠0),Finset.sum_const_zero]
      dsimp only [M,E]; positivity
    have sub := fun τ (hτ : τ∈(framedSquareSlice W n.val).support) =>
      initialRootWeightedSource_support d H (framedSquareSlice_support_subset W _ hτ)
    have hrow' := fun τ hτ => hrow _ (sub τ hτ)
    have hcol' := fun τ hτ => hcol _ (sub τ hτ)
    have hfresh := singleMaskLinear_framed_derivative_zero (d:=d) (m:=m) _ hrow' hcol'
    have hK := framedPolynomial_mem_chaos_of_rows_squares _ hrow' n.val
      (fun τ hτ => (Finset.mem_filter.mp hτ).2) (d:=d) (m:=m)
    have he (r) : U n.val r=usedColumnNormalPolynomial (K n.val) r :=
      usedColumnConstraintPolynomial_eq_normal _ hfresh (framedPolynomial_diagonal_zero _) r
    have hh := used_column_normal_energy hd (4*n.val) (by omega) (K n.val) hK
    have hsource : fieldEnergy (fun ij : Fin d × Fin d => K n.val ij.1 ij.2) ≤ E := by
      change (∫v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2) _ ∂gaussianSample d m)≤_
      simp only [hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,K,framedPolynomial_eval]
      simp_rw [sq]
      suffices hh : (∫ v : Fin m → Fin d → ℝ,frobInner (evaluateFramed v (framedSquareSlice W n.val))
        (evaluateFramed v (framedSquareSlice W n.val)) ∂gaussianSample d m) ≤ E by simpa only [frobInner_eq_sum] using hh
      dsimp only [W,H]
      simp_rw [used_slice_level]
      apply (weighted_level_energy hd hγ hu hcal f hf hm b hb p _ (W:=2) (by norm_num) ?_).trans_eq
      · dsimp [E]; ring
      · intro j hj a
        split <;> simp [initialRootExclusionWeight_abs_le]
    rw [funext he]
    have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    have hcoef : (m:ℝ)*usedColumnMomentNumerator (4*n.val)/(d:ℝ)^4 ≤ ((2:ℝ)^64*(V+2:ℝ)^5)^2/(d:ℝ)^2 := by
      have hm'' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
      have hn := usedColumnMomentNumerator_slice_le (Dv:=V) (n:=n.val) (by omega)
      have hnum : 0≤ usedColumnMomentNumerator (4*n.val) := by
        unfold usedColumnMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
        positivity
      calc
        _ ≤ (d:ℝ)^2*((2:ℝ)^64*(V+2:ℝ)^5)^2/(d:ℝ)^4 := by gcongr
        _ = _ := by field_simp
    exact hh.trans (mul_le_mul hcoef hsource (fieldEnergy_nonneg _) (by positivity))
  have hsum : P = fun r => ∑n : Fin (V+1),U n.val r := by
    funext r
    rw [Fin.sum_univ_eq_sum_range (fun i => U i r)]
    have hs := congrArg (fun X => usedColumnConstraintPolynomial r (framedPolynomial d m X))
      (sum_framedSquareSlice W V (fun τ hτ => (hmeta τ hτ).2))
    simpa only [P,U,K,map_sum,framedPolynomial] using hs.symm
  have hval (v : Fin m → Fin d → ℝ) (r) : MvPolynomial.eval (fun rc => v rc.1 rc.2) (P r) =
      initialUsedColumnCoordinates H v r := used_eval H v r hrow hcol
  have h0 : (∫v : Fin m → Fin d → ℝ,∑r,(initialUsedColumnCoordinates H v r)^2 ∂gaussianSample d m)=fieldEnergy P := by
    change _ = ∫v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2) (hilbertEnergyPolynomial P) ∂gaussianSample d m
    simp only [hilbertEnergyPolynomial,map_sum,map_pow,hval]
  rw [h0,hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => U n.val)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hU n) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,Nat.cast_add,Nat.cast_one,nsmul_eq_mul]
  dsimp only [E,M]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `prefix` -/

section

/-! # Exact prefix and inverse decomposition for each newest-root depth -/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram HorizontalMPEvolution OriginalEstimatesProof
  VerticalLongFiniteCoefficients MPInverse MPForcedRecurrence WrapTelescope
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.FreshQuadraticGate
  RemainingScaffold.RadialCoefficientTransfer VerticalRootPairWick RadialGaussianStein
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

def newestRootDepth : ℕ → Option ℕ
  | 0 => none
  | r+1 => some r

@[simp] theorem newestRootDepth_cost (r : ℕ) : sourceDepthCost (newestRootDepth r)=r := by
  cases r <;> rfl

theorem root_forcing_depth (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : ℕ) :
    rootSingleCombinedForcing H v r = -rootSingleCombinedInitial (sourceMap H (newestRootDepth r)) v := by
  cases r with
  | zero => rw [newestRootDepth,sourceMap_none]; rfl
  | succ r =>
    simp only [rootSingleCombinedForcing,newestRootDepth,neg_inj]
    change _ = Finsupp.linearCombination ℝ (fun τ => rootSingleBoundaryCollision τ v)
      (sourceMap H (some r))
    rw [sourceMap,Finsupp.linearCombination_mapDomain]
    rfl

/-- At outer cutoff L+1 each input row carries the full polynomial prefix
at depth L-r, with the sign of its original forcing index. -/
theorem root_response_eq_prefix (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    rootSingleCombinedRawResponse H v γ (L+1) =
      ∑r∈Finset.range (L+1),(-1:ℝ)^r •
        offdiagLift v ((aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L-r))) *ᵥ
          rootSingleCombinedInitialCoordinates (sourceMap H (newestRootDepth r)) v) := by
  let S := fun r => rootSingleCombinedInitial (sourceMap H (newestRootDepth r)) v
  have h := polynomial_forcing_response_eq_raw_prefix (offdiagLiftConstraint v)
    (rawMPPrimitivePolynomial γ) S L
  have he := funext (root_forcing_depth H v)
  rw [rootSingleCombinedRawResponse,he]
  change (∑j∈Finset.range (L+2), _) = _
  rw [h]
  let f := fun r k => (-1:ℝ)^r • aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ k) (S r)
  change (∑M∈Finset.range (L+1),∑r∈Finset.range (M+1),f r (M-r)) = _
  rw [Finset.sum_range_diag_flip (L+1) f]
  apply Finset.sum_congr rfl
  intro r hr
  have hlen : L+1-r=L-r+1 := by have := Finset.mem_range.mp hr; omega
  change (∑k∈Finset.range (L+1-r),(-1:ℝ)^r • aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ k) (S r)) = _
  rw [hlen,←Finset.smul_sum,←offdiagLift_matrix_polynomial_intertwine]
  simp only [rawPrimitivePrefixPolynomial,map_sum,LinearMap.sum_apply,S,rootSingleCombinedInitial_eq_offdiagLift]

noncomputable def rootRadialCoordinates (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  (sqRadius (v r)-1)*actualFreshCoefficient (initialRootWeightedSource d H) v r

theorem root_coordinates_eq_sub (hd : d≠0) (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rootSingleCombinedInitialCoordinates H v=rootRadialCoordinates H v-initialUsedColumnCoordinates H v := by
  funext r
  simp only [rootSingleCombinedInitialCoordinates,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    rootSingleInitialCoordinates_eq_radial_fresh_sub_used hd,rootRadialCoordinates,Pi.sub_apply,
    initialRootWeightedSource,actualFreshCoefficient_weighted,initialUsedColumnCoordinates,
    sqRadius,Finset.mul_sum,←Finset.sum_sub_distrib,initialRootExclusionWeight]
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem root_radial_inverse_eq_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagLift v ((offdiagGram v)⁻¹*ᵥrootRadialCoordinates H v)=
      ∑r,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r := by
  rw [←sum_smul_inverseCoordinateReceiver_eq_lift]
  simp only [rootRadialCoordinates,initialFreshInverseRootCoefficient_eq_weighted,
    signedFreshInverseRootCoefficient,smul_smul]
  rfl

/-- The true inverse leaves two finite-prefix errors: the polynomial
difference on the radial coordinates and the entire prefix on used columns. -/
theorem root_prefix_eq_inverse_add_errors (hd : d≠0) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (r : ℕ) :
    let U := aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ r)
    offdiagLift v (U*ᵥrootSingleCombinedInitialCoordinates H v)=
      (∑i,(sqRadius (v i)-1) • initialFreshInverseRootCoefficient H v i)+
      offdiagLift v ((U-(offdiagGram v)⁻¹)*ᵥrootRadialCoordinates H v)-
      offdiagLift v (U*ᵥinitialUsedColumnCoordinates H v) := by
  intro U
  rw [root_coordinates_eq_sub hd,Matrix.mulVec_sub,map_sub,Matrix.sub_mulVec,map_sub,←root_radial_inverse_eq_sum]
  abel

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `prefix_bounds` -/

section

/-! # Spectral and annular bounds for a genuine root prefix -/

open Matrix Filter MeasureTheory Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion CompressedLiftGram OriginalEstimatesProof HorizontalSourceMoments
  VerticalLongFiniteCoefficients FreshBoundaryCovariance MPInverse HorizontalMPEvolution
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.FreshQuadraticGate
  RemainingScaffold.VerticalLong.SingleHitDefect RadialGaussianStein
  VerticalTailVariance MiddleTailSourceVariance
variable {d m n : ℕ}

theorem root_prefix_norm {G : Mat m} {γ : ℝ} (hg : 1/4≤γ) (hu : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))) (l : ℕ) :
    ‖aeval G (rawPrimitivePrefixPolynomial γ l)‖ ≤ 20000*(l+1:ℝ)^2 := by
  unfold rawPrimitivePrefixPolynomial
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have hb (k : ℕ) (hk : k∈Finset.range (l+1)) :
      ‖aeval G (rawMPPrimitivePolynomial γ k)‖ ≤ 20000*(l+1:ℝ) := by
    have hk' : (k:ℝ) ≤ l := by exact_mod_cast (show k≤ l by have h:=Finset.mem_range.mp hk; omega)
    apply (norm_rawPrimitive_le_geometric hg hu hG k).trans
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans (by linarith)
  apply (Finset.sum_le_sum hb).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem root_prefix_error_norm {G : Mat m} {γ : ℝ} (hg : 1/4≤γ) (hu : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))) (l : ℕ) :
    ‖aeval G (rawPrimitivePrefixPolynomial γ l)-G⁻¹‖ ≤ 100000*(l+1:ℝ)^3*(15/16:ℝ)^l := by
  have h0 := (norm_sub_le (aeval G (rawPrimitivePrefixPolynomial γ l)) G⁻¹).trans
    (add_le_add (root_prefix_norm hg hu hG l) (norm_inverse_le_of_mp_window hg hu hG))
  rcases l with _|(_|j)
  · norm_num at h0 ⊢
    linarith
  · norm_num at h0 ⊢
    linarith
  · have hh := norm_rawPrimitivePrefix_sub_inverse_le_of_mp_window hg hu hG (j+1) (by omega)
    apply hh.trans
    push_cast
    rw [pow_succ (15/16:ℝ) (j+1)]
    change 50000*((j:ℝ)+1+2)^3 * (15/16:ℝ)^(j+1) ≤ _
    have hbase : ((j:ℝ)+1+2)^3 = ((j:ℝ)+1+1+1)^3 := by ring
    rw [hbase]
    nlinarith only [mul_nonneg (show 0≤((j:ℝ)+1+1+1)^3 by positivity)
      (show 0≤(15/16:ℝ)^(j+1) by positivity)]

theorem root_lift_norm_sq {γ : ℝ} (v : Fin m → Fin d → ℝ) (hg : 1/4≤γ) (hu : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (A : Mat m) (w : Fin m → ℝ) :
    ‖offdiagLift v (A*ᵥw)‖^2 ≤ 4*‖A‖^2*(∑r,w r^2) := by
  let M := offdiagLift v (A*ᵥw)
  let F := frobInner M M
  have hF : 0≤ F := frobInner_self_nonneg M
  have hq := QFBound_of_frobInner_self_le (offdiagLift_isSymm v (A*ᵥw)) (Real.sqrt_nonneg F)
    (Real.sq_sqrt hF).ge
  have h := pow_le_pow_left₀ (norm_nonneg M) (norm_le_of_qfBound hq (Real.sqrt_nonneg _)) 2
  rw [Real.sq_sqrt hF] at h
  exact h.trans (by simpa only [M,F,dotProduct,←sq] using offdiagLift_mulVec_frob_le_of_mp_window v hg hu hG A w)

noncomputable def deletedRadialEnergy (H : FramedCombination) (v : Fin (n+1) → Fin d → ℝ) : ℝ :=
  ∑r, frobInner (evaluateFramed (deleteRow r v) (initialRootWeightedSource d H))
    (evaluateFramed (deleteRow r v) (initialRootWeightedSource d H))

theorem root_radial_coordinates_sq_annulus (H : FramedCombination) (v : Fin (n+1) → Fin d → ℝ)
    (ha : ∀r,sqRadius (v r)∈Set.Icc (1/2:ℝ) 2) :
    (∑r,(rootRadialCoordinates H v r)^2) ≤ 4*deletedRadialEnergy H v := by
  unfold deletedRadialEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let X := evaluateFramed (deleteRow r v) (initialRootWeightedSource d H)
  have he : actualFreshCoefficient (initialRootWeightedSource d H) v r=(v r) ⬝ᵥ (X*ᵥv r) :=
    signedRootPairFresh_eq_deleted_quadratic _ v r
  have haz := ha r
  obtain ⟨hlo,hhi⟩ := haz
  have h1 : (sqRadius (v r)-1)^2 ≤ 1 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ 2-sqRadius (v r)) (by linarith : 0 ≤ sqRadius (v r))]
  have h2 := quadratic_sq_le_frobInner_self X (v r)
  rw [←sqRadius_eq_dot] at h2
  have hr : (sqRadius (v r))^2 ≤ 4 := by nlinarith only [sq_nonneg (sqRadius (v r)),mul_nonneg (by linarith : 0 ≤ 2-sqRadius (v r)) (by linarith : 0 ≤ 2+sqRadius (v r))]
  rw [rootRadialCoordinates,he,mul_pow]
  exact (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one).trans (by
    rw [one_mul,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left hr (frobInner_self_nonneg _))

theorem deleted_radial_energy {D : ℕ} (hd : 0< d) {γ B : ℝ} (hg : 0≤γ)
    (hcal : (n:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (r : ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) (newestRootDepth r)
    Integrable (deletedRadialEnergy (d:=d) (n:=n) H) (gaussianSample d (n+1)) ∧
    (∫v,deletedRadialEnergy H v ∂gaussianSample d (n+1)) ≤
      (n+1:ℝ)*(8*(D+1:ℝ)^2*B^2*d*γ^r) := by
  intro H
  let P := initialRootWeightedSource d H
  let F := fun t : Fin n → Fin d → ℝ => frobInner (evaluateFramed t P) (evaluateFramed t P)
  have hi : Integrable F (gaussianSample d n) := by
    simpa only [pow_one] using frob_pow_integrable _ (evaluateFramed_isPolyFn P) 1
  have hmap (i : Fin (n+1)) := gaussianSample_select_measurePreserving (d:=d) i.succAboveEmb
  have hi' (i : Fin (n+1)) : Integrable (fun v => F (deleteRow i v)) (gaussianSample d (n+1)) :=
    (hmap i).integrable_comp_of_integrable hi
  have hF : (∫t,F t ∂gaussianSample d n) ≤ 8*(D+1:ℝ)^2*B^2*d*γ^r := by
    have he (t : Fin n → Fin d → ℝ) :
        evaluateFramed t P=weightedLevel t (newestRootDepth r)
          (fun τ => initialRootExclusionWeight d (frameOf (newestRootDepth r) τ)) (properHorizontalPolynomial b D f) := by
      rw [show P=weightedSourceCombination (initialRootExclusionWeight d) H from rfl,evaluate_weightedSourceCombination]
      unfold H weightedHorizontalEvaluation sourceMap
      rw [Finsupp.linearCombination_mapDomain]
      cases r <;> rfl
    dsimp only [F]
    simp_rw [he]
    have hh := weighted_level_energy_decay (D:=D) hd hg hcal f hf hm b hb (newestRootDepth r) (fun τ => initialRootExclusionWeight d (frameOf (newestRootDepth r) τ))
      (by norm_num : (0:ℝ)≤2) (fun j hj a => initialRootExclusionWeight_abs_le _ _)
    have hx : (newestRootDepth r).elim 0 (fun x => x+1)=r := by cases r <;> rfl
    exact hh.trans_eq (by rw [hx]; ring)
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i),?_⟩
  change (∫v,∑i,F (deleteRow i v) ∂gaussianSample d (n+1))≤_
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  have he (i : Fin (n+1)) : (∫v,F (deleteRow i v) ∂gaussianSample d (n+1)) = ∫t,F t ∂gaussianSample d n := by
    have hh := integral_map (μ:=gaussianSample d (n+1)) (hmap i).measurable.aemeasurable (by rw [(hmap i).map_eq]; exact hi.aestronglyMeasurable)
    rw [(hmap i).map_eq] at hh
    exact hh.symm
  simp_rw [he]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    (Finset.sum_le_sum (s:=Finset.univ (α:=Fin (n+1))) (fun _ _ => hF))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
