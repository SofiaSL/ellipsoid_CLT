import roadmap.critical_vertical_native_score

/-! The exact second moment of the complete native scalar is a sum over pairs of nearby
row counts. The row count includes the added root and stem in every wrapped summand. -/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion HorizontalPins HorizontalSpaceSupport
  HorizontalStemExpansion VerticalRawEvaluation OriginalEstimatesProof MPInverse AngularProjection
  Quantitative.polynomialWitness

open private centeredPath_poly from roadmap.angular
open private sum_right from roadmap.critical_chain_orthogonality
open private pair_smul_right from roadmap.critical_vertical_scalar_polynomial

variable {d m : ℕ}

/-- The unwrapped source and the wrapped stem at each actual raw depth. -/
def nativePieceShape {N : ℕ} (τ : FramedShape) : Option (Fin (N+1)) → FramedShape
  | none => τ
  | some l => FramedShape.stem l.val τ.wrap

/-- Effective row count of one contribution to the native polynomial score. -/
def nativePieceCost {N : ℕ} (τ : FramedShape) : Option (Fin (N+1)) → ℕ
  | none => τ.squares
  | some l => τ.squares+l.val+1

theorem nativePieceCost_eq_squares {N : ℕ} (τ : FramedShape) (t : Option (Fin (N+1))) :
    nativePieceCost τ t = (nativePieceShape τ t).squares := by
  cases t with
  | none => rfl
  | some l =>
    simp only [nativePieceCost,nativePieceShape,FramedShape.stem_squares]
    change _ = l.val+(τ.squares+1)
    omega

private theorem piece_as_word {N : ℕ} {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (a : Option (Fin (N+1))) :
    ∃ (j : ℕ) (f : DerivationTree →₀ ℝ) (w : Fin j → f.support), 0 < j ∧
      wordShape w = (nativePieceShape τ a).toShape ∧
      (∑ i, (w i).val.cost) = nativePieceCost τ a := by
  cases a with
  | none =>
    obtain ⟨j,hj,ts,hp,rfl⟩ := hτ
    let U := Finset.univ.image ts
    let f : DerivationTree →₀ ℝ := Finsupp.indicator U (fun _ _ => 1)
    have ht (i : Fin j) : ts i ∈ f.support := by
      apply Finsupp.mem_support_iff.mpr
      change Finsupp.indicator U _ (ts i) ≠ 0
      rw [Finsupp.indicator_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ : ts i ∈ U)]
      norm_num
    let w := fun i : Fin j => (⟨ts i,ht i⟩ : f.support)
    exact ⟨j,f,w,by omega,rfl,(horizontalChain_squares f j w).symm⟩
  | some l =>
    let t := horizontalStemTree l.val τ
    let f : DerivationTree →₀ ℝ := Finsupp.single t 1
    let w : Fin 1 → f.support := fun _ => ⟨t,by simp [f]⟩
    refine ⟨1,f,w,by decide,?_,?_⟩
    · change (FramedShape.chain (List.ofFn (fun _ : Fin 1 => Cactus.encode t))).toShape = _
      rw [HorizontalChainGeometry.chain_one_eq,horizontalStemTree_encode l.val hτ]
      rfl
    · rw [Fin.sum_univ_one]
      exact HomogeneousSourceSlices.horizontalStemTree_cost_of_proper l.val hτ

/-- One formula covers both source and wrapped pieces in either factor, even for
different path lengths and different source shapes. -/
theorem native_piece_cross_moment_zero (hd : 0 < d) {N M : ℕ} {τ σ : FramedShape}
    (hτ : ProperHorizontalShape τ) (hσ : ProperHorizontalShape σ)
    (a : Option (Fin (N+1))) (b : Option (Fin (M+1))) (γ θ : ℝ) (L R : ℕ)
    (hc : nativePieceCost σ b + L + R + 2 < nativePieceCost τ a) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (centeredPath v γ L) ((nativePieceShape τ a).toShape.matrix v) *
      frobInner (centeredPath v θ R) ((nativePieceShape σ b).toShape.matrix v) ∂gaussianSample d m) = 0 := by
  obtain ⟨j,f,w,hj,hw,hw'⟩ := piece_as_word hτ a
  obtain ⟨k,g,u,hk,hu,hu'⟩ := piece_as_word hσ b
  rw [← hw,← hu]
  exact word_path_cross_moment_zero hd hj hk w u γ θ L R (by rwa [hu',hw'])

private noncomputable def pieceWeight (γ : ℝ) (N : ℕ) : Option (Fin (N+1)) → ℝ
  | none => (1-γ)⁻¹*γ
  | some l => rawPathCutMultiplier γ N l.val * (-1:ℝ)^l.val

abbrev NativeSlot (H : FramedCombination) (d : ℕ) :=
  Option (Fin (⌈1280*Real.log (d:ℝ)⌉₊ + 1)) × H.support

noncomputable def nativeTerm (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) (a : NativeSlot H d) : ℝ :=
  (pieceWeight γ _ a.1 * H a.2.val) *
    frobInner (centeredPath v γ (mpLongInverseCap 1280 d 0)) ((nativePieceShape a.2.val a.1).toShape.matrix v)

private theorem nativeTerm_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (a : NativeSlot H d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => nativeTerm v γ H a) := by
  unfold nativeTerm
  apply IsPolyFn.smul
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun b _ =>
    (centeredPath_poly hd γ _ i b).mul ((nativePieceShape a.2.val a.1).toShape.matrix_isPolyFn i b)

/-- Samplewise expansion into the original signed atoms of both parts of the receiver. -/
theorem nativePathScalar_sum (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    nativePathScalar v γ H = (d:ℝ)⁻¹ * ∑ a : NativeSlot H d, nativeTerm v γ H a := by
  rw [nativePathScalar,frobInner_smul_left]
  congr 1
  simp only [nativeReceiver,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,verticalLevel,
    evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,frobInner_add_right,sum_right,pair_smul_right]
  rw [Fintype.sum_prod_type,Fintype.sum_option,add_comm]
  congr 1
  · simp only [nativeTerm,pieceWeight,nativePieceShape,Finset.mul_sum,mul_assoc]
    exact (Finset.sum_coe_sort H.support _).symm
  · simp only [nativeTerm,pieceWeight,nativePieceShape,Finset.mul_sum]
    let N := ⌈1280*Real.log (d:ℝ)⌉₊
    let P := centeredPath v γ (mpLongInverseCap 1280 d 0)
    let F := fun l => ∑ τ ∈ H.support, rawPathCutMultiplier γ N l *
      (H τ*((-1:ℝ)^l*frobInner P ((FramedShape.stem l τ.wrap).toShape.matrix v)))
    change ∑ l ∈ Finset.range (N+1), F l = _
    rw [←Fin.sum_univ_eq_sum_range F (N+1)]
    apply Finset.sum_congr rfl
    intro l _
    unfold F
    rw [←Finset.sum_coe_sort H.support]
    exact Finset.sum_congr rfl (fun τ _ => by dsimp [P,N]; ring)

/-- Exact second moment of the complete signed polynomial, with every out-of-band
source/source, source/stem and stem/stem pair removed. -/
theorem native_second_moment_band (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    let L := mpLongInverseCap 1280 d 0
    let n := fun a : NativeSlot H d => nativePieceCost a.2.val a.1
    (∫ v : Fin m → Fin d → ℝ, (nativePathScalar v γ H)^2 ∂gaussianSample d m) =
      ((d:ℝ)⁻¹)^2 * ∑ a : NativeSlot H d, ∑ b ∈ Finset.univ.filter (fun b : NativeSlot H d =>
        n a ≤ n b+2*L+2 ∧ n b ≤ n a+2*L+2),
        ∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a * nativeTerm v γ H b ∂gaussianSample d m := by
  intro L n
  have hI (a b : NativeSlot H d) := ((nativeTerm_poly (m:=m) hd γ H a).mul (nativeTerm_poly hd γ H b)).integrable
  have hoff (a b : NativeSlot H d) (hc : n b+2*L+2 < n a) :
      (∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a*nativeTerm v γ H b ∂gaussianSample d m) = 0 := by
    have h := native_piece_cross_moment_zero (m:=m) hd (horizontalSpace_support hH _ a.2.property)
      (horizontalSpace_support hH _ b.2.property) a.1 b.1 γ γ L L (by change n b+L+L+2 < n a; omega)
    simp only [nativeTerm,mul_mul_mul_comm (pieceWeight .. * H _) _ (pieceWeight .. * H _) _,
      integral_const_mul]
    rw [show mpLongInverseCap 1280 d 0 = L from rfl,h,mul_zero]
  have he (v : Fin m → Fin d → ℝ) : nativePathScalar v γ H ^ 2 =
      ((d:ℝ)⁻¹)^2 * ∑ a : NativeSlot H d, ∑ b : NativeSlot H d, nativeTerm v γ H a*nativeTerm v γ H b := by
    rw [nativePathScalar_sum,mul_pow]
    congr 1
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hI a b))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hI a b)]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro b _ hb
  have hbad : ¬(n a ≤ n b+2*L+2 ∧ n b ≤ n a+2*L+2) := by simpa using hb
  by_cases hab : n a ≤ n b+2*L+2
  · have hba : n a+2*L+2 < n b := by omega
    simpa only [mul_comm (nativeTerm _ γ H a)] using hoff b a hba
  · exact hoff a b (lt_of_not_ge hab)

/-- Unnormalized sum of the paired integrals left by the exact cost-band identity. -/
noncomputable def nativeBandSum (d m : ℕ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  let n := fun a : NativeSlot H d => nativePieceCost a.2.val a.1
  let L := mpLongInverseCap 1280 d 0
  ∑ a : NativeSlot H d, ∑ b ∈ Finset.univ.filter (fun b : NativeSlot H d =>
    n a ≤ n b+2*L+2 ∧ n b ≤ n a+2*L+2),
    ∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a * nativeTerm v γ H b ∂gaussianSample d m

/-- The cost-band sum has power below the Markov threshold by a positive amount.
At scalar power 1/5 the threshold on this unnormalized sum is 12/5. -/
def NativeBandPower (β ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ η A : ℝ, 0 < η ∧ 0 ≤ A ∧ ∀ᶠ d in atTop,
    nativeBandSum d (m d) (aspect d (m d)) (source ε c S d) ≤ A*(d:ℝ)^(2+2*β-η)

open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- A power saving in the one explicit signed band gives the required original-sample
scalar bound with failure probability tending to zero at the saved power. -/
theorem native_path_of_band_power {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hband : NativeBandPower β ε m c (witness hε hu).size) :
    NativePathPower β ε m c (witness hε hu).size := by
  obtain ⟨η,A,hη,hA,hB⟩ := hband
  let S := (witness hε hu).size
  refine ⟨1,zero_le_one,?_⟩
  have ht := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul A
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,hB] with d h hb
  let H := source ε c S d
  let γ := aspect d (m d)
  let Z := fun (v : Fin (m d) → Fin d → ℝ) => nativePathScalar v γ H
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ h.2.2.1)
  have he : (∫ v, (Z v)^2 ∂gaussianSample d (m d)) =
      ((d:ℝ)⁻¹)^2 * nativeBandSum d (m d) γ H := native_second_moment_band h.1 γ H hH
  have hM : (∫ v, |Z v|^2 ∂gaussianSample d (m d)) ≤
      ((d:ℝ)⁻¹)^2 * (A*(d:ℝ)^(2+2*β-η)) := by
    simp only [sq_abs,he]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    (fun v => |Z v|) (fun v => abs_nonneg _) 2
    (by simpa only [sq_abs] using ((nativePathScalar_poly (m:=m d) h.1 γ H).pow 2).integrable)
    ((d:ℝ)^β) _ (Real.rpow_pos_of_pos hd0 _) hM
  simp only [one_mul,not_le]
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  rw [←Real.rpow_natCast ((d:ℝ)^β) 2, ←Real.rpow_mul hd0.le,
    ←Real.rpow_natCast ((d:ℝ)⁻¹) 2,←Real.rpow_neg_one,←Real.rpow_mul hd0.le]
  change _ = A*(d:ℝ)^(-η)
  rw [show (d:ℝ)^(-1*(2:ℕ):ℝ)*(A*(d:ℝ)^(2+2*β-η)) =
    A*((d:ℝ)^(-1*(2:ℕ):ℝ)*(d:ℝ)^(2+2*β-η)) by ring,
    ←Real.rpow_add hd0,mul_div_assoc,←Real.rpow_sub hd0]
  congr 2
  push_cast
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
