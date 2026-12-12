import roadmap.critical_vertical_scalar_polynomial
import roadmap.critical_word_volume
import roadmap.critical_two_row_covariance
import roadmap.critical_row_hermite

/-! An inverse Gram path of length l meets at most l+1 distinct sample rows.
A horizontal word with more occupied rows integrates to zero against that path.
The result retains the original sample on both sides of the contraction. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Graph.BipartiteShape Quantitative ProperRecursion
  OriginalEstimatesProof Graph.HorizontalPins Graph.GramRankOne Graph.MPInverse
  Quantitative.polynomialWitness AngularProjection

open private sum_right from roadmap.critical_chain_orthogonality
open private traceFreeGram_poly sampleNorm_poly centeredPath_poly from roadmap.angular

variable {d m : ℕ}

private def usesRows (S : Finset (Fin m)) (Q : (Fin m → Fin d → ℝ) → ℝ) : Prop :=
  ∀ v w, (∀ r ∈ S, v r = w r) → Q v = Q w

private theorem sparse_hermite_mean (S : Finset (Fin m)) (F : FourierIndex d m)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q) (hS : usesRows S Q)
    (hc : S.card < rowVolume F) :
    (∫ v, coordinateHermite F v * Q v ∂gaussianSample d m) = 0 := by
  classical
  obtain ⟨r,hr,hout⟩ := Finset.not_subset.mp (fun h =>
    hc.not_ge (Finset.card_le_card h : rowVolume F ≤ S.card))
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hr).2
  cases m with
  | zero => exact Fin.elim0 r
  | succ m =>
    apply integral_fresh_mul_zero (gaussianPoint d) r _ _ ((coordinateHermite_isPolyFn F).mul hQ).integrable
    · intro w
      have hrow : (F r) ≠ 0 := fun he => ha (congrFun he a)
      have hcent := RowMoments.integral_rowHermite_mul (F r) 0
      have hmean : (∫ x, RowMoments.rowHermite (F r) x ∂gaussianPoint d) = 0 := by
        simpa [RowMoments.rowHermite,hrow] using hcent
      have hcut (x : Fin d → ℝ) : coordinateHermite F (r.insertNth x w) =
          RowMoments.rowHermite (F r) x * coordinateHermite (fun i => F (r.succAbove i)) w := by
        simp [coordinateHermite,Fin.prod_univ_succAbove _ r,RowMoments.rowHermite]
      simp only [hcut,integral_mul_const,hmean,zero_mul]
    · intro w
      refine ⟨Q (r.insertNth 0 w),fun x => hS _ _ (fun t ht => ?_)⟩
      have htr : t ≠ r := fun he => hout (he ▸ ht)
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq htr
      simp

/-- Any scalar polynomial depending on fewer rows than the cost of a fixed native word
has zero covariance with every entry of that word. -/
theorem word_sparse_row_mean_zero {j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (w : Fin j → f.support) (i b : Fin d) (S : Finset (Fin m)) (Q : (Fin m → Fin d → ℝ) → ℝ)
    (hQ : IsPolyFn Q) (hS : ∀ v u, (∀ r ∈ S, v r = u r) → Q v = Q u)
    (hc : S.card < ∑ a, (w a).val.cost) :
    (∫ v, (wordShape w).matrix v i b * Q v ∂gaussianSample d m) = 0 := by
  let g := (TerminalChain.word_fourier_geometry hj w).1
  let c := (wordShape w).matrixFourier g i b (m:=m)
  have hentry (v : Fin m → Fin d → ℝ) : (wordShape w).matrix v i b * Q v =
      ∑ F ∈ c.support, c F * (coordinateHermite F v * Q v) := by
    rw [← fourierEval_matrixFourier (wordShape w) g,fourierEval_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc ..)
  simp_rw [hentry]
  rw [integral_finsetSum _ (fun F _ => (((coordinateHermite_isPolyFn F).mul hQ).smul (c F)).integrable)]
  apply Finset.sum_eq_zero
  intro F hF
  rw [integral_const_mul,sparse_hermite_mean S F Q hQ hS, mul_zero]
  rwa [word_fourier_row_volume hj w i b F (Finsupp.mem_support_iff.mp hF)]

private theorem gram_rows (hd : 0 < d) (i j : Fin m) (v w : Fin m → Fin d → ℝ)
    (hi : v i = w i) (hj : v j = w j) : traceFreeGram v i j = traceFreeGram w i j := by
  have he (z : Fin m → Fin d → ℝ) := gramMatrix_eq_traceFreeGram_add_rankOne hd.ne' z
  have hx (z : Fin m → Fin d → ℝ) : traceFreeGram z = gramMatrix z -
      (d:ℝ)⁻¹ • vecMulVec (sampleNormVector z) (sampleNormVector z) :=
    eq_sub_of_add_eq (he z).symm
  simp [hx,gramMatrix,vecMulVec_apply,sampleNormVector_eq_constraint_one,constraintMap_apply,hi,hj]

private theorem norm_rows (r : Fin m) (v w : Fin m → Fin d → ℝ) (hr : v r = w r) :
    sampleNormVector v r = sampleNormVector w r := by
  simp [sampleNormVector_eq_constraint_one,constraintMap_apply,hr]

private theorem power_norm_poly (hd : 0 < d) (k : ℕ) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (((traceFreeGram v)^k *ᵥ sampleNormVector v) r)) := by
  simp only [Matrix.mulVec,dotProduct]
  exact IsPolyFn.sum _ fun p _ => (IsPolyFn.matrix_pow (traceFreeGram_poly hd) k r p).mul
    (sampleNorm_poly p)

private def sparseTestZero (n : ℕ) (A : (Fin m → Fin d → ℝ) → ℝ) : Prop :=
  ∀ (S : Finset (Fin m)) (Q : (Fin m → Fin d → ℝ) → ℝ), IsPolyFn Q → usesRows S Q →
    S.card < n → (∫ v, A v * Q v ∂gaussianSample d m) = 0

/-- A k-step centered Gram path begun at a row already in S adds at most k new
rows to the test. Repeated labels can only improve this count. -/
private theorem power_path_mean (hd : 0 < d) {n : ℕ} {A : (Fin m → Fin d → ℝ) → ℝ}
    (hA : IsPolyFn A) (hzero : sparseTestZero n A) (k : ℕ)
    (S : Finset (Fin m)) (r : Fin m) (hr : r ∈ S) (Q : (Fin m → Fin d → ℝ) → ℝ)
    (hQ : IsPolyFn Q) (hS : usesRows S Q) (hc : S.card+k < n) :
    (∫ v, A v *
      (Q v * (((traceFreeGram v)^k *ᵥ sampleNormVector v) r)) ∂gaussianSample d m) = 0 := by
  induction k generalizing S r Q with
  | zero =>
    simp only [pow_zero,one_mulVec]
    exact hzero S _ (hQ.mul (sampleNorm_poly r))
      (fun v u hu => congrArg₂ _ (hS v u hu) (norm_rows r v u (hu r hr))) (by simpa using hc)
  | succ k ih =>
    have hex (v : Fin m → Fin d → ℝ) : A v *
        (Q v * (((traceFreeGram v)^(k+1) *ᵥ sampleNormVector v) r)) =
        ∑ t, A v *
          ((Q v*traceFreeGram v r t)*(((traceFreeGram v)^k *ᵥ sampleNormVector v) t)) := by
      rw [pow_succ',←mulVec_mulVec]
      change _ * (_ * ∑ t : Fin m, traceFreeGram v r t * _) = _
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [hex]
    rw [integral_finsetSum _ (fun t _ => ?_)]
    · apply Finset.sum_eq_zero
      intro t _
      apply ih (insert t S) t (Finset.mem_insert_self ..) _ (hQ.mul (traceFreeGram_poly hd r t))
      · intro v u hu
        exact congrArg₂ _ (hS _ _ (fun a ha => hu a (Finset.mem_insert_of_mem ha)))
          (gram_rows hd _ _ _ _ (hu r (Finset.mem_insert_of_mem hr)) (hu t (Finset.mem_insert_self ..)))
      · have := Finset.card_insert_le t S
        omega
    · exact (hA.mul ((hQ.mul (traceFreeGram_poly hd r t)).mul
        (power_norm_poly hd k t))).integrable

private theorem weighted_entry_poly (hd : 0 < d) (p : ℝ[X]) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (aeval (traceFreeGram v) p *ᵥ sampleNormVector v) r) := by
  simp only [Polynomial.aeval_eq_sum_range,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun k _ => (power_norm_poly hd k r).smul _

private theorem polynomial_path_mean (hd : 0 < d) {n : ℕ} {A : (Fin m → Fin d → ℝ) → ℝ}
    (hA : IsPolyFn A) (hzero : sparseTestZero n A) (r : Fin m) (p : ℝ[X])
    (S : Finset (Fin m)) (hr : r ∈ S) (Q : (Fin m → Fin d → ℝ) → ℝ)
    (hQ : IsPolyFn Q) (hS : usesRows S Q) (hc : S.card+p.natDegree < n) :
    (∫ v, A v * (Q v*
      ((aeval (traceFreeGram v) p *ᵥ sampleNormVector v) r)) ∂gaussianSample d m) = 0 := by
  let Z := fun k (v : Fin m → Fin d → ℝ) => A v *
    (Q v*(((traceFreeGram v)^k *ᵥ sampleNormVector v) r))
  have hi (k : ℕ) : Integrable (Z k) (gaussianSample d m) :=
    (hA.mul (hQ.mul (power_norm_poly hd k r))).integrable
  have he (v : Fin m → Fin d → ℝ) : A v * (Q v*
      ((aeval (traceFreeGram v) p *ᵥ sampleNormVector v) r)) =
      ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * Z k v := by
    simp only [Polynomial.aeval_eq_sum_range,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp [Z]; ring)
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  apply Finset.sum_eq_zero
  intro k hk
  rw [integral_const_mul]
  suffices (∫ v, Z k v ∂gaussianSample d m) = 0 by rw [this,mul_zero]
  exact power_path_mean hd hA hzero k S r hr Q hQ hS (by have := Finset.mem_range.mp hk; omega)

private noncomputable def pathEntry (p : ℝ[X]) (i b : Fin d) (r : Fin m) (v : Fin m → Fin d → ℝ) :=
  (v r i*v r b)*((aeval (traceFreeGram v) p *ᵥ sampleNormVector v) r)

private theorem pathEntry_poly (hd : 0 < d) (p : ℝ[X]) (i b : Fin d) (r : Fin m) :
    IsPolyFn (pathEntry p i b r) :=
  ((IsPolyFn.coord r i).mul (IsPolyFn.coord r b)).mul (weighted_entry_poly hd p r)

private theorem path_shift_zero (hd : 0 < d) {n : ℕ} {A : (Fin m → Fin d → ℝ) → ℝ}
    (hA : IsPolyFn A) (hzero : sparseTestZero n A) (p : ℝ[X]) (i b : Fin d) (r : Fin m) :
    sparseTestZero (n-(p.natDegree+1)) (fun v => A v * pathEntry p i b r v) := by
  intro S Q hQ hS hc
  let T := insert r S
  let U := fun (v : Fin m → Fin d → ℝ) => Q v*(v r i*v r b)
  have he (v : Fin m → Fin d → ℝ) : A v * pathEntry p i b r v * Q v =
      A v*(U v*((aeval (traceFreeGram v) p *ᵥ sampleNormVector v) r)) := by unfold U pathEntry; ring
  simp_rw [he]
  apply polynomial_path_mean hd hA hzero r p T (Finset.mem_insert_self ..) U
    (hQ.mul ((IsPolyFn.coord r i).mul (IsPolyFn.coord r b)))
  · intro v u hu
    simp only [U,hu r (Finset.mem_insert_self ..),hS v u (fun t ht => hu t (Finset.mem_insert_of_mem ht))]
  · have h := Finset.card_insert_le r S
    dsimp [T]; omega

private abbrev PathSlot (d m : ℕ) := Fin d × Fin d × Fin m

private noncomputable def wordTerm {j : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin j → f.support)
    (p : ℝ[X]) (a : PathSlot d m) (v : Fin m → Fin d → ℝ) :=
  (wordShape w).matrix v a.1 a.2.1 * pathEntry p a.1 a.2.1 a.2.2 v

private theorem wordTerm_poly (hd : 0 < d) {j : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin j → f.support)
    (p : ℝ[X]) (a : PathSlot d m) : IsPolyFn (wordTerm w p a) :=
  ((wordShape w).matrix_isPolyFn _ _).mul (pathEntry_poly hd p _ _ _)

private theorem sum_wordTerm {j : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin j → f.support)
    (γ : ℝ) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    frobInner (centeredPath v γ L) ((wordShape w).matrix v) =
      ∑ a : PathSlot d m, wordTerm w (mpInversePolynomial γ L) a v := by
  simp only [Fintype.sum_prod_type,wordTerm]
  have ht : ((wordShape w).matrix v).trace = 0 := by
    simp [wordShape,Matrix.trace,Matrix.diag,FramedShape.matrix_diag_eq_zero]
  rw [centeredPath, verticalTraceFreePart,frobInner_comm,frobInner_sub_right]
  simp only [show ∀ c : ℝ, frobInner ((wordShape w).matrix v) (c • (1:Mat d)) = 0 by
    intro c; rw [frobInner_comm,frobInner_smul_left,frobInner_one_left,ht,mul_zero],sub_zero]
  simp only [frobInner_eq_sum,liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun r _ => by dsimp [pathEntry]; ring)))

/-- The centered inverse path has exactly zero mean against every word whose total
tree cost is greater than the maximum number of rows in one path. -/
theorem word_centered_path_mean_zero (hd : 0 < d) {j : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 0 < j) (w : Fin j → f.support) (γ : ℝ) (L : ℕ)
    (hc : L+1 < ∑ a, (w a).val.cost) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (centeredPath v γ L) ((wordShape w).matrix v)
      ∂gaussianSample d m) = 0 := by
  let p := mpInversePolynomial γ L
  simp_rw [sum_wordTerm]
  rw [integral_finsetSum _ (fun a _ => (wordTerm_poly hd w p a).integrable)]
  apply Finset.sum_eq_zero
  intro a _
  have hz := path_shift_zero hd ((wordShape w).matrix_isPolyFn a.1 a.2.1)
    (word_sparse_row_mean_zero hj w a.1 a.2.1) p a.1 a.2.1 a.2.2 ∅ (fun _ => 1) (IsPolyFn.const 1)
    (fun _ _ _ => rfl) (by simp; have := mpInversePolynomial_natDegree_le γ L; dsimp [p]; omega)
  simpa only [mul_one,wordTerm,p] using hz

/-- The source part of the signed path scalar has zero mean on every horizontal level
longer than L+1. This also holds for every individual word whose total cost exceeds L+1,
including words at shorter horizontal levels. -/
theorem source_level_centered_path_mean_zero (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (γ : ℝ) (L j : ℕ) (hcost : L+1 < j) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (centeredPath v γ L)
      (evaluateFramed v (properHorizontalChain f j)) ∂gaussianSample d m) = 0 := by
  let a := fun w : Fin j → f.support => ∏ t, f (w t).val
  have he (v : Fin m → Fin d → ℝ) : frobInner (centeredPath v γ L)
      (evaluateFramed v (properHorizontalChain f j)) =
      ∑ w, a w * frobInner (centeredPath v γ L) ((wordShape w).matrix v) := by
    simp only [properHorizontalChain,map_sum,evaluateFramed,Finsupp.linearCombination_single,sum_right]
    exact Finset.sum_congr rfl (fun w _ => by
      rw [frobInner_comm,frobInner_smul_left,frobInner_comm]
      rfl)
  simp_rw [he]
  rw [integral_finsetSum _ (fun w _ => ?_)]
  · apply Finset.sum_eq_zero
    intro w _
    have h : j ≤ ∑ t, (w t).val.cost := by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin j => 1)
        (g:=fun t => (w t).val.cost) (fun t _ => (w t).val.cost_pos))
    rw [integral_const_mul,word_centered_path_mean_zero hd (by omega) w γ L (hcost.trans_le h),mul_zero]
  · apply Integrable.const_mul
    apply IsPolyFn.integrable
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun b _ =>
      ((centeredPath_poly hd γ L i b).mul ((wordShape w).matrix_isPolyFn i b))

private theorem test_small_word {n : ℕ} {A : (Fin m → Fin d → ℝ) → ℝ}
    (hA : IsPolyFn A) (hzero : sparseTestZero n A) {j : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 0 < j) (w : Fin j → f.support) (i b : Fin d) (hc : (∑ t, (w t).val.cost) < n) :
    (∫ v, A v * (wordShape w).matrix v i b ∂gaussianSample d m) = 0 := by
  let g := (TerminalChain.word_fourier_geometry hj w).1
  let c := (wordShape w).matrixFourier g i b (m:=m)
  have he (v : Fin m → Fin d → ℝ) : A v * (wordShape w).matrix v i b =
      ∑ F ∈ c.support, c F * (A v * coordinateHermite F v) := by
    rw [←fourierEval_matrixFourier (wordShape w) g,fourierEval_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  rw [integral_finsetSum _ (fun F _ => ((hA.mul (coordinateHermite_isPolyFn F)).smul (c F)).integrable)]
  apply Finset.sum_eq_zero
  intro F hF
  rw [integral_const_mul]
  suffices (∫ v, A v*coordinateHermite F v ∂gaussianSample d m) = 0 by rw [this,mul_zero]
  let S := Finset.univ.filter (fun r => ∃ t, F r t ≠ 0)
  apply hzero S _ (coordinateHermite_isPolyFn F)
  · intro v u hu
    apply Finset.prod_congr rfl
    intro r _
    by_cases hr : r ∈ S
    · rw [hu r hr]
    · have hFr (a : Fin d) : F r a = 0 := by
        by_contra ha
        exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha⟩)
      simp only [hFr,Fin.val_zero,sampleHermite_zero,Polynomial.eval_one]
  · change rowVolume F < n
    rwa [word_fourier_row_volume hj w i b F (Finsupp.mem_support_iff.mp hF)]

/-- The uncentered second-moment matrix of the polynomial source scores is exactly
banded in total tree cost. Two paths of lengths L and N can cover at most L+N+2
rows of the larger word that the smaller word does not occupy. -/
theorem word_path_cross_moment_zero (hd : 0 < d) {j k : ℕ} {f g : DerivationTree →₀ ℝ}
    (hj : 0 < j) (hk : 0 < k) (w : Fin j → f.support) (u : Fin k → g.support)
    (γ θ : ℝ) (L N : ℕ)
    (hc : (∑ t, (u t).val.cost) + L+N+2 < ∑ t, (w t).val.cost) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (centeredPath v γ L) ((wordShape w).matrix v) *
      frobInner (centeredPath v θ N) ((wordShape u).matrix v) ∂gaussianSample d m) = 0 := by
  let p := mpInversePolynomial γ L
  let q := mpInversePolynomial θ N
  simp_rw [sum_wordTerm,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    ((wordTerm_poly hd w p a).mul (wordTerm_poly hd u q b)).integrable))]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ (fun b _ => ((wordTerm_poly hd w p a).mul (wordTerm_poly hd u q b)).integrable)]
  apply Finset.sum_eq_zero
  intro b _
  have hz := path_shift_zero hd ((wordShape w).matrix_isPolyFn a.1 a.2.1)
    (word_sparse_row_mean_zero hj w a.1 a.2.1) p a.1 a.2.1 a.2.2
  have hzz := path_shift_zero hd (wordTerm_poly hd w p a) hz q b.1 b.2.1 b.2.2
  have hgap : (∑ t, (u t).val.cost) < (∑ t, (w t).val.cost) - (p.natDegree+1) - (q.natDegree+1) := by
    have hp := mpInversePolynomial_natDegree_le γ L
    have hq := mpInversePolynomial_natDegree_le θ N
    dsimp [p,q]; omega
  have he := test_small_word ((wordTerm_poly hd w p a).mul (pathEntry_poly hd q b.1 b.2.1 b.2.2))
    hzz hk u b.1 b.2.1 hgap
  convert he using 1
  apply integral_congr_ae
  filter_upwards with v
  change wordTerm w p a v * (_ * _) = wordTerm w p a v * _ * _
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
