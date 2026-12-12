import roadmap.critical_row_physical
import roadmap.critical_mixed_leaf_covariance
import graph.gaussian.chaos_fourth_moment

/-! # Conditional Parseval identity for the nonlinear Gram row deletion

Freeze the other rows before contracting the change in the nonlinear matrix
with the deleted-sample matrix. Equal Hermite indices on the fresh row must
be summed with their signs before squaring. -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ChainEnergy

open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate
open private deleted_poly delta_poly from roadmap.critical_mixed_leaf_covariance

variable {d m : ℕ}

theorem alignmentCoefficients_zero (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) :
    alignmentCoefficients r v f K A 0 = 0 := by
  have hEntry (i j : Fin d) (F : FourierIndex d (m+1)) (h : ∀ k, F r k = 0) :
      deletedEntryFourier r f K i j F = 0 := by
    have hz : ¬ ∃ k, F r k ≠ 0 := by simp [h]
    simp only [deletedEntryFourier, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro l _
    split
    · simp [hz, Finsupp.finsetSum_apply]
    · simp
  have hrow (i j : Fin d) : restrictToRow r v (deletedEntryFourier r f K i j) 0 = 0 := by
    simp only [restrictToRow, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro F _
    by_cases h : (fun _ : Fin 1 => F r) = 0
    · have hz (k : Fin d) : F r k = 0 := congrFun (congrFun h 0) k
      simp [hEntry i j F hz]
    · exact Finsupp.single_eq_of_ne (Ne.symm h)
  simp [alignmentCoefficients, Finsupp.finsetSum_apply, hrow]

/-- The alignment with the deleted receiver has exactly zero conditional
mean before clipping the nonlinear score. -/
theorem row_alignment_mean_zero (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (A : Mat d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ x, frobInner A (evaluateFramed (r.insertNth x v) H - evaluateFramed v H)
      ∂gaussianPoint d) = 0 := by
  intro H
  rw [← (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  let c := alignmentCoefficients r v f K A
  change (∫ x : Fin 1 → Fin d → ℝ, frobInner A
    (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H) ∂gaussianSample d 1) = 0
  have hex (x : Fin 1 → Fin d → ℝ) :
      frobInner A (evaluateFramed (r.insertNth (x 0) v) H - evaluateFramed v H) = fourierEval x c :=
    alignment_eval r v f K A x
  simp_rw [hex, fourierEval_apply]
  rw [integral_finsetSum _ (fun F _ => ((coordinateHermite_isPolyFn F).smul (c F)).integrable)]
  apply Finset.sum_eq_zero
  intro F hF
  have hne : F ≠ 0 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hF (alignmentCoefficients_zero r v f K A)
  have hc := coordinateHermite_orthogonal hne
  simpa [coordinateHermite, integral_const_mul] using congrArg (fun y => c F * y) hc

open private cap_abs from roadmap.critical_mixed_leaf_covariance

/-- The clipped Gram increment costs an alignment square and a truncated
fourth power of the row's matrix change. -/
theorem capped_increment_square_le (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let A := evaluateFramed (deleteRow r v) H
    let Δ := evaluateFramed v H - A
    (upperCapped f K v - upperCapped f K (deleteRow r v))^2 ≤
      8*(frobInner A Δ)^2 + 2*(min (frobInner Δ Δ) (32*d))^2 := by
  intro H A Δ
  let x := upperCapped f K v - upperCapped f K (deleteRow r v)
  let a := frobInner A Δ
  let b := frobInner Δ Δ
  have hb : 0 ≤ b := frobInner_self_nonneg _
  have hcap : |x| ≤ 32*d :=
    (abs_sub _ _).trans (by linarith only [cap_abs f K v, cap_abs f K (deleteRow r v)])
  have hraw : |x| ≤ |CriticalGram.quadraticDefect f v K -
      CriticalGram.quadraticDefect f (deleteRow r v) K| := by
    apply (abs_min_sub_min_le_max (CriticalGram.quadraticDefect f v K) (d:ℝ)
        (CriticalGram.quadraticDefect f (deleteRow r v) K) (d:ℝ)).trans
    apply max_le le_rfl
    simpa only [sub_self, abs_zero] using abs_nonneg (CriticalGram.quadraticDefect f v K - CriticalGram.quadraticDefect f (deleteRow r v) K)
  rw [deletion_increment r v f K] at hraw
  change |x| ≤ |2*a+b| at hraw
  have h : |x| ≤ 2*|a| + min b (32*d) := by
    rcases le_total b (32*d) with h | h
    · rw [min_eq_left h]
      exact hraw.trans ((abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hb]; norm_num))
    · rw [min_eq_right h]
      linarith only [hcap, abs_nonneg a]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  change x^2 ≤ 8*a^2 + 2*(min b (32*d))^2
  nlinarith only [hs, sq_nonneg (2*|a|-min b (32*d)), sq_abs a]

/-- For the Efron–Stein test one may integrate these two terms separately.
Only the deleted source enters the receiver of the alignment in the first term. -/
theorem deletedSquareCost_le_alignment (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    deletedSquareCost d f K (m+1) ≤ ∑ r : Fin (m+1), ∫ v,
      let A := evaluateFramed (deleteRow r v) H
      let Δ := evaluateFramed v H - A
      8*(frobInner A Δ)^2 + 2*(min (frobInner Δ Δ) (32*d))^2 ∂gaussianSample d (m+1) := by
  intro H
  unfold deletedSquareCost
  apply Finset.sum_le_sum
  intro r _
  let A := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed (deleteRow r v) H
  let Δ := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed v H - A v
  have hA (i j : Fin d) : IsPolyFn (fun v => A v i j) :=
    deleted_poly r (evaluateFramed_isPolyFn H i j)
  have hΔ (i j : Fin d) : IsPolyFn (fun v => Δ v i j) :=
    delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j)
  have ha : IsPolyFn (fun v => frobInner (A v) (Δ v)) := by
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hA i j).mul (hΔ i j)
  have hb : IsPolyFn (fun v => frobInner (Δ v) (Δ v)) := by
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hΔ i j).mul (hΔ i j)
  have hi : Integrable (fun v => (min (frobInner (Δ v) (Δ v)) (32*d))^2) (gaussianSample d (m+1)) := by
    apply RemainingScaffold.ProductVariance.integrable_bounded (B := (32*(d:ℝ))^2)
      ((hb.continuous.measurable.min measurable_const).pow_const 2)
    intro v
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (frobInner_self_nonneg _) (by positivity)) (min_le_right ..) 2
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((ha.pow 2).integrable.const_mul 8).add (hi.const_mul 2))
    (.of_forall fun v => capped_increment_square_le r v f K)

open GaussianMehler GaussianPolynomialEnergy
open private parts Word frame from graph.polynomial.terminal_chain

private theorem word_row_mode_four {f : DerivationTree →₀ ℝ} {l : ℕ} (a : Word f l)
    (hb : ∀ u v, (frame a).toShape.index u v ≤ 2) (r : Fin (m+1)) (i j : Fin d)
    (F : FourierIndex d (m+1)) (hr : ∃ k, F r k ≠ 0)
    (hF : (frame a).toShape.matrixFourier hb i j F ≠ 0) :
    ∑ k, (F r k).val = 4 := by
  let T := (frame a).toShape
  have hrows : (frame a).DegreeFourRows := by
    apply FramedShape.chain_degreeFourRows
    intro τ hτ
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hτ
    exact Cactus.encode_degreeFourRows _
  rw [matrixFourier_coeff] at hF
  obtain ⟨⟨s,c⟩,hsc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hF) :
    0 < (T.matchingLabelings hb i j F).card)
  have he := (Finset.mem_filter.mp hsc).2.2.2
  change T.placedIndex hb s c = F at he
  subst F
  have hmem : r ∈ Set.range s := by
    by_contra h
    obtain ⟨k,hk⟩ := hr
    exact hk (T.placedIndex_eq_zero_of_not_mem_squareRange hb s c h k)
  obtain ⟨u,rfl⟩ := hmem
  have hdg : ∑ b, T.index u b = 4 := hrows u u.isLt
  rw [←hdg]
  symm
  apply Fintype.sum_of_injective c c.injective
  · intro b hb'
    rw [T.placedIndex_eq_zero_of_not_mem_circleRange hb s c _ hb']
    rfl
  · intro b
    exact (congrArg Fin.val (T.placedIndex_apply hb s c u b)).symm

private theorem deletedEntryFourier_degree (r : Fin (m+1)) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (i j : Fin d) {F : FourierIndex d (m+1)} (hF : F ∈ (deletedEntryFourier r f K i j).support) :
    ∑ k, (F r k).val = 4 := by
  contrapose! hF
  apply Finsupp.notMem_support_iff.mpr
  simp only [deletedEntryFourier, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro l _
  split
  · rename_i hl
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    apply mul_eq_zero_of_right
    by_cases hr : ∃ k, F r k ≠ 0
    · simp only [Finsupp.filter_apply, ite_eq_left hr]
      exact not_ne_iff.mp (fun h => hF (word_row_mode_four a _ r i j F hr h))
    · simp [hr]
  · simp

/-- With every other row fixed, each entry restored to the full nonlinear source is in
the fourth Gaussian chaos of the fresh row, uniformly in the activation and tree cutoffs. -/
theorem row_increment_quartic (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ∃ P : SamplePoly d 1, P ∈ chaosSubmodule d 4 ∧ ∀ x : Fin 1 → Fin d → ℝ,
      MvPolynomial.eval (fun y => x y.1 y.2) P =
        (evaluateFramed (r.insertNth (x 0) w) H - evaluateFramed w H) i j := by
  intro H
  let c := deletedEntryFourier r f K i j
  let deg (F : FourierIndex d (m+1)) (y : Fin 1 × Fin d) := (F r y.2).val
  let B (F : FourierIndex d (m+1)) := c F * coordinateHermite (fun s => F (r.succAbove s)) w
  refine ⟨∑ F ∈ c.support, B F • hermiteTensorPolynomial d (deg F), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro F hF
    apply Submodule.smul_mem
    have he : ∑ y, deg F y = 4 := by
      simpa only [deg,Fintype.sum_prod_type, Fin.sum_univ_one] using
        deletedEntryFourier_degree r f K i j hF
    rw [←he]
    exact hermiteTensor_mem_chaosSubmodule _ _
  · intro x
    have hx := deletedEntryFourier_eval r f K (r.insertNth (x 0) w) i j
    have hdel : deleteRow r (r.insertNth (x 0) w) = w := by
      funext u
      exact Fin.insertNth_apply_succAbove r _ _ u
    rw [hdel] at hx
    refine Eq.trans ?_ hx
    change _ = fourierEval (r.insertNth (x 0) w) c
    rw [fourierEval_apply]
    simp only [map_sum, MvPolynomial.smul_eval, hermiteTensorPolynomial_eval, Fintype.prod_prod_type,
      Fin.prod_univ_one, deg, B]
    apply Finset.sum_congr rfl
    intro F _
    unfold coordinateHermite
    rw [Fin.prod_univ_succAbove _ r]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    ring

private theorem fourth_on_one_row {ι : Type} [Fintype ι] (P : ι → SamplePoly d 1)
    (hP : ∀ i, P i ∈ chaosSubmodule d 4) (g : (Fin d → ℝ) → ℝ)
    (heval : ∀ x : Fin 1 → Fin d → ℝ, (∑ t, (MvPolynomial.eval (fun y => x y.1 y.2) (P t))^2) = g (x 0)) :
    (∫ x, (g x)^2 ∂gaussianPoint d) ≤ 9^4 * (∫ x, g x ∂gaussianPoint d)^2 := by
  let Q := ∑ t, P t^2
  have hQ (x : Fin 1 → Fin d → ℝ) : MvPolynomial.eval (fun y => x y.1 y.2) Q = g (x 0) := by
    simpa only [Q,map_sum,map_pow] using heval x
  have hmean (k : ℕ) : expectation d 1 (Q^k) = ∫ x, (g x)^k ∂gaussianPoint d := by
    simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hQ]
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' (fun x => g x ^ k)
  have hfirst := hmean 1
  simp only [pow_one] at hfirst
  rw [←hmean 2,←hfirst]
  exact fourth_hilbert_le_nine_pow 4 P hP

/-- The conditional fourth moment of the Frobenius norm of a deleted-row increment
costs only the square of its conditional energy, with a dimension-independent constant. -/
theorem row_increment_fourth (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun x => evaluateFramed (r.insertNth x w) H - evaluateFramed w H
    (∫ x, (frobInner (Δ x) (Δ x))^2 ∂gaussianPoint d) ≤
      9^4 * (∫ x, frobInner (Δ x) (Δ x) ∂gaussianPoint d)^2 := by
  intro H Δ
  choose P hP he using fun t : Fin d × Fin d => row_increment_quartic r w f K t.1 t.2
  apply fourth_on_one_row P hP (fun x => frobInner (Δ x) (Δ x))
  intro x
  simp only [he,Fintype.sum_prod_type,frobInner_eq_sum,Δ,H,pow_two]

/-- Summing the fourth powers over all restored rows whose conditional squared Frobenius
energy is at most `U` costs at most `16 · 9⁴ · U · d` times the retained cost moment. -/
theorem deleted_fourth_on_small_energy {γ U : ℝ} (hd : 0 < d) (hU : 0 ≤ U)
    (hγ : 0 ≤ γ) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let energy := fun (r : Fin (m+1)) (w : Fin m → Fin d → ℝ) (x : Fin d → ℝ) =>
      let Δ := evaluateFramed (r.insertNth x w) H - evaluateFramed w H
      frobInner Δ Δ
    (∑ r, ∫ w, (if (∫ x, energy r w x ∂gaussianPoint d) ≤ U then
      ∫ x, (energy r w x)^2 ∂gaussianPoint d else 0) ∂gaussianSample d m) ≤
      16 * 9^4 * U * d * FiniteForcing.costMoment γ f := by
  intro f H energy
  let total := fun (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) =>
    let Δ := evaluateFramed v H - evaluateFramed (deleteRow r v) H
    frobInner Δ Δ
  have hpoly (r : Fin (m+1)) : IsPolyFn (total r) := by
    have hΔ (i j : Fin d) := delta_poly r (evaluateFramed_isPolyFn H i j)
      (evaluateFramed_isPolyFn H i j)
    simp only [total,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hΔ i j).mul (hΔ i j)
  have he (r : Fin (m+1)) (w : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
      total r (r.insertNth x w) = energy r w x := by
    have hdel : deleteRow r (r.insertNth x w) = w := by
      funext u
      exact Fin.insertNth_apply_succAbove r _ _ u
    simp only [total,energy,hdel]
  have hrow (r : Fin (m+1)) :
      (∫ w, (if (∫ x, energy r w x ∂gaussianPoint d) ≤ U then
        ∫ x, (energy r w x)^2 ∂gaussianPoint d else 0) ∂gaussianSample d m) ≤
        (9^4*U) * ∫ v, total r v ∂gaussianSample d (m+1) := by
    let mp := RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
    change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d m)) (gaussianSample d (m+1)) at mp
    have hi := mp.integrable_comp_of_integrable (hpoly r).integrable
    have hT := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d m))
      mp.measurable.aemeasurable (hpoly r).continuous.measurable.aestronglyMeasurable
    rw [mp.map_eq] at hT
    change Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => total r (r.insertNth p.1 p.2)) _ at hi
    rw [hT,integral_prod_symm _ hi,←integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.integral_prod_right.const_mul _) ?_
    · filter_upwards with w
      change 0 ≤ ite _ _ 0
      split
      · exact integral_nonneg (fun _ => sq_nonneg _)
      · exact le_rfl
    · filter_upwards with w
      change _ ≤ (9^4*U)*(∫ x, total r (r.insertNth x w) ∂gaussianPoint d)
      simp_rw [he]
      have h0 : 0 ≤ ∫ x, energy r w x ∂gaussianPoint d :=
        integral_nonneg (fun _ => frobInner_self_nonneg _)
      split_ifs with hcut
      · exact (row_increment_fourth r w f K).trans (by
          nlinarith only [mul_le_mul_of_nonneg_right hcut h0])
      · positivity
  apply (Finset.sum_le_sum fun r _ => hrow r).trans
  rw [←Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (r : Fin (m+1)) _ =>
    deleted_source_energy hd r hγ hcal c L D S K hc hV
  change (∑ r : Fin (m+1), ((m+1:ℕ):ℝ) * ∫ v, total r v ∂gaussianSample d (m+1)) ≤ _ at hsum
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hmass := le_of_mul_le_mul_left hsum (by positivity : 0 < ((m+1:ℕ):ℝ))
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (9:ℝ)^4*U)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.ChainEnergy
