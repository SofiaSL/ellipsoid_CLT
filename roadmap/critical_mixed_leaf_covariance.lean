import roadmap.critical_horizontal_pair
import proof.vertical.long_masked_creation_moment
import roadmap.critical_unpaid_operator
import graph.graph.isotropy

/-!
# Critical mixed leaf covariance

This module collects the following parts, each in its own section:

- `quadratic_row_deletion`: One-sided control of the upper witness by row deletion
- `critical_row_pin_energy`: Signed energy of deleting one sample row
- `critical_mixed_leaf_covariance`: Covariance of the actual one-row leaf against a matrix
-/

/-! ## `quadratic_row_deletion` -/

section

/-! # One-sided control of the upper witness by row deletion

The quadratic score has nonpositive expectation. Clipping it from above
preserves this sign and leaves the upper event unchanged at every threshold
strictly below the cap. Efron–Stein then tests the squared differences caused
by deleting individual sample rows. -/

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Roadmap.ChainEnergy
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold RemainingScaffold.ProductVariance RemainingScaffold.FreshQuadraticGate

/-- Parseval leaves precisely the nonlinear arities after removal of the
constant and the unit linear Chebyshev coefficient. -/
theorem nonlinear_mass_eq (K : ℕ) :
    ∑ i ∈ CriticalGram.modes K, (activationCoefficients K i.val)^2 =
      activationMass (fun x => (positiveLocalizedActivation K).eval x) -
        (activationCoefficients K 0)^2 := by
  have he := primalActivationCoefficients_mass K
  simp only [primalActivationCoefficients,neg_sq] at he
  rw [←he,eq_sub_iff_add_eq,add_comm]
  change (activationCoefficients K ((0 : Fin (12*K+2+1)).val))^2 + _ = _
  rw [←Finset.sum_insert (f:=fun i : Fin (12*K+2+1) => (activationCoefficients K i.val)^2) (by simp [CriticalGram.modes] : (0:Fin (12*K+2+1)) ∉ CriticalGram.modes K)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hv : i.val = 1 := by
    by_contra hn
    by_cases h : i.val = 0
    · have heq : i = 0 := Fin.ext h
      exact hi (heq ▸ Finset.mem_insert_self ..)
    · exact hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  simp [hv]

theorem quadratic_mean_nonpos {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m)
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    (∫ v, CriticalGram.quadraticDefect (retained c L D S) v K ∂gaussianSample d m) ≤ 0 := by
  let f := retained c L D S
  rw [CriticalGram.integral_quadraticDefect_eq_diagonal]
  apply Finset.sum_nonpos
  intro i hi
  have hj : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
  have h := (retained_level_deficit hd hdm hj hg hcal c L D S hc hV).1
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ (leadingVariance_nonneg hg f) hV (n:=i.val))
    (show (0:ℝ) ≤ d from Nat.cast_nonneg _)
  rw [mul_one] at hh
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) _
  linarith only [h,hh]

noncomputable def upperCapped {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) (v : Fin m → Fin d → ℝ) : ℝ :=
  min (CriticalGram.quadraticDefect f v K) d

private theorem cap_measurable {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) :
    Measurable (upperCapped (d:=d) (m:=m) f K) :=
  (CriticalGram.score_poly (d:=d) (m:=m) f K .nonlinear).continuous.measurable.inf measurable_const

private theorem cap_abs {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) (v : Fin m → Fin d → ℝ) :
    |upperCapped f K v| ≤ 16*d := by
  have hmass : ∑ i ∈ CriticalGram.modes K, (activationCoefficients K i.val)^2 ≤ 16 := by
    apply le_trans (Finset.sum_le_sum fun i hi => ?_) (activation_square_mass K)
    have hj : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hj1 : (1:ℝ) ≤ i.val := by exact_mod_cast (by omega : 1 ≤ i.val)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hj1)
  have he := CriticalGram.quadratic_eq f v K
  have hlow : -(16*(d:ℝ)) ≤ CriticalGram.quadraticDefect f v K := by
    rw [←he]
    linarith only [frobInner_self_nonneg (evaluateFramed v
      (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)),
      mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  apply abs_le.mpr
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  exact ⟨le_min hlow (by linarith only [hd]), (min_le_right _ _).trans (by linarith only [hd])⟩

/-- Total squared change in the capped score after literally deleting a row
from the sample used to evaluate every horizontal level. -/
noncomputable def deletedSquareCost (d : ℕ) (f : DerivationTree →₀ ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => ∑ i : Fin (m+1), ∫ v, (upperCapped f K v - upperCapped f K (deleteRow i v))^2
      ∂gaussianSample d (m+1)

/-- Only the upper energy deviation is needed. The right side involves
single-row changes of bounded functionals under the actual product law. -/
theorem quadratic_upper_failure {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) {γ : ℝ} (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) {r : ℝ} (hr : 0< r) (hrd : r ≤ d) :
    let f := retained c L D S
    gaussianSample d m {v | r < CriticalGram.quadraticDefect f v K} ≤
      ENNReal.ofReal (deletedSquareCost d f K m / r^2) := by
  intro f
  cases m with
  | zero => omega
  | succ m =>
    let Y := upperCapped (d:=d) (m:=m+1) f K
    let G := fun (i : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) => upperCapped f K (deleteRow i v)
    let μ := gaussianSample d (m+1)
    have hY : Measurable Y := cap_measurable f K
    have hb (v) : |Y v| ≤ 16*(d:ℝ) := cap_abs f K v
    have hL : MemLp Y 2 μ := memLp_bounded hY hb
    have hdel (i) (v : Fin (m+1) → Fin d → ℝ) (z : Fin d → ℝ) : G i (Function.update v i z) = G i v := by
      apply congrArg (upperCapped f K)
      funext j
      change Function.update v i z (i.succAbove j) = v (i.succAbove j)
      simp [Fin.succAbove_ne i j]
    have hES := variance_pi_le_deleted (μ:=gaussianPoint d) (m+1) Y G hY
      (fun i => (cap_measurable f K).comp (measurable_deleteRow i))
      (16*d) (by positivity) hb (fun i v => cap_abs f K _) hdel
    have hvar : variance Y μ ≤ deletedSquareCost d f K (m+1) := by
      rw [variance_eq_sub hL]; exact hES
    have hmean : (∫ v, Y v ∂μ) ≤ 0 := by
      apply le_trans (integral_mono (integrable_bounded hY hb)
        (CriticalGram.score_poly (d:=d) (m:=m+1) f K .nonlinear).integrable (fun _ => min_le_left _ _)) _
      exact quadratic_mean_nonpos hd hdm hg hcal c L D S K hc hV
    apply (measure_mono (t:={v | r ≤ |Y v-∫ w,Y w ∂μ|}) ?_).trans
      ((meas_ge_le_variance_div_sq hL hr).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _))))
    intro v hv
    have hy : r ≤ Y v := le_min (le_of_lt hv) hrd
    exact (by linarith only [hy,hmean] : r ≤ Y v-∫ w,Y w ∂μ).trans (le_abs_self _)

/-- The change in the uncapped score has one cross term against the
old, row-independent source and the squared norm of the new row's contribution. -/
theorem deletion_increment {d m : ℕ} (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let p := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let A := evaluateFramed (deleteRow r v) p
    let Δ := evaluateFramed v p - A
    CriticalGram.quadraticDefect f v K - CriticalGram.quadraticDefect f (deleteRow r v) K =
      2*frobInner A Δ + frobInner Δ Δ := by
  intro p A Δ
  have h : evaluateFramed v p = A + Δ := by dsimp [Δ]; abel
  rw [←CriticalGram.quadratic_eq,←CriticalGram.quadratic_eq]
  change (frobInner (evaluateFramed v p) (evaluateFramed v p) - _) - (frobInner A A - _) = _
  rw [h,frobInner_add_left,frobInner_add_right,frobInner_add_right,frobInner_comm Δ A]
  ring

/-- The change in the mixed score has two terms with a deleted-row receiver
and one pairing in which both sources use the distinguished row. -/
theorem mixed_deletion_increment {d m : ℕ} (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let p := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let W := evaluate (deleteRow r v) f
    let H := evaluateFramed (deleteRow r v) p
    let ΔW := evaluate v f - W
    let ΔH := evaluateFramed v p - H
    CriticalGram.mixedTrace f v K - CriticalGram.mixedTrace f (deleteRow r v) K =
      frobInner W ΔH + frobInner ΔW H + frobInner ΔW ΔH := by
  intro p W H ΔW ΔH
  have hw : evaluate v f = W + ΔW := by dsimp [ΔW]; abel
  have hh : evaluateFramed v p = H + ΔH := by dsimp [ΔH]; abel
  rw [←CriticalGram.mixed_eq,←CriticalGram.mixed_eq]
  change frobInner (evaluate v f) (evaluateFramed v p) - frobInner W H = _
  rw [hw,hh,frobInner_add_left,frobInner_add_right,frobInner_add_right]
  ring

/-- A total deleted-row energy of order d^(1+η) gives the precise upper
deviation used by the empirical-energy certificate, with failure d^(-η). -/
theorem upper_good_of_deleted_cost {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ) (L D S K : ℕ → ℕ)
    {η : ℝ} (hη : 0 < η) (hu : η ≤ 1/2)
    (hdata : ∀ᶠ d : ℕ in atTop, d ≤ m d ∧ c d 1 = 0 ∧
      leadingVariance (aspect d (m d)) (retained (c d) (L d) (D d) (S d)) ≤ 1)
    (hcost : ∀ᶠ d : ℕ in atTop, deletedSquareCost d (retained (c d) (L d) (D d) (S d)) (K d) (m d) ≤
      (d:ℝ)^(1+η)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      CriticalGram.quadraticDefect (retained (c d) (L d) (D d) (S d)) v (K d) ≤ (d:ℝ)^(1/2+η)) := by
  have hlim := (tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le)
  filter_upwards [hdata,hcost,eventually_ge_atTop (1:ℕ)] with d h hcost hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let r := (d:ℝ)^(1/2+η)
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hrd : r ≤ d := (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : 1/2+η ≤ 1)).trans_eq (Real.rpow_one _)
  simp only [not_le]
  apply (quadratic_upper_failure hd h.1 (γ:=aspect d (m d)) (by unfold aspect; positivity)
    (by unfold aspect; ring) (c d) (L d) (D d) (S d) (K d) h.2.1 h.2.2 hr hrd).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hcost (sq_nonneg r)).trans_eq
  change (d:ℝ)^(1+η)/((d:ℝ)^(1/2+η))^2 = (d:ℝ)^(-η)
  rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_sub hd0]
  congr 1
  push_cast
  ring

end EllipsoidFitting.Roadmap.ChainEnergy

end

/-! ## `critical_row_pin_energy` -/

section

/-! # Signed energy of deleting one sample row

A word of total cost `k` uses a specified row in exactly the fraction
`k / m` of its labelings. Distinct horizontal arities remain orthogonal
after the deletion, so the whole activated source costs only the second
retained cost moment and the second weighted activation mass. -/

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Roadmap.ChainEnergy

open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate BipartiteShape
open private Word frame parts cost from graph.polynomial.terminal_chain
open private wordShape from roadmap.critical_chain_orthogonality
open private weight from roadmap.critical_horizontal_pair
open private source_expansion sum_left sum_right from roadmap.critical_chain_orthogonality

private theorem deleted_poly {d m : ℕ} (r : Fin (m+1)) {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) : IsPolyFn fun v => f (deleteRow r v) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨MvPolynomial.rename (fun x : Fin m × Fin d => (r.succAbove x.1,x.2)) p,fun v => ?_⟩
  change f (deleteRow r v) = _
  rw [hp,MvPolynomial.eval_rename]
  rfl

private theorem delta_poly {d m : ℕ} (r : Fin (m+1))
    {f : (Fin (m+1) → Fin d → ℝ) → ℝ} {g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) (hg : IsPolyFn g) : IsPolyFn fun v => f v-g (deleteRow r v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((deleted_poly r hg).smul (-1))

private theorem integral_pair_sum {d m : ℕ} {I J : Type*} (s : Finset I) (t : Finset J)
    (x : I → ℝ) (y : J → ℝ)
    (X : I → (Fin m → Fin d → ℝ) → Mat d) (Y : J → (Fin m → Fin d → ℝ) → Mat d)
    (hx : ∀ i k l, IsPolyFn (fun v => X i v k l)) (hy : ∀ j k l, IsPolyFn (fun v => Y j v k l)) :
    (∫ v, frobInner (∑ i ∈ s, x i • X i v) (∑ j ∈ t,y j • Y j v) ∂gaussianSample d m) =
      ∑ i ∈ s, ∑ j ∈ t, x i * y j * ∫ v, frobInner (X i v) (Y j v) ∂gaussianSample d m := by
  have hp (i j) : IsPolyFn fun v => frobInner (X i v) (Y j v) := by
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum _ fun k _ => IsPolyFn.sum _ fun l _ => (hx i k l).mul (hy j k l)
  have h (v) : frobInner (∑ i ∈ s, x i • X i v) (∑ j ∈ t,y j • Y j v) =
      ∑ i ∈ s, ∑ j ∈ t, (x i * y j) * frobInner (X i v) (Y j v) := by
    rw [sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,frobInner_comm]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => (IsPolyFn.sum t (fun j _ => (hp i j).smul (x i*y j))).integrable]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => ((hp i j).smul (x i*y j)).integrable]
  simp only [integral_const_mul]

private noncomputable def levelDelta {d m : ℕ} (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin (m+1) → Fin d → ℝ) : Mat d :=
  horizontalRecurrenceLevel f j v-horizontalRecurrenceLevel f j (deleteRow r v)

private noncomputable def wordDelta {d m j : ℕ} {f : DerivationTree →₀ ℝ} (r : Fin (m+1)) (a : Word f j)
    (v : Fin (m+1) → Fin d → ℝ) : Mat d :=
  (frame a).toShape.matrix v - (frame a).toShape.matrix (deleteRow r v)

private theorem expand_level {d m j : ℕ} (r : Fin (m+1)) (f : DerivationTree →₀ ℝ) (hj : 0 < j)
    (v : Fin (m+1) → Fin d → ℝ) : levelDelta r f j v = ∑ a : Word f j, weight a • wordDelta r a v := by
  simp only [levelDelta,horizontalRecurrenceLevel_pos _ hj,properHorizontalChain,map_sum,evaluateFramed,
    Finsupp.linearCombination_single,wordDelta,weight,frame,parts,smul_sub,Finset.sum_sub_distrib]

private theorem word_pair {d m j k : ℕ} (hd : 0 < d) (r : Fin (m+1)) {f : DerivationTree →₀ ℝ}
    (hj : 0< j) (hk : 0< k) (a : Word f j) (b : Word f k) :
    ((m+1:ℕ):ℝ)*(∫ v, frobInner (wordDelta r a v) (wordDelta r b v) ∂gaussianSample d (m+1)) =
      (d:ℝ) * (cost a : ℝ) * covarianceKernel (frame a).toShape (frame b).toShape d (m+1) := by
  obtain ⟨ha,har,hac,hcost,_⟩ := TerminalChain.word_fourier_geometry hj a
  obtain ⟨hb,hbr,hbc,_,_⟩ := TerminalChain.word_fourier_geometry hk b
  have h := deleted_shape_cross (d:=d) r (frame a).toShape (frame b).toShape ha hb har hac hbr hbc
  change (frame a).toShape.squares = cost a at hcost
  rw [hcost] at h
  change ((m+1:ℕ):ℝ)*_ = (cost a : ℝ)*_ at h
  unfold wordDelta
  rw [h]
  unfold covarianceKernel
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem level_pair {d m j k : ℕ} (hd : 0 < d) (r : Fin (m+1)) (f : DerivationTree →₀ ℝ)
    (hj : 0< j) (hk : 0< k) :
    ((m+1:ℕ):ℝ)*(∫ v, frobInner (levelDelta r f j v) (levelDelta r f k v) ∂gaussianSample d (m+1)) =
      d * ∑ a : Word f j, (cost a:ℝ) * ∑ b : Word f k, weight a * weight b *
        covarianceKernel (frame a).toShape (frame b).toShape d (m+1) := by
  have hp {l : ℕ} (w : Word f l) (i k : Fin d) :
      IsPolyFn (fun v => wordDelta r w v i k) := by
    have h := delta_poly r (f := fun v => (frame w).toShape.matrix v i k)
      (g := fun v => (frame w).toShape.matrix v i k) (matrix_isPolyFn _ i k) (matrix_isPolyFn _ i k)
    simpa only [wordDelta, Matrix.sub_apply] using h
  simp_rw [expand_level r f hj,expand_level r f hk]
  rw [integral_pair_sum _ _ _ _ _ _ hp hp]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, mul_comm ((m+1:ℕ):ℝ), mul_assoc,word_pair hd r hj hk a b]
  ring

private theorem level_pair_zero {d m j k : ℕ} (hd : 0 < d) (r : Fin (m+1)) (f : DerivationTree →₀ ℝ)
    (hj : 0< j) (hk : 0< k) (hjk : j ≠ k) :
    ((m+1:ℕ):ℝ)*(∫ v, frobInner (levelDelta r f j v) (levelDelta r f k v) ∂gaussianSample d (m+1)) = 0 := by
  rw [level_pair hd r f hj hk]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro a _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro b _
  apply mul_eq_zero_of_right
  let ts := List.ofFn (fun p : Fin j => (a p).val)
  let us := List.ofFn (fun p : Fin k => (b p).val)
  have ht : ts.length = j := List.length_ofFn
  have hu : us.length = k := List.length_ofFn
  have he (i l : Fin d) := CriticalGram.integral_word_entry_mul (m:=m+1) (ts:=ts) (us:=us)
    (fun h => by rw [h] at ht; simp at ht; omega)
    (fun h => by rw [h] at hu; simp at hu; omega) (by rwa [ht,hu]) i l
  unfold covarianceKernel
  simp only [wordShape,ts,us,List.map_ofFn,Function.comp_def] at he
  simp only [frame,parts,he,Finset.sum_const_zero,zero_div]

private theorem level_pair_self {d m j : ℕ} (hd : 0 < d) (r : Fin (m+1)) (hj : 2 ≤ j)
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1 = 0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    ((m+1:ℕ):ℝ)*(∫ v, frobInner (levelDelta r f j v) (levelDelta r f j v) ∂gaussianSample d (m+1)) ≤
      d*((j:ℝ)^2 * FiniteForcing.costMoment γ f) := by
  intro f
  rw [level_pair hd r f (by omega) (by omega)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  let q := fun t : f.support => γ^t.val.cost * (f t.val)^2
  have hq (t) : 0 ≤ q t := by dsimp [q]; positivity
  have hmass : ∑ t, q t = leadingVariance γ f := by
    rw [retained_leadingVariance_eq c L D S hc γ]
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have hM : ∑ t : f.support, q t*(t.val.cost:ℝ)^2 = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hm := FiniteForcing.word_cost_energy j q (fun t => (t.val.cost:ℝ)) hq (hmass ▸ hV)
  rw [hM] at hm
  apply le_trans (Finset.sum_le_sum fun a _ => ?_) hm
  rw [retained_word_covariance_row hd (Nat.zero_lt_succ m) hj hcal c L D S hc a]
  let F := finiteLabelFactor d (m+1) (2*cost a+1) (cost a)
  have hF : F ≤ 1 := by
    have h := (finiteLabelFactor_deficit_le hd (Nat.zero_lt_succ m) (2*cost a+1) (cost a)).1
    linarith only [h]
  have hP : 0 ≤ ∏ i, q (a i) := Finset.prod_nonneg fun i _ => hq _
  have hsq : (cost a : ℝ) ≤ (cost a : ℝ)^2 := by
    exact_mod_cast (by have := Nat.le_mul_self (cost a); simpa [sq] using this : cost a ≤ (cost a)^2)
  change (cost a:ℝ)*((∏ i, q (a i))*F) ≤ (∏ i, q (a i))*(∑ i, ((a i).val.cost:ℝ))^2
  rw [←Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP hF) (Nat.cast_nonneg _)).trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hsq hP))

/-- Deleting an arbitrary fixed row from the signed nonlinear activated source
costs at most `16 * d / (m+1)` times the retained second cost moment. -/
theorem deleted_source_energy {d m : ℕ} (hd : 0 < d) (r : Fin (m+1))
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Δ := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed v H - evaluateFramed (deleteRow r v) H
    ((m+1:ℕ):ℝ)*(∫ v, frobInner (Δ v) (Δ v) ∂gaussianSample d (m+1)) ≤
      16*d*FiniteForcing.costMoment γ f := by
  intro f H Δ
  let s := CriticalGram.modes K
  let w := fun i : Fin (12*K+2+1) => activationCoefficients K i.val
  let X := fun (i : Fin (12*K+2+1)) v => levelDelta (d:=d) r f i.val v
  have hX (i k l) : IsPolyFn fun v => X i v k l :=
    delta_poly r (horizontalRecurrenceLevel_isPolyFn f i.val k l) (horizontalRecurrenceLevel_isPolyFn f i.val k l)
  have he (v) : Δ v = ∑ i ∈ s, w i • X i v := by
    simp only [Δ,H,source_expansion,levelDelta,w,X,s,smul_sub,Finset.sum_sub_distrib]
  simp_rw [he]
  rw [integral_pair_sum _ _ _ _ _ _ hX hX]
  simp only [Finset.mul_sum]
  have hM : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun i _ => by positivity
  calc
    _ ≤ ∑ i ∈ s, ((i.val:ℝ)^2*(w i)^2) * (d*FiniteForcing.costMoment γ f) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
      rw [Finset.sum_eq_single i]
      · rw [mul_left_comm,←sq]
        exact (mul_le_mul_of_nonneg_left (level_pair_self hd r hi2 hg hcal c L D S hc hV) (sq_nonneg _)).trans_eq (by ring)
      · intro j hj hji
        have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        rw [mul_left_comm,level_pair_zero hd r f (by omega) (by omega) hne,mul_zero]
      · exact fun h => (h hi).elim
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (activation_square_mass K) (mul_nonneg (Nat.cast_nonneg _) hM)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.ChainEnergy

end

/-! ## `critical_mixed_leaf_covariance` -/

section

/-! # Covariance of the actual one-row leaf against a matrix

The leaf uses its two ordered exterior coordinates once and a third
coordinate twice. Sign symmetry pairs the exterior coordinates; the
remaining free label costs at most a factor of the dimension. -/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative
open private leafSquareEquiv leafCircleEquiv from graph.seed.leaf_bridge

private abbrev τ := FramedShape.leaf.toShape
private abbrev t : DerivationTree := .node 0 []

private theorem t_leaf : Cactus.encode t = FramedShape.leaf := by
  rw [Cactus.encode]; rfl

/-- Matrix supplied by a single physical sample row at the zero-stem leaf. -/
noncomputable def leafRow {d : ℕ} (x : Fin d → ℝ) : Mat d :=
  τ.matrix (fun _ : Fin 1 => x)

private theorem hermite_norm (d : ℕ) : τ.hermiteNorm d = 2*(1/(d:ℝ))^4 := by
  change (∏ a : Fin 1, ∏ b : Fin 3, ((τ.index a b).factorial:ℝ)*(1/(d:ℝ))^(τ.index a b)) = _
  rw [Fin.prod_univ_one,Fin.prod_univ_three]
  rw [show τ.index (0:Fin 1) (0:Fin 3)=1 by decide,show τ.index (0:Fin 1) (1:Fin 3)=1 by decide,show τ.index (0:Fin 1) (2:Fin 3)=2 by decide]
  norm_num [Nat.factorial]
  ring

/-- The fixed finite automorphism factor of the leaf. -/
noncomputable def leafConstant : ℝ := 2*Fintype.card (BipartiteShape.Iso τ τ)

theorem leafConstant_nonneg : 0 ≤ leafConstant := by unfold leafConstant; positivity

private theorem entry_sq_le {d : ℕ} (hd : 0< d) (i j : Fin d) :
    (∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j ^ 2 ∂gaussianSample d 1) ≤ leafConstant/(d:ℝ)^3 := by
  by_cases hij : i=j
  · subst j
    simp only [FramedShape.matrix_diag_eq_zero,zero_pow (by decide : 2≠0),integral_zero]
    exact div_nonneg leafConstant_nonneg (by positivity)
  have hidx := Cactus.encode_index_le_two t
  have hr := Cactus.encode_square_not_isolated t
  have hc := Cactus.encode_circle_not_isolated t
  rw [t_leaf] at hidx hr hc
  rw [show (fun v : Fin 1 → Fin d → ℝ => τ.matrix v i j ^ 2) = (fun v => τ.matrix v i j * τ.matrix v i j) by funext; rw [pow_two],
    BipartiteShape.integral_matrix_entry_mul τ τ hidx hidx hr hc hr hc]
  let C := (Fintype.card (BipartiteShape.Iso τ τ):ℝ)*τ.hermiteNorm d
  change (∑ l : (Fin 1 ↪ Fin 1) × (Fin 3 ↪ Fin d), if l.2 0=i ∧ l.2 1=j then C else 0) ≤ _
  rw [Fintype.sum_prod_type]
  have hsum : (∑ c : Fin 3 ↪ Fin d, if c 0=i ∧ c 1=j then C else 0) =
      (Fintype.card {z : Fin d // z≠i ∧ z≠j}:ℝ)*C := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    congr 2
    rw [←Fintype.card_subtype (fun c : Fin 3 ↪ Fin d => c 0=i ∧ c 1=j)]
    exact Fintype.card_congr (leafCircleEquiv i j hij)
  simp only [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_congr (leafSquareEquiv 1),Fintype.card_fin,Nat.cast_one,one_mul]
  have hle : (Fintype.card {z : Fin d // z≠i ∧ z≠j}:ℝ) ≤ d := by
    exact_mod_cast (Fintype.card_subtype_le (fun z : Fin d => z≠i ∧ z≠j)).trans_eq (Fintype.card_fin d)
  apply (mul_le_mul_of_nonneg_right hle (mul_nonneg (Nat.cast_nonneg _) (τ.hermiteNorm_nonneg d))).trans_eq
  dsimp only [C,leafConstant]
  rw [hermite_norm]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']

private theorem entry_cross_zero {d : ℕ} (i j a b : Fin d) (hij : i≠j) (_hab : a≠b)
    (h₁ : ¬(a=i ∧ b=j)) (h₂ : ¬(a=j ∧ b=i)) :
    (∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j * τ.matrix v a b ∂gaussianSample d 1) = 0 := by
  have he : ∃ e : Fin d, (e=i ∨ e=j) ∧ e≠a ∧ e≠b := by
    by_cases hia : i=a
    · exact ⟨j,Or.inr rfl,fun h => hij (hia.trans h.symm),fun h => h₁ ⟨hia.symm,h.symm⟩⟩
    by_cases hib : i=b
    · exact ⟨j,Or.inr rfl,fun h => h₂ ⟨h.symm,hib.symm⟩,fun h => hij (hib.trans h.symm)⟩
    exact ⟨i,Or.inl rfl,hia,hib⟩
  obtain ⟨e,hei,hea,heb⟩ := he
  let ε (k : Fin d) : ℝ := if k=e then -1 else 1
  have hε (k) : ε k^2=1 := by simp only [ε]; split_ifs <;> norm_num
  let F := fun v : Fin 1 → Fin d → ℝ => τ.matrix v i j * τ.matrix v a b
  have hf : IsPolyFn F := (τ.matrix_isPolyFn i j).mul (τ.matrix_isPolyFn a b)
  have hmp := measurePreserving_signSample d 1 ε hε
  have hmap := integral_map (μ:=gaussianSample d 1) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hf.integrable.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hflip (v : Fin 1 → Fin d → ℝ) : F (fun r k => ε k*v r k) = -F v := by
    unfold F
    have hidx := Cactus.encode_boundedIndex t
    rw [t_leaf] at hidx
    change FramedShape.leaf.toShape.matrix _ i j * FramedShape.leaf.toShape.matrix _ a b = _
    rw [FramedShape.matrix_sign _ FramedShape.leaf_regularColumns hidx ε hε,
      FramedShape.matrix_sign _ FramedShape.leaf_regularColumns hidx ε hε]
    rcases hei with rfl | rfl <;> simp [ε,hij,hij.symm,hea.symm,heb.symm]
  change (∫ v,F v ∂gaussianSample d 1) = ∫ v,F (fun r k => ε k*v r k) ∂gaussianSample d 1 at hmap
  simp_rw [hflip] at hmap
  rw [integral_neg] at hmap
  change ∫ v,F v ∂gaussianSample d 1 = 0
  linarith

private theorem cross_sum {d : ℕ} (M : Mat d) (hM : M.IsSymm) (i j : Fin d) :
    (∑ a, ∑ b, M a b * ∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j * τ.matrix v a b ∂gaussianSample d 1) =
      2*M i j*(∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j ^ 2 ∂gaussianSample d 1) := by
  by_cases hij : i=j
  · subst j
    simp [FramedShape.matrix_diag_eq_zero]
  let V := ∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j ^ 2 ∂gaussianSample d 1
  have he (a b : Fin d) :
      (M a b * ∫ v : Fin 1 → Fin d → ℝ, τ.matrix v i j * τ.matrix v a b ∂gaussianSample d 1) =
      (if a=i ∧ b=j then M i j*V else 0)+(if a=j ∧ b=i then M i j*V else 0) := by
    by_cases h₁ : a=i ∧ b=j
    · rcases h₁ with ⟨rfl,rfl⟩
      simp [V,pow_two,hij]
    by_cases h₂ : a=j ∧ b=i
    · rcases h₂ with ⟨rfl,rfl⟩
      have hs (v : Fin 1 → Fin d → ℝ) : τ.matrix v a b = τ.matrix v b a :=
        by simpa only [t_leaf] using (Cactus.encode_matrix_isSymm t v).apply b a
      simp only [h₁,ite_false,and_self,ite_true,zero_add,hM.apply b a,hs,V,pow_two]
    by_cases hab : a=b
    · subst b
      simp only [FramedShape.matrix_diag_eq_zero,mul_zero,integral_zero,h₁,h₂,ite_false,zero_add]
    rw [entry_cross_zero _ _ _ _ hij hab h₁ h₂]
    simp [h₁,h₂]
  simp_rw [he]
  simp [Finset.sum_add_distrib,ite_and,V]
  ring

private theorem integral_one_row {d : ℕ} (F : Mat d → ℝ)
    (hm : Measurable (fun x => F (leafRow x))) :
    (∫ x,F (leafRow x) ∂gaussianPoint d) = ∫ v : Fin 1 → Fin d → ℝ,F (τ.matrix v) ∂gaussianSample d 1 := by
  have hμ := measurePreserving_eval (fun _ : Fin 1 => gaussianPoint d) 0
  have hpre := integral_map (μ:=Measure.pi fun _ : Fin 1 => gaussianPoint d)
    hμ.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hμ.map_eq] at hpre
  apply hpre.trans
  apply integral_congr_ae
  refine .of_forall fun v => congrArg F ?_
  have hh : (fun _ : Fin 1 => v 0) = v := funext (fun r => congrArg v (Subsingleton.elim 0 r))
  exact congrArg τ.matrix hh

private theorem measurable_pair {d : ℕ} (M : Mat d) : Measurable (fun x => frobInner (leafRow x) M) := by
  have he (i j : Fin d) : Measurable (fun x => leafRow x i j) :=
    (τ.matrix_isPolyFn i j).continuous.measurable.comp (by fun_prop)
  simp only [frobInner_eq_sum]
  fun_prop

/-- All pairings of a fresh one-row leaf have zero mean. -/
theorem leafRow_pair_mean {d : ℕ} (M : Mat d) : (∫ x, frobInner (leafRow x) M ∂gaussianPoint d) = 0 := by
  rw [integral_one_row (fun A => frobInner A M) (measurable_pair M)]
  have hp (i j : Fin d) := ((τ.matrix_isPolyFn (m:=1) i j).integrable).mul_const (M i j)
  have hi := Cactus.encode_index_le_two t
  rw [t_leaf] at hi
  have hne : ∃ a b, τ.index a b ≠ 0 := ⟨(0:Fin 1),(0:Fin 3),by decide⟩
  simp only [frobInner_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hp _ j),integral_mul_const,
    BipartiteShape.integral_matrix_entry_eq_zero_of_nonzero_index τ hi hne,
    zero_mul,Finset.sum_const_zero]

/-- The one-row leaf on an independent sample has covariance of order d⁻³
in every symmetric Frobenius direction. -/
theorem leafRow_pair_sq_le {d : ℕ} (hd : 0< d) (M : Mat d) (hM : M.IsSymm) :
    (∫ x, frobInner (leafRow x) M ^ 2 ∂gaussianPoint d) ≤
      (2*leafConstant/(d:ℝ)^3)*frobInner M M := by
  rw [integral_one_row (fun A => frobInner A M ^ 2) ((measurable_pair M).pow_const 2)]
  have hp (i j a b : Fin d) : IsPolyFn (fun v : Fin 1 → Fin d → ℝ =>
      (M i j*M a b)*(τ.matrix v i j * τ.matrix v a b)) :=
    ((τ.matrix_isPolyFn i j).mul (τ.matrix_isPolyFn a b)).smul _
  have hex (v : Fin 1 → Fin d → ℝ) : frobInner (τ.matrix v) M ^ 2 =
      ∑ i, ∑ j, ∑ a, ∑ b, (M i j*M a b)*(τ.matrix v i j * τ.matrix v a b) := by
    simp only [frobInner_eq_sum,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))))
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => (IsPolyFn.sum _ (fun j _ => IsPolyFn.sum _ (fun a _ =>
    IsPolyFn.sum _ (fun b _ => hp i j a b)))).integrable)]
  simp_rw [integral_finsetSum _ (fun j _ => (IsPolyFn.sum _ (fun a _ => IsPolyFn.sum _ (fun b _ => hp _ j a b))).integrable)]
  simp_rw [integral_finsetSum _ (fun a _ => (IsPolyFn.sum _ (fun b _ => hp _ _ a b)).integrable)]
  simp_rw [integral_finsetSum _ (fun b _ => (hp _ _ _ b).integrable),integral_const_mul,mul_assoc]
  simp_rw [←Finset.mul_sum,cross_sum M hM]
  simp only [frobInner_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (entry_sq_le hd i j) (sq_nonneg (M i j))
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

end EllipsoidFitting.Roadmap.MixedLeaf

end
