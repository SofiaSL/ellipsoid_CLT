import Mathlib
import tighter.small_ball_hybrid_defs
import tighter.small_ball_hybrid_gopnorm

/-!
# Hybrid small ball: the expected supremum of the leave-one-out deviation (worker A10)

`integral_iSup_devFam_le`: for the hybrid seeds `x ~ (seedLaw d)^{⊗n}` (row `j` of type `p j`,
row `i` deleted) and a finite family `(R k, b k)` with `R k ⪰ 0`, `Tr R k ≤ τ`, `|b k| ≤ 1`,
`E sup_κ devFam κ ≤ hybRate n d τ`.

Proof (as `integral_symL_le` of `tighter/small_ball_assembly.lean`):
1. symmetrization with row-dependent function families (`symmetrizationH`);
2. contraction (`contraction_abs_gen`), then trace duality;
3. operator norms: the actual rows by `exists_qfBound_signedCov` after the diagonal pushforward
   `measurePreserving_diagSeeds`, the reference rows by `exists_qfBound_gaussSum`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Sym

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

/-! ### Symmetrization with row-dependent families -/

section SymH

set_option linter.unusedSectionVars false

variable {E : Type*} [MeasurableSpace E] {n : ℕ}
variable {μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `sup_κ (1/n) ∑ᵢ (F κ i(p₁ᵢ) − F κ i(p₂ᵢ))`. -/
noncomputable def symPhiH (F : ι → Fin n → E → ℝ) (p : (Fin n → E) × (Fin n → E)) : ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, (F κ i (p.1 i) - F κ i (p.2 i))

/-- `sup_κ (1/n) ∑ᵢ εᵢ (F κ i(p₁ᵢ) − F κ i(p₂ᵢ))`. -/
noncomputable def symPhiEpsH (F : ι → Fin n → E → ℝ) (ε : Fin n → Bool)
    (p : (Fin n → E) × (Fin n → E)) : ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, sgn (ε i) * (F κ i (p.1 i) - F κ i (p.2 i))

/-- `sup_κ ∑ᵢ εᵢ F κ i(Hᵢ)/n`. -/
noncomputable def symAH (F : ι → Fin n → E → ℝ) (ε : Fin n → Bool) (H : Fin n → E) : ℝ :=
  ⨆ κ, ∑ i, sgn (ε i) * (F κ i (H i) / n)

/-- `sup_κ (1/n) ∑ᵢ (m κ i − F κ i(Hᵢ))`. -/
noncomputable def symLH (μ : Measure E) (F : ι → Fin n → E → ℝ) (H : Fin n → E) : ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, ((∫ y, F κ i y ∂μ) - F κ i (H i))

section
variable (F : ι → Fin n → E → ℝ) (hFm : ∀ κ i, Measurable (F κ i))
  (hFi : ∀ κ i, Integrable (F κ i) μ)
include hFm

theorem measurable_comp_evalH (κ : ι) (i : Fin n) :
    Measurable fun G : Fin n → E => F κ i (G i) :=
  (hFm κ i).comp (measurable_pi_apply i)

theorem measurable_symPhiH : Measurable (symPhiH (n := n) F) :=
  Measurable.iSup fun κ => (Finset.measurable_sum _ fun i _ =>
    ((measurable_comp_evalH F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_evalH F hFm κ i).comp measurable_snd)).const_mul _

theorem measurable_symAH (ε : Fin n → Bool) : Measurable (symAH F ε) :=
  Measurable.iSup fun κ => Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((measurable_comp_evalH F hFm κ i).div_const _)

include hFi

theorem integrable_comp_evalH (κ : ι) (i : Fin n) :
    Integrable (fun G : Fin n → E => F κ i (G i)) (Measure.pi fun _ : Fin n => μ) :=
  integrable_comp_eval (μ := fun _ : Fin n => μ) (hFi κ i)

theorem integrable_symPhiH : Integrable (symPhiH (n := n) F)
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ =>
    ((measurable_comp_evalH F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_evalH F hFm κ i).comp measurable_snd)).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ =>
      ((integrable_comp_evalH F hFm hFi κ i).comp_fst _).sub
      ((integrable_comp_evalH F hFm hFi κ i).comp_snd _)).const_mul _)

theorem integrable_symPhiEpsH (ε : Fin n → Bool) : Integrable (symPhiEpsH F ε)
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ => measurable_const.mul
    (((measurable_comp_evalH F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_evalH F hFm κ i).comp measurable_snd))).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ =>
      ((((integrable_comp_evalH F hFm hFi κ i).comp_fst _).sub
      ((integrable_comp_evalH F hFm hFi κ i).comp_snd _)).const_mul _)).const_mul _)

theorem integrable_symAH (ε : Fin n → Bool) :
    Integrable (symAH F ε) (Measure.pi fun _ : Fin n => μ) :=
  integrable_iSup_fin _ (fun κ => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_comp_evalH F hFm κ i).div_const _))
    (fun κ => integrable_finsetSum _ fun i _ =>
      ((integrable_comp_evalH F hFm hFi κ i).div_const _).const_mul _)

theorem integrable_symLH : Integrable (symLH (n := n) μ F) (Measure.pi fun _ : Fin n => μ) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ =>
      measurable_const.sub (measurable_comp_evalH F hFm κ i)).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ =>
      (integrable_const _).sub (integrable_comp_evalH F hFm hFi κ i)).const_mul _)

/-- Jensen with a ghost sample. -/
theorem symLH_le_integral (G : Fin n → E) :
    symLH μ F G ≤ ∫ G', symPhiH F (G', G) ∂(Measure.pi fun _ : Fin n => μ) := by
  have hm' : ∀ κ, Measurable fun G' : Fin n → E =>
      (1 / (n : ℝ)) * ∑ i, (F κ i (G' i) - F κ i (G i)) := fun κ =>
    (Finset.measurable_sum _ fun i _ =>
      (measurable_comp_evalH F hFm κ i).sub measurable_const).const_mul _
  have hi' : ∀ κ, Integrable (fun G' : Fin n → E =>
      (1 / (n : ℝ)) * ∑ i, (F κ i (G' i) - F κ i (G i))) (Measure.pi fun _ : Fin n => μ) :=
    fun κ => (integrable_finsetSum _ fun i _ =>
      (integrable_comp_evalH F hFm hFi κ i).sub (integrable_const _)).const_mul _
  have hsec0 := integrable_iSup_fin _ hm' hi'
  have hsec : Integrable (fun G' => symPhiH F (G', G)) (Measure.pi fun _ : Fin n => μ) := hsec0
  refine ciSup_le fun κ => ?_
  have hi : ∀ i : Fin n, Integrable (fun G' : Fin n → E => F κ i (G' i) - F κ i (G i))
      (Measure.pi fun _ : Fin n => μ) :=
    fun i => (integrable_comp_evalH F hFm hFi κ i).sub (integrable_const _)
  have heq : (1 / (n : ℝ)) * ∑ i, ((∫ y, F κ i y ∂μ) - F κ i (G i)) =
      ∫ G', (1 / (n : ℝ)) * ∑ i, (F κ i (G' i) - F κ i (G i))
        ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_comp_evalH F hFm hFi κ i) (integrable_const _),
      integral_comp_eval (μ := fun _ : Fin n => μ) (hFm κ i).aestronglyMeasurable]
    simp
  rw [heq]
  refine integral_mono ((integrable_finsetSum _ fun i _ => hi i).const_mul _) hsec fun G' => ?_
  unfold symPhiH
  exact le_ciSup (f := fun κ => (1 / (n : ℝ)) * ∑ i, (F κ i (G' i) - F κ i (G i)))
    (Set.finite_range _).bddAbove κ

theorem symPhiH_swapSel (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    symPhiH F (swapSel ε p) = symPhiEpsH F ε p := by
  unfold symPhiH symPhiEpsH swapSel
  congr 1
  funext κ
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ε i <;> simp [h, sgn]

theorem symPhiEpsH_le (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    symPhiEpsH F ε p ≤ symAH F ε p.1 + symAH F (fun i => !ε i) p.2 := by
  refine ciSup_le fun κ => ?_
  have e1 := le_ciSup (f := fun κ => ∑ i, sgn (ε i) * (F κ i (p.1 i) / n))
    (Set.finite_range _).bddAbove κ
  have e2 := le_ciSup (f := fun κ => ∑ i, sgn ((fun i => !ε i) i) * (F κ i (p.2 i) / n))
    (Set.finite_range _).bddAbove κ
  have heq : (1 / (n : ℝ)) * ∑ i, sgn (ε i) * (F κ i (p.1 i) - F κ i (p.2 i)) =
      ∑ i, sgn (ε i) * (F κ i (p.1 i) / n) +
        ∑ i, sgn ((fun i => !ε i) i) * (F κ i (p.2 i) / n) := by
    simp only [sgn_not, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact add_le_add e1 e2

end

set_option maxHeartbeats 1000000 in
/-- **Symmetrization** with row-dependent function families. -/
theorem symmetrizationH (F : ι → Fin n → E → ℝ) (hFm : ∀ κ i, Measurable (F κ i))
    (hFi : ∀ κ i, Integrable (F κ i) μ) :
    ∫ G, symLH μ F G ∂(Measure.pi fun _ : Fin n => μ) ≤
      (2 / 2 ^ n) * ∑ ε : Fin n → Bool, ∫ G, symAH F ε G ∂(Measure.pi fun _ : Fin n => μ) := by
  set P := Measure.pi fun _ : Fin n => μ
  have step2 : ∫ G, symLH μ F G ∂P ≤ ∫ p, symPhiH F p ∂(P.prod P) := by
    rw [integral_prod_symm _ (integrable_symPhiH F hFm hFi)]
    exact integral_mono (integrable_symLH F hFm hFi)
      (Integrable.integral_prod_right (integrable_symPhiH F hFm hFi))
      (symLH_le_integral F hFm hFi)
  have hswap : ∀ ε, ∫ p, symPhiH F p ∂(P.prod P) = ∫ p, symPhiEpsH F ε p ∂(P.prod P) := by
    intro ε
    have hmp := measurePreserving_swapSel μ ε
    have hg : AEStronglyMeasurable (symPhiH (n := n) F)
        (Measure.map (swapSel ε) (P.prod P)) := by
      rw [hmp.map_eq]; exact (measurable_symPhiH F hFm).aestronglyMeasurable
    calc ∫ p, symPhiH F p ∂(P.prod P)
        = ∫ p, symPhiH F p ∂(Measure.map (swapSel ε) (P.prod P)) := by
          rw [hmp.map_eq]
      _ = ∫ p, symPhiH F (swapSel ε p) ∂(P.prod P) := integral_map hmp.measurable.aemeasurable hg
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p =>
          symPhiH_swapSel F hFm hFi ε p)
  have step4 : ∀ ε, ∫ p, symPhiEpsH F ε p ∂(P.prod P) ≤
      ∫ H, symAH F ε H ∂P + ∫ H, symAH F (fun i => !ε i) H ∂P := by
    intro ε
    have hA1 := (integrable_symAH F hFm hFi ε).comp_fst P
    have hA2 := (integrable_symAH F hFm hFi (fun i => !ε i)).comp_snd P
    calc ∫ p, symPhiEpsH F ε p ∂(P.prod P)
        ≤ ∫ p, (symAH F ε p.1 + symAH F (fun i => !ε i) p.2) ∂(P.prod P) :=
          integral_mono (integrable_symPhiEpsH F hFm hFi ε) (hA1.add hA2)
            (symPhiEpsH_le F hFm hFi ε)
      _ = _ := by
          rw [integral_add hA1 hA2, integral_fun_fst (f := symAH F ε),
            integral_fun_snd (f := symAH F (fun i => !ε i))]
          simp only [probReal_univ, one_smul]
          rfl
  have hinv : ∑ ε : Fin n → Bool, ∫ H, symAH F (fun i => !ε i) H ∂P =
      ∑ ε, ∫ H, symAH F ε H ∂P := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun ε i => !ε i, fun ε i => !ε i, fun ε => by funext i; simp,
        fun ε => by funext i; simp⟩
    exact e.sum_comp (fun ε => ∫ H, symAH F ε H ∂P)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (2 : ℝ) ^ n * ∫ p, symPhiH F p ∂(P.prod P) ≤ 2 * ∑ ε, ∫ H, symAH F ε H ∂P := by
    calc (2 : ℝ) ^ n * ∫ p, symPhiH F p ∂(P.prod P) =
          ∑ _ε : Fin n → Bool, ∫ p, symPhiH F p ∂(P.prod P) := by
          rw [Finset.sum_const, Finset.card_univ]; simp
      _ = ∑ ε, ∫ p, symPhiEpsH F ε p ∂(P.prod P) := Finset.sum_congr rfl fun ε _ => hswap ε
      _ ≤ ∑ ε, (∫ H, symAH F ε H ∂P + ∫ H, symAH F (fun i => !ε i) H ∂P) :=
          Finset.sum_le_sum fun ε _ => step4 ε
      _ = 2 * ∑ ε, ∫ H, symAH F ε H ∂P := by rw [Finset.sum_add_distrib, hinv]; ring
  calc ∫ G, symLH μ F G ∂P ≤ ∫ p, symPhiH F p ∂(P.prod P) := step2
    _ ≤ (2 / 2 ^ n) * ∑ ε, ∫ H, symAH F ε H ∂P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2n]; linarith

end SymH

/-! ### Weighted Rademacher sums -/

theorem sum_sq_sum_wsgn {n : ℕ} (w : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (∑ i, w i * sgn (ε i)) ^ 2 = 2 ^ n * ∑ i, w i ^ 2 := by
  classical
  have hexp : ∀ ε : Fin n → Bool, (∑ i, w i * sgn (ε i)) ^ 2 =
      ∑ i, ∑ j, w i * w j * (sgn (ε i) * sgn (ε j)) := by
    intro ε; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, ∑ ε : Fin n → Bool, ∑ j, w i * w j * (sgn (ε i) * sgn (ε j)) =
      2 ^ n * w i ^ 2 := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.mul_sum]
      simp_rw [← sq, sgn_sq]; simp [mul_comm]
    · intro j _ hji
      rw [← Finset.mul_sum, sum_sgn_mul_sgn (Ne.symm hji), mul_zero]
    · simp
  simp_rw [this]
  rw [← Finset.mul_sum]

theorem sum_abs_sum_wsgn_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i ^ 2 ≤ 1) :
    ∑ ε : Fin n → Bool, |∑ i, w i * sgn (ε i)| ≤ 2 ^ n * Real.sqrt n := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun ε => |∑ i, w i * sgn (ε i)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    sum_sq_sum_wsgn] at hcs
  have hw' : ∑ i, w i ^ 2 ≤ n := by
    calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw i
      _ = n := by simp
  have h0 : 0 ≤ ∑ ε : Fin n → Bool, |∑ i, w i * sgn (ε i)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : (2 : ℝ) ^ n * Real.sqrt n = Real.sqrt (((2 : ℝ) ^ n) ^ 2 * n) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hr]
  apply Real.le_sqrt_of_sq_le
  calc (∑ ε : Fin n → Bool, |∑ i, w i * sgn (ε i)|) ^ 2
      ≤ (2 ^ n : ℕ) * (2 ^ n * ∑ i, w i ^ 2) := hcs
    _ ≤ (2 ^ n : ℕ) * (2 ^ n * n) := by gcongr
    _ = ((2 : ℝ) ^ n) ^ 2 * n := by push_cast; ring

/-! ### Contraction -/

theorem contraction_abs_gen {n : ℕ} {T : Type*} [Fintype T] [Nonempty T] (t : T → Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (⨆ κ, ∑ j, sgn (ε j) * (|t κ j| / n)) ≤
      ∑ ε : Fin n → Bool, ⨆ κ, ∑ j, sgn (ε j) * (t κ j / n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcon := rademacher_contraction n (fun κ j => t κ j / n) (fun _ => 0)
    (fun _ => fun x : ℝ => |x|) (fun _ u v => abs_abs_sub_abs_le_abs_sub u v)
    (M := ∑ κ, ∑ j, |t κ j / n|) (Mc := 0) (fun κ j => by
      calc |t κ j / n| ≤ ∑ j, |t κ j / n| := Finset.single_le_sum (f := fun j => |t κ j / n|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun κ => ∑ j, |t κ j / n|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ κ))
    (fun _ => by simp)
  simp only [zero_add] at hcon
  refine le_trans (le_of_eq ?_) hcon
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1; funext κ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_div, abs_of_nonneg hn0]

/-! ### The hybrid family -/

theorem frobPair_add_left {d : ℕ} (z z' R : SqMat d) :
    frobPair (z + z') R = frobPair z R + frobPair z' R := by
  simp only [frobPair_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobPair_gaussMat {d : ℕ} (X : Seed d) (R : SqMat d) :
    frobPair (gaussMat d X) R =
      ∑ k, ∑ l, Real.sqrt (2 / (d : ℝ)) * (1 / 2 * (X (k, l) + X (l, k))) * R k l := by
  simp only [gaussMat, seedMat, frobPair_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]

theorem measurable_frobPair_rowMap (d : ℕ) (c : Bool) (R : SqMat d) :
    Measurable fun X : Seed d => frobPair (rowMap d c X) R := by
  cases c
  · simp only [rowMap, Bool.false_eq_true, ↓reduceIte]
    simp_rw [frobPair_gaussMat]
    fun_prop
  · simp only [rowMap, ↓reduceIte]
    exact ((continuous_frobPair_quadFeature R).comp
      (continuous_pi fun k => continuous_apply (k, k))).measurable

theorem integrable_frobPair_rowMap (d : ℕ) (c : Bool) (R : SqMat d) :
    Integrable (fun X : Seed d => frobPair (rowMap d c X) R) (seedLaw d) := by
  cases c
  · simp only [rowMap, Bool.false_eq_true, ↓reduceIte]
    simp_rw [frobPair_gaussMat]
    have hc : ∀ q : Fin d × Fin d, Integrable (fun X : Seed d => X q) (seedLaw d) := by
      intro q
      unfold seedLaw
      have h0 := memLp_id_gaussianReal (μ := 0) (v := 1) 1
      rw [ENNReal.coe_one] at h0
      have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := memLp_one_iff_integrable.1 h0
      exact integrable_comp_eval (μ := fun _ : Fin d × Fin d => gaussianReal 0 1) (i := q) h1
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (((hc (k, l)).add (hc (l, k))).const_mul _ |>.const_mul _).mul_const _
  · simp only [rowMap, ↓reduceIte]
    have hmp : MeasurePreserving diagSeed (seedLaw d) (stdGaussianPi d) :=
      ⟨measurable_diagSeed d, map_diagSeed d⟩
    have h := (memLp_frobPair_quadFeature (d := d) R).integrable (by norm_num)
    rw [← hmp.map_eq] at h
    exact h.comp_measurable hmp.measurable

variable {d n N : ℕ}

/-- `t κ j X = Option.elim κ 0 (k ↦ [j ≠ i] (b k − ⟨Z_{p j}(X), R k⟩))`. -/
noncomputable def tFun (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    (κ : Option (Fin N)) (j : Fin n) (X : Seed d) : ℝ :=
  Option.elim κ 0 fun k => if j = i then 0 else b k - frobPair (rowMap d (p j) X) (R k)

/-- The row-dependent family `|t κ j|`. -/
noncomputable def hFam (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    (κ : Option (Fin N)) (j : Fin n) (X : Seed d) : ℝ :=
  |tFun p i R b κ j X|

theorem measurable_hFam (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    (κ : Option (Fin N)) (j : Fin n) : Measurable (hFam p i R b κ j) := by
  unfold hFam
  refine Measurable.abs ?_
  rcases κ with _ | k
  · exact measurable_const
  · by_cases hj : j = i
    · subst hj
      have : tFun p j R b (some k) j = fun _ => 0 := by funext X; simp [tFun]
      rw [this]; exact measurable_const
    · have : tFun p i R b (some k) j = fun X => b k - frobPair (rowMap d (p j) X) (R k) := by
        funext X; simp [tFun, hj]
      rw [this]
      exact measurable_const.sub (measurable_frobPair_rowMap d (p j) (R k))

theorem integrable_hFam (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    (κ : Option (Fin N)) (j : Fin n) : Integrable (hFam p i R b κ j) (seedLaw d) := by
  unfold hFam
  refine Integrable.abs ?_
  rcases κ with _ | k
  · exact integrable_const _
  · by_cases hj : j = i
    · subst hj
      have : tFun p j R b (some k) j = fun _ => 0 := by funext X; simp [tFun]
      rw [this]; exact integrable_const _
    · have : tFun p i R b (some k) j = fun X => b k - frobPair (rowMap d (p j) X) (R k) := by
        funext X; simp [tFun, hj]
      rw [this]
      exact (integrable_const _).sub (integrable_frobPair_rowMap d (p j) (R k))

theorem devFam_eq_symLH (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    (x : Fin n → Seed d) :
    (⨆ κ, devFam p i R b κ x) = symLH (seedLaw d) (hFam p i R b) x := by
  unfold symLH
  congr 1; funext κ
  rcases κ with _ | k
  · simp [devFam, hFam, tFun]
  · simp only [devFam, Option.elim, devH]
    congr 1
    have hG : ∀ j, ((∫ y, hFam p i R b (some k) j y ∂seedLaw d) - hFam p i R b (some k) j (x j))
        = if j = i then 0 else popRow d (p j) (R k) (b k) - rowFun d (p j) (R k) (b k) (x j) := by
      intro j
      by_cases hj : j = i
      · simp [hFam, tFun, hj]
      · simp only [hFam, tFun, Option.elim, hj, ↓reduceIte]
        rfl
    simp_rw [hG]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]

/-! ### The pointwise bound after contraction -/

/-- Weights `[j ≠ i]`. -/
noncomputable def wAll (i : Fin n) (j : Fin n) : ℝ := if j = i then 0 else 1

/-- Weights `[j ≠ i ∧ p j]`. -/
noncomputable def wAct (p : Fin n → Bool) (i : Fin n) (j : Fin n) : ℝ :=
  if j = i then 0 else if p j then 1 else 0

/-- Weights `[j ≠ i ∧ ¬ p j]`. -/
noncomputable def wRef (p : Fin n → Bool) (i : Fin n) (j : Fin n) : ℝ :=
  if j = i then 0 else if p j then 0 else 1

theorem abs_w_mul_sgn_le (w : ℝ) (hw : w = 0 ∨ w = 1) (e : Bool) : |w * sgn e| ≤ 1 := by
  rcases hw with rfl | rfl <;> simp [abs_sgn]

theorem linear_bound (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hR : ∀ k, (R k).PosSemidef) (hRt : ∀ k, (R k).trace ≤ τ)
    (hb : ∀ k, |b k| ≤ 1) (x : Fin n → Seed d) (ε : Fin n → Bool) {rW rG : ℝ}
    (hrW0 : 0 ≤ rW) (hrG0 : 0 ≤ rG)
    (hrW : QFBound (∑ j, (wAct p i j * sgn (ε j)) •
      (vecMulVec (diagSeed (x j)) (diagSeed (x j)) - 1)) rW)
    (hrG : QFBound (∑ j, (wRef p i j * sgn (ε j)) • gaussMat d (x j)) rG) :
    (⨆ κ, ∑ j, sgn (ε j) * (tFun p i R b κ j (x j) / n)) ≤
      (1 / (n : ℝ)) * (|∑ j, wAll i j * sgn (ε j)| + τ * (rW / Real.sqrt d + rG)) := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
  have hrr : 0 ≤ rW / Real.sqrt d + rG := by positivity
  refine ciSup_le fun κ => ?_
  rcases κ with _ | k
  · simp only [tFun, Option.elim, zero_div, mul_zero, Finset.sum_const_zero]
    have := abs_nonneg (∑ j, wAll i j * sgn (ε j))
    positivity
  · set A := ∑ j, (wAct p i j * sgn (ε j)) • (vecMulVec (diagSeed (x j)) (diagSeed (x j)) - 1)
    set G := ∑ j, (wRef p i j * sgn (ε j)) • gaussMat d (x j)
    set M : SqMat d := (Real.sqrt d)⁻¹ • A + G
    have hM : QFBound M (rW / Real.sqrt d + rG) := by
      have := (hrW.smul (Real.sqrt d)⁻¹).add hrG
      rw [abs_of_nonneg (inv_nonneg.mpr hsd), ← div_eq_inv_mul] at this
      exact this
    have hfM : frobPair M (R k) = ∑ j, ((Real.sqrt d)⁻¹ * (wAct p i j * sgn (ε j) *
        frobPair (vecMulVec (diagSeed (x j)) (diagSeed (x j)) - 1) (R k)) +
        wRef p i j * sgn (ε j) * frobPair (gaussMat d (x j)) (R k)) := by
      simp only [M, A, G, frobPair_add_left, frobPair_smul_left, frobPair_sum_left,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    have hlin : ∑ j, sgn (ε j) * (tFun p i R b (some k) j (x j) / n) =
        (1 / (n : ℝ)) * (b k * ∑ j, wAll i j * sgn (ε j) - frobPair M (R k)) := by
      rw [hfM, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · simp [tFun, wAll, wAct, wRef, hj]
      · cases hpj : p j
        · simp only [tFun, Option.elim, hj, ↓reduceIte, wAll, wAct, wRef, hpj, rowMap,
            Bool.false_eq_true]
          ring
        · simp only [tFun, Option.elim, hj, ↓reduceIte, wAll, wAct, wRef, hpj, rowMap,
            quadFeature, frobPair_smul_left]
          ring
    rw [hlin]
    have hdual := abs_frobPair_le_of_QFBound (hR k) hM
    have hb1 : b k * ∑ j, wAll i j * sgn (ε j) ≤ |∑ j, wAll i j * sgn (ε j)| := by
      calc b k * ∑ j, wAll i j * sgn (ε j) ≤ |b k * ∑ j, wAll i j * sgn (ε j)| := le_abs_self _
        _ = |b k| * |∑ j, wAll i j * sgn (ε j)| := abs_mul _ _
        _ ≤ 1 * |∑ j, wAll i j * sgn (ε j)| := mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)
        _ = _ := one_mul _
    have h3 : -(frobPair M (R k)) ≤ τ * (rW / Real.sqrt d + rG) := by
      have := (abs_le.mp hdual).1
      have h4 : (rW / Real.sqrt d + rG) * (R k).trace ≤ (rW / Real.sqrt d + rG) * τ :=
        mul_le_mul_of_nonneg_left (hRt k) hrr
      linarith
    apply mul_le_mul_of_nonneg_left _ hn'
    linarith

/-! ### The main bound -/

set_option maxHeartbeats 2000000 in
theorem integral_iSup_devFam_le {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (p : Fin n → Bool)
    (i : Fin n) (R : Fin N → SqMat d) (b : Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hR : ∀ k, (R k).PosSemidef) (hRt : ∀ k, (R k).trace ≤ τ) (hb : ∀ k, |b k| ≤ 1) :
    Integrable (fun x => ⨆ κ, devFam p i R b κ x) (Measure.pi fun _ : Fin n => seedLaw d) ∧
    ∫ x, (⨆ κ, devFam p i R b κ x) ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤
      hybRate n d τ := by
  set P := Measure.pi fun _ : Fin n => seedLaw d
  set F := hFam p i R b
  have hFm := measurable_hFam p i R b
  have hFi := integrable_hFam (d := d) p i R b
  have hEq : (fun x => ⨆ κ, devFam p i R b κ x) = symLH (seedLaw d) F := by
    funext x; exact devFam_eq_symLH p i R b x
  rw [hEq]
  refine ⟨integrable_symLH F hFm hFi, ?_⟩
  have hsym := symmetrizationH (μ := seedLaw d) F hFm hFi
  -- operator norms: actual rows
  have hw01 : ∀ (w : Fin n → ℝ), (∀ j, w j = 0 ∨ w j = 1) → ∀ (ε : Fin n → Bool) j,
      |w j * sgn (ε j)| ≤ 1 := fun w hw ε j => abs_w_mul_sgn_le _ (hw j) _
  have hwA : ∀ j, wAct p i j = 0 ∨ wAct p i j = 1 := fun j => by
    unfold wAct; split_ifs <;> simp
  have hwR : ∀ j, wRef p i j = 0 ∨ wRef p i j = 1 := fun j => by
    unfold wRef; split_ifs <;> simp
  have hwAll : ∀ j, wAll i j ^ 2 ≤ 1 := fun j => by
    unfold wAll; split_ifs <;> simp
  set P' := Measure.pi fun _ : Fin n => stdGaussianPi d with hP'
  have hopA : ∀ ε : Fin n → Bool, ∃ r : (Fin n → Fin d → ℝ) → ℝ, Measurable r ∧ (∀ G, 0 ≤ r G) ∧
      (∀ G, QFBound (∑ j, (wAct p i j * sgn (ε j)) • (Matrix.vecMulVec (G j) (G j) - 1)) (r G)) ∧
      Integrable r P' ∧ ∫ G, r G ∂P' ≤ 200 * (Real.sqrt ((n : ℝ) * d) + d) := fun ε =>
    exists_qfBound_signedCov d n (fun j => wAct p i j * sgn (ε j)) (hw01 _ hwA ε)
  choose rA hrAm hrA0 hrAQ hrAi hrAint using hopA
  have hopG : ∀ ε : Fin n → Bool, ∃ r : (Fin n → Seed d) → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, QFBound (∑ j, (wRef p i j * sgn (ε j)) • gaussMat d (x j)) (r x)) ∧
      Integrable r P ∧ ∫ x, r x ∂P ≤ 400 * Real.sqrt n := fun ε =>
    exists_qfBound_gaussSum hd hn (fun j => wRef p i j * sgn (ε j)) (hw01 _ hwR ε)
  choose rG hrGm hrG0 hrGQ hrGi hrGint using hopG
  -- pull back the actual-row bound along the diagonal seeds
  have hmp : MeasurePreserving diagSeeds P P' := measurePreserving_diagSeeds d n
  set rA' : (Fin n → Bool) → (Fin n → Seed d) → ℝ := fun ε x => rA ε (diagSeeds x)
  have hrA'i : ∀ ε, Integrable (rA' ε) P := fun ε => by
    have h := hrAi ε
    rw [← hmp.map_eq] at h
    exact h.comp_measurable hmp.measurable
  have hrA'int : ∀ ε, ∫ x, rA' ε x ∂P ≤ 200 * (Real.sqrt ((n : ℝ) * d) + d) := fun ε => by
    have : ∫ x, rA' ε x ∂P = ∫ G, rA ε G ∂P' := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        ((hrAm ε).aestronglyMeasurable)]
    rw [this]; exact hrAint ε
  set K : ℝ := 200 * (Real.sqrt ((n : ℝ) * d) + d) / Real.sqrt d + 400 * Real.sqrt n
  have hpt : ∀ x : Fin n → Seed d, ∑ ε : Fin n → Bool, symAH F ε x ≤
      ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ j, wAll i j * sgn (ε j)| +
        τ * (rA' ε x / Real.sqrt d + rG ε x)) := by
    intro x
    have h := contraction_abs_gen (n := n) (fun κ j => tFun p i R b κ j (x j))
    refine le_trans (le_of_eq ?_) (h.trans (Finset.sum_le_sum fun ε _ =>
      linear_bound p i R b hτ hR hRt hb x ε (hrA0 ε _) (hrG0 ε x) (hrAQ ε _) (hrGQ ε x)))
    rfl
  have hAi : ∀ ε, Integrable (symAH F ε) P := fun ε => integrable_symAH F hFm hFi ε
  have hRi : ∀ ε : Fin n → Bool, Integrable (fun x => (1 / (n : ℝ)) *
      (|∑ j, wAll i j * sgn (ε j)| + τ * (rA' ε x / Real.sqrt d + rG ε x))) P := fun ε =>
    ((integrable_const _).add ((((hrA'i ε).div_const _).add (hrGi ε)).const_mul τ)).const_mul _
  have hsum : ∑ ε : Fin n → Bool, ∫ x, symAH F ε x ∂P ≤
      ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ j, wAll i j * sgn (ε j)| + τ * K) := by
    rw [← integral_finsetSum _ fun ε _ => hAi ε]
    calc ∫ x, ∑ ε : Fin n → Bool, symAH F ε x ∂P
        ≤ ∫ x, ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ j, wAll i j * sgn (ε j)| +
            τ * (rA' ε x / Real.sqrt d + rG ε x)) ∂P :=
          integral_mono (integrable_finsetSum _ fun ε _ => hAi ε)
            (integrable_finsetSum _ fun ε _ => hRi ε) hpt
      _ = ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ j, wAll i j * sgn (ε j)| +
            τ * ((∫ x, rA' ε x ∂P) / Real.sqrt d + ∫ x, rG ε x ∂P)) := by
          rw [integral_finsetSum _ fun ε _ => hRi ε]
          refine Finset.sum_congr rfl fun ε _ => ?_
          have hA1 : Integrable (fun x => rA' ε x / Real.sqrt d) P := (hrA'i ε).div_const _
          have hT : Integrable (fun x => τ * (rA' ε x / Real.sqrt d + rG ε x)) P :=
            (hA1.add (hrGi ε)).const_mul τ
          rw [integral_const_mul, integral_add (integrable_const _) hT, integral_const_mul,
            integral_add hA1 (hrGi ε), integral_div]
          simp
      _ ≤ _ := by
          refine Finset.sum_le_sum fun ε _ => ?_
          have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
          have h1 := hrA'int ε
          have h2 := hrGint ε
          have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
          gcongr
          exact add_le_add (div_le_div_of_nonneg_right h1 hsd) h2
  have hsgn := sum_abs_sum_wsgn_le (wAll i) hwAll
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc ∫ x, symLH (seedLaw d) F x ∂P
      ≤ (2 / 2 ^ n) * ∑ ε : Fin n → Bool, ∫ x, symAH F ε x ∂P := hsym
    _ ≤ (2 / 2 ^ n) * ∑ ε : Fin n → Bool, (1 / (n : ℝ)) *
        (|∑ j, wAll i j * sgn (ε j)| + τ * K) := by gcongr
    _ = (2 / 2 ^ n) * (1 / (n : ℝ)) * (∑ ε : Fin n → Bool, |∑ j, wAll i j * sgn (ε j)| +
        2 ^ n * (τ * K)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (2 / 2 ^ n) * (1 / (n : ℝ)) * (2 ^ n * Real.sqrt n + 2 ^ n * (τ * K)) := by gcongr
    _ = hybRate n d τ := by
        unfold hybRate; simp only [K]; field_simp

end EllipsoidFitting.TighterWindow.Hybrid.Sym
