import Mathlib
import tighter.small_ball_deviation

/-!
# Symmetrization for finite families under the standard Gaussian sample

`symmetrization`: for a finite nonempty family `F κ` of measurable functions, each integrable
under `γ = stdGaussianPi d`, with means `m κ`, and the i.i.d. sample `P = γ^{⊗n}`:

`∫ sup_κ (1/n) ∑ᵢ (m κ − F κ(Gᵢ)) dP ≤ (2/2ⁿ) ∑_ε ∫ sup_κ ∑ᵢ εᵢ F κ(Gᵢ)/n dP`.

The proof uses a ghost sample, Jensen, the coordinate-swap invariance of `P ⊗ P`
(`measurePreserving_swapSel`), and the triangle inequality.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

/-! ### Coordinate swaps -/

/-- Swap the coordinates `i` with `ε i = false` between the two samples. -/
def swapSel (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) : (Fin n → E) × (Fin n → E) :=
  (fun i => if ε i then p.1 i else p.2 i, fun i => if ε i then p.2 i else p.1 i)

theorem measurePreserving_swapSel (μ : Measure E) [IsProbabilityMeasure μ] (ε : Fin n → Bool) :
    MeasurePreserving (swapSel ε) ((Measure.pi fun _ : Fin n => μ).prod
      (Measure.pi fun _ : Fin n => μ)) ((Measure.pi fun _ : Fin n => μ).prod
      (Measure.pi fun _ : Fin n => μ)) := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin n => μ.prod μ)
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin n) (fun _ => μ) (fun _ => μ)
  let c : Fin n → E × E → E × E := fun i => if ε i then id else Prod.swap
  have hc : ∀ i, MeasurePreserving (c i) (μ.prod μ) (μ.prod μ) := by
    intro i
    by_cases h : ε i
    · simp only [c, h, ite_true]; exact MeasurePreserving.id _
    · simp only [c, h]; exact Measure.measurePreserving_swap
  have hπ := measurePreserving_pi (fun _ : Fin n => μ.prod μ) (fun _ => μ.prod μ) hc
  have hcomp := he.comp (hπ.comp (MeasurePreserving.symm e he))
  convert hcomp using 1
  funext p
  ext i <;> by_cases h : ε i <;>
    simp [swapSel, e, c, h, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow]

/-! ### Finite suprema -/

theorem abs_iSup_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    |⨆ κ, f κ| ≤ ∑ κ, |f κ| := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  rw [abs_le]
  constructor
  · obtain ⟨κ0⟩ := ‹Nonempty ι›
    have h1 := le_ciSup hb κ0
    have h2 : |f κ0| ≤ ∑ κ, |f κ| :=
      Finset.single_le_sum (f := fun κ => |f κ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ κ0)
    linarith [neg_abs_le (f κ0)]
  · refine ciSup_le fun κ => ?_
    have h2 : |f κ| ≤ ∑ κ, |f κ| :=
      Finset.single_le_sum (f := fun κ => |f κ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ κ)
    linarith [le_abs_self (f κ)]

theorem integrable_iSup_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    [Fintype ι] [Nonempty ι] (f : ι → Ω → ℝ) (hm : ∀ κ, Measurable (f κ))
    (hi : ∀ κ, Integrable (f κ) μ) : Integrable (fun ω => ⨆ κ, f κ ω) μ := by
  have hmeas : Measurable fun ω => ⨆ κ, f κ ω := Measurable.iSup hm
  refine (integrable_finsetSum Finset.univ fun κ _ => (hi κ).abs).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  simpa using abs_iSup_le_sum (fun κ => f κ ω)

/-! ### Symmetrization -/

variable {μ : Measure E} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `sup_κ (1/n) ∑ᵢ (F κ(p₁ᵢ) − F κ(p₂ᵢ))`. -/
noncomputable def symPhi (F : ι → E → ℝ) (p : (Fin n → E) × (Fin n → E)) : ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, (F κ (p.1 i) - F κ (p.2 i))

/-- `sup_κ (1/n) ∑ᵢ εᵢ (F κ(p₁ᵢ) − F κ(p₂ᵢ))`. -/
noncomputable def symPhiEps (F : ι → E → ℝ) (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, sgn (ε i) * (F κ (p.1 i) - F κ (p.2 i))

/-- `sup_κ ∑ᵢ εᵢ F κ(Hᵢ)/n`. -/
noncomputable def symA (F : ι → E → ℝ) (ε : Fin n → Bool) (H : Fin n → E) : ℝ :=
  ⨆ κ, ∑ i, sgn (ε i) * (F κ (H i) / n)

/-- `sup_κ (1/n) ∑ᵢ (m κ − F κ(Hᵢ))`. -/
noncomputable def symL (μ : Measure E) (F : ι → E → ℝ) (H : Fin n → E) : ℝ :=
  ⨆ κ, (1 / (n : ℝ)) * ∑ i, ((∫ y, F κ y ∂μ) - F κ (H i))

section
variable (F : ι → E → ℝ) (hFm : ∀ κ, Measurable (F κ)) (hFi : ∀ κ, Integrable (F κ) μ)
include hFm

theorem measurable_comp_eval' (κ : ι) (i : Fin n) : Measurable fun G : Fin n → E => F κ (G i) :=
  (hFm κ).comp (measurable_pi_apply i)

theorem measurable_symPhi : Measurable (symPhi (n := n) F) :=
  Measurable.iSup fun κ => (Finset.measurable_sum _ fun i _ =>
    ((measurable_comp_eval' F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_eval' F hFm κ i).comp measurable_snd)).const_mul _

theorem measurable_symPhiEps (ε : Fin n → Bool) : Measurable (symPhiEps F ε) :=
  Measurable.iSup fun κ => (Finset.measurable_sum _ fun i _ => measurable_const.mul
    (((measurable_comp_eval' F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_eval' F hFm κ i).comp measurable_snd))).const_mul _

theorem measurable_symA (ε : Fin n → Bool) : Measurable (symA F ε) :=
  Measurable.iSup fun κ => Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((measurable_comp_eval' F hFm κ i).div_const _)

theorem measurable_symL : Measurable (symL (n := n) μ F) :=
  Measurable.iSup fun κ => (Finset.measurable_sum _ fun i _ =>
    measurable_const.sub (measurable_comp_eval' F hFm κ i)).const_mul _

include hFi

theorem integrable_comp_eval' (κ : ι) (i : Fin n) :
    Integrable (fun G : Fin n → E => F κ (G i)) (Measure.pi fun _ : Fin n => μ) :=
  integrable_comp_eval (μ := fun _ : Fin n => μ) (hFi κ)

theorem integrable_symPhi : Integrable (symPhi (n := n) F)
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ =>
    ((measurable_comp_eval' F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_eval' F hFm κ i).comp measurable_snd)).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ => ((integrable_comp_eval' F hFm hFi κ i).comp_fst _).sub
      ((integrable_comp_eval' F hFm hFi κ i).comp_snd _)).const_mul _)

theorem integrable_symPhiEps (ε : Fin n → Bool) : Integrable (symPhiEps F ε)
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ => measurable_const.mul
    (((measurable_comp_eval' F hFm κ i).comp measurable_fst).sub
      ((measurable_comp_eval' F hFm κ i).comp measurable_snd))).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ => ((((integrable_comp_eval' F hFm hFi κ i).comp_fst _).sub
      ((integrable_comp_eval' F hFm hFi κ i).comp_snd _)).const_mul _)).const_mul _)

theorem integrable_symA (ε : Fin n → Bool) : Integrable (symA F ε) (Measure.pi fun _ : Fin n => μ) :=
  integrable_iSup_fin _ (fun κ => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_comp_eval' F hFm κ i).div_const _))
    (fun κ => integrable_finsetSum _ fun i _ =>
      ((integrable_comp_eval' F hFm hFi κ i).div_const _).const_mul _)

theorem integrable_symL : Integrable (symL (n := n) μ F) (Measure.pi fun _ : Fin n => μ) :=
  integrable_iSup_fin _ (fun κ => (Finset.measurable_sum _ fun i _ =>
      measurable_const.sub (measurable_comp_eval' F hFm κ i)).const_mul _)
    (fun κ => (integrable_finsetSum _ fun i _ =>
      (integrable_const _).sub (integrable_comp_eval' F hFm hFi κ i)).const_mul _)

/-- Jensen with a ghost sample. -/
theorem symL_le_integral (G : Fin n → E) :
    symL μ F G ≤ ∫ G', symPhi F (G', G) ∂(Measure.pi fun _ : Fin n => μ) := by
  have hm' : ∀ κ, Measurable fun G' : Fin n → E =>
      (1 / (n : ℝ)) * ∑ i, (F κ (G' i) - F κ (G i)) := fun κ =>
    (Finset.measurable_sum _ fun i _ =>
      (measurable_comp_eval' F hFm κ i).sub measurable_const).const_mul _
  have hi' : ∀ κ, Integrable (fun G' : Fin n → E =>
      (1 / (n : ℝ)) * ∑ i, (F κ (G' i) - F κ (G i))) (Measure.pi fun _ : Fin n => μ) := fun κ =>
    (integrable_finsetSum _ fun i _ =>
      (integrable_comp_eval' F hFm hFi κ i).sub (integrable_const _)).const_mul _
  have hsec0 := integrable_iSup_fin _ hm' hi'
  have hsec : Integrable (fun G' => symPhi F (G', G)) (Measure.pi fun _ : Fin n => μ) := hsec0
  refine ciSup_le fun κ => ?_
  have hi : ∀ i : Fin n, Integrable (fun G' : Fin n → E => F κ (G' i) - F κ (G i))
      (Measure.pi fun _ : Fin n => μ) :=
    fun i => (integrable_comp_eval' F hFm hFi κ i).sub (integrable_const _)
  have heq : (1 / (n : ℝ)) * ∑ i, ((∫ y, F κ y ∂μ) - F κ (G i)) =
      ∫ G', (1 / (n : ℝ)) * ∑ i, (F κ (G' i) - F κ (G i)) ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_comp_eval' F hFm hFi κ i) (integrable_const _),
      integral_comp_eval (μ := fun _ : Fin n => μ) (hFm κ).aestronglyMeasurable]
    simp
  rw [heq]
  refine integral_mono ((integrable_finsetSum _ fun i _ => hi i).const_mul _) hsec fun G' => ?_
  unfold symPhi
  exact le_ciSup (f := fun κ => (1 / (n : ℝ)) * ∑ i, (F κ (G' i) - F κ (G i)))
    (Set.finite_range _).bddAbove κ

theorem symPhi_swapSel (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    symPhi F (swapSel ε p) = symPhiEps F ε p := by
  unfold symPhi symPhiEps swapSel
  congr 1
  funext κ
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ε i <;> simp [h, sgn]

theorem symPhiEps_le (ε : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    symPhiEps F ε p ≤ symA F ε p.1 + symA F (fun i => !ε i) p.2 := by
  refine ciSup_le fun κ => ?_
  have e1 := le_ciSup (f := fun κ => ∑ i, sgn (ε i) * (F κ (p.1 i) / n))
    (Set.finite_range _).bddAbove κ
  have e2 := le_ciSup (f := fun κ => ∑ i, sgn ((fun i => !ε i) i) * (F κ (p.2 i) / n))
    (Set.finite_range _).bddAbove κ
  have heq : (1 / (n : ℝ)) * ∑ i, sgn (ε i) * (F κ (p.1 i) - F κ (p.2 i)) =
      ∑ i, sgn (ε i) * (F κ (p.1 i) / n) +
        ∑ i, sgn ((fun i => !ε i) i) * (F κ (p.2 i) / n) := by
    simp only [sgn_not, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact add_le_add e1 e2

end

set_option maxHeartbeats 1000000 in
/-- **Symmetrization.** -/
theorem symmetrization (F : ι → E → ℝ) (hFm : ∀ κ, Measurable (F κ))
    (hFi : ∀ κ, Integrable (F κ) μ) :
    ∫ G, symL μ F G ∂(Measure.pi fun _ : Fin n => μ) ≤
      (2 / 2 ^ n) * ∑ ε : Fin n → Bool, ∫ G, symA F ε G ∂(Measure.pi fun _ : Fin n => μ) := by
  set P := Measure.pi fun _ : Fin n => μ
  have step2 : ∫ G, symL μ F G ∂P ≤ ∫ p, symPhi F p ∂(P.prod P) := by
    rw [integral_prod_symm _ (integrable_symPhi F hFm hFi)]
    exact integral_mono (integrable_symL F hFm hFi)
      (Integrable.integral_prod_right (integrable_symPhi F hFm hFi)) (symL_le_integral F hFm hFi)
  have hswap : ∀ ε, ∫ p, symPhi F p ∂(P.prod P) = ∫ p, symPhiEps F ε p ∂(P.prod P) := by
    intro ε
    have hmp := measurePreserving_swapSel μ ε
    have hg : AEStronglyMeasurable (symPhi (n := n) F) (Measure.map (swapSel ε) (P.prod P)) := by
      rw [hmp.map_eq]; exact (measurable_symPhi (n := n) (F := F) (hFm := hFm)).aestronglyMeasurable
    calc ∫ p, symPhi F p ∂(P.prod P) = ∫ p, symPhi F p ∂(Measure.map (swapSel ε) (P.prod P)) := by
          rw [hmp.map_eq]
      _ = ∫ p, symPhi F (swapSel ε p) ∂(P.prod P) := integral_map hmp.measurable.aemeasurable hg
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p => symPhi_swapSel F hFm hFi ε p)
  have step4 : ∀ ε, ∫ p, symPhiEps F ε p ∂(P.prod P) ≤
      ∫ H, symA F ε H ∂P + ∫ H, symA F (fun i => !ε i) H ∂P := by
    intro ε
    have hA1 := (integrable_symA F hFm hFi ε).comp_fst P
    have hA2 := (integrable_symA F hFm hFi (fun i => !ε i)).comp_snd P
    calc ∫ p, symPhiEps F ε p ∂(P.prod P)
        ≤ ∫ p, (symA F ε p.1 + symA F (fun i => !ε i) p.2) ∂(P.prod P) :=
          integral_mono (integrable_symPhiEps F hFm hFi ε) (hA1.add hA2) (symPhiEps_le F hFm hFi ε)
      _ = _ := by
          rw [integral_add hA1 hA2, integral_fun_fst (f := symA F ε),
            integral_fun_snd (f := symA F (fun i => !ε i))]
          simp only [probReal_univ, one_smul]
          rfl
  have hinv : ∑ ε : Fin n → Bool, ∫ H, symA F (fun i => !ε i) H ∂P =
      ∑ ε, ∫ H, symA F ε H ∂P := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun ε i => !ε i, fun ε i => !ε i, fun ε => by funext i; simp,
        fun ε => by funext i; simp⟩
    exact e.sum_comp (fun ε => ∫ H, symA F ε H ∂P)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (2 : ℝ) ^ n * ∫ p, symPhi F p ∂(P.prod P) ≤ 2 * ∑ ε, ∫ H, symA F ε H ∂P := by
    calc (2 : ℝ) ^ n * ∫ p, symPhi F p ∂(P.prod P) =
          ∑ _ε : Fin n → Bool, ∫ p, symPhi F p ∂(P.prod P) := by
          rw [Finset.sum_const, Finset.card_univ]; simp
      _ = ∑ ε, ∫ p, symPhiEps F ε p ∂(P.prod P) := Finset.sum_congr rfl fun ε _ => hswap ε
      _ ≤ ∑ ε, (∫ H, symA F ε H ∂P + ∫ H, symA F (fun i => !ε i) H ∂P) :=
          Finset.sum_le_sum fun ε _ => step4 ε
      _ = 2 * ∑ ε, ∫ H, symA F ε H ∂P := by rw [Finset.sum_add_distrib, hinv]; ring
  calc ∫ G, symL μ F G ∂P ≤ ∫ p, symPhi F p ∂(P.prod P) := step2
    _ ≤ (2 / 2 ^ n) * ∑ ε, ∫ H, symA F ε H ∂P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2n]; linarith

end EllipsoidFitting.TighterWindow
