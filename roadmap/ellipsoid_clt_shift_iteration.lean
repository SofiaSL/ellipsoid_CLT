import roadmap.ellipsoid_clt_shift_exponential

/-!
# Iterating shifted energies at a backwards sequence of tilts

No independence of the prefix cones is used. Conditioning resamples
just the next point and restricts the estimate to surviving histories.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}

variable {c : ℝ}
open private RowVariation.redraw from roadmap.ellipsoid_clt_row_gaussian

lemma resample (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row d)
    (k : Fin m) (hδ : (d:ℝ)*log d^900 ≤ D d k.val)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) (hc' : c ≤ 1/(d:ℝ)) :
    (∫ v, weightExp (k.val+1) i s q c v ∂pilotLawMeasure d m) ≤
    ∫ v, weightExp k.val i s (prev (D d k.val) q) (c*mult (D d k.val) q) v ∂pilotLawMeasure d m := by
  let Y := weightExp (d:=d) (m:=m) (k.val+1) i s q c
  let T := fun p : Cloud d m × (Fin d → ℝ) => Function.update p.1 k p.2
  have ht := RowVariation.redraw d k
  have hi : Integrable Y (pilotLawMeasure d m) := weight_int _ _ _ _ hc
  have hj := ht.integrable_comp_of_integrable hi
  have he : (∫ p, (Y ∘ T) p ∂(pilotLawMeasure d m).prod (standardPointLaw d)) =
      ∫ v, Y v ∂pilotLawMeasure d m := by
    simp only [Function.comp_apply]
    rw [← integral_map ht.measurable.aemeasurable
      (by rw [ht.map_eq]; exact hi.aestronglyMeasurable), ht.map_eq]
  have hD := D_lower (by exact_mod_cast hd) hl hδ
  have hp : 0 < D d k.val := by linarith
  have hm : 0 ≤ c*mult (D d k.val) q := by unfold mult;positivity
  change (∫ v, Y v ∂pilotLawMeasure d m) ≤ _
  rw [← he, integral_prod _ hj]
  apply integral_mono hj.integral_prod_left (weight_int _ _ _ _ hm)
  intro v
  change (∫ g, Y (T (v,g)) ∂standardPointLaw d) ≤ weightExp k.val i s _ _ v
  by_cases hv : v ∈ held d m k.val ∧ |offset k.val v| ≤ band d
  · have hx (g : Fin d → ℝ) :
        Y (T (v,g)) = exp (c*surplus d (k.val+1) q
          (U ((prefixCone v k.val).cut (rowVector g)) i s q)) := by
      unfold Y T weightExp
      rw [indicator_of_mem ((held_update v k g).mpr hv),prefixCone_succ hd,prefixCone_update,
        Function.update_self]
      rfl
    simp only [hx]
    rw [weightExp,indicator_of_mem hv.1]
    exact one_step hd hl hrow hδ v hv.2 i s hq hc hc'
  · have hx (g : Fin d → ℝ) : Y (T (v,g)) = 0 :=
      indicator_of_notMem (mt (held_update v k g).mp hv) _
    simp only [hx,integral_zero]
    exact exp_nonneg _ _ _ _ _ _

def Base (d : ℕ) : Prop :=
  ∀ {m : ℕ} (v : Cloud d m) (i s : Bool) (q : ℝ),
    q ∈ Icc (0:ℝ) (log (d:ℝ)^80)⁻¹ →
    U (prefixCone v 0) i s q - D d 0*(1+q^2) ≤
      d*log (d:ℝ)^90 + D d 0*q^2/log (d:ℝ)^60

def eligible (d l : ℕ) (q : ℝ) := (D d l+1)*q^2 ≤ (d:ℝ)^2/log d^170

lemma prev_eligible (ha : 1 ≤ D d l) (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d (l+1) q) :
    eligible d l (prev (D d l) q) := by
  rw [eligible,D_step,sub_add_cancel] at he
  exact (prev_control ha hq).2.1.trans he

lemma base_eligible (hd : 0 < d) (hl : 100 ≤ log d) (_hq : 0 ≤ q) (he : eligible d 0 q) :
    q ≤ (log (d:ℝ)^80)⁻¹ := by
  have hL : 1 ≤ log d := by linarith
  have hp : 0 < log d := by linarith
  have hh : (d:ℝ)^2/4 ≤ D d 0+1 := by rw [D,haarCenter];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hw := (mul_le_mul_of_nonneg_right hh (sq_nonneg q)).trans he
  have hq' : q^2 ≤ 4/log d^170 := by field_simp at hw ⊢;linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,← pow_mul]
  apply hq'.trans
  field_simp
  rw [show 170 = 10 + 80*2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ hL (by decide : (10:ℕ) ≠ 0)]) (by positivity)

lemma initial_mgf (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base d)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d 0 q) (hc : 0 ≤ c) :
    (∫ v, weightExp 0 i s q c v ∂pilotLawMeasure d m) ≤ 1 := by
  have hp : 0 < log d := by linarith
  have hD : 0 ≤ D d 0 := by simp [D,haarCenter];positivity
  have h₁ : 0 ≤ portion d (D d 0) q := by unfold portion;positivity
  refine (integral_mono (weight_int _ _ _ _ hc) (integrable_const 1) ?_).trans_eq (by simp)
  intro v
  rw [weightExp,indicator_of_mem (show v ∈ held d m 0 from fun _ h => by omega)]
  apply exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos hc
  rw [surplus,sub_nonpos,budget,clock,Finset.range_zero,Finset.sum_empty,add_zero,mul_one]
  apply (hb v i s q ⟨hq.1,base_eligible hd hl hq.1 he⟩).trans
  apply le_trans _ (le_mul_of_one_le_left h₁ (amp_one _))
  unfold portion
  exact add_le_add (by linarith [show 0 ≤ (d:ℝ)*log d^90 by positivity])
    (by gcongr;linarith)

theorem iterate (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base d) (hrow : Row d)
    (i s : Bool) (hδ : (d:ℝ)*log d^900 ≤ D d l) (hm : l ≤ m)
    (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d l q) (hc : 0 ≤ c) (hc' : c*amp q ≤ 1/(d:ℝ)) :
    (∫ v, weightExp l i s q c v ∂pilotLawMeasure d m) ≤ 1 := by
  induction l generalizing q c with
  | zero => exact initial_mgf hd hl hb _ _ hq he hc
  | succ l ih =>
    have hL : 1 ≤ log d := by linarith
    have hδ' := hδ.trans (D_mono (by omega : l ≤ l+1))
    have ha := D_lower (by exact_mod_cast hd) hL hδ'
    have hp : 0 < D d l := by linarith
    apply (resample hd hL hrow (⟨l,hm⟩ : Fin m) hδ' i s hq hc
      ((le_mul_of_one_le_right hc (amp_one q)).trans hc')).trans
    apply ih hδ' (by omega) (prev_control ha hq).1 (prev_eligible ha hq he)
      (by unfold mult;positivity)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (prev_control ha hq).2.2 hc).trans hc'

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
