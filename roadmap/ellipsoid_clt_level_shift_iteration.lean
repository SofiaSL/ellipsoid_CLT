import roadmap.ellipsoid_clt_shift_terminal
import roadmap.ellipsoid_clt_level_shift_average

/-!
# Backward tilts on a rescaled history
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift hiding Row Step J J_nonneg J_integrable one_step weight_int resample
  initial_mgf iterate terminal_tail union_bound MixedEstimate mixedEstimate histories
variable {d m l : ℕ} {q c θ : ℝ}

open private RowVariation.redraw from roadmap.ellipsoid_clt_row_gaussian

lemma history_update (v : PilotWidth.Shift.Cloud d m) (k : Fin m) (g : Fin d → ℝ) :
    history θ (Function.update v k g) = Function.update (history θ v) k (scale θ d • g) := by
  ext i
  by_cases hi : i = k <;> simp [history,hi]

lemma history_meas (θ : ℝ) : Measurable (@history d m θ) := by unfold history;fun_prop

def W (θ : ℝ) (l : ℕ) (i s : Bool) (q c : ℝ) (v : PilotWidth.Shift.Cloud d m) :=
  weightExp l i s q c (history θ v)

lemma weight_int (l : ℕ) (i s : Bool) (q : ℝ) (hc : 0 ≤ c) :
    Integrable (W θ l i s q c) (pilotLawMeasure d m) := by
  let B := ∫ p, ‖probe i s q p‖^2 ∂law d
  have hb : ∀ v : PilotWidth.Shift.Cloud d m, U (cone θ v l) i s q ≤ B := by
    intro v
    exact integral_mono (energy_int _ _ _ _) (probe_lp i s q 2 (by norm_num)).norm.integrable_sq
      (fun p => SectionCone.energy_le _ _)
  have hm : Measurable (W (d:=d) (m:=m) θ l i s q c) := by
    have hf := energy_measurable (d:=d) (m:=m) l i s q
    exact (((hf.sub_const _).sub_const _).const_mul c).exp.indicator (held_meas _ _ l) |>.comp (history_meas θ)
  refine Integrable.of_bound hm.aestronglyMeasurable (exp (c*surplus d l q B)) (.of_forall fun v => ?_)
  unfold W weightExp
  by_cases h : history θ v ∈ held d m l
  swap
  · rw [indicator_of_notMem h,norm_zero]; positivity
  rw [indicator_of_mem h,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by unfold surplus;exact sub_le_sub (sub_le_sub (hb v) le_rfl) le_rfl) hc

def Row (θ : ℝ) (d : ℕ) : Prop :=
  ∀ {m : ℕ} (l : ℕ) (v : PilotWidth.Shift.Cloud d m),
    (d:ℝ)*log d^900 ≤ D d l → |offset l (history θ v)| ≤ band d →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := cone θ v l
    let r := D d l
    (∀ g, U (K.cut (rowVector θ g)) i s q ≤ U K i s q - J θ K i s q g) ∧
    Integrable (fun g => (J θ K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J θ K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J θ K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      mult r q*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60

lemma J_nonneg (θ : ℝ) (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :
    0 ≤ J θ K i s q g := mul_nonneg (by norm_num) (integral_nonneg fun p =>
      (K.drop_bounds (cutoff_nonneg K) _ _).1)

lemma one_step (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row θ d)
    (hδ : (d:ℝ)*log d^900 ≤ D d l) (v : PilotWidth.Shift.Cloud d m) (ho : |offset l (history θ v)| ≤ band d)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/(d:ℝ)) :
    let K := cone θ v l
    let r := D d l
    (∫ g, exp (c*surplus d (l+1) q (U (K.cut (rowVector θ g)) i s q)) ∂standardPointLaw d) ≤
      exp ((c*mult r q)*surplus d l (prev r q) (U K i s (prev r q))) := by
  intro K r
  obtain ⟨hb,hj,hv,hmean⟩ := hrow _ v hδ ho i s q hq
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hi := J_integrable θ K i s q hd
    (fun x hx => ((mem_prefixCone (history θ v) l _).mp hx).1.isHermitian)
  rw [mul_assoc c]
  refine conditional_mgf (J_nonneg θ K i s q) hi hj hc hv
    (x:=surplus d (l+1) q (U K i s q)) (fun g => ?_) ?_
  · unfold surplus;linarith only [hb g]
  · have hprice := budget_step hD hl (D_lower hD hl hδ) (D_upper hD l) hq
    unfold surplus
    rw [D_step]
    have ht : c*log d^5 ≤ log d^5/d := (mul_le_mul_of_nonneg_right hc'
      (by have : 0 < log d := by linarith
          positivity : 0 ≤ log d^5)).trans_eq (by ring)
    unfold K r
    linarith only [hprice,ht,hmean]

lemma resample (h4 : 4 < (d:ℝ)) (ha : θ < d) (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row θ d)
    (k : Fin m) (hδ : (d:ℝ)*log d^900 ≤ D d k.val)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) (hc' : c ≤ 1/(d:ℝ)) :
    (∫ v, W θ (k.val+1) i s q c v ∂pilotLawMeasure d m) ≤
    ∫ v, W θ k.val i s (prev (D d k.val) q) (c*mult (D d k.val) q) v ∂pilotLawMeasure d m := by
  let Y := W (d:=d) (m:=m) θ (k.val+1) i s q c
  let T := fun p : PilotWidth.Shift.Cloud d m × (Fin d → ℝ) => Function.update p.1 k p.2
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
  change (∫ g, Y (T (v,g)) ∂standardPointLaw d) ≤ W θ k.val i s _ _ v
  by_cases hv : history θ v ∈ held d m k.val ∧ |offset k.val (history θ v)| ≤ band d
  · have hx (g : Fin d → ℝ) :
        Y (T (v,g)) = exp (c*surplus d (k.val+1) q
          (U ((cone θ v k.val).cut (rowVector θ g)) i s q)) := by
      unfold Y T W weightExp
      rw [indicator_of_mem (by rw [history_update,held_update]; exact hv)]
      have eu : cone θ (Function.update v k g) k.val = cone θ v k.val := by
        unfold cone;rw [history_update,prefixCone_update]
      change exp (c*surplus d (k.val+1) q (U (cone θ (Function.update v k g) (k.val+1)) i s q)) = _
      rw [cone_succ h4 ha,eu,Function.update_self]
    simp only [hx]
    rw [W,weightExp,indicator_of_mem hv.1]
    exact one_step hd hl hrow hδ v hv.2 i s hq hc hc'
  · have hx (g : Fin d → ℝ) : Y (T (v,g)) = 0 :=
      by unfold Y T W weightExp;rw [indicator_of_notMem (by rw [history_update,held_update];exact hv)]
    simp only [hx,integral_zero]
    exact exp_nonneg _ _ _ _ _ (history θ v)

lemma initial_mgf (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base d)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d 0 q) (hc : 0 ≤ c) :
    (∫ v, W θ 0 i s q c v ∂pilotLawMeasure d m) ≤ 1 := by
  have hp : 0 < log d := by linarith
  have hD : 0 ≤ D d 0 := by simp [D,haarCenter];positivity
  have h₁ : 0 ≤ portion d (D d 0) q := by unfold portion;positivity
  refine (integral_mono (weight_int _ _ _ _ hc) (integrable_const 1) ?_).trans_eq (by simp)
  intro v
  rw [W,weightExp,indicator_of_mem (show history θ v ∈ held d m 0 from fun _ h => by omega)]
  apply exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos hc
  rw [surplus,sub_nonpos,budget,clock,Finset.range_zero,Finset.sum_empty,add_zero,mul_one]
  apply (hb (history θ v) i s q ⟨hq.1,base_eligible hd hl hq.1 he⟩).trans
  apply le_trans _ (le_mul_of_one_le_left h₁ (amp_one _))
  unfold portion
  exact add_le_add (by linarith [show 0 ≤ (d:ℝ)*log d^90 by positivity])
    (by gcongr;linarith)

theorem iterate (h4 : 4 < (d:ℝ)) (haθ : θ < d) (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base d) (hrow : Row θ d)
    (i s : Bool) (hδ : (d:ℝ)*log d^900 ≤ D d l) (hm : l ≤ m)
    (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d l q) (hc : 0 ≤ c) (hc' : c*amp q ≤ 1/(d:ℝ)) :
    (∫ v, W θ l i s q c v ∂pilotLawMeasure d m) ≤ 1 := by
  induction l generalizing q c with
  | zero => exact initial_mgf hd hl hb _ _ hq he hc
  | succ l ih =>
    have hL : 1 ≤ log d := by linarith
    have hδ' := hδ.trans (D_mono (by omega : l ≤ l+1))
    have ha := D_lower (by exact_mod_cast hd) hL hδ'
    have hp : 0 < D d l := by linarith
    apply (resample h4 haθ hd hL hrow (⟨l,hm⟩ : Fin m) hδ' i s hq hc
      ((le_mul_of_one_le_right hc (amp_one q)).trans hc')).trans
    apply ih hδ' (by omega) (prev_control ha hq).1 (prev_eligible ha hq he)
      (by unfold mult;positivity)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (prev_control ha hq).2.2 hc).trans hc'

end EllipsoidFitting.CriticalCLT.Level.Shift
