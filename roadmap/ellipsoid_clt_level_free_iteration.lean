import roadmap.ellipsoid_clt_level_free_budget

/-!
# Backward exponential estimates stopped at either dimension threshold

Every test of the two dimension bands is a function of the exposed
prefix only. The resampling identity therefore works on the intersection
of the two bands, including the last permitted step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift (Pair law D prev amp mult clock prev_control D_step D_lower D_upper
  D_mono eligible base_eligible prev_eligible cutoff_nonneg conditional_mgf clock_one clock_step
  clock_bound amp_one amp_bound late_eligible clipped regression_bound regression_error factor_one
  normalized_error slope Regime sign terminal_range)
variable {d m l : ℕ} {q c θ : ℝ}

open private RowVariation.redraw from roadmap.ellipsoid_clt_row_gaussian

def held (θ : ℝ) (d m l : ℕ) := {v : PilotWidth.Shift.Cloud d m | ∀ j < l, Band θ v j}

lemma held_meas (θ : ℝ) (d m l : ℕ) : MeasurableSet (held θ d m l) := by
  simp only [held,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => band_meas θ j

lemma band_update (v : PilotWidth.Shift.Cloud d m) (k : Fin m) (g : Fin d → ℝ) (hl : l ≤ k.val) :
    Band θ (Function.update v k g) l ↔ Band θ v l := by
  have hf : free θ (Function.update v k g) l = free θ v l := by
    apply SetLike.ext
    intro u
    rw [mem_free_inner,mem_free_inner]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Function.update_of_ne (by intro he;subst he;omega)]
  have he : offset l (history θ (Function.update v k g)) = offset l (history θ v) := by
    rw [Level.Shift.history_update,offset_update _ _ _ hl]
  have hc : (cone θ (Function.update v k g) l).dimension = (cone θ v l).dimension :=
    by unfold offset at he;unfold cone;linarith only [he]
  rw [Band,Band,he,gap,gap,hf,hc]

lemma held_update (v : PilotWidth.Shift.Cloud d m) (k : Fin m) (g : Fin d → ℝ) :
    Function.update v k g ∈ held θ d m (k.val+1) ↔ v ∈ held θ d m k.val ∧ Band θ v k.val := by
  constructor
  · intro h
    exact ⟨fun j hj => (band_update v k g hj.le).mp (h j (by omega)),
      (band_update v k g le_rfl).mp (h _ (by omega))⟩
  · rintro ⟨h,h'⟩ j hj
    rw [band_update v k g (by omega)]
    rcases lt_or_eq_of_le (show j ≤ k.val by omega) with he|he
    · exact h _ he
    · rwa [he]

def surplus (d l : ℕ) (q u : ℝ) := u - D d l*(1+q^2) - budget d l q

def W (θ : ℝ) (l : ℕ) (i s : Bool) (q c : ℝ) (v : PilotWidth.Shift.Cloud d m) :=
  (held θ d m l).indicator (fun x =>
    exp (c*surplus d l q (U (free θ x l) i s q))) v

lemma exp_nonneg (l : ℕ) (i s : Bool) (q c : ℝ) (v : PilotWidth.Shift.Cloud d m) :
    0 ≤ W θ l i s q c v := indicator_nonneg (fun _ _ => (exp_pos _).le) v

lemma energy_measurable (θ : ℝ) (l : ℕ) (i s : Bool) (q : ℝ) :
    Measurable (fun v : PilotWidth.Shift.Cloud d m => U (free θ v l) i s q) := by
  have he : Measurable (fun p : PilotWidth.Shift.Cloud d m × Pair d => (free θ p.1 l).energy (probe i s q p.2)) :=
    (free_energy_meas θ l).comp (measurable_fst.prodMk ((probe_meas i s q).comp measurable_snd))
  exact (he.stronglyMeasurable.integral_prod_right' (ν:=law d)).measurable

lemma weight_int (l : ℕ) (i s : Bool) (q : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (W θ l i s q c) (pilotLawMeasure d m) := by
  let B := ∫ p, ‖probe i s q p‖^2 ∂law d
  have hb : ∀ v : PilotWidth.Shift.Cloud d m, U (free θ v l) i s q ≤ B := by
    intro v
    exact integral_mono (energy_int _ _ _ _) (probe_lp i s q 2 (by norm_num)).norm.integrable_sq
      (fun p => SectionCone.energy_le _ _)
  have he : Measurable (fun v : PilotWidth.Shift.Cloud d m => U (free θ v l) i s q) :=
    energy_measurable θ l i s q
  refine (Integrable.of_bound (f:=fun v : PilotWidth.Shift.Cloud d m =>
      exp (c*surplus d l q (U (free θ v l) i s q))) (by apply Measurable.aestronglyMeasurable;unfold surplus;fun_prop)
      (exp (c*surplus d l q B)) (.of_forall fun v => ?_)).indicator (held_meas θ _ _ _)
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by unfold surplus;linarith [hb v]) hc

def Row (θ : ℝ) (d : ℕ) : Prop :=
  ∀ {m : ℕ} (l : ℕ) (v : PilotWidth.Shift.Cloud d m),
    (d:ℝ)*log d^900 ≤ D d l → Band θ v l →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := free θ v l
    let r := D d l
    (∀ g, U (K.cut (rowVector θ g)) i s q ≤ U K i s q - J θ K i s q g) ∧
    Integrable (fun g => (J θ K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J θ K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J θ K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      mult r q*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^112

lemma J_nonneg (θ : ℝ) (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :
    0 ≤ J θ K i s q g := mul_nonneg (by norm_num) (integral_nonneg fun p =>
      (K.drop_bounds (cutoff_nonneg K) _ _).1)

lemma one_step (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row θ d)
    (hδ : (d:ℝ)*log d^900 ≤ D d l) (v : PilotWidth.Shift.Cloud d m) (ho : Band θ v l)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/(d:ℝ)) :
    let K := free θ v l
    let r := D d l
    (∫ g, exp (c*surplus d (l+1) q (U (K.cut (rowVector θ g)) i s q)) ∂standardPointLaw d) ≤
      exp ((c*mult r q)*surplus d l (prev r q) (U K i s (prev r q))) := by
  intro K r
  obtain ⟨hb,hj,hv,hmean⟩ := hrow _ v hδ ho i s q hq
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hi := J_integrable θ K i s q hd
    (fun x hx => ((mem_free θ v l _).mp hx).1.isHermitian)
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

lemma resample (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row θ d)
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
  by_cases hv : v ∈ held θ d m k.val ∧ Band θ v k.val
  · have hx (g : Fin d → ℝ) :
        Y (T (v,g)) = exp (c*surplus d (k.val+1) q
          (U ((free θ v k.val).cut (rowVector θ g)) i s q)) := by
      unfold Y T W
      rw [indicator_of_mem (by rw [held_update]; exact hv)]
      have eu : free θ (Function.update v k g) k.val = free θ v k.val := by
        exact free_update θ v k g
      change exp (c*surplus d (k.val+1) q (U (free θ (Function.update v k g) (k.val+1)) i s q)) = _
      rw [free_succ,eu,Function.update_self]
    simp only [hx]
    rw [W,indicator_of_mem hv.1]
    exact one_step hd hl hrow hδ v hv.2 i s hq hc hc'
  · have hx (g : Fin d → ℝ) : Y (T (v,g)) = 0 :=
      by unfold Y T W;rw [indicator_of_notMem (by rw [held_update];exact hv)]
    simp only [hx,integral_zero]
    exact exp_nonneg _ _ _ _ _ v

lemma initial_mgf (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base θ d)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) (he : eligible d 0 q) (hc : 0 ≤ c) :
    (∫ v, W θ 0 i s q c v ∂pilotLawMeasure d m) ≤ 1 := by
  have hp : 0 < log d := by linarith
  have hD : 0 ≤ D d 0 := by simp [D,haarCenter];positivity
  have h₁ : 0 ≤ portion d (D d 0) q := by unfold portion;positivity
  refine (integral_mono (weight_int _ _ _ _ hc) (integrable_const 1) ?_).trans_eq (by simp)
  intro v
  rw [W,indicator_of_mem (show v ∈ held θ d m 0 from fun _ h => by omega)]
  apply exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos hc
  rw [surplus,sub_nonpos,budget,clock,Finset.range_zero,Finset.sum_empty,add_zero,mul_one]
  apply (hb v i s q ⟨hq.1,base_eligible hd hl hq.1 he⟩).trans
  apply le_trans _ (le_mul_of_one_le_left h₁ (amp_one _))
  unfold portion
  exact add_le_add (by linarith [show 0 ≤ (d:ℝ)*log d^90 by positivity])
    (by gcongr;linarith)

theorem iterate (hd : 0 < d) (hl : 100 ≤ log d) (hb : Base θ d) (hrow : Row θ d)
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
    apply (resample hd hL hrow (⟨l,hm⟩ : Fin m) hδ' i s hq hc
      ((le_mul_of_one_le_right hc (amp_one q)).trans hc')).trans
    apply ih hδ' (by omega) (prev_control ha hq).1 (prev_eligible ha hq he)
      (by unfold mult;positivity)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (prev_control ha hq).2.2 hc).trans hc'

end EllipsoidFitting.CriticalCLT.Level.Free
