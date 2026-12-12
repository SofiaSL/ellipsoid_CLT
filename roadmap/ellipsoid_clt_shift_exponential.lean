import roadmap.ellipsoid_clt_shift_integrable
import roadmap.ellipsoid_clt_shift_recurrence

/-!
# A one-sided exponential estimate for the shifted loss
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}

open private at_energy_meas from roadmap.ellipsoid_clt_shift_integrable

lemma exp_loss {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2 := by
  rcases le_total x 1 with h|h
  · have hv := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg,abs_of_nonneg hx])
    linarith only [(abs_le.mp hv).2]
  · exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by nlinarith)

lemma negative_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : ∀ g, 0 ≤ f g) (hi : Integrable f μ)
    (hj : Integrable (fun g => f g^2) μ) {c B : ℝ} (hc : 0 ≤ c)
    (hb : (∫ g, f g^2 ∂μ) ≤ B) :
    (∫ g, exp (-(c*f g)) ∂μ) ≤ exp (-(c*(∫ g, f g ∂μ)) + c^2*B) := by
  have hm := (integrable_const (μ:=μ) (1:ℝ)).sub' (hi.const_mul c)
  have hn := hj.const_mul (c^2)
  refine (integral_mono_of_nonneg (.of_forall (fun _ => (exp_pos _).le)) (hm.fun_add hn)
    (.of_forall fun g => ?_)).trans ?_
  · simpa only [mul_pow] using exp_loss (mul_nonneg hc (hf g))
  · rw [integral_add hm hn,integral_sub (integrable_const _) (hi.const_mul c),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg c)])
      (Real.add_one_le_exp _)

abbrev Cloud (d m : ℕ) := Fin m → Fin d → ℝ
def held (d m l : ℕ) := {v : Cloud d m | ∀ j < l, |offset j v| ≤ band d}

lemma held_meas (d m l : ℕ) : MeasurableSet (held d m l) := by
  simp only [held,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (offset_measurable j).abs measurable_const

lemma held_update (v : Cloud d m) (k : Fin m) (g : Fin d → ℝ) :
    Function.update v k g ∈ held d m (k.val+1) ↔ v ∈ held d m k.val ∧ |offset k.val v| ≤ band d := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · simpa only [offset_update i v k hi.le] using h i (by omega)
    · simpa only [offset_update k.val v k le_rfl] using h k.val (by omega)
  · rintro ⟨h1,h2⟩ i hi
    rw [offset_update _ _ _ (by omega)]
    rcases lt_or_eq_of_le (show i ≤ k.val by omega) with h|h
    · exact h1 _ h
    · rwa [h]

def surplus (d l : ℕ) (q : ℝ) (u : ℝ) :=
  u - D d l*(1+q^2) - budget d l q

def weightExp (l : ℕ) (i s : Bool) (q c : ℝ) (v : Cloud d m) :=
  (held d m l).indicator (fun x =>
    exp (c*surplus d l q (U (prefixCone x l) i s q))) v

lemma exp_nonneg (l : ℕ) (i s : Bool) (q c : ℝ) (v : Cloud d m) :
    0 ≤ weightExp l i s q c v := indicator_nonneg (fun _ _ => (exp_pos _).le) v

lemma energy_measurable (l : ℕ) (i s : Bool) (q : ℝ) :
    Measurable (fun v : Cloud d m => U (prefixCone v l) i s q) := by
  have he : Measurable (fun p : Cloud d m × Pair d => (prefixCone p.1 l).energy (probe i s q p.2)) :=
    at_energy_meas l measurable_fst ((probe_meas i s q).comp measurable_snd)
  exact (he.stronglyMeasurable.integral_prod_right' (ν:=law d)).measurable

lemma weight_int (l : ℕ) (i s : Bool) (q : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (weightExp l i s q c) (pilotLawMeasure d m) := by
  let B := ∫ p, ‖probe i s q p‖^2 ∂law d
  have hb : ∀ v : Cloud d m, U (prefixCone v l) i s q ≤ B := by
    intro v
    exact integral_mono (energy_int _ _ _ _) (probe_lp i s q 2 (by norm_num)).norm.integrable_sq
      (fun p => SectionCone.energy_le _ _)
  have he : Measurable (fun v : Cloud d m => U (prefixCone v l) i s q) :=
    energy_measurable l i s q
  refine (Integrable.of_bound (f:=fun v : Cloud d m =>
      exp (c*surplus d l q (U (prefixCone v l) i s q))) (by apply Measurable.aestronglyMeasurable;unfold surplus;fun_prop)
      (exp (c*surplus d l q B)) (.of_forall fun v => ?_)).indicator (held_meas _ _ _)
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by unfold surplus;linarith [hb v]) hc

def Row (d : ℕ) : Prop :=
  ∀ {m : ℕ} (l : ℕ) (v : Cloud d m),
    (d:ℝ)*log d^900 ≤ D d l → |offset l v| ≤ band d →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := prefixCone v l
    let r := D d l
    (∀ g, U (K.cut (rowVector g)) i s q ≤ U K i s q - J K i s q g) ∧
    Integrable (fun g => (J K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      mult r q*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60

lemma J_nonneg (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :
    0 ≤ J K i s q g := mul_nonneg (by norm_num) (integral_nonneg fun p =>
      (K.drop_bounds (cutoff_nonneg K) _ _).1)

lemma D_upper (hd : 1 ≤ (d:ℝ)) (l : ℕ) : D d l ≤ (d:ℝ)^2 := by
  rw [D,haarCenter];nlinarith [Nat.cast_nonneg (α:=ℝ) l]

lemma D_lower (hd : 1 ≤ (d:ℝ)) (hl : 1 ≤ log d) (hδ : (d:ℝ)*log d^900 ≤ D d l) :
    1 ≤ D d l := (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hl)).trans hδ


lemma conditional_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f F : Ω → ℝ} (hf : ∀ g, 0 ≤ f g) (hi : Integrable f μ)
    (hj : Integrable (fun g => f g^2) μ) {x c B R : ℝ} (hc : 0 ≤ c)
    (hb : (∫ g, f g^2 ∂μ) ≤ B) (hF : ∀ g, F g ≤ x - f g)
    (hx : x - (∫ g, f g ∂μ) + c*B ≤ R) :
    (∫ g, exp (c*F g) ∂μ) ≤ exp (c*R) := by
  have he : Integrable (fun g => exp (-(c*f g))) μ := by
    apply Integrable.of_bound ((hi.aemeasurable.const_mul c).neg.exp.aestronglyMeasurable) 1
    exact .of_forall fun g => by rw [Real.norm_of_nonneg (exp_pos _).le]
                                 exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (hf g)))
  apply (integral_mono_of_nonneg (μ:=μ) (.of_forall (fun _ => (exp_pos _).le))
    (he.const_mul (exp (c*x))) (.of_forall fun g => ?_)).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (negative_mgf hf hi hj hc hb) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx hc]
  · dsimp only;rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hF g) hc]

lemma one_step (hd : 0 < d) (hl : 1 ≤ log d) (hrow : Row d)
    (hδ : (d:ℝ)*log d^900 ≤ D d l) (v : Cloud d m) (ho : |offset l v| ≤ band d)
    (i s : Bool) (hq : q ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/(d:ℝ)) :
    let K := prefixCone v l
    let r := D d l
    (∫ g, exp (c*surplus d (l+1) q (U (K.cut (rowVector g)) i s q)) ∂standardPointLaw d) ≤
      exp ((c*mult r q)*surplus d l (prev r q) (U K i s (prev r q))) := by
  intro K r
  obtain ⟨hb,hj,hv,hmean⟩ := hrow _ v hδ ho i s q hq
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hi := J_integrable K i s q hd
    (fun x hx => ((mem_prefixCone v l _).mp hx).1.isHermitian)
  rw [mul_assoc c]
  refine conditional_mgf (J_nonneg K i s q) hi hj hc hv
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

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
