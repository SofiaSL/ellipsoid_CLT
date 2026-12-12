import proof.polynomial.vertical.feedback
import proof.polynomial.horizontal_profiles
import graph.vertical.physical.pair_fiber_identity
import proof.polynomial.vertical.created.witness
import proof.polynomial.vertical.recurrent.used
import graph.vertical.physical.feature_moments
import graph.offdiag.graph_terminal_decay

/-!
# Measurement

This module collects the following parts, each in its own section:

- `column_window`: Invertibility on every sample with one physical column erased
- `measurement`: Measuring the signed field with a row omitted from its source
-/

/-! ## `column_window` -/

section

/-! # Invertibility on every sample with one physical column erased -/
open Filter Topology MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator NNReal
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PhysicalColumnLeverage
  CompressedLiftGram MPInverse

private noncomputable def columnScale (n : ℕ) := Real.sqrt (((n:ℝ)+1)/(n:ℝ))
private noncomputable def normalizedDeletion {n m : ℕ} (i : Fin (n+1)) (v : Fin m → Fin (n+1) → ℝ) :=
  fun r (j : Fin n) => columnScale n*v r (i.succAbove j)

private theorem normalizedDeletion_preserving {n m : ℕ} (hn : 0< n) (i : Fin (n+1)) :
    MeasurePreserving (normalizedDeletion (m:=m) i) (gaussianSample (n+1) m) (gaussianSample n m) := by
  let μ := gaussianReal 0 ((n+1:ℕ):ℝ≥0)⁻¹
  let ν := gaussianReal 0 (n:ℝ≥0)⁻¹
  have hx : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hscale : MeasurePreserving (fun x : ℝ => columnScale n*x) μ ν := by
    refine ⟨by fun_prop,?_⟩
    rw [show μ = gaussianReal 0 ((n+1:ℕ):ℝ≥0)⁻¹ from rfl,gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_inv,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,
      columnScale,Real.sq_sqrt (by positivity : 0≤((n:ℝ)+1)/n)]
    field_simp
    simp
  have hdel : MeasurePreserving (fun x : Fin (n+1) → ℝ => fun j => x (i.succAbove j))
      (Measure.pi fun _ => μ) (Measure.pi fun _ : Fin n => μ) :=
    (measurePreserving_snd (μ:=μ) (ν:=Measure.pi fun _ : Fin n => μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i)
  exact measurePreserving_pi (fun _ : Fin m => gaussianPoint (n+1)) (fun _ : Fin m => gaussianPoint n) (fun _ : Fin m =>
    (measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => hscale)).comp hdel)

private theorem erased_gram_eq {n m : ℕ} (hn : 0< n) (i : Fin (n+1)) (v : Fin m → Fin (n+1) → ℝ) :
    offdiagGram (erasePhysicalPair v i i) = (columnScale n)^(-4:ℤ) • offdiagGram (normalizedDeletion i v) := by
  have hx : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0< columnScale n := Real.sqrt_pos.mpr (by positivity)
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul,offdiagGram_apply,normalizedDeletion]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [erasePhysicalPair,or_self,ite_true,zero_mul,ite_self,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [i.succAbove_ne,ite_false,ite_true,mul_zero,zero_mul,ite_self,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : j=k
  · subst k; simp
  · have hne : i.succAbove j≠i.succAbove k := fun he => hj (i.succAbove_right_injective he)
    simp only [hne,hj,ite_false]
    rw [_root_.zpow_neg,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,zpow_natCast]
    field_simp

private theorem erased_good_of_window {n m : ℕ} (hn : 3≤ n) (i : Fin (n+1)) (v : Fin m → Fin (n+1) → ℝ)
    {γ : ℝ} (hg : 1/4≤γ) (hu : γ≤3/4) (h : feedbackWindow γ (normalizedDeletion i v)) :
    let G := offdiagGram (erasePhysicalPair v i i)
    IsUnit G.det ∧ ‖G⁻¹‖≤200 ∧ ‖G‖≤8 := by
  have hn0 : 0< n := by omega
  have hnR : (3:ℝ)≤ n := by exact_mod_cast hn
  have hx : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
  let s := columnScale n
  have hs : 0< s := Real.sqrt_pos.mpr (by positivity)
  have H := isUnit_det_of_mp_window hg hu h
  have hi := norm_inverse_le_of_mp_window hg hu h
  let b := s^(-4:ℤ)
  have hb : 0< b := zpow_pos hs _
  let _ : Invertible b := invertibleOfNonzero hb.ne'
  rw [erased_gram_eq hn0]
  let G := offdiagGram (normalizedDeletion i v)
  change IsUnit (b • G).det ∧ ‖(b • G)⁻¹‖≤200 ∧ ‖b • G‖≤8
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.det_smul]; exact (hb.ne'.isUnit.pow _).mul H
  · rw [Matrix.inv_smul _ b H,invOf_eq_inv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
    have hs2 : s^2=((n:ℝ)+1)/n := Real.sq_sqrt (by positivity)
    have hr : ((n:ℝ)+1)/n≤4/3 := by rw [div_le_iff₀ hx];linarith
    have hb2 : b⁻¹≤2 := by
      change (s^(-4:ℤ))⁻¹≤2
      rw [_root_.zpow_neg,inv_inv,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,zpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,hs2]
      exact (pow_le_pow_left₀ (by positivity) hr 2).trans (by norm_num)
    exact (mul_le_mul hb2 hi (norm_nonneg _) (by norm_num)).trans (by norm_num)

  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    have h₁ : 1 ≤ s := (Real.one_le_sqrt).mpr ((le_div_iff₀ hx).mpr (by linarith))
    have hb₁ : b≤1 := by
      change s^(-4:ℤ)≤1
      rw [_root_.zpow_neg,show (4:ℤ)=((4:ℕ):ℤ) from rfl,zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
    exact (mul_le_mul hb₁ (norm_offdiagGram_le_four_of_window _ hg hu h) (norm_nonneg _) zero_le_one).trans (by norm_num)

def DeletedColumnWindow (m : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,
    let G := offdiagGram (erasePhysicalPair v i i)
    IsUnit G.det ∧ ‖G⁻¹‖≤200 ∧ ‖G‖≤8)

theorem deleted_column_window {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hu : ∀ᶠ d in atTop,aspect d (m d)≤2/3) : DeletedColumnWindow m := by
  have hrate : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate)
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_offdiagGram_window_failure_le
  filter_upwards [ha.aspect_range,hu,eventually_ge_atTop (max N 100+1)] with d hg hu hd
  cases d with
  | zero => omega
  | succ n =>
    have hn : 100≤ n := by omega
    have hnR : (100:ℝ)≤ n := by exact_mod_cast hn
    have hx : 0<(n:ℝ) := by linarith
    have hx' : 0<(n:ℝ)+1 := by linarith
    let M := m (n+1)
    let γ := aspect n M
    have hlo := hg.1
    change 1/4≤2*(M:ℝ)/((n+1:ℕ):ℝ)^2 at hlo
    change 2*(M:ℝ)/((n+1:ℕ):ℝ)^2≤2/3 at hu
    push_cast at hlo hu
    have hlo' : 1/4≤γ := by
      apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      have h := (le_div_iff₀ (sq_pos_of_pos hx')).mp hlo
      nlinarith only [h,hx.le]
    have hu' : γ≤3/4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hx)).mpr
      have h := (div_le_iff₀ (sq_pos_of_pos hx')).mp hu
      nlinarith only [h,mul_nonneg (show 0≤(n:ℝ)-100 by linarith) (show 0≤(n:ℝ)+82 by linarith)]
    let Z := {v : Fin M → Fin n → ℝ | ¬feedbackWindow γ v}
    have hw : gaussianSample n M Z≤ ENNReal.ofReal (1/(4*(n:ℝ)^2)) :=
      hN n (by omega) M γ (by dsimp only [γ,aspect];ring) hlo' hu'
    let S := fun i : Fin (n+1) => normalizedDeletion (m:=M) i ⁻¹' Z
    have hs i : gaussianSample (n+1) M (S i)≤ ENNReal.ofReal (1/(4*(n:ℝ)^2)) :=
      ((normalizedDeletion_preserving (m:=M) (by omega) i).measure_preimage_le Z).trans hw
    apply (measure_mono (t:=⋃i,S i) ?_).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun i _ => hs i)).trans ?_))
    · intro v hv
      by_contra hnB
      apply hv
      intro i
      exact erased_good_of_window (by omega) i v hlo' hu' (by
        by_contra h
        exact hnB (Set.mem_iUnion.mpr ⟨i,h⟩))
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      field_simp
      nlinarith only [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤3*(n:ℝ)+1 by linarith)]

theorem deleted_column_at_calibrated_samples :
    DeletedColumnWindow polynomialWitness.sampleMinus ∧ DeletedColumnWindow polynomialWitness.samplePlus := by
  have hlim := polynomialWitness.slack_tendsto.const_mul polynomialWitness.width
  rw [mul_zero] at hlim
  refine ⟨deleted_column_window polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_scalar_parameters.mono fun _ h => h.2.1.trans (by norm_num)),?_⟩
  apply deleted_column_window polynomialWitness.endpointDualAdmissible
  filter_upwards [polynomialWitness.parameters,hlim.eventually_le_const (by norm_num : (0:ℝ)<1/3),
    eventually_ge_atTop (1:ℕ)] with d hp hsl hd
  have h := hp.2.2.2.2.1
  change (polynomialWitness.samplePlus d:ℝ) ≤ (1+polynomialWitness.width*(inverseDegreeCube polynomialDegree d))*(d:ℝ)^2/4 at h
  have hh := mul_le_mul_of_nonneg_right hsl (sq_nonneg (d:ℝ))
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  apply (div_le_iff₀ (sq_pos_of_pos hd')).mpr
  nlinarith only [h,hh]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `measurement` -/

section

/-! # Measuring the signed field with a row omitted from its source -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion VerticalTailVariance OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate PhysicalReceiverMoments RemainingScaffold.GaussianRidgeMoments CompressedLiftGram

/-- A row measured against a matrix built from other observations. The factor
d⁻² in the fourth moment pays for testing all m ≍ d² rows. -/
theorem selected_measurement_fourth {d m n : ℕ} (hd : 0< d) (e : Fin n ↪ Fin m) (r : Fin m)
    (hr : r∉Set.range e) (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y)
    (hs : ∀v,(Y v).IsSymm) (ht : ∀v,(Y v).trace=0)
    (hI : Integrable (fun t => ‖Y t‖^4) (gaussianSample d n)) :
    let Z := fun v : Fin m → Fin d → ℝ => (v r ⬝ᵥ (Y (fun i => v (e i)) *ᵥ v r))^4
    Integrable Z (gaussianSample d m) ∧
      (∫v,Z v ∂gaussianSample d m) ≤ (4096/(d:ℝ)^2)*∫t,‖Y t‖^4 ∂gaussianSample d n := by
  intro Z
  let μ := gaussianPoint d
  let ν := gaussianSample d n
  let f := fun z : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => (z.1 ⬝ᵥ (Y z.2 *ᵥ z.1))^4
  let c := 4096/(d:ℝ)^2
  have hf : Measurable f := by
    dsimp only [f,dotProduct,Matrix.mulVec]
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro i _
    apply Measurable.fun_mul ((measurable_pi_apply i).comp measurable_fst)
    apply Finset.measurable_sum
    intro j _
    exact ((hY.eval_matrix (i:=i) (j:=j)).comp measurable_snd).fun_mul ((measurable_pi_apply j).comp measurable_fst)
  have hfn (z) : 0≤ f z := by dsimp only [f]; positivity
  have hzi (t) : Integrable (fun z => f (z,t)) μ := integrable_gaussianPoint_quadratic_pow (Y t) _
  have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hzb (t) : (∫z,f (z,t) ∂μ) ≤ c*‖Y t‖^4 := by
    apply (integral_gaussianPoint_traceZero_quadratic_fourth_le (Y t) (hs t) (ht t)).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobInner_self_nonneg _) (frobInner_self_le_dim_mul_opNorm_sq _) 2)
      (by positivity : 0≤4096/(d:ℝ)^4)).trans_eq
    dsimp only [c]
    field_simp
  have hMi : Integrable (fun t => ∫z,f (z,t) ∂μ) ν :=
    (hI.const_mul c).mono' hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg (fun z => hfn (z,t)))]; exact hzb t)
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    simpa only [Real.norm_of_nonneg (hfn _)] using And.intro (Eventually.of_forall hzi) hMi
  have hmp := select_pair_preserving (d:=d) e r hr
  refine ⟨by simpa only [Function.comp_def] using hmp.integrable_comp_of_integrable hi,?_⟩
  change (∫v,f (v r,fun i => v (e i)) ∂gaussianSample d m) ≤ _
  have he := integral_map (μ:=gaussianSample d m) hmp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at he
  rw [←he]
  change (∫z,f z ∂μ.prod ν) ≤ _
  rw [integral_prod_symm _ hi]
  exact (integral_mono hMi (hI.const_mul c) hzb).trans_eq (integral_const_mul _ _)

/-- The retained coefficients and the depth are shared across all row deletions. -/
theorem deleted_signed_measurement_failure {d m n D S L N : ℕ} (hd : 1≤ d)
    (e : Fin m → Fin n ↪ Fin m) (he : ∀r,r∉Set.range (e r))
    {γ B ρ : ℝ} (hg : 0≤γ) (hu : γ≤1) (hcal : (n:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hv : orderedMass γ f≤1) (b : ℕ → ℝ) (hB : 0≤ B) (hb : ∀j,|b j|≤ B)
    (hN : 2*(D*S+L)+1≤ N) (hn : d^2≤8*n) (hn' : n≤ d^2) (hm : m≤ d^2)
    (hNn : 2*N≤ n) (hNd : 2*N≤ d) (hvol : (N:ℝ)≤(d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000≤(d:ℝ)^(1/420:ℝ)) (hρ : 0<ρ) :
    let H := properHorizontalPolynomial b D f
    gaussianSample d m {v | ∃r,ρ < |v r ⬝ᵥ (signedCreatedField H (fun i => v (e r i)) L *ᵥ v r)|} ≤
      ENNReal.ofReal (4096*((L+1:ℝ)^4*(((D+1:ℝ)*B)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ)))))/ρ^4) := by
  intro H
  let Y := fun v : Fin n → Fin d → ℝ => signedCreatedField H v L
  let Z := fun r (v : Fin m → Fin d → ℝ) => v r ⬝ᵥ (Y (fun i => v (e r i)) *ᵥ v r)
  let μ := gaussianSample d m
  let M := (L+1:ℝ)^4*(((D+1:ℝ)*B)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ))))
  have hM : 0≤ M := by dsimp only [M]; positivity
  have hP (i j) : IsPolyFn (fun v => Y v i j) :=
    ⟨_,fun _ => rfl⟩
  have hY : Measurable Y := Measurable.of_eval fun i => Measurable.of_eval fun j => (hP i j).continuous.measurable
  have hI := integrable_polynomial_matrix_norm_pow Y hP 4
  have hE := signedCreated_fourth hd hg hu hcal f hf hs hv b hB hb hN hn hn' hNn hNd hvol hlarge
  have htail (r : Fin m) : μ {v | ρ < |Z r v|} ≤ ENNReal.ofReal ((4096/(d:ℝ)^2)*M/ρ^4) := by
    have h := selected_measurement_fourth hd (e r) r (he r) Y hY (fun v => signedCreated_symm H v L)
      (fun v => by
        simp only [Y,signedCreatedField,←RemainingScaffold.VerticalLong.SingleHitDefect.sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,
          Matrix.trace,Matrix.diag,Matrix.sum_apply,Matrix.smul_apply,
          RemainingScaffold.VerticalLong.SingleHitDefect.principalCreatedSource_diag,Finset.sum_const_zero,smul_zero]) hI
    have hp := (h.1.div_const (ρ^4)).measure_le_integral
      (.of_forall fun v => div_nonneg (by change 0≤(Z r v)^4; positivity) (pow_pos hρ _).le)
      (s:={v | ρ < |Z r v|}) (fun v (hv : ρ < |Z r v|) => (one_le_div (pow_pos hρ _)).mpr (by
        simpa only [show (4:ℕ)=2*2 by decide,pow_abs_two_mul,Z] using pow_le_pow_left₀ hρ.le hv.le 4))
    apply hp.trans
    rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h.2.trans
      (mul_le_mul_of_nonneg_left hE (by positivity))) (pow_pos hρ _).le)
  apply ((measure_mono (show {v | ∃r,ρ < |Z r v|} ⊆ ⋃r,{v | ρ < |Z r v|} from
    fun v ⟨r,h⟩ => Set.mem_iUnion.mpr ⟨r,h⟩)).trans (measure_iUnion_le _)).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun r _ => htail r)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  calc
    _ ≤ (d:ℝ)^2*((4096/(d:ℝ)^2)*M/ρ^4) := mul_le_mul_of_nonneg_right hm' (by positivity)
    _ = _ := by dsimp only [M]; field_simp

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- All measured coordinates use the same retained coefficients. Each tested
row is omitted from the data evaluating its signed field. -/
theorem deleted_signed_measurement_probability {m n : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hn : ∀ᶠ d in atTop,d^2≤8*n d)
    (e : ∀d, Fin (m d) → Fin (n d) ↪ Fin (m d)) (he : ∀d r,r∉Set.range (e d r)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃r,finiteForcingRadius d <
      |v r ⬝ᵥ (signedCreatedField (horizontalSource c d) (fun i => v (e d r i)) (T d) *ᵥ v r)|})
      atTop (𝓝 0) := by
  let C : ℝ := 4096*2^4*75^4*2^4*5^4*2
  have hlim := (polynomialDegree.pow_div_dimension 24 (t:=1/3) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have heC := hlim.const_mul C
  rw [mul_zero] at heC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal heC) (.of_forall fun _ => zero_le)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/420)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,hv,hn,horizontalProfile_sample_dimensions,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop ((2:ℝ)^10000),eventually_ge_atTop (8:ℕ),
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg h1 hvar hn hdim hvol hlarge hd hT hk
  let k : ℝ := K d
  let D := 12*K d+2
  let L := T d
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hdim.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp hg.2
  have hl := (le_div_iff₀ (sq_pos_of_pos hdpos)).mp hg.1
  have hm0 : 0 < m d := by
    have ht : (0:ℝ) < (m d:ℝ) := by linarith only [hl,sq_pos_of_pos hdpos]
    exact_mod_cast ht
  let r0 : Fin (m d) := ⟨0,hm0⟩
  have hnm : n d ≤ m d := by simpa using Fintype.card_le_of_embedding (e d r0)
  have hm : m d ≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hNn : 2*horizontalProfileVolume d ≤ n d := by
    have hh := Nat.mul_le_mul_right d hd
    rw [←pow_two] at hh
    have := hdim.2.2.1
    omega
  have hk' : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hD : (D:ℝ)+1≤15*k := by dsimp only [D,k]; push_cast; linarith only [hk']
  have hL : (L:ℝ)+1≤2*k := by
    have h : (L:ℝ)≤ k := by dsimp only [L,k]; exact_mod_cast hT.2.2
    linarith only [h,hk']
  have hρ : 0< finiteForcingRadius d := by change 0<1/k^4; positivity
  have hcal : (n d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 := by
    have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr hnm : (n d:ℝ) ≤ (m d:ℝ)) (sq_nonneg (d:ℝ))
    dsimp only [aspect]
    exact h.trans_eq (by ring)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  apply (deleted_signed_measurement_failure hdim.1 (e d) (he d) (γ:=aspect d (m d)) (by unfold aspect;positivity)
    (hg.2.trans (by norm_num)) hcal _ (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _)
    hvar (activationCoefficients (K d)) (by norm_num : (0:ℝ)≤5) (activationCoefficients_abs_le _)
    (created_witness_volume hT.2.2) hn (hnm.trans hm) hm hNn hdim.2.2.1 hvol hlarge hρ).trans
  apply ENNReal.ofReal_le_ofReal
  change 4096*((L+1:ℝ)^4*(((D+1:ℝ)*5)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ)))))/(1/k^4)^4 ≤ _
  calc
    _ ≤ 4096*((2*k)^4*((15*k*5)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ)))))/(1/k^4)^4 := by gcongr
    _ = C*(k^24/(d:ℝ)^(1/3:ℝ)) := by
      dsimp only [C]
      rw [Real.rpow_neg hdpos.le]
      field_simp
      norm_num

/-- Canonical inclusion of the observations other than a specified row. -/
def otherRows : (m : ℕ) → Fin m → (Fin (m-1) ↪ Fin m)
  | 0,r => Fin.elim0 r
  | _+1,r => r.succAboveEmb

theorem otherRows_omits (m : ℕ) (r : Fin m) : r∉Set.range (otherRows m r) := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ n =>
    rintro ⟨i,hi⟩
    exact r.succAbove_ne i hi

def DeletedMeasurementEstimate (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ∃r,finiteForcingRadius d <
    |v r ⬝ᵥ (signedCreatedField (horizontalSource c d) (fun i => v (otherRows (m d) r i)) (T d) *ᵥ v r)|})
    atTop (𝓝 0)

theorem deleted_measurement_at_calibrated_samples :
    DeletedMeasurementEstimate polynomialWitness.sampleMinus polynomialWitness.primalCoefficients ∧
    DeletedMeasurementEstimate polynomialWitness.samplePlus polynomialWitness.dualCoefficients := by
  have hlim := polynomialWitness.slack_tendsto.const_mul polynomialWitness.width
  simp only [mul_zero] at hlim
  have hb : ∀ᶠ d in atTop,d^2≤8*(polynomialWitness.sampleMinus d-1) ∧ d^2≤8*(polynomialWitness.samplePlus d-1) := by
    filter_upwards [polynomialWitness.parameters,hlim.eventually_le_const (by norm_num : (0:ℝ)<1/4),
      eventually_ge_atTop (8:ℕ)] with d hp hw hd
    have h1 := hp.2.2.1
    change (1-polynomialWitness.width*(inverseDegreeCube K d))*(d:ℝ)^2/4 ≤ (polynomialWitness.sampleMinus d:ℝ) at h1
    have hd0 : 0<(d:ℝ) := by exact_mod_cast (by omega : 0< d)
    have h2 := hp.2.2.2.2.2.1.1
    change (1/2:ℝ)<2*(polynomialWitness.samplePlus d:ℝ)/(d:ℝ)^2 at h2
    have hplus := (lt_div_iff₀ (sq_pos_of_pos hd0)).mp h2
    have hminus := mul_le_mul_of_nonneg_right hw (sq_nonneg (d:ℝ))
    have hdR : (8:ℝ)≤ d := by exact_mod_cast hd
    have hd2 : (16:ℝ)≤(d:ℝ)^2 := by nlinarith only [hdR,sq_nonneg ((d:ℝ)-4)]
    have hm : d^2+8 ≤ 8*polynomialWitness.sampleMinus d := by
      exact_mod_cast (show (d:ℝ)^2+8 ≤ 8*(polynomialWitness.sampleMinus d:ℝ) by nlinarith only [h1,hminus,hd2])
    have hp' : d^2+8 ≤ 8*polynomialWitness.samplePlus d := by
      exact_mod_cast (show (d:ℝ)^2+8 ≤ 8*(polynomialWitness.samplePlus d:ℝ) by linarith only [hplus,hd2])
    omega
  exact ⟨deleted_signed_measurement_probability _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) (hb.mono fun _ h => h.1) _ (fun d => otherRows_omits _),
    deleted_signed_measurement_probability _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) (hb.mono fun _ h => h.2) _ (fun d => otherRows_omits _)⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end
