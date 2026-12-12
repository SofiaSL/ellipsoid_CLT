import proof.polynomial.vertical.feedback
import proof.seed.identity_lift
import proof.polynomial.vertical.diagonal_response
import graph.polynomial.vertical.created_fourth
import graph.horizontal.mp_whole_terminal_bound
import graph.vertical.initial.trace.moment
import graph.polynomial.horizontal.profile_asymptotics
import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.family_events

/-!
# Initial hilbert

This module collects the following parts, each in its own section:

- `identity_fifth`: The projected identity at the one-fifth dimension scale
- `initial_probability`: The signed initial collision of the full retained horizontal source
- `initial_hilbert`: Frobenius energy of the signed initial collision from the four-copy trace
-/

/-! ## `identity_fifth` -/

section

/-! # The projected identity at the one-fifth dimension scale -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold
  CompressedLiftGram GramRankOne ProjectedIdentityRotation

noncomputable def identityFifthRate (d : ℕ) : ℝ := (d:ℝ)^(-(1/5):ℝ)

private theorem fifth_projection_of_gates {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hu : γ≤3/4) (hs : (d:ℝ)^2/8≤ m) (hm : m≤ d^2)
    (hT : QFBound (traceFreeGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hη : ∀r,|v r ⬝ᵥ v r-1|≤1/2) {lam : ℝ} (hl : 0< lam) (hl1 : lam≤1)
    (hc : QFBound (cappedRidgeResidual v lam) lam) : QFBound (projPerp v (1:Mat d)) (222072*lam) := by
  obtain ⟨hfb,ht⟩ := ridgeResidual_projPerp_one_bounds hd v hγ hu hs (by exact_mod_cast hm) hT hη hl hl1
  let κ := (8192+ridgeTrace v lam)/8192
  have hk0 : 0≤κ := by dsimp only [κ];have h := ridgeTrace_nonneg v hl;positivity
  have hk : κ≤122072 := by dsimp only [κ];linarith only [ht]
  have heq : ridgeResidual v lam=κ • cappedRidgeResidual v lam := by
    have hp : (8192+ridgeTrace v lam)≠0 := (by have h := ridgeTrace_nonneg v hl;linarith : (0:ℝ)<8192+ridgeTrace v lam).ne'
    rw [cappedRidgeResidual,smul_smul,show κ*(8192/(8192+ridgeTrace v lam))=1 by dsimp only [κ];field_simp,one_smul]
  have hY : (projPerp v (1:Mat d)).IsSymm := by
    rw [projPerp_apply,projS_apply];exact Matrix.isSymm_one.sub (EllipsoidFitting.liftMap_isSymm v _)
  have hE := QFBound_of_frobInner_self_le ((ridgeResidual_isSymm v lam).sub hY) (by positivity : 0≤10^5*lam) hfb
  have hR : QFBound (ridgeResidual v lam) (κ*lam) := by rw [heq];simpa only [abs_of_nonneg hk0] using hc.smul κ
  apply ((show QFBound (projPerp v (1:Mat d)) (κ*lam+10^5*lam) by simpa only [sub_sub_cancel] using hR.sub hE)).mono
  linarith only [mul_le_mul_of_nonneg_right hk hl.le]

/-- For a ridge shift `d^(-a)`, the sixteenth-moment failure bound is of order
`d^(32a-7)`. The same shift controls both projected identities. -/
theorem identity_projection_probability {a : ℝ} (ha₀ : 0 < a) (ha₁ : 32*a < 7)
    {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (projPerp v (1:Mat d)) (222072*(d:ℝ)^(-a)) ∧
      QFBound (traceFreeIdentity v) (444144*(d:ℝ)^(-a))) := by
  let rate (d : ℕ) := (d:ℝ)^(-a)
  let X := fun d (v : Fin (m d) → Fin d → ℝ) => QFBound (cappedRidgeResidual v (rate d)) (rate d)
  let G := fun d (v : Fin (m d) → Fin d → ℝ) => let γ := aspect d (m d)
    QFBound (traceFreeGram v-(1+γ) • (1:Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ))
  let E := fun d (v : Fin (m d) → Fin d → ℝ) => ∀r, |v r ⬝ᵥ v r-1|≤1/2
  have hX : GaussianSampleGood X := by
    obtain ⟨C,hC,h16⟩ := integral_cappedRidgeResidual_sixteenth_le
    have hlim := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha₁)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    simp only [Function.comp_def,mul_zero] at hlim
    apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hdim hd
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
    let l := rate d
    have hl : 0< l := Real.rpow_pos_of_pos hd0 _
    have hl1 : l≤1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (neg_nonpos.mpr ha₀.le)
    apply (cappedRidgeResidual_failure_le_trace_sixteen (d:=d) (m:=m d) hl hl).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (h16 d (m d) hd hdim.2.1 l hl hl1) (by positivity : 0≤ l^16)).trans_eq
    have hpow : l^16*(d:ℝ)^7*l^16=(d:ℝ)^(7-32*a) := by
      dsimp only [l,rate]
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast (d:ℝ) 7,←Real.rpow_add hd0,←Real.rpow_add hd0]
      congr 1; push_cast; ring
    rw [div_div,hpow,Real.rpow_neg hd0.le,div_eq_mul_inv]
  have hG : GaussianSampleGood G := by
    apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range,eventually_traceFreeGram_window_failure_le] with d hγ h
    exact h _ _ (by unfold aspect;ring) hγ.1 hγ.2
  have hE : GaussianSampleGood E := by
    have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    apply feedback_good_of_rate (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    have hf := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15/32)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (by norm_num : (0:ℝ)<1/2)
    filter_upwards [feedback_dimensions ha,eventually_rowNorm_gate_failure_le,hf] with d hdim hgate hh
    have hsub : {v | ¬E d v} ⊆ {v | ∃r, (d:ℝ)^(-15/32:ℝ) < |v r ⬝ᵥ v r-1|} := by
      intro v hv
      change ∃r, (d:ℝ)^(-15/32:ℝ) < |v r ⬝ᵥ v r-1|
      by_contra! hn
      exact hv fun r => (hn r).trans (by simpa only [Function.comp_def,neg_div] using hh)
    apply (measure_mono hsub).trans ((hgate (m d) hdim.2.1).trans ?_)
    exact mul_le_of_le_one_left zero_le (by norm_num)
  apply (hX.and (hG.and hE)).mono
  filter_upwards [feedback_dimensions ha,ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hdim hg hd v h
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hY := fifth_projection_of_gates hd v hg.1 hg.2 hdim.1 hdim.2.1 h.2.1 h.2.2
    (Real.rpow_pos_of_pos hd0 _) (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤ d from hd)) (neg_nonpos.mpr ha₀.le)) h.1
  refine ⟨hY,(verticalTraceFreePart_qf hd hY).mono ?_⟩
  linarith

/-- Both the original and centered projected identity satisfy this rate without
conditioning on an independent source or requiring an off-diagonal inverse. -/
theorem identity_fifth_probability {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (projPerp v (1:Mat d)) (222072*identityFifthRate d) ∧
      QFBound (traceFreeIdentity v) (444144*identityFifthRate d)) :=
  identity_projection_probability (a:=1/5) (by norm_num) (by norm_num) ha

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `initial_probability` -/

section

/-! # The signed initial collision of the full retained horizontal source -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  InitialWrapHermite RemainingScaffold.RadialCoefficientTransfer

local notation "K" => polynomialDegree

/-- Fourth-moment triangle bound for a finite signed matrix sum. No
independence between summands is needed. -/
theorem integral_weighted_matrix_fourth_le {d m : ℕ} {ι : Type*} (s : Finset ι)
    (b : ι → ℝ) (C : ι → (Fin m → Fin d → ℝ) → Mat d) {U A : ℝ} (hA : 0≤ A)
    (hL : (∑j∈s,|b j|)≤ U) (hI : ∀j∈s,Integrable (fun v => ‖C j v‖^4) (gaussianSample d m))
    (hh : ∀j∈s,(∫v, ‖C j v‖^4 ∂gaussianSample d m)≤ A) :
    (∫v, ‖∑j∈s,b j • C j v‖^4 ∂gaussianSample d m)≤ U^4*A := by
  let μ := gaussianSample d m
  let L := ∑ j∈s, |b j|
  have hL0 : 0≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_finsetSum s (fun j hj => (hI j hj).const_mul |b j|)).const_mul (L^3))
    (Filter.Eventually.of_forall (fun v => ?_))).trans
  · rw [integral_const_mul,integral_finsetSum _ (fun j hj => (hI j hj).const_mul _)]
    simp_rw [integral_const_mul]
    have hr : (∑ j∈s,|b j| * ∫v, ‖C j v‖^4 ∂μ) ≤ L*A := by
      rw [show L*A=∑j∈s,|b j| *A from Finset.sum_mul ..]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hh j hj) (abs_nonneg _)
    calc
      _ ≤ L^3*(L*A) := mul_le_mul_of_nonneg_left hr (pow_nonneg hL0 _)
      _ = L^4*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hL 4) hA
  · exact norm_weighted_sum_pow_le s b (fun j => C j v) 4 (by decide)

section

variable (Z : {d m : ℕ} → FramedCombination → (Fin m → Fin d → ℝ) → Mat d)
  (hlinear : ∀ {d m : ℕ} (v : Fin m → Fin d → ℝ), ∃ F : FramedCombination →ₗ[ℝ] Mat d, ∀ H, Z H v = F H)
  (hpoly : ∀ {d m : ℕ} (H : FramedCombination) (i j : Fin d), IsPolyFn (fun v : Fin m → Fin d → ℝ => Z H v i j))
  (hsym : ∀ {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ), (Z H v).IsSymm)
include hlinear hpoly

/-- Sum the finite-chain fourth moments of a linear horizontal observable against the actual activation coefficients. -/
theorem horizontal_field_fourth_of_chain {d m D : ℕ} (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ)
    {B A : ℝ} (hB : 0≤ B) (hA : 0≤ A) (hb : ∀ j,|b j|≤ B)
    (hh : ∀ j, 2≤ j → j≤ D →
      (∫v : Fin m → Fin d → ℝ, ‖Z (properHorizontalChain f j) v‖^4 ∂gaussianSample d m) ≤ A) :
    (∫v : Fin m → Fin d → ℝ, ‖Z (properHorizontalPolynomial b D f) v‖^4 ∂gaussianSample d m)
      ≤ ((D+1:ℝ)*B)^4*A := by
  let μ := gaussianSample d m
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2≤ j.val)
  let C := fun (j : Fin (D+1)) (v : Fin m → Fin d → ℝ) => Z (properHorizontalChain f j.val) v
  let L := ∑ j∈s, |b j.val|
  have hlin (v : Fin m → Fin d → ℝ) : Z (properHorizontalPolynomial b D f) v =
      ∑j∈s,b j.val • C j v := by
    obtain ⟨F,hF⟩ := hlinear v
    dsimp only [C]
    simp_rw [hF]
    change F (∑ j∈s,b j.val • properHorizontalChain f j.val) = ∑ j∈s,b j.val • F (properHorizontalChain f j.val)
    simp only [map_sum,map_smul]
  have hI (j : Fin (D+1)) : Integrable (fun v => ‖C j v‖^4) μ :=
    integrable_polynomial_matrix_norm_pow _ (hpoly _) _
  have hL : L≤(D+1:ℝ)*B := by
    calc
      _ ≤ ∑j∈s,B := Finset.sum_le_sum (fun j _ => hb j.val)
      _ ≤ ∑ _j : Fin (D+1),B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hB)
      _ = _ := by simp
  simp_rw [hlin]
  exact integral_weighted_matrix_fourth_le s _ C hA hL (fun j _ => hI j)
    (fun j hj => hh j.val (Finset.mem_filter.mp hj).2 (by have := j.isLt; omega))

include hsym

theorem horizontal_field_probability_of_chain (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (h : ∀ᶠ d : ℕ in atTop, ∀j, 2≤ j → j≤12*K d+2 →
      (∫v : Fin (m d) → Fin d → ℝ, ‖Z (properHorizontalChain
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j) v‖^4 ∂gaussianSample d (m d))
        ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3:ℝ))) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (Z (horizontalSource c d) v)
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C : ℝ := 75^4*5^4*2
  have hlim := (polynomialDegree.pow_div_dimension 20 (t:=1/3) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul C)
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => zero_le)
  filter_upwards [h,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d h hk hd
  let k : ℝ := K d
  let H := horizontalSource c d
  let X := fun v : Fin (m d) → Fin d → ℝ => Z H v
  let r := finiteForcingRadius d
  let μ := gaussianSample d (m d)
  have hk' : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hr : 0< r := by change 0<1/k^4;positivity
  have hI := integrable_polynomial_matrix_norm_pow X (hpoly H) 4
  have hM : ∫v,‖X v‖^4 ∂μ ≤ (((12*K d+2:ℕ):ℝ)+1)^4*5^4*(5^4*2*(d:ℝ)^(-(1/3:ℝ))) := by
    apply (horizontal_field_fourth_of_chain Z hlinear hpoly _ _ (by norm_num : (0:ℝ)≤5) (by positivity)
      (activationCoefficients_abs_le _) h).trans_eq
    ring
  have hD : ((12*K d+2:ℕ):ℝ)+1≤15*k := by push_cast;change 12*k+2+1≤_;linarith only [hk']
  have hbad := (hI.div_const (r^4)).measure_le_integral
    (Filter.Eventually.of_forall fun v => div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_pos hr 4).le)
    (s:={v | ¬QFBound (X v) r}) (fun v hv => by
      have hh : r<‖X v‖ := lt_of_not_ge (fun hn => hv (qfBound_of_symmetric_operatorNorm (hsym H v) hn))
      exact (le_div_iff₀ (pow_pos hr 4)).mpr (by simpa only [one_mul] using pow_le_pow_left₀ hr.le hh.le 4))
  apply hbad.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hM (pow_pos hr 4).le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 4) (by positivity)) (by positivity)) (pow_pos hr 4).le).trans_eq
  change (15*k)^4*5^4*(5^4*2*(d:ℝ)^(-(1/3:ℝ)))/(1/k^4)^4 = C*(k^20/(d:ℝ)^(1/3:ℝ))
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  dsimp only [C]
  field_simp
  ring

variable (hfourth : ∀ {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ},
    1 ≤ d → 0 ≤ γ → (m:ℝ)/(d:ℝ)^2 ≤ γ/2 → (∀t∈f.support,Cactus.Proper t) →
    (∀t∈f.support,t.cost ≤ S) → VerticalTailVariance.orderedMass γ f ≤ 1 →
    2 ≤ j → 2*(j*S)+1 ≤ N → d^2 ≤ 8*m → m ≤ d^2 → 2*N ≤ m → 2*N ≤ d →
    (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ) → (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ) →
    (∫ v : Fin m → Fin d → ℝ, ‖Z (properHorizontalChain f j) v‖^4 ∂gaussianSample d m)
      ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ))
include hfourth

/-- The dimension hypotheses of the profile bound hold for the retained polynomial witness. -/
theorem horizontal_field_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (Z (horizontalSource c d) v) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  apply horizontal_field_probability_of_chain Z hlinear hpoly hsym
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/420)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,hv,horizontalProfile_sample_dimensions,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop ((2:ℝ)^10000),eventually_ge_atTop (8:ℕ)] with d hg h1 hvar hdim hvol hlarge hd
  intro j hj hD
  let N := horizontalProfileVolume d
  let S := polynomialWitness.size d
  have hNd : 2*N≤ d := hdim.2.2.1
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hdim.1
  have hl := (le_div_iff₀ (sq_pos_of_pos hdpos)).mp hg.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp hg.2
  have hm : d^2≤8*m d := by exact_mod_cast (show (d:ℝ)^2≤8*m d by linarith only [hl])
  have hm' : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hNm : 2*N≤ m d := by
    have hh := Nat.mul_le_mul_right d hd
    rw [←pow_two] at hh
    omega
  have hN : 2*(j*S)+1≤ N := by
    apply Nat.add_le_add_right
    change 2*(j*S) ≤ 2*S*(polynomialEscapeLength K d+1)
    rw [Nat.mul_assoc, Nat.mul_comm j S]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left S (Nat.le_succ_of_le
      (hD.trans (polynomialEscapeLength_ge K d))))
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  exact hfourth hdim.1 (γ:=aspect d (m d))
    (by unfold aspect;positivity) (by unfold aspect;apply le_of_eq;ring)
    (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar hj hN hm hm' hNm hNd hvol hlarge

end

private theorem initial_linear {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    ∃ F : FramedCombination →ₗ[ℝ] Mat d, ∀ H, horizontalPositiveInitialCollision H v = F H :=
  ⟨Finsupp.linearCombination ℝ (fun τ => positiveInitialSum τ v),fun _ => rfl⟩

theorem initial_source_fourth_of_chain {d m D : ℕ} (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ)
    {B A : ℝ} (hB : 0≤ B) (hA : 0≤ A) (hb : ∀ j,|b j|≤ B)
    (hh : ∀ j, 2≤ j → j≤ D →
      (∫v : Fin m → Fin d → ℝ, ‖horizontalPositiveInitialCollision (properHorizontalChain f j) v‖^4 ∂gaussianSample d m) ≤ A) :
    (∫v : Fin m → Fin d → ℝ, ‖horizontalPositiveInitialCollision (properHorizontalPolynomial b D f) v‖^4 ∂gaussianSample d m)
      ≤ ((D+1:ℝ)*B)^4*A :=
  horizontal_field_fourth_of_chain _ initial_linear (fun H => horizontalPositiveInitialCollision_isPolyFn H) b f hB hA hb hh

theorem initial_source_probability_of_chain (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (h : ∀ᶠ d : ℕ in atTop, ∀j, 2≤ j → j≤12*K d+2 →
      (∫v : Fin (m d) → Fin d → ℝ, ‖horizontalPositiveInitialCollision (properHorizontalChain
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j) v‖^4 ∂gaussianSample d (m d))
        ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3:ℝ))) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (horizontalPositiveInitialCollision (horizontalSource c d) v)
      (finiteForcingRadius d)}) atTop (𝓝 0) :=
  horizontal_field_probability_of_chain _ initial_linear (fun H => horizontalPositiveInitialCollision_isPolyFn H)
    (fun H => horizontalPositiveInitialCollision_isSymm H) m c h

theorem initial_source_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (horizontalPositiveInitialCollision (horizontalSource c d) v) (finiteForcingRadius d)}) atTop (𝓝 0) :=
  horizontal_field_probability _ initial_linear (fun H => horizontalPositiveInitialCollision_isPolyFn H)
    (fun H => horizontalPositiveInitialCollision_isSymm H) (fun hd => InitialRootedWick.SourcePins.integral_chain_fourth_le hd) c ha hc hv

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `initial_hilbert` -/

section

/-! # Frobenius energy of the signed initial collision from the four-copy trace -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite HorizontalPins Quantitative ProperRecursion HorizontalMPEvolution OriginalEstimatesProof
variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

theorem integral_chain_trace_le_raw (hf : ∀t∈f.support,Cactus.Proper t) (hj : 2≤ j) :
    (∫v : Fin m→ Fin d→ℝ,(horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace ∂gaussianSample d m) ≤
      ∑k : Fin 4→ Fin 5,∑x : Raw f j d m,rawTerm k x := by
  let H := properHorizontalChain f j
  rw [integral_horizontalPositiveInitialCollision_trace_pow_eq_count _ (properHorizontalChain_mem_horizontalSpace f j hf hj) (by decide)]
  apply le_trans (b:=∑ word : Fin 4 → H.support,(∏ b,|H (word b).val|)*initialTraceMass (fun b => (word b).val) (fun _ => false) d m)
    (Finset.sum_le_sum (fun word _ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (Finset.abs_prod _ _)) (initialTraceMass_nonneg _ _ _ _)))
  apply (chain_pushforward (fun τ => initialTraceMass τ (fun _ => false) d m) (fun τ => initialTraceMass_nonneg _ _ _ _)).trans
  exact (word_price_sum (f:=f) (j:=j) (d:=d) (m:=m)).le

theorem raw_trace_budget_le {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 2 ≤ j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∑k : Fin 4→ Fin 5,∑x : Raw f j d m,rawTerm k x) ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ) := by
  have hh (k : Fin 4 → Fin 5) := raw_sector_le_of_records hd hγ hcal hf hs hv (by omega : 0< j) hN hm hm' hNm hNd hvol hlarge k (actual_record hj hf hs hN k)
  exact (Finset.sum_le_sum (fun k _ => hh k)).trans_eq (by norm_num [mul_assoc];ring)

theorem integral_chain_trace_fourth_le {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 2 ≤ j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∫ v : Fin m → Fin d → ℝ,(horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace
      ∂gaussianSample d m) ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ) :=
  (integral_chain_trace_le_raw hf hj).trans (raw_trace_budget_le hd hγ hcal hf hs hv hj hN hm hm' hNm hNd hvol hlarge)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  InitialWrapHermite RemainingScaffold.RadialCoefficientTransfer VerticalLongFiniteCoefficients

local notation "K" => polynomialDegree

private theorem initial_hilbert_fourth {d m D : ℕ} (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ)
    {B A : ℝ} (hA : 0≤ A) (hb : ∀j,|b j|≤ B)
    (hh : ∀ j, 2≤ j → j≤ D → (∫v : Fin m → Fin d → ℝ,
      (horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace ∂gaussianSample d m) ≤ A) :
    let H := properHorizontalPolynomial b D f
    let X := horizontalPositiveInitialCollision H (d:=d) (m:=m)
    (∫v,(frobInner (X v) (X v))^2 ∂gaussianSample d m) ≤ ((D+1:ℝ)*B)^4*((d:ℝ)*A) := by
  intro H X
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2≤ j.val)
  let C := fun j (v : Fin m → Fin d → ℝ) => horizontalPositiveInitialCollision (properHorizontalChain f j) v
  let E := fun j v => frobInner (C j v) (C j v)
  let μ := gaussianSample d m
  have hI (j : ℕ) := frob_pow_integrable (C j) (horizontalPositiveInitialCollision_isPolyFn _) 2
  have htr (j : ℕ) := (IsPolyFn.trace_pow (d:=d) (m:=m) (horizontalPositiveInitialCollision_isPolyFn (properHorizontalChain f j)) 4).integrable
  have hM (j : Fin (D+1)) (hj : j∈s) : (∫v,(E j.val v)^2 ∂μ) ≤ (d:ℝ)*A := by
    apply (integral_mono (hI j.val) ((htr j.val).const_mul (d:ℝ)) fun v => ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hh j.val (Finset.mem_filter.mp hj).2 (by omega)) (Nat.cast_nonneg _)
    · simpa only [Nat.reduceSubDiff,pow_one,Nat.reduceMul] using
        GeometricWord.frobInner_pow_le_trace_pow (horizontalPositiveInitialCollision_isSymm _ v) 2 (by decide)
  have hlin (v : Fin m → Fin d → ℝ) : X v=∑j∈s,b j.val • C j.val v := by
    let F := Finsupp.linearCombination ℝ (fun τ => positiveInitialSum τ v)
    change F (∑ j∈s,b j.val • properHorizontalChain f j.val) = ∑ j∈s,b j.val • F (properHorizontalChain f j.val)
    simp only [map_sum,map_smul]
  have hcard : (s.card:ℝ)≤ D+1 := by
    exact_mod_cast (by simpa [s] using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1)) )) : s.card ≤ D+1)
  let U := fun v => (s.card:ℝ)^3*∑j∈s,b j.val^4*E j.val v^2
  have hi : Integrable U μ := (integrable_finsetSum s (fun j _ => (hI j.val).const_mul (b j.val^4))).const_mul _
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun v => ?_)).trans
  · dsimp only [U]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hI j.val).const_mul _)]
    simp_rw [integral_const_mul]
    have hsum : (∑j∈s,b j.val^4*∫v,E j.val v^2 ∂μ) ≤ s.card*(B^4*((d:ℝ)*A)) := by
      refine (Finset.sum_le_sum (fun j hj => mul_le_mul ?_ (hM j hj) (integral_nonneg fun v => sq_nonneg _) (by positivity : 0≤ B^4))).trans_eq (by simp)
      simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (hb j.val) 4
    apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    calc _ ≤ (D+1:ℝ)^3*((D+1:ℝ)*(B^4*((d:ℝ)*A))) := by gcongr
         _ = _ := by ring
  · rw [hlin]
    have h := frob_sum_le_card s (fun j => b j.val • C j.val v)
    simp only [frob_smul_self] at h
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => b j.val^2*E j.val v) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,mul_pow,←pow_mul,Nat.reduceMul] at hcs
    apply (pow_le_pow_left₀ (frobInner_self_nonneg _) h 2).trans
    rw [mul_pow]
    change _ ≤ (s.card:ℝ)^3*∑j∈s,b j.val^4*E j.val v^2
    exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)

theorem retained_raw_arity_budget {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀j, 2≤ j → j≤12*K d+2 →
      (∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j d (m d),
        InitialRootedWick.SourcePins.rawTerm k x) ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3:ℝ)) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/420)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,hv,horizontalProfile_sample_dimensions,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop ((2:ℝ)^10000),eventually_ge_atTop (8:ℕ)] with d hg h1 hvar hdim hvol hlarge hd
  intro j hj hD
  let N := horizontalProfileVolume d
  let S := polynomialWitness.size d
  have hNd : 2*N≤ d := hdim.2.2.1
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hdim.1
  have hl := (le_div_iff₀ (sq_pos_of_pos hdpos)).mp hg.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp hg.2
  have hm : d^2≤8*m d := by exact_mod_cast (show (d:ℝ)^2≤8*m d by linarith only [hl])
  have hm' : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hNm : 2*N≤ m d := by
    have hh := Nat.mul_le_mul_right d hd
    rw [←pow_two] at hh
    omega
  have hN : 2*(j*S)+1≤ N := by
    apply Nat.add_le_add_right
    change 2*(j*S) ≤ 2*S*(polynomialEscapeLength K d+1)
    rw [Nat.mul_assoc, Nat.mul_comm j S]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left S (Nat.le_succ_of_le
      (hD.trans (polynomialEscapeLength_ge K d))))
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  exact InitialRootedWick.SourcePins.raw_trace_budget_le hdim.1 (γ:=aspect d (m d))
    (by unfold aspect;positivity) (by unfold aspect;apply le_of_eq;ring)
    (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar hj hN hm hm' hNm hNd hvol hlarge

private theorem initial_arity_trace_eventually {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀j, 2≤ j → j≤12*K d+2 →
      (∫v : Fin (m d) → Fin d → ℝ, (horizontalPositiveInitialCollision (properHorizontalChain
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j) v^4).trace ∂gaussianSample d (m d))
        ≤ (5:ℝ)^4*2*(d:ℝ)^(-(1/3:ℝ)) := by
  filter_upwards [retained_raw_arity_budget c ha hc hv,hc] with d hd h1
  intro j hj hD
  exact (InitialRootedWick.SourcePins.integral_chain_trace_le_raw (retained_support_proper _ _ _ _ h1) hj).trans (hd j hj hD)

/-- The signed initial field has Frobenius norm at most
(d^{1/6}K^4) with probability tending to one. -/
theorem initial_hilbert_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let X := horizontalPositiveInitialCollision (horizontalSource c d) v
      frobInner X X ≤ (d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8) := by
  let C : ℝ := 75^4*5^4*2
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<12)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp polynomialDegree.tendsto_degree)).const_mul C
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hlim
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [initial_arity_trace_eventually c ha hc hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hh hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let X := horizontalPositiveInitialCollision (horizontalSource c d) (d:=d) (m:=m d)
  let μ := gaussianSample d (m d)
  let u := (d:ℝ)^(1/3:ℝ)
  let U := u*k^8
  have hk' : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hu : 0< u := Real.rpow_pos_of_pos hd0 _
  have hU : 0< U := by dsimp only [U];positivity
  have hu3 : u^3=(d:ℝ) := by dsimp only [u];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k];push_cast;linarith only [hk']
  have hM : (∫v,frobInner (X v) (X v)^2 ∂μ) ≤ (75*k)^4*((d:ℝ)*(5^4*2*u⁻¹)) := by
    apply (initial_hilbert_fourth _ _ (by positivity) (activationCoefficients_abs_le _) hh).trans
    rw [Real.rpow_neg hd0.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    change ((D:ℝ)+1)*5≤75*k
    linarith only [hD]
  have hi := frob_pow_integrable X (horizontalPositiveInitialCollision_isPolyFn _) 2
  have hbad := (hi.div_const (U^2)).measure_le_integral (.of_forall fun v => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (s:={v | ¬ frobInner (X v) (X v)≤ U}) (fun v h => (one_le_div (sq_pos_of_pos hU)).mpr
      (pow_le_pow_left₀ hU.le (le_of_not_ge h) 2))
  apply hbad.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hM (sq_nonneg _)).trans_eq
  change _/(u*k^8)^2=C*(k^12)⁻¹
  rw [←hu3]
  dsimp only [C]
  field_simp


end EllipsoidFitting.Quantitative.polynomialWitness

end
