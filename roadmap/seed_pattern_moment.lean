import roadmap.ridge
import proof.polynomial.vertical.initial_hilbert
import roadmap.angular_projection_gap
import roadmap.projection_gap_reduction
import proof.seed.trace_bound
import roadmap.angular
import roadmap.critical_fresh_diagonal
import proof.seed.tracefree_lift

/-!
# Seed pattern moment

This module collects the following parts, each in its own section:

- `ridge_projection_rate`: A sixteenth-moment rate for the projected identity
- `seed_pattern_moment`: Fixed-pattern projected moments for the angular seed variance
-/

/-! ## `ridge_projection_rate` -/

section

/-! # A sixteenth-moment rate for the projected identity

Use finitely many ridge shifts of order `d^(-a)` for fixed `a > 0`. The
sixteenth-moment tail controls them simultaneously, while extrapolation
of an arbitrarily high fixed order makes their joint bias negligible. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Roadmap.RidgeExtrapolation

open Quantitative Quantitative.polynomialWitness EllipsoidFitting.Graph Graph.RemainingScaffold
  Graph.OriginalEstimatesProof Graph.CompressedLiftGram Graph.GramRankOne Graph.ProjectedIdentityRotation

private theorem good_finset {ι : Type*} [DecidableEq ι] {m : ℕ → ℕ}
    (P : ι → (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, GaussianSampleGood (P i)) :
    GaussianSampleGood (fun d v => ∀ i ∈ s, P i d v) := by
  induction s using Finset.induction_on with
  | empty => simp [GaussianSampleGood]
  | insert i s hi ih =>
    have hP := h i (Finset.mem_insert_self ..)
    have hS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    apply (hP.and hS).mono (.of_forall ?_)
    intro d v hv j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv.1
    · exact hv.2 j hj

/-- A fixed positive multiple of the shift has the same sixteenth-moment rate. -/
private theorem capped_node_good {a u : ℝ} (ha' : 0 < a) (hu : 1 ≤ u) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (cappedRidgeResidual v ((d:ℝ)^(-a)*u)) ((d:ℝ)^(-7/16+2*a))) := by
  obtain ⟨C,hC,hm⟩ := integral_cappedRidgeResidual_sixteenth_le
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < 16*a by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  simp only [Function.comp_def,mul_zero] at hlim
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  have hbig := ((tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop u
  filter_upwards [feedback_dimensions ha,hbig,eventually_ge_atTop (1:ℕ)] with d hdim hsize hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  let t := (d:ℝ)^(-a)
  let r := (d:ℝ)^(-7/16+2*a)
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hlu : 0 < t*u := mul_pos ht (zero_lt_one.trans_le hu)
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hl1 : t*u ≤ 1 := by
    dsimp only [t]
    rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact hsize
  apply (cappedRidgeResidual_failure_le_trace_sixteen (d:=d) (m:=m d) hlu hr).trans
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right (hm d (m d) hd hdim.2.1 _ hlu hl1) (pow_nonneg hr.le 16)).trans ?_
  calc
    _ ≤ C/(t^16*(d:ℝ)^7)/r^16 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_left hC.le (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (le_mul_of_one_le_right ht.le hu) _) (by positivity)
    _ = C*(d:ℝ)^(-(16*a)) := by
      have hpow : t^16*(d:ℝ)^7*r^16 = (d:ℝ)^(16*a) := by
        dsimp only [t,r]
        rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast (d:ℝ) 7,
          ←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_add hd0]
        congr 1; ring
      rw [div_div,hpow,Real.rpow_neg hd0.le,div_eq_mul_inv]

private theorem spectral_and_rows {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (traceFreeGram v-(1+aspect d (m d)) • (1:Mat (m d)))
        (2*Real.sqrt (aspect d (m d))*(1001/1000:ℝ)) ∧ ∀r, |v r ⬝ᵥ v r-1|≤1/2) := by
  apply GaussianSampleGood.and
  · apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range,eventually_traceFreeGram_window_failure_le] with d hγ h
    exact h _ _ (by unfold aspect;ring) hγ.1 hγ.2
  · have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply feedback_good_of_rate (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    have hf := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15/32)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (by norm_num : (0:ℝ)<1/2)
    filter_upwards [feedback_dimensions ha,eventually_rowNorm_gate_failure_le,hf] with d hdim hgate hh
    have hsub : {v : Fin (m d) → Fin d → ℝ | ¬∀r, |v r ⬝ᵥ v r-1| ≤ 1/2} ⊆
        {v | ∃r, (d:ℝ)^(-15/32:ℝ) < |v r ⬝ᵥ v r-1|} := by
      intro v hv
      change ∃r, (d:ℝ)^(-15/32:ℝ) < |v r ⬝ᵥ v r-1|
      by_contra! hn
      exact hv fun r => (hn r).trans (by simpa only [Function.comp_def,neg_div] using hh)
    exact (measure_mono hsub).trans ((hgate (m d) hdim.2.1).trans (mul_le_of_le_one_left zero_le (by norm_num)))

/-- On the regular sample events the ridge-trace normalization costs a fixed constant. -/
private theorem ridge_of_capped {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hu : γ≤3/4) (hs : (d:ℝ)^2/8≤ m) (hm : m ≤ d^2)
    (hT : QFBound (traceFreeGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hη : ∀r,|v r ⬝ᵥ v r-1|≤1/2) {lam r : ℝ} (hl : 0< lam) (hl1 : lam≤1) (hr : 0 ≤ r)
    (hc : QFBound (cappedRidgeResidual v lam) r) : QFBound (ridgeResidual v lam) (122072*r) := by
  have ht := (ridgeResidual_projPerp_one_bounds hd v hγ hu hs (by exact_mod_cast hm) hT hη hl hl1).2
  let κ := (8192+ridgeTrace v lam)/8192
  have hk0 : 0≤κ := by dsimp only [κ];have h := ridgeTrace_nonneg v hl;positivity
  have hk : κ≤122072 := by dsimp only [κ];linarith only [ht]
  have heq : ridgeResidual v lam=κ • cappedRidgeResidual v lam := by
    have hp : (8192+ridgeTrace v lam)≠0 := (by have h := ridgeTrace_nonneg v hl;linarith : (0:ℝ)<8192+ridgeTrace v lam).ne'
    rw [cappedRidgeResidual,smul_smul,show κ*(8192/(8192+ridgeTrace v lam))=1 by dsimp only [κ];field_simp,one_smul]
  rw [heq]
  exact (hc.smul κ).mono (by rw [abs_of_nonneg hk0];gcongr)

/-- For any positive slack, the unregularized projected identity has norm at most
`d^(-7/16 + η)` with probability tending to one along every admissible family. -/
theorem projected_identity_good {η : ℝ} (hη : 0 < η) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (projPerp v (1:Mat d)) ((d:ℝ)^(-7/16+η))) := by
  let a := η/4
  have ha' : 0 < a := by dsimp [a]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (11/a)
  have hna := (div_lt_iff₀ ha').mp hn
  have hn0 : 0 < n := by by_contra! h; have hn := Nat.eq_zero_of_le_zero h; subst n; norm_num at hna
  let W : ℝ := 122072 * ∑ i : Fin n, |weight i|
  let C := errorConstant n
  have hC : 0 ≤ C := by
    dsimp [C,errorConstant,node]
    exact Finset.sum_nonneg fun _ _ => by positivity
  let P := fun (i : Fin n) d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (cappedRidgeResidual v ((d:ℝ)^(-a)*node i)) ((d:ℝ)^(-7/16+2*a))
  have hX := good_finset P Finset.univ (fun i _ => capped_node_good (u:=node i) ha' (by dsimp [node]; linarith only [Nat.cast_nonneg (α:=ℝ) i.val]) ha)
  have hgrow := (tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hconst := ((tendsto_rpow_atTop (show 0 < η-2*a by dsimp [a]; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (W+4*C)
  apply (hX.and (spectral_and_rows ha)).mono
  filter_upwards [feedback_dimensions ha,ha.aspect_range,eventually_ge_atTop (1:ℕ),
    hgrow.eventually_ge_atTop (n:ℝ),hconst] with d hdim hg hd hnlim hconst v h
  obtain ⟨hx,hT,hrows⟩ := h
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let t := (d:ℝ)^(-a)
  let r := (d:ℝ)^(-7/16+2*a)
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hridges (i : Fin n) : QFBound (ridgeResidual v (t*node i)) (122072*r) := by
    have hnode : 0 < node i := by dsimp [node]; positivity
    apply ridge_of_capped hd v hg.1 hg.2 hdim.1 hdim.2.1 hT hrows (mul_pos ht hnode) _ hr.le (hx i (Finset.mem_univ _))
    dsimp only [t]
    rw [Real.rpow_neg hd0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    have hu : node i ≤ n := by unfold node; exact_mod_cast i.isLt
    exact hu.trans hnlim
  have hsum : QFBound (∑ i : Fin n, weight i • ridgeResidual v (t*node i)) (W*r) := by
    refine (QFBound.sum Finset.univ (fun i _ => (hridges i).smul (weight i))).mono ?_
    dsimp only [W]; rw [←Finset.sum_mul]; exact le_of_eq (by ring)
  have hgram := ridge_fullGram_loewnerLB_of_traceFree_window (by omega) v hg.1 hg.2 hT
  have herror := projected_error hn0 v hgram ht.le
  have hrow : VerticalInverse.sampleSquaredNormSum v ≤ 2*(d:ℝ)^2 := calc
    _ ≤ ∑ _ : Fin (m d), (2:ℝ) := Finset.sum_le_sum fun i _ => by
      have hi := (abs_le.mp (hrows i)).2
      linarith
    _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; nlinarith only [show (m d:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast hdim.2.1]
  have he : C*t^n*(VerticalInverse.sampleSquaredNormSum v)^2 ≤ 4*C*r := calc
    _ ≤ C*t^n*(2*(d:ℝ)^2)^2 := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (VerticalInverse.sampleSquaredNormSum_nonneg _) hrow 2) (by positivity)
    _ = 4*C*(d:ℝ)^(4-a*n) := by
      dsimp only [t]
      rw [show (4:ℝ)-a*n = 4+(-a)*(n:ℝ) by ring,Real.rpow_add hd0,Real.rpow_mul hd0.le,
        Real.rpow_natCast,Real.rpow_ofNat]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith only [hna,ha'])
  have hproj := hsum.sub (herror.mono he)
  rw [sub_sub_cancel] at hproj
  refine hproj.mono ?_
  calc
    W*r + 4*C*r = (W+4*C)*r := by ring
    _ ≤ (d:ℝ)^(η-2*a)*r := mul_le_mul_of_nonneg_right hconst hr.le
    _ = _ := by dsimp only [r]; rw [←Real.rpow_add hd0]; congr 1; ring

end EllipsoidFitting.Roadmap.RidgeExtrapolation

end

/-! ## `seed_pattern_moment` -/

section

/-! # Fixed-pattern projected moments for the angular seed variance

Inside the spectral window, interpolation at zero expresses the projection of a two-valued
diagonal pattern as a finite sum of capped ridge residuals and a small operator error.
The uncensored ridge terms have the same law for every permutation of the pattern. -/

open Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.SeedTracefree
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne
  CompressedLiftGram ProductVariance ProjectedIdentityRotation MPInverse Quantitative.polynomialWitness
  AngularProjection RidgeExtrapolation RidgeMoment
open private trace_le_of_sum from roadmap.angular
open private traceFreeGram_poly from roadmap.angular
open private u14_integral_perm u14_integrable_trace_pow from proof.seed.tracefree_lift

private def patternGate {d m : ℕ} (γ : ℝ) : Set (Fin m → Fin d → ℝ) :=
  {v | SeedWindowGood γ v ∧ OffdiagWindowGood γ v ∧ (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1/2)}

private theorem patternGate_measurable {d m : ℕ} (hd : 0 < d) (γ : ℝ) :
    MeasurableSet (patternGate (d:=d) (m:=m) γ) := by
  have h1 : MeasurableSet {v : Fin m → Fin d → ℝ | spectralGate v γ} := by
    apply RemainingScaffold.measurableSet_qfBound
    intro i j
    exact (isPolyFn_measurable (traceFreeGram_poly hd i j)).sub measurable_const
  have h2 : MeasurableSet {v : Fin m → Fin d → ℝ | VerticalInverse.sampleSquaredNormSum v ≤ 4*(d:ℝ)^4} := by
    unfold VerticalInverse.sampleSquaredNormSum
    apply measurableSet_le _ measurable_const
    simp only [dotProduct]
    fun_prop
  have h3 : MeasurableSet {v : Fin m → Fin d → ℝ | OffdiagWindowGood γ v} := by
    apply RemainingScaffold.measurableSet_qfBound
    intro i j
    exact (isPolyFn_measurable (offdiagGram_isPolyFn i j)).sub measurable_const
  have h4 : MeasurableSet {v : Fin m → Fin d → ℝ | ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1/2} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter fun c => measurableSet_le _ measurable_const
    simp only [dotProduct]
    fun_prop
  exact (h1.inter h2).inter (h3.inter h4)

private theorem projected_pattern_measurable {d m : ℕ} (X : Mat d) (k : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => (projPerp v X^k).trace) := by
  have hE : ∀ i j, Measurable (fun v : Fin m → Fin d → ℝ => projPerp v X i j) := by
    intro i j
    simp only [projPerp_apply, Matrix.sub_apply, projS_apply, liftMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, constraintMap_apply, Matrix.mulVec, dotProduct]
    apply Measurable.fun_sub measurable_const
    apply Finset.measurable_fun_sum
    intro r _
    apply Measurable.fun_mul _ (by fun_prop)
    apply Finset.measurable_fun_sum
    intro l _
    apply (measurable_gramMatrix_inv_entry d m r l).fun_mul
    fun_prop
  exact Finset.measurable_fun_sum _ fun a _ => measurable_matrix_power_entries _ hE k a a

private theorem projperm_compare {d m n : ℕ} (hd : 2 ≤ d) (hs : (d:ℝ)^2/8 ≤ m)
    (hm : (m:ℝ) ≤ (d:ℝ)^2) {z a : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/4)
    (ha : 0 < a) (hn : 0< n) (hna : 6 < a*n) (hbig : (n:ℝ) ≤ (d:ℝ)^a)
    (k : ℕ) (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) :
    let q := dyadic k
    let t := (d:ℝ)^(-a)
    let r := (d:ℝ)^(-(1/2)+a)
    let X := Matrix.diagonal (twoValuedPattern d ∘ π)
    let w := ∑ i : Fin n, |weight i|
    let M := ((n+1:ℕ):ℝ)^(q-1)
    let A := 8*errorConstant n
    let C := M*(A^q + (2*w)^q)
    (patternGate z).indicator (fun v => ((projPerp v X)^q).trace) v ≤
      C*r^q*((d:ℝ)+∑ i : Fin n, (scaledDiag v (t*node i) (twoValuedPattern d ∘ π)^q).trace) := by
  dsimp only
  let q := dyadic k
  let t := (d:ℝ)^(-a)
  let r := (d:ℝ)^(-(1/2)+a)
  let x := twoValuedPattern d ∘ π
  let X := Matrix.diagonal x
  let w := ∑ i : Fin n, |weight i|
  let M := ((n+1:ℕ):ℝ)^(q-1)
  let A := 8*errorConstant n
  let B (i : Fin n) := scaledDiag v (t*node i) x
  let E := ∑ i : Fin n, ((B i)^q).trace
  have hX : QFBound X 1 := by
    apply CompressedLiftGram.PolynomialDiagonal.diagonal_qf_of_coords
    intro i
    have h := twoValuedPattern_sq_le hd (π i)
    have : 2/(d:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < d))).mpr (by exact_mod_cast hd)
    exact (sq_le_one_iff_abs_le_one _).mp (h.trans this)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hE : 0≤ E := Finset.sum_nonneg fun i _ => by
    dsimp only [q]
    rw [dyadic_eq_two_mul]
    exact trace_pow_two_mul_nonneg ((cappedDiagResidual_isSymm _ _ _).smul _) _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A,errorConstant,node]; positivity
  have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => abs_nonneg _
  change (patternGate z).indicator (fun v => ((projPerp v X)^q).trace) v ≤
    M*(A^q+(2*w)^q)*r^q*((d:ℝ)+E)
  by_cases hg : v ∈ patternGate z
  swap
  · rw [Set.indicator_of_notMem hg]; positivity
  rw [Set.indicator_of_mem hg]
  have hgT : spectralGate v z := hg.1.1
  have hτ (i : Fin n) : 0 < t*node i := mul_pos ht (by unfold node; positivity)
  have hru (i : Fin n) : t*node i ≤ 1 := by
    dsimp only [t]; rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact (show node i ≤ n by unfold node; exact_mod_cast i.isLt).trans hbig
  have hscale : 1/(t*Real.sqrt (d:ℝ)) = r := by
    dsimp [r,t]; rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,one_div,←Real.rpow_neg hd0.le]
    congr 1; ring
  have hrr (i : Fin n) : 1/(t*node i*Real.sqrt (d:ℝ)) ≤ r := by
    rw [←hscale]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le (by unfold node; linarith only [Nat.cast_nonneg (α:=ℝ) i.val])) (by positivity)
  let c := fun i : Fin n => (8192+ridgeTrace v (t*node i))/8192
  let b := fun i : Fin n => weight i * c i / (t*node i*Real.sqrt (d:ℝ))
  have hc (i : Fin n) : 0< c i ∧ c i≤2 := by
    have h := gate_ridgeTrace (by omega) hs v hz hu hgT (hτ i) (hru i)
    have h0 := ridgeTrace_nonneg v (hτ i)
    dsimp [c]; constructor <;> linarith
  have hb (i : Fin n) : |b i| ≤ (2*w)*r := by
    have hw' : |weight i| ≤ w := Finset.single_le_sum (fun j _ => abs_nonneg (weight j)) (Finset.mem_univ i)
    have hden := mul_pos (hτ i) (Real.sqrt_pos_of_pos hd0)
    rw [show b i = (weight i*c i)*(1/(t*node i*Real.sqrt (d:ℝ))) by dsimp [b]; ring,
      abs_mul,abs_mul,abs_of_pos (hc i).1,abs_of_pos (one_div_pos.mpr hden)]
    exact mul_le_mul ((mul_le_mul hw' (hc i).2 (hc i).1.le hw).trans_eq (mul_comm _ _)) (hrr i)
      (one_div_pos.mpr hden).le (by positivity)
  have hsum : (∑ i : Fin n, b i • B i) = ∑ i : Fin n, weight i • ridgeMap v (t*node i) X := by
    apply Finset.sum_congr rfl fun i _ => ?_
    have hden := mul_pos (hτ i) (Real.sqrt_pos_of_pos hd0)
    have hpos : 8192+ridgeTrace v (t*node i) ≠ 0 := by linarith [ridgeTrace_nonneg v (hτ i)]
    dsimp only [b,B,scaledDiag,cappedDiagResidual,c,X]
    rw [smul_smul,smul_smul]
    have hi : node i ≠ 0 := ne_of_gt (by unfold node; positivity)
    congr 1; field_simp [hi]
  have hmult := gate_row_sum_sq hd hm v hu hgT
  have herr := projected_matrix_error hn v (ridge_fullGram_loewnerLB_of_traceFree_window (by omega) v hz hu hgT)
    ht.le hX
  have htiny : t^n*(d:ℝ)^4 ≤ (d:ℝ)^(-(1/2)+a) := by
    rw [show t^n = (d:ℝ)^((-a)*n) by rw [Real.rpow_mul hd0.le,Real.rpow_natCast],
      ←Real.rpow_ofNat (d:ℝ) 4,←Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hge : 0 ≤ errorConstant n := by dsimp [errorConstant,node]; positivity
  have hrest : QFBound (projPerp v X - ∑ i : Fin n, b i • B i) (A*r) := by
    rw [hsum,←neg_sub]
    apply herr.neg.mono
    calc _ ≤ (errorConstant n*t^n)*(8*(d:ℝ)^4) :=
               mul_le_mul_of_nonneg_left hmult (by positivity)
         _ = A*(t^n*(d:ℝ)^4) := by dsimp [A]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left htiny hA
  have hh := trace_le_of_sum k (projPerp v X) B b (fun i => (cappedDiagResidual_isSymm _ _ _).smul _)
    hb hrest
  change _ ≤ M*((d:ℝ)*(A*r)^q+((2*w)*r)^q*E) at hh
  apply hh.trans
  change M*((d:ℝ)*(A*r)^q+((2*w)*r)^q*E) ≤ M*(A^q+(2*w)^q)*r^q*((d:ℝ)+E)
  rw [mul_pow A r,mul_pow (2*w) r]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg hA q)) (pow_nonneg hr.le q)) hE,
    mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg (by positivity : 0≤2*w) q)) (pow_nonneg hr.le q)) hd0.le]

/-- Every permuted two-valued diagonal has the square-root spectral scale for its projected
moments on the seed and off-diagonal windows. The constants are uniform in the permutation. -/
theorem gated_projperm_moment {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (k : ℕ) {u : ℝ} (hu : 0< u) :
    ∀ᶠ d : ℕ in atTop, ∀ π : Equiv.Perm (Fin d),
      let G := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        (∀ c, |v c ⬝ᵥ v c-1| ≤ 1/2)}
      let F := fun v : Fin (m d) → Fin d → ℝ =>
        ((projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)))^(2*2^k)).trace
      Integrable (G.indicator F) (gaussianSample d (m d)) ∧
      (∫ v, G.indicator F v ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(-(1/2)+u))^(2*2^k) := by
  let b := u/2
  have hb : 0 < b := half_pos hu
  obtain ⟨n,hn⟩ := exists_nat_gt (6/b)
  have hnb := (div_lt_iff₀ hb).mp hn
  have hn0 : 0< n := by by_contra! h; have h := Nat.eq_zero_of_le_zero h; subst n; norm_num at hnb
  let q := dyadic k
  have hq : 0<(q:ℝ) := by exact_mod_cast dyadic_pos k
  obtain ⟨V,hV,hscaled⟩ := integral_scaled_diag_even (2^k) (by positivity)
  let w := ∑ i : Fin n, |weight i|
  let A := 8*errorConstant n
  let C := ((n+1:ℕ):ℝ)^(q-1)*(A^q+(2*w)^q)
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : 0 ≤ A := by dsimp [A,errorConstant,node]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (n:ℝ)
  have hslack : 0<(u-b)*(q:ℝ) := mul_pos (by dsimp [b]; linarith) hq
  have hconst := ((tendsto_rpow_atTop hslack).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (C*(1+n*V))
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    refine ⟨by norm_num, by norm_num, Filter.Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [h.calibrated,h.aspect_range] with d hc hh
    rwa [←hc]
  filter_upwards [feedback_dimensions ha,h.aspect_range,hbig,hconst,eventually_ge_atTop (2:ℕ)]
    with d hdim hz hbig hconst hd
  intro π
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (by omega : 0< d)
  let t := (d:ℝ)^(-b)
  let r := (d:ℝ)^(-(1/2)+b)
  have ht : 0< t := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  let μ := gaussianSample d (m d)
  let G := patternGate (d:=d) (m:=m d) (γ d)
  let x := twoValuedPattern d ∘ π
  let F := fun v : Fin (m d) → Fin d → ℝ => ((projPerp v (Matrix.diagonal x))^q).trace
  let f := fun (i : Fin n) (v : Fin (m d) → Fin d → ℝ) => (scaledDiag v (t*node i) x^q).trace
  have hl (i : Fin n) : 0 < t*node i := mul_pos ht (by unfold node; positivity)
  have hl1 (i : Fin n) : t*node i ≤ 1 := by
    dsimp [t]; rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact (show node i ≤ n by unfold node; exact_mod_cast i.isLt).trans hbig
  have hI (i : Fin n) : Integrable (f i) μ := by
    simpa only [f,scaledDiag,_root_.smul_pow,Matrix.trace_smul,smul_eq_mul] using
      (u14_integrable_trace_pow (m:=m d) hd (hl i) π q).const_mul ((t*node i*Real.sqrt d)^q)
  have hFint (i : Fin n) : (∫ v, f i v ∂μ) ≤ V*d := by
    have hh := hscaled hd (by exact_mod_cast hdim.2.1 : (m d:ℝ) ≤ (d:ℝ)^2) (hl i) (hl1 i)
    rw [←dyadic_eq_two_mul k] at hh
    simp only [f,μ,scaledDiag,_root_.smul_pow,Matrix.trace_smul,smul_eq_mul,integral_const_mul] at hh ⊢
    dsimp only [x]
    rw [u14_integral_perm]
    exact hh
  have hgm := patternGate_measurable (m:=m d) (by omega : 0< d) (γ d)
  have hFm : Measurable (G.indicator F) := (projected_pattern_measurable _ q).indicator hgm
  have hF0 (v) : 0 ≤ G.indicator F v := by
    apply Set.indicator_nonneg fun v _ => ?_
    dsimp only [F,q]; rw [dyadic_eq_two_mul]
    apply trace_pow_two_mul_nonneg
    rw [projPerp_apply]
    exact (Matrix.isSymm_diagonal _).sub (projS_isSymm v _)
  have hcmp (v : Fin (m d) → Fin d → ℝ) : G.indicator F v ≤ C*r^q*((d:ℝ)+∑ i, f i v) :=
    projperm_compare hd hdim.1 (by exact_mod_cast hdim.2.1) hz.1 hz.2 hb hn0
      (by linarith only [hnb]) hbig k π v
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hI i)
  have hR := ((integrable_const (d:ℝ)).add hSum).const_mul (C*r^q)
  have hLeft : Integrable (G.indicator F) μ :=
    hR.mono' hFm.aestronglyMeasurable (.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 v)]; exact hcmp v)
  rw [←dyadic_eq_two_mul k]
  refine ⟨hLeft,(integral_mono hLeft hR hcmp).trans ?_⟩
  change (∫ v, C*r^q*((d:ℝ)+∑ i, f i v) ∂μ) ≤ _
  rw [integral_const_mul,integral_add (integrable_const _) hSum,integral_const,
    integral_finsetSum _ (fun i _ => hI i)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hFint i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hh : C*(1+n*V) ≤ (d:ℝ)^((u-b)*(q:ℝ)) := hconst
  have he : r^q * (d:ℝ)^((u-b)*(q:ℝ)) = ((d:ℝ)^(-(1/2)+u))^q := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le]
    congr 1; ring
  simp only [probReal_univ,one_smul]
  calc
    _ ≤ C*r^q*((d:ℝ)+(n:ℝ)*(V*d)) := mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity)
    _ = ((d:ℝ)*r^q)*(C*(1+n*V)) := by ring
    _ ≤ ((d:ℝ)*r^q)*(d:ℝ)^((u-b)*(q:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_assoc,he]

end EllipsoidFitting.Roadmap.SeedTracefree

end
