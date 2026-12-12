import roadmap.critical_glue_index
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_glue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical nonback geometry contracted

This module collects the following parts, each in its own section:

- `critical_glue_homogeneous_tail`: High-probability bounds from the energy of a homogeneous signed matrix
- `critical_glue_degree_tail`: Summing physical Hermite degrees at logarithmic total tree cost
- `critical_glue_logarithmic`: Calibrated glue tails through logarithmic total tree cost
- `critical_glue_cost_range`: A logarithmic total-cost interval beyond the old individual cutoff
- `critical_glue_energy_cost_tail`: Operator control from spare tree-cost moments
- `critical_nonback_geometry_contracted`: Orthogonal Fourier branches at an isolated shared unit cell
-/

/-! ## `critical_glue_homogeneous_tail` -/

section

/-! # High-probability bounds from the energy of a homogeneous signed matrix

The tail estimate uses the Hilbert norm of all matrix entries together.
A deterministic mask selecting a fixed physical Hermite degree meets its
homogeneity hypothesis, with unrestricted signs and label multiplicities. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph GaussianMehler GaussianPolynomialEnergy BipartiteShape HorizontalJoin Quantitative

def HomogeneousMatrix {d m : ℕ} (n : ℕ) (A : (Fin m → Fin d → ℝ) → Mat d) : Prop :=
  ∃ P : Fin d × Fin d → SamplePoly d m,
    (∀ i,P i∈chaosSubmodule d n) ∧ ∀ v i j,A v i j=MvPolynomial.eval (fun x => v x.1 x.2) (P (i,j))

theorem homogeneous_matrix_tail {d m n : ℕ} (hd : 0< d) (A : (Fin m → Fin d → ℝ) → Mat d)
    (hA : HomogeneousMatrix n A) (q : ℕ) {E r : ℝ} (hr : 0< r)
    (hE : (∫ v,frobInner (A v) (A v) ∂gaussianSample d m)≤ E) :
    gaussianSample d m {v | r<‖A v‖} ≤ ENNReal.ofReal ((((8*(q:ℝ))^n*E)/r^2)^q) := by
  obtain ⟨P,hP,he⟩ := hA
  let G := hilbertEnergyPolynomial P
  have hg v : MvPolynomial.eval (fun x => v x.1 x.2) G=frobInner (A v) (A v) := by
    simp only [G,hilbertEnergyPolynomial,map_sum,map_mul,Fintype.sum_prod_type,frobInner_eq_sum,he,pow_two]
  have hmu : expectation d m G ≤ E := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hg] using hE
  have hpos : 0≤ expectation d m G := by
    apply expectation_nonneg
    exact fun v => (hg v).symm ▸ frobInner_self_nonneg (A v)
  let b := (r^2)^q
  have hb : 0< b := pow_pos (sq_pos_of_pos hr) _
  let X := fun v : Fin m → Fin d → ℝ => MvPolynomial.eval (fun x => v x.1 x.2) (G^q)
  have hX v : X v=(frobInner (A v) (A v))^q := by simp [X,hg]
  have hm := ((integrable_eval (G^q)).div_const b).measure_le_integral
    (Eventually.of_forall (fun v => div_nonneg (by change 0≤ X v; rw [hX]; exact pow_nonneg (frobInner_self_nonneg _) _)
      hb.le)) (s:={v | r<‖A v‖}) (fun v hv => by
        apply (le_div_iff₀ hb).mpr
        change 1*b ≤ X v
        rw [hX,one_mul]
        exact pow_le_pow_left₀ (sq_nonneg r) ((pow_le_pow_left₀ hr.le hv.le 2).trans
          (ShortTrees.opNorm_sq_le_frobInner _)) q)
  apply hm.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  change expectation d m (G^q)/b ≤ _
  apply (div_le_div_of_nonneg_right (homogeneous_sample_moment hd n q P hP) hb.le).trans
  rw [div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by positivity) hpos)
    (mul_le_mul_of_nonneg_left hmu (by positivity)) _) hb.le

/-- A finite sum of labeled Hermite monomials in one physical degree
is homogeneous, including all coefficient cancellations. -/
theorem homogeneous_of_entries {d m n : ℕ} {J : Type} [Fintype J] (Z : J → FourierIndex d m)
    (c : J → ℝ) (P : J → Fin d → Fin d → Prop) (hp : ∀ z i j,P z i j → indexDegree (Z z)=n) :
    HomogeneousMatrix n (fun v i j => ∑ z,if P z i j then c z*coordinateHermite (Z z) v else 0) := by
  let deg := fun z (x : Fin m × Fin d) => ((Z z) x.1 x.2).val
  let H := fun z => hermiteTensorPolynomial d (deg z)
  let W := fun (i : Fin d × Fin d) => ∑ z : J,if P z i.1 i.2 then (c z) • H z else 0
  refine ⟨W,fun i => Submodule.sum_mem _ (fun z _ => ?_),?_⟩
  · split_ifs with h
    · apply Submodule.smul_mem
      have he : ∑ x,deg z x = n := (Fintype.sum_prod_type _).trans (hp z i.1 i.2 h)
      rw [←he]
      exact hermiteTensor_mem_chaosSubmodule _ _
    · exact Submodule.zero_mem _
  · intro v i j
    simp only [W,map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : P z i j
    · simp only [h,ite_true,MvPolynomial.smul_eval,H,hermiteTensorPolynomial_eval,
        Fintype.prod_prod_type,deg,coordinateHermite]
    · simp only [h,ite_false,map_zero]

theorem glueSector_homogeneous {d m n : ℕ} {f : DerivationTree →₀ ℝ} (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (j : Fin 3) (hp : ∀ z,P z → indexDegree (glueIndex z j)=n) :
    HomogeneousMatrix n (glueSector f a P j) := by
  obtain ⟨W,hW,he⟩ := homogeneous_of_entries (fun z : PairRecord f d m => glueIndex z j) (fun z => glueFactor d j*a z.1 z.2.1)
    (fun z i k => P z ∧ z.source=i ∧ z.target=k) (fun z _ _ h => hp z h.1)
  refine ⟨W,hW,fun v i k => ?_⟩
  rw [←he]
  unfold glueSector
  apply Finset.sum_congr _ (fun z _ => by by_cases hz : P z ∧ z.source=i ∧ z.target=k <;> simp [hz])
  ext z
  simp

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_degree_tail` -/

section

/-! # Summing physical Hermite degrees at logarithmic total tree cost

Allocate a geometrically decreasing radius to each homogeneous part.
The total cost estimate charges the exponential moment constant to the
actual degree of a nonzero term, independent of the witness cutoff. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative

private theorem geometric_mass (s : Finset ℕ) : ∑ n∈s,(1/2:ℝ)^n ≤ 2 := by
  apply le_trans _ (sum_geometric_two_le (s.sup id+1))
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))

private theorem degree_price {q N : ℕ} (hq : 0< q) {E H r : ℝ}
    (hE : 0≤ E) (hH : 0≤ H) (hr : 0< r) (hroom : (64*(q:ℝ))^N≤ H) :
    (((8*(q:ℝ))^N*E)/(r*(1/2:ℝ)^(N+1))^2)^q ≤
      (4*E*H/r^2)^q*(1/2:ℝ)^N := by
  have he : (((8*(q:ℝ))^N*E)/(r*(1/2:ℝ)^(N+1))^2) =
      (4*E/r^2)*((64*(q:ℝ))^N*(1/2:ℝ)^N) := by
    have hs : ((1/2:ℝ)^(N+1))^2=(1/4:ℝ)^N*(1/4) := by
      rw [pow_succ (1/2:ℝ),mul_pow,←pow_mul,Nat.mul_comm N 2,pow_mul]
      norm_num
    have hn : (64*(q:ℝ))^N*(1/2:ℝ)^N=(32*q)^N := by
      rw [←mul_pow]; congr 1; ring
    have hm : (32*(q:ℝ))^N*(1/4:ℝ)^N=(8*q)^N := by
      rw [←mul_pow]; congr 1; ring
    rw [mul_pow r,hs,hn,←hm]
    field_simp
  rw [he]
  have ha : (4*E/r^2)*((64*(q:ℝ))^N*(1/2:ℝ)^N)≤(4*E*H/r^2)*(1/2:ℝ)^N :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroom (by positivity)) (by positivity)).trans_eq (by ring)
  apply (pow_le_pow_left₀ (by positivity) ha q).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl : (1/2:ℝ)^N≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  exact (pow_le_pow_of_le_one (by positivity) hl (show 1≤ q from hq)).trans_eq (pow_one _)

/-- If each degree has squared Frobenius energy at most E and its
(64q)^degree is at most H, their full signed sum meets this operator tail. -/
theorem tail_of_homogeneous_parts {d m q : ℕ} (hd : 0< d) (hq : 0< q)
    (I : Finset ℕ) (A : ℕ → (Fin m → Fin d → ℝ) → Mat d) {E H r : ℝ}
    (hE : 0≤ E) (hH : 0≤ H) (hr : 0< r)
    (hdegree : ∀ n∈I,HomogeneousMatrix n (A n))
    (henergy : ∀ n∈I,(∫ v,frobInner (A n v) (A n v) ∂gaussianSample d m) ≤ E)
    (hroom : ∀ n∈I,(64*(q:ℝ))^n≤ H) :
    gaussianSample d m {v | r<‖∑ n∈I,A n v‖} ≤ ENNReal.ofReal (2*(4*E*H/r^2)^q) := by
  let B n := {v : Fin m → Fin d → ℝ | r*(1/2:ℝ)^(n+1) < ‖A n v‖}
  have he n (hn : n∈I) : gaussianSample d m (B n) ≤ ENNReal.ofReal ((4*E*H/r^2)^q*(1/2:ℝ)^n) :=
    (homogeneous_matrix_tail hd (A n) (hdegree n hn) q (by positivity) (henergy n hn)).trans
      (ENNReal.ofReal_le_ofReal (degree_price hq hE hH hr (hroom n hn)))
  have hrad : (∑ n∈I,r*(1/2:ℝ)^(n+1))≤ r := by
    simp only [pow_succ,←Finset.mul_sum,←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (geometric_mass I) (by norm_num)) hr.le).trans_eq (by ring)
  apply (measure_mono (t:=⋃ n∈I,B n) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro v hv
    by_contra hh
    have hg n (hn : n∈I) : ‖A n v‖≤ r*(1/2:ℝ)^(n+1) := le_of_not_gt
      (fun h => hh (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨hn,h⟩⟩))
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((norm_sum_le ..).trans ((Finset.sum_le_sum hg).trans hrad))
  · apply (Finset.sum_le_sum he).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (geometric_mass I) (by positivity)).trans_eq (mul_comm _ _))

/-- Apply the homogeneous bound to the original amplitudes with an
arbitrary deterministic mask satisfying the total-cost test. -/
theorem lowCost_glue_tail {d m q : ℕ} (hd : 0< d) (hq : 0< q) {f : DerivationTree →₀ ℝ}
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (j : Fin 3)
    {E H r : ℝ} (hE : 0≤ E) (hH : 0≤ H) (hr : 0< r)
    (hroom : ∀ z,P z → glueOverlap z ∧ (64*(q:ℝ))^(4*(z.1.val.cost+z.2.1.val.cost))≤ H)
    (henergy : ∀ n,let A := glueSector f a (fun z => P z ∧ indexDegree (glueIndex z j)=n) j
      (∫ v,frobInner (A v) (A v) ∂gaussianSample d m) ≤ E) :
    gaussianSample d m {v | r<‖glueSector f a P j v‖} ≤ ENNReal.ofReal (2*(4*E*H/r^2)^q) := by
  let deg := fun z : PairRecord f d m => indexDegree (glueIndex z j)
  let I := (Finset.univ.filter P).image deg
  let A n := glueSector f a (fun z => P z ∧ deg z=n) j
  have he v : glueSector f a P j v=∑ n∈I,A n v := by
    ext i k
    simp only [A,glueSector,Matrix.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : P z ∧ z.source=i ∧ z.target=k
    · have hi : deg z∈I := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩)
      rw [ite_eq_left h,Finset.sum_eq_single_of_mem (deg z) hi]
      · simp [h.1,h.2]
      · exact fun n _ hn => ite_eq_right (fun hh => hn hh.1.2.symm)
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun n _ => by exact ite_eq_right (fun hh => h ⟨hh.1.1,hh.2⟩)).symm
  simp_rw [he]
  apply tail_of_homogeneous_parts hd hq I A hE hH hr (fun n _ =>
    glueSector_homogeneous a _ j (fun _ h => h.2)) (fun n _ => henergy n)
  intro n hn
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
  have hh := hroom z (Finset.mem_filter.mp hz).2
  apply le_trans _ hh.2
  apply pow_le_pow_right₀ (by
    have hb : (1:ℝ)≤ q := by exact_mod_cast hq
    linarith)
  have hdg := glueIndex_degree z hh.1 j
  have hj := j.isLt
  change indexDegree (glueIndex z j)≤_
  omega

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_logarithmic` -/

section

/-! # Calibrated glue tails through logarithmic total tree cost

The contracted two-row energy pays for a fixed logarithmic cost range even
at the square-root radius. At a positive exponent slack the quadratic
one-row energy also pays for logarithmically growing costs. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

def glueCostFits {d m : ℕ} {f : DerivationTree →₀ ℝ} (q : ℕ) (α : ℝ)
    (z : PairRecord f d m) : Prop :=
  (64*(q:ℝ))^(4*(z.1.val.cost+z.2.1.val.cost)) ≤ (d:ℝ)^α

abbrev LogCostGlueTail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
    (H : ℕ) (j : Fin 3) (q : ℕ) (α η L B : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → (glueOverlap z ∧ H≤ rowRepeats z.2.2) ∧ glueCostFits q α z) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖glueSector f a P j v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^2))

private theorem logCost_tail_of_energy {ε : ℝ} {hε : 0<ε} {hu : ε<1/2} {m : ℕ → ℕ}
    {b : ℕ → ℕ → ℝ} {H e q : ℕ} {j : Fin 3} {α η L B : ℝ} (hq : 0< q)
    (hL : 0< L) (hB : 0< B) (hexp : 3≤((e:ℝ)-α-1+2*η)*q)
    (henergy : CalibratedGlueEnergy hε hu m b H j e) : LogCostGlueTail hε hu m b H j q α η L B := by
  obtain ⟨C,hC,henergy⟩ := henergy
  let K := 4*C*L^2
  filter_upwards [henergy,tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*K^q*B),
    eventually_ge_atTop (1:ℕ)] with d henergy hbig hd f a P ha hP
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/L
  have hr : 0< r := by dsimp [r]; positivity
  apply (lowCost_glue_tail (by omega : 0< d) hq a P j (by positivity : 0≤ C/(d:ℝ)^e)
    (Real.rpow_nonneg hd0.le α) hr (fun z hz => ⟨(hP z hz).1.1,(hP z hz).2⟩)
    (fun n => henergy a _ ha (fun z hz => (hP z hz.1).1))).trans
  apply ENNReal.ofReal_le_ofReal
  let β := (e:ℝ)-α-1+2*η
  have he : (4*(C/(d:ℝ)^e)*(d:ℝ)^α/r^2)=K/(d:ℝ)^β := by
    have hp : (d:ℝ)^α*(d:ℝ)^β = (d:ℝ)^e*((d:ℝ)^(-(1/2:ℝ)+η))^2 := by
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast (d:ℝ) e,
        ←Real.rpow_add hd0,←Real.rpow_add hd0]
      congr 1
      dsimp [β]
      ring
    have ht : (d:ℝ)^α / ((d:ℝ)^e*((d:ℝ)^(-(1/2:ℝ)+η))^2) = 1/(d:ℝ)^β :=
      (div_eq_div_iff (by positivity) (by positivity)).mpr (hp.trans (one_mul _).symm)
    calc _ = K*((d:ℝ)^α / ((d:ℝ)^e*((d:ℝ)^(-(1/2:ℝ)+η))^2)) := by
           dsimp only [r,K]
           rw [div_pow]
           field_simp
         _ = _ := by rw [ht]; ring
  rw [he,div_pow,←Real.rpow_mul_natCast hd0.le,←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hc : (d:ℝ)^3≤(d:ℝ)^(β*q) := by
    rw [←Real.rpow_ofNat (d:ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hd1 hexp
  have hb : 2*K^q*B≤(d:ℝ) := hbig
  nlinarith only [hc,mul_le_mul_of_nonneg_right hb (sq_nonneg (d:ℝ))]

/-- Two shared rows pay a fixed multiple of log d in total tree cost. -/
theorem calibrated_contracted_log_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0≤η) (hL : 0< L) (hB : 0< B) : LogCostGlueTail hε hu m b 2 0 4 (1/4) η L B :=
  logCost_tail_of_energy (by decide) hL hB (by push_cast; linarith)
    (calibrated_contracted_two_energy hε hu hs fam)

/-- Moment order used to cover the one-row quadratic field at slack η. -/
noncomputable def glueMomentOrder (η : ℝ) : ℕ := ⌈3/η⌉₊+1

/-- At every positive slack a growing logarithmic range of quadratic
glue costs meets the inverse-square failure budget. -/
theorem calibrated_quadratic_log_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) : LogCostGlueTail hε hu m b 1 2 (glueMomentOrder η) η η L B := by
  apply logCost_tail_of_energy (Nat.succ_pos _) hL hB _ (calibrated_quadratic_one_energy hε hu hs fam)
  have hc := (div_le_iff₀ hη).mp (Nat.le_ceil (3/η))
  simp only [Nat.cast_succ]
  nlinarith

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_cost_range` -/

section

/-! # A logarithmic total-cost interval beyond the old individual cutoff

For ε between one eighth and one quarter, the terminal root estimate with
slack ε/8 covers every total tree cost up to floor(ε log d / 600). This
extends even past twice the old per-tree cutoff. The result compares cost
predicates and does not require a nonzero coefficient at each cost. -/

open Filter Topology
open scoped Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ShortCollision

private theorem log_moment_base (q : ℕ) (hq : 0< q) (hQ : q≤12000) : Real.log (64*(q:ℝ))≤14 := by
  have hb : (0:ℝ)<64*(q:ℝ) := by positivity
  have h : 64*(q:ℝ)≤(2:ℝ)^20 := by
    have hq' : (q:ℝ)≤12000 := by exact_mod_cast hQ
    norm_num
    linarith
  have H := Real.log_le_log hb h
  rw [Real.log_pow] at H
  norm_num at H
  linarith only [H,Real.log_two_lt_d9]

/-- The least integral moment order strictly above the required real
threshold lies in the range covered by the base estimate. -/
theorem single_root_minimum_order_le {ε : ℝ} (hε : 1/8≤ε) :
    let x := 16/((3*(ε/8)/4)/8)
    x<((⌊x⌋₊+1:ℕ):ℝ) ∧ ⌊x⌋₊+1≤12000 ∧ ∀ q : ℕ,x<(q:ℝ) → ⌊x⌋₊+1≤ q := by
  intro x
  have he : 0<ε := by linarith only [hε]
  have hx : 0≤ x := by dsimp [x]; positivity
  have hX : x≤11999 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hε]
  refine ⟨by simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one x,?_,?_⟩
  · have H : (⌊x⌋₊:ℝ)≤11999 := (Nat.floor_le hx).trans hX
    exact Nat.succ_le_succ (by exact_mod_cast H)
  · intro q hq
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp ((Nat.floor_le hx).trans_lt hq))

/-- Every positive order up to 12000 admits the indicated logarithmic
range. Within the calibrated interval this includes the minimum allowed
order and, at ε=1/4, the explicit choice q=6000. -/
theorem single_root_cost_range {ε : ℝ} (hε : 1/8≤ε) :
    ∀ᶠ d : ℕ in atTop, let T := markedTreeCutoff (ε/16) d
      let R := ⌊ε*Real.log d/600⌋₊
      5*T+2≤2*R ∧ 2*T+1< R ∧
        ∀ q k : ℕ,0< q → q≤12000 → k≤ R → (64*(q:ℝ))^(4*k)≤(d:ℝ)^(3*(ε/8)/4) := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 192000,
    eventually_ge_atTop (1:ℕ)] with d hlog hd T R
  have he : 0<ε := by linarith only [hε]
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hlog' : 192000≤ Real.log d := hlog
  have h0 : 0≤ Real.log d := by linarith only [hlog']
  have hx : 24000≤ε*Real.log d := by
    nlinarith only [mul_le_mul hε hlog' (by norm_num : (0:ℝ)≤192000) he.le]
  have hT : (T:ℝ)≤((ε/16)/100)*Real.log d := Nat.floor_le (by positivity)
  have hR : ε*Real.log d/600<(R:ℝ)+1 := Nat.lt_floor_add_one _
  have hR' : (R:ℝ)≤ε*Real.log d/600 := Nat.floor_le (by positivity)
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 5*(T:ℝ)+2≤2*(R:ℝ) by linarith only [hT,hR,hx])
  · exact_mod_cast (show 2*(T:ℝ)+1<(R:ℝ) by linarith only [hT,hR,hx])
  · intro q k hq hQ hk
    rw [←Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hd0 _),Real.log_pow,Real.log_rpow hd0]
    have hdeg := mul_le_mul_of_nonneg_left (log_moment_base q hq hQ) (by positivity : (0:ℝ)≤(4*k:ℕ))
    have hk' : (k:ℝ)≤ε*Real.log d/600 := (Nat.cast_le.mpr hk).trans hR'
    push_cast at hdeg ⊢
    nlinarith only [hdeg,hk',mul_nonneg he.le h0]

/-- At ε=1/4 an explicit non-minimal order 6000 meets the probability
requirement, and the criterion includes pairs with both numerical costs
above the previous cutoff. Every labeled record of such a total cost
satisfies the actual `glueCostFits` predicate. -/
theorem quarter_single_root_cost_witness :
    16/((3*((1/4:ℝ)/8)/4)/8)<(6000:ℝ) ∧
    ∀ᶠ d : ℕ in atTop, let T := markedTreeCutoff ((1/4)/16) d
      ∃ a b : ℕ, T< a ∧ T< b ∧ a+b=⌊Real.log d/2400⌋₊ ∧ 5*T+2≤2*(a+b) ∧
        (64*(6000:ℝ))^(4*(a+b))≤(d:ℝ)^(3/128:ℝ) ∧
        ∀ {m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m),
          z.1.val.cost+z.2.1.val.cost=a+b → glueCostFits 6000 (3/128) z := by
  refine ⟨by norm_num,?_⟩
  filter_upwards [single_root_cost_range (ε:=1/4) (by norm_num)] with d h T
  let R := ⌊Real.log d/2400⌋₊
  have hr : ⌊(1/4:ℝ)*Real.log d/600⌋₊=R := by dsimp [R]; congr 1; ring
  rw [hr] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  let a := T+1
  let b := R-a
  have hab : a+b=R := by dsimp [a,b]; omega
  have hh := h₃ 6000 R (by decide) (by decide) le_rfl
  have hw : (64*(6000:ℝ))^(4*R)≤(d:ℝ)^(3/128:ℝ) := by norm_num only [Nat.cast_ofNat,div_div] at hh ⊢; convert hh using 2
  refine ⟨a,b,by dsimp [a]; omega,by dsimp [a,b]; omega,hab,hab ▸ h₁,hab ▸ hw,?_⟩
  intro m f z hz
  unfold glueCostFits
  simpa only [hz,hab,Nat.cast_ofNat] using hw

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_cost_tail` -/

section

/-! # Operator control from spare tree-cost moments

For two contracted shared rows, imposing a minimum tree cost `T` gives
operator radius proportional to `T^(-1/2)` at inverse-square failure
probability. For three shared rows the operator radius is proportional
to the inverse dimension at the same failure probability. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_contracted_two_large_cost_tail {ε B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hB : 0< B) :
    ∃ K : ℝ, 0< K ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      0< T → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ 2≤ rowRepeats z.2.2 ∧ T ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
      gaussianSample d (m d) {v | K/Real.sqrt T<‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨C,hC,h⟩ := calibrated_contracted_two_cost_energy hε hu hs fam
  let K := Real.sqrt (1+B*C)
  have hK : 0< K := by dsimp [K]; positivity
  have hKsq : K^2=1+B*C := Real.sq_sqrt (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with d he hd f T a P hT ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have he' := he T a P hT ha hp
  rw [pow_one] at he'
  apply (glueSector_tail_of_energy f a P 0 (div_pos hK (Real.sqrt_pos.mpr hT)) he').trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,hKsq,Real.sq_sqrt hT.le,div_div_eq_mul_div]
  field_simp (disch := positivity)
  nlinarith only [mul_nonneg (sq_nonneg (d:ℝ)) hT.le]

theorem calibrated_contracted_three_inverse_tail {ε B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hB : 0< B) :
    ∃ K : ℝ, 0< K ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ 3≤ rowRepeats z.2.2) →
      gaussianSample d (m d) {v | K/(d:ℝ)<‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨C,hC,h⟩ := calibrated_contracted_three_energy_fourth hε hu hs fam
  let K := Real.sqrt (1+B*C)
  have hK : 0< K := by dsimp [K]; positivity
  have hKsq : K^2=1+B*C := Real.sq_sqrt (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with d he hd f a P ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  apply (glueSector_tail_of_energy f a P 0 (div_pos hK hd0) (he a P ha hp)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,hKsq,div_div_eq_mul_div]
  field_simp (disch := positivity)
  nlinarith only [pow_nonneg hd0.le 4]

private theorem two_row_cost_failed {d m : ℕ} {f : DerivationTree →₀ ℝ} (hd : 0< d)
    (z : PairRecord f d m) (h : ¬glueCostFits 4 (1/4) z) :
    Real.log d/(32*Real.log 256) ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have he := Real.log_lt_log (Real.rpow_pos_of_pos hd0 (1/4:ℝ)) (lt_of_not_ge h)
  rw [Real.log_rpow hd0,Real.log_pow] at he
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at he
  have h₁ : (z.1.val.cost:ℝ) ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) := le_max_left _ _
  have h₂ : (z.2.1.val.cost:ℝ) ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) := le_max_right _ _
  have hl := Real.log_pos (by norm_num : (1:ℝ)<256)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [he,mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hl.le]

/-- For the actual two-row residual cutoff, the unresolved sector has norm
at most a constant times `1 / sqrt(log d)` at inverse-square probability. -/
theorem calibrated_contracted_two_log_remainder {ε B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hB : 0< B) :
    ∃ K : ℝ, 0< K ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ 2≤ rowRepeats z.2.2 ∧ ¬glueCostFits 4 (1/4) z) →
      gaussianSample d (m d) {v | K/Real.sqrt (Real.log d)<‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨K,hK,h⟩ := calibrated_contracted_two_large_cost_tail hε hu hs fam hB
  have hc : 0<32*Real.log 256 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨K*Real.sqrt (32*Real.log 256),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with d hd h2 f a P ha hp
  have hd' : 0< d := by omega
  have hl := Real.log_pos (show (1:ℝ)< d by exact_mod_cast h2)
  have he := hd (Real.log d/(32*Real.log 256)) a P (div_pos hl hc) ha
    (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1,two_row_cost_failed hd' z (hp z hz).2.2⟩)
  simpa only [Real.sqrt_div hl.le,div_div_eq_mul_div] using he

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_contracted` -/

section

/-! # Orthogonal Fourier branches at an isolated shared unit cell

The quadratic term from an isolated unit-cell product has ordinary row
degrees zero, four, or eight. Its constant contraction gives the shared
row degree six, and this is its only row of degree six. The contraction
row can therefore be recovered from the Fourier array. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {d m : ℕ} {t u : DerivationTree}

private def rowTotal (F : FourierIndex d m) (s : Fin m) : ℕ := ∑ c,(F s c).val

/-- The two trees share just this positive unit cell. They may have other
rows and columns in common. -/
def sharedUnitAt (L : CactusPair t u d m) (r : Fin m) (c : Fin d) : Prop :=
  leftIndex L r c=1 ∧ rightIndex L r c=1 ∧
    ∀ s b,(s,b)≠(r,c) → leftIndex L s b=0 ∨ rightIndex L s b=0

private theorem contracted_row_iff (L : CactusPair t u d m) {r c} (h : sharedUnitAt L r c) (s : Fin m) :
    (∑ b,(replaceCell (pairIndex L) r c 0 s b).val)=6 ↔ s=r :=
  contracted_row_degree_six_iff L r c h.1 h.2.1 h.2.2 s

private theorem leading_row_ne (L : CactusPair t u d m) {r c} (h : sharedUnitAt L r c) (s : Fin m) :
    rowTotal (replaceCell (pairIndex L) r c 2) s ≠ 6 := by
  have he (b) : (replaceCell (pairIndex L) r c 2 s b).val =
      (leftIndex L s b).val+(rightIndex L s b).val := by
    by_cases e : (s,b)=(r,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp [replaceCell,h.1,h.2.1]
    · rcases h.2.2 s b e with h0|h0
      · simp [replaceCell,e,pairIndex,h0]
      · simp [replaceCell,e,pairIndex,h0]
        split_ifs with g <;> simp_all
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => he b)
  rw [Finset.sum_add_distrib,show (∑ b,(leftIndex L s b).val)=_ from placed_row_degree t L.leftSquare L.leftCircle s,
    show (∑ b,(rightIndex L s b).val)=_ from placed_row_degree u L.rightSquare L.rightCircle s] at H
  change (∑ b,(replaceCell (pairIndex L) r c 2 s b).val)≠6
  rw [H]
  split_ifs <;> decide

/-- All constant contractions are orthogonal to all cell-disjoint terms. -/
theorem contracted_orthogonal_disjoint (L : CactusPair t u d m) {r c} (h : sharedUnitAt L r c)
    {t' u' : DerivationTree} (M : CactusPair t' u' d m) (hM : cellsDisjoint M) :
    (∫ v,coordinateHermite (replaceCell (pairIndex L) r c 0) v*M.weight v ∂gaussianSample d m)=0 := by
  simp_rw [weight_eq_pairHermite M hM]
  apply coordinateHermite_orthogonal
  intro he
  have H := (contracted_row_iff L h r).2 rfl
  rw [he,pairIndex_row_degree M hM] at H
  split_ifs at H <;> omega

/-- The quadratic and constant terms of any two single-cell expansions
are orthogonal, including when the physical overlap locations differ. -/
theorem contracted_orthogonal_leading (L : CactusPair t u d m) {r c} (h : sharedUnitAt L r c)
    {t' u' : DerivationTree} (M : CactusPair t' u' d m) {s b} (hM : sharedUnitAt M s b) :
    (∫ v,coordinateHermite (replaceCell (pairIndex L) r c 0) v*
      coordinateHermite (replaceCell (pairIndex M) s b 2) v ∂gaussianSample d m)=0 := by
  apply coordinateHermite_orthogonal
  intro he
  apply leading_row_ne M hM r
  rw [←he]
  exact (contracted_row_iff L h r).2 rfl

/-- Two contracted terms with different physical contraction rows are orthogonal. -/
theorem contracted_orthogonal_rows (L : CactusPair t u d m) {r c} (h : sharedUnitAt L r c)
    {t' u' : DerivationTree} (M : CactusPair t' u' d m) {s b} (hM : sharedUnitAt M s b) (hrs : r≠s) :
    (∫ v,coordinateHermite (replaceCell (pairIndex L) r c 0) v*
      coordinateHermite (replaceCell (pairIndex M) s b 0) v ∂gaussianSample d m)=0 := by
  apply coordinateHermite_orthogonal
  intro he
  apply hrs ((contracted_row_iff M hM r).1 _)
  rw [←he]
  exact (contracted_row_iff L h r).2 rfl

private noncomputable def branchTerm (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3)
    (z : PairRecord f d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if h : glueOverlap z then if terminalNonback z ∧ z.source=i ∧ z.target=j then
    terminalAmplitude (d:=d) ε f z.1 z.2.1 * coordinateHermite (glueBranch z h n) v else 0 else 0

private theorem branchTerm_poly (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3)
    (z : PairRecord f d m) (i j : Fin d) : IsPolyFn (branchTerm ε f n z i j) := by
  unfold branchTerm
  split_ifs <;> first | exact (coordinateHermite_isPolyFn _).smul _ | exact IsPolyFn.const _

private theorem branchField_poly (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => glueBranchField ε f n v i j) :=
  IsPolyFn.sum _ (fun z _ => branchTerm_poly ε f n z i j)

/-- The full signed contraction field is orthogonal entry by entry to the
full quadratic field, including entries with distinct external coordinates. -/
theorem glue_branch_fields_orthogonal (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j a b : Fin d) :
    (∫ v,glueBranchField ε f 0 v i j * glueBranchField ε f 2 v a b ∂gaussianSample d m)=0 := by
  let A (z : PairRecord f d m) := branchTerm ε f 0 z i j
  let B (z : PairRecord f d m) := branchTerm ε f 2 z a b
  have hint (z y) : Integrable (fun v => A z v*B y v) (gaussianSample d m) :=
    ((branchTerm_poly ε f 0 z i j).mul (branchTerm_poly ε f 2 y a b)).integrable
  have hterm (z y) : (∫ v,A z v * B y v ∂gaussianSample d m)=0 := by
    dsimp only [A,B,branchTerm]
    split_ifs with hz ha hy hb
    all_goals first | simp only [zero_mul,mul_zero,integral_zero] | skip
    obtain ⟨hl,hr,haway⟩ := overlapRow_spec z hz
    obtain ⟨hl',hr',haway'⟩ := overlapRow_spec y hy
    let α := terminalAmplitude (d:=d) ε f z.1 z.2.1
    let β := terminalAmplitude (d:=d) ε f y.1 y.2.1
    let X := coordinateHermite (glueBranch z hz 0)
    let Y := coordinateHermite (glueBranch y hy 2)
    change (∫ v,(α*X v)*(β*Y v) ∂gaussianSample d m)=0
    simp_rw [show ∀ v,(α*X v)*(β*Y v)=(α*β)*(X v*Y v) from fun v => by ring]
    have he : (∫ v,X v*Y v ∂gaussianSample d m)=0 :=
      contracted_orthogonal_leading _ ⟨hl,hr,haway⟩ _ ⟨hl',hr',haway'⟩
    rw [integral_const_mul,he,mul_zero]
  change (∫ v, (∑ z,A z v)*(∑ y,B y v) ∂gaussianSample d m)=0
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => hint z y))]
  apply Finset.sum_eq_zero
  intro y _
  rw [integral_finsetSum _ (fun z _ => hint z y)]
  exact Finset.sum_eq_zero fun z _ => hterm z y

/-- Squared entry energy of the original signed one-cell overlap field.
The coefficient d⁻² belongs to its contracted branch. -/
theorem glue_expansion_entry_energy (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    let A := fun v : Fin m → Fin d → ℝ => glueBranchField ε f 2 v i j
    let B := fun v : Fin m → Fin d → ℝ => glueBranchField ε f 0 v i j
    (∫ v,(A v + (1/(d:ℝ))*B v)^2 ∂gaussianSample d m) =
      (∫ v,A v^2 ∂gaussianSample d m)+(1/(d:ℝ))^2*(∫ v,B v^2 ∂gaussianSample d m) := by
  intro A B
  let c := (1/(d:ℝ))
  have hA : IsPolyFn A := branchField_poly ε f 2 i j
  have hB : IsPolyFn B := branchField_poly ε f 0 i j
  have he (v) : (A v+c*B v)^2 = A v^2+c^2*B v^2+(2*c)*(B v*A v) := by ring
  change (∫ v,(A v+c*B v)^2 ∂gaussianSample d m)=_
  simp_rw [he]
  rw [integral_add ((hA.pow 2).add ((hB.pow 2).smul (c^2))).integrable
    (((hB.mul hA).smul (2*c)).integrable),integral_add (hA.pow 2).integrable ((hB.pow 2).smul (c^2)).integrable,
    integral_const_mul,integral_const_mul,show (∫ v,B v*A v ∂gaussianSample d m)=0 from glue_branch_fields_orthogonal _ _ _ _ _ _,
    mul_zero,add_zero]

end EllipsoidFitting.Roadmap.FirstFluctuation

end
