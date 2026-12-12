import graph.polynomial.horizon
import Mathlib.NumberTheory.Harmonic.Bounds
import roadmap.critical
import roadmap.critical_glue_block_sampling
import roadmap.critical_nonback_deficit_mass
import graph.polynomial.horizontal.chain

/-!
# Critical remainder first centering

This module collects the following parts, each in its own section:

- `critical_propagator`: The first-collision propagator on the thickened spectral edge
- `critical_collision_harmonic`: Harmonic accumulation of the signed horizontal collisions
- `critical_remainder_first_centering`: The separator cost of centering in the minimum-deficit collision
-/

/-! ## `critical_propagator` -/

section

/-! # The first-collision propagator on the thickened spectral edge

An edge kernel of order `j` costs `O(j)`. The limiting ReLU coefficients therefore contribute
a harmonic sum. Multiplying the total approximation error by the largest order costs `O(1)`.
-/

open Polynomial Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph.ProperRecursion
open private relu_nonlinear_weighted_abs activation_relu_l1_error from graph.polynomial.horizon

/-- The polynomial multiplying the first collision after summing all nonlinear activation modes. -/
noncomputable def firstCollisionPropagator (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val),
    Polynomial.C (activationCoefficients K j.val) * varianceChebyshev 1 (j.val-2)

private theorem reciprocal_modes (D : ℕ) (J : Finset (Fin (D+1)))
    (hJ : ∀ j ∈ J, 2 ≤ j.val) :
    ∑ j ∈ J, (j.val : ℝ)⁻¹ ≤ 1 + Real.log D := by
  have hsub : J.image Fin.val ⊆ Finset.Icc 1 D := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by have := hJ j hj; omega, Nat.le_of_lt_succ j.isLt⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he)] at h
  apply h.trans
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log D

/-- Only the reference coefficients contribute a growing term to the first weighted mass. -/
theorem activation_first_weighted_abs (K : ℕ) :
    let D := 12*K+2
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val),
      (j.val : ℝ) * |activationCoefficients K j.val|) ≤ 540000 + 8*(1+Real.log D) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let err (j : Fin (D+1)) := |activationCoefficients K j.val - chebCoeff outerF j.val|
  have hjJ : ∀ j ∈ J, 2 ≤ j.val := fun _ hj => (Finset.mem_filter.mp hj).2
  have hsum := activation_relu_l1_error K J hjJ
  change (∑ j ∈ J, err j)*(2*(K : ℝ)+1) ≤ 90000 at hsum
  change (∑ j ∈ J, (j.val : ℝ) * |activationCoefficients K j.val|) ≤ _
  calc
    _ ≤ ∑ j ∈ J, (6*(2*(K:ℝ)+1)*err j + 8*(j.val : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 := hjJ j hj
      have hj0 : 0 < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val by omega)
      have hju : (j.val : ℝ) ≤ 6*(2*(K:ℝ)+1) := by
        have hle : j.val ≤ 12*K+2 := Nat.le_of_lt_succ j.isLt
        exact_mod_cast (by omega : j.val ≤ 6*(2*K+1))
      have hcoef := relu_nonlinear_weighted_abs hj2
      have hrelu : (j.val : ℝ) * |chebCoeff outerF j.val| ≤ 8*(j.val : ℝ)⁻¹ := by
        rw [←div_eq_mul_inv, le_div_iff₀ hj0]
        convert hcoef using 1; ring
      have ha : |activationCoefficients K j.val| ≤ err j + |chebCoeff outerF j.val| := by
        simpa only [err,sub_add_cancel] using abs_add_le
          (activationCoefficients K j.val - chebCoeff outerF j.val) (chebCoeff outerF j.val)
      apply (mul_le_mul_of_nonneg_left ha hj0.le).trans
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hju (abs_nonneg _)) hrelu
    _ = 6*((∑ j ∈ J, err j)*(2*(K:ℝ)+1)) + 8*(∑ j ∈ J, (j.val : ℝ)⁻¹) := by
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum]; ring
    _ ≤ _ := by linarith only [hsum,reciprocal_modes D J hjJ]

/-- The first signed polynomial has a logarithmic upper bound on the full enlarged edge. -/
theorem firstCollisionPropagator_log (K : ℕ) {τ x : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hscale : ((12*K+2 : ℕ) : ℝ)^2 * τ ≤ 1) (hx : |x| ≤ 2 + τ) :
    |(firstCollisionPropagator K).eval x| ≤ Real.exp 2 * (540000 + 8*(1+Real.log (12*K+2 : ℕ))) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  have hDs : (D : ℝ) * Real.sqrt τ ≤ 1 := by
    have hsq : ((D : ℝ)*Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow,Real.sq_sqrt hτ]
    nlinarith [sq_nonneg ((D : ℝ)*Real.sqrt τ-1)]
  unfold firstCollisionPropagator
  rw [Polynomial.eval_finsetSum]
  simp only [eval_mul,eval_C]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ J, Real.exp 2*((j.val : ℝ)*|activationCoefficients K j.val|) := by
      apply Finset.sum_le_sum
      intro j hj
      have hn : j.val-2 ≤ D := by have := j.isLt; omega
      have hc := abs_varianceChebyshev_eval_le 1 (by norm_num) (j.val-2)
        (R := 1+τ/2) (x := x) (by linarith) (by rw [Real.sqrt_one]; linarith)
      simp only [Real.sqrt_one,one_mul] at hc
      have hns := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : ((j.val-2:ℕ):ℝ) ≤ D)
        (Real.sqrt_nonneg τ)
      have hp : chebRatio (1+τ/2)^(j.val-2) ≤ Real.exp 2 :=
        (chebRatio_edge_pow_le_exp hτ hτ1 (j.val-2)).trans (Real.exp_le_exp.mpr (by linarith))
      have hj' : (((j.val-2:ℕ) : ℝ)+1) ≤ j.val := by
        exact_mod_cast (show j.val-2+1 ≤ j.val by have := (Finset.mem_filter.mp hj).2; omega)
      rw [abs_mul]
      have hratio0 : 0 ≤ chebRatio (1+τ/2) := zero_le_one.trans (one_le_chebRatio (by linarith))
      have hkernel := hc.trans (mul_le_mul hj' hp (pow_nonneg hratio0 _) (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (activation_first_weighted_abs K) (Real.exp_nonneg _)

/-- Any polynomially bounded cutoff with `12K+2 ≤ 26d` has subpower propagation on the
thin edge. Both the additive constant and the logarithm are absorbed for every positive `t`. -/
theorem eventually_propagator_subpower {t : ℝ} (ht : 0 < t) : ∀ᶠ d : ℕ in atTop,
    ∀ K : ℕ, (12*K+2 : ℕ) ≤ 26*d → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ((12*K+2 : ℕ) : ℝ)^2 * τ ≤ 1 →
    ∀ x : ℝ, |x| ≤ 2+τ → |(firstCollisionPropagator K).eval x| ≤ (d : ℝ)^t := by
  let A := Real.exp 2 * (540000 + 8*(1+Real.log 26))
  have hlog := (isLittleO_log_rpow_atTop ht).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hconst.eventually_ge_atTop (2*A), hlog.bound (inv_pos.mpr
    (show 0 < 16*Real.exp 2 by positivity)), eventually_ge_atTop (1 : ℕ)] with d ha hl hd
  intro K hD τ hτ hu hscale x hx
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  change 2*A ≤ (d : ℝ)^t at ha
  change ‖Real.log (d : ℝ)‖ ≤ (16*Real.exp 2)⁻¹ * ‖(d : ℝ)^t‖ at hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hd1), Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),
    ← div_eq_inv_mul] at hl
  have hh := (le_div_iff₀ (by positivity : 0 < 16*Real.exp 2)).mp hl
  apply (firstCollisionPropagator_log K hτ hu hscale hx).trans
  have hD' := Real.log_le_log (by positivity : 0 < ((12*K+2 : ℕ) : ℝ))
    (show ((12*K+2 : ℕ) : ℝ) ≤ 26*(d : ℝ) by exact_mod_cast hD)
  rw [Real.log_mul (by norm_num) hd0.ne'] at hD'
  dsimp only [A] at ha
  nlinarith only [ha, hh, mul_le_mul_of_nonneg_left hD' (Real.exp_nonneg 2)]

end EllipsoidFitting.Roadmap

end

/-! ## `critical_collision_harmonic` -/

section

/-! # Harmonic accumulation of the signed horizontal collisions

The operator factor at collision location `s` is bounded by `4 exp(2)/(s+1)`
on the enlarged spectral interval. The sum of these weights through degree
`12K+2` is logarithmic. The first collision has a uniform constant gain.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof

private theorem critical_scale {K : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) : ((12*K+2:ℕ):ℝ)*Real.sqrt τ ≤ 1 := by
  have h : (((12*K+2:ℕ):ℝ)*Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow,Real.sq_sqrt hτ]
  exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp h)

/-- The inverse-order bound for each propagator persists across a spectral
edge of inverse-square width. -/
theorem collisionPropagator_decay_edge (K s : ℕ) {τ x : ℝ} (hτ : 0 ≤ τ)
    (hu : τ ≤ 1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x| ≤ 2+τ) :
    |(collisionPropagator K s).eval x| ≤ 4*Real.exp 2 / ((s:ℝ)+1) := by
  have h := polynomial_bound_critical_edge_of_scale (collisionPropagator K s) (12*K+2)
    (collisionPropagator_degree_le K s) (S:=1) (by norm_num) (by positivity)
    hτ hu (critical_scale hτ hscale) (fun _ hy => collisionPropagator_decay K s (abs_le.mp hy)) hx
  simpa only [mul_one,div_mul_eq_mul_div] using h

/-- The operator norm of the signed higher-level collision sum is bounded by
the individual collision norms with inverse-order weights. -/
theorem laterCollisionSum_weighted_bound {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hW : QFBound (evaluate v f) (2+τ)) :
    ‖laterCollisionSum K f v‖ ≤ 4*Real.exp 2 *
      ∑ s ∈ Finset.Ico 2 (12*K+2), ‖semicircleCollision f s v‖ / ((s:ℝ)+1) := by
  rw [laterCollisionSum_by_location,Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hp := norm_aeval_le_of_QFBound hW (collisionPropagator K s)
    (show 0 ≤ 4*Real.exp 2 / ((s:ℝ)+1) by positivity)
    (fun _ hx => collisionPropagator_decay_edge K s hτ hu hscale (abs_le.mpr hx))
  apply (norm_mul_le _ _).trans
  rw [←mul_div_assoc,←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

/-- A common bound `r` for all later collisions accumulates at a cost of at
most `4 exp(2) (1 + log(12K+2))`. -/
theorem laterCollisionSum_harmonic_bound {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ r : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hW : QFBound (evaluate v f) (2+τ))
    (hE : ∀ s ∈ Finset.Ico 2 (12*K+2), ‖semicircleCollision f s v‖ ≤ r) :
    ‖laterCollisionSum K f v‖ ≤ (4*Real.exp 2)*(1+Real.log (12*K+2 : ℕ))*r := by
  let D := 12*K+2
  have hsub : Finset.Ico 2 D ⊆ Finset.Icc 1 D := by
    intro s hs; have h := Finset.mem_Ico.mp hs; exact Finset.mem_Icc.mpr ⟨by omega,h.2.le⟩
  have hsum : ∑ s ∈ Finset.Ico 2 D, (s:ℝ)⁻¹ ≤ 1+Real.log D := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => inv_nonneg.mpr (Nat.cast_nonneg s))).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log D
  have hcross (s : ℕ) (hs : s ∈ Finset.Ico 2 D) :
      ‖semicircleCollision f s v‖ / ((s:ℝ)+1) ≤ (s:ℝ)⁻¹*r := by
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0< s by have := Finset.mem_Ico.mp hs; omega)
    rw [div_eq_mul_inv,mul_comm _ r]
    exact mul_le_mul (hE s hs) (inv_anti₀ hs0 (by linarith)) (by positivity) hr
  have h := Finset.sum_le_sum hcross
  rw [←Finset.sum_mul] at h
  rw [mul_assoc]
  exact (laterCollisionSum_weighted_bound K f v hτ hu hscale hW).trans
    (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hsum hr)) (by positivity))

/-- The first collision uses the same signed polynomial at location one. -/
theorem firstCollisionPropagator_eq_location (K : ℕ) :
    firstCollisionPropagator K = collisionPropagator K 1 := by
  let D := 12*K+2
  let F (j : ℕ) := C (activationCoefficients K j)*varianceChebyshev 1 (j-2)
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), F j.val) = _
  rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun j => if 2 ≤ j then F j else 0),← Finset.sum_filter]
  have he : (Finset.range (D+1)).filter (fun j => 2 ≤ j) = Finset.Ico 2 (D+1) := by
    ext j; simp [Finset.mem_Ico,and_comm]
  rw [he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show j-1-1=j-2 by omega]

/-- The first propagator itself is bounded uniformly in the activation degree,
including the enlarged edge. -/
theorem firstCollisionPropagator_edge (K : ℕ) {τ x : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x| ≤ 2+τ) :
    |(firstCollisionPropagator K).eval x| ≤ Real.exp 2 := by
  rw [firstCollisionPropagator_eq_location]
  have h := polynomial_bound_critical_edge_of_scale (collisionPropagator K 1) (12*K+2)
    (collisionPropagator_degree_le K 1) (S:=1) (by norm_num) zero_lt_one
    hτ hu (critical_scale hτ hscale) (fun y hy => by
      have hsq := collisionPropagator_sum_sq_le K {1} (abs_le.mp hy)
      rw [Finset.sum_singleton] at hsq
      exact (sq_le_one_iff_abs_le_one _).mp hsq) hx
  simpa using h

end EllipsoidFitting.Roadmap

end

/-! ## `critical_remainder_first_centering` -/

section

/-! # The separator cost of centering in the minimum-deficit collision

A centered backtracking copy must send a Wick slot outside its matched
head pair. The row containing that slot appears in both heads and a third
block. Distinct centered copies use disjoint pairs of appearances.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin HorizontalChainMoments

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

open private localRow mapRow mapRow_covers mapRow_block from graph.polynomial.horizontal.chain

private def atPos {c n : ℕ} (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) : Fin (c*(n+2)) :=
  finProdFinEquiv (i,orientedPairPosition (flip i) j)

private theorem atPos_inj {c n : ℕ} {flip : Fin c → Bool} {i i' : Fin c} {j j' : Fin (n+2)}
    (h : atPos flip i j = atPos flip i' j') : i=i' ∧ j=j' := by
  have hpair := finProdFinEquiv.injective h
  have hi : i=i' := congrArg Prod.fst hpair
  subst i'
  refine ⟨rfl,?_⟩
  have hj : orientedPairPosition (flip i) j = orientedPairPosition (flip i) j' := congrArg Prod.snd hpair
  cases hflip : flip i <;> simpa [orientedPairPosition,hflip] using hj

private theorem class_mem_of_map {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (p : TraceOverlapPattern (Shapes ts)) (i : Fin c)
    (u : localRow ts flip i) :
    atPos flip i u.1 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square (mapRow ts flip i u)) :=
  (mem_appearanceBlocks_iff ..).mpr ⟨mapRow ts flip i u,mapRow_block ts flip i u,rfl⟩

/-- Both heads of a centered copy contain the row of any one of their slots. -/
private theorem centered_head_pair_rows {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {flip centered : Fin c → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (i : Fin c) (hi : centered i = true)
    (a : SquareOccurrence (Shapes ts))
    (ha : a.1=atPos flip i 0 ∨ a.1=atPos flip i 1) :
    atPos flip i 0 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a) ∧
    atPos flip i 1 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square a) := by
  have hback := (h i).2
  simp only [hi,ite_true] at hback
  obtain ⟨e,he,_⟩ := hback
  obtain ⟨i',⟨j,b⟩,rfl⟩ := mapRow_covers ts flip a
  rw [mapRow_block] at ha
  change atPos flip i' j = _ ∨ atPos flip i' j = _ at ha
  rcases ha with ha | ha
  · obtain ⟨rfl,rfl⟩ := atPos_inj ha
    have hclass := Quotient.sound (he b)
    refine ⟨class_mem_of_map ts flip p i' ⟨0,b⟩,?_⟩
    rw [hclass]
    exact class_mem_of_map ts flip p i' ⟨1,e.square b⟩
  · obtain ⟨rfl,rfl⟩ := atPos_inj ha
    have hclass := (Quotient.sound (he (e.square.symm b))).trans
      (congrArg (fun z => Quotient.mk p.square (mapRow ts flip i' ⟨1,z⟩)) (e.square.apply_symm_apply b))
    refine ⟨?_,class_mem_of_map ts flip p i' ⟨1,b⟩⟩
    rw [←hclass]
    exact class_mem_of_map ts flip p i' ⟨0,e.square.symm b⟩

private theorem centered_exceptional_row {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {flip centered : Fin c → Bool} {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (h : recoveredPatternSector ts centered flip p)
    (hs : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (i : Fin c) (hi : centered i=true) :
    ∃ z ∈ exceptionalSquares p, atPos (n:=n) flip i 0 ∈ appearanceBlocks p.square Sigma.fst z ∧
      atPos (n:=n) flip i 1 ∈ appearanceBlocks p.square Sigma.fst z := by
  obtain ⟨a,ha,hc₀,hc₁⟩ := oriented_centered_pair_crossing_slot W centered flip hs i hi
  let z := Quotient.mk p.square (slotSquare ts a)
  let F := appearanceBlocks p.square Sigma.fst z
  obtain ⟨h₀,h₁⟩ := centered_head_pair_rows h i hi (slotSquare ts a) ha
  have hx : (W.mate a).1.1 ∈ F := (mem_appearanceBlocks_iff ..).mpr
    ⟨slotSquare ts (W.mate a),rfl,W.mate_square_class a⟩
  have h01 : atPos (n:=n) flip i 0 ≠ atPos (n:=n) flip i 1 := by
    intro e
    have hv := congrArg Fin.val (atPos_inj e).2
    change 0=1 at hv
    omega
  have hsub : {atPos (n:=n) flip i 0, atPos (n:=n) flip i 1, (W.mate a).1.1} ⊆ F :=
    Finset.insert_subset h₀ (Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr hx))
  have hcard := Finset.card_le_card hsub
  change (W.mate a).1.1 ≠ atPos (n:=n) flip i 0 at hc₀
  change (W.mate a).1.1 ≠ atPos (n:=n) flip i 1 at hc₁
  simp [h01,Ne.symm hc₀,Ne.symm hc₁] at hcard
  exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard⟩,h₀,h₁⟩

/-- Every centered copy costs a unit of the square-appearance excess. A circle
separator cannot pay that cost. -/
theorem centered_copies_le_square_separators {c n d : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {flip centered : Fin c → Bool} {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (h : recoveredPatternSector ts centered flip p)
    (hs : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (hp : overlapMoment d p ≠ 0)
    (hsat : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    (Finset.univ.filter fun i => centered i = true).card ≤ (squareSeparatorBlocks p).card := by
  classical
  let I := Finset.univ.filter fun i => centered i = true
  have ex (i : I) := centered_exceptional_row W h hs i.val (Finset.mem_filter.mp i.property).2
  let g (i : I) := (ex i).choose
  let U (z : Quotient p.square) := Finset.univ.filter fun i : I => g i = z
  have hsum : (∑ z ∈ exceptionalSquares p, (U z).card) = I.card := by
    have hh := Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=exceptionalSquares p) (g:=g)
      (fun i _ => (ex i).choose_spec.1) (fun _ => (1:ℕ))
    simpa only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_coe,U] using hh
  have bound (z : Quotient p.square) (hz : z ∈ exceptionalSquares p) :
      (U z).card ≤ (appearanceBlocks p.square Sigma.fst z).card - 2 := by
    let G := appearanceBlocks p.square Sigma.fst z
    let embed (u : U z × Bool) : Fin (c*(n+2)) := atPos flip u.1.val.val (if u.2 then 1 else 0)
    have hmem (u : U z × Bool) : embed u ∈ G := by
      have hb := (ex u.1.val).choose_spec.2
      change atPos flip u.1.val.val 0 ∈ appearanceBlocks p.square Sigma.fst (g u.1.val) ∧
        atPos flip u.1.val.val 1 ∈ appearanceBlocks p.square Sigma.fst (g u.1.val) at hb
      rw [(Finset.mem_filter.mp u.1.property).2] at hb
      rcases u with ⟨u,b⟩
      cases b <;> first | exact hb.1 | exact hb.2
    let inj (u : U z × Bool) : G := ⟨embed u,hmem u⟩
    have hi : Function.Injective inj := by
      rintro ⟨u,b⟩ ⟨v,e⟩ he
      have hh := atPos_inj (congrArg Subtype.val he)
      have huv : u=v := Subtype.ext (Subtype.ext hh.1)
      subst v
      congr 1
      have hb := congrArg Fin.val hh.2
      cases b <;> cases e <;> first | rfl | exact False.elim (by contradiction)
    have hcard := Fintype.card_le_of_injective inj hi
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at hcard
    have h3 : 3 ≤ G.card := (Finset.mem_filter.mp hz).2
    change (U z).card ≤ G.card-2
    omega
  change I.card ≤ _
  rw [←hsum]
  apply (Finset.sum_le_sum bound).trans
  have hb := exceptional_square_appearance_excess_le_middle_occurrences p
  rw [middle_rows_eq_separator_roots ts p hp hsat,rootRowSupport_card] at hb
  exact hb

open private circleMap_block from graph.polynomial.horizontal.chain

private theorem circle_mem_of_map {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (p : TraceOverlapPattern (Shapes ts)) (i : Fin c)
    (u : HorizontalCopyCircle ts flip i) :
    atPos flip i u.1 ∈ appearanceBlocks p.circle Sigma.fst
      (Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i,u⟩)) :=
  (mem_appearanceBlocks_iff ..).mpr ⟨_,circleMap_block ts flip i u,rfl⟩

private theorem centered_head_pair_circles {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {flip centered : Fin c → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (i : Fin c) (hi : centered i = true)
    (a : CircleOccurrence (Shapes ts))
    (ha : a.1=atPos flip i 0 ∨ a.1=atPos flip i 1) :
    atPos flip i 0 ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle a) ∧
    atPos flip i 1 ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle a) := by
  have hback := (h i).2
  simp only [hi,ite_true] at hback
  obtain ⟨e,_,he⟩ := hback
  obtain ⟨⟨i',⟨j,b⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective a
  rw [circleMap_block] at ha
  change atPos flip i' j = _ ∨ atPos flip i' j = _ at ha
  rcases ha with ha | ha
  · obtain ⟨rfl,rfl⟩ := atPos_inj ha
    have hclass := Quotient.sound (he b)
    refine ⟨circle_mem_of_map ts flip p i' ⟨0,b⟩,?_⟩
    have hm := circle_mem_of_map ts flip p i' ⟨1,e.circle b⟩
    exact hclass.symm ▸ hm
  · obtain ⟨rfl,rfl⟩ := atPos_inj ha
    have hclass := (Quotient.sound (he (e.circle.symm b))).trans
      (congrArg (fun z => Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i',⟨1,z⟩⟩)) (e.circle.apply_symm_apply b))
    have hm := circle_mem_of_map ts flip p i' ⟨0,e.circle.symm b⟩
    exact ⟨hclass ▸ hm,circle_mem_of_map ts flip p i' ⟨1,b⟩⟩

/-- At the first location the two heads exhaust the entire centered copy. A
middle block in that copy has a middle boundary circle, with its second
occurrence provided by the other head. -/
private theorem centered_first_step_has_circle {q : ℕ} {ts : Fin (2*q*(0+2)) → DerivationTree}
    {centered flip : Fin (2*q) → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (i : Fin (2*q)) (hi : centered i = true)
    (t : Fin (2*q*(0+2))) (ht : referenceRectangularCopy q 0 t = i) (hs : MiddleBlockStep p t) :
    (middleCircles p t).Nonempty := by
  let lo : Fin (2*q*(0+2)) := finProdFinEquiv (i,(0 : Fin 2))
  let hi' : Fin (2*q*(0+2)) := finProdFinEquiv (i,(1 : Fin 2))
  have hlt : lo < hi' := by change 0+2*i.val < 1+2*i.val; omega
  have hpair : t=lo ∨ t=hi' := by
    obtain ⟨⟨i',j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change (finProdFinEquiv.symm (finProdFinEquiv (i',j))).1 = i at ht
    rw [Equiv.symm_apply_apply] at ht
    change i'=i at ht
    subst i'
    fin_cases j <;> simp [lo,hi']
  have hcir (a : CircleOccurrence (Shapes ts)) (ha : a.1=t) :
      lo ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle a) ∧
      hi' ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle a) := by
    let P := appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle a)
    have ha' : a.1 = lo ∨ a.1 = hi' := hpair.imp (ha.trans ·) (ha.trans ·)
    have hr : a.1=atPos (n:=0) flip i 0 ∨ a.1=atPos (n:=0) flip i 1 := by
      cases hf : flip i
      · simpa [atPos,orientedPairPosition,hf,lo,hi'] using ha'
      · simpa [atPos,orientedPairPosition,hf,lo,hi'] using ha'.symm
    have hh := centered_head_pair_circles h i hi a hr
    cases hf : flip i
    · simpa [atPos,orientedPairPosition,hf,lo,hi'] using hh
    · simpa [atPos,orientedPairPosition,hf,lo,hi'] using hh.symm
  have hboundary := S_boundary_circle_past_future ts p t hs
  rcases hpair with rfl | rfl
  · let x : CircleOccurrence (Shapes ts) := ⟨lo,(Shapes ts lo).left⟩
    have hl := Finset.le_max' _ _ (hcir x rfl).2
    exact ⟨x.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hboundary.1,hlt.trans_le hl⟩⟩
  · let x : CircleOccurrence (Shapes ts) := ⟨hi',(Shapes ts hi').right⟩
    have hl := Finset.min'_le _ _ (hcir x rfl).1
    exact ⟨x.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.trans_lt hlt,hboundary.2⟩⟩

/-- At level one the number of centered copies is bounded independently
by both the number of square separators and the number of circle separators. -/
theorem first_centered_count_both {q d m : ℕ} (hd : 0< d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    let u := (Finset.univ.filter fun i => C i = true).card
    let r := (squareSeparatorBlocks X.pattern).card
    u ≤ r ∧ u+r ≤ 2*q := by
  classical
  obtain ⟨_,hs,hgap,_⟩ := minimum_survivor_geometry hd C X hterm hz
  have hsat : (middleStepCount X.pattern : ℤ) = 2*dimensionDeficit X.trees X.pattern := by
    rw [hs,hz]; push_cast; ring
  dsimp only [signedCollisionTerm] at hterm
  split_ifs at hterm with hh
  case neg => exact (hterm rfl).elim
  refine ⟨centered_copies_le_square_separators X.witness hh.1 hh.2
    (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness) hsat,?_⟩
  let I := Finset.univ.filter fun i => C i = true
  let M := Finset.univ.filter (MiddleBlockStep X.pattern)
  let R := squareSeparatorBlocks X.pattern
  let step (i : I) := (hgap i.val).exists.choose
  have hstep (i : I) : referenceRectangularCopy q 0 (step i) = i.val ∧ MiddleBlockStep X.pattern (step i) :=
    (hgap i.val).exists.choose_spec
  have hsub : R ⊆ M := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  have hmem (i : I) : step i ∈ M \ R := by
    have hci := centered_first_step_has_circle hh.1 i.val (Finset.mem_filter.mp i.property).2
      (step i) (hstep i).1 (hstep i).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hstep i).2⟩,
      fun hr => (Finset.card_pos.mpr hci).ne' (Finset.mem_filter.mp hr).2.2⟩
  let get (i : I) : ↥(M \ R) := ⟨step i,hmem i⟩
  have hinj : Function.Injective get := by
    intro i j h
    exact Subtype.ext ((hstep i).1.symm.trans ((congrArg (referenceRectangularCopy q 0)
      (congrArg Subtype.val h)).trans (hstep j).1))
  have hb := Fintype.card_le_of_injective get hinj
  simp only [Fintype.card_coe,Finset.card_sdiff_of_subset hsub] at hb
  change M.card = 2*q at hs
  change I.card+R.card ≤ 2*q
  have hr := Finset.card_le_card hsub
  omega

open private sectorSurvives from roadmap.critical_minimum_deficit

/-- The signed combinatorial contribution of one centering choice to a first-level fiber. -/
noncomputable def firstSectorCoefficient (f : DerivationTree →₀ ℝ) (q : ℕ) (a : ℕ × ℕ)
    (C : Fin (2*q) → Bool) : ℝ :=
  ∑ X ∈ Finset.univ.filter (fun X : SupportedOriginalWickInput f (2*q*(0+2)) => minimumFiberIndex X = a),
    if dimensionDeficit X.trees X.pattern = (q : ℤ) ∧ middleStepCount X.pattern = 2*q ∧ sectorSurvives C X
    then ∏ i, f (X.trees i) else 0

private theorem exists_sample_for_sector {q n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) (hs : sectorSurvives C X) :
    ∃ d m : ℕ, 0< d ∧ signedCollisionTerm d m C X ≠ 0 := by
  let d := Nat.card (Quotient X.pattern.circle)+1
  let m := Nat.card (Quotient X.pattern.square)
  have hd : 0< d := Nat.succ_pos _
  have hsqr : 0 < ((m.descFactorial (Nat.card (Quotient X.pattern.square)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (le_refl m)
  have hcir : 0 < ((d.descFactorial (Nat.card (Quotient X.pattern.circle)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_succ _)
  have hlabel : 0 < actualWickLabelFactor X.trees d m X.pattern := by
    unfold actualWickLabelFactor
    exact mul_pos (mul_pos hsqr hcir) (pow_pos (inv_pos.mpr (by exact_mod_cast hd)) _)
  refine ⟨d,m,hd,?_⟩
  dsimp only [signedCollisionTerm]
  split_ifs with h
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (X.1 i).property) hlabel.ne'
  · exact (h hs).elim

/-- This entire family has zero signed mass at every cost, including long trees. -/
theorem firstSectorCoefficient_eq_zero {q : ℕ} (f : DerivationTree →₀ ℝ) (a : ℕ × ℕ)
    (C : Fin (2*q) → Bool)
    (h : let u := (Finset.univ.filter fun i => C i = true).card
         a.2 < u ∨ 2*q < u + a.2) :
    firstSectorCoefficient f q a C = 0 := by
  unfold firstSectorCoefficient
  apply Finset.sum_eq_zero
  intro X hX
  split_ifs with hterm
  · obtain ⟨d,m,hd,hne⟩ := exists_sample_for_sector C X hterm.2.2
    have hb := first_centered_count_both hd C X hne hterm.1
    have hr : (squareSeparatorBlocks X.pattern).card = a.2 :=
      congrArg Prod.snd (Finset.mem_filter.mp hX).2
    dsimp only at hb h
    rw [hr] at hb
    omega
  · rfl

/-- Only the sectors with at most min(r,2q-r) centered copies contribute to
the first-level minimum-deficit coefficient at any total tree cost. -/
theorem first_minimum_fiber_eq_allowed_sectors (f : DerivationTree →₀ ℝ) (q : ℕ) (a : ℕ × ℕ) :
    minimumFiberCoefficient f 0 q a =
      ∑ C ∈ Finset.univ.filter (fun C : Fin (2*q) → Bool =>
        let u := (Finset.univ.filter fun i => C i = true).card
        u ≤ a.2 ∧ u+a.2 ≤ 2*q), firstSectorCoefficient f q a C := by
  change (∑ C, firstSectorCoefficient f q a C) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  split_ifs with h
  · rfl
  · apply firstSectorCoefficient_eq_zero
    dsimp only at h ⊢
    omega

/-- For either extreme r=0 or r=2q the coefficient consists of the single
uncentered sector. -/
theorem first_extreme_fiber_eq_uncentered (f : DerivationTree →₀ ℝ) (q : ℕ) (a : ℕ × ℕ)
    (hext : a.2=0 ∨ a.2=2*q) :
    minimumFiberCoefficient f 0 q a = firstSectorCoefficient f q a (fun _ => false) := by
  change (∑ C, firstSectorCoefficient f q a C) = _
  apply Finset.sum_eq_single
  · intro C _ hC
    have hex : ∃ i, C i = true := by
      by_contra! hn
      apply hC
      funext i
      cases h : C i <;> simp_all
    obtain ⟨i,hi⟩ := hex
    have hp : 0 < (Finset.univ.filter fun j => C j = true).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact firstSectorCoefficient_eq_zero f a C (by dsimp only; omega)
  · simp


private theorem uncentered_sector_iff {q : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f (2*q*(0+2))) :
    sectorSurvives (fun _ => false) X ↔
      recoveredPatternSector X.trees (fun _ => false) (alternatingFlip q) X.pattern := by
  simp [sectorSurvives,uniformBlockMarks]

/-- Admissible overlap patterns in the circle-only first-level fiber of a fixed word. -/
noncomputable def firstCirclePatterns (q : ℕ) (ts : Fin (2*q*(0+2)) → DerivationTree) :
    Finset (TraceOverlapPattern (Shapes ts)) :=
  Finset.univ.filter fun p => (squareSeparatorBlocks p).card = 0 ∧
    dimensionDeficit ts p = (q : ℤ) ∧ middleStepCount p = 2*q ∧
    recoveredPatternSector ts (fun _ => false) (alternatingFlip q) p ∧ Nonempty (OverlapWickWitness p)

/-- Circle-only words with an odd total leaf count do not occur. For each
admissible pattern the Wick multiplicity is two to the number of leaf pairs. -/
theorem first_circle_pattern_leaf_pairs {q : ℕ} {ts : Fin (2*q*(0+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (h : p ∈ firstCirclePatterns q ts) :
    Even (∑ i, (ts i).leafCount) ∧
      Nat.card (OverlapWickWitness p) = 2^((∑ i, (ts i).leafCount)/2) := by
  obtain ⟨hc,hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp h).2
  have hsat : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p := by
    rw [hm,hz]; push_cast; ring
  have hcount := circle_only_wick_count ts (overlapMoment_ne_zero_of_witness ts Nat.one_pos p W) W hsat hc
  let L := ∑ i, (ts i).leafCount
  change _ = 2^L at hcount
  have hfact := congrArg (fun n : ℕ => n.factorization 2) hcount
  simp only [Nat.factorization_pow,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two,mul_one] at hfact
  have hdiv : 2*(L/2)=L := by omega
  refine ⟨⟨L/2,by omega⟩,?_⟩
  change _ = 2^(L/2)
  calc
    _ = (2^L).sqrt := by rw [← hcount,Nat.sqrt_eq']
    _ = 2^(L/2) := by
      conv_lhs => rw [← hdiv,mul_comm, pow_mul,Nat.sqrt_eq']

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Exact signed coefficient of the circle-only fiber at every total cost.
Each supported tree word contributes its signed coefficient times a pattern
count and a Wick multiplicity determined entirely by its leaf count. -/
theorem first_circle_fiber_eq_pattern_count (f : DerivationTree →₀ ℝ) (q R : ℕ) :
    minimumFiberCoefficient f 0 q (R,0) =
      ∑ w : Fin (2*q*(0+2)) → f.support,
        if (∑ i, (w i).val.cost) = R then
          ((firstCirclePatterns q (fun i => (w i).val)).card : ℝ) *
            ((2^((∑ i, (w i).val.leafCount)/2) : ℕ) : ℝ) * ∏ i, f (w i).val
        else 0 := by
  classical
  rw [first_extreme_fiber_eq_uncentered f q (R,0) (Or.inl rfl)]
  unfold firstSectorCoefficient
  rw [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sigma]
  let ts := fun i => (w i).val
  by_cases hR : (∑ i, (ts i).cost) = R
  · rw [ite_eq_left hR]
    let wt : ℝ := ((2^((∑ i, (ts i).leafCount)/2) : ℕ) : ℝ) * ∏ i, f (ts i)
    have hc0 : ((firstCirclePatterns q ts).card : ℝ) * wt =
        ∑ _p ∈ firstCirclePatterns q ts, wt := by simp
    rw [mul_assoc ((firstCirclePatterns q ts).card : ℝ),hc0]
    unfold firstCirclePatterns
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hre (W : OverlapWickWitness p) := uncentered_sector_iff (f:=f) (q:=q) ⟨w,⟨p,W⟩⟩
    change (∑ W : OverlapWickWitness p,
      if ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card) = (R,0) then
        if dimensionDeficit ts p = (q:ℤ) ∧ middleStepCount p = 2*q ∧
          sectorSurvives (fun _ => false) (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f (2*q*(0+2))) then
          ∏ i, f (ts i) else 0 else 0) =
      if (squareSeparatorBlocks p).card = 0 ∧ dimensionDeficit ts p = (q:ℤ) ∧
        middleStepCount p = 2*q ∧ recoveredPatternSector ts (fun _ => false) (alternatingFlip q) p ∧
        Nonempty (OverlapWickWitness p) then wt else 0
    change ∀ W : OverlapWickWitness p, _ ↔ recoveredPatternSector ts (fun _ => false) (alternatingFlip q) p at hre
    by_cases h : (squareSeparatorBlocks p).card = 0 ∧ dimensionDeficit ts p = (q : ℤ) ∧
        middleStepCount p = 2*q ∧ recoveredPatternSector ts (fun _ => false) (alternatingFlip q) p ∧
        Nonempty (OverlapWickWitness p)
    · obtain ⟨hc,hz,hm,hs,⟨W⟩⟩ := h
      have hmem : p ∈ firstCirclePatterns q ts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hz,hm,hs,⟨W⟩⟩
      have hc' := (first_circle_pattern_leaf_pairs hmem).2
      rw [Nat.card_eq_fintype_card] at hc'
      simp [hR,hc,hz,hm,hs,hre,wt,show Nonempty (OverlapWickWitness p) from ⟨W⟩]
      exact Or.inl (by exact_mod_cast hc')
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro W _
      split_ifs with he hg
      · exact (h ⟨congrArg Prod.snd he,hg.1,hg.2.1,(hre W).mp hg.2.2,⟨W⟩⟩).elim
      all_goals rfl
  · rw [ite_eq_right hR]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro W _
    exact ite_eq_right (fun h => hR (congrArg Prod.fst h))

end EllipsoidFitting.Roadmap.ShortCollision

end
