import graph.projected.identity
import graph.wishart.projected_identity_event
import graph.offdiag.gram.actual.mp_window
import graph.original.estimates_budgets
import model.invariance
import graph.polynomial.finite_forcing
import roadmap.critical_remainder_first_centering

/-!
# Finite forcing energy

This module collects the following parts, each in its own section:

- `angular_projection`: The projected identity via the trace-free Gram matrix
- `finite_forcing_energy`: Size-weighted energy of finite-label forcing
-/

/-! ## `angular_projection` -/

section

/-! # The projected identity via the trace-free Gram matrix

Removing the trace from each lifted sample leaves a matrix whose response to the
sample norms has trace zero. Its contribution to the projected identity is multiplied
by the reciprocal of the rank-one feedback scale. The Wishart bound on the residual
trace controls this factor by `4096 / d`.
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting.Roadmap.AngularProjection

open EllipsoidFitting.Graph EllipsoidFitting.Graph.GramRankOne EllipsoidFitting.Graph.ProjectedIdentityFeedback

variable {d m : ℕ}

/-- Trace-free lift of the trace-free Gram inverse applied to the sample norms. -/
noncomputable def angularResponse (v : Fin m → Fin d → ℝ) : Mat d :=
  liftMap v ((traceFreeGram v)⁻¹ *ᵥ sampleNormVector v) -
    (identityRankOneResponse v / (d : ℝ)) • (1 : Mat d)

/-- The response is a weighted sum of the same trace-free features whose Gram matrix is inverted. -/
theorem angularResponse_eq_sum (v : Fin m → Fin d → ℝ) :
    angularResponse v = ∑ i, ((traceFreeGram v)⁻¹ *ᵥ sampleNormVector v) i • traceFreeRankOne v i := by
  let w := (traceFreeGram v)⁻¹ *ᵥ sampleNormVector v
  have hn (i : Fin m) : sampleNormVector v i = v i ⬝ᵥ v i := by
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  change liftMap v w - ((sampleNormVector v ⬝ᵥ w) / d) • 1 = ∑ i, w i • traceFreeRankOne v i
  simp only [traceFreeRankOne, smul_sub, Finset.sum_sub_distrib, liftMap_apply, smul_smul,
    ← Finset.sum_smul]
  congr 2
  unfold dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn]
  unfold dotProduct
  ring

theorem trace_angularResponse (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (angularResponse v).trace = 0 := by
  rw [angularResponse, Matrix.trace_sub, trace_liftMap_eq_sampleNorm_dot hd, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]
  exact sub_self _

/-- Sherman–Morrison separates the scalar identity from the trace-free response. -/
theorem projectedIdentity_eq (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hT : IsUnit (traceFreeGram v).det) :
    projPerp v 1 = (identityFeedbackScale v)⁻¹ • (1 - angularResponse v) := by
  have hs := identityFeedbackScale_smul_gramInverse_sampleNorm hd v hT
  have hscale : identityFeedbackScale v ≠ 0 :=
    (zero_lt_one.trans_le (identityFeedbackScale_ge_one hd v)).ne'
  have hm : identityFeedbackScale v • projPerp v 1 = 1 - angularResponse v := by
    rw [projPerp_apply, projS_apply, ← sampleNormVector_eq_constraint_one, smul_sub,
      ← map_smul, hs, angularResponse, identityFeedbackScale, add_smul, one_smul]
    abel
  rw [← hm, smul_smul, inv_mul_cancel₀ hscale, one_smul]

theorem trace_projectedIdentity (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hT : IsUnit (traceFreeGram v).det) :
    (projPerp v 1).trace = (identityFeedbackScale v)⁻¹ * d := by
  rw [projectedIdentity_eq hd v hT, Matrix.trace_smul, Matrix.trace_sub,
    trace_angularResponse hd, Matrix.trace_one, Fintype.card_fin, sub_zero, smul_eq_mul]

/-- On the Wishart event, a bound on the angular response gives a bound on the
projected identity with a factor of `4096 / d`. -/
theorem projectedIdentity_bound (hd : d ≠ 0) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ)
    (hT : IsUnit (traceFreeGram v).det) (hW : WishartProjection.wishartStatistic v ≤ 4096)
    {R : ℝ} (hR : 0 ≤ R) (hZ : QFBound (angularResponse v) R) :
    QFBound (projPerp v 1) (4096 / (d : ℝ) * (1 + R)) := by
  have hM := (gramMatrix_inv_eq_rankOne hd v hT).1
  have hnorm := (WishartProjection.frob_projected_identity_le_wishartStatistic hm v hM).trans hW
  have hpy := frobInner_projS_one_one v hM
  rw [frobInner_one_right] at hpy
  have htrace : (projPerp v 1).trace ≤ 4096 := by
    rw [projPerp_apply, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    linarith
  rw [trace_projectedIdentity hd v hT] at htrace
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hs := (le_div_iff₀ hdpos).mpr htrace
  have hpos := zero_lt_one.trans_le (identityFeedbackScale_ge_one hd v)
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one, fun x => ?_⟩
    rw [Matrix.one_mulVec, one_mul, abs_of_nonneg (by simpa using dotProduct_star_self_nonneg x)]
  rw [projectedIdentity_eq hd v hT]
  apply ((hI.sub hZ).smul _).mono
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_mul_of_nonneg_right hs (by linarith)

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `finite_forcing_energy` -/

section

/-! # Size-weighted energy of finite-label forcing

The child-word calculation retains the second moment of the child cost.
A uniform maximum over all words would charge every child at the size cutoff. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.FiniteForcing
open Quantitative EllipsoidFitting.Graph ProperRecursion VerticalLongFiniteCoefficients
  HorizontalMPEvolution OriginalEstimatesProof VerticalTailVariance
open private Word wordFrame level_poly from graph.polynomial.finite_forcing

/-- The retained squared coefficient measure, weighted by a child's squared cost. -/
noncomputable def costMoment (γ : ℝ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^2

/-- For a subprobability child law, the square of the total cost of an ordered
word of length `j` costs at most `j²` times the second child moment. -/
theorem word_cost_energy {α : Type*} [Fintype α] (j : ℕ) (q c : α → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hm : ∑ x, q x ≤ 1) :
    ∑ w : Fin j → α, (∏ i, q (w i)) * (∑ i, c (w i))^2 ≤
      (j:ℝ)^2 * ∑ t, q t * c t ^ 2 := by
  classical
  have hM : 0 ≤ ∑ t, q t * c t^2 := Finset.sum_nonneg (fun t _ => mul_nonneg (hq t) (sq_nonneg _))
  have hslot (i : Fin j) :
      ∑ w : Fin j → α, (∏ l, q (w l))*c (w i)^2 ≤ ∑ t, q t*c t^2 := by
    let F := fun (l : Fin j) t => q t * (if l=i then c t^2 else 1)
    have he (w : Fin j → α) : ∏ l, F l (w l) = (∏ l, q (w l))*c (w i)^2 := by
      simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    simp_rw [←he]
    rw [←Fintype.prod_sum]
    rw [←Finset.mul_prod_erase Finset.univ (fun l => ∑ t, F l t) (Finset.mem_univ i)]
    simp only [F,ite_true]
    apply mul_le_of_le_one_right hM
    apply Finset.prod_le_one₀
    · intro l _
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hq _) (by split <;> positivity))
    · intro l hl
      simpa only [ite_eq_right (Finset.ne_of_mem_erase hl),mul_one] using hm
  calc
    _ ≤ ∑ w : Fin j → α, (∏ i, q (w i)) * ((j:ℝ) * ∑ i, c (w i)^2) := by
      apply Finset.sum_le_sum
      intro w _
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun i _ => hq _))
      simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j)) (fun _ => (1:ℝ)) (fun i => c (w i))
    _ = (j:ℝ)*∑ i, ∑ w : Fin j → α, (∏ l, q (w l))*c (w i)^2 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (j:ℝ)*∑ _ : Fin j, ∑ t, q t*c t^2 := by gcongr with i; exact hslot i
    _ = _ := by simp [pow_two,mul_assoc]

/-- Native and stemmed horizontal words retain their individual squared weights
after Gaussian integration. -/
theorem weighted_word_energy {d m : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (j : ℕ) (hj : 2 ≤ j)
    (p : Option ℕ) (w : FramedShape → ℝ) :
    let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w (properHorizontalChain f j)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (2*d)*∑ a : Fin j → f.support, (∏ i, γ^(a i).val.cost * (f (a i).val)^2) * (w (wordFrame a))^2 := by
  intro X
  let c := fun a : Word f j => ∏ i, f (a i).val
  let H := properHorizontalChain f j
  have he (v : Fin m → Fin d → ℝ) (i k : Fin d) :
      X v i k = ∑ a : Word f j, (c a * w (wordFrame a)) *
        (frameOf p (wordFrame a)).toShape.matrix v i k := by
    simp only [X,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,c,wordFrame,mul_assoc]
  have hi (i k : Fin d) := ((level_poly (m:=m) p w H i k).pow 2).integrable
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have henergy : (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (X v i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => hi i k)
  rw [henergy,←div_le_div_iff_of_pos_right hd']
  have hcancel (Z : ℝ) : 2*d*Z/(d:ℝ) = Z*2 := by field_simp
  rw [hcancel,Finset.sum_mul]
  simp_rw [he]
  cases p with
  | none =>
    apply (TerminalChain.arbitrary_word_second_moment hd hγ hcal f hf (by omega : 0 < j)
      (fun a => c a*w (wordFrame a))).trans_eq
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_pow_eq_pow_sum,c]
    ring
  | some n =>
    let tree := fun a : Word f j => DerivationTree.node n (List.ofFn fun i => (a i).val)
    have hinj : Function.Injective tree := by
      intro a b h
      have ht := List.ofFn_injective (DerivationTree.node.inj h).2
      exact funext fun i => Subtype.ext (congrFun ht i)
    have hp (a : Word f j) : Cactus.Proper (tree a) := by
      apply Cactus.Proper.branch
      · simpa only [List.length_ofFn] using hj
      · intro t ht
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact hf _ (a i).property
    have ht (a : Word f j) : Cactus.encode (tree a)=frameOf (some n) (wordFrame a) :=
      encode_assembled_nonempty f n j (by omega) a
    have hc (a : Word f j) : (tree a).cost = (n+1) + ∑ i,(a i).val.cost := by
      simp [tree,DerivationTree.cost_node,List.map_ofFn,List.sum_ofFn,Function.comp_def]; omega
    simp_rw [←ht]
    apply (Cactus.family_second_moment_le Finset.univ (fun a => c a*w (wordFrame a))
      tree d m hd hγ hcal (fun a _ => ?_)).trans
    · apply Finset.sum_le_sum
      intro a _
      rw [hc,pow_add,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_pow_eq_pow_sum]
      have h1 := pow_le_one₀ hγ hu (n:=n+1)
      dsimp [c]
      nlinarith only [mul_nonneg (show 0 ≤ 2-γ^(n+1) by linarith) (show 0 ≤ γ^(∑ i, (a i).val.cost)*(∏ i, f (a i).val)^2*(w (wordFrame a))^2 by positivity)]
    · rw [←Finset.sum_mul]
      convert Cactus.proper_family_iso_count (tree a) tree hinj hp using 2
      apply Finset.sum_congr rfl
      intro b _
      exact BipartiteShape.Iso.card_comm _ _


/-- Adding a fixed cost to each child increases its second moment by at most twice
the sum of the original moment and the square of the added cost. -/
private theorem shifted_cost_moment {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ)
    (hm : orderedMass γ f ≤ 1) (u : ℝ) :
    ∑ t : f.support, (γ^t.val.cost * (f t.val)^2)*((t.val.cost:ℝ)+u)^2 ≤
      2*(costMoment γ f + u^2) := by
  let q := fun t : f.support => γ^t.val.cost * (f t.val)^2
  have hcost : (∑ t : f.support, q t*(t.val.cost:ℝ)^2) = costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hmass : ∑ t : f.support, q t = orderedMass γ f := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  calc
    _ ≤ ∑ t : f.support, (2*(q t*(t.val.cost:ℝ)^2) + 2*q t*u^2) := by
      apply Finset.sum_le_sum
      intro t _
      nlinarith only [mul_nonneg (show 0 ≤ q t by dsimp [q]; positivity) (sq_nonneg ((t.val.cost:ℝ)-u))]
    _ = 2*(costMoment γ f) + 2*(orderedMass γ f)*u^2 := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,hcost,hmass]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg u)]

private theorem weighted_chain_cost {d m j : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1) (hj : 2 ≤ j)
    (p : Option ℕ) (w : FramedShape → ℝ) {A u : ℝ}
    (hw : ∀ a : Word f j, |w (wordFrame a)| ≤ A*∑ i, ((a i).val.cost+u:ℝ)) :
    let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w (properHorizontalChain f j)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (j:ℝ)^2 * (4*d*A^2*(costMoment γ f+u^2)) := by
  let q := fun t : f.support => γ^t.val.cost * (f t.val)^2
  have hq : ∀ t, 0 ≤ q t := fun t => by dsimp [q]; positivity
  have hmass : ∑ t : f.support, q t = orderedMass γ f := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have he := word_cost_energy j q (fun t => (t.val.cost:ℝ)+u) hq (hmass.le.trans hm)
  refine (weighted_word_energy hd hγ hu hcal f hf j hj p w).trans ?_
  calc
    _ ≤ (2*d)*∑ a : Word f j, A^2*((∏ i, q (a i))*(∑ i, ((a i).val.cost+u:ℝ))^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      have h := pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
      rw [sq_abs,mul_pow] at h
      change (∏ i, q (a i))*_ ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left h (Finset.prod_nonneg (s:=Finset.univ) (fun i _ => hq (a i)))]
    _ ≤ (2*d)*(A^2*((j:ℝ)^2*(2*(costMoment γ f+u^2)))) := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      exact he.trans (mul_le_mul_of_nonneg_left (shifted_cost_moment hγ f hm u) (sq_nonneg _))
    _ = _ := by ring

private theorem weighted_point {ι : Type*} (s : Finset ι) (b x n : ι → ℝ) (hn : ∀ j ∈ s, 0 < n j) :
    (∑ j ∈ s,b j*x j)^2 ≤ (∑ j ∈ s,n j*|b j|) * ∑ j ∈ s, (|b j|/n j)*(x j)^2 := by
  let a := fun j => Real.sqrt (n j * |b j|)
  have ha (j) (hj : j ∈ s) : (a j)^2 = n j*|b j| := Real.sq_sqrt (mul_nonneg (hn j hj).le (abs_nonneg _))
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun j => b j*x j/a j)
  have hleft : (∑ j ∈ s,a j*(b j*x j/a j)) = ∑ j ∈ s,b j*x j := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz : b j=0
    · simp [hz]
    · have hpos : 0 < a j := Real.sqrt_pos.mpr (mul_pos (hn j hj) (abs_pos.mpr hz))
      field_simp
  rw [hleft,Finset.sum_congr rfl ha] at h
  refine h.trans_eq (congrArg (fun Z => _*Z) (Finset.sum_congr rfl ?_))
  intro j hj
  by_cases hz : b j=0
  · simp [hz]
  · rw [div_pow,mul_pow,ha j hj,←sq_abs (b j)]
    field_simp [(hn j hj).ne', (abs_pos.mpr hz).ne']

private theorem weighted_level_cost {d m K : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (p : Option ℕ) (w : FramedShape → ℝ) {A u : ℝ}
    (hw : ∀ j : Fin (12*K+2+1), 2 ≤ j.val → ∀ a : Word f j.val, |w (wordFrame a)| ≤ A*∑ i, ((a i).val.cost+u:ℝ)) :
    let D := 12*K+2
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w H
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (540000+8*(1+Real.log D))^2 * (4*d*A^2*(costMoment γ f+u^2)) := by
  let D := 12*K+2
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let b := activationCoefficients K
  let n := fun j : Fin (D+1) => (j.val:ℝ)
  let Z := ∑ j ∈ s, n j * |b j.val|
  let P := 4*d*A^2*(costMoment γ f+u^2)
  let X := fun j (v : Fin m → Fin d → ℝ) => weightedLevel v p w (properHorizontalChain f j)
  let E := fun j v => frobInner (X j v) (X j v)
  have hn (j : Fin (D+1)) (hj : j ∈ s) : 0 < n j := by
    dsimp only [n]; exact_mod_cast (show 0 < j.val from lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_filter.mp hj).2)
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun j hj => mul_nonneg (hn j hj).le (abs_nonneg _))
  have hP : 0 ≤ P := by
    have hh : 0 ≤ costMoment γ f := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp only [P]; positivity
  have hi (j : ℕ) : Integrable (E j) (gaussianSample d m) := by
    simp only [E, X, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
      ((level_poly p w (properHorizontalChain f j) i t).pow 2).integrable
  let c := fun j : Fin (D+1) => |b j.val|/n j
  let U := fun v => Z*∑ j ∈ s, c j * E j.val v
  have hU : Integrable U (gaussianSample d m) := by
    have h := (integrable_finsetSum s (f := fun j v => c j * E j.val v)
      (fun j _ => (hi j.val).const_mul (c j))).const_mul Z
    simpa only [U] using h
  apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hU (.of_forall fun v => ?_)).trans
  · dsimp only [U]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hi j.val).const_mul (c j))]
    simp only [integral_const_mul]
    calc
      _ ≤ Z*∑ j ∈ s, n j*|b j.val| * P := by
        apply mul_le_mul_of_nonneg_left _ hZ
        apply Finset.sum_le_sum
        intro j hj
        refine (mul_le_mul_of_nonneg_left (weighted_chain_cost hd hγ hu hcal f hf hm
          (Finset.mem_filter.mp hj).2 p w (hw j (Finset.mem_filter.mp hj).2)) (div_nonneg (abs_nonneg _) (hn j hj).le)).trans_eq ?_
        change |b j.val|/n j * ((n j)^2*P) = _
        field_simp [(hn j hj).ne']
      _ = Z^2*P := by rw [←Finset.sum_mul]; dsimp only [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZ (activation_first_weighted_abs K) _) hP
  · change frobInner (weightedLevel v p w (properHorizontalPolynomial b D f)) (weightedLevel v p w (properHorizontalPolynomial b D f)) ≤ _
    simp only [properHorizontalPolynomial,map_sum,map_smul,frobInner_eq_sum,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,←sq]
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun t _ => weighted_point s (fun j => b j.val)
      (fun j => X j.val v i t) n hn)).trans_eq
    simp only [U,E,frobInner_eq_sum,←sq,Finset.mul_sum]
    calc
      _ = ∑ i : Fin d, ∑ j ∈ s, ∑ t : Fin d, Z*(c j*(X j.val v i t)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]


open MPInverse WrapTelescope MPForcedRecurrence HorizontalSourceMoments CompressedLiftGram
open private level_stem from graph.polynomial.finite_forcing

/-- Every finite forcing component has squared Frobenius energy of order
`(1+log D)² (costMoment + (T+3)²)/d`. The dimension hypothesis only
ensures that the finite exclusion factors are in range. -/
theorem component_energy {d m K S T : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (hdim : 3*(12*K+2)*S+1+3*(T+2)+1 ≤ d) (a : Fin (T+1)) :
    let D := 12*K+2
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    (∫ v, frobInner (finiteCoefficientComponent H v γ T a)
      (finiteCoefficientComponent H v γ T a) ∂gaussianSample d m) ≤
      4*((540000+8*(1+Real.log D))^2 * (4*d*(32/(d:ℝ))^2*(costMoment γ f+(T+3:ℝ)^2))) := by
  let D := 12*K+2
  let b := activationCoefficients K
  let H := properHorizontalPolynomial b D f
  let W := fun τ : FramedShape => τ.toShape.vertexCount+3*(T+2)
  let L := fun τ => 8*(W τ:ℝ)/d
  let A := 32/(d:ℝ)
  let M := (540000+8*(1+Real.log D))^2*(4*d*A^2*(costMoment γ f+(T+3:ℝ)^2))
  let X := fun p w (v : Fin m → Fin d → ℝ) => weightedLevel v p w H
  let E := fun (Y : (Fin m → Fin d → ℝ) → Mat d) => fun v => frobInner (Y v) (Y v)
  let μ := gaussianSample d m
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hd : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hW (τ : FramedShape) : 1 ≤ W τ := by dsimp [W]; omega
  have hdim' (τ : FramedShape) (ht : τ.toShape.vertexCount ≤ 3*D*S+1) : W τ+1 ≤ d := by
    dsimp [D] at ht; dsimp [W]; omega
  have hM : 0 ≤ M := by
    have hmom : 0 ≤ costMoment γ f := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp [M,A]; positivity
  have hs (j : Fin (D+1)) (hj : 2 ≤ j.val) (c : Word f j.val) :
      (wordFrame c).toShape.vertexCount ≤ 3*D*S+1 := by
    rw [wordFrame,horizontalChain_vertexCount f j.val (by omega)]
    have hsum : (∑ i, (c i).val.cost) ≤ D*S := calc
      _ ≤ ∑ _ : Fin j.val, S := Finset.sum_le_sum fun i _ => hsize _ (c i).property
      _ = j.val*S := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]
    omega
  have hbound (p : Option ℕ) (w : FramedShape → ℝ)
      (hw : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |w τ| ≤ L τ) :
      ∫ v, E (X p w) v ∂μ ≤ M := by
    apply weighted_level_cost hd hγ hu hcal f hf hm p w
    intro j hj c
    apply (hw _ (hs j hj c)).trans
    unfold L W
    rw [wordFrame,horizontalChain_vertexCount f j.val (by omega)]
    dsimp only [A]
    have hsum : (∑ i : Fin j.val, (((c i).val.cost : ℝ) + (T+3:ℝ))) =
        ∑ i : Fin j.val, ((c i).val.cost : ℝ) + (j.val:ℝ)*(T+3) := by
      rw [Finset.sum_add_distrib]; simp; ring
    rw [hsum]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd']
    have hj' : 1 ≤ (j.val:ℝ) := by exact_mod_cast (show 1 ≤ j.val by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hj' (show (0:ℝ) ≤ T+3 by positivity),
      Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin j.val) _ => Nat.cast_nonneg (α:=ℝ) (c i).val.cost)]
  have hI (p : Option ℕ) (w : FramedShape → ℝ) : Integrable (E (X p w)) μ := by
    simpa only [pow_one] using frob_pow_integrable (X p w) (level_poly p w H) 1
  have hpair (p q : Option ℕ) (w u : FramedShape → ℝ)
      (hw : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |w τ| ≤ L τ)
      (hu : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |u τ| ≤ L τ) :
      ∫ v, E (fun v => X p w v+X q u v) v ∂μ ≤ 4*M := by
    apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _)
      (((hI p w).add (hI q u)).const_mul 2) (.of_forall fun v => frob_two_add_le _ _)).trans
    simp only [integral_const_mul,Pi.add_apply,integral_add (hI p w) (hI q u)]
    linarith only [hbound p w hw,hbound q u hu]
  change (∫ v, E (fun v => finiteCoefficientComponent H v γ T a) v ∂μ) ≤ _
  suffices hh : (∫ v, E (fun v => finiteCoefficientComponent H v γ T a) v ∂μ) ≤ 4*M by
    exact hh
  by_cases hz : a.val = 0
  · simp only [finiteCoefficientComponent,hz,ite_true]
    let w := fun τ : FramedShape => 2*(τ.squares:ℝ)/(d:ℝ)^2
    have he (v : Fin m → Fin d → ℝ) : usedRowCorrection v H = X none w v := by
      have hy := (squareWeightedHorizontal_isSymm v H hH).eq
      rw [usedRowCorrection,hy,←two_smul ℝ,smul_smul]
      simp only [X,weightedLevel,
        weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,
        Finset.smul_sum,smul_smul,frameOf,Option.elim,w]
      apply Finset.sum_congr rfl
      intro τ _
      congr 1
      ring
    have hw (τ : FramedShape) (ht : τ.toShape.vertexCount ≤ 3*D*S+1) : |w τ| ≤ L τ := by
      have hh : τ.squares ≤ W τ := by
        simp only [W,BipartiteShape.vertexCount,FramedShape.toShape_squares]
        omega
      dsimp [w,L]
      rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (sq_pos_of_pos hd') hd']
      have hc : (τ.squares:ℝ) ≤ W τ := by exact_mod_cast hh
      nlinarith only [mul_le_mul_of_nonneg_right hc hd'.le,
        mul_le_mul_of_nonneg_left hd1 (show (0:ℝ) ≤ W τ*d by positivity),
        mul_nonneg (Nat.cast_nonneg (W τ)) hd'.le]
    simp_rw [he]
    exact (hbound _ w hw).trans (by linarith only [hM])
  · simp only [finiteCoefficientComponent,hz,ite_false]
    cases hr : a.val-1 with
    | zero =>
      simp only [finiteCoefficientForcing,initialFiniteCoefficientSector,level_stem _ _ _ H hH]
      apply hpair (some 0) none
      · intro τ ht
        exact (finiteCoefficients_abs_le (hW τ) (hdim' τ ht) τ (by dsimp [W]; omega) hγ hu).1
      · intro τ ht
        exact (finiteCoefficients_abs_le (hW τ) (hdim' τ ht) τ (by dsimp [W]; omega) hγ hu).2
    | succ r =>
      have he (v : Fin m → Fin d → ℝ) : finiteCoefficientForcing H v γ (r+1) =
          X (some (r+1)) (fun τ => currentCoefficient (FramedShape.stem r τ.wrap) d γ) v
          + X (some r) (fun τ => previousCoefficient (FramedShape.stem r τ.wrap) d γ) v := by
        rw [finiteCoefficientForcing,←laterFiniteCombination_evaluate H hH]
        simp only [laterFiniteCombination,map_add,level_stem _ _ _ H hH]
        rfl
      have hs' (τ : FramedShape) (ht : τ.toShape.vertexCount ≤ 3*D*S+1) :
          (FramedShape.stem r τ.wrap).toShape.vertexCount ≤ W τ := by
        rw [FramedShape.stem_vertexCount,FramedShape.wrap_vertexCount]
        dsimp [W]; omega
      simp_rw [he]
      exact hpair _ _ _ _ (fun τ ht => (finiteCoefficients_abs_le (hW τ) (hdim' τ ht) _ (hs' τ ht) hγ hu).1)
        (fun τ ht => (finiteCoefficients_abs_le (hW τ) (hdim' τ ht) _ (hs' τ ht) hγ hu).2)

/-- A Markov bound for the full finite response, retaining the actual child
cost moment and the logarithmic first-weighted mass of the activation. -/
theorem response_failure {d m K S T : ℕ} {γ r : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (hdim : 3*(12*K+2)*S+1+3*(T+2)+1 ≤ d) (hr : 0 < r) :
    let D := 12*K+2
    let H := properHorizontalPolynomial (activationCoefficients K) D f
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ¬QFBound (finiteCoefficientRawResponse H v γ T) r} ≤
      ENNReal.ofReal (16384*primitiveFrobConstant^2*(T+1:ℝ)^5*
        (540000+8*(1+Real.log D))^2*(costMoment γ f+(T+3:ℝ)^2)/((d:ℝ)*r^2)) := by
  let D := 12*K+2
  let b := activationCoefficients K
  let H := properHorizontalPolynomial b D f
  let μ := gaussianSample d m
  let E := fun j (v : Fin m → Fin d → ℝ) => frobInner (finiteCoefficientComponent H v γ T j)
    (finiteCoefficientComponent H v γ T j)
  let A := fun v => ∑ j, E j v
  let M : ℝ := 4*((540000+8*(1+Real.log D))^2*(4*d*(32/(d:ℝ))^2*(costMoment γ f+(T+3:ℝ)^2)))
  let R : ℝ := primitiveFrobConstant^2*(T+1:ℝ)^4
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hE (j : Fin (T+1)) : Integrable (E j) μ := by
    simpa only [pow_one] using frob_pow_integrable _ (finiteCoefficientComponent_isPolyFn H hH γ T j) 1
  have hI : Integrable A μ := integrable_finsetSum _ (fun j _ => hE j)
  have hM : ∫ v, A v ∂μ ≤ (T+1:ℝ)*M := by
    dsimp only [A]
    rw [integral_finsetSum _ (fun j _ => hE j)]
    calc
      _ ≤ ∑ _ : Fin (T+1), M := Finset.sum_le_sum fun j _ =>
        component_energy (by linarith only [hγ]) (by linarith only [hu]) hcal f hf hsize hm hdim j
      _ = _ := by simp
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (((hI.const_mul R).div_const (r^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg hR (Finset.sum_nonneg fun _ _ => frobInner_self_nonneg _)) (sq_nonneg r))
    (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hR) (sq_nonneg r)).trans_eq (by
      have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      dsimp only [R,M]; field_simp; ring)
  · have hresp := finiteCoefficientRawResponse_frob_le_component_sum H hH v hγ hu hv.1 T
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    apply le_trans _ hresp
    exact le_of_lt (lt_of_not_ge (fun he => hv.2 (QFBound_of_frobInner_self_le
      (finiteCoefficientRawResponse_isSymm H hH v γ T) hr.le he)))



open Topology Asymptotics

/-- At a logarithmic cap and bounded second cost moment the finite forcing has
radius `d^(-1/2+ε/2)` for every positive `ε`, on the original sample. -/
theorem response_good {ε : ℝ} (hε : 0 < ε) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (K S : ℕ → ℕ)
    (f : ℕ → DerivationTree →₀ ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ᶠ d : ℕ in atTop,
      (∀ t ∈ (f d).support, Cactus.Proper t) ∧ (∀ t ∈ (f d).support, t.cost ≤ S d) ∧
      orderedMass (aspect d (m d)) (f d) ≤ 1 ∧ costMoment (aspect d (m d)) (f d) ≤ B)
    (hsize : ∀ᶠ d : ℕ in atTop, 3*(12*K d+2)*(S d+1)+1+3*(⌈1280*Real.log (d:ℝ)⌉₊+2)+1 ≤ d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound (finiteCoefficientRawResponse
      (properHorizontalPolynomial (activationCoefficients (K d)) (12*K d+2) (f d))
      v (aspect d (m d)) ⌈1280*Real.log (d:ℝ)⌉₊) ((d:ℝ)^(-(1/2-ε/2)))) := by
  let A := 16384*primitiveFrobConstant^2
  let C := A*1284^5*540016^2*(B+1284^2)
  have hlim := ((isLittleO_log_rpow_rpow_atTop (9:ℝ) hε).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  simp only [Function.comp_apply,Real.rpow_ofNat,mul_zero] at hlim
  have hr := ENNReal.tendsto_ofReal hlim
  simp only [ENNReal.ofReal_zero] at hr
  have hgate0 := ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4:ℝ)⁻¹)
  have hgr : Tendsto (fun d : ℕ => ENNReal.ofReal (1/(4*(d:ℝ)^2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,
      one_div,mul_inv,mul_zero,ENNReal.ofReal_zero] using hgate0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hgr.add hr) (.of_forall fun _ => zero_le)
  filter_upwards [hh,hsize,ha.aspect_range,eventually_offdiagGram_window_failure_le,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d h hs hg hgate hlog hd
  let γ := aspect d (m d)
  let D := 12*K d+2
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let r := (d:ℝ)^(-(1/2-ε/2))
  let H := properHorizontalPolynomial (activationCoefficients (K d)) D (f d)
  let G := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ))}
  let F := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (finiteCoefficientRawResponse H v γ T) r}
  have hc : 2*((m d:ℝ)/(d:ℝ)^2) = γ := by dsimp [γ,aspect]; ring
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr0 : 0 < r := Real.rpow_pos_of_pos hd' _
  have hT : (T:ℝ) ≤ 1280*Real.log d + 1 :=
    (Nat.ceil_lt_add_one (by have h : 0 ≤ Real.log (d:ℝ) := (show 1 ≤ Real.log (d:ℝ) from hlog).trans' zero_le_one; positivity)).le
  change 1 ≤ Real.log (d:ℝ) at hlog
  have hT3 : (T:ℝ)+3 ≤ 1284*Real.log d := by linarith
  have hT1 : (T:ℝ)+1 ≤ 1284*Real.log d := by linarith
  change 3*D*(S d+1)+1+3*(T+2)+1 ≤ d at hs
  have hmax : 3*D*S d+1+3*(T+2)+1 ≤ d := by rw [Nat.mul_add] at hs; omega
  have hDd : D ≤ d := by rw [Nat.mul_add, Nat.mul_one] at hs; omega
  have hDp : (0:ℝ) < D := by dsimp [D]; positivity
  have hLD : 540000+8*(1+Real.log D) ≤ 540016*Real.log d := by
    have hmono := Real.log_le_log hDp (show (D:ℝ) ≤ d by exact_mod_cast hDd)
    linarith
  have hLD0 : 0 ≤ 540000+8*(1+Real.log D) := by
    have hg := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D by dsimp [D];omega))
    linarith
  have hM : costMoment γ (f d)+(T+3:ℝ)^2 ≤ (B+1284^2)*Real.log d^2 := by
    have hlog2 : 1 ≤ Real.log (d:ℝ)^2 := one_le_pow₀ hlog
    calc
      _ ≤ B+(1284*Real.log d)^2 := by gcongr; exact h.2.2.2
      _ ≤ _ := by nlinarith only [le_mul_of_one_le_right hB hlog2]
  have hpow : (d:ℝ)*r^2=(d:ℝ)^ε := calc
    _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^((-(1/2-ε/2))*2) := by
      dsimp only [r]; rw [Real.rpow_one, Real.rpow_mul hd'.le, Real.rpow_ofNat]
    _ = _ := by rw [←Real.rpow_add hd']; congr 1; ring
  have hbad := response_failure (d:=d) (m:=m d) hg.1 hg.2 (by dsimp [γ,aspect]; apply le_of_eq; ring) (f d) h.1 h.2.1 h.2.2.1 hmax hr0
  have hF : gaussianSample d (m d) (Gᶜ ∩ F) ≤ ENNReal.ofReal (C*((Real.log (d:ℝ))^9/(d:ℝ)^ε)) := by
    have hsub : Gᶜ ∩ F ⊆ {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ v ∈ F} :=
      fun v hv => ⟨not_not.mp hv.1, hv.2⟩
    apply (measure_mono hsub).trans (hbad.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    change A*((T:ℝ)+1)^5*(540000+8*(1+Real.log D))^2*(costMoment γ (f d)+(T+3:ℝ)^2)/((d:ℝ)*r^2) ≤ _
    rw [hpow, ←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hmpos : 0 ≤ costMoment γ (f d) + (T+3:ℝ)^2 :=
      add_nonneg (Finset.sum_nonneg (fun _ _ => by dsimp [γ,aspect]; positivity)) (sq_nonneg _)
    calc
      _ ≤ A*(1284*Real.log (d:ℝ))^5*(540016*Real.log d)^2*((B+1284^2)*Real.log d^2) := by
        gcongr
      _ = _ := by dsimp only [C]; ring
  have hsub : F ⊆ G ∪ (Gᶜ ∩ F) := fun v hv => by by_cases hg : v ∈ G <;> simp [hg,hv]
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  exact add_le_add (hgate _ _ hc hg.1 hg.2) hF

end EllipsoidFitting.Roadmap.FiniteForcing

end
