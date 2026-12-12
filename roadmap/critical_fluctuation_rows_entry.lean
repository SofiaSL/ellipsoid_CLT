import roadmap.critical_horizontal_polynomial_levels
import roadmap.critical_unpaid_operator
import roadmap.critical_remainder_random_rows
import roadmap.critical_remainder_first_centering
import roadmap.critical_window_construction
import roadmap.critical_horizontal_pair

/-!
# Critical fluctuation rows entry

This module collects the following parts, each in its own section:

- `critical_remainder_backtrack_mark`: Total-cost insertion as a sum of row deletions
- `critical_remainder_random_split`: Two fluctuating opposite rows at the full activation degree
- `critical_fluctuation_rows_energy`: Specified-row energy for the two-column collision
- `critical_fluctuation_rows_entry`: An unconditional bound for the two-column remainder at one entry
-/

/-! ## `critical_remainder_backtrack_mark` -/

section

/-! # Total-cost insertion as a sum of row deletions

Each injective labeling of a shape survives deletion of every unused row.
Summing its deletion differences therefore counts each square exactly once.
-/

open Matrix Polynomial
open scoped Polynomial Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.BipartiteShape Graph.VerticalLongFiniteCoefficients Graph.RemainingScaffold.FreshQuadraticGate
open private sum_avoid_row from roadmap.critical_row_physical

private theorem shape_cost_rows {d m : ℕ} (τ : BipartiteShape) (v : Fin (m+1) → Fin d → ℝ) :
    (τ.squares:ℝ) • τ.matrix v =
      ∑ r, (τ.matrix v-τ.matrix (deleteRow r v)) := by
  ext i k
  let F (a : Fin τ.squares ↪ Fin (m+1)) := ∑ c : Fin τ.circles ↪ Fin d,
    if c τ.left=i ∧ c τ.right=k then τ.labelingWeight v a c else 0
  have hdel (r : Fin (m+1)) : τ.matrix (deleteRow r v) i k = ∑ a ∈ Finset.univ.filter
      (fun a : Fin τ.squares ↪ Fin (m+1) => r ∉ Set.range a), F a := sum_avoid_row r F
  have hdiff (r : Fin (m+1)) : τ.matrix v i k-τ.matrix (deleteRow r v) i k =
      ∑ a : Fin τ.squares ↪ Fin (m+1), if r∈Set.range a then F a else 0 := by
    change (∑ a,F a)-τ.matrix (deleteRow r v) i k=_
    rw [hdel,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : r∈Set.range a <;> simp [h]
  have hcount (a : Fin τ.squares ↪ Fin (m+1)) :
      ∑ r : Fin (m+1), (if r∈Set.range a then F a else 0) = (τ.squares:ℝ)*F a := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have he : Finset.univ.filter (fun r => r∈Set.range a) = Finset.univ.map a := by
      ext r; simp [Set.mem_range]
    rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.sub_apply,hdiff]
  rw [Finset.sum_comm]
  simp_rw [hcount]
  exact Finset.mul_sum .. 

/-- The only cost insertion in the affine approximation is the sum of
differences of the ordinary horizontal word when one sample row is deleted.
The matrices on both sides use the same sample. -/
theorem cost_mark_eq_sum_deleted {d m j : ℕ} (hj : 0< j)
    (f : DerivationTree →₀ ℝ) (v : Fin (m+1) → Fin d → ℝ) :
    costWeightedLevel X f j v =
      ∑ r, (horizontalRecurrenceLevel f j v-horizontalRecurrenceLevel f j (deleteRow r v)) := by
  let τ (a : Fin j → f.support) := FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val))
  let c (a : Fin j → f.support) := ∏ i, f (a i).val
  have hdif (r : Fin (m+1)) : horizontalRecurrenceLevel f j v-horizontalRecurrenceLevel f j (deleteRow r v) =
      ∑ a, c a • ((τ a).toShape.matrix v-(τ a).toShape.matrix (deleteRow r v)) := by
    simp only [horizontalRecurrenceLevel_pos f hj,evaluate_horizontal_tuple,c,τ,smul_sub,Finset.sum_sub_distrib]
  simp_rw [hdif]
  rw [Finset.sum_comm]
  simp only [costWeightedLevel,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
    frameOf,Option.elim_none,eval_X]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.smul_sum,←shape_cost_rows]

/-- The forcing in the recurrence after marking one occupied row. It compares
the collision on the entire sample with its deleted version and accounts for
the change of the left multiplication matrix on the same row. -/
noncomputable def markedForcing {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin (m+1) → Fin d → ℝ) : Mat d :=
  ∑ r, (semicircleCollision f s v-semicircleCollision f s (deleteRow r v) -
    (evaluate v f-evaluate (deleteRow r v) f)*horizontalRecurrenceLevel f s (deleteRow r v))

private noncomputable def markedLevel {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin (m+1) → Fin d → ℝ) : Mat d :=
  ∑ r, (horizontalRecurrenceLevel f s v-horizontalRecurrenceLevel f s (deleteRow r v))

/-- The recurrence for the row-deletion sum respects the signed coupling
between the collision and its deleted left multiplication matrix. -/
private theorem marked_recurrence {d m : ℕ} (f : DerivationTree →₀ ℝ) (t : ℕ) (v : Fin (m+1) → Fin d → ℝ) :
    evaluate v f * markedLevel f (t+1) v =
      markedLevel f (t+2) v + markedLevel f t v + markedForcing f (t+1) v := by
  dsimp only [markedLevel,markedForcing]
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_sub,sub_mul,horizontal_collision_recurrence,horizontal_collision_recurrence f t (deleteRow r v)]
  abel

private theorem zero_initial_solution {d : ℕ} (W : Mat d) (Z F : ℕ → Mat d)
    (hZ : Z 0=0) (hr : ∀ t, W*Z (t+1)=Z (t+2)+Z t+F (t+1)) {j : ℕ} (hj : 0< j) :
    Z j = aeval W (varianceChebyshev 1 (j-1))*Z 1 -
      ∑ s ∈ Finset.Ico 1 j, aeval W (varianceChebyshev 1 (j-1-s))*F s := by
  let V (t : ℕ) : Mat d := aeval W (varianceChebyshev 1 t)
  let H (t : ℕ) : Mat d := if t=0 then 0 else V (t-1)*Z 1
  have hV (t : ℕ) : W*V (t+1) = V (t+2)+V t := by simp [V,varianceChebyshev_add_two]
  have hH (t : ℕ) : W*H (t+1)=H (t+2)+H t := by
    cases t with
    | zero => simp [H,V]
    | succ t =>
      simp only [H,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,←add_mul,←mul_assoc]
      exact congrArg (· * Z 1) (hV t)
  let T := fun t => V t+Z t-H t
  have hT := three_term_propagation W T F (varianceChebyshev 1) (by simp) (by simp)
    (fun n => by simp [varianceChebyshev_add_two]) (by simp [T,V,H,hZ]) (by simp [T,V,H])
    (fun t => by dsimp only [T]; rw [mul_sub,mul_add,hV,hr,hH]; abel) j
  change V j+Z j-H j=V j-_ at hT
  change Z j = V (j-1)*Z 1 - _
  rw [show V (j-1)*Z 1=H j by simp [H,hj.ne']]
  have h := congrArg (fun q : Mat d => q - V j + H j) hT
  abel_nf at h ⊢
  exact h

/-- One cost insertion at length j has the exact Chebyshev propagation of the
one-step insertion and the marked degree defects. Its multipliers stay on
the left, including for nonsymmetric defects. -/
theorem cost_mark_propagation {d m j : ℕ} (hj : 0< j) (f : DerivationTree →₀ ℝ) (v : Fin (m+1) → Fin d → ℝ) :
    costWeightedLevel X f j v =
      aeval (evaluate v f) (varianceChebyshev 1 (j-1))*costWeightedLevel X f 1 v -
      ∑ s ∈ Finset.Ico 1 j, aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*markedForcing f s v := by
  rw [cost_mark_eq_sum_deleted hj,cost_mark_eq_sum_deleted (by decide : 0<1)]
  exact zero_initial_solution _ (fun t => markedLevel f t v) _
    (by simp [markedLevel]) (fun t => marked_recurrence f t v) hj

private theorem kernel_edge_norm {d n D : ℕ} (Q : Mat d) {τ : ℝ} (hτ : 0≤τ) (hu : τ≤1)
    (hs : (D:ℝ)^2*τ≤1) (hQ : QFBound Q (2+τ)) (hn : n≤2*D) :
    ‖aeval Q (varianceChebyshev 1 n)‖ ≤ ((n:ℝ)+1)*Real.exp 4 := by
  let R := 1+τ/2
  have hR : 1≤ R := by dsimp [R]; linarith
  have hD : (D:ℝ)*Real.sqrt τ ≤ 1 := by
    have h : ((D:ℝ)*Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow,Real.sq_sqrt hτ]
    nlinarith only [h,sq_nonneg ((D:ℝ)*Real.sqrt τ-1)]
  have hratio : chebRatio R^n ≤ Real.exp 4 := by
    apply (chebRatio_edge_pow_le_exp hτ hu n).trans
    apply Real.exp_le_exp.mpr
    have hn' : (n:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hn
    linarith only [hD,mul_le_mul_of_nonneg_right hn' (Real.sqrt_nonneg τ)]
  apply norm_aeval_le_of_QFBound hQ _ (by positivity)
  intro x hx
  have hc : |x|≤2*Real.sqrt 1*R := by
    rw [Real.sqrt_one,mul_one]
    have := abs_le.mpr hx
    dsimp [R]
    linarith
  have h := abs_varianceChebyshev_eval_le 1 (by norm_num) n hR hc
  simpa only [Real.sqrt_one,one_mul] using h.trans
    (mul_le_mul_of_nonneg_left (by simpa using hratio) (by positivity : 0≤(n:ℝ)+1))

/-- On the witness spectral interval, the only multipliers of the marked
forcing grow linearly in the requested level, uniformly through twice the
activation degree. -/
theorem cost_mark_norm_of_forcing {d m j D : ℕ} (hj : 0< j) (hD : j≤2*D)
    (f : DerivationTree →₀ ℝ) (v : Fin (m+1) → Fin d → ℝ)
    {τ : ℝ} (hτ : 0≤τ) (hu : τ≤1) (hs : (D:ℝ)^2*τ≤1) (hQ : QFBound (evaluate v f) (2+τ)) :
    ‖costWeightedLevel X f j v‖ ≤ (j:ℝ)*Real.exp 4 * (‖costWeightedLevel X f 1 v‖ +
      ∑ s∈Finset.Ico 1 j, ‖markedForcing f s v‖) := by
  have hk (n : ℕ) (hn : n< j) : ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖ ≤ (j:ℝ)*Real.exp 4 := by
    apply (kernel_edge_norm _ hτ hu hs hQ (by omega : n≤2*D)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1≤ j by omega)) (Real.exp_pos 4).le
  rw [cost_mark_propagation hj,mul_add,Finset.mul_sum]
  refine (norm_sub_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
  · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hk _ (by omega)) (norm_nonneg _))
  · apply Finset.sum_le_sum
    intro s _
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hk _ (by omega)) (norm_nonneg _))

private theorem ordinary_norm_of_forcing {d m j D : ℕ} (hj : 0< j) (hD : j≤2*D)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {τ : ℝ} (hτ : 0≤τ) (hu : τ≤1) (hs : (D:ℝ)^2*τ≤1) (hQ : QFBound (evaluate v f) (2+τ))
    (hE : ∑ s∈Finset.Ico 1 j, ‖semicircleCollision f s v‖ ≤ 1) :
    ‖horizontalRecurrenceLevel f j v‖ ≤ 2*((j:ℝ)+1)*Real.exp 4 := by
  let V n := aeval (evaluate v f) (varianceChebyshev 1 n)
  let X s := semicircleCollision f s v
  have h := semicircleError_eq_collision_sum f hj v
  change V j-evaluateFramed v (properHorizontalChain f j)=∑ s∈Finset.Ico 1 j, V (j-1-s)*X s at h
  have h' := congrArg (V j - ·) h
  simp only [sub_sub_cancel] at h'
  rw [horizontalRecurrenceLevel_pos f hj,h']
  have hk n (hn : n≤ j) : ‖V n‖ ≤ ((j:ℝ)+1)*Real.exp 4 := (kernel_edge_norm _ hτ hu hs hQ (hn.trans hD)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hn : (n:ℝ)≤ j) _) (Real.exp_pos 4).le)
  apply (norm_sub_le ..).trans
  have hsum := (norm_sum_le ..).trans (Finset.sum_le_sum (fun s (_ : s∈Finset.Ico 1 j) =>
    (norm_mul_le (V (j-1-s)) (X s)).trans (mul_le_mul_of_nonneg_right (hk _ (by omega)) (norm_nonneg _))))
  rw [←Finset.mul_sum] at hsum
  have he := hsum.trans (mul_le_of_le_one_right (by positivity) hE)
  exact (add_le_add (hk j le_rfl) he).trans_eq (by ring)

/-- Once the spectral and total-collision conditions already used for
escape hold on a sample, the unmarked part of the affine approximation
has operator cost at most a constant times K/d across the whole low block. -/
theorem ordinary_affine_part_on_escape {d m j : ℕ} (hd : 0< d) (hj : 0< j) (ε : ℝ)
    (hJ : j≤2*(12*degree ε d+2)) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {b C : ℝ} (hb : |b| ≤ C/(d:ℝ)) (hQ : QFBound (evaluate v f) (2+edgeMargin ε d))
    (hE : ∑ s∈Finset.Ico 1 j, ‖semicircleCollision f s v‖ ≤ 1) :
    ‖b • horizontalRecurrenceLevel f j v‖ ≤
      2*Real.exp 4*C*(2*(12*(degree ε d:ℝ)+2)+1)/d := by
  have he := edgeMargin_budget (ε:=ε) d
  have h := ordinary_norm_of_forcing hj hJ f v he.1 he.2.1 he.2.2 hQ hE
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : 0≤ C := (mul_nonneg ((abs_nonneg b).trans hb) hd'.le).trans_eq (div_mul_cancel₀ _ hd'.ne')
  have hj' : (j:ℝ) ≤ 2*(12*(degree ε d:ℝ)+2) := by exact_mod_cast hJ
  rw [norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul hb h (norm_nonneg _) (div_nonneg hc hd'.le)).trans
  calc _ ≤ C/d*(2*(2*(12*(degree ε d:ℝ)+2)+1)*Real.exp 4) := by gcongr
       _ = _ := by ring

end EllipsoidFitting.Roadmap.Backtrack

end

/-! ## `critical_remainder_random_split` -/

section

/-! # Two fluctuating opposite rows at the full activation degree

The two-column remainder has three terms according to which row fluctuates
under the opposite-column refresh. The product in which both rows fluctuate
has a degree-independent inverse-dimension first absolute moment at each
off-diagonal entry after signed activation summation.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage
open private refresh_self from roadmap.critical_mixed_fresh_score
open private row_fluctuation_poly from roadmap.critical_remainder_random_rows
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

variable {d m : ℕ}
private abbrev Smpl (d m : ℕ) := Fin m → Fin d → ℝ

/-- At the actual endpoint columns this is exactly the sum of the
mean-fluctuation products and the double-fluctuation product. -/
theorem opposite_remainder_split (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (v : Smpl d m) (i j : Fin d) :
    let A := meanRow f 1 v i j *ᵥ (fun r => v r i)
    let B := meanRow f s v j i *ᵥ (fun r => v r j)
    let U := rowFluctuation f 1 v i j
    let V := rowFluctuation f s v j i
    oppositeRemainder f s v i j (fun r => v r i) (fun r => v r j) =
      U ⬝ᵥ B + A ⬝ᵥ V + U ⬝ᵥ V := by
  intro A B U V
  have he (t : ℕ) (ht : 0< t) (k : Fin d) :
      horizontalRecurrenceLevel f t v k = rowCoefficients f t v k *ᵥ (fun r => v r k) := by
    simpa only [refresh_self] using level_row_refresh ht f v k (fun r => v r k)
  simp only [oppositeRemainder,refresh_self,←he 1 (by decide),←he s hs]
  change U ⬝ᵥ horizontalRecurrenceLevel f s v j + A ⬝ᵥ V = _
  have hB : horizontalRecurrenceLevel f s v j = B+V := by
    change _ = _ + (_ - _)
    abel
  rw [hB,dotProduct_add]
  ring

/-- The signed double-fluctuation sector summed with the actual
nonlinear activation coefficients. -/
noncomputable def activationDouble (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Smpl d m) (i j : Fin d) :=
  rowFluctuation f 1 v i j ⬝ᵥ (activationOppositeRow f K v j i)

theorem activationDouble_eq (f : DerivationTree →₀ ℝ) (K : ℕ) (v : Smpl d m) (i j : Fin d) :
    activationDouble f K v i j = ∑ s ∈ CriticalGram.modes K, activationCoefficients K s.val *
      (rowFluctuation f 1 v i j ⬝ᵥ rowFluctuation f s.val v j i) := by
  simp only [activationDouble,activationOppositeRow,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring

theorem twice_abs_dot (U V : Smpl d m → Fin d → ℝ)
    (hu : ∀ k, IsPolyFn (fun v => U v k)) (hv : ∀ k, IsPolyFn (fun v => V v k)) :
    2 * (∫ v, |U v ⬝ᵥ V v| ∂gaussianSample d m) ≤
      (∑ k, ∫ v, (U v k)^2 ∂gaussianSample d m) + ∑ k, ∫ v, (V v k)^2 ∂gaussianSample d m := by
  have habs : Integrable (fun v => |U v ⬝ᵥ V v|) (gaussianSample d m) := by
    apply Integrable.abs
    exact (IsPolyFn.sum _ (fun k _ => (hu k).mul (hv k))).integrable
  have hbound := integral_mono (((habs.const_mul 2))) ((IsPolyFn.sum _ fun k _ =>
      ((hu k).pow 2).add ((hv k).pow 2)).integrable) (fun v => show 2*|U v ⬝ᵥ V v| ≤
        ∑ k, ((U v k)^2+(V v k)^2) from by
    calc _ ≤ 2* ∑ k, |U v k*V v k| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
         _ ≤ _ := by
           rw [Finset.mul_sum]
           apply Finset.sum_le_sum
           intro k _
           rw [abs_mul]
           nlinarith only [sq_nonneg (|U v k|-|V v k|),sq_abs (U v k),sq_abs (V v k)])
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => (((hu k).pow 2).add ((hv k).pow 2)).integrable)] at hbound
  simp_rw [integral_add ((hu _).pow 2).integrable ((hv _).pow 2).integrable] at hbound
  rw [Finset.sum_add_distrib] at hbound
  exact hbound

/-- This part of the signed entry has expected absolute value at most a
constant times 1/(d-1), uniformly in the full degree and tree cutoff. -/
theorem activation_double_abs (hd : 0< d) (hm : 0 < m) {i j : Fin d} (hij : i≠j)
    {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    2*((d:ℝ)-1) * (∫ v : Smpl d m, |activationDouble f K v i j| ∂gaussianSample d m) ≤
      17*(1+2*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)) := by
  intro f
  let U := fun (v : Smpl d m) => rowFluctuation f 1 v i j
  let V := fun (v : Smpl d m) => activationOppositeRow f K v j i
  have hu (k) : IsPolyFn (fun v => U v k) := row_fluctuation_poly f (by decide) hij k
  have hv (k) : IsPolyFn (fun v => V v k) := by
    apply IsPolyFn.sum
    intro s hs
    exact (row_fluctuation_poly f (by have := (Finset.mem_filter.mp hs).2; omega) hij.symm k).smul _
  have hbound := twice_abs_dot U V hu hv
  have h1 := opposite_row_energy hd hm (by decide : 0<1) hij hg hcal c L D S hc hV
  have h2 := activation_opposite_row_energy hd hm hij.symm hg hcal c L D S K hc hV
  change ((d:ℝ)-1)* (∑ k, ∫ v : Smpl d m, (U v k)^2 ∂gaussianSample d m) ≤ _ at h1
  change ((d:ℝ)-1)* (∑ k, ∫ v : Smpl d m, (V v k)^2 ∂gaussianSample d m) ≤ _ at h2
  change 2*((d:ℝ)-1)*(∫ v : Smpl d m, |U v ⬝ᵥ V v| ∂gaussianSample d m) ≤ _
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  push_cast at h1
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hd1)]

/-- For each deterministic spectral parameter on the enlarged edge, all
later locations together cost only a logarithm in the specified opposite row.
The coefficients here are the signed scalar Chebyshev propagators. -/
theorem propagator_opposite_row_energy (hd : 0< d) (hm : 0 < m) {i j : Fin d}
    (hij : i≠j) {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1)
    {τ x : ℝ} (hτ : 0≤τ) (hu : τ≤1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x|≤2+τ) :
    let f := retained c L D S
    let M := ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)
    ((d:ℝ)-1) * (∑ k, ∫ v : Smpl d m,
      (∑ s ∈ Finset.Ico 2 (12*K+2), (collisionPropagator K s).eval x * rowFluctuation f s v i j k)^2
        ∂gaussianSample d m) ≤
      ((4*Real.exp 2)^2*(1+2*M))*(1+Real.log (12*K+2 : ℕ)) := by
  intro f M
  let J := 12*K+2
  let B := 4*Real.exp 2
  have hM : 0≤ M := Finset.sum_nonneg fun t _ => by positivity
  have hB : 0≤ B := by dsimp [B]; positivity
  have hsum : ∑ s ∈ Finset.Ico 2 J, (s:ℝ)⁻¹ ≤ 1+Real.log J := by
    have hsub : Finset.Ico 2 J ⊆ Finset.Icc 1 J := fun s hs => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega,h₂.le⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => inv_nonneg.mpr (Nat.cast_nonneg s))).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log J
  apply (combined_opposite_row_energy (Finset.Ico 2 J) id (fun s => (collisionPropagator K s).eval x)
    Function.injective_id (fun s hs => by have := (Finset.mem_Ico.mp hs).1; dsimp; omega)
    hd hm hij hg hcal c L D S hc hV).trans
  calc _ ≤ ∑ s ∈ Finset.Ico 2 J, (B^2*(1+2*M))*(s:ℝ)⁻¹ := by
             apply Finset.sum_le_sum
             intro s hs
             have hs0 : 0<(s:ℝ) := by exact_mod_cast (show 0< s by have := (Finset.mem_Ico.mp hs).1; omega)
             have hmono := pow_le_pow_left₀ (abs_nonneg _) (collisionPropagator_decay_edge K s hτ hu hscale hx) 2
             rw [sq_abs] at hmono
             change _ * (1+2*(s:ℝ)*M) ≤ _
             apply (mul_le_mul_of_nonneg_right hmono (by positivity)).trans
             change (B/((s:ℝ)+1))^2*(1+2*(s:ℝ)*M) ≤ _
             rw [div_pow,div_mul_eq_mul_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) hs0]
             have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by have := (Finset.mem_Ico.mp hs).1; omega)
             have haux : (1+2*(s:ℝ)*M)*(s:ℝ) ≤ (1+2*M)*((s:ℝ)+1)^2 := by
               nlinarith only [sq_nonneg (s:ℝ),hs',hM,mul_nonneg hs0.le hM]
             nlinarith only [mul_le_mul_of_nonneg_left haux (sq_nonneg B)]
       _ ≤ _ := by
             rw [←Finset.mul_sum]
             exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The doubly fluctuating entry with the actual scalar propagator gains
has absolute first moment of order sqrt(log K)/d at full degree. -/
theorem propagator_double_abs (hd : 0< d) (hm : 0 < m) {i j : Fin d}
    (hij : i≠j) {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1)
    {τ x : ℝ} (hτ : 0≤τ) (hu : τ≤1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x|≤2+τ) :
    let f := retained c L D S
    let M := ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)
    ((d:ℝ)-1)*(∫ v : Smpl d m, |rowFluctuation f 1 v i j ⬝ᵥ (fun k =>
      ∑ s ∈ Finset.Ico 2 (12*K+2), (collisionPropagator K s).eval x * rowFluctuation f s v j i k)| ∂gaussianSample d m)
      ≤ 4*Real.exp 2 * Real.sqrt (1+Real.log (12*K+2 : ℕ)) * (1+2*M) := by
  intro f M
  let J := 12*K+2
  let B := 4*Real.exp 2 * Real.sqrt (1+Real.log J)
  let U := fun (v : Smpl d m) => rowFluctuation f 1 v i j
  let V := fun (v : Smpl d m) (k : Fin d) =>
    ∑ s ∈ Finset.Ico 2 J, (collisionPropagator K s).eval x * rowFluctuation f s v j i k
  have hlog := Real.log_nonneg (show (1:ℝ)≤ J by exact_mod_cast (show 1≤ J by dsimp [J]; omega))
  have hB : 0 < B := by dsimp [B]; positivity
  have hB2 : B^2=(4*Real.exp 2)^2*(1+Real.log J) := by
    rw [show B=4*Real.exp 2 * Real.sqrt (1+Real.log J) by rfl,mul_pow,Real.sq_sqrt (by positivity)]
  have hU (k) : IsPolyFn (fun v => U v k) := row_fluctuation_poly f (by decide) hij k
  have hV' (k) : IsPolyFn (fun v => V v k) := by
    apply IsPolyFn.sum
    intro s hs
    exact (row_fluctuation_poly f (by have := (Finset.mem_Ico.mp hs).1; omega) hij.symm k).smul _
  have hy := twice_abs_dot (fun v k => B*U v k) V (fun k => (hU k).smul _) hV'
  have he (v : Smpl d m) : (fun k => B*U v k) ⬝ᵥ V v = B*(U v ⬝ᵥ V v) := by simp [dotProduct,Finset.mul_sum,mul_assoc]
  simp_rw [he,abs_mul,abs_of_pos hB,integral_const_mul,mul_pow,integral_const_mul] at hy
  rw [←Finset.mul_sum] at hy
  have h1 := opposite_row_energy hd hm (by decide : 0<1) hij hg hcal c L D S hc hV
  change ((d:ℝ)-1)*(∑ k, ∫ v, (U v k)^2 ∂gaussianSample d m) ≤ 1+2*(1:ℕ)*M at h1
  simp only [Nat.cast_one,mul_one] at h1
  have h2 := propagator_opposite_row_energy hd hm hij.symm hg hcal c L D S K hc hV hτ hu hscale hx
  change ((d:ℝ)-1)*(∑ k, ∫ v, (V v k)^2 ∂gaussianSample d m) ≤ ((4*Real.exp 2)^2*(1+2*M))*(1+Real.log J) at h2
  rw [mul_right_comm,←hB2] at h2
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  apply (mul_le_mul_iff_right₀ (show 0 < 2*B by positivity)).mp
  change 2*B*(((d:ℝ)-1)*(∫ v, |U v ⬝ᵥ V v| ∂gaussianSample d m)) ≤ 2*B*(B*(1+2*M))
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hd1),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg B),h2]

/-- On either calibrated family the double-fluctuation contribution to an
entry has an absolute first-moment bound uniform in all three cutoffs. -/
theorem calibrated_activation_double {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d, i≠j →
      let f := retainedWith ε c (witness hε hu).size d
      2*((d:ℝ)-1) * (∫ v : Smpl d (m d), |activationDouble f (degree ε d) v i j| ∂gaussianSample d (m d))
        ≤ 17*(1+2*300000000) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d ⟨hd,hm,hc,_,hv,hM⟩ i j hij
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hcγ : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have H := activation_double_abs hd (hd.trans_le hm) hij hg hcγ _ _ _ _ (degree ε d) hc hv
  have hfirst : (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)) ≤ FiniteForcing.costMoment γ f := by
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_self_pow₀ (by exact_mod_cast t.cost_pos : 1 ≤ (t.cost:ℝ)) (by decide)
  apply H.trans
  change 17*(1+2*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)) ≤ _
  linarith only [hfirst.trans hM]

end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_fluctuation_rows_energy` -/

section

/-! # Specified-row energy for the two-column collision

Column permutation invariance gives every specified row the same share of the
full level energy. Orthogonality of distinct levels bounds the signed scalar
propagator on the full nonlinear block, and refreshing an opposite column is
an orthogonal projection on its finite Hermite expansion.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage Graph.BipartiteShape

open private word_fourier_expansion project_fourier from roadmap.critical_mixed_fresh_score
open private Word frame from graph.polynomial.terminal_chain
open private weight from roadmap.critical_horizontal_pair
variable {d m : ℕ}
private abbrev Smpl_critical_fluctuation_rows_energy (d m : ℕ) := Fin m → Fin d → ℝ

private theorem row_exchange (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s) (i j : Fin d) :
    (∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v i k)^2 ∂gaussianSample d m) =
      ∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v j k)^2 ∂gaussianSample d m := by
  let π := Equiv.swap i j
  have h (v : Smpl_critical_fluctuation_rows_energy d m) (a b : Fin d) :
      horizontalRecurrenceLevel f s (fun r l => v r (π l)) a b = horizontalRecurrenceLevel f s v (π a) (π b) := by
    simp only [horizontalRecurrenceLevel_pos f hs,properHorizontalChain,map_sum,evaluateFramed,
      Finsupp.linearCombination_single,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      BipartiteShape.matrix_coordinate_permutation]
  have hμ := measurePreserving_permuteSample d m π
  apply Fintype.sum_equiv π
  intro k
  have hm := integral_map (μ:=gaussianSample d m) hμ.measurable.aemeasurable
    (((horizontalRecurrenceLevel_isPolyFn f s i k).pow 2).continuous.measurable.aestronglyMeasurable)
  rw [hμ.map_eq] at hm
  simpa only [h,show π i=j from Equiv.swap_apply_left i j] using hm

/-- A single specified row of a positive retained level has expected squared
Euclidean norm at most two, independently of its length. -/
theorem retained_row_energy {s : ℕ} (hs : 0< s) (hd : 0< d) (i : Fin d)
    {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    (∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v i k)^2 ∂gaussianSample d m) ≤ 2 := by
  intro f
  let E (j : Fin d) := ∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v j k)^2 ∂gaussianSample d m
  have hpoly (a b : Fin d) := (horizontalRecurrenceLevel_isPolyFn (m:=m) f s a b).pow 2
  have h := CriticalGram.retained_level_energy_le hd hg hcal c L D S hc hV s hs
  have hsum : ∑ a, E a ≤ 2*d := by
    simpa only [f,frobInner_eq_sum,←sq,integral_finsetSum _ (fun a _ =>
      (IsPolyFn.sum _ (fun b _ => hpoly a b)).integrable),
      integral_finsetSum _ (fun b _ => (hpoly _ b).integrable),E] using h
  have he : (d:ℝ)*E i = ∑ a, E a := by
    calc _ = ∑ _ : Fin d, E i := by simp
         _ = _ := Finset.sum_congr rfl fun a _ => row_exchange f hs i a
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  exact (le_of_mul_le_mul_left (he.le.trans (hsum.trans_eq (mul_comm ..))) hd')

/-- Gaussian averaging over the other endpoint cannot increase the row's
squared energy. This holds for arbitrary signed families. -/
theorem mean_row_energy_le (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    {i j : Fin d} (hij : i≠j) :
    (∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, ((meanRow f s v i j *ᵥ (fun r => v r i)) k)^2 ∂gaussianSample d m) ≤
      ∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v i k)^2 ∂gaussianSample d m := by
  apply Finset.sum_le_sum
  intro k _
  let a (F : FourierIndex d m) := ∑ w : Word f s, weight w *
    (frame w).toShape.matrixFourier (TerminalChain.word_fourier_geometry hs w).1 i k F
  have hF : (fun v : Smpl_critical_fluctuation_rows_energy d m => horizontalRecurrenceLevel f s v i k) = columnFourierSum a :=
    funext (fun v => word_fourier_expansion f hs i k v)
  have he (v : Smpl_critical_fluctuation_rows_energy d m) :
      ((meanRow f s v i j *ᵥ (fun r => v r i)) k) =
        columnFourierSum (fun F => if hits j F then 0 else a F) v := by
    rw [meanRow_apply f hs v hij,hF]
    have hp := project_fourier v j a
    have hdiff : columnFourierSum a v - columnFourierSum (fun F => if hits j F then a F else 0) v =
      columnFourierSum (fun F => if hits j F then 0 else a F) v := by
      simp only [columnFourierSum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro F _
      by_cases hh : hits j F <;> simp [hh]
    linarith only [hp,hdiff]
  simp_rw [he]
  change _ ≤ ∫ v : Smpl_critical_fluctuation_rows_energy d m, ((fun z : Smpl_critical_fluctuation_rows_energy d m => horizontalRecurrenceLevel f s z i k) v)^2 ∂gaussianSample d m
  rw [hF,columnFourierSum_sq,columnFourierSum_sq]
  apply Finset.sum_le_sum
  intro F _
  by_cases h : hits j F <;> simp [h,mul_nonneg (sq_nonneg _) (fourierWeight_nonneg F)]

/-- A signed scalar propagator evaluated at a deterministic test point. -/
noncomputable def propagatedRow (f : DerivationTree →₀ ℝ) (K : ℕ) (x : ℝ)
    (v : Smpl_critical_fluctuation_rows_energy d m) (i k : Fin d) :=
  ∑ s ∈ Finset.Ico 2 (12*K+2), (collisionPropagator K s).eval x * horizontalRecurrenceLevel f s v i k

/-- The signed sum through the entire activation block has specified-row
energy bounded independently of K. -/
theorem propagated_row_energy (hd : 0< d) (i : Fin d) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) {τ x : ℝ}
    (hτ : 0≤τ) (hu : τ≤1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x|≤2+τ) :
    let f := retained c L D S
    (∑ k, ∫ v : Smpl_critical_fluctuation_rows_energy d m, (propagatedRow f K x v i k)^2 ∂gaussianSample d m) ≤ 2*(4*Real.exp 2)^2 := by
  intro f
  let J := 12*K+2
  let B := 4*Real.exp 2
  let b := fun s => (collisionPropagator K s).eval x
  let I := Finset.Ico 2 J
  have hp (s : ℕ) (hs : s∈I) : 0 < s := by have := (Finset.mem_Ico.mp hs).1; omega
  have hdiag (k : Fin d) : (∫ v : Smpl_critical_fluctuation_rows_energy d m, (propagatedRow f K x v i k)^2 ∂gaussianSample d m) =
      ∑ s ∈ I, (b s)^2 * ∫ v : Smpl_critical_fluctuation_rows_energy d m, (horizontalRecurrenceLevel f s v i k)^2 ∂gaussianSample d m := by
    unfold propagatedRow
    rw [integral_weighted_sum_sq _ _ _ (fun s _ => horizontalRecurrenceLevel_isPolyFn f s i k)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_eq_single s]
    · simp only [b,sq]
    · intro t ht hst
      rw [CriticalGram.integral_horizontal_entry_mul f f (hp s hs) (hp t ht) (Ne.symm hst),mul_zero]
    · exact fun h => (h hs).elim
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  have hI : ∑ s ∈ I, ((s:ℝ)^2)⁻¹ ≤ 1 := by
    have he : I = Finset.Ioo 1 J := by ext s; simp only [I,Finset.mem_Ico,Finset.mem_Ioo]; omega
    rw [he]; exact (sum_Ioo_inv_sq_le (α:=ℝ) 1 J).trans (by norm_num)
  calc
    _ ≤ ∑ s ∈ I, (2*B^2)*((s:ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro s hs
        rw [←Finset.mul_sum]
        have hs0 : 0<(s:ℝ) := by exact_mod_cast hp s hs
        have hle := (collisionPropagator_decay_edge K s hτ hu hscale hx).trans
          (div_le_div_of_nonneg_left (by dsimp [B]; positivity : 0≤ B) hs0 (by linarith : (s:ℝ) ≤ s+1))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs,div_pow] at hsq
        apply (mul_le_mul_of_nonneg_left (retained_row_energy (hp s hs) hd i hg hcal c L D S hc hV) (sq_nonneg _)).trans
        exact (mul_le_mul_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by simp [B,div_eq_mul_inv]; ring)
    _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (mul_one _)

end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_fluctuation_rows_entry` -/

section

/-! # An unconditional bound for the two-column remainder at one entry

Sum all locations with their signed scalar propagator before taking absolute
values. The difference between the actual propagated entry and its bilinear
kernel is the sum of two dot products. Their expected absolute values cost an
inverse square root of dimension and at most a square root of the logarithm
of the activation degree.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage
open private row_fluctuation_poly from roadmap.critical_remainder_random_rows
open EllipsoidFitting.Roadmap.HorizontalPair (twice_abs_dot)
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ}
private abbrev Smpl_critical_fluctuation_rows_entry (d m : ℕ) := Fin m → Fin d → ℝ

/-- The full entry of the recurrence after subtracting just its bilinear
kernel, at the actual endpoint columns on the same sample. -/
noncomputable def columnRemainder (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Smpl_critical_fluctuation_rows_entry d m) (i j : Fin d) :=
  semicircleCollision f s v i j -
    (fun r => v r i) ⬝ᵥ (collisionKernel f s v i j *ᵥ (fun r => v r j))

theorem columnRemainder_eq (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s) (v : Smpl_critical_fluctuation_rows_entry d m)
    {i j : Fin d} (hij : i≠j) :
    columnRemainder f s v i j =
      rowFluctuation f 1 v i j ⬝ᵥ horizontalRecurrenceLevel f s v j +
      (meanRow f 1 v i j *ᵥ (fun r => v r i)) ⬝ᵥ rowFluctuation f s v j i := by
  have he : refreshPhysicalPair v i j (fun r => v r i) (fun r => v r j)=v := by
    funext r k
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [refreshPhysicalPair]
  have hp := collision_pair f hs v hij (fun r => v r i) (fun r => v r j)
  rw [he,opposite_remainder_split f hs] at hp
  let B := meanRow f s v j i *ᵥ (fun r => v r j)
  have hB : horizontalRecurrenceLevel f s v j = B+rowFluctuation f s v j i := by
    change _ = _ + (_ - _)
    abel
  rw [columnRemainder,hp,hB,dotProduct_add]
  abel

/-- Signed propagation of the entire two-column remainder at the test point x. -/
noncomputable def propagatedColumnRemainder (f : DerivationTree →₀ ℝ) (K : ℕ) (x : ℝ)
    (v : Smpl_critical_fluctuation_rows_entry d m) (i j : Fin d) := ∑ s ∈ Finset.Ico 2 (12*K+2),
  (collisionPropagator K s).eval x * columnRemainder f s v i j

private theorem abs_dot_bound (U V : Smpl_critical_fluctuation_rows_entry d m → Fin d → ℝ)
    (hu : ∀ k, IsPolyFn (fun v => U v k)) (hv : ∀ k, IsPolyFn (fun v => V v k))
    {a b : ℝ} (ha : 0< a) (hb : 0< b)
    (hU : (∑ k, ∫ v, (U v k)^2 ∂gaussianSample d m) ≤ a^2)
    (hV : (∑ k, ∫ v, (V v k)^2 ∂gaussianSample d m) ≤ b^2) :
    (∫ v, |U v ⬝ᵥ V v| ∂gaussianSample d m) ≤ a*b := by
  have H := twice_abs_dot (fun v k => b*U v k) (fun v k => a*V v k) (fun k => (hu k).smul _)
    (fun k => (hv k).smul _)
  have he (v : Smpl_critical_fluctuation_rows_entry d m) : (fun k => b*U v k) ⬝ᵥ (fun k => a*V v k) = (a*b)*(U v ⬝ᵥ V v) := by
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [he,abs_mul,abs_of_pos ha,abs_of_pos hb,integral_const_mul,mul_pow] at H
  rw [←Finset.mul_sum,←Finset.mul_sum] at H
  apply (mul_le_mul_iff_right₀ (show 0<2*(a*b) by positivity)).mp
  linarith only [H,mul_le_mul_of_nonneg_left hU (sq_nonneg b),mul_le_mul_of_nonneg_left hV (sq_nonneg a)]

/-- At every off-diagonal entry and every deterministic x on the enlarged
edge, the signed actual-minus-kernel field has the full-degree first-moment
bound, with no truncation of locations or trees. -/
theorem propagated_column_remainder_abs (hd : 1< d) (hm : 0 < m) {i j : Fin d} (hij : i≠j)
    {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1)
    {τ x : ℝ} (hτ : 0≤τ) (hu : τ≤1) (hscale : ((12*K+2:ℕ):ℝ)^2*τ ≤ 1) (hx : |x|≤2+τ) :
    let f := retained c L D S
    let M := ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)
    (∫ v : Smpl_critical_fluctuation_rows_entry d m, |propagatedColumnRemainder f K x v i j| ∂gaussianSample d m) ≤
      Real.sqrt 2 * (4*Real.exp 2) * Real.sqrt ((1+2*M)/((d:ℝ)-1)) * (1+Real.sqrt (1+Real.log (12*K+2 : ℕ))) := by
  intro f M
  let J := 12*K+2
  let g := fun s => (collisionPropagator K s).eval x
  let B := 4*Real.exp 2
  let H := Real.sqrt ((1+2*M)/((d:ℝ)-1))
  let R := Real.sqrt (1+Real.log J)
  let X := fun (v : Smpl_critical_fluctuation_rows_entry d m) => rowFluctuation f 1 v i j
  let Y := fun (v : Smpl_critical_fluctuation_rows_entry d m) => propagatedRow f K x v j
  let Z := fun (v : Smpl_critical_fluctuation_rows_entry d m) => meanRow f 1 v i j *ᵥ (fun r => v r i)
  let T := fun (v : Smpl_critical_fluctuation_rows_entry d m) k => ∑ s ∈ Finset.Ico 2 J, g s * rowFluctuation f s v j i k
  have hd' : 0<(d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hd)
  have hM : 0≤ M := Finset.sum_nonneg fun t _ => by positivity
  have hlog := Real.log_nonneg (show (1:ℝ)≤ J by exact_mod_cast (show 1≤ J by dsimp [J]; omega))
  have hB : 0< B := by dsimp [B]; positivity
  have hH : 0< H := by dsimp [H]; positivity
  have hR : 0< R := by dsimp [R]; positivity
  have hH2 : H^2=(1+2*M)/((d:ℝ)-1) := Real.sq_sqrt (by positivity)
  have hR2 : R^2=1+Real.log J := Real.sq_sqrt (by positivity)
  have htwo : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have xpoly k : IsPolyFn (fun v => X v k) := row_fluctuation_poly f (by decide) hij k
  have ypoly k : IsPolyFn (fun v => Y v k) :=
    IsPolyFn.sum _ fun s _ => (horizontalRecurrenceLevel_isPolyFn f s j k).smul _
  have zpoly k : IsPolyFn (fun v => Z v k) := by
    have he (v : Smpl_critical_fluctuation_rows_entry d m) : Z v k = horizontalRecurrenceLevel f 1 v i k + (-1)* X v k := by
      simp [Z,X,rowFluctuation]
    simp_rw [he]
    exact (horizontalRecurrenceLevel_isPolyFn f 1 i k).add ((xpoly k).smul (-1))
  have tpoly k : IsPolyFn (fun v => T v k) := by
    apply IsPolyFn.sum
    intro s hs
    exact (row_fluctuation_poly f (by have := (Finset.mem_Ico.mp hs).1; omega) hij.symm k).smul _
  have hd0 : 0< d := by omega
  have hX := opposite_row_energy hd0 hm (by decide : 0<1) hij hg hcal c L D S hc hV
  change ((d:ℝ)-1)*(∑ k, ∫ v, (X v k)^2 ∂gaussianSample d m) ≤ 1+2*(1:ℕ)*M at hX
  simp only [Nat.cast_one,mul_one] at hX
  have hXY := abs_dot_bound X Y xpoly ypoly hH (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hB)
    (by rw [hH2,le_div_iff₀ hd']; linarith only [hX])
    (by rw [mul_pow,htwo]; exact propagated_row_energy hd0 j hg hcal.le c L D S K hc hV hτ hu hscale hx)
  have hZ := (mean_row_energy_le (m:=m) f (by decide : 0<1) hij).trans
    (retained_row_energy (by decide : 0<1) hd0 i hg hcal.le c L D S hc hV)
  have hT := propagator_opposite_row_energy hd0 hm hij.symm hg hcal c L D S K hc hV hτ hu hscale hx
  change ((d:ℝ)-1)*(∑ k, ∫ v, (T v k)^2 ∂gaussianSample d m) ≤ B^2*(1+2*M)*(1+Real.log J) at hT
  have hZT := abs_dot_bound Z T zpoly tpoly (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (mul_pos (mul_pos hB hH) hR)
    (by rw [htwo]; exact hZ) (by
      rw [mul_pow,mul_pow,hH2,hR2]
      have h := (le_div_iff₀ hd').mpr (by linarith only [hT] :
        (∑ k, ∫ v, (T v k)^2 ∂gaussianSample d m)*((d:ℝ)-1) ≤ B^2*(1+2*M)*(1+Real.log J))
      exact h.trans_eq (by ring))
  have he (v : Smpl_critical_fluctuation_rows_entry d m) : propagatedColumnRemainder f K x v i j = X v ⬝ᵥ Y v + Z v ⬝ᵥ T v := by
    change (∑ s ∈ Finset.Ico 2 J, g s * columnRemainder f s v i j) = _
    have hloc (s : ℕ) (hs : s ∈ Finset.Ico 2 J) := columnRemainder_eq f (s:=s) (by have := (Finset.mem_Ico.mp hs).1; omega) v hij
    rw [Finset.sum_congr rfl (fun s hs => congrArg (g s * ·) (hloc s hs))]
    simp only [mul_add,Finset.sum_add_distrib]
    apply congrArg₂ (·+·)
    all_goals
      simp only [dotProduct,X,Y,Z,T,propagatedRow,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_congr rfl fun s _ => by dsimp only [g]; ring
  have iXY : Integrable (fun v => |X v ⬝ᵥ Y v|) (gaussianSample d m) :=
    (IsPolyFn.sum Finset.univ (fun k _ => (xpoly k).mul (ypoly k))).integrable.abs
  have iZT : Integrable (fun v => |Z v ⬝ᵥ T v|) (gaussianSample d m) :=
    (IsPolyFn.sum Finset.univ (fun k _ => (zpoly k).mul (tpoly k))).integrable.abs
  simp_rw [he]
  apply (integral_mono_of_nonneg (.of_forall fun v => abs_nonneg _) (iXY.add iZT)
    (.of_forall fun v => abs_add_le _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add iXY iZT]
  change _ ≤ Real.sqrt 2 * B * H * (1+R)
  linarith only [hXY,hZT]

/-- Either calibrated witness satisfies the entry bound on the whole
activation block, with the full retained input and the enlarged-edge
spectral interval. -/
theorem calibrated_propagated_column_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d, i≠j → ∀ x : ℝ, |x| ≤ 2+edgeMargin ε d →
      let f := retainedWith ε c (witness hε hu).size d
      (∫ v : Smpl_critical_fluctuation_rows_entry d (m d), |propagatedColumnRemainder f (degree ε d) x v i j| ∂gaussianSample d (m d)) ≤
        Real.sqrt 2 * (4*Real.exp 2) * Real.sqrt (600000001/((d:ℝ)-1)) *
          (1+Real.sqrt (1+Real.log (12*degree ε d+2 : ℕ))) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,eventually_ge_atTop (2:ℕ)] with
    d ⟨hd,hm,hc,_,hv,hM⟩ hd2 i j hij x hx
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hfirst : (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)) ≤ FiniteForcing.costMoment γ f := by
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_self_pow₀ (by exact_mod_cast t.cost_pos : 1 ≤ (t.cost:ℝ)) (by decide)
  obtain ⟨hτ,hτ',hscale⟩ := edgeMargin_budget (ε:=ε) d
  apply (propagated_column_remainder_abs hd2 (hd.trans_le hm) hij hg hcal _ _ _ _ (degree ε d) hc hv
    hτ hτ' hscale hx).trans
  change Real.sqrt 2 * (4*Real.exp 2) *
    Real.sqrt ((1+2*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ))/((d:ℝ)-1)) * _ ≤ _
  have hd' : 0<(d:ℝ)-1 := by
    have : (2:ℝ)≤ d := by exact_mod_cast hd2
    linarith
  gcongr
  linarith only [hfirst.trans hM]

end EllipsoidFitting.Roadmap.HorizontalPair

end
