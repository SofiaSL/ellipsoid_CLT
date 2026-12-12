import roadmap.critical_window_construction
import graph.polynomial.horizontal.direct_replacement
import roadmap.critical_minimum_deficit
import graph.polynomial.critical_mass
import graph.supported_wick_deficit_partition

/-!
# Critical horizontal polynomial levels

This module collects the following parts, each in its own section:

- `critical_backtrack_low_polynomial`: Low-order polynomial approximation of finite backtrack coefficients
- `critical_horizontal_marked_tail`: All even trace moments from the marked collision count
- `critical_horizontal_polynomial_levels`: Polynomial locations for collisions of trees of logarithmic cost
-/

/-! ## `critical_backtrack_low_polynomial` -/

section

/-! # Low-order polynomial approximation of finite backtrack coefficients

Truncating inclusion–exclusion at order r gives a polynomial of degree at
most r in the number of occupied tail squares. Its error is bounded by the
(r+1)-st power of the sum of the individual label hazards. -/

open Polynomial
open scoped Polynomial BigOperators Classical
namespace EllipsoidFitting.Roadmap.Backtrack
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.ProperRecursion Quantitative
  Graph.OriginalEstimatesProof Graph.BipartiteShape

private noncomputable def truncProduct : ℕ → List ℝ[X] → ℝ[X]
  | 0, _ => 1
  | _+1, [] => 1
  | r+1, h::hs => truncProduct (r+1) hs - h*truncProduct r hs
termination_by r hs => (hs.length,r)

private theorem trunc_degree (hs : List ℝ[X]) (hh : ∀ h∈hs, h.natDegree ≤ 1) (r : ℕ) :
    (truncProduct r hs).natDegree ≤ r := by
  induction hs generalizing r with
  | nil => cases r <;> simp [truncProduct]
  | cons h hs ih =>
    cases r with
    | zero => simp [truncProduct]
    | succ r =>
      have ht : ∀ p∈hs, p.natDegree ≤ 1 := fun p hp => hh p (List.mem_cons_of_mem _ hp)
      rw [truncProduct]
      apply (Polynomial.natDegree_sub_le ..).trans
      apply max_le (ih ht _) ((Polynomial.natDegree_mul_le ..).trans ?_)
      exact (Nat.add_le_add (hh h List.mem_cons_self) (ih ht r)).trans_eq (Nat.one_add r)

private theorem trunc_error (hs : List ℝ[X]) (x : ℝ)
    (hh : ∀ h∈hs, 0≤ h.eval x ∧ h.eval x ≤ 1) (r : ℕ) :
    let T := (hs.map (fun h => h.eval x)).sum
    let F := (hs.map (fun h => 1-h.eval x)).prod
    |F-(truncProduct r hs).eval x| ≤ T^(r+1) := by
  induction hs generalizing r with
  | nil => cases r <;> simp [truncProduct]
  | cons h hs ih =>
    let t := h.eval x
    let T := (hs.map (fun p => p.eval x)).sum
    let F := (hs.map (fun p => 1-p.eval x)).prod
    have ht : 0≤ t ∧ t≤1 := hh h List.mem_cons_self
    have htail : ∀ p∈hs, 0≤ p.eval x ∧ p.eval x≤1 :=
      fun p hp => hh p (List.mem_cons_of_mem _ hp)
    have hT : 0≤ T := List.sum_nonneg (fun z hz => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; exact (htail p hp).1)
    cases r with
    | zero =>
      have h₀ := ih htail 0
      change |F-(truncProduct 0 hs).eval x| ≤ T^1 at h₀
      simp only [truncProduct,eval_one,pow_one] at h₀
      simp only [truncProduct,eval_one,List.map_cons,List.prod_cons,List.sum_cons,Nat.zero_add,pow_one]
      change |(1-t)*F-1|≤ t+T
      rw [show (1-t)*F-1=(1-t)*(F-1)-t by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      linarith only [(mul_le_of_le_one_left (abs_nonneg (F-1)) (sub_le_self 1 ht.1)).trans h₀]
    | succ r =>
      have h₀ := ih htail r
      have h₁ := ih htail (r+1)
      change |F-(truncProduct r hs).eval x| ≤ T^(r+1) at h₀
      change |F-(truncProduct (r+1) hs).eval x| ≤ T^(r+1+1) at h₁
      simp only [truncProduct,eval_sub,eval_mul,List.map_cons,List.prod_cons,List.sum_cons]
      change |(1-t)*F-((truncProduct (r+1) hs).eval x-t*(truncProduct r hs).eval x)| ≤ (t+T)^(r+1+1)
      rw [show (1-t)*F-((truncProduct (r+1) hs).eval x-t*(truncProduct r hs).eval x)
        = (F-(truncProduct (r+1) hs).eval x)-t*(F-(truncProduct r hs).eval x) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg ht.1]
      apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ ht.1)).trans
      rw [pow_succ T,show T^(r+1)*T+t*T^(r+1)=(t+T)*T^(r+1) by ring,pow_succ (t+T)]
      simpa only [mul_comm (t+T)] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT (le_add_of_nonneg_left ht.1) (r+1)) (add_nonneg ht.1 hT)

private noncomputable def hazards (n b : ℕ) (A : ℝ[X]) : List ℝ[X] :=
  (List.range b).map fun (i : ℕ) => C (1/(n:ℝ))*(A+C (i:ℝ))

private theorem hazard_geometry {n b a : ℕ} (hn : 0< n) (ha : a+b≤ n) (A : ℝ[X])
    (hA : A.natDegree ≤ 1) (x : ℝ) (hx : A.eval x=a) :
    (∀ h ∈ hazards n b A, h.natDegree≤1 ∧ 0≤ h.eval x ∧ h.eval x≤1) ∧
    ((hazards n b A).map (fun h => h.eval x)).sum ≤ (b:ℝ)*(a+b)/n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh (h : ℝ[X]) (hh : h ∈ hazards n b A) :
      h.natDegree ≤ 1 ∧ 0≤ h.eval x ∧ h.eval x ≤ ((a:ℝ)+b)/n := by
    unfold hazards at hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    have hi' : i < b := List.mem_range.mp hi
    simp only [eval_mul,eval_C,eval_add,hx]
    refine ⟨?_,by positivity,?_⟩
    · exact (Polynomial.natDegree_C_mul_le ..).trans
        ((Polynomial.natDegree_add_le ..).trans (max_le hA (by simp)))
    · have hle : (i:ℝ) ≤ b := by exact_mod_cast hi'.le
      rw [one_div_mul_eq_div]
      gcongr
  constructor
  · intro h hp
    obtain ⟨h₁,h₂,h₃⟩ := hh h hp
    exact ⟨h₁,h₂,h₃.trans ((div_le_one hn').mpr (by exact_mod_cast ha))⟩
  · calc _ ≤ (((hazards n b A).map (fun h => h.eval x)).length:ℝ)*(((a:ℝ)+b)/n) := by
              rw [← nsmul_eq_mul]
              apply List.sum_le_length_nsmul
              intro z hz
              obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
              exact (hh p hp).2.2
         _ = _ := by simp [hazards]; ring

private theorem hazard_prod {n b a : ℕ} (hn : 0< n) (ha : a+b≤ n) (A : ℝ[X]) (x : ℝ)
    (hx : A.eval x=a) :
    ((hazards n b A).map (fun h => 1-h.eval x)).prod = finiteExtensionRatio n a b := by
  induction b with
  | zero => simp [hazards,finiteExtensionRatio]
  | succ b ih =>
    have hab : a+b ≤ n := by omega
    have he : hazards n (b+1) A = hazards n b A ++ [C (1/(n:ℝ))*(A+C (b:ℝ))] := by
      simp [hazards,List.range_succ]
    rw [he,List.map_append,List.prod_append,ih hab]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      eval_mul,eval_C,eval_add,hx,finiteExtensionRatio,Nat.descFactorial_succ,Nat.cast_mul,
      Nat.cast_sub (by omega : b≤ n-a),Nat.cast_sub (by omega : a≤ n),pow_succ]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring

/-- The product of the square and circle extension ratios admits a common
degree-r approximation in the cost k of the already occupied horizontal word.
The polynomial is independent of k and works on the whole feasible interval. -/
theorem extension_ratio_polynomial {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) (t r : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ k : ℕ, 2*(k+t)+1 ≤ d →
      |finiteExtensionRatio m k t * finiteExtensionRatio d (2*k+1) (2*t) - P.eval (k:ℝ)| ≤
        (5*(t:ℝ)*(k+t+1)/d)^(r+1) := by
  let A : ℝ[X] := C 2*X+1
  let H := hazards m t X ++ hazards d (2*t) A
  have hA : A.natDegree≤1 := (Polynomial.natDegree_add_le ..).trans (max_le ((Polynomial.natDegree_C_mul_le ..).trans (by simp)) (by simp))
  refine ⟨truncProduct r H, trunc_degree H (fun h hh => ?_) r,?_⟩
  · have degree (n b : ℕ) (B : ℝ[X]) (hB : B.natDegree≤1) (p : ℝ[X]) (hp : p∈hazards n b B) :
        p.natDegree≤1 := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_add_le ..).trans (max_le hB (by simp)))
    rcases List.mem_append.mp hh with h₁|h₂
    · exact degree m t X (by simp) h h₁
    · exact degree d (2*t) A hA h h₂
  · intro k hk
    have hkm : k+t ≤ m := by omega
    have hkd : (2*k+1)+2*t≤ d := by omega
    have hx : A.eval (k:ℝ)=((2*k+1:ℕ):ℝ) := by simp [A]
    have hs := hazard_geometry (hd.trans_le hdm) hkm X (by simp) (k:ℝ) (by simp)
    have hc := hazard_geometry hd hkd A hA (k:ℝ) hx
    have hh (p : ℝ[X]) (hp : p∈H) : 0≤ p.eval (k:ℝ) ∧ p.eval (k:ℝ)≤1 := by
      rcases List.mem_append.mp hp with h|h
      · exact (hs.1 p h).2
      · exact (hc.1 p h).2
    have he := trunc_error H (k:ℝ) hh r
    simp only [H,List.map_append,List.prod_append,List.sum_append,
      hazard_prod (hd.trans_le hdm) hkm X (k:ℝ) (by simp), hazard_prod hd hkd A (k:ℝ) hx] at he
    apply he.trans (pow_le_pow_left₀ ?_ ?_ _)
    · exact add_nonneg (List.sum_nonneg fun z hz => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; exact (hs.1 p hp).2.1)
        (List.sum_nonneg fun z hz => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; exact (hc.1 p hp).2.1)
    · have hs' := hs.2.trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hd : 0<(d:ℝ)) (by exact_mod_cast hdm : (d:ℝ) ≤ m))
      apply (add_le_add hs' hc.2).trans
      rw [←add_div,div_le_div_iff_of_pos_right (by exact_mod_cast hd : 0<(d:ℝ))]
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) t]

private noncomputable def occupiedCoefficient (γ : ℝ) (f : DerivationTree →₀ ℝ) (d m k : ℕ) :=
  weightedCovariance γ f (fun C => finiteExtensionRatio m k (graphClassCost C) *
    finiteExtensionRatio d (2*k+1) (2*graphClassCost C))

private theorem retained_polynomial {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (N r : ℕ) (hN : 2*(N+S)+1 ≤ d) :
    let f := retained b L D S
    leadingVariance γ f ≤ 1 →
    ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ k≤ N,
      |occupiedCoefficient γ f d m k-P.eval (k:ℝ)| ≤ (5*(S:ℝ)*(N+S+1)/d)^(r+1) := by
  intro f hu
  choose P hP using extension_ratio_polynomial hd hdm (r:=r)
  let q (t : DerivationTree) := γ^t.cost*(f t)^2
  have hq t : 0≤ q t := by dsimp [q]; positivity
  let Q := ∑ t ∈ f.support, C (q t)*P t.cost
  refine ⟨Q,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t _ =>
    (Polynomial.natDegree_C_mul_le ..).trans (hP t.cost).1),?_⟩
  intro k hk
  have he := retained_covariance γ b L D S hb (fun C => finiteExtensionRatio m k (graphClassCost C) *
    finiteExtensionRatio d (2*k+1) (2*graphClassCost C))
  change occupiedCoefficient γ f d m k = ∑ t∈f.support, q t*
    (finiteExtensionRatio m k t.cost * finiteExtensionRatio d (2*k+1) (2*t.cost)) at he
  rw [he]
  simp only [Q,Polynomial.eval_finsetSum,eval_mul,eval_C,←Finset.sum_sub_distrib,←mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ t ∈ f.support, q t*(5*(S:ℝ)*(N+S+1)/d)^(r+1) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' := retained_support_cost b L D S t ht
          have h0 := (hP t.cost).2 k (by omega)
          rw [abs_mul,abs_of_nonneg (hq t)]
          apply mul_le_mul_of_nonneg_left (h0.trans ?_) (hq t)
          gcongr
       _ ≤ _ := by
          rw [←Finset.sum_mul]
          apply mul_le_of_le_one_left (by positivity)
          exact (retained_leadingVariance_eq b L D S hb γ).symm.le.trans hu

open MeasureTheory Matrix VerticalLongFiniteCoefficients VerticalTailVariance
open private level_poly wordFrame from graph.polynomial.finite_forcing

private theorem native_weighted_energy {d m j : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (hj : 0< j) (w : FramedShape → ℝ) {U : ℝ}
    (hw : ∀ a : Fin j → f.support, |w (wordFrame a)|≤ U) :
    let X (v : Fin m → Fin d → ℝ) := weightedLevel v none w (properHorizontalChain f j)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤ 2*(d:ℝ)*U^2 := by
  intro X
  let coeff (a : Fin j → f.support) := (∏ i, f (a i).val)*w (wordFrame a)
  have he (v) (i k : Fin d) : X v i k = ∑ a, coeff a*(wordFrame a).toShape.matrix v i k := by
    simp only [X,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,frameOf,Option.elim_none,coeff,wordFrame,mul_assoc]
  have hi (i k : Fin d) := ((level_poly (m:=m) none w (properHorizontalChain f j) i k).pow 2).integrable
  have hsum : (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (X v i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hq t : 0≤ q t := by dsimp [q]; positivity
  have hm' : ∑ t, q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hm
  have hmass : (∑ a : Fin j → f.support, ∏ i, q (a i)) ≤ 1 := by
    rw [←Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun t _ => hq t)) (fun i _ => hm')
  have hbound : (∑ a : Fin j → f.support, (coeff a)^2*(2*γ^(∑ i, (a i).val.cost))) ≤ 2*U^2 := by
    calc _ ≤ ∑ a : Fin j → f.support, (∏ i, q (a i))*(2*U^2) := by
            apply Finset.sum_le_sum
            intro a _
            have hh := pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
            rw [sq_abs] at hh
            have hp := mul_nonneg (sq_nonneg (∏ i, f (a i).val)) (pow_nonneg hg (∑ i, (a i).val.cost))
            simp only [coeff,q,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,mul_pow]
            nlinarith only [mul_le_mul_of_nonneg_left hh hp]
         _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_of_le_one_left (by positivity) hmass
  rw [hsum]
  simp_rw [he]
  have h := (div_le_iff₀ (by exact_mod_cast hd : 0<(d:ℝ))).mp
    ((TerminalChain.arbitrary_word_second_moment hd hg hcal f hf hj coeff).trans hbound)
  exact h.trans_eq (by ring)

/-- The horizontal level with its word coefficient multiplied by a polynomial
in the sum of its child costs. The same polynomial applies at all locations. -/
noncomputable def costWeightedLevel {d m : ℕ} (P : ℝ[X]) (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  weightedLevel v none (fun τ => P.eval (τ.toShape.squares:ℝ)) (properHorizontalChain f j)

/-- Through an entire block of levels, a single polynomial in the word cost
captures the finite backtrack up to a uniform squared Frobenius error.
Inclusion–exclusion of order three gives the eighth power of the label hazard. -/
theorem polynomial_level_energy {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (b : ℕ → ℝ) (L D S J r : ℕ) (hb : b 1=0)
    (hJ : 2*(J*S+S)+1 ≤ d) :
    let f := retained b L D S
    leadingVariance γ f ≤ 1 → ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ j, 0< j → j≤ J →
      (∫ v : Fin m → Fin d → ℝ,
        let X := backtrackNormCorrection f (j+1) v - costWeightedLevel P f j v
        frobInner X X ∂gaussianSample d m) ≤ 2*(d:ℝ)*((5*(S:ℝ)*((J*S:ℕ)+S+1)/d)^(r+1))^2 := by
  intro f hu
  obtain ⟨P,hP,hp⟩ := retained_polynomial hd hdm hg b L D S hb (J*S) r hJ hu
  refine ⟨P-1,(Polynomial.natDegree_sub_le ..).trans (max_le hP (by simp)),?_⟩
  intro j hj hj'
  let w (τ : FramedShape) := normTailCoefficient γ f τ d m - P.eval (τ.toShape.squares:ℝ)
  let U := (5*(S:ℝ)*((J*S:ℕ)+S+1)/d)^(r+1)
  have hw (a : Fin j → f.support) : |w (wordFrame a)| ≤ U := by
    let k := ∑ i, (a i).val.cost
    obtain ⟨_,_,_,h₁,h₂⟩ := TerminalChain.word_fourier_geometry (by omega : 0< j) a
    change (wordFrame a).toShape.squares=k at h₁
    change (wordFrame a).toShape.circles=2*k+1 at h₂
    have hk : k≤ J*S := by
      calc k ≤ ∑ _i : Fin j, S := Finset.sum_le_sum fun i _ => retained_support_cost b L D S _ (a i).property
           _ = j*S := by simp
           _ ≤ _ := Nat.mul_le_mul_right _ hj'
    have eqW : normTailCoefficient γ f (wordFrame a) d m = occupiedCoefficient γ f d m k := by
      unfold normTailCoefficient classBacktrackRatio occupiedCoefficient
      rw [h₁,h₂]
    simpa only [w,eqW,h₁,U] using hp k hk
  have he := native_weighted_energy hd hg hcal.le f (retained_support_proper b L D S hb)
    ((retained_leadingVariance_eq b L D S hb γ).symm.le.trans hu) hj w hw
  have hX (v : Fin m → Fin d → ℝ) : backtrackNormCorrection f (j+1) v-costWeightedLevel (P-1) f j v =
      weightedLevel v none w (properHorizontalChain f j) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [backtrackNormCorrection_firstTail hd (hd.trans_le hdm) hcal]
    simp only [costWeightedLevel,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      frameOf,Option.elim_none,smul_smul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [←sub_smul]
    congr 1
    simp only [w,eval_sub,eval_one]
    ring
  simp_rw [hX]
  exact he

open Filter
open scoped Matrix.Norms.L2Operator
open Quantitative.polynomialWitness
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem witness_hazard {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let J := 2*(12*degree ε d+2)
      2*(J*S+S)+1 ≤ d ∧ 5*(S:ℝ)*((J*S:ℕ)+S+1)/d ≤ (d:ℝ)^(-(1/2:ℝ)) := by
  let C : ℝ := 10^18
  have hp := ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*C)
  filter_upwards [hp,eventually_ge_atTop (1:ℕ),(degree_tendsto hu).eventually_ge_atTop 1] with d hp hd hk
  intro S J
  let K : ℝ := degree ε d
  have hK : 1≤ K := by dsimp [K]; exact_mod_cast hk
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hS : (S:ℝ) ≤ 10000000*K := (witness_size_le hε hu d).trans (mul_le_mul_of_nonneg_right
    (by norm_num [witnessCutoff]) (Nat.cast_nonneg _))
  have hJ : (J:ℝ) ≤ 28*K := by dsimp [J,K]; push_cast; dsimp [K] at hK; linarith
  have hJS : (J:ℝ)*S ≤ (28*K)*(10000000*K) := mul_le_mul hJ hS (Nat.cast_nonneg _) (by positivity)
  have hsize : (J:ℝ)*S+S+1 ≤ 300000000*K^2 := by
    nlinarith only [hJS,hS,hK,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hK,
      mul_le_mul_of_nonneg_right hK (zero_le_one.trans hK)]
  have hgeom : 2*((J:ℝ)*S+S)+1 ≤ C*K^3 := by
    dsimp only [C]
    nlinarith only [hsize,mul_le_mul_of_nonneg_right hK (sq_nonneg K),sq_nonneg K]
  have hcharge := mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ)≤5))
    hsize (by positivity) (by positivity)
  have hcube : C*K^3 ≤ (d:ℝ)^(1/2:ℝ) := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hK) (degree_bounds hu hd).2 3
    change K^3 ≤ _ at hh
    rw [mul_pow,cube_rpow hd0.le] at hh
    calc C*K^3 ≤ (8*C)*(d:ℝ)^(1/2-ε) :=
          (mul_le_mul_of_nonneg_left hh (by dsimp [C]; positivity)).trans_eq (by ring)
         _ ≤ (d:ℝ)^ε*(d:ℝ)^(1/2-ε) := mul_le_mul_of_nonneg_right hp (by positivity)
         _ = _ := by rw [←Real.rpow_add hd0]; congr 1; ring
  constructor
  · have hl : (d:ℝ)^(1/2:ℝ) ≤ d := by simpa using Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : (1/2:ℝ)≤1)
    exact_mod_cast hgeom.trans (hcube.trans hl)
  · rw [div_le_iff₀ hd0]
    have he := Real.rpow_add hd0 (-(1/2:ℝ)) 1
    rw [Real.rpow_one,show -(1/2:ℝ)+1=1/2 by ring] at he
    rw [←he]
    push_cast
    apply le_trans _ hcube
    dsimp only [C]
    nlinarith only [hcharge,mul_nonneg (zero_le_one.trans hK) (sq_nonneg K)]

/-- On each calibrated sample, one deterministic cubic in the total child
cost suffices for the finite backtracks from location two through the low
block. At every such location the discarded operator term exceeds the
critical radius with probability at most d⁻². -/
theorem calibrated_cubic_backtrack {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∃ P : ℝ[X], P.natDegree ≤ 3 ∧ ∀ j, 0< j → j≤2*(12*degree ε d+2) →
      let f := retainedWith ε c S d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 <
        ‖backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^2) := by
  intro S
  have hbig := ((tendsto_rpow_atTop (by positivity : 0<2*η)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 512
  filter_upwards [calibrated_backtrack_inputs hε hu hs hmc,witness_hazard hε hu,hbig]
    with d ⟨hd,hm,hc,_,hv,_⟩ ⟨hJ,hcharge⟩ hbig
  let J := 2*(12*degree ε d+2)
  let γ := aspect d (m d)
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect; ring
  obtain ⟨P,hP,he⟩ := polynomial_level_energy hd hm (by dsimp [γ,aspect]; positivity) hcal
    (c d) (degree ε d) (12*degree ε d+2) (S d) J 3 hc hJ hv
  refine ⟨P,hP,?_⟩
  intro j hj hj'
  let f := retainedWith ε c S d
  let X := fun v : Fin (m d) → Fin d → ℝ => backtrackNormCorrection f (j+1) v-costWeightedLevel P f j v
  let μ := gaussianSample d (m d)
  let ρ := (d:ℝ)^(-(1/2:ℝ)+η)/16
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hi (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    simpa only [X,costWeightedLevel,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul,Matrix.add_apply,Matrix.neg_apply] using
      (backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal f (Nat.succ_pos j) i l).add
        ((level_poly none (fun τ => P.eval (τ.toShape.squares:ℝ)) (properHorizontalChain f j) i l).smul (-1))
  have hint : Integrable (fun v => frobInner (X v) (X v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ((hi i l).pow 2).integrable
  have hmark := (hint.div_const (ρ^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | ρ < ‖X v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hρ.le (show ρ<‖X v‖ from hv).le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at hmark
  have hu4 := pow_le_pow_left₀ (by positivity) hcharge 4
  have hu8 := pow_le_pow_left₀ (by positivity) hu4 2
  have hmoment := (he j hj hj').trans (mul_le_mul_of_nonneg_left hu8 (by positivity : 0≤2*(d:ℝ)))
  apply hmark.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hmoment (sq_nonneg _)).trans ?_))
  have hid : 2*(d:ℝ)*(((d:ℝ)^(-(1/2:ℝ)))^4)^2/ρ^2 = 512*(d:ℝ)^(-2-2*η) := by
    dsimp only [ρ]
    rw [div_pow]
    simp only [←Real.rpow_mul_natCast hd'.le]
    rw [show -2-2*η = 1+(-(1/2:ℝ)*4*2) - ((-(1/2:ℝ)+η)*2) by ring,
      Real.rpow_sub hd',Real.rpow_add hd',Real.rpow_one]
    norm_num
    ring
  rw [hid]
  change 512 ≤ (d:ℝ)^(2*η) at hbig
  apply (mul_le_mul_of_nonneg_right hbig (by positivity : 0≤ (d:ℝ)^(-2-2*η))).trans_eq
  rw [←Real.rpow_add hd',show 2*η+(-2-2*η)= -(2:ℝ) by ring,Real.rpow_neg hd'.le,Real.rpow_two,one_div]

end EllipsoidFitting.Roadmap.Backtrack

end

/-! ## `critical_horizontal_marked_tail` -/

section

/-! # All even trace moments from the marked collision count

At fixed moment order the location enters polynomially, and the exponential
cost is paid per individual tree. This allows polynomially many locations
even when the total cost of a replicated word is polynomial in dimension. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

/-- Cost per unit of deficit for the marked count, at order 2q and location n+1. -/
noncomputable def markedBase (q n T : ℕ) : ℝ :=
  referenceMarkedMassConstant * ((q:ℝ)+1)^16 * (3*(T:ℝ)+2)^55 * ((n:ℝ)+3)^23 * (2:ℝ)^(28*T)

private theorem marked_base_nonneg (q n T : ℕ) : 0 ≤ markedBase q n T := by
  have hc := zero_le_one.trans referenceMarkedMassConstant_one_le
  unfold markedBase
  positivity

private theorem marked_sector {d m n T q : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hT : ∀ t ∈ f.support, t.cost≤ T)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : markedBase q n T / (d:ℝ) ≤ 1/2) (C : Fin (2*q) → Bool) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)), |signedCollisionTerm d m C X|) ≤
      2*((d:ℝ)*(markedBase q n T/(d:ℝ))^q) := by
  classical
  let V := 3*T+1
  let marks := fun code : Fin (2*q) → LiteralIntervalMarkCode (n+1) V =>
    rectangularEndpointMarkFamily (n:=n) (alternatingFlip q) code
  let live := fun X : SupportedOriginalWickInput f (2*q*(n+2)) => signedCollisionTerm d m C X ≠ 0
  have vertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V := by
    intro t ht
    rw [Cactus.encode_vertexCount]
    dsimp only [V]
    have := hT t ht
    omega
  have hdef X (hx : live X) := deficit_of_nonzero hd f C X hx
  have bn := div_nonneg (marked_base_nonneg q n T) (Nat.cast_nonneg d)
  calc
    _ ≤ ∑ X, @ite ℝ (live X) (Classical.propDecidable _) (supportedOriginalWickWeight d m X) 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hl : live X
      · simpa only [hl,ite_true] using signedCollisionTerm_abs_le f C X
      · have h : signedCollisionTerm d m C X = 0 := not_ne_iff.mp hl
        simp [hl,h]
    _ = _ := supportedWick_property_mass_eq_deficit_partition (d:=d) (m:=m) (q:=q) hT live (fun X hx => by
      have := hdef X hx
      omega)
    _ ≤ _ := by
      apply finite_low_excess_mass_le (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg bn q)) q (Finset.Ico q (2*(2*q*(n+2))*T+2))
        (fun _ hz => (Finset.mem_Ico.mp hz).1)
      intro z hz
      have hqz : q ≤ z := (Finset.mem_Ico.mp hz).1
      have hm := @supportedWick_ite_sum_le_property f (2*q*(n+2)) d m
        (fun X => live X ∧ dimensionDeficit X.trees X.pattern=(z:ℤ))
        (OrientedReferenceMarkedSurvivorProperty (q:=q) (n:=n) (flip:=alternatingFlip q) (d:=d) (δ:=z) marks)
        (orientedReferenceMarkedSurvivorInputFintype f q n d z (flip:=alternatingFlip q) marks) (by
          rintro X ⟨hx,he⟩
          dsimp only [live,signedCollisionTerm] at hx
          split_ifs at hx with hs
          · exact recoveredPatternSector_survivor_property f hd X C (alternatingFlip q) hs.1 hs.2
              (right_ne_zero_of_mul hx) he (fun i => vertex _ (X.1 i).property)
          · exact (hx rfl).elim)
      apply le_trans ?_ (hm.trans ?_)
      · apply Finset.sum_le_sum
        intro X _
        split_ifs <;> exact le_rfl
      apply (orientedReferenceLiteralMarkedSurvivor_mass_le_ordered hd hf hq hqz
        (show T≤ V by dsimp [V]; omega) (show n+1≤ n+2 by omega) vertex hT (.node 0 [])
        hcal hg hu hV marks).trans
      have hqpow : ((q:ℝ)+1)^(4*q+10*(z-q)+6) ≤ ((q:ℝ)+1)^(16*z) :=
        pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) q]) (by omega)
      have vcast : (V:ℝ)+1 = 3*(T:ℝ)+2 := by dsimp [V]; push_cast; ring
      rw [vcast]
      calc _ ≤ (d:ℝ)*referenceMarkedMassConstant^z*(3*(T:ℝ)+2)^(55*z)*
                  ((n:ℝ)+3)^(23*z)*((q:ℝ)+1)^(16*z)*(2:ℝ)^(28*T*z)/(d:ℝ)^z := by
                have hc := zero_le_one.trans referenceMarkedMassConstant_one_le
                gcongr
           _ = (d:ℝ)*(markedBase q n T/(d:ℝ))^z := by
                simp only [markedBase,div_pow,mul_pow,pow_mul]; ring
           _ = ((d:ℝ)*(markedBase q n T/(d:ℝ))^q)*(markedBase q n T/(d:ℝ))^(z-q) := by
                rw [mul_assoc,←pow_add,Nat.add_sub_of_le hqz]
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bn hbase _) (by positivity)

/-- The signed two-sector random collision has a geometric bound over all
deficits at any trace order, independent of the total word cost. -/
theorem marked_trace_moment {d m n T q : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hT : ∀ t ∈ f.support, t.cost≤ T)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : markedBase q n T/(d:ℝ)≤1/2) :
    (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) ≤
      (2:ℝ)^(2*q) * (2*(d:ℝ)*(markedBase q n T/(d:ℝ))^q) := by
  rw [trace_eq_signed_terms f n hq]
  calc _ ≤ ∑ _C : Fin (2*q) → Bool, 2*((d:ℝ)*(markedBase q n T/(d:ℝ))^q) := by
             apply Finset.sum_le_sum
             intro C _
             exact (Finset.sum_le_sum (fun X _ => le_abs_self (signedCollisionTerm d m C X))).trans
               (marked_sector hd hq f hf hT hcal hg hu hV hbase C)
       _ = _ := by simp [mul_assoc]

/-- The marked trace bound at order 4q controls the operator tail at any radius. -/
theorem marked_operator_tail {d m n T q : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hT : ∀ t ∈ f.support, t.cost≤ T)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : markedBase (2*q) n T/(d:ℝ)≤1/2) {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖randomCollisionPart f (n+1) v‖} ≤
      ENNReal.ofReal ((2:ℝ)^(4*q) * (2*(d:ℝ)*(markedBase (2*q) n T / (d:ℝ))^(2*q))/r^(4*q)) := by
  apply (collision_markov d m (n+1) q (by omega) hq f hr).trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
  simpa only [←Nat.mul_assoc,show 2*2=4 by decide] using
    marked_trace_moment hd (by positivity : 0<2*q) f hf hT hcal hg hu hV hbase

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_horizontal_polynomial_levels` -/

section

/-! # Polynomial locations for collisions of trees of logarithmic cost

For locations bounded by a dimension power and individual tree costs bounded
by a multiple of log d, the marked trace count costs an explicit exponent
per unit of deficit. Choosing a fixed trace order after the desired failure
probability gives an operator tail for both random collision sectors.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments VerticalTailVariance

/-- At polynomial locations and logarithmic tree cost the per-deficit penalty
is bounded by any power above `23 a + 28 b log 2`. -/
theorem marked_base_at_polynomial_levels (q : ℕ) {a b σ : ℝ} (hb : 0 ≤ b)
    (hσ : 23*a + 28*b*Real.log 2 < σ) :
    ∀ᶠ d : ℕ in atTop, ∀ n T : ℕ, (n:ℝ)+3 ≤ (d:ℝ)^a → (T:ℝ) ≤ b*Real.log d →
      markedBase q n T ≤ (d:ℝ)^σ := by
  let δ := (σ - (23*a + 28*b*Real.log 2))/56
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hσ]
  let C := referenceMarkedMassConstant * ((q:ℝ)+1)^16
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans referenceMarkedMassConstant_one_le) (by positivity)
  have hlog := (isLittleO_log_rpow_atTop hδ).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlarge := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1),hlarge.eventually_ge_atTop (C*(3*b+2)^55),
    eventually_ge_atTop (1:ℕ)] with d hlogd hconst hd n T hn hT
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hy := Real.one_le_rpow hd1 hδ.le
  have hlogd' : Real.log d ≤ (d:ℝ)^δ := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hlogd
  have hT' : 3*(T:ℝ)+2 ≤ (3*b+2)*(d:ℝ)^δ := by
    nlinarith only [hT, mul_le_mul_of_nonneg_left hlogd' hb,hy]
  have hexp : (2:ℝ)^(28*T) ≤ (d:ℝ)^(28*b*Real.log 2) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hd0 _)).mp
    rw [Real.log_pow,Real.log_rpow hd0]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hT (Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ)))]
  have hp : C*(3*(T:ℝ)+2)^55 ≤ (d:ℝ)^δ * ((d:ℝ)^δ)^55 := by
    calc C*(3*(T:ℝ)+2)^55 ≤ C*((3*b+2)*(d:ℝ)^δ)^55 :=
             mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT' _) hC
         _ ≤ _ := by rw [mul_pow,←mul_assoc]; exact mul_le_mul_of_nonneg_right hconst (by positivity)
  unfold markedBase
  apply (mul_le_mul (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hn 23) (by positivity)
    (by positivity)) hexp (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
    ←Real.rpow_add hd0,←Real.rpow_add hd0]
  congr 1
  dsimp only [δ]
  ring

/-- Uniform inverse-polynomial operator tails through every admissible
location at a polynomial scale, on all properly normalized coefficient
families of logarithmic cost. The moment order is independent of dimension. -/
theorem marked_tail_at_polynomial_levels {a b η σ : ℝ} {q A : ℕ} (hq : 0< q)
    (hb : 0 ≤ b) (hbgt : 23*a+28*b*Real.log 2 < σ) (hσ : σ<1)
    (horder : (A:ℝ)+2 ≤ 2*(q:ℝ)*(2*η-σ)) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n T : ℕ) (γ : ℝ) (f : DerivationTree →₀ ℝ),
      (n:ℝ)+3 ≤ (d:ℝ)^a → (T:ℝ) ≤ b*Real.log d →
      (∀ t ∈ f.support, Cactus.Proper t) → (∀ t ∈ f.support, t.cost ≤ T) →
      (m:ℝ)/(d:ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 → orderedMass γ f≤1 →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart f (n+1) v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  have hsmall := (tendsto_rpow_neg_atTop (sub_pos.mpr hσ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [marked_base_at_polynomial_levels (2*q) hb hbgt,
    hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*(32:ℝ)^(4*q))]
    with d hB hhalf hd hconst m n T γ f hn hT hf htrees hc hg hu hV
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hdiv : markedBase (2*q) n T/(d:ℝ) ≤ (d:ℝ)^(σ-1) := by
    simpa only [Real.rpow_sub hd0, Real.rpow_one] using div_le_div_of_nonneg_right (hB n T hn hT) hd0.le
  have hbase0 : 0 ≤ markedBase (2*q) n T := by
    unfold markedBase
    have hpos := zero_le_one.trans referenceMarkedMassConstant_one_le
    positivity
  have hh := hdiv.trans (by simpa only [Function.comp_apply,neg_sub] using hhalf)
  have h := marked_operator_tail hd hq f hf htrees hc hg hu hV hh
    (by positivity : 0 < (d:ℝ)^(-(1/2:ℝ)+η)/16)
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmom := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hbase0 hd0.le) hdiv (2*q))
    (by positivity : (0:ℝ) ≤ 2*(d:ℝ))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ (2:ℝ)^(4*q)))
    (by positivity)).trans
  rw [div_pow,←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,div_div_eq_mul_div]
  calc _ = (2*(32:ℝ)^(4*q))*(d:ℝ)^(1-2*(q:ℝ)*(2*η-σ)) := by
             rw [show (32:ℝ)=2*16 by norm_num,mul_pow]
             rw [show 1-2*(q:ℝ)*(2*η-σ) = 1+(σ-1)*((2*q:ℕ):ℝ)-(-(1/2:ℝ)+η)*((4*q:ℕ):ℝ) by push_cast; ring,
               Real.rpow_sub hd0 (1+(σ-1)*((2*q:ℕ):ℝ)) _,Real.rpow_add hd0 1 _,Real.rpow_one]
             ring
       _ ≤ (d:ℝ)*(d:ℝ)^(1-2*(q:ℝ)*(2*η-σ)) := mul_le_mul_of_nonneg_right hconst (by positivity)
       _ = (d:ℝ)^(2-2*(q:ℝ)*(2*η-σ)) := by
             rw [show 2-2*(q:ℝ)*(2*η-σ) = 1+(1-2*(q:ℝ)*(2*η-σ)) by ring,
               Real.rpow_add hd0,Real.rpow_one]
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [horder])

/-- Explicit simultaneous range with the trace order selected after the
target exponent and failure probability. -/
theorem marked_tail_small_polynomial_levels {η : ℝ} (hη : 0<η) (hu : η≤1/4) (A : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n T : ℕ) (γ : ℝ) (f : DerivationTree →₀ ℝ),
      (n:ℝ)+3 ≤ (d:ℝ)^(η/100) → (T:ℝ) ≤ (η/100)*Real.log d →
      (∀ t ∈ f.support, Cactus.Proper t) → (∀ t ∈ f.support, t.cost ≤ T) →
      (m:ℝ)/(d:ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 → orderedMass γ f≤1 →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart f (n+1) v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (((A:ℝ)+2)/(2*η))
  have hq' := (div_lt_iff₀ (by positivity : 0<2*η)).mp hq
  have hq0 : 0< q := Nat.cast_pos.mp ((by positivity : 0<((A:ℝ)+2)/(2*η)).trans hq)
  apply marked_tail_at_polynomial_levels (σ:=η) hq0 (by positivity) _ (by linarith only [hu])
    (by linarith only [hq'])
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_le_mul_of_nonneg_left hlog hη.le,hη]

end EllipsoidFitting.Roadmap.ShortCollision

end
