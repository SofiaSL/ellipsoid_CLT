import roadmap.critical_remainder_first_mean
import graph.horizontal.terminal_norm
import random_matrix.hermite_contractions
import graph.peak.weight_sum
import graph.centered.hermite_copy_moments
import graph.wick.matching_edge_chart

/-!
# Critical fluctuation first

This module collects the following parts, each in its own section:

- `critical_fluctuation_first_kernel`: The covariance of two centered terminal backtracks
- `critical_fluctuation_first_rows`: Summing row collisions in the terminal backtrack covariance
- `critical_fluctuation_first_backtrack`: A terminal backtrack at arbitrary supported tree size
- `critical_fluctuation_first_calibrated`: Terminal centered-backtrack energy on the calibrated schedules
- `critical_fluctuation_first_high_wick`: Wick cancellation for labeled terminal squares at every order
-/

/-! ## `critical_fluctuation_first_kernel` -/

section

/-! # The covariance of two centered terminal backtracks

Only coordinates used by both labelings change the product of Gaussian
second moments. The exact relative factors at shared coordinates are
three, five and fifteen for indices (1,1), (1,2) and (2,2).
-/

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative

/-- Relative mixed moment of the squares of two Hermite polynomials. -/
def squareRatio (a b : Fin 3) : ℕ :=
  if a=0 ∨ b=0 then 1 else if a=1 ∧ b=1 then 3 else if a=2 ∧ b=2 then 15 else 5

private noncomputable def singleNorm (d : ℕ) (a : Fin 3) : ℝ := a.val.factorial * (1/(d:ℝ))^a.val

private theorem moment_succ (v : ℝ≥0) (n : ℕ) :
    gaussianIntegral v (X^(n+2)) = (v:ℝ)*(n+1)*gaussianIntegral v (X^n) := by
  rw [show (X:ℝ[X])^(n+2) = X*X^(n+1) by ring,gaussianIntegral_X_mul]
  simp only [derivative_X_pow,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [gaussianIntegral_C_mul]
  ring

private theorem coordinate_mixed (d : ℕ) (a b : Fin 3) :
    (∫ x : ℝ,(sampleHermite d a).eval x ^ 2 * (sampleHermite d b).eval x ^ 2
      ∂gaussianReal 0 (d:ℝ≥0)⁻¹) = singleNorm d a * singleNorm d b * squareRatio a b := by
  let v := (d:ℝ≥0)⁻¹
  let h : ℝ := 1/(d:ℝ)
  have hv : (v:ℝ)=h := by simp [v,h]
  have h6 : gaussianIntegral v (X^6)=15*h^3 := by
    rw [moment_succ v 4,gaussianIntegral_X_four,hv]; ring
  have h8 : gaussianIntegral v (X^8)=105*h^4 := by rw [moment_succ v 6,h6,hv]; ring
  have h12 : (X:ℝ[X])^2*(X^2-C h)^2 =
      X^6 - C (2*h)*X^4 + C (h^2)*X^2 := by simp only [map_pow,map_mul,map_ofNat]; ring
  have h22 : ((X:ℝ[X])^2-C h)^2*((X:ℝ[X])^2-C h)^2 =
      X^8 - C (4*h)*X^6 + C (6*h^2)*X^4 - C (4*h^3)*X^2 + C (h^4) := by simp only [map_pow,map_mul,map_ofNat]; ring
  have h2 : ((X:ℝ[X])^2-C h)^2 = X^4-C (2*h)*X^2+C (h^2) := by simp only [map_pow,map_mul,map_ofNat]; ring
  have h11 : (X:ℝ[X])^2*X^2=X^4 := by ring
  simp_rw [← Polynomial.eval_pow,← Polynomial.eval_mul]
  change gaussianIntegral v ((sampleHermite d a)^2 * (sampleHermite d b)^2) = _
  have hdef : 1/(d:ℝ) = h := rfl
  have h10 : gaussianIntegral v ((X:ℝ[X])^2) = h := (gaussianIntegral_X_two v).trans hv
  have h20 : gaussianIntegral v (((X:ℝ[X])^2-C h)^2) = 2*h^2 := by
    rw [h2,map_add,map_sub,gaussianIntegral_X_four,gaussianIntegral_C_mul,h10,gaussianIntegral_C,hv]
    ring
  have h11' : gaussianIntegral v ((X:ℝ[X])^2*X^2)=3*h^2 := by rw [h11,gaussianIntegral_X_four,hv]
  have h12' : gaussianIntegral v ((X:ℝ[X])^2*(X^2-C h)^2)=10*h^3 := by
    rw [h12,map_add,map_sub,gaussianIntegral_C_mul,gaussianIntegral_C_mul,h6,gaussianIntegral_X_four,h10,hv]
    ring
  have h21' := (congrArg (gaussianIntegral v) (mul_comm (((X:ℝ[X])^2-C h)^2) (X^2))).trans h12'
  have h22' : gaussianIntegral v ((((X:ℝ[X])^2-C h)^2)*((X^2-C h)^2))=60*h^4 := by
    rw [h22,map_add,map_sub,map_add,map_sub,h8,gaussianIntegral_C_mul,gaussianIntegral_C_mul,
      gaussianIntegral_C_mul,h6,gaussianIntegral_X_four,h10,gaussianIntegral_C,hv]
    ring
  fin_cases a <;> fin_cases b <;>
    simp only [sampleHermite_zero,sampleHermite_one,
      sampleHermite_two,hdef,one_pow,one_mul,mul_one,gaussianIntegral_one,h10,h20,h11',h12',h21',h22'] <;>
    norm_num [squareRatio,singleNorm,←hv,v,h] <;> ring

/-- Product of the local excess factors on actual sample coordinates. -/
def kernelRatio {d m : ℕ} (F G : Fin m → Fin d → Fin 3) : ℕ :=
  ∏ r, ∏ c, squareRatio (F r c) (G r c)

private theorem coordinate_square_product {d m : ℕ} (F G : Fin m → Fin d → Fin 3) :
    (∫ v, coordinateHermite F v ^ 2 * coordinateHermite G v ^ 2 ∂gaussianSample d m) =
      (∏ r, ∏ c, singleNorm d (F r c)) * (∏ r, ∏ c, singleNorm d (G r c)) * kernelRatio F G := by
  let W (r : Fin m) (c : Fin d) (x : ℝ) :=
    (sampleHermite d (F r c)).eval x ^ 2 * (sampleHermite d (G r c)).eval x ^ 2
  have he (v : Fin m → Fin d → ℝ) :
      coordinateHermite F v ^ 2 * coordinateHermite G v ^ 2 = ∏ r, ∏ c, W r c (v r c) := by
    simp only [coordinateHermite,W,Finset.prod_mul_distrib,Finset.prod_pow]
  simp_rw [he]
  change (∫ v, ∏ r, ∏ c, W r c (v r c) ∂Measure.pi (fun _ : Fin m => gaussianPoint d)) = _
  rw [integral_fintype_prod_eq_prod (fun r (row : Fin d → ℝ) => ∏ c, W r c (row c))]
  have hr (r : Fin m) : (∫ row, ∏ c, W r c (row c) ∂gaussianPoint d) =
      ∏ c, singleNorm d (F r c) * singleNorm d (G r c) * squareRatio (F r c) (G r c) := by
    change (∫ row, ∏ c, W r c (row c) ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (d:ℝ≥0)⁻¹)) = _
    rw [integral_fintype_prod_eq_prod (W r)]
    exact Finset.prod_congr rfl fun c _ => coordinate_mixed d _ _
  simp only [hr,kernelRatio,Nat.cast_prod,Finset.prod_mul_distrib]

/-- The exact centered covariance on the original sample. In particular,
labelings with disjoint coordinate supports contribute zero. -/
theorem centered_square_covariance {d m : ℕ} (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (u : Fin σ.squares ↪ Fin m) (v : Fin σ.circles ↪ Fin d) :
    (∫ x, (τ.labelingWeight x s c ^ 2-τ.hermiteNorm d) * (σ.labelingWeight x u v ^ 2-σ.hermiteNorm d)
      ∂gaussianSample d m) = τ.hermiteNorm d * σ.hermiteNorm d *
        ((kernelRatio (τ.placedIndex hτ s c) (σ.placedIndex hσ u v) : ℝ)-1) := by
  let F := τ.placedIndex hτ s c
  let G := σ.placedIndex hσ u v
  have hnorm (T : BipartiteShape) (hT : ∀ a b, T.index a b ≤ 2)
      (r : Fin T.squares ↪ Fin m) (z : Fin T.circles ↪ Fin d) :
      (∏ i, ∏ j, singleNorm d (T.placedIndex hT r z i j)) = T.hermiteNorm d :=
    T.prod_placedIndex hT r z (fun _ _ k => singleNorm d k) (by intros; simp [singleNorm])
  have he := coordinate_square_product F G
  rw [hnorm τ hτ s c,hnorm σ hσ u v] at he
  have hprod : (∫ x,τ.labelingWeight x s c ^ 2 * σ.labelingWeight x u v ^ 2 ∂gaussianSample d m) =
      τ.hermiteNorm d * σ.hermiteNorm d * kernelRatio F G := by
    simpa only [τ.labelingWeight_eq_coordinateHermite hτ,σ.labelingWeight_eq_coordinateHermite hσ] using he
  let P := (τ.labelingWeight_isPolyFn s c).pow 2
  let Q := (σ.labelingWeight_isPolyFn u v).pow 2
  simp_rw [sub_mul,mul_sub]
  repeat rw [integral_sub]
  · rw [integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul,hprod,
      τ.integral_labelingWeight_sq hτ,σ.integral_labelingWeight_sq hσ]
    change _ = τ.hermiteNorm d * σ.hermiteNorm d * kernelRatio F G - _
    ring
  · exact Q.integrable.const_mul _
  · exact integrable_const _
  · exact (P.mul Q).integrable
  · exact P.integrable.mul_const _
  · exact (P.mul Q).integrable.sub (P.integrable.mul_const _)
  · exact (Q.integrable.const_mul _).sub (integrable_const _)

private theorem ratio_bound (a b : Fin 3) : squareRatio a b ≤ 5^b.val := by
  fin_cases a <;> fin_cases b <;> decide

/-- A shared row costs at most 625 in the second-moment ratio, regardless of
the number of other rows or circle labels. Each encoded row has degree four. -/
theorem kernelRatio_le_row_product {d m : ℕ} (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (t : DerivationTree)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d)
    (u : Fin (Cactus.encode t).toShape.squares ↪ Fin m)
    (v : Fin (Cactus.encode t).toShape.circles ↪ Fin d) :
    kernelRatio (τ.placedIndex hτ s c) ((Cactus.encode t).toShape.placedIndex (Cactus.encode_index_le_two t) u v) ≤
      ∏ a, if u a ∈ Set.range s then 625 else 1 := by
  let σ := (Cactus.encode t).toShape
  let F := τ.placedIndex hτ s c
  let G := σ.placedIndex (Cactus.encode_index_le_two t) u v
  have hr (a : Fin σ.squares) :
      (∑ b, (G (u a) b).val) = 4 := by
    rw [←Cactus.encode_row_sum t a]
    symm
    apply Fintype.sum_of_injective v v.injective
    · intro b hb
      rw [show G (u a) b = 0 from σ.placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hb]
      rfl
    · intro b
      exact (congrArg Fin.val (σ.placedIndex_apply _ _ _ a b)).symm
  have he : kernelRatio F G = ∏ a, ∏ b, squareRatio (F (u a) b) (G (u a) b) := by
    unfold kernelRatio
    symm
    apply Fintype.prod_of_injective u u.injective
    · intro r hr
      exact Finset.prod_eq_one fun b _ => by
        rw [show G r b = 0 from σ.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hr _]
        simp [squareRatio]
    · intro a; rfl
  rw [he]
  apply Finset.prod_le_prod
  intro a _
  by_cases ha : u a ∈ Set.range s
  · rw [ite_eq_left ha]
    calc _ ≤ ∏ b, 5^(G (u a) b).val := Finset.prod_le_prod fun b _ => ratio_bound _ _
         _ = _ := by rw [Finset.prod_pow_eq_pow_sum,hr]; decide
  · rw [ite_eq_right ha]
    apply le_of_eq (Finset.prod_eq_one _)
    intro b _
    rw [show F (u a) b = 0 from τ.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ ha _]
    simp [squareRatio]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_rows` -/

section

/-! # Summing row collisions in the terminal backtrack covariance

For a fixed first row injection, the sum over second injections is bounded
by the binomial formula for unrestricted row maps. The subtraction of one
is retained before this enlargement, so disjoint row choices cost zero.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative

open private sum_le_sum_of_injective from graph.peak.weight_sum

private theorem row_mass {a m : ℕ} (s : Fin a ↪ Fin m) :
    (∑ r : Fin m, if r ∈ Set.range s then (625:ℝ) else 1) = m+624*a := by
  let A := Finset.univ.image s
  have hcard : A.card = a := by simp [A, Finset.card_image_of_injective _ s.injective]
  have hfun (r : Fin m) : (if r ∈ Set.range s then (625:ℝ) else 1) =
      1+(if r ∈ A then (624:ℝ) else 0) := by
    have he : r ∈ A ↔ r ∈ Set.range s := by simp [A, Set.mem_range]
    by_cases h : r ∈ A <;> norm_num [←he,h]
  simp_rw [hfun,Finset.sum_add_distrib]
  simp [hcard,mul_comm]

private theorem row_product_one_le {a b m : ℕ} (s : Fin a ↪ Fin m) (u : Fin b → Fin m) :
    1 ≤ ∏ j, if u j ∈ Set.range s then (625:ℝ) else 1 := by
  apply Finset.one_le_prod₀
  intro j _
  split_ifs <;> norm_num

/-- Sum over all second row embeddings. The available row labels m compensate
the cost of two long trees as soon as their product is small compared with m. -/
theorem row_overlap_sum_le {a b m : ℕ} (s : Fin a ↪ Fin m) :
    (∑ u : Fin b ↪ Fin m, ((∏ j, if u j ∈ Set.range s then (625:ℝ) else 1)-1)) ≤
      ((m:ℝ)+624*a)^b-(m:ℝ)^b := by
  let W (u : Fin b → Fin m) := (∏ j, if u j ∈ Set.range s then (625:ℝ) else 1)-1
  let e (u : Fin b ↪ Fin m) : Fin b → Fin m := u
  have hinj : Function.Injective e := fun u v h => Function.Embedding.ext (congrFun h)
  calc
    _ ≤ ∑ u : Fin b → Fin m, W u := sum_le_sum_of_injective e hinj (fun u => W (e u)) W
      (fun u => sub_nonneg.mpr (row_product_one_le s u)) (fun _ => le_rfl)
    _ = _ := by
      simp only [W,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow]
      rw [←Fintype.sum_pow (fun r : Fin m => if r ∈ Set.range s then (625:ℝ) else 1) b,row_mass]

/-- If 624ab ≤ m, summing the rows costs at most 1248ab/m of the unrestricted
mass. This bound holds uniformly in the sizes of both original trees. -/
theorem row_overlap_sum_linear {a b m : ℕ} (s : Fin a ↪ Fin m) (hm : 0 < m)
    (hab : 624*(a:ℝ)*b ≤ (m:ℝ)) :
    (∑ u : Fin b ↪ Fin m, ((∏ j, if u j ∈ Set.range s then (625:ℝ) else 1)-1)) ≤
      (m:ℝ)^b * (1248*a*b/m) := by
  let x := 624*(a:ℝ)/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have hb : x*b ≤ 1 := by
    dsimp [x]; rw [div_mul_eq_mul_div]; exact (div_le_one hm').mpr hab
  have hel : (1+x)^b ≤ Real.exp (x*b) := by
    rw [mul_comm x,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp x]) b
  have he : Real.exp (x*b) ≤ 1+2*(x*b) := by
    have e := (convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
      (sub_nonneg.mpr hb) (mul_nonneg h0 (Nat.cast_nonneg b)) (show (1-x*b)+x*b=1 by ring))
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at e
    have hex : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    nlinarith only [e,mul_le_mul_of_nonneg_left hex (mul_nonneg h0 (Nat.cast_nonneg b))]
  apply (row_overlap_sum_le s).trans
  have hbase : (m:ℝ)+624*a = (m:ℝ)*(1+x) := by dsimp [x]; field_simp
  rw [hbase,mul_pow]
  have h := mul_le_mul_of_nonneg_left (hel.trans he) (pow_nonneg hm'.le b)
  dsimp [x] at h
  linarith only [h,show (m:ℝ)^b*(1+2*(624*a/m*b))=(m:ℝ)^b+(m:ℝ)^b*(1248*a*b/m) by ring]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_backtrack` -/

section

/-! # A terminal backtrack at arbitrary supported tree size

The actual rooted backtrack is the centered square averaged over row and
pinned column injections, multiplied by the reversed isomorphism count.
The covariance bound charges only pairs of injected rows that intersect.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative

abbrev pinned (τ : BipartiteShape) {d : ℕ} (i : Fin d) :=
  {c : Fin τ.circles ↪ Fin d // c τ.right=i}

abbrev RootLabels (τ : BipartiteShape) (m : ℕ) {d : ℕ} (i : Fin d) :=
  (Fin τ.squares ↪ Fin m) × pinned τ i

noncomputable def centeredAtom {d m : ℕ} (τ : BipartiteShape) {i : Fin d} (L : RootLabels τ m i)
    (v : Fin m → Fin d → ℝ) :=
  τ.labelingWeight v L.1 L.2.val ^ 2 - τ.hermiteNorm d

theorem atom_poly {d m : ℕ} (τ : BipartiteShape) {i : Fin d} (L : RootLabels τ m i) :
    IsPolyFn (centeredAtom τ L) := by
  unfold centeredAtom
  simp only [sub_eq_add_neg]
  exact
    ((τ.labelingWeight_isPolyFn L.1 L.2.val).pow 2).add (IsPolyFn.const (-τ.hermiteNorm d))

/-- Sum of the centered squared Hermite weights with the right circle fixed. -/
noncomputable def rootedSquare {d m : ℕ} (τ : BipartiteShape) (i : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ L : RootLabels τ m i, centeredAtom τ L v

/-- All isomorphism choices in a terminal centered backtrack multiply the
same rooted square of the second tree. -/
theorem centeredBacktrackMatrix_entry {d m : ℕ} (τ σ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    centeredBacktrackMatrix τ σ v i j = if i=j then
      (Fintype.card (Iso τ.toShape.transpose σ.toShape):ℝ)*rootedSquare σ.toShape i v else 0 := by
  unfold centeredBacktrackMatrix
  rw [←sum_subtype_indicator]
  calc _ = (Fintype.card (Iso τ.toShape.transpose σ.toShape):ℝ) *
      ∑ s : Fin σ.toShape.squares ↪ Fin m, ∑ c : Fin σ.toShape.circles ↪ Fin d,
       if c σ.toShape.right=i ∧ c σ.toShape.right=j then σ.toShape.labelingWeight v s c ^ 2 - σ.toShape.hermiteNorm d
       else 0 := by
         rw [←sum_backtracks_right]
         apply Finset.sum_congr rfl
         intro L _
         unfold PairLabeling.entryOf
         rw [L.val.backtracks_outer_eq L.property]
         rfl
       _ = _ := by
         by_cases h : i=j
         · subst j
           rw [ite_eq_left rfl]
           simp only [and_self,rootedSquare,Fintype.sum_prod_type]
           congr 1
           apply Finset.sum_congr rfl
           intro s _
           exact (sum_subtype_indicator _ _).symm
         · have hn (c : Fin σ.toShape.circles ↪ Fin d) : ¬(c σ.toShape.right=i ∧ c σ.toShape.right=j) :=
             fun hc => h (hc.1.symm.trans hc.2)
           simp only [h,ite_false,hn,Finset.sum_const_zero,mul_zero]

private theorem pinned_card_le (τ : BipartiteShape) {d : ℕ} (i : Fin d) :
    (Fintype.card (pinned τ i):ℝ) ≤ (d:ℝ)^(τ.circles-1) := by
  have he : (Fintype.card (pinned τ i):ℝ) = ((d-1).descFactorial (τ.circles-1):ℕ) := by
    calc _ = ∑ _c : pinned τ i, (1:ℝ) := by simp
         _ = _ := (sum_subtype_indicator (fun c : Fin τ.circles ↪ Fin d => c τ.right=i) (fun _ => (1:ℝ))).trans
           (by
             convert sum_embeddings_fixed_value τ.right i using 1
             · apply Finset.sum_congr rfl; intro z _; by_cases h : z τ.right=i <;> simp [h]
             · simp)
  rw [he]
  exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le d 1) (τ.circles-1))

private theorem atom_product_le {d m : ℕ} (t : DerivationTree) (i : Fin d)
    (L H : RootLabels (Cactus.encode t).toShape m i) :
    (∫ v, centeredAtom _ L v * centeredAtom _ H v ∂gaussianSample d m) ≤
      ((Cactus.encode t).toShape.hermiteNorm d)^2 *
        ((∏ j, if H.1 j ∈ Set.range L.1 then (625:ℝ) else 1)-1) := by
  let T := (Cactus.encode t).toShape
  let ht := Cactus.encode_index_le_two t
  unfold centeredAtom
  rw [centered_square_covariance T T ht ht L.1 L.2.val H.1 H.2.val,←sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sub_le_sub_right
  have hk := kernelRatio_le_row_product T ht t L.1 L.2.val H.1 H.2.val
  have he (j) : ((if H.1 j ∈ Set.range L.1 then 625 else 1:ℕ):ℝ) =
      (if H.1 j ∈ Set.range L.1 then (625:ℝ) else 1) := by split <;> norm_num
  simpa only [Nat.cast_prod,he] using Nat.cast_le (α:=ℝ) |>.mpr hk

/-- The largest second-moment contribution for one encoded tree after summing
all of its rooted labelings. The dimension enters through the row sample m;
the tree cost appears quadratically. -/
theorem rootedSquare_second {d m : ℕ} (hm : 0 < m) (t : DerivationTree) (i : Fin d)
    (hcost : 624*(t.cost:ℝ)*t.cost ≤ (m:ℝ)) :
    let σ := Cactus.encode t
    (∫ v : Fin m → Fin d → ℝ, rootedSquare σ.toShape i v ^ 2 ∂gaussianSample d m) ≤
      (σ.toShape.hermiteNorm d * backtrackPowerFactor σ d m)^2 * (1248*(t.cost:ℝ)*t.cost/m) := by
  intro σ
  let T := σ.toShape
  let I := RootLabels T m i
  let N := T.hermiteNorm d
  let C := (1248*(t.cost:ℝ)*t.cost/(m:ℝ))
  let A (L : I) := centeredAtom T L
  let R (s u : Fin T.squares ↪ Fin m) : ℝ := ((∏ j, if u j ∈ Set.range s then (625:ℝ) else 1)-1)
  have hsq : T.squares = t.cost := Cactus.encode_squares t
  have hrow (s : Fin T.squares ↪ Fin m) : ∑ u, R s u ≤ (m:ℝ)^T.squares*C := by
    apply (row_overlap_sum_linear s hm _).trans_eq
    · simp [C,hsq]
    · simpa only [hsq] using hcost
  have hc (L H : I) : (∫ v, A L v * A H v ∂gaussianSample d m) ≤ N^2*R L.1 H.1 := by
    exact atom_product_le t i L H
  have hraw : (∫ v, rootedSquare T i v ^ 2 ∂gaussianSample d m) ≤ ∑ L : I, ∑ H : I, N^2*R L.1 H.1 := by
    have hexp (v : Fin m → Fin d → ℝ) : rootedSquare T i v ^ 2 = ∑ L : I, ∑ H : I, A L v*A H v := by
      unfold rootedSquare
      rw [sq,Finset.sum_mul]
      exact Finset.sum_congr rfl fun L _ => Finset.mul_sum ..
    simp_rw [hexp]
    rw [integral_finsetSum _ fun (L : I) _ => integrable_finsetSum _ fun (H : I) _ =>
      ((atom_poly T L).mul (atom_poly T H)).integrable]
    exact Finset.sum_le_sum fun L _ => (integral_finsetSum _ fun (H : I) _ =>
      ((atom_poly T L).mul (atom_poly T H)).integrable).le.trans (Finset.sum_le_sum fun H _ => hc L H)
  have hsum (L : I) : (∑ H : I, N^2*R L.1 H.1) ≤
      (N^2*(Fintype.card (pinned T i):ℝ))*((m:ℝ)^T.squares*C) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    calc
      _ = (N^2*(Fintype.card (pinned T i):ℝ))*(∑ u, R L.1 u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow L.1) (by positivity)
  have hrows : (Fintype.card (Fin T.squares ↪ Fin m):ℝ) ≤ (m:ℝ)^T.squares := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow m T.squares
  have hnum : (Fintype.card I:ℝ) ≤ (m:ℝ)^T.squares*(d:ℝ)^(T.circles-1) := by
    change ((Fintype.card ((_ ↪ _) × pinned T i)):ℝ) ≤ _
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hrows (pinned_card_le T i) (by positivity) (by positivity)
  apply hraw.trans ((Finset.sum_le_sum fun L _ => hsum L).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ((m:ℝ)^T.squares*(d:ℝ)^(T.circles-1))*((N^2*(d:ℝ)^(T.circles-1))*((m:ℝ)^T.squares*C)) :=
      mul_le_mul hnum (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pinned_card_le T i) (sq_nonneg _)) (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold backtrackPowerFactor; ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_calibrated` -/

section

/-! # Terminal centered-backtrack energy on the calibrated schedules

Each supported tree contributes a normalized diagonal field. After summing
the first tree, its coefficient is nonnegative and bounded by the ordered
squared coefficient mass of the second tree. The second cost moment
therefore pays the two factors of tree size in the rooted-square estimate.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Graph.ProperRecursion
  Graph.OriginalEstimatesProof Quantitative

open EllipsoidFitting.Roadmap.FirstFluctuation (pinned RootLabels centeredAtom atom_poly)
open private retained_kernel_eq_square from roadmap.critical_remainder_first_mean
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private noncomputable def scale (t : DerivationTree) (d m : ℕ) :=
  (Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m

private theorem scale_pos (t : DerivationTree) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) : 0 < scale t d m := by
  unfold scale backtrackPowerFactor
  rw [Cactus.encode_hermiteNorm]
  positivity

private noncomputable def field {d m : ℕ} (t : DerivationTree) (i : Fin d) (v : Fin m → Fin d → ℝ) :=
  rootedSquare (Cactus.encode t).toShape i v / scale t d m

private theorem field_poly {d m : ℕ} (t : DerivationTree) (i : Fin d) : IsPolyFn (field (m:=m) t i) := by
  unfold field rootedSquare
  simp only [div_eq_mul_inv]
  exact (IsPolyFn.sum _ fun L _ => atom_poly _ L).mul (IsPolyFn.const _)

private theorem field_second {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (t : DerivationTree) (i : Fin d)
    (hc : 624*(t.cost:ℝ)*t.cost ≤ m) :
    (∫ v : Fin m → Fin d → ℝ, field t i v ^ 2 ∂gaussianSample d m) ≤ 1248*(t.cost:ℝ)*t.cost/m := by
  simp only [field,div_pow,integral_div]
  apply (div_le_iff₀ (sq_pos_of_pos (scale_pos t hd hm))).mpr
  exact (rootedSquare_second hm t i hc).trans_eq (mul_comm ..)

private theorem centered_entry {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (t u : DerivationTree) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    centeredBacktrackMatrix (Cactus.encode t) (Cactus.encode u) v i i =
      Cactus.leadingCovariance γ t u * field u i v := by
  rw [centeredBacktrackMatrix_entry,ite_eq_left rfl,←backtrack_power_coefficient_eq_covariance t u hd hcal]
  rw [mul_assoc _ ((Cactus.encode u).toShape.hermiteNorm d),field]
  change _ = (_ * scale u d m) * (_ / scale u d m)
  field_simp [ne_of_gt (scale_pos u hd hm)]

private theorem weighted_square {I : Type*} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i,p i*y i)^2 ≤ (∑ i,p i)*(∑ i,p i*(y i)^2) := by
  have he (i : I) : Real.sqrt (p i) * (Real.sqrt (p i)*y i) = p i*y i := by
    rw [←mul_assoc,←sq,Real.sq_sqrt (hp i)]
  simpa only [he,mul_pow,Real.sq_sqrt (hp _)] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*y i)

/-- For each filter the complete diagonal backtrack is a mixture of the
normalized, centered rooted squares with nonnegative weights of mass at
most one. This representation works at every moment order. -/
theorem filtered_backtrack_mixture {d m : ℕ} (hd : 0< d) (hm : 0 < m)
    {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (P : DerivationTree → Prop) (i : Fin d)
    (hV : leadingVariance γ (retained b L D S) ≤ 1) :
    let f := retained b L D S
    let g := f.filter P
    ∃ wt : g.support → ℝ, (∀ u, 0≤ wt u ∧ wt u ≤ γ^u.val.cost*(f u.val)^2) ∧
      (∑ u,wt u) ≤ 1 ∧ ∀ v : Fin m → Fin d → ℝ,
        centeredBacktrackLevel g 1 v i i = ∑ u, wt u*field u.val i v := by
  intro f g
  let wt (u : g.support) := ∑ t : g.support, g t.val*g u.val*Cactus.leadingCovariance γ t.val u.val
  let p (u : DerivationTree) := γ^u.cost*(f u)^2
  have hm0 (u : g.support) : u.val ∈ f.support ∧ P u.val := by
    simpa only [g,Finsupp.support_filter,Finset.mem_filter] using u.property
  have hfg (u : g.support) : g u.val = f u.val := Finsupp.filter_apply_pos _ _ (hm0 u).2
  have hp (u : DerivationTree) : 0 ≤ p u := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hwt (u : g.support) : 0 ≤ wt u ∧ wt u ≤ p u.val := by
    have he (t : g.support) :
        g t.val*g u.val*Cactus.leadingCovariance γ t.val u.val =
          (f u.val)^2*Cactus.leadingCovariance γ u.val t.val := by
      rw [hfg t,hfg u,mul_comm (f t.val),Cactus.leadingCovariance_symm]
      exact retained_kernel_eq_square hb γ (hm0 u).1 (hm0 t).1
    have hw : wt u = (f u.val)^2 * ∑ t ∈ g.support, Cactus.leadingCovariance γ u.val t := by
      unfold wt
      simp_rw [he]
      rw [←Finset.mul_sum,Finset.sum_coe_sort]
    rw [hw]
    refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ => Cactus.leadingCovariance_nonneg hg _ _),?_⟩
    exact (mul_le_mul_of_nonneg_left (Cactus.leadingCovariance_row_le hg u.val g.support
      (fun t ht => retained_support_proper b L D S hb t (hm0 ⟨t,ht⟩).1)) (sq_nonneg _)).trans_eq (mul_comm ..)
  have subset : g.support ⊆ f.support := fun t ht => (hm0 ⟨t,ht⟩).1
  have hmass : ∑ u, wt u ≤ 1 := by
    apply (Finset.sum_le_sum fun u _ => (hwt u).2).trans
    rw [Finset.sum_coe_sort g.support p]
    apply (Finset.sum_le_sum_of_subset_of_nonneg subset fun t _ _ => hp t).trans
    exact (retained_leadingVariance_eq b L D S hb γ).symm.le.trans hV
  have he (v : Fin m → Fin d → ℝ) : centeredBacktrackLevel g 1 v i i = ∑ u,wt u*field u.val i v := by
    simp only [centeredBacktrackLevel,terminalWordSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      centered_entry hd hm hcal,wt,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  exact ⟨wt,hwt,hmass,he⟩

/-- A variance estimate at full retained tree size, for any filter, including
the cap and the logarithmic cutoff. The right side depends only on the full
retained second cost moment and the number of sampled rows. -/
theorem filtered_centered_backtrack_second {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (P : DerivationTree → Prop) (i : Fin d)
    (hS : 624*(S:ℝ)*S ≤ m) (hV : leadingVariance γ (retained b L D S) ≤ 1) :
    let f := retained b L D S
    let g := f.filter P
    (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel g 1 v i i)^2 ∂gaussianSample d m) ≤
      (1248/(m:ℝ))*FiniteForcing.costMoment γ f := by
  intro f g
  let p (u : DerivationTree) := γ^u.cost*(f u)^2
  have hp (u : DerivationTree) : 0 ≤ p u := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hm0 (u : g.support) : u.val ∈ f.support ∧ P u.val := by
    simpa only [g,Finsupp.support_filter,Finset.mem_filter] using u.property
  have subset : g.support ⊆ f.support := fun t ht => (hm0 ⟨t,ht⟩).1
  obtain ⟨wt,hwt,hmass,he⟩ := filtered_backtrack_mixture hd hm hg hcal b L D S hb P i hV
  change ∀ v : Fin m → Fin d → ℝ, centeredBacktrackLevel g 1 v i i = ∑ u : g.support, wt u*field u.val i v at he
  have hsecond (u : g.support) := field_second hd hm u.val i (by
    have h : (u.val.cost:ℝ) ≤ S := by exact_mod_cast retained_support_cost b L D S u.val (hm0 u).1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) h (by positivity) (by positivity)).trans hS)
  have hi (u : g.support) := ((field_poly (m:=m) u.val i).pow 2).integrable.const_mul (wt u)
  have hi' := ((IsPolyFn.sum Finset.univ fun (u : g.support) _ => (field_poly (m:=m) u.val i).smul (wt u)).pow 2).integrable
  simp_rw [he]
  calc
    _ ≤ ∫ v, ∑ u : g.support, wt u*(field u.val i v)^2 ∂gaussianSample d m :=
      integral_mono hi' (integrable_finsetSum _ fun u _ => hi u) fun v =>
        (weighted_square wt _ (fun u => (hwt u).1)).trans
          (mul_le_of_le_one_left (Finset.sum_nonneg fun u _ => mul_nonneg (hwt u).1 (sq_nonneg _)) hmass)
    _ = ∑ u : g.support, wt u*(∫ v : Fin m → Fin d → ℝ, (field u.val i v)^2 ∂gaussianSample d m) := by
      rw [integral_finsetSum _ fun u _ => hi u]
      simp only [integral_const_mul]
    _ ≤ (1248/(m:ℝ)) * ∑ u : g.support, p u.val*(u.val.cost:ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      calc _ ≤ p u.val*(1248*(u.val.cost:ℝ)*u.val.cost/m) := mul_le_mul (hwt u).2 (hsecond u)
                (integral_nonneg fun _ => sq_nonneg _) (hp u.val)
           _ = _ := by ring
    _ ≤ _ := by
      rw [Finset.sum_coe_sort g.support (fun u => p u * (u.cost:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg subset fun t _ _ => mul_nonneg (hp t) (sq_nonneg _)) (by positivity)

/-- All retained trees, including those passing an arbitrary additional
filter, satisfy the diagonal estimate on the calibrated data. -/
theorem calibrated_filtered_backtrack_second {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b S d).filter P) 1 v i i)^2 ∂gaussianSample d (m d)) ≤
        (1248*300000000)/(m d:ℝ) := by
  intro S
  let C := witnessCutoff+1
  have hC : 0 ≤ C := by dsimp [C]; linarith only [witnessCutoff_pos]
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ht.eventually_ge_atTop (2496*C^2)]
    with d ⟨hd,hdm,hb,_,hV,hM⟩ hg P i
  let x : ℝ := d
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hd
  have hq : ((x^(1/4:ℝ))^2) = x^(1/2:ℝ) := by
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hx)]
    norm_num
  have hsqr : (x^(1/2:ℝ))^2=x := by
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hx)]
    norm_num
  have hsize := (witness_size_le hε hu d).trans (mul_le_mul_of_nonneg_left
    ((degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (show exponent ε ≤ 1/4 by unfold exponent; linarith)) (by norm_num))) hC)
  change (S d:ℝ) ≤ C*(2*x^(1/4:ℝ)) at hsize
  have hlarge : 624*(S d:ℝ)*S d ≤ m d := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 2
    have h2 := mul_le_mul_of_nonneg_right (show 2496*C^2 ≤ x^(1/2:ℝ) from hg)
      (Real.rpow_nonneg (zero_le_one.trans hx) (1/2:ℝ))
    rw [mul_pow,mul_pow,hq] at h1
    rw [←sq,hsqr] at h2
    exact (show 624*(S d:ℝ)*S d ≤ x by nlinarith only [h1,h2]).trans (by dsimp [x]; exact_mod_cast hdm)
  apply (filtered_centered_backtrack_second hd (hd.trans_le hdm) (γ:=aspect d (m d))
    (by unfold aspect; positivity) (by unfold aspect; ring) (b d) (degree ε d)
    (12*degree ε d+2) (S d) hb P i hlarge hV).trans
  calc _ ≤ (1248/(m d:ℝ))*300000000 :=
         mul_le_mul_of_nonneg_left hM (by positivity)
       _ = _ := by ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_high_wick` -/

section

/-! # Wick cancellation for labeled terminal squares at every order

The two occurrences in a square retain separate Hermite-factor colors.
Exact centering removes all pairings with an isolated replica. Consequently
a nonzero product moment requires a shared sample row at every replica.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped Classical BigOperators NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Quantitative Wick
open EllipsoidFitting.Roadmap.FirstFluctuation (RootLabels centeredAtom)

private abbrev Colors (T : BipartiteShape) (n : ℕ) := Fin n × Fin 2 × Fin T.squares × Fin T.circles

private abbrev Slots (T : BipartiteShape) (n : ℕ) := Σ z : Colors T n, Fin (T.index z.2.2.1 z.2.2.2)

private abbrev copyNumber {T : BipartiteShape} {n : ℕ} (z : Colors T n) := z.1

private abbrev coords {T : BipartiteShape} {d m n : ℕ} {i : Fin d}
    (z : Fin n → RootLabels T m i) (a : Colors T n) : Fin m × Fin d :=
  ((z a.1).1 a.2.2.1,(z a.1).2.val a.2.2.2)

private theorem fiber_card (T : BipartiteShape) (n : ℕ) (a : Colors T n) :
    fiberCount (fun x : Slots T n => x.1) a = T.index a.2.2.1 a.2.2.2 := by
  let e : {x : Slots T n // x.1=a} ≃ Fin (T.index a.2.2.1 a.2.2.2) := {
    toFun := fun ⟨⟨a',x⟩,h⟩ => h ▸ x
    invFun := fun x => ⟨⟨a,x⟩,rfl⟩
    left_inv := by rintro ⟨⟨_,x⟩,rfl⟩; rfl
    right_inv := fun _ => rfl }
  unfold fiberCount
  convert (Fintype.card_congr e).trans (Fintype.card_fin _) using 1
  congr!

private theorem copy_square {T : BipartiteShape} {n d m : ℕ} {i : Fin d}
    (z : Fin n → RootLabels T m i) (j : Fin n) (x : Fin m → Fin d → ℝ) :
    hermiteCopyProduct (fun a : Slots T n => a.1) (coords z) (copyNumber (T:=T)) j x =
      T.labelingWeight x (z j).1 (z j).2.val ^ 2 := by
  simp only [hermiteCopyProduct,fiber_card,Fintype.prod_prod_type,copyNumber,
    ←Finset.ite_prod_one,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,labelingWeight]

/-- If even one row injection is disjoint from all other replicas, the actual
centered Gaussian moment vanishes. Otherwise it is bounded by the uncentered
product of the same concrete labelings. -/
theorem centered_atoms_le_surviving_rows {T : BipartiteShape}
    (hT : ∀ a b, T.index a b ≤ 2) {n d m : ℕ} {i : Fin d}
    (z : Fin n → RootLabels T m i) :
    (∫ x, ∏ j, centeredAtom T (z j) x ∂gaussianSample d m) ≤
      if ∀ j, ∃ k, k≠j ∧ ∃ a b,(z j).1 a=(z k).1 b then
        ∫ x, ∏ j, T.labelingWeight x (z j).1 (z j).2.val ^ 2 ∂gaussianSample d m else 0 := by
  let color (a : Slots T n) := a.1
  let copy := copyNumber (T:=T) (n:=n)
  have H := integral_centered_hermiteCopyProduct_eq_surviving color (coords z) copy
  have H' := selected_mean_product_eq_pairings color (coords z) copy (∅ : Finset (Fin n))
  simp only [color,copy,copy_square,T.integral_labelingWeight_sq hT] at H
  simp only [color,copy,copy_square,Finset.prod_empty,Finset.sdiff_empty,one_mul] at H'
  unfold centeredAtom
  rw [H]
  split_ifs with hcross
  · rw [H']
    apply Finset.sum_le_sum
    intro P _
    split_ifs with hs h h
    · rfl
    · exact False.elim (h ⟨hs.1,by simp [SelectedCopiesIsolated]⟩)
    · positivity
    · rfl
  · apply le_of_eq (Finset.sum_eq_zero _)
    intro P _
    split_ifs with h
    · apply False.elim (hcross _)
      intro j
      obtain ⟨a,ha,hp⟩ := centered_hermite_survivor_crosses (fun z : Colors T n => z.1) P h.2 j
      have he := congrArg Prod.fst (h.1 a)
      change (z (P.val a).1.1).1 (P.val a).1.2.2.1 = (z a.1.1).1 a.1.2.2.1 at he
      change a.1.1=j at ha
      subst j
      exact ⟨(P.val a).1.1,hp,a.1.2.2.1,(P.val a).1.2.2.1,he.symm⟩
    · rfl

end EllipsoidFitting.Roadmap.FirstFluctuation

end
