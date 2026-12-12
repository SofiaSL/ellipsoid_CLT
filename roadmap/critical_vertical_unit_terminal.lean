import roadmap.critical_vertical_unit_path

/-! A fresh terminal Gaussian row contributes one centered trace-free feature.
Integrating the last edge restricts its label to rows already used by the walk
prefix or the test polynomial. -/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse AngularProjection

open private traceFreeGram_poly sub_poly from roadmap.angular
open private gram_rows from roadmap.critical_vertical_path_mean
variable {d m : ℕ}

private theorem feature_poly (t : Fin m) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => traceFreeRankOne v t a b) := by
  simp only [traceFreeRankOne,Matrix.sub_apply,vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,
    dotProduct,div_eq_mul_inv]
  exact sub_poly ((IsPolyFn.coord t a).mul (IsPolyFn.coord t b))
    (((IsPolyFn.sum _ fun c _ => (IsPolyFn.coord t c).mul (IsPolyFn.coord t c)).mul
      (IsPolyFn.const _)).mul (IsPolyFn.const _))

private theorem fresh_feature_zero (hd : 0 < d) (t : Fin m) (a b : Fin d)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i, i ≠ t → v i = w i) → Q v = Q w) :
    (∫ v, traceFreeRankOne v t a b * Q v ∂gaussianSample d m) = 0 := by
  cases m with
  | zero => exact Fin.elim0 t
  | succ m =>
    apply integral_fresh_mul_zero (gaussianPoint d) t _ _ ((feature_poly t a b).mul hQ).integrable
    · intro w
      let F := fun x : Fin d → ℝ => traceFreeRankOne (fun _ : Fin 1 => x) 0 a b
      have hF : Continuous F := by
        simp only [F,traceFreeRankOne,Matrix.sub_apply,vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,dotProduct]
        fun_prop
      have hmean := integral_comp_eval (μ:=fun _ : Fin 1 => gaussianPoint d) (i:=0) hF.aestronglyMeasurable
      have hc : (∫ x, F x ∂gaussianPoint d) = 0 := hmean.symm.trans
        (integral_traceFreeRankOne_entry hd.ne' (0 : Fin 1) a b)
      convert hc using 1
      apply integral_congr_ae
      filter_upwards with x
      simp [F,traceFreeRankOne]
    · intro w
      refine ⟨Q (t.insertNth 0 w),fun x => hq _ _ fun i hi => ?_⟩
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp

/-- A terminal edge to a fresh row vanishes against any polynomial in the
remaining rows, even when the preceding row is used many times. -/
theorem fresh_gram_edge_zero (hd : 0 < d) (r t : Fin m) (hrt : r ≠ t)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i, i ≠ t → v i = w i) → Q v = Q w) :
    (∫ v, Q v * traceFreeGram v r t ∂gaussianSample d m) = 0 := by
  simp_rw [traceFreeGram_apply_eq_frob hd.ne',frobInner_eq_sum,Finset.mul_sum]
  have hi (a b : Fin d) := (hQ.mul ((feature_poly r a b).mul (feature_poly t a b))).integrable
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  apply Finset.sum_eq_zero
  intro b _
  have he := fresh_feature_zero hd t a b (fun v => Q v * traceFreeRankOne v r a b)
    (hQ.mul (feature_poly r a b)) (fun v w h => by simp only [hq v w h,traceFreeRankOne,h r hrt])
  convert he using 1
  apply integral_congr_ae
  filter_upwards with v
  ring

/-- After integrating against a test on S, the final Gram edge need only sum
over terminal labels already in S. -/
theorem unit_last_step_pruned (hd : 0 < d) (S : Finset (Fin m)) (r : Fin m) (hr : r ∈ S)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * ((traceFreeGram v *ᵥ 1) r) ∂gaussianSample d m) =
      ∫ v, Q v * (∑ t ∈ S, traceFreeGram v r t) ∂gaussianSample d m := by
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,Finset.mul_sum]
  have hi (t : Fin m) := (hQ.mul (traceFreeGram_poly hd r t)).integrable
  rw [integral_finsetSum _ (fun t _ => hi t),integral_finsetSum _ (fun t _ => hi t)]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) _ (fun _ _ => rfl)
  intro t ht
  have hn := (Finset.mem_sdiff.mp ht).2
  apply fresh_gram_edge_zero hd r t (fun e => hn (e ▸ hr)) Q hQ
  exact fun v w hh => hq v w fun i hi => hh i (fun e => hn (e ▸ hi))

open private gaussian_quad_mul gaussian_quad_mul_integrable from proof.polynomial.vertical.deleted.active_fourth
open private frobInner_smul_right from graph.gram_positive_rank_one_decomposition

private theorem edge_as_quadratic (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (r t : Fin m) :
    traceFreeGram v r t = v t ⬝ᵥ (traceFreeRankOne v r *ᵥ v t) := by
  rw [traceFreeGram_apply_eq_frob hd]
  conv_lhs => arg 2; unfold traceFreeRankOne
  rw [frobInner_sub_right,frobInner_smul_right,frobInner_one_right,trace_traceFreeRankOne hd,
    mul_zero,sub_zero,ProjectedIdentityRotation.frobInner_vecMulVec_same_eq_quadratic]

/-- If two paths share a terminal row fresh to both prefixes, integrate it
out exactly. It contracts the two preceding rows to one Gram entry, with
coefficient 2/d², including when the preceding rows agree. -/
theorem shared_fresh_gram_edges (hd : 0 < d) (r s t : Fin m) (hrt : r ≠ t) (hst : s ≠ t)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i, i ≠ t → v i = w i) → Q v = Q w) :
    (∫ v, Q v * (traceFreeGram v r t * traceFreeGram v s t) ∂gaussianSample d m) =
      (2/(d:ℝ)^2) * ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m := by
  cases m with
  | zero => exact Fin.elim0 t
  | succ m =>
    let κ := 2/(d:ℝ)^2
    let F := fun (v : Fin (m+1) → Fin d → ℝ) =>
      traceFreeGram v r t * traceFreeGram v s t - κ*traceFreeGram v r s
    have hp := (traceFreeGram_poly hd r t).mul (traceFreeGram_poly hd s t)
    have hF : IsPolyFn F := sub_poly hp ((traceFreeGram_poly hd r s).smul κ)
    have hz : (∫ v, F v * Q v ∂gaussianSample d (m+1)) = 0 := by
      apply integral_fresh_mul_zero (gaussianPoint d) t _ _ (hF.mul hQ).integrable
      · intro w
        let u : Fin (m+1) → Fin d → ℝ := t.insertNth 0 w
        let A := traceFreeRankOne u r
        let B := traceFreeRankOne u s
        have fixed (i : Fin (m+1)) (hi : i ≠ t) (x : Fin d → ℝ) :
            traceFreeRankOne (t.insertNth x w) i = traceFreeRankOne u i := by
          obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
          simp [traceFreeRankOne,u]
        have he (x : Fin d → ℝ) : F (t.insertNth x w) =
            (x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (B *ᵥ x))-κ*frobInner A B := by
          simp only [F,edge_as_quadratic hd.ne' _ r t,edge_as_quadratic hd.ne' _ s t,
            traceFreeGram_apply_eq_frob hd.ne',fixed r hrt,fixed s hst,Fin.insertNth_apply_same,A,B]
        simp_rw [he]
        rw [integral_sub (gaussian_quad_mul_integrable _ _) (integrable_const _),
          gaussian_quad_mul (traceFreeRankOne_isSymm u r) (traceFreeRankOne_isSymm u s),
          integral_const,probReal_univ,one_smul]
        simp [A,B,trace_traceFreeRankOne hd.ne',κ,div_eq_mul_inv,mul_assoc,mul_comm]
      · intro w
        refine ⟨Q (t.insertNth 0 w),fun x => hq _ _ fun i hi => ?_⟩
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
        simp
    have he (v : Fin (m+1) → Fin d → ℝ) : F v * Q v =
        Q v * (traceFreeGram v r t * traceFreeGram v s t)-κ*(Q v * traceFreeGram v r s) := by
      dsimp only [F]; ring
    simp_rw [he] at hz
    rw [integral_sub (hQ.mul hp).integrable ((hQ.mul (traceFreeGram_poly hd r s)).integrable.const_mul κ),
      integral_const_mul] at hz
    exact sub_eq_zero.mp hz

private theorem unmatched_edges_zero (hd : 0 < d) (r s t u : Fin m) (S : Finset (Fin m))
    (hr : r ∈ S) (hs : s ∈ S) (ht : t ∉ S) (hu : u ≠ t)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * (traceFreeGram v r t * traceFreeGram v s u) ∂gaussianSample d m) = 0 := by
  have hz := fresh_gram_edge_zero hd r t (fun e => ht (e ▸ hr))
    (fun v => Q v * traceFreeGram v s u) (hQ.mul (traceFreeGram_poly hd s u))
    (fun v w h => congrArg₂ (· * ·) (hq _ _ (fun i hi => h i (fun e => ht (e ▸ hi))))
      (gram_rows hd s u _ _ (h s (fun e => ht (e ▸ hs))) (h u hu)))
  convert hz using 1
  apply integral_congr_ae
  filter_upwards with v
  ring

/-- Integrate the two terminal sums exactly. In the first term both terminal
labels belong to the previously used set. All previously unused labels give
one contracted Gram entry with the calibrated coefficient 2(m−|S|)/d². -/
theorem unit_last_steps_contracted (hd : 0 < d) (S : Finset (Fin m)) (r s : Fin m)
    (hr : r ∈ S) (hs : s ∈ S) (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * ((traceFreeGram v *ᵥ 1) r * (traceFreeGram v *ᵥ 1) s) ∂gaussianSample d m) =
      (∫ v, Q v * ((∑ t ∈ S, traceFreeGram v r t) * ∑ u ∈ S, traceFreeGram v s u)
        ∂gaussianSample d m) +
      ((m-S.card:ℕ):ℝ)*(2/(d:ℝ)^2) * ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m := by
  let A := fun t u : Fin m => ∫ v, Q v * (traceFreeGram v r t * traceFreeGram v s u) ∂gaussianSample d m
  let K := 2/(d:ℝ)^2 * ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m
  have step (t : Fin m) : (∑ u, A t u) = if t ∈ S then ∑ u ∈ S, A t u else K := by
    by_cases ht : t ∈ S
    · rw [ite_eq_left ht]
      symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) _ (fun _ _ => rfl)
      intro u hu
      have hu' := (Finset.mem_sdiff.mp hu).2
      simpa only [A,mul_comm (traceFreeGram _ s u)] using
        unmatched_edges_zero hd s r u t S hs hr hu' (fun e => hu' (e ▸ ht)) Q hQ hq
    · rw [ite_eq_right ht,Finset.sum_eq_single t]
      · exact shared_fresh_gram_edges hd r s t (fun e => ht (e ▸ hr)) (fun e => ht (e ▸ hs))
          Q hQ (fun v w h => hq v w fun i hi => h i (fun e => ht (e ▸ hi)))
      · intro u _ hut
        exact unmatched_edges_zero hd r s t u S hr hs ht hut Q hQ hq
      · simp
  have expand (U : Finset (Fin m)) :
      (∫ v, Q v * ((∑ t ∈ U, traceFreeGram v r t) * ∑ u ∈ U, traceFreeGram v s u)
        ∂gaussianSample d m) = ∑ t ∈ U, ∑ u ∈ U, A t u := by
    simp_rw [Finset.sum_mul_sum,Finset.mul_sum]
    have hi (t u : Fin m) := (hQ.mul ((traceFreeGram_poly hd r t).mul (traceFreeGram_poly hd s u))).integrable
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun u _ => hi t u))]
    exact Finset.sum_congr rfl fun t _ => integral_finsetSum _ (fun u _ => hi t u)
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one,expand,step]
  rw [Finset.sum_ite]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.filter_notMem_eq_sdiff,
    Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ,Fintype.card_fin]
  dsimp only [K]
  ring

/-- The sum of Gram walks between two occupied endpoints with k distinct
internal labels outside the occupied set. -/
noncomputable def freshGramChain (v : Fin m → Fin d → ℝ) (s : Fin m) :
    ℕ → Finset (Fin m) → Fin m → ℝ
  | 0, _, r => traceFreeGram v r s
  | k+1, S, r => ∑ t ∈ Finset.univ \ S,
      traceFreeGram v r t * freshGramChain v s k (insert t S) t

private theorem fresh_chain_poly (hd : 0 < d) (s : Fin m) (k : ℕ) (S : Finset (Fin m)) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => freshGramChain v s k S r) := by
  induction k generalizing S r with
  | zero => exact traceFreeGram_poly hd r s
  | succ k ih => exact IsPolyFn.sum _ fun t _ => (traceFreeGram_poly hd r t).mul (ih _ _)

/-- The entire sum of simple fresh internal chains contracts exactly. The
falling factorial retains the finite-sample depletion of available labels. -/
theorem fresh_chain_integral (hd : 0 < d) (s : Fin m) (k : ℕ) (S : Finset (Fin m)) (r : Fin m)
    (hr : r ∈ S) (hs : s ∈ S) (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * freshGramChain v s k S r ∂gaussianSample d m) =
      (((m-S.card).descFactorial k:ℕ):ℝ)*(2/(d:ℝ)^2)^k *
        ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m := by
  induction k generalizing S r Q with
  | zero => simp [freshGramChain]
  | succ k ih =>
    let κ := 2/(d:ℝ)^2
    let U := Finset.univ \ S
    have hcard : U.card = m-S.card := by simp [U,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    let D := ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m
    let a := m-S.card
    have step (t : Fin m) (ht : t ∈ U) :
        (∫ v, (Q v * traceFreeGram v r t) * freshGramChain v s k (insert t S) t ∂gaussianSample d m) =
          (((a-1).descFactorial k:ℕ):ℝ)*κ^k*(κ*D) := by
      have hn := (Finset.mem_sdiff.mp ht).2
      have ht' := ih (insert t S) t (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hs)
        (fun v => Q v * traceFreeGram v r t) (hQ.mul (traceFreeGram_poly hd r t))
        (fun v w h => congrArg₂ (· * ·) (hq _ _ fun i hi => h i (Finset.mem_insert_of_mem hi))
          (gram_rows hd r t _ _ (h r (Finset.mem_insert_of_mem hr)) (h t (Finset.mem_insert_self ..))))
      rw [ht',Finset.card_insert_of_notMem hn,show m-(S.card+1) = a-1 by dsimp [a]; omega]
      congr 1
      have he := shared_fresh_gram_edges hd r s t (fun e => hn (e ▸ hr)) (fun e => hn (e ▸ hs))
        Q hQ (fun v w h => hq _ _ fun i hi => h i (fun e => hn (e ▸ hi)))
      simpa only [←mul_assoc,(traceFreeGram_isSymm _).apply s t] using he
    simp only [freshGramChain,Finset.mul_sum,←mul_assoc]
    rw [integral_finsetSum _ (fun t _ => ((hQ.mul (traceFreeGram_poly hd r t)).mul
      (fresh_chain_poly hd s k (insert t S) t)).integrable)]
    change (∑ t ∈ U, _) = _
    rw [Finset.sum_congr rfl step,Finset.sum_const,nsmul_eq_mul,hcard]
    change (a:ℝ)*(_*_*(_*_)) = ((a.descFactorial (k+1):ℕ):ℝ)*κ^(k+1)*D
    cases a with
    | zero => simp
    | succ a => rw [Nat.succ_descFactorial_succ]; push_cast; ring

/-- Walks with a first return to the occupied set, including earlier labels of
the walk itself. After the first return the remaining power is unrestricted. -/
noncomputable def returningGramChain (v : Fin m → Fin d → ℝ) (s : Fin m) :
    ℕ → Finset (Fin m) → Fin m → ℝ
  | 0, _, _ => 0
  | k+1, S, r => (∑ t ∈ S, traceFreeGram v r t * ((traceFreeGram v)^(k+1)) t s) +
      ∑ t ∈ Finset.univ \ S, traceFreeGram v r t * returningGramChain v s k (insert t S) t

/-- Samplewise partition of the actual inverse-polynomial powers at the first
internal return to S or repetition of a previously introduced internal label. -/
theorem gram_power_eq_fresh_add_returning (v : Fin m → Fin d → ℝ) (s : Fin m)
    (k : ℕ) (S : Finset (Fin m)) (r : Fin m) :
    ((traceFreeGram v)^(k+1)) r s = freshGramChain v s k S r + returningGramChain v s k S r := by
  induction k generalizing S r with
  | zero => simp [freshGramChain,returningGramChain]
  | succ k ih =>
    let G := traceFreeGram v
    change (G^(k+1+1)) r s = _
    rw [pow_succ',Matrix.mul_apply]
    rw [←Finset.sum_sdiff (Finset.subset_univ S) (f:=fun t => G r t*(G^(k+1)) t s)]
    have he : (∑ t ∈ Finset.univ \ S, G r t*(G^(k+1)) t s) =
        ∑ t ∈ Finset.univ \ S, G r t * (freshGramChain v s k (insert t S) t +
          returningGramChain v s k (insert t S) t) :=
      Finset.sum_congr rfl fun t _ => congrArg (G r t * ·) (ih _ _)
    rw [he]
    simp only [returningGramChain,freshGramChain,mul_add,Finset.sum_add_distrib,G]
    ring

/-- The difference between an arbitrary Gram power and the explicit contraction
is exactly the expectation of walks having an internal return. -/
theorem gram_power_integral_eq_contraction_add_returns (hd : 0 < d) (s : Fin m) (k : ℕ)
    (S : Finset (Fin m)) (r : Fin m) (hr : r ∈ S) (hs : s ∈ S)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * ((traceFreeGram v)^(k+1)) r s ∂gaussianSample d m) =
      (((m-S.card).descFactorial k:ℕ):ℝ)*(2/(d:ℝ)^2)^k *
        (∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m) +
      ∫ v, Q v * returningGramChain v s k S r ∂gaussianSample d m := by
  have hc := fresh_chain_poly hd s k S r
  have hg := IsPolyFn.matrix_pow (traceFreeGram_poly hd) (k+1) r s
  have hR : IsPolyFn (fun v : Fin m → Fin d → ℝ => returningGramChain v s k S r) := by
    have he (v : Fin m → Fin d → ℝ) : returningGramChain v s k S r =
        ((traceFreeGram v)^(k+1)) r s - freshGramChain v s k S r := by
      rw [gram_power_eq_fresh_add_returning v s k S r]; ring
    simp_rw [he]
    exact sub_poly hg hc
  simp_rw [gram_power_eq_fresh_add_returning _ s k S r,mul_add]
  rw [integral_add (hQ.mul hc).integrable (hQ.mul hR).integrable,
    fresh_chain_integral hd s k S r hr hs Q hQ hq]

/-- Signed contribution of all simple fresh internal chains to a matrix
polynomial, with the constant polynomial term handled separately. -/
noncomputable def freshPolynomialMultiplier (p : ℝ[X]) (d m h : ℕ) : ℝ :=
  ∑ k ∈ Finset.range p.natDegree,
    p.coeff (k+1)*(((m-h).descFactorial k:ℕ):ℝ)*(2/(d:ℝ)^2)^k

/-- Exact signed remainder from walks with an internal return. -/
noncomputable def returningPolynomial (p : ℝ[X]) (v : Fin m → Fin d → ℝ)
    (S : Finset (Fin m)) (r s : Fin m) : ℝ :=
  ∑ k ∈ Finset.range p.natDegree, p.coeff (k+1)*returningGramChain v s k S r

/-- Integrated entry of any matrix polynomial, including the actual short MP
inverse polynomial. The only higher-degree expectation left is the explicit
signed first-return polynomial on the original Gaussian sample. -/
theorem polynomial_integral_eq_contraction_add_returns (hd : 0 < d) (p : ℝ[X])
    (S : Finset (Fin m)) (r s : Fin m) (hr : r ∈ S) (hs : s ∈ S)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (hQ : IsPolyFn Q)
    (hq : ∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) :
    (∫ v, Q v * aeval (traceFreeGram v) p r s ∂gaussianSample d m) =
      p.coeff 0 * (1 : Mat m) r s * (∫ v, Q v ∂gaussianSample d m) +
      freshPolynomialMultiplier p d m S.card * (∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m) +
      ∫ v, Q v * returningPolynomial p v S r s ∂gaussianSample d m := by
  let P := fun (k : ℕ) (v : Fin m → Fin d → ℝ) => Q v * ((traceFreeGram v)^k) r s
  let R := fun (k : ℕ) (v : Fin m → Fin d → ℝ) => Q v * returningGramChain v s k S r
  have hP (k : ℕ) : Integrable (P k) (gaussianSample d m) :=
    (hQ.mul (IsPolyFn.matrix_pow (traceFreeGram_poly hd) k r s)).integrable
  have hR (k : ℕ) : Integrable (R k) (gaussianSample d m) := by
    have he (v : Fin m → Fin d → ℝ) : R k v =
        P (k+1) v - Q v * freshGramChain v s k S r := by
      dsimp only [R,P]
      rw [gram_power_eq_fresh_add_returning v s k S r,mul_add]
      ring
    simp_rw [funext he]
    exact (hP (k+1)).sub (hQ.mul (fresh_chain_poly hd s k S r)).integrable
  have hp (v : Fin m → Fin d → ℝ) : Q v * aeval (traceFreeGram v) p r s =
      ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * P k v := by
    simp only [aeval_eq_sum_range,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [P]; ring
  have hr' (v : Fin m → Fin d → ℝ) : Q v * returningPolynomial p v S r s =
      ∑ k ∈ Finset.range p.natDegree, p.coeff (k+1) * R k v := by
    simp only [returningPolynomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [R]; ring
  simp_rw [hp,hr']
  rw [integral_finsetSum _ (fun k _ => (hP k).const_mul _),
    integral_finsetSum _ (fun k _ => (hR k).const_mul _),Finset.sum_range_succ']
  simp_rw [integral_const_mul]
  have h0 : (∫ v, P 0 v ∂gaussianSample d m) =
      (1:Mat m) r s * ∫ v, Q v ∂gaussianSample d m := by simp [P,integral_mul_const,mul_comm]
  rw [h0,freshPolynomialMultiplier,Finset.sum_mul]
  let G := ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m
  have he (k : ℕ) : p.coeff (k+1) * (∫ v, P (k+1) v ∂gaussianSample d m) =
      p.coeff (k+1)*(((m-S.card).descFactorial k:ℕ):ℝ)*(2/(d:ℝ)^2)^k*G +
        p.coeff (k+1) * (∫ v, R k v ∂gaussianSample d m) := by
    dsimp only [P,R,G]
    rw [gram_power_integral_eq_contraction_add_returns hd s k S r hr hs Q hQ hq]
    ring
  simp_rw [he,Finset.sum_add_distrib]
  dsimp only [G]
  ring

open private calibrated_aspect_close from roadmap.critical_vertical_unit_path

/-- On each calibrated family the contraction for k fresh internal labels has
a dimension-independent geometric bound, uniform in the occupied support. -/
theorem calibrated_fresh_chain_weight {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ (S : Finset (Fin (m d))) (k : ℕ),
      (((m d-S.card).descFactorial k:ℕ):ℝ)*(2/(d:ℝ)^2)^k ≤ (5001/10000:ℝ)^k := by
  filter_upwards [calibrated_aspect_close hε hu fam] with d h S k
  have hh : ((m d-S.card).descFactorial k:ℝ) ≤ (m d:ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_le_pow _ k).trans (Nat.pow_le_pow_left (Nat.sub_le ..) k)
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2/(d:ℝ)^2)^k)).trans
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  simpa only [aspect,mul_div_assoc,mul_comm] using h

end EllipsoidFitting.Roadmap.VerticalPolynomial
