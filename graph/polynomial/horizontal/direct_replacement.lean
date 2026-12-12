import graph.polynomial.horizontal.direct
import graph.polynomial.terminal_chain
import graph.polynomial.horizontal.envelope
import graph.horizontal.space_support
import graph.polynomial.spectral_escape

/-! # Removing rare trees from the full horizontal recurrence in probability

Every selected word is evaluated with its original signed coefficient. The
tail estimate uses the exact ordered mass of words containing a rare tree.
It controls multiplication on a simultaneous event for the chain and its tail. -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalJoin.ShortTrees
open Quantitative ProperRecursion OriginalEstimatesProof BoundedTree VerticalTailVariance

private theorem power_gap {x y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ x) (hx : x ≤ 1) (j : ℕ) :
    x^j - y^j ≤ j*(x-y) := by
  induction j with
  | zero => simp
  | succ j h =>
    have hx' := h0.trans hy
    have hle := pow_le_one₀ h0 (hy.trans hx) (n:=j)
    have hgap := sub_nonneg.mpr (pow_le_pow_left₀ h0 hy j)
    rw [pow_succ,pow_succ]
    push_cast
    nlinarith only [h,mul_le_mul_of_nonneg_left hx hgap,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hy)]

private theorem bad_word_mass {α : Type*} [Fintype α] (j : ℕ) (P : α → Prop) (q : α → ℝ)
    (hn : ∀ t, 0 ≤ q t) (hm : ∑ t, q t ≤ 1) :
    ∑ a : Fin j → α, (if ∀ i, P (a i) then 0 else ∏ i, q (a i)) ≤
      j * ∑ t, (if P t then 0 else q t) := by
  classical
  let g := fun t => if P t then q t else 0
  have hgood (a : Fin j → α) : (∏ i, g (a i)) =
      if ∀ i, P (a i) then ∏ i, q (a i) else 0 := by
    split_ifs with h
    · exact Finset.prod_congr rfl (fun i _ => ite_eq_left (h i))
    · obtain ⟨i,hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hbad (a : Fin j → α) : (if ∀ i, P (a i) then 0 else ∏ i, q (a i)) =
      (∏ i, q (a i)) - ∏ i, g (a i) := by rw [hgood]; split_ifs <;> ring
  have hdiff : (∑ t, q t) - ∑ t, g t = ∑ t, (if P t then 0 else q t) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : P t <;> simp [g,ht]
  have hle : ∑ t, g t ≤ ∑ t, q t := Finset.sum_le_sum (fun t _ => by
    by_cases ht : P t <;> simp [g,ht,hn])
  have hnon : 0 ≤ ∑ t, g t := Finset.sum_nonneg fun t _ => by
    by_cases ht : P t <;> simp [g,ht,hn]
  simp_rw [hbad,Finset.sum_sub_distrib,←Fintype.sum_pow]
  simpa only [hdiff] using power_gap hnon hle hm j

noncomputable def discardedLevel {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ a : Fin s → f.support, (if ∀ i, P (a i).val then 0 else ∏ i, f (a i).val) •
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val))).toShape.matrix v

noncomputable def shortLevel {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if s = 0 then 1 else ∑ a : Fin s → f.support,
    (if ∀ i, P (a i).val then ∏ i, f (a i).val else 0) •
      (FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val))).toShape.matrix v

theorem level_partition {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    horizontalRecurrenceLevel f s v = shortLevel f P s v + discardedLevel f P s v := by
  classical
  by_cases h : s=0
  · subst s
    simp [shortLevel,discardedLevel]
  rw [horizontalRecurrenceLevel_pos f (Nat.pos_of_ne_zero h),evaluate_horizontal_tuple,shortLevel,
    ite_eq_right h,discardedLevel,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

private theorem level_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => discardedLevel f P s v i j) := by
  simp only [discardedLevel,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun a _ => BipartiteShape.matrix_isPolyFn _ i j |>.smul _)

theorem discarded_energy {d m j : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (P : DerivationTree → Prop) (hj : 0 < j) :
    (∫ v, frobInner (discardedLevel f P j v) (discardedLevel f P j v) ∂gaussianSample d m) ≤
      2*d*j*(∑ t ∈ f.support.filter (fun t => ¬P t), γ^t.cost*(f t)^2) := by
  classical
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hnon (t) : 0 ≤ q t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hsum : ∑ t : f.support, q t = orderedMass γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  let a (w : Fin j → f.support) := if ∀ i, P (w i).val then 0 else ∏ i, f (w i).val
  have hraw := TerminalChain.arbitrary_word_second_moment hd hγ hcal f hf hj a
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hkernel := (div_le_iff₀ hdR).mp hraw
  let E := fun v : Fin m → Fin d → ℝ => discardedLevel f P j v
  have hI (i k : Fin d) := ((level_poly (m:=m) f P j i k).pow 2).integrable
  have he : (∫ v, frobInner (E v) (E v) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (E v i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hI i k]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun k _ => hI i k))
  have hweight (w : Fin j → f.support) : (a w)^2*(2*γ^(∑ l, (w l).val.cost)) =
      2 * (if ∀ i, P (w i).val then 0 else ∏ i, q (w i)) := by
    dsimp only [a]
    split_ifs <;> (simp only [q,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,zero_pow,
        OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_mul,mul_zero] <;> ring)
  have hmass := bad_word_mass j (fun t : f.support => P t.val) q hnon (hsum.trans_le hm)
  have hbad : (∑ t : f.support, if P t.val then 0 else q t) =
       ∑ t ∈ f.support.filter (fun t => ¬P t), γ^t.cost*(f t)^2 := by
    rw [Finset.sum_filter]
    simpa only [q,ite_not] using (Finset.sum_coe_sort f.support
      (fun t => if P t then 0 else γ^t.cost*(f t)^2))
  rw [hbad] at hmass
  simp_rw [hweight,←Finset.mul_sum] at hkernel
  calc
    _ = _ := he
    _ ≤ _ := by simpa only [E,discardedLevel,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,a] using hkernel
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hmass hdR.le]

private theorem mulVec_sq_sum_le {d : ℕ} (X : Mat d) (y : Fin d → ℝ) :
    ∑ i, (X *ᵥ y) i ^ 2 ≤ frobInner X X * ∑ i, y i ^ 2 := by
  have he (i : Fin d) : (X *ᵥ y) i ^ 2 ≤ (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 := by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (X i) y
  calc ∑ i, (X *ᵥ y) i ^ 2 ≤ ∑ i, (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 :=
        Finset.sum_le_sum fun i _ => he i
    _ = frobInner X X * ∑ j, y j ^ 2 := by
        rw [← Finset.sum_mul, frobInner_eq_sum]
        simp only [sq]

/-- The operator norm is at most the Frobenius norm: `‖X‖² ≤ ⟨X, X⟩`. -/
theorem opNorm_sq_le_frobInner {d : ℕ} (X : Mat d) : ‖X‖ ^ 2 ≤ frobInner X X := by
  have hF := frobInner_self_nonneg X
  have hle : ‖X‖ ≤ Real.sqrt (frobInner X X) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hF, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [Matrix.ofLp_toEuclideanCLM] using mulVec_sq_sum_le X (WithLp.ofLp x)
  calc ‖X‖ ^ 2 ≤ Real.sqrt (frobInner X X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = frobInner X X := Real.sq_sqrt hF


private theorem discarded_failure {d m j : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (P : DerivationTree → Prop) (hj : 0 < j) {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | r < ‖discardedLevel f P j v‖} ≤
      ENNReal.ofReal (2*d*j*(∑ t ∈ f.support.filter (fun t => ¬P t), γ^t.cost*(f t)^2)/r^2) := by
  let E (v : Fin m → Fin d → ℝ) := frobInner (discardedLevel f P j v) (discardedLevel f P j v)
  let μ := gaussianSample d m
  let S := {v : Fin m → Fin d → ℝ | r < ‖discardedLevel f P j v‖}
  have hI : Integrable E μ := by
    simp only [E,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ((level_poly f P j i k).pow 2).integrable))
  have hh := (hI.div_const (r^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:=S) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hr.le (show r < ‖discardedLevel f P j v‖ from hv).le 2).trans
        (opNorm_sq_le_frobInner _))
  rw [integral_div] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (discarded_energy hd hγ hcal f hf hm P hj) (sq_nonneg _)))

private theorem full_level_failure {d m j : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (hj : 0 < j) {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | r < ‖horizontalRecurrenceLevel f j v‖} ≤
      ENNReal.ofReal (2*d*j/r^2) := by
  let P : DerivationTree → Prop := fun _ => False
  have he (v : Fin m → Fin d → ℝ) : horizontalRecurrenceLevel f j v = discardedLevel f P j v := by
    let : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    rw [level_partition f P j]
    simp [shortLevel,Nat.ne_of_gt hj,P]
  simp_rw [he]
  apply (discarded_failure hd hγ hcal f hf hm P hj hr).trans
  apply ENNReal.ofReal_le_ofReal
  simp only [P, not_false_eq_true,Finset.filter_true]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm) (sq_nonneg _)

/-- The actual recurrence built from the short signed words. -/
noncomputable def shortCollision {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  shortLevel f P 1 v * shortLevel f P s v - shortLevel f P (s+1) v - shortLevel f P (s-1) v

private theorem replacement_bound {d m s : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (v : Fin m → Fin d → ℝ) {B r : ℝ} (hr : 0 ≤ r)
    (h₁ : ‖horizontalRecurrenceLevel f 1 v‖ ≤ B) (hs : ‖horizontalRecurrenceLevel f s v‖ ≤ B)
    (hR₁ : ‖discardedLevel f P 1 v‖ ≤ r) (hRs : ‖discardedLevel f P s v‖ ≤ r)
    (hRnext : ‖discardedLevel f P (s+1) v‖ ≤ r) (hRprev : ‖discardedLevel f P (s-1) v‖ ≤ r) :
    ‖semicircleCollision f s v - shortCollision f P s v‖ ≤ r*B + (B+r)*r + r+r := by
  let H := fun j => horizontalRecurrenceLevel f j v
  let T := fun j => shortLevel f P j v
  let R := fun j => discardedLevel f P j v
  have h j : H j = T j + R j := level_partition f P j v
  have ht : ‖T 1‖ ≤ B+r := by
    have he : T 1 = H 1 - R 1 := eq_sub_of_add_eq (h 1).symm
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add h₁ hR₁)
  have he : semicircleCollision f s v - shortCollision f P s v =
      R 1 * H s + T 1 * R s - R (s+1) - R (s-1) := by
    change evaluate v f * H s - H (s+1) - H (s-1) - (T 1*T s - T (s+1)-T (s-1)) = _
    rw [←horizontalRecurrenceLevel_one f v,show horizontalRecurrenceLevel f 1 v = T 1+R 1 from h 1,
      h s,h (s+1),h (s-1)]
    noncomm_ring
  rw [he]
  apply (norm_sub_le _ _).trans (add_le_add _ hRprev)
  apply (norm_sub_le _ _).trans (add_le_add _ hRnext)
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hR₁ hs (norm_nonneg _) hr)) ((norm_mul_le _ _).trans
    (mul_le_mul ht hRs (norm_nonneg _) (by linarith only [(norm_nonneg _).trans h₁,hr]))))

/-- Joint failure estimate for every collision up to the terminal detector.
The two radii describe the full and discarded horizontal words. -/
theorem replacement_failure {d m J : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (P : DerivationTree → Prop) {b B r : ℝ}
    (hbad : ∑ t ∈ f.support.filter (fun t => ¬P t), γ^t.cost*(f t)^2 ≤ b)
    (hB : 0 < B) (hr : 0 < r) :
    gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 J,
      r*B + (B+r)*r + r+r < ‖semicircleCollision f s v - shortCollision f P s v‖} ≤
      ENNReal.ofReal ((J:ℝ)*(2*d*J/B^2 + 2*d*J*b/r^2)) := by
  let μ := gaussianSample d m
  let U (j : ℕ) := {v : Fin m → Fin d → ℝ | B < ‖horizontalRecurrenceLevel f j v‖ ∨
    r < ‖discardedLevel f P j v‖}
  have hU j (hj : j ∈ Finset.Icc 1 J) :
      μ (U j) ≤ ENNReal.ofReal (2*d*J/B^2 + 2*d*J*b/r^2) := by
    have e := Finset.mem_Icc.mp hj
    have ha := full_level_failure hd hγ hcal f hf hm (by omega : 0< j) hB
    have hb := discarded_failure hd hγ hcal f hf hm P (by omega : 0< j) hr
    apply (measure_union_le _ _).trans ((add_le_add ha hb).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by
      exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)))) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hle : (j:ℝ) ≤ J := by exact_mod_cast e.2
    have hb0 : 0 ≤ b := (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))).trans hbad
    gcongr
  have hs : {v : Fin m → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 J,
      r*B+(B+r)*r+r+r < ‖semicircleCollision f s v - shortCollision f P s v‖}
      ⊆ ⋃ j ∈ Finset.Icc 1 J, U j := by
    rintro v ⟨s,hs,hfail⟩
    by_contra hU
    have hE (j : ℕ) (hj : j ∈ Finset.Icc 1 J) :
        ‖horizontalRecurrenceLevel f j v‖ ≤ B ∧ ‖discardedLevel f P j v‖ ≤ r := by
      have h := fun h => hU (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩)
      exact ⟨le_of_not_gt fun hh => h (Or.inl hh), le_of_not_gt fun hh => h (Or.inr hh)⟩
    have hh := Finset.mem_Ico.mp hs
    have h₁ := hE 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have hss := hE s (Finset.mem_Icc.mpr ⟨hh.1,by omega⟩)
    have hprev : ‖discardedLevel f P (s-1) v‖ ≤ r := by
      by_cases h : s-1=0
      · simp [h,discardedLevel,hr.le]
      · exact (hE _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2
    exact hfail.not_ge (replacement_bound f P v hr.le h₁.1 hss.1 h₁.2 hss.2
      (hE _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2 hprev)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J, μ (U j) := (measure_mono hs).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ Finset.Icc 1 J, ENNReal.ofReal (2*d*J/B^2 + 2*d*J*b/r^2) := Finset.sum_le_sum hU
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp


private theorem radius_bound {x : ℝ} (hx : 1 ≤ x) :
    (1/x^4)*x^2 + (x^2+1/x^4)*(1/x^4)+1/x^4+1/x^4 ≤ 5/x^2 := by
  have hp : 0< x := by linarith
  field_simp
  have h₂ := one_le_pow₀ hx (n:=2)
  have h₆ := one_le_pow₀ hx (n:=6)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le 4)
  nlinarith only [h₆,h₄]

private theorem failure_bound {x J : ℝ} (hx : 1 ≤ x) (hJ : J ≤ x) (hn : 0 ≤ J) :
    J*(2*x*J/(x^2)^2 + 2*x*J*(10/x^80)/(1/x^4)^2) ≤ 22/x := by
  have hp : 0< x := by linarith
  calc
    _ ≤ x*(2*x*x/(x^2)^2 + 2*x*x*(10/x^80)/(1/x^4)^2) := by
      apply mul_le_mul hJ _ (by positivity) hp.le
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity))
          (by positivity)) (sq_nonneg _))
    _ = 2/x + 20/x^69 := by field_simp; ring
    _ ≤ 2/x + 20/x := add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20) hp
      (by simpa using (pow_le_pow_right₀ hx (show 1 ≤ 69 by decide)))) _
    _ = _ := by ring

/-- At both actual sample sizes, replacing every level by its restriction to
logarithmic tree height and stem length costs at most five over dimension
squared, simultaneously across the detector, except on probability
twenty-two over dimension. -/
theorem polynomial_witness_short_collision : ∀ᶠ d : ℕ in atTop,
    let P := InShortFamily (12*polynomialDegree d+2) (logarithmicTreeCap d) (logarithmicTreeCap d)
    let J := polynomialEscapeLength polynomialDegree d
    let failure (m : ℕ) (f : DerivationTree →₀ ℝ) := gaussianSample d m
      {v | ∃ s ∈ Finset.Ico 1 J, 5/(d:ℝ)^2 < ‖semicircleCollision f s v - shortCollision f P s v‖}
    failure (polynomialWitness.sampleMinus d) (polynomialWitness.primalExpansion d) ≤ ENNReal.ofReal (22/(d:ℝ)) ∧
    failure (polynomialWitness.samplePlus d) (polynomialWitness.dualExpansion d) ≤ ENNReal.ofReal (22/(d:ℝ)) := by
  have hdim := (polynomialDegree.pow_div_dimension 2 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hdim
  filter_upwards [hdim.eventually_le_const (by norm_num : (0:ℝ) < 1/35000),
    eventually_ge_atTop (1:ℕ),polynomial_witness_short_mass,polynomialWitness.eventually_primal_variance,
    polynomialWitness.eventually_dual_variance,polynomialWitness.eventually_primal_coefficients,
    polynomialWitness.eventually_dual_coefficients] with d hdim hd hbad hmin hplus hcm hcp
  let J := polynomialEscapeLength polynomialDegree d
  let T := logarithmicTreeCap d
  let P := InShortFamily (12*polynomialDegree d+2) T T
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hp : 0<(d:ℝ) := by linarith
  have hJ : (J:ℝ) ≤ d := by
    have hh := (div_le_iff₀ hp).mp hdim
    have hw := escape_length_le_square hd
    change (J:ℝ)+2 ≤ 35000*(polynomialDegree d:ℝ)^2 at hw
    linarith only [hh,hw]
  have aux (m : ℕ) (c : ℕ → ℝ) (hc : c 1=0) :
      let f := retained c (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d)
      leadingVariance (aspect d m) f ≤ 1 → excludedMass (aspect d m) f P ≤ 10/(d:ℝ)^80 →
      gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 J,
        5/(d:ℝ)^2 < ‖semicircleCollision f s v - shortCollision f P s v‖} ≤ ENNReal.ofReal (22/(d:ℝ)) := by
    intro f hv hbad
    have hm : orderedMass (aspect d m) f ≤ 1 := by
      rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
      exact hv
    have hcal : (m:ℝ)/(d:ℝ)^2 = aspect d m/2 := by unfold aspect; ring
    have hall := replacement_failure (J:=J) (by omega : 0< d) (by unfold aspect; positivity) hcal.le
      f (retained_support_proper _ _ _ _ hc) hm P (b:=10/(d:ℝ)^80) hbad
      (B:=(d:ℝ)^2) (r:=1/(d:ℝ)^4) (by positivity) (by positivity)
    apply le_trans _ (hall.trans (ENNReal.ofReal_le_ofReal (failure_bound hd' hJ (Nat.cast_nonneg _))))
    apply measure_mono
    rintro v ⟨s,hs,he⟩
    exact ⟨s,hs,(radius_bound hd').trans_lt he⟩
  exact ⟨aux _ _ hcm.1 hmin.2 hbad.1,aux _ _ hcp.1 hplus.2 hbad.2⟩

end EllipsoidFitting.Graph.HorizontalJoin.ShortTrees
