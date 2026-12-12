import proof.matrix_fourth_variance
import graph.polynomial.matrix_norm_moments
import proof.seed.trace_bound

/-!
# Trace

This module collects the following parts, each in its own section:

- `trace_algebra`: Fourth trace expansion for two centered independent symmetric matrices
- `trace_independence`: Factoring the mixed fourth-trace terms for independent row matrices
- `trace_step`: A fourth trace step with the one-row directional covariance
- `trace_sum`: Fourth trace bound for any subset of independent active rows
-/

/-! ## `trace_algebra` -/

section

/-! # Fourth trace expansion for two centered independent symmetric matrices -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProductVariance
variable {d : ℕ}

private theorem trace_rotate (A B C D : Mat d) :
    (A*B*C*D).trace=(B*C*D*A).trace := by
  rw [show A*B*C*D=A*(B*C*D) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm A]

private theorem trace_alternating_le (A B : Mat d) (ha : A.IsSymm) (hb : B.IsSymm) :
    (A*B*A*B).trace ≤ (A^2*B^2).trace := by
  have hh := frobInner_self_nonneg (A*B-B*A)
  rw [frobInner_sub_right,frobInner_comm (A*B-B*A),frobInner_sub_right,
    frobInner_comm (A*B-B*A),frobInner_sub_right,frobInner_comm (A*B) (B*A)] at hh
  have hc : frobInner (B*A) (A*B)=(A*B*A*B).trace := by
    simp only [frobInner,Matrix.transpose_mul,ha.eq,hb.eq,Matrix.mul_assoc]
  rw [hc,frob_product_eq_trace_squares ha hb,frob_product_eq_trace_squares hb ha,
    Matrix.trace_mul_comm (B^2) (A^2)] at hh
  linarith

theorem trace_fourth_add_le (A B : Mat d) (ha : A.IsSymm) (hb : B.IsSymm) :
    ((A+B)^4).trace ≤ (A^4).trace+(B^4).trace+4*frobInner (A^3) B+
      4*frobInner A (B^3)+6*frobInner (A^2) (B^2) := by
  have h1 := trace_rotate B A A A
  have h2 := trace_rotate A B A A
  have h3 := trace_rotate A A B A
  have h4 := trace_rotate B A B B
  have h5 := trace_rotate B B A B
  have h6 := trace_rotate B B B A
  have h7 := trace_rotate B B A A
  have h8 := trace_rotate B A A B
  have h9 := trace_rotate A B B A
  have h10 := trace_rotate B A B A
  have h11 := trace_alternating_le A B ha hb
  simp only [frobInner,Matrix.transpose_mul,ha.eq,pow_succ,pow_zero,one_mul,
    Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,←Matrix.mul_assoc] at h11 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

theorem frob_mul_as_tests (A B : Mat d) (ha : A.IsSymm) (hb : B.IsSymm) :
    frobInner (A^2) (B^2)=
      ∑j : Fin d,(B *ᵥ (A.col j)) ⬝ᵥ (B *ᵥ (A.col j)) := by
  rw [show frobInner (A^2) (B^2)=(A^2*B^2).trace by simp [frobInner,Matrix.transpose_pow,ha.eq],
    Matrix.trace_mul_comm,←frob_product_eq_trace_squares hb ha,frobInner_eq_sum,Finset.sum_comm]
  rfl

theorem frob_as_columns (A : Mat d) : frobInner A A=∑j,A.col j ⬝ᵥ A.col j := by
  rw [frobInner_eq_sum,Finset.sum_comm]
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `trace_independence` -/

section

/-! # Factoring the mixed fourth-trace terms for independent row matrices -/
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
variable {d n m : ℕ}
abbrev RowStat (d n : ℕ) := (Fin n → Fin d → ℝ)
abbrev polyEntries (A : RowStat d n → Mat m) := ∀i j,IsPolyFn (fun v => A v i j)

theorem poly_frob {A B : RowStat d n → Mat m} (ha : polyEntries A) (hb : polyEntries B) :
    IsPolyFn (fun v => frobInner (A v) (B v)) := by
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (ha i j).mul (hb i j)))

private theorem integral_frob_unfold {A B : RowStat d n → Mat m} (ha : polyEntries A) (hb : polyEntries B) :
    (∫v,frobInner (A v) (B v) ∂gaussianSample d n)=
    ∑i : Fin m,∑j : Fin m,∫v,A v i j*B v i j ∂gaussianSample d n := by
  simp only [frobInner_eq_sum]
  rw [integral_finsetSum _ (fun i _ => (IsPolyFn.sum _ (fun j _ => (ha i j).mul (hb i j))).integrable)]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((ha i j).mul (hb i j)).integrable))

noncomputable def entryMean (A : RowStat d n → Mat m) : Mat m := fun i j => ∫v,A v i j ∂gaussianSample d n

theorem integral_frob_independent {A B : RowStat d n → Mat m} (ha : polyEntries A) (hb : polyEntries B)
    (hind : IndepFun A B (gaussianSample d n)) :
    (∫v,frobInner (A v) (B v) ∂gaussianSample d n)=frobInner (entryMean A) (entryMean B) := by
  rw [integral_frob_unfold ha hb,frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let e := fun M : Mat m => M i j
  have hme : Measurable e := by dsimp only [e]; fun_prop
  exact (hind.comp hme hme).integral_fun_mul_eq_mul_integral (ha i j).integrable.aestronglyMeasurable (hb i j).integrable.aestronglyMeasurable

theorem mean_frob_const {A : RowStat d n → Mat m} (ha : polyEntries A) (B : Mat m) :
    frobInner (entryMean A) B=(∫v,frobInner (A v) B ∂gaussianSample d n) := by
  rw [integral_frob_unfold (B:=fun _ => B) ha (fun i j => IsPolyFn.const (B i j)),frobInner_eq_sum]
  simp only [entryMean,integral_mul_const]

theorem mean_frob_square_le {A : RowStat d n → Mat m} (ha : polyEntries A)
    (hs : ∀v,(A v).IsSymm) {u : ℝ} (hu : ∀ z : Fin m → ℝ,
      (∫v,(A v *ᵥ z) ⬝ᵥ (A v *ᵥ z) ∂gaussianSample d n)≤ u*(z ⬝ᵥ z))
    (B : Mat m) (hB : B.IsSymm) :
    frobInner (B^2) (entryMean (fun v => A v^2)) ≤ u*frobInner B B := by
  rw [frobInner_comm,mean_frob_const (IsPolyFn.matrix_pow ha 2),frob_as_columns,Finset.mul_sum]
  simp_rw [frobInner_comm _ (B^2),frob_mul_as_tests B _ hB (hs _)]
  have hi (j : Fin m) : IsPolyFn (fun v => (A v *ᵥ (B.col j)) ⬝ᵥ (A v *ᵥ (B.col j))) := by
    apply IsPolyFn.sum _
    intro i _
    have h : IsPolyFn (fun v => (A v *ᵥ (B.col j)) i) := by
      change IsPolyFn (fun v => ∑ k : Fin m,A v i k * B k j)
      exact IsPolyFn.sum _ (fun k _ => (ha i k).mul (IsPolyFn.const (B k j)))
    exact h.mul h
  rw [integral_finsetSum _ (fun j _ => (hi j).integrable)]
  exact Finset.sum_le_sum (fun j _ => hu (B.col j))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `trace_step` -/

section

/-! # A fourth trace step with the one-row directional covariance -/
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
variable {d n m : ℕ}
variable {A B : RowStat d n → Mat m}

private theorem independent_powers (h : IndepFun A B (gaussianSample d n)) (p q : ℕ) :
    IndepFun (fun v => A v^p) (fun v => B v^q) (gaussianSample d n) := by
  exact h.comp (φ:=fun X : Mat m => X^p) (ψ:=fun X : Mat m => X^q) (by fun_prop) (by fun_prop)

theorem second_centered_step (pa : polyEntries A) (pb : polyEntries B)
    (hi : IndepFun A B (gaussianSample d n)) (h0 : entryMean B=0) :
    (∫v,frobInner (A v+B v) (A v+B v) ∂gaussianSample d n)=
      (∫v,frobInner (A v) (A v) ∂gaussianSample d n)+(∫v,frobInner (B v) (B v) ∂gaussianSample d n) := by
  have hcross := integral_frob_independent pa pb hi
  rw [h0,frobInner_comm,frobInner_zero_left] at hcross
  have h (v) : frobInner (A v+B v) (A v+B v)=frobInner (A v) (A v)+frobInner (B v) (B v)+2*frobInner (A v) (B v) := by
    simp only [frobInner_add_left,frobInner_add_right,frobInner_comm (B v) (A v)]
    ring
  simp_rw [h]
  rw [integral_add ((poly_frob pa pa).add (poly_frob pb pb)).integrable ((poly_frob pa pb).smul 2).integrable,
    integral_add (poly_frob pa pa).integrable (poly_frob pb pb).integrable,integral_const_mul,hcross,mul_zero,add_zero]

theorem fourth_centered_step (pa : polyEntries A) (pb : polyEntries B)
    (sa : ∀ v,(A v).IsSymm) (sb : ∀ v,(B v).IsSymm)
    (hi : IndepFun A B (gaussianSample d n)) (h0a : entryMean A=0) (h0b : entryMean B=0)
    {u : ℝ} (hu : ∀z : Fin m → ℝ,(∫v,(B v *ᵥ z) ⬝ᵥ (B v *ᵥ z) ∂gaussianSample d n)≤ u*(z ⬝ᵥ z)) :
    (∫v,((A v+B v)^4).trace ∂gaussianSample d n) ≤
      (∫v,(A v^4).trace ∂gaussianSample d n)+(∫v,(B v^4).trace ∂gaussianSample d n)+
        6*u*(∫v,frobInner (A v) (A v) ∂gaussianSample d n) := by
  have a4 := IsPolyFn.trace_pow pa 4
  have b4 := IsPolyFn.trace_pow pb 4
  have x := poly_frob (IsPolyFn.matrix_pow pa 3) pb
  have y := poly_frob pa (IsPolyFn.matrix_pow pb 3)
  have z := poly_frob (IsPolyFn.matrix_pow pa 2) (IsPolyFn.matrix_pow pb 2)
  have hx := integral_frob_independent (IsPolyFn.matrix_pow pa 3) pb (by simpa only [pow_one] using independent_powers hi 3 1)
  have hy := integral_frob_independent pa (IsPolyFn.matrix_pow pb 3) (by simpa only [pow_one] using independent_powers hi 1 3)
  rw [h0b,frobInner_comm,frobInner_zero_left] at hx
  rw [h0a,frobInner_zero_left] at hy
  have hz := integral_frob_independent (IsPolyFn.matrix_pow pa 2) (IsPolyFn.matrix_pow pb 2) (independent_powers hi 2 2)
  rw [mean_frob_const (IsPolyFn.matrix_pow pa 2)] at hz
  have hc : (∫v,frobInner (A v^2) (B v^2) ∂gaussianSample d n)≤
      u*(∫v,frobInner (A v) (A v) ∂gaussianSample d n) := by
    rw [hz,←integral_const_mul]
    exact integral_mono (poly_frob (IsPolyFn.matrix_pow pa 2) (fun i j => IsPolyFn.const ((entryMean (fun v => B v^2)) i j))).integrable
      ((poly_frob pa pa).smul u).integrable (fun v => mean_frob_square_le pb sb hu (A v) (sa v))
  have hps : polyEntries (fun v => A v+B v) := fun i j => (pa i j).add (pb i j)
  have rhs := ((((a4.add b4).add (x.smul 4)).add (y.smul 4)).add (z.smul 6))
  have ht := integral_mono (IsPolyFn.trace_pow hps 4).integrable rhs.integrable
    (fun v => trace_fourth_add_le (A v) (B v) (sa v) (sb v))
  rw [integral_add (((a4.add b4).add (x.smul 4)).add (y.smul 4)).integrable (z.smul 6).integrable,
    integral_add ((a4.add b4).add (x.smul 4)).integrable (y.smul 4).integrable,
    integral_add (a4.add b4).integrable (x.smul 4).integrable,integral_add a4.integrable b4.integrable,
    integral_const_mul,integral_const_mul,integral_const_mul,hx,hy] at ht
  linarith only [ht,hc]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `trace_sum` -/

section

/-! # Fourth trace bound for any subset of independent active rows -/
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
variable {d n m : ℕ}

theorem centered_row_sum_moments {ι : Type*} [DecidableEq ι] (Y : ι → RowStat d n → Mat m)
    (p : ∀i,polyEntries (Y i)) (sy : ∀i v,(Y i v).IsSymm)
    (hi : iIndepFun Y (gaussianSample d n)) (hmean : ∀i,entryMean (Y i)=0)
    {u c : ℝ} (hu : 0≤ u) (hdir : ∀i z,(∫v,(Y i v *ᵥ z) ⬝ᵥ (Y i v *ᵥ z) ∂gaussianSample d n)≤ u*(z ⬝ᵥ z))
    (hsq : ∀i,(∫v,frobInner (Y i v) (Y i v) ∂gaussianSample d n)≤(m:ℝ)*u)
    (hfour : ∀i,(∫v,(Y i v^4).trace ∂gaussianSample d n)≤ c) (s : Finset ι) :
    (∫v,frobInner (∑i ∈ s,Y i v) (∑i ∈ s,Y i v) ∂gaussianSample d n)≤(s.card:ℝ)*m*u ∧
    (∫v,((∑i ∈ s,Y i v)^4).trace ∂gaussianSample d n)≤(s.card:ℝ)*c+3*(s.card:ℝ)^2*m*u^2 := by
  let S := fun t : Finset ι => fun v => ∑i ∈ t,Y i v
  have ps (t : Finset ι) : polyEntries (S t) := by
    intro a b
    simp only [S,Matrix.sum_apply]
    exact IsPolyFn.sum _ (fun j _ => p j a b)
  have ss (t : Finset ι) (v) : (S t v).IsSymm := by
    change (∑j ∈ t,Y j v)ᵀ=_
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl (fun j _ => (sy j v).eq)
  have hm (t : Finset ι) : entryMean (S t)=0 := by
    ext a b
    simp only [entryMean,S,Matrix.sum_apply,Matrix.zero_apply]
    rw [integral_finsetSum _ (fun i _ => (p i a b).integrable)]
    exact Finset.sum_eq_zero (fun i _ => congrArg (fun M : Mat m => M a b) (hmean i))
  let : MeasurableAdd₂ (Mat m) := inferInstanceAs (MeasurableAdd₂ (Fin m → Fin m → ℝ))
  have him (j : ι) : Measurable (Y j) := (OriginalEstimatesProof.continuous_polynomial_matrix _ (p j)).measurable
  have hrec (t : Finset ι) :
      (∫v,frobInner (S t v) (S t v) ∂gaussianSample d n)≤(t.card:ℝ)*m*u ∧
      (∫v,(S t v^4).trace ∂gaussianSample d n)≤(t.card:ℝ)*c+3*(t.card:ℝ)^2*m*u^2 := by
    induction t using Finset.induction_on with
    | empty => simp [S,frobInner_zero_left]
    | insert j t hj ih =>
      have hsj : IndepFun (S t) (Y j) (gaussianSample d n) := by
        simpa only [S,Finset.sum_fn] using hi.indepFun_finsetSum_of_notMem him hj
      have he (v) : S (insert j t) v=S t v+Y j v := by simp [S,hj,add_comm]
      simp_rw [he]
      rw [Finset.card_insert_of_notMem hj,Nat.cast_succ]
      obtain ⟨ihs,ihf⟩ := ih
      refine ⟨?_,?_⟩
      · rw [second_centered_step (ps t) (p j) hsj (hmean j)]
        linarith only [ihs,hsq j]
      · have h := fourth_centered_step (ps t) (p j) (ss t) (sy j) hsj (hm t) (hmean j) (hdir j)
        have hv := mul_le_mul_of_nonneg_left ihs hu
        have hb : 0≤(m:ℝ)*u^2 := by positivity
        linarith only [h,ihf,hfour j,hv,hb]
  exact hrec s

theorem centered_row_sum_trace {ι : Type*} [DecidableEq ι] (Y : ι → RowStat d n → Mat m)
    (p : ∀i,polyEntries (Y i)) (sy : ∀i v,(Y i v).IsSymm)
    (hi : iIndepFun Y (gaussianSample d n)) (hmean : ∀i,entryMean (Y i)=0)
    {u c : ℝ} (hu : 0≤ u) (hdir : ∀i z,(∫v,(Y i v *ᵥ z) ⬝ᵥ (Y i v *ᵥ z) ∂gaussianSample d n)≤ u*(z ⬝ᵥ z))
    (hsq : ∀i,(∫v,frobInner (Y i v) (Y i v) ∂gaussianSample d n)≤(m:ℝ)*u)
    (hfour : ∀i,(∫v,(Y i v^4).trace ∂gaussianSample d n)≤ c) (s : Finset ι) :
    (∫v,((∑i ∈ s,Y i v)^4).trace ∂gaussianSample d n)≤(s.card:ℝ)*c+3*(s.card:ℝ)^2*m*u^2 :=
  (centered_row_sum_moments Y p sy hi hmean hu hdir hsq hfour s).2

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
