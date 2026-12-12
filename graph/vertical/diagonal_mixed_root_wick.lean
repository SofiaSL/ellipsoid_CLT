import graph.trace.free
import graph.vertical.initial.global.pairing
import graph.gram_positive_rank_one_decomposition

/-!
# Diagonal mixed root wick

This module collects the following parts, each in its own section:

- `tracefree_diagonal_wick`: Actual signed Wick expansion of traceless diagonal output roots
- `tracefree_root_label_sum`: Signed numerical-label sums for genuine free diagonal root classes
- `diagonal_mixed_root_wick`: Genuine scalar and trace-free roots in one original-factor Wick model
-/

/-! ## `tracefree_diagonal_wick` -/

section

/-! # Actual signed Wick expansion of traceless diagonal output roots

All existing factors and their Hermite colors remain literal.  Each
additional output root is a new degree-two Hermite factor.  Its genuine
trace-free coordinate projector is summed with its sign before any
absolute value or counting estimate.  No normal-pattern count is assumed.
-/

open MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick
open GramRankOne InitialWrapHermite

variable {A B : Type*} [Fintype A] [Fintype B] {d m : ℕ}

abbrev Factor (A B : Type*) := A ⊕ B

def degree (r : A → ℕ) : Factor A B → ℕ := Sum.elim r (fun _=>2)

def coordinate (label : A → Fin m × Fin d) (sample : B → Fin m)
    (c : B → Fin d) : Factor A B → Fin m × Fin d :=
  Sum.elim label (fun b=>(sample b,c b))

noncomputable def rootWeight (out c : B → Fin d) : ℝ :=
  ∏b,traceFreeDiagonalWeight (out b) (c b)

noncomputable def monomial (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (c : B → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : Factor A B,(sampleHermite d (degree r f)).eval
    (v (coordinate label sample c f).1 (coordinate label sample c f).2)

noncomputable def actualProduct (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (out : B → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏f : A,(sampleHermite d (r f)).eval (v (label f).1 (label f).2))*
    ∏b : B,traceFreeDiagonalCoordinate v (sample b) (out b)

abbrev Pairing (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (c : B → Fin d) :=
  GlobalNumericPairing (degree r) (coordinate label sample c)

/-- Each original factor keeps its own identity; the new output factors
are separate even if their actual numerical coordinates coincide. -/
theorem monomial_factor (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (c : B → Fin d) (v : Fin m → Fin d → ℝ) :
    monomial r label sample c v=
      (∏f : A,(sampleHermite d (r f)).eval (v (label f).1 (label f).2))*
        ∏b : B,(sampleHermite d 2).eval (v (sample b) (c b)) := by
  simp only [monomial,Factor,Fintype.prod_sum_type,degree,coordinate,
    Sum.elim_inl,Sum.elim_inr]

/-- The centered output is a real signed coordinate sum, not an
identification of the two distinct outer ports of an offdiagonal model. -/
theorem actualProduct_eq_root_sum (hd : d≠0) (r : A → ℕ)
    (label : A → Fin m × Fin d) (sample : B → Fin m) (out : B → Fin d)
    (v : Fin m → Fin d → ℝ) :
    actualProduct r label sample out v=
      ∑c : B → Fin d,rootWeight out c*monomial r label sample c v := by
  simp only [actualProduct]
  simp_rw [traceFreeDiagonalCoordinate_eq_weighted_centered_square hd,
    centeredSquareCoordinate]
  have hh (x : ℝ) : x^2-1/(d : ℝ)=(sampleHermite d 2).eval x := by
    simp only [sampleHermite_two,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow]
  simp_rw [hh]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib,monomial_factor]
  simp only [rootWeight]
  ring

theorem monomial_isPolyFn (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (c : B → Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>monomial r label sample c v) := by
  unfold monomial
  apply IsPolyFn.prod
  intro f _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro j _
  exact ((IsPolyFn.coord (coordinate label sample c f).1
    (coordinate label sample c f).2).pow j).smul _

/-- The exact power includes both actual slots of every new root. -/
theorem integral_monomial (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (c : B → Fin d) :
    (∫v : Fin m → Fin d → ℝ,monomial r label sample c v ∂gaussianSample d m)=
      (Nat.card (Pairing r label sample c) : ℝ)*
        (d : ℝ)⁻¹^((∑a,r a)/2+Fintype.card B) := by
  have hs : (∑f : Factor A B,degree r f)=(∑a : A,r a)+2*Fintype.card B := by
    simp only [Factor,Fintype.sum_sum_type,degree,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const,Finset.card_univ,smul_eq_mul]
    omega
  have hh : (∑f : Factor A B,degree r f)/2=(∑a : A,r a)/2+Fintype.card B := by
    rw [hs]
    omega
  simpa only [monomial,Pairing,hh] using
    integral_numeric_hermite_product_global (degree (B := B) r) (coordinate label sample c)

/-- Genuine expectation as a finite signed sum of original-factor pairing
counts.  The trace-free projector is retained on the same literal labels. -/
theorem integral_actualProduct_eq_count (hd : d≠0) (r : A → ℕ)
    (label : A → Fin m × Fin d) (sample : B → Fin m) (out : B → Fin d) :
    (∫v : Fin m → Fin d → ℝ,actualProduct r label sample out v ∂gaussianSample d m)=
      ∑c : B → Fin d,rootWeight out c*(Nat.card (Pairing r label sample c) : ℝ)*
        (d : ℝ)⁻¹^((∑a,r a)/2+Fintype.card B) := by
  simp_rw [actualProduct_eq_root_sum hd]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_monomial,mul_assoc]
  · intro c _
    exact (monomial_isPolyFn r label sample c).integrable.const_mul _

/-- An unconnected numerical root label cancels exactly. This identity
must be used before replacing the signed Wick sum by absolute values. -/
theorem sum_traceFreeDiagonalWeight (hd : d≠0) (a : Fin d) :
    (∑c : Fin d,traceFreeDiagonalWeight a c)=0 := by
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  simp only [traceFreeDiagonalWeight,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hdR]
  ring

/-- A whole independent root array has zero total signed coefficient as
soon as it contains a genuine output root. -/
theorem sum_rootWeight (hd : d≠0) (out : B → Fin d) (b : B) :
    (∑c : B → Fin d,rootWeight out c)=0 := by
  change (∑c : B → Fin d,∏b,traceFreeDiagonalWeight (out b) (c b))=0
  rw [←Fintype.prod_sum]
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  exact sum_traceFreeDiagonalWeight hd (out b)

end EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick

end

/-! ## `tracefree_root_label_sum` -/

section

/-! # Signed numerical-label sums for genuine free diagonal root classes

These are the literal coordinate-projector weights in the actual Gaussian
model. A generated class containing only tested diagonal roots must be
summed before absolute values: it costs at most one label weight, rather
than a free factor of the ambient coordinate dimension.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick
open GramRankOne

variable {d : ℕ}

theorem abs_traceFreeDiagonalWeight_le_one (hd : d≠0) (a c : Fin d) :
    |traceFreeDiagonalWeight a c|≤1 := by
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
  have hi0 : 0≤(d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg d)
  have hi1 : (d : ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ hd1
  unfold traceFreeDiagonalWeight
  by_cases h : c=a
  · rw [ite_eq_left h,abs_of_nonneg (by linarith)]
    linarith
  · rw [ite_eq_right h,zero_sub,abs_neg,abs_of_nonneg hi0]
    exact hi1

noncomputable def rootOnlyCircleLabelSum (a : Fin d) (r : ℕ) : ℝ:=
  ∑c : Fin d,(traceFreeDiagonalWeight a c)^r

@[simp] theorem rootOnlyCircleLabelSum_zero (a : Fin d) :
    rootOnlyCircleLabelSum a 0=d := by
  simp [rootOnlyCircleLabelSum]

@[simp] theorem rootOnlyCircleLabelSum_one (hd : d≠0) (a : Fin d) :
    rootOnlyCircleLabelSum a 1=0 := by
  simpa only [rootOnlyCircleLabelSum,pow_one] using sum_traceFreeDiagonalWeight hd a

/-- Higher powers are bounded by the exact squared projector row norm.
This retains cancellation of a genuinely free circle label. -/
theorem sum_abs_traceFreeDiagonalWeight_pow_le_one (hd : d≠0) (a : Fin d)
    {r : ℕ} (hr : 2≤ r) :
    (∑c : Fin d,|traceFreeDiagonalWeight a c|^r)≤1 := by
  have hp (c : Fin d) : |traceFreeDiagonalWeight a c|^r≤(traceFreeDiagonalWeight a c)^2:=by
    have he : r=2+(r-2):=by omega
    rw [he,pow_add]
    calc
      _≤|traceFreeDiagonalWeight a c|^2*1:=mul_le_mul_of_nonneg_left
        (pow_le_one₀ (abs_nonneg _) (abs_traceFreeDiagonalWeight_le_one hd a c))
          (pow_nonneg (abs_nonneg _) _)
      _=(traceFreeDiagonalWeight a c)^2:=by rw [mul_one,sq_abs]
  calc
    _≤∑c : Fin d,(traceFreeDiagonalWeight a c)^2:=Finset.sum_le_sum (fun c _=>hp c)
    _=1-(d : ℝ)⁻¹:=by
      simpa only [pow_two,ite_true] using sum_traceFreeDiagonalWeight_mul hd a a
    _≤1:=sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg d))

/-- The exact signed free-class sum is at most one for every nonempty
root class, including the singleton class whose value is exactly zero. -/
theorem abs_rootOnlyCircleLabelSum_le_one (hd : d≠0) (a : Fin d)
    {r : ℕ} (hr : 0< r) : |rootOnlyCircleLabelSum a r|≤1 := by
  by_cases h1 : r=1
  · subst r
    rw [rootOnlyCircleLabelSum_one hd]
    norm_num
  · have hr2 : 2≤ r:=by omega
    calc
      _≤∑c : Fin d,|(traceFreeDiagonalWeight a c)^r|:=Finset.abs_sum_le_sum_abs _ _
      _=∑c : Fin d,|traceFreeDiagonalWeight a c|^r:=by simp only [abs_pow]
      _≤1:=sum_abs_traceFreeDiagonalWeight_pow_le_one hd a hr2

/-- Coupled roots with a shared numerical label use the same literal
projector factor; no independence of those roots is postulated. -/
theorem rootOnlyCircleLabelSum_eq_product (a : Fin d) (r : ℕ) :
    rootOnlyCircleLabelSum a r=
      ∑c : Fin d,∏_b : Fin r,traceFreeDiagonalWeight a c := by
  simp only [rootOnlyCircleLabelSum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick

end

/-! ## `diagonal_mixed_root_wick` -/

section

/-! # Genuine scalar and trace-free roots in one original-factor Wick model

A `none` root is the actual squared sample norm, including its constant
Hermite sector. A `some a` root is the actual traceless diagonal feature at
a. Both retain their original factors and signed coordinate projectors.
-/

open MeasureTheory Polynomial Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalDiagonalMixedRootWick
open GramRankOne InitialWrapHermite

variable {A B : Type*} [Fintype A] [Fintype B] {d m : ℕ}

abbrev RootKind (d : ℕ) := Option (Fin d)
abbrev Assignment (B : Type*) (d : ℕ) := B → Fin 2 × Fin d

def rootDegree (j : Fin 2) : ℕ := if j=0 then 2 else 0

noncomputable def rootWeight (k : RootKind d) (j : Fin 2) (c : Fin d) : ℝ :=
  match k with
  | none=>if j=0 then 1 else (d : ℝ)⁻¹
  | some a=>if j=0 then traceFreeDiagonalWeight a c else 0

noncomputable def rootValue (v : Fin m → Fin d → ℝ) (s : Fin m) : RootKind d → ℝ
  | none=>sampleNormVector v s
  | some a=>traceFreeDiagonalCoordinate v s a

def degree (r : A → ℕ) (x : Assignment B d) : A ⊕ B → ℕ :=
  Sum.elim r (fun b=>rootDegree (x b).1)

def coordinate (label : A → Fin m × Fin d) (sample : B → Fin m)
    (x : Assignment B d) : A ⊕ B → Fin m × Fin d :=
  Sum.elim label (fun b=>(sample b,(x b).2))

noncomputable def coefficient (kind : B → RootKind d) (x : Assignment B d) : ℝ :=
  ∏b,rootWeight (kind b) (x b).1 (x b).2

noncomputable def monomial (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (x : Assignment B d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : A ⊕ B,(sampleHermite d (degree r x f)).eval
    (v (coordinate label sample x f).1 (coordinate label sample x f).2)

noncomputable def actualProduct (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (kind : B → RootKind d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏f : A,(sampleHermite d (r f)).eval (v (label f).1 (label f).2))*
    ∏b,rootValue v (sample b) (kind b)

abbrev Pairing (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (x : Assignment B d) :=
  GlobalNumericPairing (degree r x) (coordinate label sample x)

/-- The scalar branch is a true norm vector, not an arbitrary root weight. -/
theorem rootValue_eq_sectors (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (s : Fin m) (k : RootKind d) :
    rootValue v s k=∑p : Fin 2 × Fin d,rootWeight k p.1 p.2*
      (sampleHermite d (rootDegree p.1)).eval (v s p.2) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  cases k with
  | none=>
    have hs : sampleNormVector v s=∑c,(v s c)^2 := by
      rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
      simp only [dotProduct,pow_two]
    simp only [rootValue,rootWeight,rootDegree,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false,sampleHermite_zero,Polynomial.eval_one,
      one_mul,mul_one]
    rw [hs,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp [sampleHermite_two]
  | some a=>
    simp only [rootValue,rootWeight,rootDegree,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false,zero_mul,Finset.sum_const_zero,add_zero]
    rw [traceFreeDiagonalCoordinate_eq_weighted_centered_square hd]
    apply Finset.sum_congr rfl
    intro c _
    simp [centeredSquareCoordinate,sampleHermite_two]

theorem monomial_factor (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (x : Assignment B d) (v : Fin m → Fin d → ℝ) :
    monomial r label sample x v=
      (∏f : A,(sampleHermite d (r f)).eval (v (label f).1 (label f).2))*
        ∏b,(sampleHermite d (rootDegree (x b).1)).eval (v (sample b) (x b).2) := by
  simp only [monomial,Fintype.prod_sum_type,degree,coordinate,Sum.elim_inl,Sum.elim_inr]

/-- All constant sectors and all signed trace-free projector factors are
retained on the same original label array. -/
theorem actualProduct_eq_sector_sum (hd : d≠0) (r : A → ℕ)
    (label : A → Fin m × Fin d) (sample : B → Fin m) (kind : B → RootKind d)
    (v : Fin m → Fin d → ℝ) :
    actualProduct r label sample kind v=
      ∑x : Assignment B d,coefficient kind x*monomial r label sample x v := by
  simp only [actualProduct]
  simp_rw [rootValue_eq_sectors hd]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,monomial_factor]
  simp only [coefficient]
  ring

theorem monomial_isPolyFn (r : A → ℕ) (label : A → Fin m × Fin d)
    (sample : B → Fin m) (x : Assignment B d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>monomial r label sample x v) := by
  unfold monomial
  apply IsPolyFn.prod
  intro f _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro j _
  exact ((IsPolyFn.coord (coordinate label sample x f).1
    (coordinate label sample x f).2).pow j).smul _

/-- The Gaussian normalization is exact for each actual constant sector. -/
theorem integral_actualProduct_eq_count (hd : d≠0) (r : A → ℕ)
    (label : A → Fin m × Fin d) (sample : B → Fin m) (kind : B → RootKind d) :
    (∫v : Fin m → Fin d → ℝ,actualProduct r label sample kind v ∂gaussianSample d m)=
      ∑x : Assignment B d,coefficient kind x*(Nat.card (Pairing r label sample x) : ℝ)*
        (d : ℝ)⁻¹^((∑f : A ⊕ B,degree r x f)/2) := by
  simp_rw [actualProduct_eq_sector_sum hd]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [show (∫v : Fin m → Fin d → ℝ,monomial r label sample x v ∂gaussianSample d m)=
      (Nat.card (Pairing r label sample x) : ℝ)*
        (d : ℝ)⁻¹^((∑f : A ⊕ B,degree r x f)/2) from
      integral_numeric_hermite_product_global (degree r x) (coordinate label sample x)]
    ring
  · intro x _
    exact (monomial_isPolyFn r label sample x).integrable.const_mul _

/-- Removing a constant root sector removes precisely two slots and pays
its one inverse-dimension coefficient; no old-source degree is changed. -/
theorem degree_with_constant_sectors (r : A → ℕ) (x : Assignment B d) :
    (∑f : A ⊕ B,degree r x f)+2*(∑b : B,if (x b).1=0 then 0 else 1)=
      (∑a : A,r a)+2*Fintype.card B := by
  have he (b : B) : rootDegree (x b).1+2*(if (x b).1=0 then 0 else 1)=2 := by
    by_cases h : (x b).1=0 <;> simp [rootDegree,h]
  have hs : (∑b : B,rootDegree (x b).1)+2*(∑b : B,if (x b).1=0 then 0 else 1)=
      2*Fintype.card B := by
    calc
      _ = ∑b : B,(rootDegree (x b).1+2*(if (x b).1=0 then 0 else 1)) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ = ∑_b : B,2 := Finset.sum_congr rfl (fun b _=>he b)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id];omega
  simpa only [degree,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Nat.add_assoc]
    using congrArg (fun n : ℕ=>(∑a : A,r a)+n) hs

end EllipsoidFitting.Graph.VerticalDiagonalMixedRootWick

end
