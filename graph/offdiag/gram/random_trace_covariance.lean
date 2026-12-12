import graph.offdiag.schur.random.centered_norm_moment
import graph.centered.hermite_copy_moments

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.OrdinaryCenteredTrace
open InitialWrapHermite Wick
variable {d m k ell : ℕ}

abbrev ClosedRawLabels (k d m : ℕ) :=
  (Fin (k+1)→ Fin m) × (Fin k→ Fin d×Fin d)

def ClosedValid (x : ClosedRawLabels k d m) : Prop :=
  x.1 0=x.1 (Fin.last k) ∧ ∀e,(x.2 e).1≠(x.2 e).2

abbrev ClosedLabels (k d m : ℕ) :=
  {x : ClosedRawLabels k d m //ClosedValid x}

noncomputable local instance ordinaryCenteredClosedLabelsFintype (k d m : ℕ) :
    Fintype (ClosedLabels k d m) := Fintype.ofFinite _

noncomputable def monomial (x : ClosedLabels k d m) (v : Fin m→ Fin d→ℝ) : ℝ :=
  gramTraceMonomial v (VerticalRootPairGramWick.pathLabels x.val.1 x.val.2)

noncomputable def centeredMonomial (x : ClosedLabels k d m)
    (v : Fin m→ Fin d→ℝ) : ℝ :=
  monomial x v-∫w : Fin m→ Fin d→ℝ,monomial x w ∂gaussianSample d m

noncomputable def centeredTrace (k : ℕ) (v : Fin m→ Fin d→ℝ) : ℝ :=
  ((offdiagGram v)^k).trace-
    ∫w : Fin m→ Fin d→ℝ,((offdiagGram w)^k).trace ∂gaussianSample d m

private theorem centered_poly {F : (Fin m→ Fin d→ℝ)→ℝ} (hF : IsPolyFn F) :
    IsPolyFn (fun v=>F v-∫w,F w ∂gaussianSample d m) := by
  simpa only [sub_eq_add_neg] using
    hF.add (IsPolyFn.const (-(∫w,F w ∂gaussianSample d m)))

theorem monomial_isPolyFn (x : ClosedLabels k d m) : IsPolyFn (monomial x) :=
  gramTraceMonomial_isPolyFn _

theorem centeredMonomial_isPolyFn (x : ClosedLabels k d m) :
    IsPolyFn (centeredMonomial x) := centered_poly (monomial_isPolyFn x)

theorem centeredTrace_isPolyFn (k : ℕ) :
    IsPolyFn (centeredTrace (d:=d) (m:=m) k) :=
  centered_poly (IsPolyFn.trace_pow (fun a b=>offdiagGram_isPolyFn a b) k)

/-- Literal closed original sample paths, including k=0, rather than a
positive-length-only trace endpoint chart. -/
theorem trace_eq_sum_monomial (k : ℕ) (v : Fin m→ Fin d→ℝ) :
    ((offdiagGram v)^k).trace=∑x : ClosedLabels k d m,monomial x v := by
  have horiginal := closedOriginalGramMonomial_sum v k
  have h : (∑A : Fin (k+1)→ Fin m,∑D : Fin k→ Fin d×Fin d,
      if ClosedValid (A,D) then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0)=
      ((offdiagGram v)^k).trace := by
    calc
      _ = ∑A : Fin (k+1)→ Fin m,∑D : Fin k→ Fin d×Fin d,
          if A 0=A (Fin.last k) ∧ (∀e,(D e).1≠(D e).2) then
            gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro D _
        by_cases hA : A 0=A (Fin.last k) <;>
          by_cases hD : ∀e,(D e).1≠(D e).2 <;>
          simp only [ClosedValid,hA,hD,true_and,false_and,and_false,ite_false]
      _ = _ := horiginal
  have hs := (Fintype.sum_prod_type (fun x : ClosedRawLabels k d m=>
    if ClosedValid x then
      gramTraceMonomial v (VerticalRootPairGramWick.pathLabels x.1 x.2) else 0)).symm
  rw [hs] at h
  rw [←Finset.sum_filter] at h
  rw [Finset.sum_subtype _ (p:=ClosedValid) (F:=inferInstance) (by simp)] at h
  exact h.symm

/-- Center each original labeled monomial by its OWN expectation; the
finite sum of these centers is the literal centered whole trace. -/
theorem centeredTrace_eq_sum_centeredMonomial (k : ℕ) (v : Fin m→ Fin d→ℝ) :
    centeredTrace (d:=d) (m:=m) k v=
      ∑x : ClosedLabels k d m,centeredMonomial x v := by
  have hm :
      (∫w : Fin m→ Fin d→ℝ,((offdiagGram w)^k).trace ∂gaussianSample d m)=
        ∑x : ClosedLabels k d m,
          ∫w : Fin m→ Fin d→ℝ,monomial x w ∂gaussianSample d m := by
    simp_rw [trace_eq_sum_monomial]
    rw [integral_finsetSum]
    intro x _
    exact (monomial_isPolyFn x).integrable
  unfold centeredTrace centeredMonomial
  rw [trace_eq_sum_monomial,hm,Finset.sum_sub_distrib]

/-- The original four factors per Gram edge remain distinct original
colors even when any sample/coordinate labels coincide numerically. -/
abbrev TwoTraceFactor (k ell : ℕ) := GramTraceFactor k ⊕ GramTraceFactor ell

def twoTraceCopy : TwoTraceFactor k ell→ Fin 2 :=
  Sum.elim (fun _=>0) (fun _=>1)

def twoTraceCoordinate (x : ClosedLabels k d m) (y : ClosedLabels ell d m) :
    TwoTraceFactor k ell→ Fin m×Fin d :=
  Sum.elim
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels x.val.1 x.val.2))
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels y.val.1 y.val.2))

abbrev TwoTracePairing (k ell : ℕ) :=
  Wick.Pairing (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)

noncomputable local instance ordinaryCenteredTwoTracePairingFintype (k ell : ℕ) :
    Fintype (TwoTracePairing k ell) := Fintype.ofFinite _

private theorem original_factor_degree_one {F : Type*} [Fintype F] (f : F) :
    fiberCount (id : F→ F) f=1 := by
  let E : {a : F //id a=f}≃Fin 1 := {
    toFun:=fun _=>0
    invFun:=fun _=>⟨f,rfl⟩
    left_inv:=by intro a;apply Subtype.ext;exact a.property.symm
    right_inv:=fun _=>Subsingleton.elim _ _ }
  exact (Fintype.card_congr E).trans (Fintype.card_fin 1)

private theorem twoTrace_copy_zero (x : ClosedLabels k d m) (y : ClosedLabels ell d m)
    (v : Fin m→ Fin d→ℝ) :
    hermiteCopyProduct (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)
      (twoTraceCoordinate x y) twoTraceCopy 0 v=monomial x v := by
  unfold hermiteCopyProduct
  simp_rw [original_factor_degree_one]
  simp only [TwoTraceFactor,Fintype.prod_sum_type,twoTraceCopy,twoTraceCoordinate,
    Sum.elim_inl,Sum.elim_inr,ite_true,show (1 : Fin 2)≠0 by decide,ite_false,
    Finset.prod_const_one,mul_one,sampleHermite_one,Polynomial.eval_X,
    monomial,gramTraceMonomial]

private theorem twoTrace_copy_one (x : ClosedLabels k d m) (y : ClosedLabels ell d m)
    (v : Fin m→ Fin d→ℝ) :
    hermiteCopyProduct (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)
      (twoTraceCoordinate x y) twoTraceCopy 1 v=monomial y v := by
  unfold hermiteCopyProduct
  simp_rw [original_factor_degree_one]
  simp only [TwoTraceFactor,Fintype.prod_sum_type,twoTraceCopy,twoTraceCoordinate,
    Sum.elim_inl,Sum.elim_inr,ite_true,show (0 : Fin 2)≠1 by decide,ite_false,
    Finset.prod_const_one,one_mul,sampleHermite_one,Polynomial.eval_X,
    monomial,gramTraceMonomial]

/-- A genuine two-WHOLE-trace survivor: both trace groups are nonisolated.
This is not endpoint-group centering, and it has no projector sector. -/
noncomputable def survivorKernel (x : ClosedLabels k d m) (y : ClosedLabels ell d m) : ℝ :=
  ∑P : TwoTracePairing k ell,
    if Wick.PreservesPartition (twoTraceCoordinate x y) P ∧
        Wick.isolatedCopies twoTraceCopy P=∅
      then (d : ℝ)⁻¹^(2*(k+ell)) else 0

theorem integral_centeredMonomial_mul_eq_survivorKernel
    (x : ClosedLabels k d m) (y : ClosedLabels ell d m) :
    (∫v : Fin m→ Fin d→ℝ,centeredMonomial x v*centeredMonomial y v
      ∂gaussianSample d m)=survivorKernel x y := by
  have h := Wick.integral_centered_hermiteCopyProduct_eq_surviving
    (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)
    (twoTraceCoordinate x y) twoTraceCopy
  have hleft (v : Fin m→ Fin d→ℝ) :
      (∏c : Fin 2,
        (hermiteCopyProduct (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)
          (twoTraceCoordinate x y) twoTraceCopy c v-
          ∫w : Fin m→ Fin d→ℝ,
            hermiteCopyProduct (id : TwoTraceFactor k ell→ TwoTraceFactor k ell)
              (twoTraceCoordinate x y) twoTraceCopy c w ∂gaussianSample d m))=
        centeredMonomial x v*centeredMonomial y v := by
    rw [Fin.prod_univ_two]
    simp only [twoTrace_copy_zero,twoTrace_copy_one,centeredMonomial]
  have hcard : Fintype.card (TwoTraceFactor k ell)/2=2*(k+ell) := by
    simp only [TwoTraceFactor,Fintype.card_sum,GramTraceFactor,
      Fintype.card_prod,Fintype.card_fin]
    omega
  have hi := integral_congr_ae (μ:=gaussianSample d m)
    (Filter.Eventually.of_forall hleft)
  simpa only [id_eq,hcard,survivorKernel] using hi.symm.trans h

/-- Every surviving whole-trace component has a literal original slot
whose mate belongs to the other original trace. -/
theorem survivor_has_crossing (P : TwoTracePairing k ell)
    (h : Wick.isolatedCopies twoTraceCopy P=∅) (b : Fin 2) :
    ∃a : TwoTraceFactor k ell,
      twoTraceCopy a=b ∧twoTraceCopy (P.val a)≠b := by
  exact Wick.centered_hermite_survivor_crosses twoTraceCopy P h b

/-- L=0 is deterministic and vanishes after centering, rather than being
assigned a fictitious positive trace component. -/
theorem centeredMonomial_zero (x : ClosedLabels 0 d m) (v : Fin m→ Fin d→ℝ) :
    centeredMonomial x v=0 := by
  have hx (w : Fin m→ Fin d→ℝ) : monomial x w=1 := by
    simp [monomial,gramTraceMonomial,GramTraceFactor]
  simp only [centeredMonomial,hx]
  simp

theorem survivorKernel_zero_left (x : ClosedLabels 0 d m) (y : ClosedLabels ell d m) :
    survivorKernel x y=0 := by
  rw [←integral_centeredMonomial_mul_eq_survivorKernel]
  simp_rw [centeredMonomial_zero,zero_mul]
  exact integral_zero _ _

theorem survivorKernel_zero_right (x : ClosedLabels k d m) (y : ClosedLabels 0 d m) :
    survivorKernel x y=0 := by
  rw [←integral_centeredMonomial_mul_eq_survivorKernel]
  simp_rw [centeredMonomial_zero,mul_zero]
  exact integral_zero _ _

/-- Exact actual two-trace covariance through repeated original cyclic
sample labels and proper coordinate pairs. All survivor cancellations
occur before this complete nonnegative count is obtained. -/
theorem integral_centeredTrace_mul_eq_survivor_sum (k ell : ℕ) :
    (∫v : Fin m→ Fin d→ℝ,
      centeredTrace (d:=d) (m:=m) k v*centeredTrace (d:=d) (m:=m) ell v
      ∂gaussianSample d m)=
      ∑x : ClosedLabels k d m,∑y : ClosedLabels ell d m,survivorKernel x y := by
  have he (v : Fin m→ Fin d→ℝ) :
      centeredTrace (d:=d) (m:=m) k v*centeredTrace (d:=d) (m:=m) ell v=
        ∑x : ClosedLabels k d m,∑y : ClosedLabels ell d m,
          centeredMonomial x v*centeredMonomial y v := by
    rw [centeredTrace_eq_sum_centeredMonomial,centeredTrace_eq_sum_centeredMonomial,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum]
    · simp_rw [integral_centeredMonomial_mul_eq_survivorKernel]
    · intro y _
      exact ((centeredMonomial_isPolyFn x).mul (centeredMonomial_isPolyFn y)).integrable
  · intro x _
    apply integrable_finsetSum
    intro y _
    exact ((centeredMonomial_isPolyFn x).mul (centeredMonomial_isPolyFn y)).integrable

noncomputable def centeredPolynomialTrace (p : ℝ[X]) (v : Fin m→ Fin d→ℝ) : ℝ :=
  (aeval (offdiagGram v) p).trace-
    ∫w : Fin m→ Fin d→ℝ,(aeval (offdiagGram w) p).trace ∂gaussianSample d m

private theorem polynomial_trace_fin (p : ℝ[X]) (v : Fin m→ Fin d→ℝ) :
    (aeval (offdiagGram v) p).trace=
      ∑a : Fin (p.natDegree+1),p.coeff a.val*((offdiagGram v)^a.val).trace := by
  simp only [Polynomial.aeval_eq_sum_range,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem centeredPolynomialTrace_eq_fin (p : ℝ[X]) (v : Fin m→ Fin d→ℝ) :
    centeredPolynomialTrace p v=
      ∑a : Fin (p.natDegree+1),p.coeff a.val*centeredTrace (d:=d) (m:=m) a.val v := by
  have hm :
      (∫w : Fin m→ Fin d→ℝ,(aeval (offdiagGram w) p).trace ∂gaussianSample d m)=
        ∑a : Fin (p.natDegree+1),p.coeff a.val*
          ∫w : Fin m→ Fin d→ℝ,((offdiagGram w)^a.val).trace ∂gaussianSample d m := by
    simp_rw [polynomial_trace_fin]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro a _
      exact ((IsPolyFn.trace_pow (fun i j=>offdiagGram_isPolyFn i j) a.val).smul
        (p.coeff a.val)).integrable
  unfold centeredPolynomialTrace centeredTrace
  rw [polynomial_trace_fin,hm,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Both original polynomial coefficient signs are retained. This is an
exact covariance identity for the LITERAL unscaled p and r, with no
analytic norm, fixed-beta substitution, or coefficient envelope. -/
theorem integral_centeredPolynomialTrace_mul_eq_survivor_sum (p r : ℝ[X]) :
    (∫v : Fin m→ Fin d→ℝ,centeredPolynomialTrace p v*centeredPolynomialTrace r v
      ∂gaussianSample d m)=
      ∑a : Fin (p.natDegree+1),∑b : Fin (r.natDegree+1),
        (p.coeff a.val*r.coeff b.val)*
          (∑x : ClosedLabels a.val d m,∑y : ClosedLabels b.val d m,survivorKernel x y) := by
  have he (v : Fin m→ Fin d→ℝ) :
      centeredPolynomialTrace p v*centeredPolynomialTrace r v=
        ∑a : Fin (p.natDegree+1),∑b : Fin (r.natDegree+1),
          (p.coeff a.val*r.coeff b.val)*
            (centeredTrace (d:=d) (m:=m) a.val v*centeredTrace (d:=d) (m:=m) b.val v) := by
    rw [centeredPolynomialTrace_eq_fin,centeredPolynomialTrace_eq_fin,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_const_mul,integral_centeredTrace_mul_eq_survivor_sum]
    · intro b _
      exact (((centeredTrace_isPolyFn a.val).mul (centeredTrace_isPolyFn b.val)).smul
        (p.coeff a.val*r.coeff b.val)).integrable
  · intro a _
    apply integrable_finsetSum
    intro b _
    exact (((centeredTrace_isPolyFn a.val).mul (centeredTrace_isPolyFn b.val)).smul
      (p.coeff a.val*r.coeff b.val)).integrable

/-- The actual random Schur scalar is normalized by 2*d^-2, so the
literal covariance carries its SQUARE, and no extra dimension factor. -/
theorem integral_randomTraceCenter_covariance_eq_survivor_sum (p r : ℝ[X]) :
    (∫v : Fin m→ Fin d→ℝ,
      (schurRandomTraceCenter v p-
        ∫w : Fin m→ Fin d→ℝ,schurRandomTraceCenter w p ∂gaussianSample d m)*
      (schurRandomTraceCenter v r-
        ∫w : Fin m→ Fin d→ℝ,schurRandomTraceCenter w r ∂gaussianSample d m)
      ∂gaussianSample d m)=
      (2*(d : ℝ)⁻¹^2)^2*
        (∑a : Fin (p.natDegree+1),∑b : Fin (r.natDegree+1),
          (p.coeff a.val*r.coeff b.val)*
            (∑x : ClosedLabels a.val d m,∑y : ClosedLabels b.val d m,survivorKernel x y)) := by
  have he (s : ℝ[X]) (v : Fin m→ Fin d→ℝ) :
      schurRandomTraceCenter v s-
          (∫w : Fin m→ Fin d→ℝ,schurRandomTraceCenter w s ∂gaussianSample d m)=
        (2*(d : ℝ)⁻¹^2)*centeredPolynomialTrace s v := by
    unfold schurRandomTraceCenter centeredPolynomialTrace
    rw [integral_const_mul]
    ring
  simp_rw [he]
  have hprod (v : Fin m→ Fin d→ℝ) :
      ((2*(d : ℝ)⁻¹^2)*centeredPolynomialTrace p v)*
        ((2*(d : ℝ)⁻¹^2)*centeredPolynomialTrace r v)=
      (2*(d : ℝ)⁻¹^2)^2*(centeredPolynomialTrace p v*centeredPolynomialTrace r v) := by ring
  simp_rw [hprod]
  rw [integral_const_mul,integral_centeredPolynomialTrace_mul_eq_survivor_sum]

end EllipsoidFitting.Graph.CompressedLiftGram.OrdinaryCenteredTrace
