import graph.offdiag.gram.two.trace_two_copy_option
import graph.offdiag.gram.two.trace_one_held_root_kernel
import graph.offdiag.gram.two.trace_terminal_proper_numeric

/-!
# Trace original

This module collects the following parts, each in its own section:

- `trace_original_polynomial_root_functionals`: INERT78, UNCOMPILED. Exact finite original-polynomial functional assembly AFTER the genuine leading and two-copy singleton families. This does not supply the separate closed-trace covariance source ch
- `trace_original_covariance_pointing`
-/

/-! ## `trace_original_polynomial_root_functionals` -/

section

/-! INERT78, UNCOMPILED. Exact finite original-polynomial functional
assembly AFTER the genuine leading and two-copy singleton families.
This does not supply the separate closed-trace covariance source chart.
The derivative functional is ORDINARY; the equivalent ROOT functional
always uses ORIGINAL p, and every zero residual path is retained. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin
open InitialWrapHermite OriginalEstimatesProof Polynomial
variable {d m : ℕ}

noncomputable local instance polynomialPointedNumericEnumeration (N R : ℕ) (u v : Fin 4) :
    Fintype (PointedNumericWord N R d m u v) := Fintype.ofFinite _

/-- Literal finite derivative box from the complete double pointing.
The exterior normalized covariance factor4*d^-4 is NOT inserted here. -/
noncomputable def pointedDerivativeGaussianMass (p0 p1 : ℝ[X]) (u v : Fin 4) : ℝ :=
  ∑N : Fin (p0.derivative.natDegree+1),∑R : Fin (p1.derivative.natDegree+1),
    p0.derivative.coeff N.val*p1.derivative.coeff R.val*
      ((d : ℝ)⁻¹^(2*(N.val+R.val+2))*
        ∑X : PointedNumericWord N.val R.val d m u v,(leftCrossingCount X.val.1 : ℝ)⁻¹)

private theorem rootFunctional_weighted_sum_fintype_transport {X : Type*}
    {FX GX : Fintype X} (c : ℝ) (f : X→ℝ) (t : ℝ)
    (h : c*(∑x∈@Finset.univ X FX,f x)=t) :
    c*(∑x∈@Finset.univ X GX,f x)=t := by
  have hi : FX=GX := Subsingleton.elim _ _
  cases hi
  exact h

private theorem rootResponse_coefficient_above (N k : ℕ) (h : N < k) :
    PowerSeries.coeff N (OneHeldRoot.responseSeries d m k)=0 := by
  rw [OneHeldRoot.responseSeries_eq_shift,PowerSeries.coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr h)]

/-- Only literal upper-triangular zeros enlarge this finite index range. -/
private theorem rootResponse_sum_extend {N D : ℕ} (hND : N  ≤  D) (H : ℕ → ℝ) :
    (∑k : Fin (N+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*H k.val)=
      ∑k : Fin (D+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*H k.val := by
  calc
    _=∑k∈Finset.range (N+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k)*H k :=
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ=>PowerSeries.coeff N (OneHeldRoot.responseSeries d m k)*H k) (N+1)
    _=∑k∈Finset.range (D+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k)*H k := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have h : N < k := by
        have hh : ¬k < N+1:=fun h=>hk (Finset.mem_range.mpr h)
        omega
      rw [rootResponse_coefficient_above N k h,zero_mul]
    _=_ := (Fin.sum_univ_eq_sum_range
      (fun k : ℕ=>PowerSeries.coeff N (OneHeldRoot.responseSeries d m k)*H k) (D+1)).symm

private theorem rootResponse_double_triangle_extend {N R D0 D1 : ℕ}
    (hN : N  ≤  D0) (hR : R  ≤  D1) (H : ℕ → ℕ → ℝ) :
    (∑k : Fin (N+1),∑l : Fin (R+1),
      PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k.val l.val)=
    ∑k : Fin (D0+1),∑l : Fin (D1+1),
      PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k.val l.val := by
  calc
    _=∑k : Fin (N+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        (∑l : Fin (R+1),PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k.val l.val) := by
      simp only [Finset.mul_sum,mul_assoc]
    _=∑k : Fin (N+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        (∑l : Fin (D1+1),PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k.val l.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [rootResponse_sum_extend hR (H k.val)]
    _=∑k : Fin (D0+1),PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        (∑l : Fin (D1+1),PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k.val l.val) :=
      rootResponse_sum_extend hN (fun k=>∑l : Fin (D1+1),
        PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*H k l.val)
    _=_ := by simp only [Finset.mul_sum,mul_assoc]

private theorem sum_four_rectangular_reorder {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℝ) :
    (∑a,∑b,∑c,∑d,f a b c d)=∑c,∑d,∑a,∑b,f a b c d := by
  calc
    _=∑a,∑c,∑b,∑d,f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _=∑c,∑a,∑b,∑d,f a b c d := Finset.sum_comm
    _=∑c,∑a,∑d,∑b,f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm

/-- No extra root degree is put on p'. The protected X is precisely the
shift which turns ordinary Lambda_p' into ROOT_Lambda of ORIGINAL p. -/
private theorem originalRootResponse_coefficient_sum (p : ℝ[X]) (k : ℕ) :
    (∑N : Fin (p.derivative.natDegree+1),p.derivative.coeff N.val*
      PowerSeries.coeff N.val (OneHeldRoot.responseSeries d m k))=
    MPInverse.mpSeriesRootFunctional p
      ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k+1)) := by
  calc
    _=MPInverse.mpSeriesCoefficientFunctional p.derivative (OneHeldRoot.responseSeries d m k) :=
      Fin.sum_univ_eq_sum_range
        (fun N : ℕ=>p.derivative.coeff N*PowerSeries.coeff N (OneHeldRoot.responseSeries d m k))
        (p.derivative.natDegree+1)
    _=_ := OneHeldRoot.polynomial_adjoint_original_root d m p k

/-- Exact finite ORIGINAL p0,p1 functional assembly on the actual
single final numerical word, with original reciprocal A. This is not an
analytic estimate and does not identify a covariance source by itself. -/
theorem pointedDerivativeGaussianMass_eq_original_root_functionals
    (p0 p1 : ℝ[X]) (u v : Fin 4) :
    pointedDerivativeGaussianMass (d:=d) (m:=m) p0 p1 u v=
      ∑k : Fin (p0.derivative.natDegree+1),∑l : Fin (p1.derivative.natDegree+1),
        MPInverse.mpSeriesRootFunctional p0
          ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*
        MPInverse.mpSeriesRootFunctional p1
          ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
        reducedTwoCopyGaussianMass (d:=d) (m:=m) k.val l.val u v (fun A=>(A : ℝ)⁻¹) := by
  let H : ℕ → ℕ → ℝ:=fun k l=>
    reducedTwoCopyGaussianMass (d:=d) (m:=m) k l u v (fun A=>(A : ℝ)⁻¹)
  have hstart : pointedDerivativeGaussianMass (d:=d) (m:=m) p0 p1 u v=
      ∑N : Fin (p0.derivative.natDegree+1),∑R : Fin (p1.derivative.natDegree+1),
      ∑k : Fin (p0.derivative.natDegree+1),∑l : Fin (p1.derivative.natDegree+1),
        p0.derivative.coeff N.val*p1.derivative.coeff R.val*
          (PowerSeries.coeff N.val (OneHeldRoot.responseSeries d m k.val)*
            PowerSeries.coeff R.val (OneHeldRoot.responseSeries d m l.val)*H k.val l.val) := by
    unfold pointedDerivativeGaussianMass
    apply Finset.sum_congr rfl
    intro N _
    apply Finset.sum_congr rfl
    intro R _
    have hmass : (d : ℝ)⁻¹^(2*(N.val+R.val+2))*
        (∑X : PointedNumericWord N.val R.val d m u v,
          (leftCrossingCount X.val.1 : ℝ)⁻¹)=
        ∑k : Fin (N.val+1),∑l : Fin (R.val+1),
          PowerSeries.coeff N.val (OneHeldRoot.responseSeries d m k.val)*
            PowerSeries.coeff R.val (OneHeldRoot.responseSeries d m l.val)*H k.val l.val := by
      exact rootFunctional_weighted_sum_fintype_transport _ _ _
        (pointedReciprocalMass_eq_reduced_root_response (d:=d) (m:=m) N.val R.val u v)
    rw [hmass]
    have hb:=rootResponse_double_triangle_extend (d:=d) (m:=m)
      (Nat.le_of_lt_succ N.isLt) (Nat.le_of_lt_succ R.isLt) H
    rw [hb]
    simp only [Finset.mul_sum]
  rw [hstart,sum_four_rectangular_reorder]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  calc
    _=(∑N : Fin (p0.derivative.natDegree+1),p0.derivative.coeff N.val*
        PowerSeries.coeff N.val (OneHeldRoot.responseSeries d m k.val))*
      (∑R : Fin (p1.derivative.natDegree+1),p1.derivative.coeff R.val*
        PowerSeries.coeff R.val (OneHeldRoot.responseSeries d m l.val))*H k.val l.val := by
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro N _
      apply Finset.sum_congr rfl
      intro R _
      ring
    _=_ := by
      rw [originalRootResponse_coefficient_sum,originalRootResponse_coefficient_sum]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin

end

/-! ## `trace_original_covariance_pointing` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof OrdinaryCenteredTrace
open ProtectedPath ProtectedPath.SingletonJoin
variable {n r d m : ℕ} {u v : Fin 4}

noncomputable local instance covarianceClosedEnumeration (k d m : ℕ) :
    Fintype (ClosedLabels k d m):=Fintype.ofFinite _
noncomputable local instance covariancePointedEnumeration (n r d m : ℕ) (u v : Fin 4) :
    Fintype (PointedNumericWord n r d m u v):=Fintype.ofFinite _
noncomputable local instance covarianceZeroPointedEnumeration (n r d m : ℕ) (u v : Fin 4) :
    Fintype {W : NumericWord (n+1) (r+1) d m //
      W.1.val (.inl ⟨(0,u),0⟩)=.inr ⟨(0,v),0⟩}:=Fintype.ofFinite _
noncomputable local instance covarianceRootedEnumeration (n r d m : ℕ) :
    Fintype (RootedCrossFamily n r d m):=by
  unfold RootedCrossFamily
  infer_instance

/-- The strict rotation bijection at the two literal LAST edge addresses.
Its target is exactly the zero-address rooted family of double pointing. -/
noncomputable def lastPointedRootEquiv (n r d m : ℕ) (u v : Fin 4) :
    PointedNumericWord n r d m u v ≃
      {W : NumericWord (n+1) (r+1) d m //
        W.1.val (.inl ⟨(0,u),0⟩)=.inr ⟨(0,v),0⟩} :=
  pointedNumericWordRotationEquiv (Fin.last n) (Fin.last r) u v

@[simp] theorem lastPointedRootEquiv_count
    (X : PointedNumericWord n r d m u v) :
    leftCrossingCount (lastPointedRootEquiv n r d m u v X).val.1=
      leftCrossingCount X.val.1 := by
  change leftCrossingCount (rawReindex X.val.1
    (finCycle (Fin.last n)) (finCycle (Fin.last r)))=_
  exact leftCrossingCount_reindex _ _ _

/-- All actual anchored port pairs are included, and reciprocal A stays
inside each full numerical-word sum. The Gaussian normalizer counts both
protected edges once. -/
noncomputable def positivePointedGaussianMass (n r d m : ℕ) : ℝ :=
  ∑uv : Fin 4×Fin 4,(d : ℝ)⁻¹^(2*(n+r+2))*
    ∑X : PointedNumericWord n r d m uv.1 uv.2,(leftCrossingCount X.val.1 : ℝ)⁻¹

theorem rooted_cross_mass_eq_last_pointed (n r d m : ℕ) (c : ℝ) :
    (∑R : RootedCrossFamily n r d m,c/(leftCrossingCount R.2.val.1 : ℝ))=
    ∑uv : Fin 4×Fin 4,c*
      ∑X : PointedNumericWord n r d m uv.1 uv.2,(leftCrossingCount X.val.1 : ℝ)⁻¹ := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro uv _
  let E:=lastPointedRootEquiv n r d m uv.1 uv.2
  calc
    _=∑X : PointedNumericWord n r d m uv.1 uv.2,
        c/(leftCrossingCount X.val.1 : ℝ) := by
      have he:=E.sum_comp (fun Y=>c/(leftCrossingCount Y.val.1 : ℝ))
      simpa only [E,lastPointedRootEquiv_count] using he.symm
    _=_ := by simp only [div_eq_mul_inv,Finset.mul_sum]

/-- Exact source identity for both positive original lengths. The two
pointing factors are the original lengths, not residual lengths. -/
theorem sum_closed_survivor_eq_positive_pointed (n r d m : ℕ) :
    (∑x : ClosedLabels (n+1) d m,∑y : ClosedLabels (r+1) d m,
      OrdinaryCenteredTrace.survivorKernel x y)=
    (((n+1)*(r+1) : ℕ) : ℝ)*positivePointedGaussianMass n r d m := by
  rw [sum_closed_survivor_eq_double_pointed]
  apply congrArg (fun z : ℝ => (((n+1)*(r+1) : ℕ) : ℝ)*z)
  calc
    _=(∑R : RootedCrossFamily n r d m,
        (d : ℝ)⁻¹^(2*((n+1)+(r+1)))/(leftCrossingCount R.2.val.1 : ℝ)) :=
      enumeration_sum_eq _
    _=∑uv : Fin 4×Fin 4,(d : ℝ)⁻¹^(2*((n+1)+(r+1)))*
        ∑X : PointedNumericWord n r d m uv.1 uv.2,(leftCrossingCount X.val.1 : ℝ)⁻¹ :=
      rooted_cross_mass_eq_last_pointed n r d m _
    _=_ := by
      unfold positivePointedGaussianMass
      have he : 2*((n+1)+(r+1))=2*(n+r+2) := by omega
      rw [he]

/-- The zero original lengths are handled by their actual vanishing
centered kernels, rather than an artificial cyclic length-zero chart. -/
theorem closed_survivor_mass_all_lengths (a b d m : ℕ) :
    (∑x : ClosedLabels a d m,∑y : ClosedLabels b d m,
      OrdinaryCenteredTrace.survivorKernel x y)=
    if a=0 ∨ b=0 then 0 else
      ((a*b : ℕ) : ℝ)*positivePointedGaussianMass (a-1) (b-1) d m := by
  cases a with
  | zero=>simp only [true_or,ite_true,survivorKernel_zero_left,Finset.sum_const_zero]
  | succ n=>
    cases b with
    | zero=>simp only [or_true,ite_true,survivorKernel_zero_right,Finset.sum_const_zero]
    | succ r=>
      rw [ite_eq_right (by omega)]
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using
        sum_closed_survivor_eq_positive_pointed n r d m

/-- The ORIGINAL normalized random trace covariance has precisely two
ordinary derivative functionals after full double pointing. -/
theorem integral_randomTraceCenter_covariance_eq_pointed_derivatives
    (p q : Polynomial ℝ) :
    (∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v p-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p ∂gaussianSample d m)*
      (schurRandomTraceCenter v q-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w q ∂gaussianSample d m)
      ∂gaussianSample d m)=
    (2*(d : ℝ)⁻¹^2)^2*
      ∑uv : Fin 4×Fin 4,pointedDerivativeGaussianMass (d:=d) (m:=m) p q uv.1 uv.2 := by
  rw [integral_randomTraceCenter_covariance_eq_survivor_sum]
  simp_rw [closed_survivor_mass_all_lengths]
  have hshift := original_double_coefficient_pointing_shift p q
    (fun a b => positivePointedGaussianMass a b d m)
  rw [hshift]
  congr 1
  unfold positivePointedGaussianMass pointedDerivativeGaussianMass
  simp_rw [Finset.mul_sum]
  calc
    _=∑N : Fin (p.derivative.natDegree+1),∑uv : Fin 4×Fin 4,
        ∑R : Fin (q.derivative.natDegree+1),
        p.derivative.coeff N.val*q.derivative.coeff R.val*
          ((d : ℝ)⁻¹^(2*(N.val+R.val+2))*
            ∑X : PointedNumericWord N.val R.val d m uv.1 uv.2,
              (leftCrossingCount X.val.1 : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro N _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro uv _
      apply Finset.sum_congr rfl
      intro R _
      simp_rw [Finset.mul_sum]
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro uv _
      apply Finset.sum_congr rfl
      intro N _
      apply Finset.sum_congr rfl
      intro R _
      simp_rw [Finset.mul_sum]

/-- Exact original-polynomial covariance assembly. Every signed leading
and singleton sum has already been evaluated on the same proper words;
the displayed ROOT functionals belong to ORIGINAL p and q. -/
theorem integral_randomTraceCenter_covariance_eq_original_root_functionals
    (p q : Polynomial ℝ) :
    (∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v p-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p ∂gaussianSample d m)*
      (schurRandomTraceCenter v q-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w q ∂gaussianSample d m)
      ∂gaussianSample d m)=
    (2*(d : ℝ)⁻¹^2)^2*
      ∑uv : Fin 4×Fin 4,
      ∑k : Fin (p.derivative.natDegree+1),∑l : Fin (q.derivative.natDegree+1),
        MPInverse.mpSeriesRootFunctional p
          ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*
        MPInverse.mpSeriesRootFunctional q
          ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
        reducedTwoCopyGaussianMass (d:=d) (m:=m) k.val l.val uv.1 uv.2
          (fun A=>(A : ℝ)⁻¹) := by
  rw [integral_randomTraceCenter_covariance_eq_pointed_derivatives]
  simp_rw [pointedDerivativeGaussianMass_eq_original_root_functionals]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
