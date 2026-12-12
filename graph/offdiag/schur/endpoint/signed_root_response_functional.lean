import graph.offdiag.schur.endpoint.root_response_matrix_product
import graph.offdiag.schur.centered.sector_pairing_sum

/-! INERT71. The ACTUAL complete centered endpoint family is convolved
on every original copy before polynomial coefficients are contracted.
The two signed adjoints implement finite Fubini. The residual is the SAME
actual globally leading-free physical-row-nonsingleton family, and the
original S-dependent projector sign is retained. No absolute value or
analytic estimate occurs in this identity. -/
open scoped Classical BigOperators
open MeasureTheory Polynomial
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (nativeBoxKernel)
open FiniteCoordinateAdjoint
variable {j d m : ℕ}

noncomputable local instance rootFunctionalRawFintype (L : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing L) := Fintype.ofFinite _
noncomputable local instance rootFunctionalCenteredRawFintype (L : Fin j→ℕ) :
    Fintype (SchurCenteredRawPairing L) := Fintype.ofFinite _

private theorem rootFunctional_sum_fintype_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X→ℝ) (g : Y→ℝ)
    (h : (∑x∈@Finset.univ X FX,f x)=∑y∈@Finset.univ Y FY,g y) :
    (∑x∈@Finset.univ X GX,f x)=∑y∈@Finset.univ Y GY,g y := by
  have hx : FX=GX:=Subsingleton.elim _ _
  have hy : FY=GY:=Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

/-- Literal finite original polynomial-profile box, before any parser
or absolute value. The same fixed actual active-projector sector S is used
at every original length profile. -/
noncomputable def centeredEndpointPolynomialSectorMass
    (S : Finset (Fin j)) (p : Fin j→ℝ[X]) : ℝ :=
  ∑x : (b : Fin j)→ Fin ((p b).natDegree+1),
    (∏b,(p b).coeff (x b).val)*
      ∑P : SchurEndpointRawPairing (fun b=>(x b).val),
        if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0

/-- The complete response functional on a true full-reduced raw fiber.
Retained length0 contributes T, while retained lengthk contributes
T*(XG)^k; there is no artificial extra G at k=0. -/
noncomputable def fullReducedEndpointRootResponseMass
    (S : Finset (Fin j)) (p : Fin j→ℝ[X]) : ℝ :=
  ∑k : (b : Fin j)→ Fin ((p b).natDegree+1),
    fullReducedEndpointSignedRawMass (d:=d) (m:=m) S (fun b=>(k b).val)*
      ∏b,MPInverse.mpSeriesCoefficientFunctional (p b)
        (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^(k b).val)

/-- Exact actual finite Gaussian signed family identity. The full native
forest and protected singleton sums have both been evaluated at the
coefficient level, separately on every original copy, before any abs.
No arbitrary raw-family oracle, unproved global NoLeading predicate, or
independent old-label product is assumed. -/
theorem centeredEndpointPolynomialSectorMass_eq_fullReducedRootResponse
    (S : Finset (Fin j)) (p : Fin j→ℝ[X]) :
    centeredEndpointPolynomialSectorMass (d:=d) (m:=m) S p=
      fullReducedEndpointRootResponseMass (d:=d) (m:=m) S p := by
  let D : Fin j→ℕ:=fun b=>(p b).natDegree
  let bs : List (Fin j):=List.ofFn id
  let T:=gramLocalTreeWeightSeries d m
  let γ : ℝ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  let KT:=nativeBoxKernel T D
  let KP:=protectedBoxKernel γ D
  let w : (b : Fin j)→ Fin (D b+1)→ℝ:=fun b a=>(p b).coeff a.val
  let F : ((b : Fin j)→ Fin (D b+1))→ℝ:=
    fun y=>fullReducedEndpointSignedRawMass (d:=d) (m:=m) S (fun b=>(y b).val)
  have hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ := by
    dsimp only [γ]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hn : bs.Nodup:=List.nodup_ofFn_ofInjective Function.injective_id
  have hall : @List.toFinset (Fin j) (fun a b=>Classical.propDecidable (a=b)) bs=Finset.univ := by
    ext b
    simp only [bs,List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  let wT : (b : Fin j)→ Fin (D b+1)→ℝ:=
    fun b q=>∑a : Fin (D b+1),w b a*KT b a q
  have hlocal (b : Fin j) (k : Fin (D b+1)) :
      (∑q : Fin (D b+1),wT b q*KP b q k)=
        MPInverse.mpSeriesCoefficientFunctional (p b)
          (T*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
    exact polynomial_native_protected_adjoint d m D b (p b) rfl k
  change (∑x : (b : Fin j)→ Fin (D b+1),(∏b,w b (x b))*
    ∑P : SchurEndpointRawPairing (fun b=>(x b).val),
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=_
  calc
    _=∑x : (b : Fin j)→ Fin (D b+1),(∏b,w b (x b))*
        coordinateIterate KT bs (coordinateIterate KP bs F) x := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      exact sum_centered_signedKernel_eq_doubleCoordinateIterate S D hcal x
    _=∑q : (b : Fin j)→ Fin (D b+1),(∏b,wT b (q b))*
        coordinateIterate KP bs F q :=
      rootFunctional_sum_fintype_transport _ _
        (coordinateIterate_adjoint_full KT bs hn hall w (coordinateIterate KP bs F))
    _=∑k : (b : Fin j)→ Fin (D b+1),
        (∏b,∑q : Fin (D b+1),wT b q*KP b q (k b))*F k :=
      rootFunctional_sum_fintype_transport _ _
        (coordinateIterate_adjoint_full KP bs hn hall wT F)
    _=∑k : (b : Fin j)→ Fin (D b+1),
        F k*∏b,MPInverse.mpSeriesCoefficientFunctional (p b)
          (T*(PowerSeries.X*gramIndependentGapWeightSeries d m)^(k b).val) := by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [hlocal]
      ring
    _=_ := rfl

/-- Sum of ALL actual projector sectors. Every original sector sign is
already present in each signed kernel and remains inside this equality. -/
theorem sum_centeredEndpointPolynomialSectorMass_eq_fullReducedRootResponse
    (p : Fin j→ℝ[X]) :
    (∑S : Finset (Fin j),centeredEndpointPolynomialSectorMass (d:=d) (m:=m) S p)=
      ∑S : Finset (Fin j),fullReducedEndpointRootResponseMass (d:=d) (m:=m) S p := by
  apply Finset.sum_congr rfl
  intro S _
  exact centeredEndpointPolynomialSectorMass_eq_fullReducedRootResponse S p

/-- The residual numerical kernel remains on its true reduced domain;
only the complete signed polynomial coefficient response has moved outside. -/
theorem fullReducedEndpointRootResponseMass_eq_raw_sum
    (S : Finset (Fin j)) (p : Fin j→ℝ[X]) :
    fullReducedEndpointRootResponseMass (d:=d) (m:=m) S p=
      ∑k : (b : Fin j)→ Fin ((p b).natDegree+1),
        ∑P : SchurEndpointRawPairing (fun b=>(k b).val),
          if LeadingFreeCentered (fun b=>(k b).val) P ∧
              physicalNoSingletonRows (fun b=>(k b).val) P then
            signedEndpointSectorKernel P S d m*
              ∏b,MPInverse.mpSeriesCoefficientFunctional (p b)
                (gramLocalTreeWeightSeries d m*
                  (PowerSeries.X*gramIndependentGapWeightSeries d m)^(k b).val)
          else 0 := by
  unfold fullReducedEndpointRootResponseMass fullReducedEndpointSignedRawMass
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro P _
  split_ifs <;> simp only [zero_mul]

private theorem rootFunctional_centered_raw_sum (L : Fin j→ℕ) (S : Finset (Fin j)) :
    (∑P : SchurEndpointRawPairing L,
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=
      ∑P : SchurCenteredRawPairing L,signedEndpointSectorKernel P.val S d m := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (p:=EverySchurEndpointGroupCrosses) (F:=inferInstance) (by simp) _

/-- The literal original Gaussian cyclic moment now sees the full ROOT
response functional. The kernel here is the genuine RANDOM-centered
Schur polynomial kernel from the checked cyclic identity; this does not
replace its random scalar center by an MP expectation or a fixed beta. -/
theorem integral_schurRandomCenteredPolynomialProduct_trace_eq_fullReduced_rootResponses
    (hd : d≠0) (p : Fin j→ℝ[X]) (hj : 0 < j) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>schurRandomCenteredKernel v (p b))).prod.trace
        ∂gaussianSample d m)=
      ∑S : Finset (Fin j),fullReducedEndpointRootResponseMass (d:=d) (m:=m) S p := by
  rw [integral_schurRandomCenteredPolynomialProduct_trace_eq_signed_pairing_sectors hd p hj]
  change (∑x : (b : Fin j)→ Fin ((p b).natDegree+1),(∏b,(p b).coeff (x b).val)*
    ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing (fun b=>(x b).val),
      signedEndpointSectorKernel P.val S d m)=_
  calc
    _=∑x : (b : Fin j)→ Fin ((p b).natDegree+1),(∏b,(p b).coeff (x b).val)*
        ∑S : Finset (Fin j),∑P : SchurEndpointRawPairing (fun b=>(x b).val),
          if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      exact (rootFunctional_centered_raw_sum (d:=d) (m:=m) (fun b=>(x b).val) S).symm
    _=∑S : Finset (Fin j),centeredEndpointPolynomialSectorMass (d:=d) (m:=m) S p := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [centeredEndpointPolynomialSectorMass,Finset.mul_sum]
    _=_ := sum_centeredEndpointPolynomialSectorMass_eq_fullReducedRootResponse p

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
