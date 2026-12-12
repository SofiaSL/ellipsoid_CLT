import graph.offdiag.schur.source.polynomial_moment
import graph.offdiag.schur.actual.reduced_domain
import graph.finite.native
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count
import graph.offdiag.schur.tracefree_sector_sum
import graph.trace.free
import graph.offdiag.schur.surviving

/-!
# Paired root component cancellation

This module collects the following parts, each in its own section:

- `gap_moment`: The actual original Schur-source product moment, after all complete leading forests and singleton strips have been summed with their signs. The common reduced raw family keeps every original source/ou
- `common_box_moment`: The original coupled Gaussian source moment in one common finite length box. Extra affine modes vanish by the literal source degree; all source/output sectors and signed coefficients remain inside the
- `paired_root_energy_family`
- `paired_root_component_cancellation`
-/

/-! ## `gap_moment` -/

section

/-! The actual original Schur-source product moment, after all complete
leading forests and singleton strips have been summed with their signs.
The common reduced raw family keeps every original source/output sector;
its coefficient responses use the true independent-gap series G. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite MPInverse SchurSourcePhysical.Stationary
variable {I : Type} [Fintype I] {d m : ℕ}
noncomputable local instance sourceGapMomentRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) : Fintype (SchurSourcePhysical.RawPairing τ l s):=Fintype.ofFinite _

 theorem integral_diagonalSchurSourcePolynomialProduct_eq_independent_gap_response (hd : d≠0)
    (τ : I → FramedShape) (p : I → ℝ[X])
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑s : I → Fin 2,∑q : (b : I) → Fin ((p b).natDegree+1),
        actualNoLeadingRowsSignedMass (m:=m) τ (fun b=>(q b).val) s Finset.univ kind*
          ∏b : I,mpSeriesCoefficientFunctional (p b)
            (PowerSeries.X^(q b).val*(gramIndependentGapWeightSeries d m)^((q b).val+1)):=by
  rw [integral_diagonalSchurSourcePolynomialProduct_eq_actualSignedRootMass hd τ p hrows kind]
  have hr (L : (b : I) → Fin ((p b).natDegree+1)) (s : I → Fin 2) :
      (∑P : SchurSourcePhysical.RawPairing τ (fun b=>(L b).val) s,
        actualSignedRootMass (m:=m) τ (fun b=>(L b).val) s P kind)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) (Finset.univ : Finset I).toList
        (fun l=>actualNoLeadingRowsSignedMass (m:=m) τ l s Finset.univ kind)
          (fun b=>(L b).val):=
    sum_actualSignedRootMass_eq_canonical_independent_gaps τ s kind (fun b=>(L b).val)
  simp_rw [hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  exact nativeForest_signed_polynomial_adjoint_canonical (gramIndependentGapWeightSeries d m) p
    (fun l=>actualNoLeadingRowsSignedMass (m:=m) τ l s Finset.univ kind)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `common_box_moment` -/

section

/-! The original coupled Gaussian source moment in one common finite
length box. Extra affine modes vanish by the literal source degree;
all source/output sectors and signed coefficients remain inside the sum. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite MPInverse SchurSourcePhysical.Stationary FiniteCoordinateAdjoint
variable {I : Type} [Fintype I] {d m : ℕ}

 theorem integral_diagonalSchurSourcePolynomialProduct_eq_common_box_response (hd : d≠0)
    (τ : I → FramedShape) (p : I → ℝ[X]) (L : ℕ) (hL : ∀i,(p i).natDegree≤ L)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑s : I → Fin 2,∑q : I → Fin (L+1),
        actualNoLeadingRowsSignedMass (m:=m) τ (fun b=>(q b).val) s Finset.univ kind*
          ∏b : I,mpSeriesCoefficientFunctional (p b)
            (gramIndependentGapWeightSeries d m*
              (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val):=by
  classical
  rw [integral_diagonalSchurSourcePolynomialProduct_eq_independent_gap_response hd τ p hrows kind]
  apply Finset.sum_congr rfl
  intro s _
  let f : (I → Fin (L+1)) → ℝ:=fun q=>
    actualNoLeadingRowsSignedMass (m:=m) τ (fun b=>(q b).val) s Finset.univ kind*
      ∏b : I,mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val)
  have hz (q : I → Fin (L+1)) (hq : ∃i,(p i).natDegree<(q i).val) : f q=0:=by
    obtain ⟨i,hi⟩:=hq
    have hh:=mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p i)
      (gramIndependentGapWeightSeries d m) (q i).val hi
    have hp : (∏b : I,mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val))=0:=
      Finset.prod_eq_zero (Finset.mem_univ i) hh
    dsimp only [f]
    rw [hp,mul_zero]
  calc
    _=∑q : (b : I) → Fin ((p b).natDegree+1),f (finiteBoxEmbedding (fun b=>(p b).natDegree) L hL q):=by
      apply Finset.sum_congr rfl
      intro q _
      simp only [f,finiteBoxEmbedding]
      congr 1
      apply Finset.prod_congr rfl
      intro b _
      rw [independent_gap_mode_normal_form]
      rfl
    _=_:=finiteBox_sum_eq_of_vanishing (fun b=>(p b).natDegree) L hL f hz

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `paired_root_energy_family` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy
open GramRankOne InitialWrapHermite SchurSourcePhysical
variable {J : Type} [Fintype J] {d m : ℕ}

abbrev Copy (J : Type) := J×Fin 2

noncomputable local instance sourceEnergy80CopyDecidableEq (J : Type) :
    DecidableEq (Copy J) := Classical.decEq _

/-- Literal source-vector coordinate, before any inverse substitution. -/
noncomputable def sourceVector (v : Fin m  →  Fin d  →  ℝ) (τ : FramedShape)
    (p : Polynomial ℝ) : Fin d  →  ℝ :=
  (traceFreeDiagonalCoordinates v)ᵀ *ᵥ
    ((aeval (offdiagGram v) p) *ᵥ constraintMap v (τ.toShape.matrix v))

theorem sourceVector_apply (v : Fin m  →  Fin d  →  ℝ) (τ : FramedShape)
    (p : Polynomial ℝ) (a : Fin d) :
    sourceVector v τ p a=diagonalSchurSourcePolynomial v p (some a) τ := rfl

/-- The two original sources/polynomials may differ. Equal inputs give
exactly the Euclidean square of the actual source vector. -/
noncomputable def sourceEnergyBlock (v : Fin m  →  Fin d  →  ℝ)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (b : J) : ℝ :=
  sourceVector v (τ (b,0)) (p (b,0)) ⬝ᵥ sourceVector v (τ (b,1)) (p (b,1))

omit [Fintype J] in
theorem sourceEnergyBlock_eq_query_sum (v : Fin m  →  Fin d  →  ℝ)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (b : J) :
    sourceEnergyBlock v τ p b=
      ∑a : Fin d,diagonalSchurSourcePolynomial v (p (b,0)) (some a) (τ (b,0))*
        diagonalSchurSourcePolynomial v (p (b,1)) (some a) (τ (b,1)) := rfl

theorem sourceEnergyBlocks_product_eq_queries (v : Fin m  →  Fin d  →  ℝ)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) :
    (∏b : J,sourceEnergyBlock v τ p b)=
      ∑a : J  →  Fin d,∏i : Copy J,
        diagonalSchurSourcePolynomial v (p i) (some (a i.1)) (τ i) := by
  simp_rw [sourceEnergyBlock_eq_query_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Copy,Fintype.prod_prod_type,Fin.prod_univ_two]

theorem sourceEnergyBlocks_product_isPolyFn (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>∏b : J,sourceEnergyBlock v τ p b) := by
  simp_rw [sourceEnergyBlocks_product_eq_queries]
  apply IsPolyFn.sum
  intro a ha
  exact diagonalSchurSourcePolynomialProduct_isPolyFn hd τ p (fun i=>some (a i.1))

theorem traceFreeDiagonalWeight_symm (a b : Fin d) :
    traceFreeDiagonalWeight a b=traceFreeDiagonalWeight b a := by
  unfold traceFreeDiagonalWeight
  by_cases hab : a=b
  · subst b;rfl
  · simp only [hab,Ne.symm hab,ite_false]

/-- The EXACT actual output-query contraction. No factor d, absolute
value or independent-label restriction is introduced by this sum. -/
theorem sum_output_query_pair (hd : d  ≠  0) (c0 c1 : Fin d) :
    (∑a : Fin d,traceFreeDiagonalWeight a c0*traceFreeDiagonalWeight a c1)=
      traceFreeDiagonalWeight c0 c1 := by
  have he (a : Fin d) : traceFreeDiagonalWeight a c0*traceFreeDiagonalWeight a c1=
      traceFreeDiagonalWeight c0 a*traceFreeDiagonalWeight c1 a :=
    congrArg₂ (fun x y : ℝ=>x*y) (traceFreeDiagonalWeight_symm a c0)
      (traceFreeDiagonalWeight_symm a c1)
  simp_rw [he]
  simpa only [traceFreeDiagonalWeight,eq_comm] using sum_traceFreeDiagonalWeight_mul hd c0 c1

/-- Each block has its OWN query a_b. Summing all queries gives one
signed projector between the two actual root labels of that block. -/
theorem sum_output_queries (hd : d  ≠  0) (c : Copy J  →  Fin d) :
    (∑a : J  →  Fin d,∏i : Copy J,traceFreeDiagonalWeight (a i.1) (c i))=
      ∏b : J,traceFreeDiagonalWeight (c (b,0)) (c (b,1)) := by
  simp only [Copy,Fintype.prod_prod_type,Fin.prod_univ_two]
  rw [←Fintype.prod_sum (fun (b : J) (a : Fin d) =>
    traceFreeDiagonalWeight a (c (b,0))*traceFreeDiagonalWeight a (c (b,1)))]
  apply Finset.prod_congr rfl
  intro b hb
  exact sum_output_query_pair hd _ _

noncomputable local instance sourceEnergy80RawFintype
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (s : Copy J  →  Fin 2) :
    Fintype (RawPairing τ l s) := Fintype.ofFinite _

noncomputable def pairedRootCoefficient (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (Y : GeneratedLabels τ l (fun _=>0) P d m) : ℝ :=
  ∏b : J,traceFreeDiagonalWeight
    (Y.circle (Quotient.mk _ (.inr (.inr (b,0)))))
    (Y.circle (Quotient.mk _ (.inr (.inr (b,1)))))

noncomputable def pairedRootMass (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (d m : ℕ) : ℝ :=
  (∑Y : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P Y)*
    (d : ℝ)⁻¹^(2*Nat.card (Row τ l))

private theorem projected_query_weight_zero (s : Copy J  →  Fin 2) (hs : s  ≠  fun _=>0)
    (a : J  →  Fin d) (c : Copy J  →  Fin d) :
    (∏i : Copy J,schurSourceProjectedRootWeight (some (a i.1)) (s i) (c i))=0 := by
  have hb : ∃i : Copy J,s i  ≠  0 := by
    by_contra hn
    apply hs
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hb
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [schurSourceProjectedRootWeight,ite_eq_right hi]

private theorem sum_queries_mass_inactive (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (s : Copy J  →  Fin 2) (hs : s  ≠  fun _=>0) (P : RawPairing τ l s) :
    (∑a : J  →  Fin d,Stationary.actualSignedRootMass (m:=m) τ l s P
      (fun i=>some (a i.1)))=0 := by
  apply Finset.sum_eq_zero
  intro a ha
  unfold Stationary.actualSignedRootMass
  have hz (Y : GeneratedLabels τ l s P d m) :
      (∏i : Copy J,schurSourceProjectedRootWeight (some (a i.1)) (s i)
        (Y.circle (Quotient.mk _ (.inr (.inr i)))))=0 :=
    projected_query_weight_zero s hs a _
  simp only [hz,Finset.sum_const_zero,zero_mul]

private theorem sum_queries_mass_active (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (P : RawPairing τ l (fun _=>0)) :
    (∑a : J  →  Fin d,Stationary.actualSignedRootMass (m:=m) τ l (fun _=>0) P
      (fun i=>some (a i.1)))=pairedRootMass τ l P d m := by
  unfold Stationary.actualSignedRootMass pairedRootMass
  rw [←Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro Y hY
  simp only [schurSourceProjectedRootWeight,ite_true]
  exact sum_output_queries hd (fun i=>Y.circle (Quotient.mk _ (.inr (.inr i))))

/-- Both output-query contraction and inactive-sector cancellation are
inside the SAME original raw Gaussian family. Every numerical coincidence
and every original Hermite-factor color is retained. -/
theorem sum_queries_signed_root_masses_eq_paired (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    (∑a : J  →  Fin d,∑s : Copy J  →  Fin 2,∑P : RawPairing τ l s,
      Stationary.actualSignedRootMass (m:=m) τ l s P (fun i=>some (a i.1)))=
      ∑P : RawPairing τ l (fun _=>0),pairedRootMass τ l P d m := by
  calc
    _=∑s : Copy J  →  Fin 2,∑P : RawPairing τ l s,∑a : J  →  Fin d,
      Stationary.actualSignedRootMass (m:=m) τ l s P (fun i=>some (a i.1)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
    _=_ := by
      rw [Finset.sum_eq_single (fun _ : Copy J=>(0 : Fin 2))]
      · apply Finset.sum_congr rfl
        intro P hP
        exact sum_queries_mass_active hd τ l P
      · intro s hs hne
        apply Finset.sum_eq_zero
        intro P hP
        exact sum_queries_mass_inactive τ l s hne P
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))

private theorem energy_sum_eq_instance_transport {X : Type} {FX GX : Fintype X}
    (f : X → ℝ) (C : ℝ) (h : (∑ x ∈ @Finset.univ X FX, f x)=C) :
    (∑ x ∈ @Finset.univ X GX, f x)=C := by
  have hx : FX=GX := Subsingleton.elim _ _
  cases hx
  exact h

/-- The actual mixed energy moment, with original tau_0/tau_1, signs,
polynomial degrees and full proper-label/raw Gaussian family. No absolute
value, moment majorant or normal-family identity is used. -/
theorem integral_sourceEnergyBlocks_eq_paired_raw_family (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,sourceEnergyBlock v τ p b ∂gaussianSample d m)=
      ∑L : (∀i : Copy J,Fin ((p i).natDegree+1)),
        (∏i : Copy J,(p i).coeff (L i).val)*
          ∑P : RawPairing τ (fun i=>(L i).val) (fun _=>0),
            pairedRootMass τ (fun i=>(L i).val) P d m := by
  simp_rw [sourceEnergyBlocks_product_eq_queries]
  rw [integral_finsetSum]
  · simp_rw [integral_diagonalSchurSourcePolynomialProduct_eq_actualSignedRootMass hd τ p hrows]
    rw [Finset.sum_comm]
    apply energy_sum_eq_instance_transport
    apply Finset.sum_congr rfl
    intro L hL
    rw [←Finset.mul_sum]
    congr 1
    exact sum_queries_signed_root_masses_eq_paired (m:=m) hd τ (fun i=>(L i).val)
  · intro a ha
    exact (diagonalSchurSourcePolynomialProduct_isPolyFn hd τ p (fun i=>some (a i.1))).integrable

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy

end

/-! ## `paired_root_component_cancellation` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy
open GramRankOne InitialWrapHermite SchurSourcePhysical
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyCancel80QuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance energyCancel80RawFintype
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    Fintype (RawPairing τ l (fun _=>0)) := Fintype.ofFinite _

/-- Each original root retains its own literal output query. This helper
is only a finite signed product, with no common-query hypothesis. -/
private noncomputable def queryRootCoefficient (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (P : RawPairing τ l (fun _=>0))
    (X : GeneratedLabels τ l (fun _=>0) P d m) (a : Copy J  →  Fin d) : ℝ :=
  ∏i : Copy J,traceFreeDiagonalWeight (a i) (X.circle (rootCircleClass τ l (fun _=>0) P i))

private theorem queryRootCoefficient_recolor_single_root
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (P : RawPairing τ l (fun _=>0))
    (K : Quotient (coordinateConstraintSetoid τ l (fun _=>0) P)) (i0 : Copy J)
    (hSingle : ∀i,rootConstraintClass τ l (fun _=>0) P i=K  ↔  i=i0)
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l (fun _=>0) P d m)
    (a : Copy J  →  Fin d) :
    queryRootCoefficient τ l P (generatedLabelsRecolorEquiv τ l (fun _=>0) P K π X) a=
      traceFreeDiagonalWeight (a i0) (π (X.circle (rootCircleClass τ l (fun _=>0) P i0)))*
        ∏i∈Finset.univ.erase i0,traceFreeDiagonalWeight (a i)
          (X.circle (rootCircleClass τ l (fun _=>0) P i)) := by
  unfold queryRootCoefficient
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  apply congrArg₂ (fun x y : ℝ=>x*y)
  · rw [generatedLabelsRecolorEquiv_circle]
    have h0 : coordinateConstraintClass τ l (fun _=>0) P
        (rootCircleClass τ l (fun _=>0) P i0)=K := (hSingle i0).mpr rfl
    rw [ite_eq_left h0]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [generatedLabelsRecolorEquiv_circle]
    have hn : coordinateConstraintClass τ l (fun _=>0) P
        (rootCircleClass τ l (fun _=>0) P i)  ≠  K := by
      intro h
      exact (Finset.mem_erase.mp hi).1 ((hSingle i).mp h)
    rw [ite_eq_right hn]

private theorem queryRootCoefficient_sum_eq_zero_of_single_root_component
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0))
    (K : Quotient (coordinateConstraintSetoid τ l (fun _=>0) P)) (i0 : Copy J)
    (hSingle : ∀i,rootConstraintClass τ l (fun _=>0) P i=K  ↔  i=i0)
    (a : Copy J  →  Fin d) :
    (∑X : GeneratedLabels τ l (fun _=>0) P d m,queryRootCoefficient τ l P X a)=0 := by
  have hEach (X : GeneratedLabels τ l (fun _=>0) P d m) :
      (∑t : Fin d,queryRootCoefficient τ l P
        (generatedLabelsRecolorEquiv τ l (fun _=>0) P K (finCycle t) X) a)=0 := by
    simp_rw [queryRootCoefficient_recolor_single_root τ l P K i0 hSingle]
    rw [←Finset.sum_mul,sum_traceFreeDiagonalWeight_translate hd,zero_mul]
  have hInvariant (t : Fin d) :
      (∑X : GeneratedLabels τ l (fun _=>0) P d m,queryRootCoefficient τ l P
        (generatedLabelsRecolorEquiv τ l (fun _=>0) P K (finCycle t) X) a)=
        ∑X : GeneratedLabels τ l (fun _=>0) P d m,queryRootCoefficient τ l P X a :=
    generatedLabelsRecolor_sum_comp τ l (fun _=>0) P K (finCycle t)
      (fun X=>queryRootCoefficient τ l P X a)
  have hTotal : (d : ℝ)*
      (∑X : GeneratedLabels τ l (fun _=>0) P d m,queryRootCoefficient τ l P X a)=0 := by
    calc
      _=∑_t : Fin d,∑X : GeneratedLabels τ l (fun _=>0) P d m,
          queryRootCoefficient τ l P X a := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _=∑t : Fin d,∑X : GeneratedLabels τ l (fun _=>0) P d m,queryRootCoefficient τ l P
          (generatedLabelsRecolorEquiv τ l (fun _=>0) P K (finCycle t) X) a := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (hInvariant t).symm
      _=∑X : GeneratedLabels τ l (fun _=>0) P d m,∑t : Fin d,queryRootCoefficient τ l P
          (generatedLabelsRecolorEquiv τ l (fun _=>0) P K (finCycle t) X) a := Finset.sum_comm
      _=0 := by
        apply Finset.sum_eq_zero
        intro X hX
        exact hEach X
  exact (mul_eq_zero.mp hTotal).resolve_left (Nat.cast_ne_zero.mpr hd)

/-- Paired-root coupling does not prevent the true single-root COMPONENT
cancellation: its partner is outside this component. All numerical labels
are summed together before the cancellation is used. -/
theorem pairedRootCoefficient_sum_eq_zero_of_single_root_component
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0))
    (K : Quotient (coordinateConstraintSetoid τ l (fun _=>0) P)) (i0 : Copy J)
    (hSingle : ∀i,rootConstraintClass τ l (fun _=>0) P i=K  ↔  i=i0) :
    (∑X : GeneratedLabels τ l (fun _=>0) P d m,pairedRootCoefficient τ l P X)=0 := by
  have hp (X : GeneratedLabels τ l (fun _=>0) P d m) :
      pairedRootCoefficient τ l P X=
        ∑a : J  →  Fin d,queryRootCoefficient τ l P X (fun i=>a i.1) := by
    simpa only [pairedRootCoefficient,queryRootCoefficient,rootCircleClass] using
      (sum_output_queries hd (fun i=>X.circle (Quotient.mk _ (.inr (.inr i))))).symm
  simp_rw [hp]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  exact queryRootCoefficient_sum_eq_zero_of_single_root_component hd τ l P K i0 hSingle _

theorem pairedRootMass_eq_zero_of_single_root_component
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0))
    (hP : HasSingleRootConstraintComponent τ l (fun _=>0) P) :
    pairedRootMass τ l P d m=0 := by
  obtain ⟨K,i0,hSingle⟩ := hP
  unfold pairedRootMass
  rw [pairedRootCoefficient_sum_eq_zero_of_single_root_component hd τ l P K i0 hSingle,zero_mul]

theorem pairedRootMass_ne_zero_no_single_root_component
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    ¬HasSingleRootConstraintComponent τ l (fun _=>0) P := by
  intro hP
  exact hn (pairedRootMass_eq_zero_of_single_root_component hd τ l P hP)

/-- There are TWO original roots per energy block. A surviving complete
palette has at most one root component per block in CARDINALITY only;
this does not assert that a block lies in one coordinate component. -/
theorem rootConstraintComponents_card_le_energyBlocks_of_paired_mass_ne_zero
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (hn : pairedRootMass τ l P d m  ≠  0) :
    (rootConstraintComponents τ l (fun _=>0) P).card  ≤  Fintype.card J := by
  have h := rootConstraintComponents_card_le_half τ l (fun _=>0) P
    (pairedRootMass_ne_zero_no_single_root_component hd τ l P hn)
  have hcard : Fintype.card (Copy J)=2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  rw [hcard] at h
  omega

/-- An arbitrary genuine raw support multiplier, including BLOCK Wick
survival, is retained literally. Only complete zero palettes are removed. -/
theorem sum_weighted_pairedRootMass_eq_surviving (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (w : RawPairing τ l (fun _=>0)  →  ℝ) :
    (∑P : RawPairing τ l (fun _=>0),w P*pairedRootMass τ l P d m)=
      ∑P∈survivingRootRawPairings τ l (fun _=>0),w P*pairedRootMass τ l P d m := by
  rw [survivingRootRawPairings,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  by_cases hs : HasSingleRootConstraintComponent τ l (fun _=>0) P
  · rw [pairedRootMass_eq_zero_of_single_root_component hd τ l P hs]
    simp only [mul_zero,ite_self]
  · simp only [hs,not_false_eq_true,ite_true]

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy

end
