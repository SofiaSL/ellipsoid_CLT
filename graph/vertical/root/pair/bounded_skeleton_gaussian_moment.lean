import graph.vertical.root.pair.marked_gap_gaussian_moment
import graph.multi.walk.clean.marked
import graph.multi.walk.clean.marked_skeleton_run_bound
import graph.offdiag.schur.coupled.source_finite_tensor

/-!
# Bounded skeleton gaussian moment

This module collects the following parts, each in its own section:

- `oriented_skeleton_gaussian_moment`: Actual full orientation summation on the genuine fixed-profile marked-gap family. Canonical kernel independence was proved before this reindex. Hit orientations contribute their explicit factor2^H; ev
- `bounded_skeleton_gaussian_moment`: The complete signed source/response profile box is reindexed to one actual bounded skeleton family. The common run range is justified by empty original fibers. Source is the genuine inr walk; response
-/

/-! ## `oriented_skeleton_gaussian_moment` -/

section

/-! Actual full orientation summation on the genuine fixed-profile
marked-gap family. Canonical kernel independence was proved before this
reindex. Hit orientations contribute their explicit factor2^H; every
fresh unit receives the full finite-feature aspect. All source/response
signs remain inside the whole Gaussian identity. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

noncomputable local instance orientedGaussianMarkedFiberFintype
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (N : ℕ) (L : Fin K⊕Fin K→ℕ) :
    Fintype {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) N //
      markedGapProfile c=L}:=Fintype.ofFinite _
noncomputable local instance orientedGaussianSkeletonFiberFintype
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (N : ℕ) (L : Fin K⊕Fin K→ℕ) :
    Fintype {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) N //
      markedGapSkeletonProfile s=L}:=Fintype.ofFinite _

/-- The proved canonical kernel, with the genuine residual gate, is a
function only of the terminal and increasing retained hit counts. -/
noncomputable def skeletonGaussianCoefficient (d m : ℕ)
    (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N→ℕ) : ℝ :=
  if ResidualAdmissibleState σ κ next T.val then
    normalizedGaussianRetainedHitMass σ κ next T.val h d m (fun _ _=>1)
  else 0

private theorem marked_gap_gaussian_coefficient_eq (d m : ℕ) (γ : ℝ)
    (c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) N) :
    (if ResidualAdmissibleState σ κ next c.1.val then
      normalizedGaussianRetainedHitMass σ κ next c.1.val
        (fun i=>(c.2 i).2.length) d m (fun _ _=>1) *
          (gramFiniteFeatureScale d*γ/2)^
            (∑i : Fin N,MarkedWordGaps.unmarkedLength (c.2 i))
    else 0)=
      skeletonGaussianCoefficient σ κ next d m (eraseMarkedGapCode c).1
        (markedSkeletonHitProfile (eraseMarkedGapCode c)) *
          (gramFiniteFeatureScale d*γ/2)^
            markedSkeletonFreshCount (eraseMarkedGapCode c) := by
  have hh : markedSkeletonHitProfile (eraseMarkedGapCode c)=
      (fun i=>(c.2 i).2.length) := by
    funext i
    simp only [markedSkeletonHitProfile,eraseMarkedGapCode,literalGapShape,List.length_map]
  have hf : markedSkeletonFreshCount (eraseMarkedGapCode c)=
      ∑i : Fin N,MarkedWordGaps.unmarkedLength (c.2 i):=rfl
  rw [hh,hf]
  change _=skeletonGaussianCoefficient σ κ next d m c.1
    (fun i=>(c.2 i).2.length) *
      (gramFiniteFeatureScale d*γ/2)^(∑i : Fin N,MarkedWordGaps.unmarkedLength (c.2 i))
  unfold skeletonGaussianCoefficient
  by_cases hr : ResidualAdmissibleState σ κ next c.1.val <;>
    simp only [hr,ite_true,ite_false,zero_mul]

/-- The SAME finite original joint profile, now with every marked and
fresh orientation summed through its actual complete fiber. The hit
factor2^H is explicit and has not been absorbed into a kernel bound. -/
noncomputable def orientedSkeletonGaussianStreamMass
    (r l : Fin K→ℕ) (d m : ℕ) (γ : ℝ) : ℝ :=
  ∑n : Fin ((∑b,walkLength r l b)+1),
    (∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
        markedGapSkeletonProfile s=walkLength r l},
      (2 : ℝ)^markedSkeletonHitCount s.val *
        skeletonGaussianCoefficient σ κ next d m s.val.1 (markedSkeletonHitProfile s.val) *
          (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val) /
            ((2^n.val*n.val.factorial : ℕ) : ℝ)

theorem markedGapGaussianStreamMass_eq_orientedSkeleton
    (r l : Fin K→ℕ) (d m : ℕ) (γ : ℝ) :
    markedGapGaussianStreamMass σ κ next r l d m γ=
      orientedSkeletonGaussianStreamMass σ κ next r l d m γ := by
  unfold markedGapGaussianStreamMass orientedSkeletonGaussianStreamMass
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg (fun z : ℝ=>z/((2^n.val*n.val.factorial : ℕ) : ℝ))
  change (∑c : {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) n.val //
      markedGapProfile c=walkLength r l},
    if ResidualAdmissibleState σ κ next c.val.1.val then
      normalizedGaussianRetainedHitMass σ κ next c.val.1.val
        (fun i=>(c.val.2 i).2.length) d m (fun _ _=>1) *
          (gramFiniteFeatureScale d*γ/2)^
            (∑i : Fin n.val,MarkedWordGaps.unmarkedLength (c.val.2 i))
    else 0)=_
  calc
    _=∑c : {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) n.val //
        markedGapProfile c=walkLength r l},
      skeletonGaussianCoefficient σ κ next d m (eraseMarkedGapCode c.val).1
        (markedSkeletonHitProfile (eraseMarkedGapCode c.val)) *
          (gramFiniteFeatureScale d*γ/2)^
            markedSkeletonFreshCount (eraseMarkedGapCode c.val) := by
      apply Finset.sum_congr rfl
      intro c _
      exact marked_gap_gaussian_coefficient_eq σ κ next d m γ c.val
    _=∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
        markedGapSkeletonProfile s=walkLength r l},
      (2 : ℝ)^markedSkeletonHitCount s.val *
        skeletonGaussianCoefficient σ κ next d m s.val.1 (markedSkeletonHitProfile s.val) *
          (2*(gramFiniteFeatureScale d*γ/2))^markedSkeletonFreshCount s.val :=
      sum_fixedProfile_markedGap_orientations (walkLength r l)
        (skeletonGaussianCoefficient σ κ next d m) (gramFiniteFeatureScale d*γ/2)
    _=_:=by rw [show 2*(gramFiniteFeatureScale d*γ/2)=gramFiniteFeatureScale d*γ by ring]

theorem retainedCollisionStreamMass_gaussian_eq_orientedSkeleton
    (r l : Fin K→ℕ) (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    retainedCollisionStreamMass σ r κ l next d m
      ((d : ℝ)⁻¹^(2*generatedClassEdgeCount (stemFamily σ r) l))=
        orientedSkeletonGaussianStreamMass σ κ next r l d m γ :=
  (retainedCollisionStreamMass_gaussian_eq_markedGap σ κ next r l d m hd hcal).trans
    (markedGapGaussianStreamMass_eq_orientedSkeleton σ κ next r l d m γ)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

/-- The literal raw root-pair branch after the ACTUAL full orientation
fiber sum. The original source signs, sectors, response polynomials and
shared original length restrictions remain in one signed Gaussian identity. -/
theorem integral_rawRootPairSourceResponse_trace_eq_orientedSkeleton_gaussian
    {K d m : ℕ} (σ : Fin K→ FramedShape)
    (hσ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0< K) (hd : 0< d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>rawRootPairSourceResponse (σ b) γ N v)).prod.trace
        ∂gaussianSample d m)=
      ∑r : Fin K→ Fin (N+1),(∏b,(-1 : ℝ)^(r b).val) *
        (∑k : Fin K→ Fin 3,∑q : Fin K→ Fin (N+1),
          orientedSkeletonGaussianStreamMass σ k nextIndex (fun b=>(r b).val)
            (fun b=>(q b).val) d m γ *
              ∏b,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
                (gramIndependentGapWeightSeries d m *
                  (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val)) := by
  have he:=integral_rawRootPairSourceResponse_trace_eq_markedGap_gaussian
    (d:=d) (m:=m) σ hσ γ N hK hd hcal
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun z : ℝ=>z * ∏b,
    mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
      (gramIndependentGapWeightSeries d m *
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val))
    (markedGapGaussianStreamMass_eq_orientedSkeleton σ k nextIndex
      (fun b=>(r b).val) (fun b=>(q b).val) d m γ)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end

/-! ## `bounded_skeleton_gaussian_moment` -/

section

/-! The complete signed source/response profile box is reindexed to one
actual bounded skeleton family. The common run range is justified by
empty original fibers. Source is the genuine inr walk; response is inl.
No absolute value or profile selector is discarded. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource CompressedLiftGram MPInverse
open HorizontalMPEvolution MultiWalkSource.RawCleanUnitState
variable {K : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

noncomputable local instance boundedMomentSkeletonFiberFintype
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (n : ℕ) (L : Fin K⊕Fin K→ℕ) :
    Fintype {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n //
      markedGapSkeletonProfile s=L}:=Fintype.ofFinite _
noncomputable local instance boundedMomentSkeletonBoxFintype
    (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (n N : ℕ) :
    Fintype (BoundedMarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n N):=
  Fintype.ofFinite _

private theorem boundedMoment_doubleSum_transport
    {X A : Type*} [AddCommMonoid A] {FX GX : Fintype X}
    (f : X→ X→ A) (a : A)
    (he : (∑x∈@Finset.univ X FX,∑y∈@Finset.univ X FX,f x y)=a) :
    (∑x∈@Finset.univ X GX,∑y∈@Finset.univ X GX,f x y)=a := by
  have hi : FX=GX:=Subsingleton.elim _ _
  cases hi
  exact he

/-- This is the literal signed Gaussian skeleton contribution. The
profile's source entry is inr and its response entry is inl. -/
noncomputable def boundedSkeletonGaussianSummand (d m : ℕ) (γ : ℝ) (N : ℕ)
    {n : ℕ} (s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n) : ℝ :=
  ((2 : ℝ)^markedSkeletonHitCount s *
      skeletonGaussianCoefficient σ κ next d m s.1 (markedSkeletonHitProfile s) *
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s) /
          ((2^n*n.factorial : ℕ) : ℝ) *
    ∏b : Fin K,coupledRawPrimitiveTensorMode true d m γ N
      (markedGapSkeletonProfile s (.inr b)) (markedGapSkeletonProfile s (.inl b))

/-- The actual finite common run index and actual bounded original
profile; the residual gate remains inside the canonical coefficient. -/
noncomputable def boundedSkeletonGaussianMass (d m : ℕ) (γ : ℝ) (N : ℕ) : ℝ :=
  ∑n : Fin (2*K*N+1),
    ∑s : BoundedMarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val N,
      boundedSkeletonGaussianSummand σ κ next d m γ N s.val

private theorem bounded_profile_coupled_coefficient
    (d m : ℕ) (γ : ℝ) (N n : ℕ)
    (r q : Fin K→ Fin (N+1))
    (s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n //
      markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)}) :
    (∏b : Fin K,coupledRawPrimitiveTensorMode true d m γ N
      (markedGapSkeletonProfile s.val (.inr b)) (markedGapSkeletonProfile s.val (.inl b)))=
    (∏b : Fin K,(-1 : ℝ)^(r b).val)*
      ∏b : Fin K,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
        (gramIndependentGapWeightSeries d m *
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val) := by
  rw [s.property]
  change (∏b : Fin K,coupledRawPrimitiveTensorMode true d m γ N (r b).val (q b).val)=_
  calc
    _=∏b : Fin K,coupledRawPrimitiveMode d m γ N (r b).val (q b).val := by
      apply Finset.prod_congr rfl
      intro b _
      unfold coupledRawPrimitiveTensorMode
      rw [ite_eq_right (by rintro ⟨_,hr⟩;have hb:=(r b).isLt;omega)]
    _=_:=prod_coupledRawPrimitiveMode_eq_signed_response d m γ N
      (fun b=>(r b).val) (fun b=>(q b).val)

private theorem fixedProfile_signed_oriented_eq
    (d m : ℕ) (γ : ℝ) (N : ℕ) (r q : Fin K→ Fin (N+1)) :
    (∏b : Fin K,(-1 : ℝ)^(r b).val)*
      (orientedSkeletonGaussianStreamMass σ κ next (fun b=>(r b).val)
        (fun b=>(q b).val) d m γ *
        ∏b : Fin K,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
          (gramIndependentGapWeightSeries d m *
            (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val))=
    ∑n : Fin ((∑b,walkLength (fun b=>(r b).val) (fun b=>(q b).val) b)+1),
      ∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
        markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)},
        boundedSkeletonGaussianSummand σ κ next d m γ N s.val := by
  unfold orientedSkeletonGaussianStreamMass
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold boundedSkeletonGaussianSummand
  rw [bounded_profile_coupled_coefficient σ κ d m γ N n.val r q s]
  ring

private theorem twoProfile_sum_le_run_cap (N : ℕ) (r q : Fin K→ Fin (N+1)) :
    (∑b,walkLength (fun b=>(r b).val) (fun b=>(q b).val) b)≤2*K*N := by
  have hc:=finiteProfile_sum_le_cap N (Sum.elim q r)
  have hp : (fun b : Fin K⊕Fin K=>(Sum.elim q r b).val)=
      walkLength (fun b=>(r b).val) (fun b=>(q b).val) := by
    funext b
    cases b <;> rfl
  have hi : Fintype.card (Fin K⊕Fin K)=2*K := by simp [two_mul]
  rw [hp,hi] at hc
  exact hc

/-- Complete original signed source and response sums, with a common
run index obtained only by extending through proved empty labeled fibers. -/
theorem sum_signed_oriented_eq_boundedSkeleton
    (d m : ℕ) (γ : ℝ) (N : ℕ) :
    (∑r : Fin K→ Fin (N+1),∑q : Fin K→ Fin (N+1),
      (∏b : Fin K,(-1 : ℝ)^(r b).val)*
        (orientedSkeletonGaussianStreamMass σ κ next (fun b=>(r b).val)
          (fun b=>(q b).val) d m γ *
          ∏b : Fin K,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
            (gramIndependentGapWeightSeries d m *
              (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val)))=
      boundedSkeletonGaussianMass σ κ next d m γ N := by
  let f := fun (n : ℕ)
    (s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n)=>
      boundedSkeletonGaussianSummand σ κ next d m γ N s
  calc
    _=∑r : Fin K→ Fin (N+1),∑q : Fin K→ Fin (N+1),
      ∑n : Fin ((∑b,walkLength (fun b=>(r b).val) (fun b=>(q b).val) b)+1),
        ∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
          markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)},
          f n.val s.val := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro q _
      exact fixedProfile_signed_oriented_eq σ κ next d m γ N r q
    _=∑r : Fin K→ Fin (N+1),∑q : Fin K→ Fin (N+1),
      ∑n : Fin (2*K*N+1),
        ∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
          markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)},
          f n.val s.val := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro q _
      exact sum_fixedProfile_runIndex_extend
        (walkLength (fun b=>(r b).val) (fun b=>(q b).val)) (2*K*N)
          (twoProfile_sum_le_run_cap N r q) f
    _=∑r : Fin K→ Fin (N+1),∑n : Fin (2*K*N+1),∑q : Fin K→ Fin (N+1),
        ∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
          markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)},
          f n.val s.val := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _=∑n : Fin (2*K*N+1),∑r : Fin K→ Fin (N+1),∑q : Fin K→ Fin (N+1),
        ∑s : {s : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val //
          markedGapSkeletonProfile s=walkLength (fun b=>(r b).val) (fun b=>(q b).val)},
          f n.val s.val := Finset.sum_comm
    _=∑n : Fin (2*K*N+1),
        ∑s : BoundedMarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n.val N,
          f n.val s.val := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      have he:=sum_twoProfileBox_markedGapSkeleton N (f n.val)
      exact boundedMoment_doubleSum_transport _ _ he
    _=_:=rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

/-- The literal whole raw root-pair trace, including every original
source sign, sector and response coefficient, is one complete bounded
actual skeleton sum. No analytic estimate or absolute value is used. -/
theorem integral_rawRootPairSourceResponse_trace_eq_boundedSkeleton_gaussian
    {K d m : ℕ} (σ : Fin K→ FramedShape)
    (hσ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0< K) (hd : 0< d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>rawRootPairSourceResponse (σ b) γ N v)).prod.trace
        ∂gaussianSample d m)=
      ∑κ : Fin K→ Fin 3,boundedSkeletonGaussianMass σ κ nextIndex d m γ N := by
  have he:=integral_rawRootPairSourceResponse_trace_eq_orientedSkeleton_gaussian
    (d:=d) (m:=m) σ hσ γ N hK hd hcal
  refine he.trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro κ _
  exact sum_signed_oriented_eq_boundedSkeleton σ κ nextIndex d m γ N

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
