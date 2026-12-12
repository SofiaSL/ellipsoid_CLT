import graph.offdiag.schur.isolated_endpoint
import graph.partially_centered_hermite_moments
import graph.horizontal.source
import graph.polynomial.matrix_norm_moments

/-!
# Centered norm moment

This module collects the following parts, each in its own section:

- `scalar_entry`: The actual Schur polynomial is centered by its RANDOM ordinary Gram trace. Only the two original H2 endpoints are compensated; their random Gram tail stays inside every genuine path sum.
- `centered_cyclic_wick`: Exact centered endpoint-group cancellation for the actual cyclic Schur kernel. The two H2 endpoints of EVERY block are centered together. All original Gram tails remain random in one unmarked group, w
- `centered_norm_moment`: Literal polynomial and symmetry facts for the randomly centered Schur kernel. The trace-to-norm transfer retains the actual matrix and its random scalar; it does not replace the center by a determinis
-/

/-! ## `scalar_entry` -/

section

/-! The actual Schur polynomial is centered by its RANDOM ordinary Gram
trace. Only the two original H2 endpoints are compensated; their random
Gram tail stays inside every genuine path sum. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite

variable {d m : ℕ}

noncomputable def schurEndpointHermitePair (v : Fin m → Fin d → ℝ)
    (sample : Fin 2 → Fin m) (c : Fin 2 → Fin d) : ℝ :=
  centeredSquareCoordinate v (sample 0,c 0) *
    centeredSquareCoordinate v (sample 1,c 1)

noncomputable def schurEndpointHermiteMean (sample : Fin 2 → Fin m)
    (c : Fin 2 → Fin d) : ℝ :=
  if (sample 0,c 0) = (sample 1,c 1) then 2*(d : ℝ)⁻¹^2 else 0

noncomputable def schurEndpointHermiteCenteredPair (v : Fin m → Fin d → ℝ)
    (sample : Fin 2 → Fin m) (c : Fin 2 → Fin d) : ℝ :=
  schurEndpointHermitePair v sample c-schurEndpointHermiteMean sample c

theorem integral_schurEndpointHermitePair (sample : Fin 2 → Fin m)
    (c : Fin 2 → Fin d) :
    (∫v : Fin m → Fin d → ℝ,schurEndpointHermitePair v sample c
      ∂gaussianSample d m) = schurEndpointHermiteMean sample c := by
  simpa only [schurEndpointHermitePair,schurEndpointHermiteMean,one_div] using
    integral_centeredSquareCoordinate_mul (sample 0,c 0) (sample 1,c 1)

private theorem randomEntry_sum_fin_two (f : Fin d → Fin d → ℝ) :
    (∑c : Fin 2 → Fin d,f (c 0) (c 1)) = ∑x : Fin d,∑y : Fin d,f x y := by
  have he := ((finTwoArrowEquiv (Fin d)).symm.sum_comp
    (fun c : Fin 2 → Fin d => f (c 0) (c 1))).symm
  refine he.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

theorem schurEndpointPair_traceFree_expansion (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (sample : Fin 2 → Fin m) (a b : Fin d) :
    traceFreeDiagonalCoordinate v (sample 0) a *
      traceFreeDiagonalCoordinate v (sample 1) b =
      ∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
        schurEndpointHermitePair v sample c := by
  simp only [VerticalTraceFreeDiagonalWick.rootWeight,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    schurEndpointHermitePair]
  rw [randomEntry_sum_fin_two (fun x y : Fin d =>
    traceFreeDiagonalWeight a x * traceFreeDiagonalWeight b y *
      (centeredSquareCoordinate v (sample 0,x) * centeredSquareCoordinate v (sample 1,y)))]
  rw [traceFreeDiagonalCoordinate_eq_weighted_centered_square hd,
    traceFreeDiagonalCoordinate_eq_weighted_centered_square hd,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem schurEndpointMean_weighted (hd : d ≠ 0) (sample : Fin 2 → Fin m)
    (a b : Fin d) :
    (∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
      schurEndpointHermiteMean sample c) =
      if sample 0 = sample 1 then
        2*(d : ℝ)⁻¹^2*diagonalCoordinateProjector d a b else 0 := by
  have hm (c : Fin 2 → Fin d) : schurEndpointHermiteMean sample c =
      (Nat.card (GlobalNumericPairing (fun _ : Fin 2 => 2)
        (fun u => (sample u,c u))) : ℝ)*(d : ℝ)⁻¹^2 := by
    rw [SchurEndpointPair.endpointPairing_card]
    by_cases h : (sample 0,c 0) = (sample 1,c 1)
    · simp only [schurEndpointHermiteMean,h,ite_true,Nat.cast_ofNat]
    · simp only [schurEndpointHermiteMean,h,ite_false,Nat.cast_zero,zero_mul]
  simp_rw [hm,←mul_assoc]
  rw [←Finset.sum_mul,SchurEndpointPair.endpoint_weighted_card hd sample a b]
  split_ifs <;> ring

theorem schurEndpointCenteredPair_weighted (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (sample : Fin 2 → Fin m) (a b : Fin d) :
    (∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
      schurEndpointHermiteCenteredPair v sample c) =
      traceFreeDiagonalCoordinate v (sample 0) a *
        traceFreeDiagonalCoordinate v (sample 1) b -
      (if sample 0 = sample 1 then
        2*(d : ℝ)⁻¹^2*diagonalCoordinateProjector d a b else 0) := by
  simp only [schurEndpointHermiteCenteredPair,mul_sub,Finset.sum_sub_distrib]
  rw [←schurEndpointPair_traceFree_expansion hd,schurEndpointMean_weighted hd]

noncomputable def schurRandomTraceCenter (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) : ℝ :=
  2*(d : ℝ)⁻¹^2*(aeval (offdiagGram v) p).trace

noncomputable def schurRandomCenteredKernel (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) : Mat d :=
  traceFreeDiagonalSchurPolynomialKernel v p-
    schurRandomTraceCenter v p • diagonalCoordinateProjector d

noncomputable def schurEndpointCenteredPowerBlock (v : Fin m → Fin d → ℝ)
    (l : ℕ) : Mat d :=
  schurCyclicPowerBlock v l-
    (2*(d : ℝ)⁻¹^2*((offdiagGram v)^l).trace) • diagonalCoordinateProjector d

private theorem randomEntry_closed_open_walk_sum {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) (n : ℕ) :
    (∑A : Fin (n+1) → α,
      if A 0 = A (Fin.last n) then matrixOpenWalkWeight M A else 0) = (M^n).trace := by
  rw [fin_function_sum_cons]
  change (∑a : α,∑t : Fin n → α,
    if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n)
      then matrixOpenWalkWeight M (Fin.cons a t) else 0) = ∑a : α,(M^n) a a
  apply Finset.sum_congr rfl
  intro a _
  have h := matrix_open_walk_fixed_start M (fun b => if b = a then 1 else 0) n a
  have he : ((M^n)*ᵥ(fun b => if b = a then 1 else 0)) a = (M^n) a a := by
    simp only [Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [he] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n)
  · change (if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n) then _ else _) =
      _ * (if (Fin.cons a t : Fin (n+1) → α) (Fin.last n) = a then _ else _)
    rw [ite_eq_left ht,ite_eq_left ht.symm,mul_one]
  · change (if a = (Fin.cons a t : Fin (n+1) → α) (Fin.last n) then _ else _) =
      _ * (if (Fin.cons a t : Fin (n+1) → α) (Fin.last n) = a then _ else _)
    rw [ite_eq_right ht,ite_eq_right (Ne.symm ht),mul_zero]

/-- This is the pointwise ordinary ORIGINAL Gram trace, including l=0. -/
theorem closedOriginalGramMonomial_sum (v : Fin m → Fin d → ℝ) (l : ℕ) :
    (∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
      if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0) =
      ((offdiagGram v)^l).trace := by
  calc
    _ = ∑A : Fin (l+1) → Fin m,
        if A 0 = A (Fin.last l) then matrixOpenWalkWeight (offdiagGram v) A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : A 0 = A (Fin.last l)
      · simp only [hA,true_and,ite_true]
        exact (product_offdiagGram_entries v (fun e : Fin l =>
          (A e.castSucc,A e.succ))).symm
      · simp only [hA,false_and,ite_false,Finset.sum_const_zero]
    _ = _ := randomEntry_closed_open_walk_sum (offdiagGram v) l

private theorem randomEntry_power_entry (v : Fin m → Fin d → ℝ)
    (l : ℕ) (a b : Fin d) : schurCyclicPowerBlock v l a b =
    ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
      if ∀e,(D e).1 ≠ (D e).2 then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) *
          (traceFreeDiagonalCoordinate v (A 0) a *
            traceFreeDiagonalCoordinate v (A (Fin.last l)) b) else 0 := by
  rw [schurCyclicPowerBlock,diagonalSchurPowerChannel_traceFree,
    diagonalSchurPowerChannel_eq_paths]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro D _
  simp only [diagonalSchurPathTerm,diagonalRootColumn,
    VerticalDiagonalMixedRootWick.rootValue]
  split_ifs <;> ring

/-- The two H2 factors are centered together; every random Gram tail is
retained inside its actual original path monomial. -/
theorem schurEndpointCenteredPowerBlock_entry (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (l : ℕ) (a b : Fin d) :
    schurEndpointCenteredPowerBlock v l a b =
      ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        if ∀e,(D e).1 ≠ (D e).2 then
          gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) *
            (∑c : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![a,b] c *
              schurEndpointHermiteCenteredPair v (schurPathRootSamples A) c)
        else 0 := by
  simp_rw [schurEndpointCenteredPair_weighted hd]
  have he (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d) :
      (if ∀e,(D e).1 ≠ (D e).2 then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) *
          (traceFreeDiagonalCoordinate v (schurPathRootSamples A 0) a *
            traceFreeDiagonalCoordinate v (schurPathRootSamples A 1) b -
            (if schurPathRootSamples A 0 = schurPathRootSamples A 1 then
              2*(d : ℝ)⁻¹^2*diagonalCoordinateProjector d a b else 0)) else 0) =
      (if ∀e,(D e).1 ≠ (D e).2 then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) *
          (traceFreeDiagonalCoordinate v (A 0) a *
            traceFreeDiagonalCoordinate v (A (Fin.last l)) b) else 0) -
      (if A 0 = A (Fin.last l) ∧ (∀e,(D e).1 ≠ (D e).2) then
        gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) else 0) *
          (2*(d : ℝ)⁻¹^2*diagonalCoordinateProjector d a b) := by
    simp only [schurPathRootSamples,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    split_ifs <;> first | tauto | ring
  simp_rw [he,Finset.sum_sub_distrib,←Finset.sum_mul]
  rw [←randomEntry_power_entry,closedOriginalGramMonomial_sum]
  simp only [schurEndpointCenteredPowerBlock,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem schurRandomTraceCenter_eq_sum_powers (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    schurRandomTraceCenter v p =
      ∑n : Fin (p.natDegree+1),p.coeff n.val *
        (2*(d : ℝ)⁻¹^2*((offdiagGram v)^n.val).trace) := by
  have ht : (aeval (offdiagGram v) p).trace =
      ∑n : Fin (p.natDegree+1),p.coeff n.val*((offdiagGram v)^n.val).trace := by
    rw [Polynomial.aeval_eq_sum_range,Matrix.trace_sum]
    simp only [Matrix.trace_smul,smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      p.coeff n*((offdiagGram v)^n).trace) (p.natDegree+1)).symm
  rw [schurRandomTraceCenter,ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem schurRandomCenteredKernel_eq_sum_powerBlocks
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    schurRandomCenteredKernel v p =
      ∑n : Fin (p.natDegree+1),p.coeff n.val •
        schurEndpointCenteredPowerBlock v n.val := by
  rw [schurRandomCenteredKernel,
    traceFreeDiagonalSchurPolynomialKernel_eq_sum_powerBlocks,
    schurRandomTraceCenter_eq_sum_powers,Finset.sum_smul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [schurEndpointCenteredPowerBlock,smul_sub,smul_smul]

theorem traceFreeDiagonalSchurPolynomialKernel_centered_split
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (β : ℝ) :
    traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d =
      schurRandomCenteredKernel v p +
        (schurRandomTraceCenter v p-β) • diagonalCoordinateProjector d := by
  rw [schurRandomCenteredKernel,sub_smul]
  abel

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `centered_cyclic_wick` -/

section

/-! Exact centered endpoint-group cancellation for the actual cyclic Schur
kernel. The two H2 endpoints of EVERY block are centered together. All
original Gram tails remain random in one unmarked group, with all their
original factor colors and numerical coincidences unchanged. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite Wick OriginalEstimatesProof

variable {j d m : ℕ}

abbrev SchurEndpointFactor (l : Fin j → ℕ) :=
  SchurCyclicGramFactor l ⊕ SchurCyclicRoot j

def schurEndpointDegree (l : Fin j → ℕ) : SchurEndpointFactor l → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 2)

def schurEndpointGroup (l : Fin j → ℕ) : SchurEndpointFactor l → Option (Fin j) :=
  Sum.elim (fun _ => none) (fun b => some b.1)

def schurEndpointCoordinate {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j → Fin d) :
    SchurEndpointFactor l → Fin m × Fin d :=
  Sum.elim (schurCyclicCoordinate A D) (fun b => (schurCyclicRootSample A b,c b))

noncomputable def schurEndpointMarked (j : ℕ) : Finset (Option (Fin j)) :=
  Finset.univ.map ⟨Option.some,Option.some_injective (Fin j)⟩

abbrev SchurEndpointRawPairing (l : Fin j → ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (schurEndpointDegree l) => z.1)

def EverySchurEndpointGroupCrosses {l : Fin j → ℕ}
    (P : SchurEndpointRawPairing l) : Prop :=
  ∀b : Fin j,∃z : GlobalSlots (schurEndpointDegree l),
    schurEndpointGroup l z.1 = some b ∧
      schurEndpointGroup l (P.val z).1 ≠ some b

abbrev SchurEndpointSurvivingPairing {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j → Fin d) :=
  {P : SchurEndpointRawPairing l //
    Wick.PreservesPartition (fun z => schurEndpointCoordinate A D c z.1) P ∧
      EverySchurEndpointGroupCrosses P}

noncomputable local instance round62SchurEndpointRawFintype (l : Fin j → ℕ) :
    Fintype (SchurEndpointRawPairing l) := Fintype.ofFinite _

private theorem endpoint_factor_fiber {F : Type*} [Fintype F] (r : F → ℕ) (f : F) :
    fiberCount (fun z : GlobalSlots r => z.1) f = r f := by
  let E : {z : GlobalSlots r // z.1 = f} ≃ Fin (r f) := {
    toFun := by rintro ⟨⟨g,z⟩,h⟩;change g = f at h;subst g;exact z
    invFun := fun z => ⟨⟨f,z⟩,rfl⟩
    left_inv := by rintro ⟨⟨g,z⟩,h⟩;change g = f at h;subst g;rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr E).trans (Fintype.card_fin _)

/-- Only endpoint groups are forbidden from being isolated; partial
internal contractions within their four original slots remain permitted. -/
theorem everySchurEndpointGroupCrosses_iff {l : Fin j → ℕ}
    (P : SchurEndpointRawPairing l) :
    EverySchurEndpointGroupCrosses P ↔
      Disjoint (schurEndpointMarked j)
        (isolatedCopies (fun z => schurEndpointGroup l z.1) P) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro c hc hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨z,hz,hout⟩ := h b
    exact hout ((Finset.mem_filter.mp hi).2 z hz)
  · intro h b
    by_contra hn
    have hiso : CopyIsolated (fun z => schurEndpointGroup l z.1) P (some b) := by
      intro z hz
      by_contra hout
      exact hn ⟨z,hz,hout⟩
    have hm : some b ∈ schurEndpointMarked j := by simp [schurEndpointMarked]
    exact Finset.disjoint_left.mp h hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiso⟩)

noncomputable def schurCenteredEndpointMonomial {l : Fin j → ℕ}
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏b,schurEndpointHermiteCenteredPair v (schurPathRootSamples (A b))
      (fun u => c (b,u))) *
    ∏b,gramTraceMonomial v (VerticalRootPairGramWick.pathLabels (A b) (D b))

private theorem endpoint_none_ne_some (b : Fin j) :
    (none : Option (Fin j)) ≠ some b := by
  intro h
  cases h

private theorem endpoint_group_some {l : Fin j → ℕ}
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (b : Fin j) (v : Fin m → Fin d → ℝ) :
    hermiteCopyProduct (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
      (schurEndpointCoordinate A D c) (schurEndpointGroup l) (some b) v =
      schurEndpointHermitePair v (schurPathRootSamples (A b)) (fun u => c (b,u)) := by
  unfold hermiteCopyProduct
  simp_rw [endpoint_factor_fiber (schurEndpointDegree l)]
  simp only [SchurEndpointFactor,
    Fintype.prod_sum_type,schurEndpointDegree,schurEndpointGroup,schurEndpointCoordinate,
    Sum.elim_inl,Sum.elim_inr,endpoint_none_ne_some,ite_false,Finset.prod_const_one,
    one_mul,Option.some.injEq,SchurCyclicRoot,Fintype.prod_prod_type]
  have hp (k : Fin j) :
      (∏u : Fin 2,if k = b then
        (sampleHermite d 2).eval (v (schurCyclicRootSample A (k,u)) (c (k,u))) else 1) =
      if k = b then ∏u : Fin 2,
        (sampleHermite d 2).eval (v (schurCyclicRootSample A (k,u)) (c (k,u))) else 1 := by
    by_cases hk : k = b <;> simp only [hk,ite_true,ite_false,Finset.prod_const_one]
  simp_rw [hp]
  rw [Finset.prod_ite_eq']
  simp only [Finset.mem_univ,ite_true,Fin.prod_univ_two,schurCyclicRootSample,
    schurEndpointHermitePair,sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,centeredSquareCoordinate]

private theorem endpoint_group_none {l : Fin j → ℕ}
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) (v : Fin m → Fin d → ℝ) :
    hermiteCopyProduct (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
      (schurEndpointCoordinate A D c) (schurEndpointGroup l) none v =
      ∏b,gramTraceMonomial v (VerticalRootPairGramWick.pathLabels (A b) (D b)) := by
  unfold hermiteCopyProduct
  simp_rw [endpoint_factor_fiber (schurEndpointDegree l)]
  simp only [SchurEndpointFactor,
    Fintype.prod_sum_type,schurEndpointDegree,schurEndpointGroup,schurEndpointCoordinate,
    Sum.elim_inl,Sum.elim_inr,ite_true,Option.some_ne_none,ite_false,
    Finset.prod_const_one,mul_one,sampleHermite_one,Polynomial.eval_X,
    SchurCyclicGramFactor,Fintype.prod_sigma,schurCyclicCoordinate,gramTraceMonomial]

private theorem endpoint_unmarked (j : ℕ) :
    (Finset.univ : Finset (Option (Fin j))) \ schurEndpointMarked j = {none} := by
  ext c
  cases c <;> simp [schurEndpointMarked]

private theorem centeredMonomial_isPolyFn {l : Fin j → ℕ}
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) : IsPolyFn (schurCenteredEndpointMonomial A D c) := by
  apply IsPolyFn.mul
  · apply IsPolyFn.prod
    intro b _
    change IsPolyFn (fun v =>
      centeredSquareCoordinate v (schurPathRootSamples (A b) 0,c (b,0)) *
        centeredSquareCoordinate v (schurPathRootSamples (A b) 1,c (b,1)) -
        schurEndpointHermiteMean (schurPathRootSamples (A b)) (fun u => c (b,u)))
    simpa only [sub_eq_add_neg] using
      ((centeredSquareCoordinate_isPolyFn _).mul
        (centeredSquareCoordinate_isPolyFn _)).add (IsPolyFn.const
          (-schurEndpointHermiteMean (schurPathRootSamples (A b)) (fun u => c (b,u))))
  · exact IsPolyFn.prod Finset.univ (fun b _ =>
      gramTraceMonomial_isPolyFn (VerticalRootPairGramWick.pathLabels (A b) (D b)))

/-- One expectation, one full original-factor pairing. The common power
includes all original Gram and H2 endpoint slots. -/
theorem integral_schurCenteredEndpointMonomial {l : Fin j → ℕ}
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) :
    (∫v : Fin m → Fin d → ℝ,schurCenteredEndpointMonomial A D c v
      ∂gaussianSample d m) =
      (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) *
        (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  let round62EndpointGroupDecidableEq : DecidableEq (Option (Fin j)) :=
    fun _ _ => Classical.propDecidable _
  have hsd : (Finset.univ : Finset (Option (Fin j))) \ schurEndpointMarked j = {none} := by
    ext g
    cases g <;> simp [schurEndpointMarked]
  have h := integral_partially_centered_hermiteCopyProduct_eq_surviving
    (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
    (schurEndpointCoordinate A D c) (schurEndpointGroup l) (schurEndpointMarked j)
  have hleft (v : Fin m → Fin d → ℝ) :
      (∏g ∈ schurEndpointMarked j,
        (hermiteCopyProduct (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
          (schurEndpointCoordinate A D c) (schurEndpointGroup l) g v -
          ∫w : Fin m → Fin d → ℝ,
            hermiteCopyProduct (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
              (schurEndpointCoordinate A D c) (schurEndpointGroup l) g w
                ∂gaussianSample d m)) *
      (∏g ∈ (Finset.univ : Finset (Option (Fin j))) \ schurEndpointMarked j,
        hermiteCopyProduct (fun z : GlobalSlots (schurEndpointDegree l) => z.1)
          (schurEndpointCoordinate A D c) (schurEndpointGroup l) g v) =
      schurCenteredEndpointMonomial A D c v := by
    rw [hsd]
    simp only [schurEndpointMarked,Finset.prod_map,Function.Embedding.coeFn_mk,
      Finset.prod_singleton,endpoint_group_some,endpoint_group_none,
      integral_schurEndpointHermitePair,schurEndpointHermiteCenteredPair,
      schurCenteredEndpointMonomial]
  have hint := integral_congr_ae (μ := gaussianSample d m) (Filter.Eventually.of_forall hleft)
  have hmono := hint.symm.trans h
  have hG : Fintype.card (SchurCyclicGramFactor l) = 4*(∑b,l b) := by
    change Fintype.card (Σb : Fin j,Fin (l b) × Fin 4) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod,Fintype.card_fin]
    rw [←Finset.sum_mul]
    omega
  have hR : Fintype.card (SchurCyclicRoot j) = 2*j := by
    simp only [SchurCyclicRoot,Fintype.card_prod,Fintype.card_fin]
    omega
  have hcard : Fintype.card (GlobalSlots (schurEndpointDegree l)) =
      ∑f : SchurEndpointFactor l,schurEndpointDegree l f := by
    change Fintype.card (Σf : SchurEndpointFactor l,Fin (schurEndpointDegree l f)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hs : (∑f : SchurEndpointFactor l,schurEndpointDegree l f) =
      4*(∑b,l b)+4*j := by
    change (∑f : SchurCyclicGramFactor l ⊕ SchurCyclicRoot j,
      Sum.elim (fun _ => 1) (fun _ => 2) f) = _
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,hG,hR,Nat.cast_id]
    omega
  have hc : Fintype.card (GlobalSlots (schurEndpointDegree l))/2 =
      2*((∑b,l b)+j) := by
    rw [hcard,hs]
    omega
  rw [hc] at hmono
  simp_rw [←everySchurEndpointGroupCrosses_iff] at hmono
  rw [hmono,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem centeredPath_root_sum {l : Fin j → ℕ}
    (v : Fin m → Fin d → ℝ) (e : TraceEndpoints j d)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
    (∏b,gramTraceMonomial v (VerticalRootPairGramWick.pathLabels (A b) (D b)) *
      (∑x : Fin 2 → Fin d,VerticalTraceFreeDiagonalWick.rootWeight ![(e b).1,(e b).2] x *
        schurEndpointHermiteCenteredPair v (schurPathRootSamples (A b)) x)) =
    ∑c : SchurCyclicRoot j → Fin d,
      VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c *
        schurCenteredEndpointMonomial A D c v := by
  rw [Finset.prod_mul_distrib,Fintype.prod_sum,Finset.mul_sum]
  have he := (Equiv.curry (Fin j) (Fin 2) (Fin d)).sum_comp
    (fun c : Fin j → Fin 2 → Fin d =>
      (∏b,gramTraceMonomial v (VerticalRootPairGramWick.pathLabels (A b) (D b))) *
        ∏b,VerticalTraceFreeDiagonalWick.rootWeight ![(e b).1,(e b).2] (c b) *
          schurEndpointHermiteCenteredPair v (schurPathRootSamples (A b)) (c b))
  rw [←he]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Equiv.curry_apply,Function.curry,schurCenteredEndpointMonomial,
    VerticalTraceFreeDiagonalWick.rootWeight,SchurCyclicRoot,Fintype.prod_prod_type,
    schurCyclicRootOutput,Finset.prod_mul_distrib]
  have hcu : Function.curry c = (fun b u => c (b,u)) := rfl
  rw [hcu]
  ring

private theorem endpoint_ite_same {p q : Prop} (dp : Decidable p) (dq : Decidable q)
    (hpq : p ↔ q) {a b : ℝ} (hab : a = b) :
    @ite ℝ p dp a 0 = @ite ℝ q dq b 0 := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue hq => exact hab
    | isFalse hq => exact False.elim (hq (hpq.mp hp))
  | isFalse hp =>
    cases dq with
    | isTrue hq => exact False.elim (hp (hpq.mpr hq))
    | isFalse hq => rfl

/-- All output projectors and cyclic gluing remain on the same original
sample. No block expectation or random Gram tail has been factored. -/
theorem schurEndpointCenteredPowerBlockProduct_trace_eq_paths (hd : d ≠ 0)
    (l : Fin j → ℕ) (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => schurEndpointCenteredPowerBlock v (l b))).prod.trace =
      ∑e : TraceEndpoints j d,∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
        if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
          ∑c : SchurCyclicRoot j → Fin d,
            VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c *
              schurCenteredEndpointMonomial A D c v
        else 0 := by
  rw [matrixProduct_trace_eq_cyclic_entries _ hj]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : CyclicTraceEndpoints e
  · simp only [he,ite_true,true_and]
    simp_rw [schurEndpointCenteredPowerBlock_entry hd]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro D _
    refine @endpoint_ite_same _ _ _ _ Iff.rfl _ _ ?_
    exact centeredPath_root_sum v e A D
  · simp only [he,ite_false,false_and,Finset.sum_const_zero]

noncomputable def schurRandomCenteredCyclicWickMass (l : Fin j → ℕ) (d m : ℕ) : ℝ :=
  ∑e : TraceEndpoints j d,∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
    if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
      ∑c : SchurCyclicRoot j → Fin d,
        VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c *
          (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) *
            (d : ℝ)⁻¹^(2*((∑b,l b)+j))
    else 0

private theorem centered_summand_poly {l : Fin j → ℕ}
    (e : TraceEndpoints j d) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
        ∑c : SchurCyclicRoot j → Fin d,
          VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c *
            schurCenteredEndpointMonomial A D c v else 0) := by
  by_cases h : CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D
  · simp only [ite_eq_left h]
    exact IsPolyFn.sum Finset.univ (fun c _ => (centeredMonomial_isPolyFn A D c).smul _)
  · simp only [ite_eq_right h]
    exact IsPolyFn.const 0

/-- Exact original cyclic family: EVERY two-factor endpoint group has an
actual escaping mate; arbitrary partial internal contractions are kept. -/
theorem integral_schurEndpointCenteredPowerBlockProduct_trace_eq_surviving
    (hd : d ≠ 0) (l : Fin j → ℕ) (hj : 0 < j) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => schurEndpointCenteredPowerBlock v (l b))).prod.trace
        ∂gaussianSample d m) = schurRandomCenteredCyclicWickMass l d m := by
  simp_rw [schurEndpointCenteredPowerBlockProduct_trace_eq_paths hd l hj]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro A _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro D _
        by_cases h : CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D
        · simp only [ite_eq_left h]
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul,integral_schurCenteredEndpointMonomial,mul_assoc]
          · intro c _
            exact (centeredMonomial_isPolyFn A D c).integrable.const_mul _
        · simp only [ite_eq_right h,integral_zero]
      · intro D _
        exact (centered_summand_poly e A D).integrable
    · intro A _
      exact (IsPolyFn.sum Finset.univ (fun D _ => centered_summand_poly e A D)).integrable
  · intro e _
    exact (IsPolyFn.sum Finset.univ (fun A _ =>
      IsPolyFn.sum Finset.univ (fun D _ => centered_summand_poly e A D))).integrable

/-- Complete signed coefficient expansion of the genuine random-centered
polynomial kernel, with all block lengths inside the same trace. -/
theorem schurRandomCenteredPolynomialProduct_trace_eq_sum_powers
    (v : Fin m → Fin d → ℝ) (p : Fin j → ℝ[X]) :
    (List.ofFn (fun b => schurRandomCenteredKernel v (p b))).prod.trace =
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val) *
        (List.ofFn (fun b => schurEndpointCenteredPowerBlock v (L b).val)).prod.trace := by
  have hw := congrArg List.ofFn (funext (fun b =>
    schurRandomCenteredKernel_eq_sum_powerBlocks v (p b)))
  rw [hw,matrixProduct_sum,Matrix.trace_sum]
  simp_rw [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]


private theorem centeredPowerProduct_poly (hd : d ≠ 0) (l : Fin j → ℕ)
    (hj : 0 < j) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => schurEndpointCenteredPowerBlock v (l b))).prod.trace) := by
  simp_rw [schurEndpointCenteredPowerBlockProduct_trace_eq_paths hd l hj]
  exact IsPolyFn.sum Finset.univ (fun e _ =>
    IsPolyFn.sum Finset.univ (fun A _ =>
      IsPolyFn.sum Finset.univ (fun D _ => centered_summand_poly e A D)))

/-- The full polynomial coefficient family is summed with its signs,
before any absolute value, on the same genuine surviving global pairing. -/
theorem integral_schurRandomCenteredPolynomialProduct_trace_eq_surviving
    (hd : d ≠ 0) (p : Fin j → ℝ[X]) (hj : 0 < j) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => schurRandomCenteredKernel v (p b))).prod.trace
        ∂gaussianSample d m) =
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val) *
        schurRandomCenteredCyclicWickMass (fun b => (L b).val) d m := by
  simp_rw [schurRandomCenteredPolynomialProduct_trace_eq_sum_powers]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,
      integral_schurEndpointCenteredPowerBlockProduct_trace_eq_surviving hd _ hj]
  · intro L _
    exact (centeredPowerProduct_poly hd (fun b => (L b).val) hj).integrable.const_mul _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `centered_norm_moment` -/

section

/-! Literal polynomial and symmetry facts for the randomly centered Schur
kernel. The trace-to-norm transfer retains the actual matrix and its
random scalar; it does not replace the center by a deterministic MP value. -/
open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof
variable {d m : ℕ}

private theorem randomCentered_poly_sub
    {f g : (Fin m→ Fin d→ℝ)→ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v=>f v-g v) :=by
  simpa only [sub_eq_add_neg,neg_mul,one_mul] using hf.add (hg.smul (-1))

theorem traceFreeDiagonalCoordinate_isPolyFn (i : Fin m) (a : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>traceFreeDiagonalCoordinate v i a) :=by
  unfold traceFreeDiagonalCoordinate dotProduct
  simp only [div_eq_mul_inv]
  exact randomCentered_poly_sub ((IsPolyFn.coord i a).pow 2)
    ((IsPolyFn.sum Finset.univ (fun c _=>(IsPolyFn.coord i c).mul
      (IsPolyFn.coord i c))).mul (IsPolyFn.const _))

theorem traceFreeDiagonalSchurPolynomialKernel_isPolyFn (p : ℝ[X]) (a b : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>traceFreeDiagonalSchurPolynomialKernel v p a b) :=by
  simp only [traceFreeDiagonalSchurPolynomialKernel,Matrix.mul_apply,
    Matrix.transpose_apply,traceFreeDiagonalCoordinates]
  exact IsPolyFn.sum Finset.univ (fun r _=>(IsPolyFn.sum Finset.univ
    (fun s _=>(traceFreeDiagonalCoordinate_isPolyFn s a).mul
      (offdiagGram_polynomial_isPolyFn p s r))).mul
        (traceFreeDiagonalCoordinate_isPolyFn r b))

theorem schurRandomTraceCenter_isPolyFn (p : ℝ[X]) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>schurRandomTraceCenter v p) :=by
  unfold schurRandomTraceCenter Matrix.trace Matrix.diag
  exact (IsPolyFn.sum Finset.univ
    (fun i _=>offdiagGram_polynomial_isPolyFn p i i)).smul _

theorem schurRandomCenteredKernel_isPolyFn (p : ℝ[X]) (a b : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>schurRandomCenteredKernel v p a b) :=by
  simp only [schurRandomCenteredKernel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact randomCentered_poly_sub (traceFreeDiagonalSchurPolynomialKernel_isPolyFn p a b)
    ((schurRandomTraceCenter_isPolyFn p).mul (IsPolyFn.const _))

theorem schurRandomCenteredKernel_isSymm (p : ℝ[X]) (v : Fin m→ Fin d→ℝ) :
    (schurRandomCenteredKernel v p).IsSymm :=by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [schurRandomCenteredKernel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [(traceFreeDiagonalSchurPolynomialKernel_isSymm v p).apply,
    (diagonalCoordinateProjector_isSymm d).apply]

/-- The actual even trace moment bounds the genuine operator norm moment. -/
theorem integral_schurRandomCenteredKernel_norm_even_le_trace
    (p : ℝ[X]) {q : ℕ} (hq : 0 < q) :
    (∫v : Fin m→ Fin d→ℝ,‖schurRandomCenteredKernel v p‖^(2*q)
      ∂gaussianSample d m) ≤
    (∫v : Fin m→ Fin d→ℝ,((schurRandomCenteredKernel v p)^(2*q)).trace
      ∂gaussianSample d m) :=by
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg _) _))
    (IsPolyFn.trace_pow (schurRandomCenteredKernel_isPolyFn p) (2*q)).integrable
    (Filter.Eventually.of_forall (fun v=>norm_even_le_symmetric_trace
      (schurRandomCenteredKernel_isSymm p v) hq))

end EllipsoidFitting.Graph.CompressedLiftGram

end
