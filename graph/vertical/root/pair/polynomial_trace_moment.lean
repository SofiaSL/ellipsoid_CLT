import graph.multi.walk.source_model
import graph.vertical.root.pair.gram.generated_kernels
import graph.multi.walk.clean.ends
import graph.vertical.root.pair.moving_slot_chart

/-!
# Polynomial trace moment

This module collects the following parts, each in its own section:

- `multi_walk_chart`: All three actual root-pair source sectors in the global source chart. All six original marked factors and original source degrees are retained.
- `multi_walk_clean_chart`: Literal original four-factor clean cells of all three root-pair sectors agree exactly with the common full-source model. The actual original mate and all original Hermite colors remain unchanged.
- `polynomial_trace_moment`: Whole signed polynomial-response moments at the genuine source
-/

/-! ## `multi_walk_chart` -/

section

/-! All three actual root-pair source sectors in the global source chart.
All six original marked factors and original source degrees are retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.MultiWalkChart
open InitialWrapHermite
variable {I : Type}

abbrev SourceFactor (τ : I → FramedShape) := Σ b : I, VerticalRootPairWick.Factor (τ b)

def sourceDegree (τ : I → FramedShape) (s : I → Fin 3) : SourceFactor τ → ℕ :=
  fun f => VerticalRootPairWick.degree (τ f.1) (s f.1) f.2

def sourceAttachment (τ : I → FramedShape) :
    SourceFactor τ → MultiWalkSource.Attachment (SourceRows τ) I
  | ⟨b,.inl f⟩ => .inl ⟨b,f.1⟩
  | ⟨b,.inr u⟩ => .inr (b,if u.val<2 then 0 else 1)

def factorEquiv (τ : I → FramedShape) (l : I → ℕ) :
    MultiWalkSource.Factor (SourceFactor τ) I l ≃ ProductFactor τ l where
  toFun
    | .inl ⟨b,f⟩ => ⟨b,.inl f⟩
    | .inr ⟨b,f⟩ => ⟨b,.inr f⟩
  invFun
    | ⟨b,.inl f⟩ => .inl ⟨b,f⟩
    | ⟨b,.inr f⟩ => .inr ⟨b,f⟩
  left_inv f := by cases f <;> rfl
  right_inv f := by rcases f with ⟨b,f⟩;cases f <;> rfl

theorem factorEquiv_degree (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (f : MultiWalkSource.Factor (SourceFactor τ) I l) :
    productDegree τ s l (factorEquiv τ l f)=MultiWalkSource.degree (sourceDegree τ s) l f := by
  cases f <;> rfl

theorem factorEquiv_row (τ : I → FramedShape) (l : I → ℕ)
    (f : MultiWalkSource.Factor (SourceFactor τ) I l) :
    factorRow τ l (factorEquiv τ l f)=MultiWalkSource.factorRow (sourceAttachment τ) l f := by
  cases f with
  | inl f =>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f => rfl
    | inr u =>
      by_cases h : u.val<2 <;>
        simp [factorEquiv,factorRow,MultiWalkSource.factorRow,sourceAttachment,
          MultiWalkSource.attachRow,h]
  | inr f => rfl

noncomputable def slotEquiv (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ) :
    GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l) ≃
      GlobalSlots (productDegree τ s l) :=
  OriginalColorChart.slotEquiv _ _ (factorEquiv τ l) (factorEquiv_degree τ s l)

theorem slotEquiv_factor (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l)) :
    (slotEquiv τ s l z).1=factorEquiv τ l z.1 := rfl

noncomputable def rawPairingEquiv (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ) :
    MultiWalkSource.RawPairing (sourceDegree τ s) l ≃ RawPairing τ s l :=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv τ l) (factorEquiv_degree τ s l)

theorem rawPairingEquiv_mate (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l)
    (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l)) :
    (rawPairingEquiv τ s l P).val (slotEquiv τ s l z)=slotEquiv τ s l (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv τ l) (factorEquiv_degree τ s l) P z

theorem rowSetoid_eq (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) :
    MultiWalkSource.rowSetoid (sourceDegree τ s) (sourceAttachment τ) l P=
      generatedRowSetoid τ s l (rawPairingEquiv τ s l P) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z =>
      have hh:=generatedRowSetoid_mate τ s l (rawPairingEquiv τ s l P) (slotEquiv τ s l z)
      rw [rawPairingEquiv_mate,slotEquiv_factor,slotEquiv_factor,
        factorEquiv_row,factorEquiv_row] at hh
      exact hh
  · apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z =>
      obtain ⟨w,rfl⟩:=(slotEquiv τ s l).surjective z
      rw [rawPairingEquiv_mate,slotEquiv_factor,slotEquiv_factor,
        factorEquiv_row,factorEquiv_row]
      exact MultiWalkSource.rowSetoid_mate _ _ _ P w

end EllipsoidFitting.Graph.VerticalRootPairGramWick.MultiWalkChart

end

/-! ## `multi_walk_clean_chart` -/

section

/-! Literal original four-factor clean cells of all three root-pair
sectors agree exactly with the common full-source model. The actual
original mate and all original Hermite colors remain unchanged. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.MultiWalkChart
open InitialWrapHermite
variable {I : Type}

def originalGramSlot (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (e : MultiWalkSource.Edge l) (u t : Fin 2) : GlobalSlots (productDegree τ s l) :=
  ⟨⟨e.1,.inr (e.2,⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩)⟩,
    ⟨0,by change 0<1;omega⟩⟩

def OriginalCleanPartner (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : RawPairing τ s l) (a b : MultiWalkSource.Edge l) : Prop :=
  a≠b ∧ ∃ π η : Equiv.Perm (Fin 2),∀ u t : Fin 2,
    P.val (originalGramSlot τ s l a u t)=originalGramSlot τ s l b (π u) (η t)

abbrev OriginalCleanEdge (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : RawPairing τ s l) :=
  {a : MultiWalkSource.Edge l // ∃ b,OriginalCleanPartner τ s l P a b}

theorem slotEquiv_gramSlot (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (e : MultiWalkSource.Edge l) (u t : Fin 2) :
    slotEquiv τ s l (MultiWalkSource.gramSlot (sourceDegree τ s) l e u t)=
      originalGramSlot τ s l e u t := rfl

theorem cleanPartner_iff (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) (a b : MultiWalkSource.Edge l) :
    MultiWalkSource.CleanPartner (sourceDegree τ s) l P a b ↔
      OriginalCleanPartner τ s l (rawPairingEquiv τ s l P) a b := by
  constructor
  · rintro ⟨hne,π,η,h⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    have hh:=rawPairingEquiv_mate τ s l P (MultiWalkSource.gramSlot (sourceDegree τ s) l a u t)
    rw [slotEquiv_gramSlot,h u t,slotEquiv_gramSlot] at hh
    exact hh
  · rintro ⟨hne,π,η,h⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    have hh:=rawPairingEquiv_mate τ s l P (MultiWalkSource.gramSlot (sourceDegree τ s) l a u t)
    rw [slotEquiv_gramSlot] at hh
    exact (slotEquiv τ s l).injective
      (hh.symm.trans ((h u t).trans (slotEquiv_gramSlot τ s l b (π u) (η t)).symm))

noncomputable def cleanEdgeEquiv (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) :
    MultiWalkSource.CleanEdge (sourceDegree τ s) l P ≃
      OriginalCleanEdge τ s l (rawPairingEquiv τ s l P) :=
  Equiv.subtypeEquivRight (fun a => exists_congr (fun b => cleanPartner_iff τ s l P a b))

theorem cleanEdgeEquiv_val (τ : I → FramedShape) (s : I → Fin 3) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l)
    (a : MultiWalkSource.CleanEdge (sourceDegree τ s) l P) :
    (cleanEdgeEquiv τ s l P a).val=a.val := rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.MultiWalkChart

end

/-! ## `polynomial_trace_moment` -/

section

/-! # Whole signed polynomial-response moments at the genuine source

The polynomial coefficients remain inside the original finite Wick sum.
No absolute coefficient sum, transferred operator bound, or independent
response estimate is inserted into this equality.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof

 theorem rootPair_polynomial_response_eq_sum_powers {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (WrapTelescope.offdiagLiftConstraint v) p (VerticalRepeatedRowSplit.rootPairRemainder τ v)=
      ∑ n : Fin (p.natDegree+1), p.coeff n.val • rootPairPowerResponse τ v n.val := by
  have hp (n : ℕ) : rootPairPowerResponse τ v n=
      ((WrapTelescope.offdiagLiftConstraint v)^n) (VerticalRepeatedRowSplit.rootPairRemainder τ v) := by
    rw [rootPairPowerResponse_eq_aeval]
    simp only [map_pow,aeval_X]
  simp_rw [hp]
  calc
    _=∑ n∈Finset.range (p.natDegree+1), p.coeff n •
        ((WrapTelescope.offdiagLiftConstraint v)^n) (VerticalRepeatedRowSplit.rootPairRemainder τ v) := by
      simp only [Polynomial.aeval_eq_sum_range,LinearMap.sum_apply,LinearMap.smul_apply]
    _=_ := (Fin.sum_univ_eq_sum_range (fun n : ℕ => p.coeff n •
      ((WrapTelescope.offdiagLiftConstraint v)^n) (VerticalRepeatedRowSplit.rootPairRemainder τ v))
        (p.natDegree+1)).symm

 theorem rootPair_polynomial_responses_trace_eq_sum {K d m : ℕ}
    (τ : Fin K → FramedShape) (p : Fin K → ℝ[X]) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
      (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace=
      ∑ L : (∀ b, Fin ((p b).natDegree+1)),
        (∏ b, (p b).coeff (L b).val)*
          (List.ofFn (fun b => rootPairPowerResponse (τ b) v (L b).val)).prod.trace := by
  have hw : List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
      (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))=
      List.ofFn (fun b => ∑ n : Fin ((p b).natDegree+1),
        (p b).coeff n.val • rootPairPowerResponse (τ b) v n.val) :=
    congrArg List.ofFn (funext (fun b => rootPair_polynomial_response_eq_sum_powers (τ b) v (p b)))
  rw [hw,matrixProduct_sum,Matrix.trace_sum]
  simp_rw [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]

 theorem rootPairPowerResponse_trace_isPolyFn {K d m : ℕ}
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (hK : 0< K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b))).prod.trace) := by
  have h : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑ k : Fin K → Fin 3, ∑ x : MixedTraceLabels τ l nextIndex d m,
        mixedTraceSectorProduct k x v) :=
    IsPolyFn.sum Finset.univ (fun k _ =>
      IsPolyFn.sum Finset.univ (fun x _ => mixedTraceSectorProduct_isPolyFn k x))
  convert h using 1
  funext v
  exact rootPairPowerResponse_trace_eq_sector_sum τ l hK v

/-- The literal full signed mixed-source Wick formula for arbitrary
polynomial responses, including all constant terms. -/
 theorem integral_rootPair_polynomial_responses_trace_eq_generated_classes {K d m : ℕ}
    (τ : Fin K → FramedShape) (p : Fin K → ℝ[X]) (hK : 0< K)
    (hrows : ∀ b (q : Fin (τ b).squares), ∑ c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑ L : (∀ b, Fin ((p b).natDegree+1)),
        (∏ b, (p b).coeff (L b).val)*
          (∑ k : Fin K → Fin 3,
            (∑ P : RawPairing τ k (fun b => (L b).val),
              (Nat.card (GeneratedClassLabels τ k (fun b => (L b).val) nextIndex P d m) : ℝ)) *
                (d : ℝ)⁻¹^(2*(∑ b, ((τ b).squares+2+(L b).val)))) := by
  simp_rw [rootPair_polynomial_responses_trace_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro L _
    rw [integral_rootPairPowerResponse_trace_eq_generated_classes τ (fun b => (L b).val) hK hrows]
  · intro L _
    exact ((rootPairPowerResponse_trace_isPolyFn τ (fun b => (L b).val) hK).smul
      (∏ b, (p b).coeff (L b).val)).integrable

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
