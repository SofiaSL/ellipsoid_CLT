import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.mp.series_coefficient_support
import graph.mp.even_cyclic_detector_sum_bound
import graph.offdiag.gram.random_trace_covariance
import graph.offdiag.schur.singleton.forest_signed_sum

/-!
# Trace one held root kernel

This module collects the following parts, each in its own section:

- `trace_cross_anchor_pointing`
- `trace_closed_cyclic_source`
- `trace_covariance_numeric_source`
- `trace_flat_two_path_chart`
- `trace_one_held_root_kernel`
-/

/-! ## `trace_cross_anchor_pointing` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k ell n r d m : ℕ}

private theorem slot_zero (z : GramWickSlot k) : (⟨z.1,0⟩ : GramWickSlot k) = z := by
  rcases z with ⟨f,v⟩
  have hv : v=0 := Subsingleton.elim _ _
  subst v
  rfl

private theorem exists_rightMate (P : Raw k ell) (z : LeftCrossAnchor P) :
    ∃w : GramWickSlot ell, P.val (.inl z.val) = .inr w := by
  cases h : P.val (.inl z.val) with
  | inr w => exact ⟨w,rfl⟩
  | inl w =>
    have hz := (mem_leftCrossingSlots P z.val).mp z.property
    rw [h] at hz
    exact False.elim ((by decide : (0 : Fin 2)  ≠  1) hz)

noncomputable def rightMate (P : Raw k ell) (z : LeftCrossAnchor P) : GramWickSlot ell :=
  Classical.choose (exists_rightMate P z)

theorem rightMate_spec (P : Raw k ell) (z : LeftCrossAnchor P) :
    P.val (.inl z.val) = .inr (rightMate P z) := Classical.choose_spec (exists_rightMate P z)

abbrev CrossMateData (P : Raw k ell) :=
  {t : (Fin k × Fin 4) × (Fin ell × Fin 4) //
    P.val (.inl ⟨t.1,0⟩) = .inr ⟨t.2,0⟩}

noncomputable def leftCrossAnchorMateEquiv (P : Raw k ell) : LeftCrossAnchor P ≃ CrossMateData P where
  toFun z := ⟨(z.val.1,(rightMate P z).1),by
    simpa only [slot_zero] using rightMate_spec P z⟩
  invFun t := ⟨⟨t.val.1,0⟩,by
    apply (mem_leftCrossingSlots P _).mpr
    rw [t.property]
    rfl⟩
  left_inv z := by apply Subtype.ext; exact slot_zero z.val
  right_inv t := by
    let z : LeftCrossAnchor P := ⟨⟨t.val.1,0⟩,by
      apply (mem_leftCrossingSlots P _).mpr
      rw [t.property]
      rfl⟩
    apply Subtype.ext
    change (z.val.1,(rightMate P z).1)=t.val
    apply Prod.ext
    · rfl
    · have h := (rightMate_spec P z).symm.trans t.property
      exact congrArg (fun w : GramWickSlot ell => w.1) (Sum.inr.inj h)

noncomputable local instance crossPointingNumericWordFintype (k ell d m : ℕ) :
    Fintype (NumericWord k ell d m) := Fintype.ofFinite _

abbrev CrossTaggedWord (k ell d m : ℕ) := ΣW : NumericWord k ell d m, LeftCrossAnchor W.1

abbrev AddressCrossFamily (k ell d m : ℕ) :=
  Σab : Fin k × Fin ell, Σuv : Fin 4 × Fin 4,
    {W : NumericWord k ell d m // W.1.val (.inl ⟨(ab.1,uv.1),0⟩) = .inr ⟨(ab.2,uv.2),0⟩}

abbrev RootedCrossFamily (n r d m : ℕ) :=
  Σuv : Fin 4 × Fin 4, {W : NumericWord (n+1) (r+1) d m //
    W.1.val (.inl ⟨(0,uv.1),0⟩) = .inr ⟨(0,uv.2),0⟩}

noncomputable local instance crossPointingRootedFintype (n r d m : ℕ) :
    Fintype (RootedCrossFamily n r d m) := Fintype.ofFinite _

private def crossMateWordSwap :
    (ΣW : NumericWord k ell d m, CrossMateData W.1) ≃ AddressCrossFamily k ell d m where
  toFun T := ⟨(T.2.val.1.1,T.2.val.2.1),(T.2.val.1.2,T.2.val.2.2),T.1,T.2.property⟩
  invFun T := ⟨T.2.2.val,⟨((T.1.1,T.2.1.1),(T.1.2,T.2.1.2)),T.2.2.property⟩⟩
  left_inv T := by rcases T with ⟨W,⟨⟨⟨a,u⟩,⟨b,v⟩⟩,h⟩⟩; rfl
  right_inv T := by rcases T with ⟨⟨a,b⟩,⟨⟨u,v⟩,⟨W,h⟩⟩⟩; rfl

theorem rawReindex_pointed_mate_iff (P : Raw (n+1) (r+1))
    (a : Fin (n+1)) (b : Fin (r+1)) (u v : Fin 4) :
    P.val (.inl ⟨(a,u),0⟩) = .inr ⟨(b,v),0⟩  ↔ 
      (rawReindex P (finCycle a) (finCycle b)).val (.inl ⟨(0,u),0⟩) = .inr ⟨(0,v),0⟩ := by
  constructor
  · exact rawReindex_pointed_mate P a b u v
  · intro h
    have hh := congrArg (slotRotation (finCycle a) (finCycle b)) h
    rw [rawReindex_mate] at hh
    change P.val (.inl ⟨(finCycle a 0,u),0⟩) = .inr ⟨(finCycle b 0,v),0⟩ at hh
    simpa only [finCycle_apply, zero_add] using hh

noncomputable def pointedNumericWordRotationEquiv
    (a : Fin (n+1)) (b : Fin (r+1)) (u v : Fin 4) :
    {W : NumericWord (n+1) (r+1) d m //
      W.1.val (.inl ⟨(a,u),0⟩) = .inr ⟨(b,v),0⟩} ≃
    {W : NumericWord (n+1) (r+1) d m //
      W.1.val (.inl ⟨(0,u),0⟩) = .inr ⟨(0,v),0⟩} :=
  (numericWordRotationEquiv (finCycle a) (finCycle b) (finCycle_nextIndex a) (finCycle_nextIndex b)).subtypeEquiv
    (fun W => rawReindex_pointed_mate_iff W.1 a b u v)

/-- EVERY actual slot tag has a literal inverse. Cyclic stabilizers of
an untagged word do not affect this address-plus-rooted-family bijection. -/
noncomputable def crossTaggedRootEquiv :
    CrossTaggedWord (n+1) (r+1) d m ≃
      (Fin (n+1) × Fin (r+1)) × RootedCrossFamily n r d m :=
  (Equiv.sigmaCongr (Equiv.refl _) (fun W => leftCrossAnchorMateEquiv W.1)).trans
    (crossMateWordSwap.trans
      ((Equiv.sigmaCongrRight (fun ab : Fin (n+1) × Fin (r+1) =>
        Equiv.sigmaCongrRight (fun uv : Fin 4 × Fin 4 =>
          pointedNumericWordRotationEquiv ab.1 ab.2 uv.1 uv.2))).trans
            (Equiv.sigmaEquivProd (Fin (n+1) × Fin (r+1)) (RootedCrossFamily n r d m))))


theorem crossTaggedRootEquiv_count (T : CrossTaggedWord (n+1) (r+1) d m) :
    leftCrossingCount ((crossTaggedRootEquiv T).2.2.val.1) = leftCrossingCount T.1.1 := by
  change leftCrossingCount (rawReindex T.1.1
    (finCycle T.2.val.1.1) (finCycle (rightMate T.1.1 T.2).1.1)) = _
  exact leftCrossingCount_reindex _ _ _

/-- Exact all-crossing tagging for ANY signed function on the actual
numerical words. The reciprocal multiplicity is retained literally. -/
theorem sum_survivor_eq_all_cross_tags (f : NumericWord k ell d m  →  ℝ) :
    (∑W : NumericWord k ell d m, if 0 < leftCrossingCount W.1 then f W else 0) =
      ∑T : CrossTaggedWord k ell d m, f T.1 / (leftCrossingCount T.1.1 : ℝ) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro W _
  change (if 0 < leftCrossingCount W.1 then f W else 0)=
    ∑_z : LeftCrossAnchor W.1,f W/(leftCrossingCount W.1 : ℝ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←Nat.card_eq_fintype_card,
    ←leftCrossingCount_eq_card_anchor]
  by_cases h : 0 < leftCrossingCount W.1
  · rw [ite_eq_left h]
    have hA : (leftCrossingCount W.1 : ℝ)  ≠  0 := by exact_mod_cast h.ne'
    field_simp [hA]
  · have hA : leftCrossingCount W.1 = 0 := by omega
    simp only [hA, lt_self_iff_false, ite_false, Nat.cast_zero, zero_mul]

/-- Completely general signed reindex: the original kernel is explicitly
pulled back through the inverse. No rotation-invariance oracle is needed. -/
theorem sum_survivor_eq_rooted_pullback (f : NumericWord (n+1) (r+1) d m  →  ℝ) :
    (∑W : NumericWord (n+1) (r+1) d m, if 0 < leftCrossingCount W.1 then f W else 0) =
      ∑D : (Fin (n+1) × Fin (r+1)) × RootedCrossFamily n r d m,
        f ((crossTaggedRootEquiv.symm D).1) /
          (leftCrossingCount D.2.2.val.1 : ℝ) := by
  rw [sum_survivor_eq_all_cross_tags]
  have he := crossTaggedRootEquiv.sum_comp (fun D =>
    f ((crossTaggedRootEquiv.symm D).1) / (leftCrossingCount D.2.2.val.1 : ℝ))
  calc
    _ = ∑T : CrossTaggedWord (n+1) (r+1) d m,
        f ((crossTaggedRootEquiv.symm (crossTaggedRootEquiv T)).1) /
          (leftCrossingCount (crossTaggedRootEquiv T).2.2.val.1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Equiv.symm_apply_apply, crossTaggedRootEquiv_count]
    _ = _ := he

/-- For the actual fixed-length Wick mass its scalar normalizer is
rotation-invariant. The exact 1/A stays INSIDE the rooted family sum. -/
theorem sum_survivor_const_eq_double_pointed (c : ℝ) :
    (∑W : NumericWord (n+1) (r+1) d m, if Wick.isolatedCopies copy W.1 = ∅ then c else 0) =
      (((n+1)*(r+1) : ℕ) : ℝ) *
        (∑R : RootedCrossFamily n r d m, c / (leftCrossingCount R.2.val.1 : ℝ)) := by
  have hg (W : NumericWord (n+1) (r+1) d m) :
      (if Wick.isolatedCopies copy W.1 = ∅ then c else 0) =
        if 0 < leftCrossingCount W.1 then c else 0 := by
    by_cases hA : 0 < leftCrossingCount W.1
    · have hi := (leftCrossingCount_pos_iff_no_isolated W.1).mp hA
      simp only [ite_eq_left hA,ite_eq_left hi]
    · have hi : Wick.isolatedCopies copy W.1 ≠ ∅ := by
        intro hi
        exact hA ((leftCrossingCount_pos_iff_no_isolated W.1).mpr hi)
      simp only [ite_eq_right hA,ite_eq_right hi]
  simp_rw [hg]
  rw [sum_survivor_eq_rooted_pullback (fun _ => c), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]

/-- Both polynomial coefficient signs remain original. Double pointing
produces ORDINARY derivative coefficients at path lengths n and r. -/
theorem double_pointed_polynomial_coefficients (p s : ℝ[X]) (n r : ℕ) :
    (((n+1)*(r+1) : ℕ) : ℝ) * (p.coeff (n+1) * s.coeff (r+1)) =
      p.derivative.coeff n * s.derivative.coeff r := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  push_cast
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

namespace EllipsoidFitting.Graph.MPInverse

/-- The exact functional ledger for one protected edge. This is the
ORDINARY functional of p', equivalently the cyclic-root functional of
ORIGINAL p with the extra X. It is NOT the root functional of p'. -/
theorem mpSeriesCoefficientFunctional_derivative_eq_root_X (p : ℝ[X]) (S : PowerSeries ℝ) :
    mpSeriesCoefficientFunctional p.derivative S = mpSeriesRootFunctional p (PowerSeries.X*S) := by
  by_cases hd : p.natDegree = 0
  · have hp1 : p.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [mpSeriesCoefficientFunctional, mpSeriesRootFunctional,
      Polynomial.natDegree_derivative, hd, Nat.zero_sub, zero_add,
      Finset.sum_range_one, Polynomial.coeff_derivative, hp1,
      Nat.cast_zero, zero_mul]
  · have hdegree : p.derivative.natDegree+1 = p.natDegree := by
      rw [Polynomial.natDegree_derivative]
      omega
    unfold mpSeriesCoefficientFunctional mpSeriesRootFunctional
    rw [hdegree, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_derivative]
    have hc : PowerSeries.coeff (i+1) (PowerSeries.X*S) = PowerSeries.coeff i S := by
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul S 1 i
    rw [hc]
    push_cast
    ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `trace_closed_cyclic_source` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
open OrdinaryCenteredTrace
variable {n r k ell d m : ℕ}

/-- Positive lengths fold the repeated endpoint once. The constant trace
is handled by its separately proved zero centered contribution. -/
noncomputable def closedCyclicLabelEquiv (n d m : ℕ) :
    ClosedLabels (n+1) d m ≃ GramWickLabeling (n+1) d m where
  toFun x := {
    sample:=fun a=>x.val.1 a.castSucc
    coordinate:=fun c=>if c.2.val=0 then (x.val.2 c.1).1 else (x.val.2 c.1).2
    coordinate_distinct:=by intro a;simpa using x.property.2 a }
  invFun L := ⟨(Fin.lastCases (L.sample 0) (fun a=>L.sample a),
    fun a=>(L.coordinate (a,0),L.coordinate (a,1))),by
      constructor
      · change Fin.lastCases (motive := fun _ : Fin (n+2) => Fin m) (L.sample 0) (fun a=>L.sample a) (0 : Fin (n+2))=
          Fin.lastCases (motive := fun _ : Fin (n+2) => Fin m) (L.sample 0) (fun a=>L.sample a) (Fin.last (n+1))
        rw [show (0 : Fin (n+2))=(0 : Fin (n+1)).castSucc by rfl,
          Fin.lastCases_castSucc,Fin.lastCases_last]
      · exact L.coordinate_distinct⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · funext a
      refine Fin.lastCases ?_ (fun a=>?_) a
      · simp only [Fin.lastCases_last]
        exact x.property.1
      · simp only [Fin.lastCases_castSucc]
    · funext a
      apply Prod.ext <;> rfl
  right_inv L := by
    apply GramWickLabeling.ext
    · funext a
      change Fin.lastCases (motive := fun _ : Fin (n+2) => Fin m)
        (L.sample 0) (fun j => L.sample j) a.castSucc=L.sample a
      exact Fin.lastCases_castSucc a
    · funext c
      rcases c with ⟨a,u⟩
      fin_cases u <;> rfl

theorem closedCyclicLabelEquiv_sample_next (x : ClosedLabels (n+1) d m)
    (a : Fin (n+1)) :
    (closedCyclicLabelEquiv n d m x).sample (nextIndex a)=x.val.1 a.succ := by
  refine Fin.lastCases ?_ (fun a=>?_) a
  · change x.val.1 (nextIndex (Fin.last n)).castSucc=x.val.1 (Fin.last n).succ
    rw [nextIndex_last]
    exact x.property.1
  · rw [nextIndex_castSucc]
    rfl

theorem closedCyclicLabelEquiv_numeric (x : ClosedLabels (n+1) d m)
    (f : GramTraceFactor (n+1)) :
    (closedCyclicLabelEquiv n d m x).numericCoordinate f=
      gramTraceCoordinate (VerticalRootPairGramWick.pathLabels x.val.1 x.val.2) f := by
  have hx : GramTraceValid (VerticalRootPairGramWick.pathLabels x.val.1 x.val.2) := by
    constructor
    · intro a
      change x.val.1 a.succ=x.val.1 (nextIndex a).castSucc
      exact (closedCyclicLabelEquiv_sample_next x a).symm
    · exact x.property.2
  exact GramWickLabeling.ofRaw_numericCoordinate
    (⟨VerticalRootPairGramWick.pathLabels x.val.1 x.val.2,hx⟩ : GramTraceLabeling (n+1) d m) f

/-- Each factor has exactly one original Gaussian slot. -/
def slotFactorEquiv (k ell : ℕ) : Slots k ell ≃ Factors k ell where
  toFun:=color
  invFun:=Sum.elim (fun f=>.inl ⟨f,0⟩) (fun f=>.inr ⟨f,0⟩)
  left_inv z:=by
    cases z with
    | inl z=>
      apply congrArg Sum.inl
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subsingleton.elim _ _)
    | inr z=>
      apply congrArg Sum.inr
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subsingleton.elim _ _)
  right_inv f:=by cases f <;> rfl

noncomputable def factorPairingEquiv (k ell : ℕ) :
    Raw k ell ≃ OrdinaryCenteredTrace.TwoTracePairing k ell :=
  Wick.slotPairingEquiv (slotFactorEquiv k ell) id

theorem factorPairingEquiv_mate (P : Raw k ell) (z : Slots k ell) :
    (factorPairingEquiv k ell P).val (slotFactorEquiv k ell z)=
      slotFactorEquiv k ell (P.val z) :=
  Wick.slotPairingEquiv_apply (slotFactorEquiv k ell) id P z

theorem slotFactorEquiv_copy (z : Slots k ell) :
    OrdinaryCenteredTrace.twoTraceCopy (slotFactorEquiv k ell z)=copy z := by
  cases z <;> rfl

theorem factorPairingEquiv_isolated (P : Raw k ell) :
    Wick.isolatedCopies OrdinaryCenteredTrace.twoTraceCopy (factorPairingEquiv k ell P)=
      Wick.isolatedCopies copy P := by
  ext b
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,Wick.CopyIsolated]
  constructor
  · intro h z hz
    have hh:=h (slotFactorEquiv k ell z) ((slotFactorEquiv_copy z).trans hz)
    rw [factorPairingEquiv_mate,slotFactorEquiv_copy] at hh
    exact hh
  · intro h f hf
    obtain ⟨z,rfl⟩:=(slotFactorEquiv k ell).surjective f
    rw [factorPairingEquiv_mate,slotFactorEquiv_copy]
    exact h z ((slotFactorEquiv_copy z).symm.trans hf)

theorem closedCyclic_numericCoordinate (x : ClosedLabels (n+1) d m)
    (y : ClosedLabels (r+1) d m) (z : Slots (n+1) (r+1)) :
    OrdinaryCenteredTrace.twoTraceCoordinate x y (slotFactorEquiv (n+1) (r+1) z)=
      numericCoordinate (closedCyclicLabelEquiv n d m x) (closedCyclicLabelEquiv r d m y) z := by
  cases z with
  | inl z=>exact (closedCyclicLabelEquiv_numeric x z.1).symm
  | inr z=>exact (closedCyclicLabelEquiv_numeric y z.1).symm

theorem closedCyclic_preserves_iff (x : ClosedLabels (n+1) d m)
    (y : ClosedLabels (r+1) d m) (P : Raw (n+1) (r+1)) :
    Wick.PreservesPartition (OrdinaryCenteredTrace.twoTraceCoordinate x y)
      (factorPairingEquiv (n+1) (r+1) P)  ↔ 
    Wick.PreservesPartition
      (numericCoordinate (closedCyclicLabelEquiv n d m x) (closedCyclicLabelEquiv r d m y)) P := by
  constructor
  · intro h z
    have hh:=h (slotFactorEquiv (n+1) (r+1) z)
    rw [factorPairingEquiv_mate,closedCyclic_numericCoordinate,closedCyclic_numericCoordinate] at hh
    exact hh
  · intro h f
    obtain ⟨z,rfl⟩:=(slotFactorEquiv (n+1) (r+1)).surjective f
    rw [factorPairingEquiv_mate,closedCyclic_numericCoordinate,closedCyclic_numericCoordinate]
    exact h z

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_covariance_numeric_source` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof OrdinaryCenteredTrace
variable {n r d m : ℕ}

theorem enumeration_sum_eq {A : Type*} {FA GA : Fintype A} (f : A → ℝ) :
    (∑a ∈ @Finset.univ A FA,f a)=(∑a ∈ @Finset.univ A GA,f a) := by
  have h : FA=GA := Subsingleton.elim _ _
  cases h
  rfl

noncomputable local instance closedSourceEnumeration (k d m : ℕ) :
    Fintype (ClosedLabels k d m):=Fintype.ofFinite _
noncomputable local instance factorSourceEnumeration (k ell : ℕ) :
    Fintype (OrdinaryCenteredTrace.TwoTracePairing k ell):=Fintype.ofFinite _
noncomputable local instance slotSourceEnumeration (k ell : ℕ) :
    Fintype (Raw k ell):=Fintype.ofFinite _
noncomputable local instance numericSourceEnumeration (k ell d m : ℕ) :
    Fintype (NumericWord k ell d m):=Fintype.ofFinite _

abbrev ClosedPairingWord (n r d m : ℕ) :=
  (ClosedLabels (n+1) d m × ClosedLabels (r+1) d m) ×
    OrdinaryCenteredTrace.TwoTracePairing (n+1) (r+1)
abbrev CyclicPairingWord (n r d m : ℕ) :=
  Raw (n+1) (r+1) × PairLabels (n+1) (r+1) d m

def ClosedPairingSurvives (X : ClosedPairingWord n r d m) : Prop :=
  Wick.PreservesPartition (OrdinaryCenteredTrace.twoTraceCoordinate X.1.1 X.1.2) X.2 ∧
    Wick.isolatedCopies OrdinaryCenteredTrace.twoTraceCopy X.2=∅
def CyclicPairingSurvives (X : CyclicPairingWord n r d m) : Prop :=
  Wick.PreservesPartition (numericCoordinate X.2.1 X.2.2) X.1 ∧
    Wick.isolatedCopies copy X.1=∅

noncomputable def closedPairingWordEquiv (n r d m : ℕ) :
    ClosedPairingWord n r d m ≃ CyclicPairingWord n r d m :=
  (Equiv.prodCongr
    (Equiv.prodCongr (closedCyclicLabelEquiv n d m) (closedCyclicLabelEquiv r d m))
    (factorPairingEquiv (n+1) (r+1)).symm).trans (Equiv.prodComm _ _)

theorem closedPairingSurvives_iff (X : ClosedPairingWord n r d m) :
    ClosedPairingSurvives X  ↔  CyclicPairingSurvives (closedPairingWordEquiv n r d m X) := by
  rcases X with ⟨⟨x,y⟩,Q⟩
  obtain ⟨P,rfl⟩:=(factorPairingEquiv (n+1) (r+1)).surjective Q
  change (Wick.PreservesPartition (OrdinaryCenteredTrace.twoTraceCoordinate x y)
    (factorPairingEquiv (n+1) (r+1) P) ∧
      Wick.isolatedCopies OrdinaryCenteredTrace.twoTraceCopy (factorPairingEquiv (n+1) (r+1) P)=∅)  ↔ 
    (Wick.PreservesPartition
      (numericCoordinate (closedCyclicLabelEquiv n d m x) (closedCyclicLabelEquiv r d m y))
      ((factorPairingEquiv (n+1) (r+1)).symm (factorPairingEquiv (n+1) (r+1) P)) ∧
      Wick.isolatedCopies copy
        ((factorPairingEquiv (n+1) (r+1)).symm (factorPairingEquiv (n+1) (r+1) P))=∅)
  rw [Equiv.symm_apply_apply,closedCyclic_preserves_iff,factorPairingEquiv_isolated]

noncomputable def cyclicSurvivorRegroup (n r d m : ℕ) :
    {X : CyclicPairingWord n r d m // CyclicPairingSurvives X} ≃
    {W : NumericWord (n+1) (r+1) d m // Wick.isolatedCopies copy W.1=∅} where
  toFun X:=⟨⟨X.val.1,⟨X.val.2,X.property.1⟩⟩,X.property.2⟩
  invFun W:=⟨(W.val.1,W.val.2.val),W.val.2.property,W.property⟩
  left_inv X:=by rcases X with ⟨⟨P,L⟩,hL,hP⟩;rfl
  right_inv W:=by rcases W with ⟨⟨P,⟨L,hL⟩⟩,hP⟩;rfl

noncomputable def closedSurvivorWordEquiv (n r d m : ℕ) :
    {X : ClosedPairingWord n r d m // ClosedPairingSurvives X} ≃
    {W : NumericWord (n+1) (r+1) d m // Wick.isolatedCopies copy W.1=∅} :=
  ((closedPairingWordEquiv n r d m).subtypeEquiv
    (fun X=>closedPairingSurvives_iff X)).trans (cyclicSurvivorRegroup n r d m)

private theorem indicator_const_sum_eq_card {A : Type*} [Fintype A]
    (p : A  →  Prop) (c : ℝ) :
    (∑a : A,if p a then c else 0)=(Nat.card {a : A // p a} : ℝ)*c := by
  classical
  let : Fintype {a : A // p a}:=Fintype.ofFinite _
  rw [←Finset.sum_filter,Finset.sum_const]
  simp only [nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Exact Gaussian mass of ALL original whole-trace covariance survivors.
The factor normalizer is unchanged by the degree-one slot chart. -/
theorem sum_closed_survivor_eq_numeric (n r d m : ℕ) :
    (∑x : ClosedLabels (n+1) d m,∑y : ClosedLabels (r+1) d m,
      OrdinaryCenteredTrace.survivorKernel x y)=
    ∑W : NumericWord (n+1) (r+1) d m,
      if Wick.isolatedCopies copy W.1=∅ then
        (d : ℝ)⁻¹^(2*((n+1)+(r+1))) else 0 := by
  let c : ℝ:=(d : ℝ)⁻¹^(2*((n+1)+(r+1)))
  have hl :
      (∑x : ClosedLabels (n+1) d m,∑y : ClosedLabels (r+1) d m,
        OrdinaryCenteredTrace.survivorKernel x y)=
      (Nat.card {X : ClosedPairingWord n r d m // ClosedPairingSurvives X} : ℝ)*c := by
    rw [←indicator_const_sum_eq_card (ClosedPairingSurvives (n:=n) (r:=r) (d:=d) (m:=m)) c]
    simp only [ClosedPairingWord,Fintype.sum_prod_type,ClosedPairingSurvives,
      OrdinaryCenteredTrace.survivorKernel,c]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have henum := enumeration_sum_eq
      (FA:=ordinaryCenteredTwoTracePairingFintype (n+1) (r+1))
      (GA:=factorSourceEnumeration (n+1) (r+1))
      (fun P : OrdinaryCenteredTrace.TwoTracePairing (n+1) (r+1) =>
        if Wick.PreservesPartition (OrdinaryCenteredTrace.twoTraceCoordinate x y) P ∧
          Wick.isolatedCopies OrdinaryCenteredTrace.twoTraceCopy P=∅ then
            (d : ℝ)⁻¹^(2*((n+1)+(r+1))) else 0)
    apply henum.trans
    apply Finset.sum_congr rfl
    intro P _
    split_ifs <;> simp_all []
  calc
    _=(Nat.card {X : ClosedPairingWord n r d m // ClosedPairingSurvives X} : ℝ)*c := hl
    _=(Nat.card {W : NumericWord (n+1) (r+1) d m // Wick.isolatedCopies copy W.1=∅} : ℝ)*c :=
      congrArg (fun t : ℕ => (t : ℝ)*c) (Nat.card_congr (closedSurvivorWordEquiv n r d m))
    _=_ := by
      simpa only [c] using (indicator_const_sum_eq_card
        (fun W : NumericWord (n+1) (r+1) d m => Wick.isolatedCopies copy W.1=∅) c).symm

/-- Full double pointing, with reciprocal A inside the actual rooted sum.
The two original factors n+1 and r+1 are exact derivative factors. -/
theorem sum_closed_survivor_eq_double_pointed (n r d m : ℕ) :
    (∑x : ClosedLabels (n+1) d m,∑y : ClosedLabels (r+1) d m,
      OrdinaryCenteredTrace.survivorKernel x y)=
    (((n+1)*(r+1) : ℕ) : ℝ)*
      (∑R : RootedCrossFamily n r d m,
        (d : ℝ)⁻¹^(2*((n+1)+(r+1)))/(leftCrossingCount R.2.val.1 : ℝ)) := by
  rw [sum_closed_survivor_eq_numeric]
  apply (sum_survivor_const_eq_double_pointed (n:=n) (r:=r) (d:=d) (m:=m) _).trans
  apply congrArg (fun z : ℝ => (((n+1)*(r+1) : ℕ) : ℝ)*z)
  exact enumeration_sum_eq _

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_flat_two_path_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
open ProtectedPath

abbrev SourceFactor := Fin 2 × Fin 4
abbrev SourceCircle := Fin 2 × Fin 2
def sourceDegree : SourceFactor  →  ℕ := fun _ => 1
def sourceAttachment : SourceFactor  →  MultiWalkSource.Attachment Empty (Fin 2) :=
  fun f => .inr (f.1,if f.2.val < 2 then 1 else 0)
def port (u : Fin 4) : Fin 2 := if u.val=0 ∨ u.val=2 then 0 else 1
def sourceFactorCircle (f : SourceFactor) : SourceCircle := (f.1,port f.2)

abbrev NativeFactor (l : Fin 2  →  ℕ) := MultiWalkSource.Factor SourceFactor (Fin 2) l
abbrev NativeRow (l : Fin 2  →  ℕ) := MultiWalkSource.Row Empty (Fin 2) l
abbrev NativeCircle (l : Fin 2  →  ℕ) := SourceCircle ⊕ (Σb : Fin 2,Fin (l b) × Fin 2)
abbrev NativeSlots (l : Fin 2  →  ℕ) := GlobalSlots (MultiWalkSource.degree sourceDegree l)
abbrev NativeRaw (l : Fin 2  →  ℕ) := MultiWalkSource.RawPairing sourceDegree l
abbrev ActualFactor (l : Fin 2  →  ℕ) := Σb : Fin 2,GramTraceFactor (l b+1)
abbrev ActualRow (l : Fin 2  →  ℕ) := Σb : Fin 2,Fin (l b+1)
abbrev ActualCircle (l : Fin 2  →  ℕ) := Σb : Fin 2,GramCoordinateOccurrence (l b+1)
abbrev ActualSlots (l : Fin 2  →  ℕ) := GlobalSlots (fun _ : ActualFactor l => 1)
abbrev ActualRaw (l : Fin 2  →  ℕ) := Wick.Pairing (fun z : ActualSlots l => z.1)

private def splitCopy (l : Fin 2  →  ℕ) (V : Type) :
    ((Fin 2 × V) ⊕ (Σb : Fin 2,Fin (l b) × V)) ≃
      (Σb : Fin 2,V ⊕ (Fin (l b) × V)) where
  toFun := fun x => match x with
    | .inl (b,v) => ⟨b,.inl v⟩
    | .inr ⟨b,(e,v)⟩ => ⟨b,.inr (e,v)⟩
  invFun := fun x => match x.2 with
    | .inl v => .inl (x.1,v)
    | .inr (e,v) => .inr ⟨x.1,(e,v)⟩
  left_inv x := by cases x with | inl x => rfl | inr x => rfl
  right_inv x := by rcases x with ⟨b,x⟩; cases x <;> rfl

def portChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (V : Type) :
    ((Fin 2 × V) ⊕ (Σb : Fin 2,Fin (l b) × V)) ≃
      (Σb : Fin 2,Fin (l b+1) × V) :=
  (splitCopy l V).trans (Equiv.sigmaCongrRight (fun b =>
    (protectedPortEquiv V (l b)).trans
      (Equiv.prodCongr (rotation (e0 b)) (Equiv.refl V))))

@[simp] theorem portChart_protected (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (V : Type) (b : Fin 2) (v : V) :
    portChart l e0 V (.inl (b,v))=⟨b,(e0 b,v)⟩ := by
  change (⟨b,(rotation (e0 b) (Fin.last (l b)),v)⟩ : Σb,Fin (l b+1) × V)=_
  rw [rotation_last]

@[simp] theorem portChart_path (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (V : Type) (b : Fin 2) (e : Fin (l b)) (v : V) :
    portChart l e0 V (.inr ⟨b,(e,v)⟩)=⟨b,(rotation (e0 b) e.castSucc,v)⟩ := rfl

def factorChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeFactor l ≃ ActualFactor l := portChart l e0 (Fin 4)
def circleChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeCircle l ≃ ActualCircle l := portChart l e0 (Fin 2)

private def removeEmpty (A : Type) : Empty ⊕ A ≃ A where
  toFun := Sum.elim Empty.elim id
  invFun := Sum.inr
  left_inv x := by cases x with | inl x => exact Empty.elim x | inr x => rfl
  right_inv _ := rfl

def rowChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRow l ≃ ActualRow l :=
  (removeEmpty (MultiWalkSource.WalkRow l)).trans
    (Equiv.sigmaCongrRight (fun b => rotation (e0 b)))

@[simp] theorem rowChart_path (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (p : Fin (l b+1)) :
    rowChart l e0 (.inr ⟨b,p⟩)=⟨b,rotation (e0 b) p⟩ := rfl

def nativeFactorCircle (l : Fin 2  →  ℕ) : NativeFactor l  →  NativeCircle l
  | .inl f => .inl (sourceFactorCircle f)
  | .inr ⟨b,(e,u)⟩ => .inr ⟨b,(e,port u)⟩
def actualFactorRow (l : Fin 2  →  ℕ) (f : ActualFactor l) : ActualRow l :=
  ⟨f.1,gramFactorSample f.2⟩
def actualFactorCircle (l : Fin 2  →  ℕ) (f : ActualFactor l) : ActualCircle l :=
  ⟨f.1,gramFactorCoordinate f.2⟩

theorem factorChart_degree (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (f : NativeFactor l) :
    (fun _ : ActualFactor l => 1) (factorChart l e0 f)=
      MultiWalkSource.degree sourceDegree l f := by cases f <;> rfl

theorem factorChart_row (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (f : NativeFactor l) :
    rowChart l e0 (MultiWalkSource.factorRow sourceAttachment l f)=
      actualFactorRow l (factorChart l e0 f) := by
  cases f with
  | inl f =>
    rcases f with ⟨b,u⟩
    change rowChart l e0 (MultiWalkSource.factorRow sourceAttachment l (.inl (b,u)))=
      actualFactorRow l (portChart l e0 (Fin 4) (.inl (b,u)))
    rw [portChart_protected]
    fin_cases u <;>
      simp only [MultiWalkSource.factorRow,sourceAttachment,MultiWalkSource.attachRow,
        rowChart_path,actualFactorRow,
        gramFactorSample] <;> norm_num
  | inr f =>
    rcases f with ⟨b,e,u⟩
    fin_cases u <;>
      simp only [MultiWalkSource.factorRow,rowChart_path,factorChart,portChart_path,
        actualFactorRow,gramFactorSample] <;> norm_num <;>
      rw [←rotation_next,nextIndex_castSucc]

theorem factorChart_circle (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (f : NativeFactor l) :
    circleChart l e0 (nativeFactorCircle l f)=
      actualFactorCircle l (factorChart l e0 f) := by
  cases f with
  | inl f =>
    rcases f with ⟨b,u⟩
    rw [nativeFactorCircle,sourceFactorCircle,circleChart,portChart_protected,
      factorChart,portChart_protected]
    rfl
  | inr f =>
    rcases f with ⟨b,e,u⟩
    fin_cases u <;> rfl

noncomputable def slotChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeSlots l ≃ ActualSlots l :=
  OriginalColorChart.slotEquiv (MultiWalkSource.degree sourceDegree l)
    (fun _ : ActualFactor l => 1) (factorChart l e0) (factorChart_degree l e0)

noncomputable def rawChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRaw l ≃ ActualRaw l :=
  OriginalColorChart.rawPairingEquiv (MultiWalkSource.degree sourceDegree l)
    (fun _ : ActualFactor l => 1) (factorChart l e0) (factorChart_degree l e0)

@[simp] theorem slotChart_factor (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (z : NativeSlots l) :
    (slotChart l e0 z).1=factorChart l e0 z.1 := rfl

theorem rawChart_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (z : NativeSlots l) :
    (rawChart l e0 P).val (slotChart l e0 z)=slotChart l e0 (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ _ _ P z

theorem slotChart_row (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (z : NativeSlots l) :
    rowChart l e0 (MultiWalkSource.factorRow sourceAttachment l z.1)=
      actualFactorRow l (slotChart l e0 z).1 := by
  rw [slotChart_factor]
  exact factorChart_row l e0 z.1

theorem slotChart_circle (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (z : NativeSlots l) :
    circleChart l e0 (nativeFactorCircle l z.1)=
      actualFactorCircle l (slotChart l e0 z).1 := by
  rw [slotChart_factor]
  exact factorChart_circle l e0 z.1

theorem factorChart_protected (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (u : Fin 4) :
    factorChart l e0 (.inl (b,u))=⟨b,(e0 b,u)⟩ :=
  portChart_protected l e0 (Fin 4) b u

def nativeFactorCopy (l : Fin 2  →  ℕ) : NativeFactor l  →  Fin 2 :=
  Sum.elim Prod.fst Sigma.fst

theorem factorChart_copy (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (f : NativeFactor l) :
    (factorChart l e0 f).1=nativeFactorCopy l f := by
  cases f with
  | inl f => rcases f with ⟨b,u⟩;rfl
  | inr f => rcases f with ⟨b,e,u⟩;rfl

theorem rawChart_mate_eq_iff (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (z w : NativeSlots l) :
    (rawChart l e0 P).val (slotChart l e0 z)=slotChart l e0 w  ↔  P.val z=w := by
  rw [rawChart_mate]
  exact (slotChart l e0).injective.eq_iff

/-- Original-copy addresses survive the flat source chart. -/
noncomputable def crossingSlotsEquiv (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    {z : NativeSlots l // nativeFactorCopy l z.1=0 ∧
      nativeFactorCopy l (P.val z).1=1} ≃
    {z : ActualSlots l // z.1.1=0 ∧ ((rawChart l e0 P).val z).1.1=1} :=
  Equiv.subtypeEquiv (slotChart l e0) (fun z => by
    rw [rawChart_mate,slotChart_factor,slotChart_factor,
      factorChart_copy,factorChart_copy])

theorem crossing_card_rawChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    Nat.card {z : NativeSlots l // nativeFactorCopy l z.1=0 ∧
      nativeFactorCopy l (P.val z).1=1} =
    Nat.card {z : ActualSlots l // z.1.1=0 ∧ ((rawChart l e0 P).val z).1.1=1} :=
  Nat.card_congr (crossingSlotsEquiv l e0 P)

theorem sourceFactor_card : Fintype.card SourceFactor=8 := by decide
theorem sourceCircle_card : Fintype.card SourceCircle=4 := by decide
theorem sourceRow_card : Fintype.card Empty=0 := by decide

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_one_held_root_kernel` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
namespace OneHeldRoot

noncomputable def singletonLengthKernel (d m n k : ℕ) : ℝ :=
  if k  ≤  n then (n.choose k : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(n-k) else 0

noncomputable def leadingLengthKernel (d m n q : ℕ) : ℝ :=
  PowerSeries.coeff n
    (PowerSeries.X^q*(gramLocalTreeWeightSeries d m)^(q+1))

noncomputable def responseSeries (d m k : ℕ) : PowerSeries ℝ :=
  gramIndependentGapWeightSeries d m*
    (PowerSeries.X*gramIndependentGapWeightSeries d m)^k

theorem responseSeries_eq_shift (d m k : ℕ) :
    responseSeries d m k = PowerSeries.X^k*
      (gramIndependentGapWeightSeries d m)^(k+1) := by
  unfold responseSeries
  rw [mul_pow,pow_succ]
  ring

@[simp] theorem responseSeries_zero (d m : ℕ) :
    responseSeries d m 0 = gramIndependentGapWeightSeries d m := by
  simp only [responseSeries,pow_zero,mul_one]

/-- Finite same-order composition; choose(q,k), including k=0. -/
theorem length_kernel_composition (d m N k : ℕ) :
    (∑q : Fin (N+1),
      leadingLengthKernel d m N q.val*singletonLengthKernel d m q.val k)=
      PowerSeries.coeff N (responseSeries d m k) := by
  have hdelta (q : ℕ) :
      (∑n : Fin (q+1),(q.choose n.val : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q-n.val)*
          (if n.val=k then (1 : ℝ) else 0))=
        singletonLengthKernel d m q k := by
    by_cases hk : k  ≤  q
    · let z : Fin (q+1) := ⟨k,by omega⟩
      rw [Finset.sum_eq_single z]
      · simp only [z,ite_true,mul_one,singletonLengthKernel,ite_eq_left hk]
      · intro n hn hne
        have hnk : n.val  ≠  k := fun h=>hne (Fin.ext h)
        simp only [ite_eq_right hnk,mul_zero]
      · intro hz
        exact False.elim (hz (Finset.mem_univ z))
    · rw [singletonLengthKernel,ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro n hn
      have hnk : n.val  ≠  k := by have hn:=n.isLt;omega
      simp only [ite_eq_right hnk,mul_zero]
  have h := singletonForest_binomial_convolution d m N
    (fun n=>if n=k then (1 : ℝ) else 0)
  simp_rw [hdelta] at h
  have hleft :
      (∑q : Fin (N+1),singletonLengthKernel d m q.val k*
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)))=
      ∑q : Fin (N+1),leadingLengthKernel d m N q.val*
        singletonLengthKernel d m q.val k := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [leadingLengthKernel,PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by have hq:=q.isLt;omega)]
    exact mul_comm _ _
  rw [hleft] at h
  rw [h,responseSeries_eq_shift,PowerSeries.coeff_X_pow_mul']
  by_cases hk : k  ≤  N
  · let z : Fin (N+1) := ⟨k,by omega⟩
    rw [ite_eq_left hk,Finset.sum_eq_single z]
    · simp only [z,ite_true,one_mul]
    · intro n hn hne
      have hnk : n.val  ≠  k := fun he=>hne (Fin.ext he)
      simp only [ite_eq_right hnk,zero_mul]
    · intro hz
      exact False.elim (hz (Finset.mem_univ z))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro n hn
    have hnk : n.val  ≠  k := by have hn:=n.isLt;omega
    simp only [ite_eq_right hnk,zero_mul]

/-- Both protected original edge factors remain in the coefficient ledger.
This is a true finite adjoint for an arbitrary signed polynomial. -/
theorem polynomial_adjoint (d m : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    (∑n : Fin (p.derivative.natDegree+1),p.derivative.coeff n.val*
      (∑q : Fin (n.val+1),leadingLengthKernel d m n.val q.val*
        singletonLengthKernel d m q.val k))=
      MPInverse.mpSeriesCoefficientFunctional p.derivative (responseSeries d m k) := by
  simp_rw [length_kernel_composition]
  unfold MPInverse.mpSeriesCoefficientFunctional
  exact Fin.sum_univ_eq_sum_range
    (fun n : ℕ => p.derivative.coeff n*PowerSeries.coeff n (responseSeries d m k))
    (p.derivative.natDegree+1)

/-- The all-tag derivative is an ORDINARY functional. The equivalent
cyclic functional uses ORIGINAL p, with the protected X factor. -/
theorem polynomial_adjoint_original_root (d m : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    MPInverse.mpSeriesCoefficientFunctional p.derivative (responseSeries d m k)=
      MPInverse.mpSeriesRootFunctional p
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k+1)) := by
  rw [MPInverse.mpSeriesCoefficientFunctional_derivative_eq_root_X]
  congr 1
  unfold responseSeries
  rw [pow_succ]
  ring

end OneHeldRoot
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
