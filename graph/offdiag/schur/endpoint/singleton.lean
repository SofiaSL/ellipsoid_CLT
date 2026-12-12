import graph.offdiag.schur.endpoint.singleton_primitive
import graph.offdiag.schur.endpoint.reduced_terminal_bound
import graph.offdiag.schur.endpoint.sector_dimension_mass
import graph.offdiag.schur.endpoint.singleton_walk_transport
import graph.offdiag.schur.endpoint.selected
import graph.stationary.source_singleton_no_leading
import graph.vertical.root.pair.full_no_leading_domain
import graph.stationary.source_terminal_singleton_labels

/-!
# Singleton

This module collects the following parts, each in its own section:

- `singleton_sector_mass`: Exact signed original sector normalization of one STRICT-interior singleton. The complete numerical fiber and every original projector sector are retained. The sum over its two orientations contribute
- `singleton_no_leading`
- `singleton_signed_sum`: Exact signed singleton sum on the complete genuine centered family. The predicate is the original endpoint-group crossing condition; no absolute values or leading-free assumptions enter this finite id
- `singleton_row_stability`: Exact original physical-row singleton stability for actual selected H2 endpoints.
-/

/-! ## `singleton_sector_mass` -/

section

/-! Exact signed original sector normalization of one STRICT-interior
singleton. The complete numerical fiber and every original projector
sector are retained. The sum over its two orientations contributes gamma. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {j n d m : ℕ}

section Mass
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (e : Fin n)
  (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

theorem numericSectorLabelsSingleton_card_eq :
    Nat.card (NumericSectorLabels
      (EndpointInterior.rawChart l b (n+1)
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P)) S d m)=
      Nat.card (NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m)*m := by
  rw [Nat.card_congr (numericSectorLabelsSingletonEquiv l b S e π P),
    Nat.card_prod,Nat.card_fin]

theorem singleton_sum_length_succ :
    (∑c,setLength l b (n+1) c)=(∑c,setLength l b n c)+1 := by
  have h (k : ℕ) : (∑c,setLength l b k c)=k+∑c ∈ Finset.univ.erase b,l c := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ b),setLength_same]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    exact setLength_other l b c k (Finset.mem_erase.mp hc).1
  rw [h,h]
  omega

theorem endpointNumericSectorMass_singleton :
    endpointNumericSectorMass
      (EndpointInterior.rawChart l b (n+1)
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P)) S d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        endpointNumericSectorMass (EndpointInterior.rawChart l b n P) S d m := by
  unfold endpointNumericSectorMass
  rw [numericSectorLabelsSingleton_card_eq,singleton_sum_length_succ]
  push_cast
  rw [show 2*((∑c,setLength l b n c)+1+j)=
    2*((∑c,setLength l b n c)+j)+2 by omega,pow_add]
  ring

theorem signedEndpointSectorKernel_singleton :
    signedEndpointSectorKernel
      (EndpointInterior.rawChart l b (n+1)
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P)) S d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        signedEndpointSectorKernel (EndpointInterior.rawChart l b n P) S d m := by
  unfold signedEndpointSectorKernel
  rw [numericSectorLabelsSingleton_card_eq,singleton_sum_length_succ]
  push_cast
  rw [show 2*((∑c,setLength l b n c)+1+j)=
    2*((∑c,setLength l b n c)+j)+2 by omega,pow_add]
  ring

theorem sum_signedEndpointSectorKernel_singleton {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑ρ : Equiv.Perm (Fin 2),signedEndpointSectorKernel
      (EndpointInterior.rawChart l b (n+1)
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e ρ P)) S d m)=
      γ*signedEndpointSectorKernel (EndpointInterior.rawChart l b n P) S d m := by
  simp_rw [signedEndpointSectorKernel_singleton]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  norm_num
  rw [←hcal]
  simp only [div_eq_mul_inv]
  ring
end Mass
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `singleton_no_leading` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j n d m d' m' : ℕ}

namespace EndpointSelected
/-- A complete original numerical fiber supplies selected GramProper
through the TRUE retained projector setoid, including every endpoint. -/
theorem gramProper_of_numericSectorLabels (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (S : Finset (Fin j))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (X : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m) :
    StationaryGramSource.LeadingInterval.GramProper (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) P := by
  let Z := numericSectorLabelsChartEquiv l b n S P d m X
  exact StationaryGramSource.LeadingInterval.gramProper_of_label_distinct
    (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
    (retainedProjector l b S) P Z.val.2 Z.property.2
end EndpointSelected

namespace EndpointInterior

theorem singleton_selected_noLeadingWalk_iff (l : Fin j → ℕ) (b : Fin j)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (S : Finset (Fin j))
    (X : NumericSectorLabels (rawChart l b n P) S d m)
    (Y : NumericSectorLabels
      (rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P))
        S d' m') :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+1))
      (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1)
        (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)) b ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) b := by
  let Q := StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P
  let fc := EndpointSelected.retainedFactorCircle l b
  let U := EndpointSelected.retainedProjector l b S
  have hp := EndpointSelected.gramProper_of_numericSectorLabels l b n S P X
  have hp' := EndpointSelected.gramProper_of_numericSectorLabels l b (n+1) S Q Y
  calc
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+1))
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1) Q) b ↔
      StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree l b) Q :=
      MultiWalkSource.OpenClean.noLeadingWalk_reference_iff (endpointSourceDegree j) l b (n+1) Q
    _ ↔ StationaryGramSource.LeadingInterval.NoLeading (retainedDegree l b) fc U Q hp' :=
      StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree l b) fc U Q hp'
    _ ↔ StationaryGramSource.LeadingInterval.NoLeading (retainedDegree l b) fc U P hp :=
      StationaryGramSource.LeadingInterval.singletonRawInsert_noLeading_iff
        (retainedDegree l b) fc U e π P hp hp'
    _ ↔ StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree l b) P :=
      (StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree l b) fc U P hp).symm
    _ ↔ MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) b :=
      (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff (endpointSourceDegree j) l b n P).symm

/-- All original copies share the SAME actual stationary raw insertion.
Every unselected copy is transported by its literal unchanged intervals. -/
theorem singleton_rawChart_allNoLeading_iff (l : Fin j → ℕ) (b : Fin j)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (S : Finset (Fin j))
    (X : NumericSectorLabels (rawChart l b n P) S d m)
    (Y : NumericSectorLabels
      (rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P))
        S d' m') :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+1))
      (multiWalkRawEquiv (setLength l b (n+1))
        (rawChart l b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P))) ↔
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b n)
        (multiWalkRawEquiv (setLength l b n) (rawChart l b n P)) := by
  rw [multiWalk_rawChart,multiWalk_rawChart]
  have hcopy (c : Fin j) :
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+1))
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1)
          (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)) c ↔
        MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
          (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) c := by
    by_cases hc : c=b
    · subst c
      exact singleton_selected_noLeadingWalk_iff l b e π P S X Y
    · exact singleton_other_noLeadingWalk_iff l b c hc e π P
  constructor
  · intro h c
    exact (hcopy c).mp (h c)
  · intro h c
    exact (hcopy c).mpr (h c)

/-- The actual original raw wrapper. Both properness certificates come
from genuine native numerical fibers; no invariant is assumed. -/
theorem rawInsert_allNoLeading_iff (l : Fin j → ℕ) (b : Fin j)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : SchurEndpointRawPairing (setLength l b n)) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m)
    (Y : NumericSectorLabels (rawInsert l b e π P) S d' m') :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+1))
      (multiWalkRawEquiv (setLength l b (n+1)) (rawInsert l b e π P)) ↔
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b n)
        (multiWalkRawEquiv (setLength l b n) P) := by
  unfold rawInsert at Y ⊢
  have X' : NumericSectorLabels
      (rawChart l b n ((rawChart l b n).symm P)) S d m := by
    simpa only [Equiv.apply_symm_apply] using X
  simpa only [Equiv.apply_symm_apply] using
    singleton_rawChart_allNoLeading_iff l b e π ((rawChart l b n).symm P) S X' Y

end EndpointInterior
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `singleton_signed_sum` -/

section

/-! Exact signed singleton sum on the complete genuine centered family.
The predicate is the original endpoint-group crossing condition; no
absolute values or leading-free assumptions enter this finite identity. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j n d m : ℕ}

noncomputable local instance selectedEndpointRawFintype (L : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing L) := Fintype.ofFinite _

noncomputable local instance selectedEndpointWordFintype (L : Fin j→ℕ)
    (S : Finset (Fin j)) : Fintype (EndpointNumericWord L S d m) := Fintype.ofFinite _

private def endpointWordPredicateEquiv (L : Fin j→ℕ) (S : Finset (Fin j))
    (p : SchurEndpointRawPairing L→ Prop) :
    {X : EndpointNumericWord L S d m //p X.1}≃
      ΣP : {P : SchurEndpointRawPairing L //p P},NumericSectorLabels P.val S d m where
  toFun X := ⟨⟨X.val.1,X.property⟩,X.val.2⟩
  invFun X := ⟨⟨X.1.val,X.2⟩,X.1.property⟩
  left_inv X := by rfl
  right_inv X := by rfl

/-- The generated numerical words count the ACTUAL original fiber in
an arbitrary raw selector. Its projector sign is retained. -/
theorem sum_signedEndpointSectorKernel_eq_word_card (L : Fin j→ℕ)
    (S : Finset (Fin j)) (p : SchurEndpointRawPairing L→ Prop) [DecidablePred p] :
    (∑P : SchurEndpointRawPairing L,if p P then signedEndpointSectorKernel P S d m else 0)=
      ((-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑b,L b)+j)))*
        (Nat.card {X : EndpointNumericWord L S d m //p X.1} : ℝ) := by
  let : Fintype {P : SchurEndpointRawPairing L //p P} := Fintype.ofFinite _
  have hs : (∑P : SchurEndpointRawPairing L,if p P then signedEndpointSectorKernel P S d m else 0)=
      ∑P : {P : SchurEndpointRawPairing L //p P},signedEndpointSectorKernel P.val S d m := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=p) (F:=inferInstance) (by simp) _
  have hc := Nat.card_congr (endpointWordPredicateEquiv (d:=d) (m:=m) L S p)
  rw [Nat.card_sigma] at hc
  rw [hs]
  calc
    _= ((-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑b,L b)+j)))*
        ∑P : {P : SchurEndpointRawPairing L //p P},(Nat.card (NumericSectorLabels P.val S d m) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      unfold signedEndpointSectorKernel
      ring
    _=_ := by
      congr 1
      exact_mod_cast hc.symm

section Centered
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (e : Fin n)

theorem endpointCenteredSingleton_word_card :
    Nat.card {Y : EndpointNumericWord (setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧EverySchurEndpointGroupCrosses Y.1}=
    2*m*Nat.card {X : EndpointNumericWord (setLength l b n) S d m //
      EverySchurEndpointGroupCrosses X.1} := by
  rw [←Nat.card_congr (endpointCenteredSingletonPrimitiveEquiv l b S e (d:=d) (m:=m)),
    Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_perm,Fintype.card_fin]
  norm_num
  ring

/-- Exact finite centered singleton summation at a fixed protected
interior site, with every signed projector sector left intact. -/
theorem sum_centered_signedEndpointSectorKernel_singleton {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑P : SchurEndpointRawPairing (setLength l b (n+1)),
      if PhysicalSingletonAt l b e P ∧EverySchurEndpointGroupCrosses P
      then signedEndpointSectorKernel P S d m else 0)=
      γ*(∑P : SchurEndpointRawPairing (setLength l b n),
        if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0) := by
  erw [sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b (n+1)) S
      (fun P=>PhysicalSingletonAt l b e P ∧EverySchurEndpointGroupCrosses P),
    sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b n) S
      EverySchurEndpointGroupCrosses,endpointCenteredSingleton_word_card,
    singleton_sum_length_succ]
  push_cast
  rw [show 2*((∑c,setLength l b n c)+1+j)=
    2*((∑c,setLength l b n c)+j)+2 by omega,pow_add,←hcal]
  simp only [div_eq_mul_inv,inv_pow]
  ring
end Centered
/-- A true numerical word supplies the properness certificates on BOTH
sides of the actual original singleton insertion. -/
theorem endpointSingletonPrimitiveEquiv_allNoLeading_iff (l : Fin j→ℕ)
    (b : Fin j) (S : Finset (Fin j)) (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(EndpointNumericWord (setLength l b n) S d m×Fin m)) :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+1))
      (multiWalkRawEquiv _ (endpointSingletonPrimitiveEquiv l b S e X).val.1) ↔
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b n)
      (multiWalkRawEquiv _ X.2.1.1) := by
  have hraw := endpointSingletonPrimitiveEquiv_raw l b S e X
  have Y : NumericSectorLabels (EndpointInterior.rawInsert l b e X.1 X.2.1.1) S d m :=
    hraw ▸ (endpointSingletonPrimitiveEquiv l b S e X).val.2
  rw [hraw]
  exact EndpointInterior.rawInsert_allNoLeading_iff l b e X.1 X.2.1.1 S X.2.1.2 Y

def LeadingFreeCentered (L : Fin j→ℕ) (P : SchurEndpointRawPairing L) : Prop :=
  EverySchurEndpointGroupCrosses P ∧
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) L (multiWalkRawEquiv L P)

private def selectedSingletonInputEquiv (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))
    (p : SchurEndpointRawPairing (setLength l b n)→ Prop) :
    (Equiv.Perm (Fin 2)×({X : EndpointNumericWord (setLength l b n) S d m //p X.1}×Fin m))≃
    {X : Equiv.Perm (Fin 2)×(EndpointNumericWord (setLength l b n) S d m×Fin m) //p X.2.1.1} where
  toFun X := ⟨(X.1,(X.2.1.val,X.2.2)),X.2.1.property⟩
  invFun X := (X.val.1,(⟨X.val.2.1,X.property⟩,X.val.2.2))
  left_inv X := by rfl
  right_inv X := by apply Subtype.ext;rfl

private def selectedSingletonOutputEquiv (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))
    (e : Fin n) (p : SchurEndpointRawPairing (setLength l b (n+1))→ Prop) :
    {Y : {Y : EndpointNumericWord (setLength l b (n+1)) S d m //PhysicalSingletonAt l b e Y.1} //
      p Y.val.1}≃
    {Y : EndpointNumericWord (setLength l b (n+1)) S d m //PhysicalSingletonAt l b e Y.1 ∧p Y.1} where
  toFun Y := ⟨Y.val.val,⟨Y.val.property,Y.property⟩⟩
  invFun Y := ⟨⟨Y.val,Y.property.1⟩,Y.property.2⟩
  left_inv Y := by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv Y := by apply Subtype.ext;rfl

/-- Exact singleton primitive on the genuine centered, globally
leading-free numerical family. No selector transport is assumed. -/
noncomputable def endpointLeadingFreeSingletonPrimitiveEquiv (l : Fin j→ℕ)
    (b : Fin j) (S : Finset (Fin j)) (e : Fin n) :
    (Equiv.Perm (Fin 2)×
      ({X : EndpointNumericWord (setLength l b n) S d m //LeadingFreeCentered _ X.1}×Fin m))≃
    {Y : EndpointNumericWord (setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧LeadingFreeCentered _ Y.1} :=
  (selectedSingletonInputEquiv l b S (LeadingFreeCentered (setLength l b n))).trans
    ((Equiv.subtypeEquiv (endpointSingletonPrimitiveEquiv l b S e) (fun X=>
      and_congr (endpointSingletonPrimitiveEquiv_crosses_iff l b S e X).symm
        (endpointSingletonPrimitiveEquiv_allNoLeading_iff l b S e X).symm)).trans
      (selectedSingletonOutputEquiv l b S e (LeadingFreeCentered (setLength l b (n+1)))))

theorem endpointLeadingFreeSingleton_word_card (l : Fin j→ℕ)
    (b : Fin j) (S : Finset (Fin j)) (e : Fin n) :
    Nat.card {Y : EndpointNumericWord (setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧LeadingFreeCentered _ Y.1}=
    2*m*Nat.card {X : EndpointNumericWord (setLength l b n) S d m //LeadingFreeCentered _ X.1} := by
  rw [←Nat.card_congr (endpointLeadingFreeSingletonPrimitiveEquiv l b S e (d:=d) (m:=m)),
    Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_perm,Fintype.card_fin]
  norm_num
  ring

theorem sum_leadingFree_signedEndpointSectorKernel_singleton (l : Fin j→ℕ)
    (b : Fin j) (S : Finset (Fin j)) (e : Fin n) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑P : SchurEndpointRawPairing (setLength l b (n+1)),
      if PhysicalSingletonAt l b e P ∧LeadingFreeCentered _ P
      then signedEndpointSectorKernel P S d m else 0)=
      γ*(∑P : SchurEndpointRawPairing (setLength l b n),
        if LeadingFreeCentered _ P then signedEndpointSectorKernel P S d m else 0) := by
  erw [sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b (n+1)) S
      (fun P=>PhysicalSingletonAt l b e P ∧LeadingFreeCentered _ P),
    sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b n) S
      (LeadingFreeCentered (setLength l b n)),endpointLeadingFreeSingleton_word_card,
    singleton_sum_length_succ]
  push_cast
  rw [show 2*((∑c,setLength l b n c)+1+j)=
    2*((∑c,setLength l b n c)+j)+2 by omega,pow_add,←hcal]
  simp only [div_eq_mul_inv,inv_pow]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `singleton_row_stability` -/

section

/-! Exact original physical-row singleton stability for actual selected H2 endpoints. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
variable {j n d m : ℕ}

noncomputable def selectedPhysicalRow (l : Fin j→ℕ) (b : Fin j) (k : ℕ) (q : Fin (k+1)) :
    Row (SchurSourcePhysical.Stationary.setLength l b k) := rowEquiv l b k (.inr q)

def PhysicalRowIsSingleton {L : Fin j→ℕ} (P : SchurEndpointRawPairing L) (a : Row L) : Prop :=
  ∀v,rowSetoid P v a→ v=a

section RowStability
variable (l : Fin j→ℕ) (b : Fin j)

theorem physicalRowIsSingleton_chart_iff (k : ℕ)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) k)
    (a : StationaryGramSource.PhysicalRow (RetainedRow l b) k) :
    PhysicalRowIsSingleton (EndpointInterior.rawChart l b k P) (rowEquiv l b k a) ↔
      StationaryGramSource.PhysicalRowSingleton (EndpointInterior.retainedDegree l b)
        (retainedAttachment l b) P a := by
  constructor
  · intro h v hv
    apply (rowEquiv l b k).injective
    exact h _ ((rowSetoid_chart_iff l b k P v a).mp hv)
  · intro h v hv
    obtain ⟨w,rfl⟩ := (rowEquiv l b k).surjective v
    exact congrArg (rowEquiv l b k) (h w ((rowSetoid_chart_iff l b k P w a).mpr hv))

noncomputable def singletonActualOldRow (e : Fin n)
    (a : Row (SchurSourcePhysical.Stationary.setLength l b n)) :
    Row (SchurSourcePhysical.Stationary.setLength l b (n+1)) :=
  rowEquiv l b (n+1) (StationaryGramSource.singletonRowEquiv e
    (.inl ((rowEquiv l b n).symm a)))

theorem singletonActualOldRow_selected (e : Fin n) (q : Fin (n+1)) :
    singletonActualOldRow l b e (selectedPhysicalRow l b n q)=
      selectedPhysicalRow l b (n+1)
        (StationaryGramSource.retainedPosition (t:=1) e.castSucc q) := by
  unfold singletonActualOldRow selectedPhysicalRow
  rw [Equiv.symm_apply_apply]
  change rowEquiv l b (n+1)
    (StationaryGramSource.rowEquiv (t:=1) e.castSucc (.inl (.inr q)))=_
  rw [StationaryGramSource.rowEquiv_walk]

theorem singletonPhysicalRow_eq_selected (e : Fin n) :
    singletonPhysicalRow l b e=selectedPhysicalRow l b (n+1)
      (⟨e.val+1,by have he:=e.isLt;omega⟩ : Fin (n+2)) := by
  unfold singletonPhysicalRow selectedPhysicalRow StationaryGramSource.singletonRowEquiv
  rw [StationaryGramSource.rowEquiv_new]
  apply congrArg (rowEquiv l b (n+1))
  apply congrArg Sum.inr
  apply Fin.ext
  rfl

/-- Every OLD original physical row has exactly its old singleton status.
All numeric/source restrictions are external to this actual raw statement. -/
theorem singletonActualOldRow_singleton_iff (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : SchurEndpointRawPairing (SchurSourcePhysical.Stationary.setLength l b n))
    (a : Row (SchurSourcePhysical.Stationary.setLength l b n)) :
    PhysicalRowIsSingleton (EndpointInterior.rawInsert l b e π P) (singletonActualOldRow l b e a) ↔
      PhysicalRowIsSingleton P a := by
  let Q := (EndpointInterior.rawChart l b n).symm P
  change PhysicalRowIsSingleton
    (EndpointInterior.rawChart l b (n+1)
      (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π Q))
    (rowEquiv l b (n+1) (StationaryGramSource.singletonRowEquiv e
      (.inl ((rowEquiv l b n).symm a)))) ↔PhysicalRowIsSingleton P a
  rw [physicalRowIsSingleton_chart_iff,StationaryGramSource.singletonPhysicalRow_old_iff]
  have h := physicalRowIsSingleton_chart_iff l b n Q ((rowEquiv l b n).symm a)
  dsimp only [Q] at h
  simpa only [Equiv.apply_symm_apply] using h.symm

end RowStability
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
