import graph.offdiag.schur.open.clean_pendant_mate
import graph.finite.open.adjacent_boundary
import graph.offdiag.schur.clean.run_units
import graph.offdiag.schur.open.clean_row_fibers
import graph.stationary.open_clean_no_leading_iff
import graph.offdiag.schur.open.clean_rows_filter

/-!
# Clean reduced signed weight

This module collects the following parts, each in its own section:

- `clean_pendant_extrema`: Actual computed writer addresses. The fresh primary cell is the true maximum original edge of its whole component, and the retained selected cell is the true penultimate. No address is stored.
- `clean_reduced_filter`: Exact ALL-copy original reduced selectors for the same-copy OPEN clean cell. The selected NoLeading proof uses both interval directions; unchanged copies retain all original slots. The true NoLater se
- `clean_reduced_signed_weight`: Whole signed admissible label-fiber factorization on the SAME actual ALL-NoLeading and ALL-NoLater residual domain. Both original orientations are summed before absolute values, giving the finite clea
-/

/-! ## `clean_pendant_extrema` -/

section

/-! Actual computed writer addresses. The fresh primary cell is the
true maximum original edge of its whole component, and the retained
selected cell is the true penultimate. No address is stored. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Extrema
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b B.layout B.side π P
variable (anchor : Fin 2→ CleanGramEdge τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanGramEdge τ (setLength l b n) s
      (rawPairingEquiv τ l s b n P)),
    ¬(CleanGramGoodEnd τ (setLength l b n) s
        (rawPairingEquiv τ l s b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonPhysicalRows τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
variable (i : Fin 2) (a : CleanGramEdge τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P))
  (hprimary : anchor i=(cleanGramStrandLast τ (setLength l b n) s
    (rawPairingEquiv τ l s b n P) a).val)
  (hside : B.side i=1)
include π hP ha hstop hrows hprimary hside

private theorem primary_old_succ_fresh :
    (E (.inl (anchor i))).val.2.val+1=(E (.inr i)).val.2.val:=by
  change (openCleanOldEdge l b B.layout (anchor i).val).2.val+1=
    (openCleanFreshEdge l b B.layout i).2.val
  rw [ha i,openCleanSelectedOriginalEdge,openCleanOldEdge_selected]
  exact B.selected_old_succ_eq_fresh i hside

private theorem old_primary_component_image_lt (d : CleanGramEdge τ low s P₀)
    (hd : (cleanGramStrandSetoid τ low s P₀).r (anchor i) d) :
    (E (.inl d)).val.2.val<(E (.inr i)).val.2.val:=by
  have hc:=cleanGramStrand_related_copy τ low s P₀ hd
  rw [ha i] at hc
  have hda : (cleanGramStrandSetoid τ low s P₀).r a d:=
    (cleanGramStrandSetoid τ low s P₀).trans
      (by rw [hprimary];exact (cleanGramStrandLast τ low s P₀ a).property) hd
  have hp:=cleanGramStrand_position_le_last τ low s P₀ a ⟨d,hda⟩
  rw [←hprimary,ha i] at hp
  rcases d with ⟨⟨c,d⟩,hdc⟩
  change b=c at hc
  subst c
  let d0 : Fin n:=⟨d.val,by simpa only [setLength_same] using d.isLt⟩
  change (openCleanOldEdge l b B.layout (⟨b,d⟩ : OriginalGramEdge low)).2.val<_
  have he : (⟨b,d⟩ : OriginalGramEdge low)=
      ⟨b,⟨d0.val,by simpa only [setLength_same] using d0.isLt⟩⟩:=rfl
  rw [he,openCleanOldEdge_selected]
  exact B.old_le_selected_lt_fresh i hside d0 hp

/-- The genuine upper last cell is exactly the fresh primary original
edge. This is the canonical writer address recovered by the reader. -/
theorem openClean_pendant_actual_last :
    (cleanGramStrandLast τ up s Q (E (.inl (anchor i)))).val=E (.inr i) := by
  have hnew : (cleanGramStrandSetoid τ up s Q).r (E (.inl (anchor i))) (E (.inr i)):=
    Relation.EqvGen.rel _ _
      ((openClean_pendant_fresh_old_step_iff τ l s b B π P hP anchor ha hstop i (anchor i)).mpr rfl).symm
  let z : CleanGramStrandComponent τ up s Q (E (.inl (anchor i))):=⟨E (.inr i),hnew⟩
  have hmax (y : CleanGramStrandComponent τ up s Q (E (.inl (anchor i)))) :
      y.val.val.2.val≤(E (.inr i)).val.2.val := by
    obtain ⟨x,hx⟩:=(E).surjective y.val
    have hr : (PendantComponent.upperSetoid (CleanGramStrandStep τ low s P₀) anchor).r (.inl (anchor i)) x:=
      (openClean_pendant_related_iff τ l s b B π P hP anchor ha hstop hrows _ _).mp
        (by
          change Relation.EqvGen (CleanGramStrandStep τ up s Q) (E (.inl (anchor i))) (E x)
          rw [hx]
          exact y.property)
    have hl:=PendantComponent.upper_le_collapse (CleanGramStrandStep τ low s P₀) anchor hr
    change (cleanGramStrandSetoid τ low s P₀).r (anchor i) (PendantComponent.collapse anchor x) at hl
    rw [←hx]
    cases x with
    | inl d=>exact (old_primary_component_image_lt τ l s b B π P hP anchor ha hstop hrows i a hprimary hside d hl).le
    | inr j=>
      have hij:=openClean_selected_anchor_classes_injective τ l s b B P hP anchor ha i j hl
      rw [←hij]
  have hpos : cleanGramStrandPosition τ up s Q (cleanGramStrandLast τ up s Q (E (.inl (anchor i)))).val=
      cleanGramStrandPosition τ up s Q z.val:=
    Nat.le_antisymm (hmax _) (cleanGramStrand_position_le_last τ up s Q (E (.inl (anchor i))) z)
  exact congrArg Subtype.val (cleanGramStrandPosition_component_injective τ up s Q (E (.inl (anchor i))) hpos)

theorem openClean_pendant_primary_length_gt_one :
    1< cleanGramStrandLength τ up s Q (E (.inl (anchor i))) := by
  rw [openClean_pendant_selected_component_card τ l s b B π P hP anchor ha hstop hrows i]
  have h:=cleanGramStrandLength_pos τ low s P₀ (anchor i)
  omega

/-- The reader's computed upper penultimate is the original selected
cell. Together with the last-cell formula this recovers the actual
local insertion chart from the output component. -/
theorem openClean_pendant_actual_penultimate :
    (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i)))
      (openClean_pendant_primary_length_gt_one τ l s b B π P hP anchor ha hstop hrows i a hprimary hside)).val=
        E (.inl (anchor i)) := by
  let hlen : 1< cleanGramStrandLength τ up s Q (E (.inl (anchor i))):=
    openClean_pendant_primary_length_gt_one τ l s b B π P hP anchor ha hstop hrows i a hprimary hside
  change (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i))) hlen).val=E (.inl (anchor i))
  let z : CleanGramStrandComponent τ up s Q (E (.inl (anchor i))):=
    ⟨E (.inl (anchor i)),(cleanGramStrandSetoid τ up s Q).refl _⟩
  have hn:=(cleanGramStrandPenultimate_last_step τ up s Q (E (.inl (anchor i))) hlen).2
  have hi:=(gramChronologicalNeighbor_spec up
    (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i))) hlen).val.val
    (cleanGramStrandLast τ up s Q (E (.inl (anchor i)))).val.val 1 hn).2
  rw [openClean_pendant_actual_last τ l s b B π P hP anchor ha hstop hrows i a hprimary hside] at hi
  have hi' : (E (.inr i)).val.2.val=
      (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i))) hlen).val.val.2.val+1:=by
    simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hi
  have hnext:=primary_old_succ_fresh τ l s b B π P hP anchor ha hstop hrows i a hprimary hside
  have hpos : cleanGramStrandPosition τ up s Q
      (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i))) hlen).val=
        cleanGramStrandPosition τ up s Q z.val := by
    change (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor i))) hlen).val.val.2.val=
      (E (.inl (anchor i))).val.2.val
    omega
  exact congrArg Subtype.val (cleanGramStrandPosition_component_injective τ up s Q (E (.inl (anchor i))) hpos)
end Extrema
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_reduced_filter` -/

section

/-! Exact ALL-copy original reduced selectors for the same-copy OPEN
clean cell. The selected NoLeading proof uses both interval directions;
unchanged copies retain all original slots. The true NoLater selector is
transported on proper GeneratedLabels, without silently strengthening it. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite HorizontalSpaceSupport StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n d m : ℕ}
section Filter
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
  (hgap : B.layout.leftGap≠B.layout.rightGap)
local notation "lo" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "Plo" => rawPairingEquiv τ l s b n P
local notation "Pup" => openCleanRaw τ l s b B.layout B.side π P

include hP hgap in
omit [Fintype I] in
theorem openClean_selected_noLeading_iff
    (hp : ActualCopyProper τ lo s Plo b) (hp' : ActualCopyProper τ up s Pup b) :
    ActualCopyNoLeading τ up s Pup b hp'↔ActualCopyNoLeading τ lo s Plo b hp := by
  let Q:=StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P
  have hl:=(actualCopyProper_selected_iff τ l s b n P).mp hp
  have hu:=(actualCopyProper_selected_iff τ l s b (n+2) Q).mp hp'
  have he:=StationaryGramSource.OpenClean.Interval.noLeading_cleanRawInsert_iff
    (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ B π P hP hl hu hgap
  constructor
  · intro h
    have hr : ActualCopyNoLeadingRaw τ up s Pup b:=fun _=>h
    have hg:=(actualCopyNoLeadingRaw_selected_iff τ l s b (n+2) Q).mp hr hu
    have hlower:=he.mp hg
    have hrl : ActualCopyNoLeadingRaw τ lo s Plo b:=
      (actualCopyNoLeadingRaw_selected_iff τ l s b n P).mpr (fun _=>hlower)
    exact hrl hp
  · intro h
    have hr : ActualCopyNoLeadingRaw τ lo s Plo b:=fun _=>h
    have hg:=(actualCopyNoLeadingRaw_selected_iff τ l s b n P).mp hr hl
    have hupper:=he.mpr hg
    have hru : ActualCopyNoLeadingRaw τ up s Pup b:=
      (actualCopyNoLeadingRaw_selected_iff τ l s b (n+2) Q).mpr (fun _=>hupper)
    exact hru hp'

omit [Fintype I] in
theorem openClean_other_noLeading_iff (c : I) (hc : c≠b)
    (hp : ActualCopyProper τ lo s Plo c) (hp' : ActualCopyProper τ up s Pup c) :
    ActualCopyNoLeading τ up s Pup c hp'↔ActualCopyNoLeading τ lo s Plo c hp := by
  constructor
  · intro hno J hJ
    exact hno (siteLengthCast (openCleanOtherLengthEq (n:=n) l b c hc) J)
      ((openClean_other_leading_iff τ l s b B.layout B.side π P c hc hp hp' J).mpr hJ)
  · intro hno K hK
    let h:=openCleanOtherLengthEq (n:=n) l b c hc
    let J:=siteLengthCast h.symm K
    have he : siteLengthCast h J=K:=siteLengthCast_apply_symm h K
    have hJ:=(openClean_other_leading_iff τ l s b B.layout B.side π P c hc hp hp' J).mp (he.symm ▸ hK)
    exact hno J hJ

include hP hgap in
theorem openClean_noLeadingOn_univ_iff
    (hp : ∀c,ActualCopyProper τ lo s Plo c)
    (hp' : ∀c,ActualCopyProper τ up s Pup c) :
    ActualNoLeadingOn τ up s Finset.univ Pup↔ActualNoLeadingOn τ lo s Finset.univ Plo := by
  have hcopy (c : I) : ActualCopyNoLeading τ up s Pup c (hp' c)↔
      ActualCopyNoLeading τ lo s Plo c (hp c) := by
    by_cases hc : c=b
    · subst c
      exact openClean_selected_noLeading_iff τ l s b B π P hP hgap (hp b) (hp' b)
    exact openClean_other_noLeading_iff τ l s b B π P c hc (hp c) (hp' c)
  constructor
  · intro h c hc hpc
    exact (hcopy c).mp (h c hc (hp' c))
  · intro h c hc hpc
    exact (hcopy c).mpr (h c hc (hp c))

include hP hgap in
theorem openClean_reduced_filter_iff
    (X : GeneratedLabels τ up s Pup d m) (hshape : ∀c,ProperHorizontalShape (τ c)) :
    (ActualNoLeadingOn τ up s Finset.univ Pup ∧ ActualNoLaterSingletonOn τ up s Finset.univ Pup)↔
      (ActualNoLeadingOn τ lo s Finset.univ Plo ∧ ActualNoLaterSingletonOn τ lo s Finset.univ Plo) := by
  let Y:=(openCleanGeneratedLabelProductEquiv τ l s b B π P hP X).1
  exact and_congr
    (openClean_noLeadingOn_univ_iff τ l s b B π P hP hgap
      (GeneratedLabels.actualCopyProper τ lo s Plo Y)
      (GeneratedLabels.actualCopyProper τ up s Pup X))
    (openClean_noLaterSingletonOn_univ_iff τ l s b B π P hP X hshape)

include hP hgap in
theorem openClean_reduced_indicator
    (X : GeneratedLabels τ up s Pup d m) (hshape : ∀c,ProperHorizontalShape (τ c)) :
    actualNoLeadingIndicator τ up s Finset.univ Pup*actualNoLaterSingletonIndicator τ up s Finset.univ Pup=
      actualNoLeadingIndicator τ lo s Finset.univ Plo*actualNoLaterSingletonIndicator τ lo s Finset.univ Plo := by
  have h:=openClean_reduced_filter_iff τ l s b B π P hP hgap X hshape
  unfold actualNoLeadingIndicator actualNoLaterSingletonIndicator
  split_ifs <;> simp_all
end Filter
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_reduced_signed_weight` -/

section

/-! Whole signed admissible label-fiber factorization on the SAME actual
ALL-NoLeading and ALL-NoLater residual domain. Both original orientations
are summed before absolute values, giving the finite clean factor aγ. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {n d m : ℕ}
section Weight
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
  (hgap : B.layout.leftGap≠B.layout.rightGap) (hshape : ∀c,ProperHorizontalShape (τ c))
local notation "lo" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "Plo" => rawPairingEquiv τ l s b n P
local notation "Pup" => openCleanRaw τ l s b B.layout B.side π P
local notation "Flo" => actualNoLeadingIndicator τ lo s Finset.univ Plo*
  actualNoLaterSingletonIndicator τ lo s Finset.univ Plo
local notation "Fup" => actualNoLeadingIndicator τ up s Finset.univ Pup*
  actualNoLaterSingletonIndicator τ up s Finset.univ Pup

include hP hgap hshape in
theorem openClean_reduced_signed_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : GeneratedLabels τ up s Pup d m,Fup*
      (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ))*
      (∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))) := by
  calc
    _=∑X : GeneratedLabels τ up s Pup d m,Flo*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))) := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [openClean_reduced_indicator τ l s b B π P hP hgap X hshape]
    _=Flo*(∑X : GeneratedLabels τ up s Pup d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))) :=
      (Finset.mul_sum _ _ _).symm
    _=_ := by
      rw [openClean_signed_root_label_sum τ l s b B π P hP kind]
      rw [←Finset.mul_sum]
      ring

include hP hgap hshape in
theorem openClean_reduced_normalized_signed_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑X : GeneratedLabels τ up s Pup d m,Fup*
      (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
        (d : ℝ)⁻¹^(2*(N+2))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_reduced_signed_label_sum τ l s b B π P hP hgap hshape kind,Nat.mul_add,pow_add]
  ring

include hP hgap hshape in
theorem openClean_reduced_normalized_signed_sum_orientations
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ up s (openCleanRaw τ l s b B.layout B.side π P) d m,
        (actualNoLeadingIndicator τ up s Finset.univ (openCleanRaw τ l s b B.layout B.side π P)*
          actualNoLaterSingletonIndicator τ up s Finset.univ (openCleanRaw τ l s b B.layout B.side π P))*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
          (d : ℝ)⁻¹^(2*(N+2)))=
    ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
          (d : ℝ)⁻¹^(2*N)) := by
  simp only [openClean_reduced_normalized_signed_label_sum τ l s b B _ P hP hgap hshape kind N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

include hP hgap hshape in
theorem openClean_reduced_normalized_signed_sum_eq_featureScale
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ up s (openCleanRaw τ l s b B.layout B.side π P) d m,
        (actualNoLeadingIndicator τ up s Finset.univ (openCleanRaw τ l s b B.layout B.side π P)*
          actualNoLaterSingletonIndicator τ up s Finset.univ (openCleanRaw τ l s b B.layout B.side π P))*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
          (d : ℝ)⁻¹^(2*(N+2)))=
    (gramFiniteFeatureScale d*γ)*
      ((∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_reduced_normalized_signed_sum_orientations τ l s b B P hP hgap hshape kind N]
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2=d*(d-1) := by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  have hf : (2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ := by
    rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one,←hcal]
    unfold gramFiniteFeatureScale
    field_simp [hd0]
  rw [hf]
end Weight
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
