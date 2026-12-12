import roadmap.critical_nonback_geometry_contracted
import roadmap.critical_glue
import roadmap.critical_glue_full_operator
import roadmap.critical_glue_fiber_root_count

/-!
# Critical glue two full decay

This module collects the following parts, each in its own section:

- `critical_glue_reduced_fields`: The signed contact fields after the shared-row and cost estimates
- `critical_glue_final_fields`: Signed contact residual after removing the single-root logarithmic sector
- `critical_glue_two_polynomial`: Summation of the contracted two-row field over a polynomial cost range
- `critical_glue_polynomial_fields`: Two-shared-row contracted contacts through polynomial tree cost
- `critical_glue_two_full_decay`: Polynomial operator decay for the full two-shared-row branch
-/

/-! ## `critical_glue_reduced_fields` -/

section

/-! # The signed contact fields after the shared-row and cost estimates -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private def manyRows {d m : ℕ} {f : DerivationTree →₀ ℝ} (n : Fin 3) (z : PairRecord f d m) : Prop :=
  (if n=2 then 2 else 3)≤ rowRepeats z.2.2

private def logarithmicRows {d m : ℕ} {f : DerivationTree →₀ ℝ} (η : ℝ) (n : Fin 3) (z : PairRecord f d m) : Prop :=
  if n=2 then glueCostFits (glueMomentOrder η) η z else 2≤ rowRepeats z.2.2 ∧ glueCostFits 4 (1/4) z

/-- A label in the residual quadratic branch has one shared row and exceeds
the logarithmic cost limit. In the contracted branch it has one shared row,
or two shared rows above the contracted cost limit. -/
def residualGlueMask {d m : ℕ} {f : DerivationTree →₀ ℝ} (η : ℝ) (n : Fin 3) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z) ∧ ¬manyRows n z ∧ ¬logarithmicRows η n z

theorem residual_glue_counts {d m : ℕ} {f : DerivationTree →₀ ℝ} {η : ℝ} (z : PairRecord f d m) :
    (residualGlueMask η 2 z ↔ (terminalNonback z ∧ glueOverlap z) ∧ rowRepeats z.2.2=1 ∧
      ¬glueCostFits (glueMomentOrder η) η z) ∧
    (residualGlueMask η 0 z ↔ (terminalNonback z ∧ glueOverlap z) ∧ (rowRepeats z.2.2=1 ∨
      rowRepeats z.2.2=2 ∧ ¬glueCostFits 4 (1/4) z)) := by
  have hr (hz : terminalNonback z ∧ glueOverlap z) : 0< rowRepeats z.2.2 :=
    Nat.pos_of_ne_zero (fun hh => hz.1.1 (fresh_of_no_repeats z hh hz.2.1))
  change (((terminalNonback z ∧ glueOverlap z) ∧ ¬2≤ rowRepeats z.2.2 ∧ ¬glueCostFits (glueMomentOrder η) η z) ↔ _) ∧
    (((terminalNonback z ∧ glueOverlap z) ∧ ¬3≤ rowRepeats z.2.2 ∧ ¬(2≤ rowRepeats z.2.2 ∧ glueCostFits 4 (1/4) z)) ↔ _)
  constructor
  · constructor
    · rintro ⟨h,hm,hc⟩
      exact ⟨h,by have := hr h; omega,hc⟩
    · rintro ⟨h,hm,hc⟩
      exact ⟨h,by omega,hc⟩
  · constructor
    · rintro ⟨h,hm,hc⟩
      refine ⟨h,?_⟩
      by_cases h₁ : rowRepeats z.2.2=1
      · exact Or.inl h₁
      · have h₂ : rowRepeats z.2.2=2 := by have := hr h; omega
        exact Or.inr ⟨h₂,fun hfit => hc ⟨by omega,hfit⟩⟩
    · rintro ⟨h,h₁|⟨h₂,hc⟩⟩
      · exact ⟨h,by omega,fun hh => by omega⟩
      · exact ⟨h,by omega,fun hh => hc hh.2⟩

private noncomputable def highField {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3) :=
  glueSector (d:=d) (m:=m) f (terminalAmplitude (d:=d) ε f) (fun z => (terminalNonback z ∧ glueOverlap z) ∧ manyRows n z) n
private noncomputable def logField {d m : ℕ} (η ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3) :=
  glueSector (d:=d) (m:=m) f (terminalAmplitude (d:=d) ε f)
    (fun z => (terminalNonback z ∧ glueOverlap z) ∧ ¬manyRows n z ∧ logarithmicRows η n z) n

noncomputable def reducedContactFields {d m : ℕ} (η ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    Fin 4 → Mat d :=
  let a := terminalAmplitude (d:=d) ε f
  ![firstContactFields ε f v 0,firstContactFields ε f v 1,
    glueSector f a (residualGlueMask η 2) 2 v,glueSector f a (residualGlueMask η 0) 0 v]

private noncomputable def resolvedContactFields {d m : ℕ} (η ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    Fin 4 → Mat d := ![highField ε f 2 v,logField η ε f 2 v,highField ε f 0 v,logField η ε f 0 v]

private theorem terminal_split {d m : ℕ} (η ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3) (v : Fin m → Fin d → ℝ) :
    glueFactor d n • glueBranchField ε f n v =
      glueSector f (terminalAmplitude (d:=d) ε f) (residualGlueMask η n) n v + highField ε f n v + logField η ε f n v := by
  rw [←glueSector_terminal]
  ext i j
  simp only [glueSector,highField,logField,Matrix.add_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : manyRows n z <;> by_cases l : logarithmicRows η n z <;> simp [residualGlueMask,h,l]

private theorem reduced_fields_split {d m : ℕ} (η ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    remainingPaidContacts ε f v=(∑ j,reducedContactFields η ε f v j) + ∑ j,resolvedContactFields η ε f v j := by
  have hq := terminal_split η ε f 2 v
  have hc := terminal_split η ε f 0 v
  simp only [glueFactor,show (2:Fin 3)≠0 by decide,ite_false,one_smul] at hq
  simp only [glueFactor,ite_true,contracted_glue_field_sum] at hc
  rw [remaining_contacts_four_fields]
  simp only [Fin.sum_univ_four]
  change firstContactFields ε f v 0+firstContactFields ε f v 1+glueBranchField ε f 2 v+contractedRepresentativeField ε f v=_
  rw [hq,hc]
  change _ = (firstContactFields ε f v 0+firstContactFields ε f v 1+
    glueSector f (terminalAmplitude (d:=d) ε f) (residualGlueMask η 2) 2 v+
    glueSector f (terminalAmplitude (d:=d) ε f) (residualGlueMask η 0) 0 v) +
    (highField ε f 2 v+logField η ε f 2 v+highField ε f 0 v+logField η ε f 0 v)
  ac_rfl

abbrev FieldBudget {d m : ℕ} (η L B : ℝ) (A : (Fin m → Fin d → ℝ) → Mat d) : Prop :=
  gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖A v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2))

private theorem resolved_field_budgets {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4,FieldBudget η L B (fun v => resolvedContactFields (d:=d) (m:=m d) η ε f v j) := by
  filter_upwards [calibrated_quadratic_high_tail hε hu hs fam hη hL hB,
    calibrated_quadratic_log_tail hε hu hs fam hη hL hB,calibrated_contracted_high_tail hε hu hs fam hη hL hB,
    calibrated_contracted_log_tail hε hu hs fam hη.le hL hB] with d hqh hql hch hcl f j
  let a := terminalAmplitude (d:=d) ε f
  have ha t u := terminalAmplitude_sq (d:=d) ε f t u
  fin_cases j
  · exact hqh a _ ha (fun z hz => ⟨hz.1.2,hz.2⟩)
  · apply hql a _ ha
    intro z hz
    exact ⟨⟨hz.1.2,Nat.pos_of_ne_zero (fun hh => hz.1.1.1 (fresh_of_no_repeats z hh hz.1.2.1))⟩,hz.2.2⟩
  · exact hch a _ ha (fun z hz => ⟨hz.1.2,hz.2⟩)
  · exact hcl a _ ha (fun z hz => ⟨⟨hz.1.2,hz.2.2.1⟩,hz.2.2.2⟩)

theorem four_budgets {d m : ℕ} {η L B : ℝ} (F : (Fin m → Fin d → ℝ) → Fin 4 → Mat d)
    (hB : 0< B) (h : ∀ j,FieldBudget η (4*L) (4*B) (fun v => F v j)) :
    FieldBudget η L B (fun v => ∑ j,F v j) := by
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  let E := fun j : Fin 4 => {v : Fin m → Fin d → ℝ | r/(4*L)<‖F v j‖}
  apply (measure_mono (t:=⋃ j,E j) ?_).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans ?_))
  · intro v hv
    by_contra he
    have hg (j : Fin 4) : ‖F v j‖≤ r/(4*L) := le_of_not_gt (fun hh => he (Set.mem_iUnion.mpr ⟨j,hh⟩))
    have ht := (norm_sum_le (s:=Finset.univ) (f:=F v)).trans (Finset.sum_le_sum (fun j _ => hg j))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (ht.trans_eq (by push_cast; ring))
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by push_cast; ring)

/-- The signed difference between the previous and reduced contact fields
meets any fixed share of the critical radius and failure budget. -/
theorem calibrated_reduced_contacts {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖remainingPaidContacts ε f v - ∑ j,reducedContactFields η ε f v j‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  filter_upwards [resolved_field_budgets hε hu hs fam hη (by positivity : 0<4*L) (by positivity : 0<4*B)] with d h f
  simp_rw [reduced_fields_split η ε f,add_sub_cancel_left]
  exact four_budgets _ hB h

/-- The four residual fields and the same later-location estimate suffice
for the low-level task on both calibrated schedules. -/
theorem lowLevelTail_of_reduced_contact_fields {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hfields : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/8192 < ‖reducedContactFields (ε/8) ε f v j‖} ≤
        ENNReal.ofReal (1/(512*(d:ℝ)^2)))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_contact_core_and_later hε hu hs fam _ hlater
  filter_upwards [hfields,calibrated_reduced_contacts hε hu hs fam (by positivity : 0<ε/8)
    (by norm_num : (0:ℝ)<2048) (by norm_num : (0:ℝ)<128)] with d hf he f
  let A := @remainingPaidContacts d (m d) ε f
  let R := fun v : Fin (m d) → Fin d → ℝ => ∑ j,reducedContactFields (ε/8) ε f v j
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  have hs' : FieldBudget (ε/8) 2048 128 R := four_budgets _ (by norm_num) (fun j => by
    simpa only [show (4*2048:ℝ)=8192 by norm_num,show (4*128:ℝ)=512 by norm_num,FieldBudget] using hf j)
  have hsub : {v | r/1024<‖A v‖}⊆{v | r/2048<‖A v-R v‖} ∪ {v | r/2048<‖R v‖} := by
    intro v hv
    by_contra h
    have h' : ¬(r/2048<‖A v-R v‖ ∨ r/2048<‖R v‖) := h
    have ht := (norm_add_le (A v-R v) (R v)).trans (add_le_add (le_of_not_gt (not_or.mp h').1) (le_of_not_gt (not_or.mp h').2))
    rw [sub_add_cancel] at ht
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (ht.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add he hs').trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_final_fields` -/

section

/-! # Signed contact residual after removing the single-root logarithmic sector

The contracted contact field is now supported above its respective cost
cutoff for each of the two remaining possible shared-row counts. The
quadratic field retains its own one-row cutoff. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks

def finalGlueMask {d m : ℕ} {f : DerivationTree →₀ ℝ} (η : ℝ) (q : ℕ) (α : ℝ)
    (z : PairRecord f d m) : Prop :=
  residualGlueMask η 0 z ∧ ¬(rowRepeats z.2.2=1 ∧ glueCostFits q α z)

theorem final_glue_counts {d m : ℕ} {f : DerivationTree →₀ ℝ} (η : ℝ) (q : ℕ) (α : ℝ)
    (z : PairRecord f d m) :
    finalGlueMask η q α z ↔ (terminalNonback z ∧ glueOverlap z) ∧
      ((rowRepeats z.2.2=1 ∧ ¬glueCostFits q α z) ∨ (rowRepeats z.2.2=2 ∧ ¬glueCostFits 4 (1/4) z)) := by
  rw [finalGlueMask,(residual_glue_counts (η:=η) z).2]
  by_cases h : rowRepeats z.2.2=1 <;> simp [h]

noncomputable def singleRootLogField {d m : ℕ} (ε : ℝ) (q : ℕ) (α : ℝ) (f : DerivationTree →₀ ℝ) :=
  glueSector (d:=d) (m:=m) f (terminalAmplitude (d:=d) ε f)
    (fun z => (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q α z) 0

noncomputable def finalContactFields {d m : ℕ} (η ε : ℝ) (q : ℕ) (α : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (j : Fin 4) : Mat d :=
  if j=3 then glueSector f (terminalAmplitude (d:=d) ε f) (finalGlueMask η q α) 0 v else reducedContactFields η ε f v j

theorem reduced_final_contact_field_split {d m : ℕ} (η ε : ℝ) (q : ℕ) (α : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (j : Fin 4) :
    reducedContactFields η ε f v j = finalContactFields η ε q α f v j + if j=3 then singleRootLogField ε q α f v else 0 := by
  by_cases hj : j=3
  · subst j
    simp only [finalContactFields,ite_true]
    change glueSector f _ (residualGlueMask η 0) 0 v=_
    let F := fun z : PairRecord f d m => rowRepeats z.2.2=1 ∧ glueCostFits q α z
    rw [glueSector_partition f _ (residualGlueMask η 0) F,add_comm]
    congr 1
    unfold singleRootLogField
    congr 1
    funext z
    apply propext
    rw [(residual_glue_counts (η:=η) z).2]
    dsimp only [F]
    tauto
  · simp [finalContactFields,hj]

/-- The discarded contribution is the actual signed one-root matrix,
including the finite-dimensional contraction coefficient. -/
theorem reduced_sub_final_contacts {d m : ℕ} (η ε : ℝ) (q : ℕ) (α : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    (∑ j,reducedContactFields η ε f v j)-(∑ j,finalContactFields η ε q α f v j)=singleRootLogField ε q α f v := by
  simp_rw [reduced_final_contact_field_split η ε q α f v,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel_left]

abbrev FinalContactBudget {d m : ℕ} (η L B : ℝ) (A : (Fin m → Fin d → ℝ) → Mat d) := 
  gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖A v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2))

theorem lowLevelTail_of_final_contact_fields_given {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (q : ℕ) (α : ℝ)
    (hlog : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      FinalContactBudget (ε/8) 16384 1024 (singleRootLogField (m:=m d) (d:=d) ε q α f))
    (hfields : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4, FinalContactBudget (ε/8) 16384 1024 (fun v : Fin (m d) → Fin d → ℝ => finalContactFields (ε/8) ε q α f v j))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_reduced_contact_fields hε hu hs fam _ hlater
  filter_upwards [hlog,hfields] with d hlog hf f j
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  let F := fun v : Fin (m d) → Fin d → ℝ => finalContactFields (ε/8) ε q α f v j
  let G := @singleRootLogField d (m d) ε q α f
  have hsub : {v | r/8192<‖reducedContactFields (ε/8) ε f v j‖}⊆{v | r/16384<‖F v‖} ∪ {v | r/16384<‖G v‖} := by
    intro v hv
    by_contra h
    have h' : ¬(r/16384<‖F v‖ ∨ r/16384<‖G v‖) := h
    have hg : ‖if j=3 then G v else 0‖≤‖G v‖ := by split_ifs <;> simp
    have ht := (norm_add_le (F v) (if j=3 then G v else 0)).trans
      (add_le_add (le_of_not_gt (not_or.mp h').1) (hg.trans (le_of_not_gt (not_or.mp h').2)))
    have he := reduced_final_contact_field_split (ε/8) ε q α f v j
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((le_of_eq (congrArg norm he)).trans (ht.trans_eq (by ring)))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hf j) hlog).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The original signed contacts and the final four fields differ by at
most the critical radius times any fixed positive constant, outside an
event of inverse-square probability. -/
theorem calibrated_final_contacts_of_order {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) (q : ℕ) (hq : 16/((3*η/4)/8)<(q:ℝ)) :
    let α := 3*η/4
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖remainingPaidContacts ε f v - ∑ j,finalContactFields η ε q α f v j‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  intro α
  have hL' : 0<2*L := by positivity
  have hB' : 0<2*B := by positivity
  have hlog := calibrated_single_root_log_tail_of_order hε hu hs fam hη hL' hB' q hq
  filter_upwards [calibrated_reduced_contacts hε hu hs fam hη hL' hB',hlog] with d hred hlog f
  let A := @remainingPaidContacts d (m d) ε f
  let R := fun v : Fin (m d) → Fin d → ℝ => ∑ j,reducedContactFields η ε f v j
  let F := fun v : Fin (m d) → Fin d → ℝ => ∑ j,finalContactFields η ε q α f v j
  let G := @singleRootLogField d (m d) ε q α f
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hsub : {v | r/L<‖A v-F v‖}⊆{v | r/(2*L)<‖A v-R v‖} ∪ {v | r/(2*L)<‖G v‖} := by
    intro v hv
    by_contra hn
    have he : ¬(r/(2*L)<‖A v-R v‖ ∨ r/(2*L)<‖G v‖) := hn
    have hid : A v-F v=(A v-R v)+G v := by
      rw [←show R v-F v=G v from reduced_sub_final_contacts η ε q α f v]
      abel
    have ht := (norm_add_le (A v-R v) (G v)).trans (add_le_add (le_of_not_gt (not_or.mp he).1) (le_of_not_gt (not_or.mp he).2))
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((le_of_eq (congrArg norm hid)).trans (ht.trans_eq (by ring)))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hred hlog).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem calibrated_final_contacts {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∃ q : ℕ, 0< q ∧ ∃ α : ℝ, 0<α ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖remainingPaidContacts ε f v - ∑ j,finalContactFields η ε q α f v j‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (16/((3*η/4)/8))
  have hp : 0< q := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<16/((3*η/4)/8)) hq
  exact ⟨q,hp,3*η/4,by positivity,calibrated_final_contacts_of_order hε hu hs fam hη hL hB q hq⟩

/-- Using any prescribed admissible order gives explicit cost cutoffs in
all four signed hypotheses of the original low-level task. -/
theorem lowLevelTail_of_explicit_contact_fields {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (q : ℕ) (hq : 16/((3*(ε/8)/4)/8)<(q:ℝ))
    (hfields : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4, FinalContactBudget (ε/8) 16384 1024 (fun v : Fin (m d) → Fin d → ℝ =>
        finalContactFields (ε/8) ε q (3*(ε/8)/4) f v j))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size :=
  lowLevelTail_of_final_contact_fields_given hε hu hs fam q _ (calibrated_single_root_log_tail_of_order
    hε hu hs fam (by positivity : 0<ε/8) (by norm_num) (by norm_num) q hq) hfields hlater

/-- There are fixed positive logarithmic cutoff parameters for which the
four remaining signed fields and the later frequency estimate imply the
low-level tail. Both one-root glue branches now require only costs above
their respective logarithmic limits. -/
theorem lowLevelTail_of_final_contact_fields {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ q : ℕ, 0< q ∧ ∃ α : ℝ, 0<α ∧ (
      (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4, FinalContactBudget (ε/8) 16384 1024 (fun v : Fin (m d) → Fin d → ℝ => finalContactFields (ε/8) ε q α f v j)) →
    (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) →
    LowLevelTail ε m b (witness hε hu).size) := by
  obtain ⟨q,hq,α,hα,hlog⟩ := calibrated_single_root_log_tail hε hu hs fam (by positivity : 0<ε/8)
    (by norm_num : (0:ℝ)<16384) (by norm_num : (0:ℝ)<1024)
  exact ⟨q,hq,α,hα,lowLevelTail_of_final_contact_fields_given hε hu hs fam q α hlog⟩

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_two_polynomial` -/

section

/-! # Summation of the contracted two-row field over a polynomial cost range

A uniform exact-cost estimate with exponent slack survives summing
the actual signed fields. Any prescribed subset of costs may be retained. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Roadmap.FirstFluctuation (four_budgets FieldBudget)
open private costs_eventually_small from roadmap.critical_glue_full_operator
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks

def twoRowPowerPart {d m : ℕ} {f : DerivationTree →₀ ℝ} (ξ : ℝ) (keep : ℕ → Prop) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=2) ∧ keep (z.1.val.cost+z.2.1.val.cost) ∧ twoRowPowerFits ξ z

theorem two_row_power_sum {d m : ℕ} {f : DerivationTree →₀ ℝ} (ξ : ℝ) (keep : ℕ → Prop)
    (a : f.support → f.support → ℝ) (v : Fin m → Fin d → ℝ) :
    let I := (Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊).filter keep
    glueSector f a (twoRowPowerPart ξ keep) 0 v = ∑ R∈I,glueSector f a (twoRowCost R) 0 v := by
  intro I
  ext i j
  simp only [glueSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let R := z.1.val.cost+z.2.1.val.cost
  have hR : 1≤ R := z.1.val.cost_pos.trans_le (Nat.le_add_right _ _)
  have hm : R∈I ↔ keep R ∧ twoRowPowerFits ξ z := by
    simp only [I,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg d) ξ),hR,true_and,twoRowPowerFits,R,and_comm]
  by_cases h : twoRowPowerPart ξ keep z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem R (hm.mpr h.1.2)]
    · exact (ite_eq_left ⟨⟨h.1.1,rfl⟩,h.2⟩).symm
    · exact fun n _ hn => ite_eq_right (fun ht => hn ht.1.2.symm)
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    apply ite_eq_right
    rintro ⟨⟨hp,he⟩,hpins⟩
    have heR : R=n := he
    exact h ⟨⟨hp,hm.mp (heR ▸ hn)⟩,hpins⟩

theorem two_row_polynomial_of_costs {ε η ξ L B : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hη : 0<η) (hξ : ξ≤η/100) (hL : 0< L) (hB : 0< B)
    (hc : TwoRowPowerCostTail hε hu m b η ξ) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ keep : ℕ → Prop, FinalContactBudget η L B (glueSector (d:=d) (m:=m d) f (terminalAmplitude (d:=d) ε f) (twoRowPowerPart ξ keep) 0) := by
  have h₁ : 0<η/2-ξ := by linarith
  have h₂ : 0<η/4-ξ := by linarith
  have ht (x : ℝ) (hx : 0< x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hc,(ht _ h₁).eventually_ge_atTop L,(ht _ h₂).eventually_ge_atTop B,eventually_ge_atTop (1:ℕ)]
    with d hc hrad hprob hd1 f keep
  let I := (Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊).filter keep
  let a := terminalAmplitude (d:=d) ε f
  let M := fun R => glueSector (d:=d) (m:=m d) f a (twoRowCost R) 0
  let r := (d:ℝ)^(-(1/2:ℝ)+η/2)
  let p := (d:ℝ)^(-2-η/4)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd1
  have hs : (I.card:ℝ)≤(d:ℝ)^ξ := by
    have hI := Finset.card_le_card (Finset.filter_subset (s:=Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊) keep)
    have hh : I.card≤⌊(d:ℝ)^ξ⌋₊ := by simpa only [I,Nat.card_Icc,Nat.add_sub_cancel] using hI
    exact (show (I.card:ℝ)≤⌊(d:ℝ)^ξ⌋₊ by exact_mod_cast hh).trans (Nat.floor_le (by positivity))
  have hsize : (I.card:ℝ)*r≤(d:ℝ)^(-(1/2:ℝ)+η)/L := by
    apply (le_div_iff₀ hL).mpr
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hs (show 0≤ r by dsimp [r]; positivity))
      (show L≤(d:ℝ)^(η/2-ξ) from hrad) hL.le (show 0≤(d:ℝ)^ξ*r by dsimp [r]; positivity)
    apply h.trans_eq
    dsimp only [r]
    rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1; ring
  have hfail : (I.card:ℝ)*p≤1/(B*(d:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hs (show 0≤ p by dsimp [p]; positivity))
      (mul_le_mul_of_nonneg_right (show B≤(d:ℝ)^(η/4-ξ) from hprob) (sq_nonneg _))
      (by positivity) (show 0≤(d:ℝ)^ξ*p by dsimp [p]; positivity)).trans_eq
    dsimp only [p]
    rw [←Real.rpow_ofNat (d:ℝ) 2,←Real.rpow_add hd0,←Real.rpow_add hd0,←Real.rpow_add hd0]
    rw [show ξ+(-2-η/4)+(η/4-ξ+2)=0 by ring,Real.rpow_zero]
  let E := fun R => {v | r<‖M R v‖}
  have hE R (hR : R∈I) : gaussianSample d (m d) (E R)≤ ENNReal.ofReal p := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hR).1
    exact hc R hl ((Nat.le_floor_iff (by positivity)).mp hr)
  apply (measure_mono (t:=⋃ R∈I,E R) ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE).trans ?_))
  · intro v hv
    by_contra hn
    have hg R (hr : R∈I) : ‖M R v‖≤ r := le_of_not_gt (fun he => hn (Set.mem_iUnion.mpr ⟨R,Set.mem_iUnion.mpr ⟨hr,he⟩⟩))
    have he := (norm_sum_le (s:=I) (f:=fun R => M R v)).trans (Finset.sum_le_sum hg)
    rw [Finset.sum_const,nsmul_eq_mul] at he
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((two_row_power_sum ξ keep a v) ▸ he.trans hsize)
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp [p]; positivity),Finset.sum_const,nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal hfail


def polynomialGlueMask {d m : ℕ} {f : DerivationTree →₀ ℝ} (η : ℝ) (q : ℕ) (α ξ : ℝ) (z : PairRecord f d m) : Prop :=
  finalGlueMask η q α z ∧ ¬(rowRepeats z.2.2=2 ∧ twoRowPowerFits ξ z)

/-- Eventually the previous logarithmic bound is subsumed by the power
cutoff. The single-shared-row branch keeps its separate cost condition. -/
theorem polynomial_glue_counts (η : ℝ) (q : ℕ) (α ξ : ℝ) (hξ : 0<ξ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (f : DerivationTree →₀ ℝ) (z : PairRecord f d m),
      polynomialGlueMask η q α ξ z ↔ (terminalNonback z ∧ glueOverlap z) ∧
        ((rowRepeats z.2.2=1 ∧ ¬glueCostFits q α z) ∨ (rowRepeats z.2.2=2 ∧ ¬twoRowPowerFits ξ z)) := by
  filter_upwards [costs_eventually_small (1/4) ξ (by norm_num) hξ 4 (by decide)] with d h m f z
  have he : glueCostFits 4 (1/4) z → twoRowPowerFits ξ z := h _
  rw [polynomialGlueMask,final_glue_counts]
  by_cases h1 : rowRepeats z.2.2=1
  · simp [h1]
  · simp only [h1,false_and,false_or]
    tauto

noncomputable def polynomialContactFields {d m : ℕ} (η ε : ℝ) (q : ℕ) (α ξ : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (j : Fin 4) : Mat d :=
  if j=3 then glueSector f (terminalAmplitude (d:=d) ε f) (polynomialGlueMask η q α ξ) 0 v
    else finalContactFields η ε q α f v j

private def aboveLog (d R : ℕ) : Prop := ¬((64*(4:ℝ))^(4*R)≤(d:ℝ)^(1/4:ℝ))

theorem final_polynomial_contact_split {d m : ℕ} (η ε : ℝ) (q : ℕ) (α ξ : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (j : Fin 4) :
    finalContactFields η ε q α f v j = polynomialContactFields η ε q α ξ f v j +
      if j=3 then glueSector f (terminalAmplitude (d:=d) ε f) (twoRowPowerPart ξ (aboveLog d)) 0 v else 0 := by
  by_cases hj : j=3
  · subst j
    simp only [polynomialContactFields,finalContactFields,ite_true]
    let F := fun z : PairRecord f d m => rowRepeats z.2.2=2 ∧ twoRowPowerFits ξ z
    rw [glueSector_partition f _ (finalGlueMask η q α) F,add_comm]
    congr 1
    congr 1
    funext z
    apply propext
    rw [final_glue_counts]
    dsimp only [F,twoRowPowerPart,aboveLog,glueCostFits]
    by_cases h2 : rowRepeats z.2.2=2
    · simp [h2,and_assoc]
    · simp [h2]
  · simp [polynomialContactFields,hj]

theorem final_sub_polynomial_contacts {d m : ℕ} (η ε : ℝ) (q : ℕ) (α ξ : ℝ)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    (∑ j,finalContactFields η ε q α f v j) - (∑ j,polynomialContactFields η ε q α ξ f v j) =
      glueSector f (terminalAmplitude (d:=d) ε f) (twoRowPowerPart ξ (aboveLog d)) 0 v := by
  simp_rw [final_polynomial_contact_split η ε q α ξ f v,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,add_sub_cancel_left]

/-- Conditional on uniform individual costs, replacing the old four fields
by their polynomial remainder meets every fixed share of the critical
radius and of the inverse-square probability budget. -/
theorem polynomial_contacts_of_costs {ε η ξ L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hξ : ξ≤η/100) (hL : 0< L) (hB : 0< B) (hc : TwoRowPowerCostTail hε hu m b η ξ) :
    ∃ q : ℕ,0< q ∧ ∃ α : ℝ,0<α ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      FinalContactBudget η L B (fun v : Fin (m d) → Fin d → ℝ =>
        remainingPaidContacts ε f v - ∑ j,polynomialContactFields η ε q α ξ f v j) := by
  have hL' : 0<2*L := by positivity
  have hB' : 0<2*B := by positivity
  obtain ⟨q,hq,α,hα,h⟩ := calibrated_final_contacts hε hu hs fam hη hL' hB'
  refine ⟨q,hq,α,hα,?_⟩
  filter_upwards [h,two_row_polynomial_of_costs hε hu hη hξ hL' hB' hc] with d he hp f
  let A := @remainingPaidContacts d (m d) ε f
  let F := fun v : Fin (m d) → Fin d → ℝ => ∑ j,finalContactFields η ε q α f v j
  let G := fun v : Fin (m d) → Fin d → ℝ => ∑ j,polynomialContactFields η ε q α ξ f v j
  let P := glueSector (d:=d) (m:=m d) f (terminalAmplitude (d:=d) ε f) (twoRowPowerPart ξ (aboveLog d)) 0
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hsub : {v | r/L<‖A v-G v‖}⊆{v | r/(2*L)<‖A v-F v‖} ∪ {v | r/(2*L)<‖P v‖} := by
    intro v hv
    by_contra hn
    have hn' : ¬(r/(2*L)<‖A v-F v‖ ∨ r/(2*L)<‖P v‖) := hn
    have hid : A v-G v=(A v-F v)+P v := by
      rw [←show F v-G v=P v from final_sub_polynomial_contacts η ε q α ξ f v]
      abel
    have ht := (norm_add_le (A v-F v) (P v)).trans (add_le_add (le_of_not_gt (not_or.mp hn').1) (le_of_not_gt (not_or.mp hn').2))
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((le_of_eq (congrArg norm hid)).trans (ht.trans_eq (by ring)))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add he (hp (aboveLog d))).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem lowLevelTail_of_polynomial_contact_costs {ε ξ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hξ : ξ≤(ε/8)/100) (hc : TwoRowPowerCostTail hε hu m b (ε/8) ξ) :
    ∃ q : ℕ,0< q ∧ ∃ α : ℝ,0<α ∧ (
      (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
        ∀ j : Fin 4, FinalContactBudget (ε/8) 8192 512 (fun v : Fin (m d) → Fin d → ℝ =>
          polynomialContactFields (ε/8) ε q α ξ f v j)) →
      (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
        ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
          {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
            ENNReal.ofReal (1/(16*(d:ℝ)^2))) →
      LowLevelTail ε m b (witness hε hu).size) := by
  obtain ⟨q,hq,α,hα,h⟩ := polynomial_contacts_of_costs hε hu hs fam (by positivity : 0<ε/8) hξ
    (by norm_num : (0:ℝ)<2048) (by norm_num : (0:ℝ)<128) hc
  refine ⟨q,hq,α,hα,?_⟩
  intro hfields hlater
  apply lowLevelTail_of_contact_core_and_later hε hu hs fam _ hlater
  filter_upwards [hfields,h] with d hf he f
  let A := @remainingPaidContacts d (m d) ε f
  let R := fun v : Fin (m d) → Fin d → ℝ => ∑ j,polynomialContactFields (ε/8) ε q α ξ f v j
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  have hs' : FieldBudget (ε/8) 2048 128 R := four_budgets _ (by norm_num) (fun j => by
    simpa only [show (4*2048:ℝ)=8192 by norm_num,show (4*128:ℝ)=512 by norm_num,FieldBudget] using hf j)
  have hsub : {v | r/1024<‖A v‖}⊆{v | r/2048<‖A v-R v‖} ∪ {v | r/2048<‖R v‖} := by
    intro v hv
    by_contra h
    have h' : ¬(r/2048<‖A v-R v‖ ∨ r/2048<‖R v‖) := h
    have ht := (norm_add_le (A v-R v) (R v)).trans (add_le_add (le_of_not_gt (not_or.mp h').1) (le_of_not_gt (not_or.mp h').2))
    rw [sub_add_cancel] at ht
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (ht.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add he hs').trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_polynomial_fields` -/

section

/-! # Two-shared-row contracted contacts through polynomial tree cost

In the low-level task the explicit cutoff is the total tree cost at most
`d^(ε/800)`. The old single-shared-row cost conditions still apply. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks

/-- The actual signed two-row sector below the polynomial cutoff satisfies
the critical tail bound. The choice of retained total costs is arbitrary. -/
theorem calibrated_two_row_polynomial_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ keep : ℕ → Prop, FinalContactBudget η L B (glueSector (d:=d) (m:=m d) f (terminalAmplitude (d:=d) ε f)
        (twoRowPowerPart (min (η/100) (1/100:ℝ)) keep) 0) :=
  two_row_polynomial_of_costs hε hu hη (min_le_left _ _) hL hB (calibrated_two_row_power_cost_tail hε hu hs fam hη)

theorem calibrated_polynomial_contacts {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∃ q : ℕ,0< q ∧ ∃ α : ℝ,0<α ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      FinalContactBudget η L B (fun v : Fin (m d) → Fin d → ℝ =>
        remainingPaidContacts ε f v - ∑ j,polynomialContactFields η ε q α (min (η/100) (1/100:ℝ)) f v j) :=
  polynomial_contacts_of_costs hε hu hs fam hη (min_le_left _ _) hL hB (calibrated_two_row_power_cost_tail hε hu hs fam hη)

theorem lowLevelTail_of_polynomial_contact_fields {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    :
    ∃ q : ℕ,0< q ∧ ∃ α : ℝ,0<α ∧ (
      (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
        ∀ j : Fin 4, FinalContactBudget (ε/8) 8192 512 (fun v : Fin (m d) → Fin d → ℝ =>
          polynomialContactFields (ε/8) ε q α (ε/800) f v j)) →
      (∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
        ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
          {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
            ENNReal.ofReal (1/(16*(d:ℝ)^2))) →
      LowLevelTail ε m b (witness hε hu).size) := by
  have hcut : min ((ε/8)/100) (1/100:ℝ)=ε/800 := by
    rw [min_eq_left (by linarith)]
    ring
  have hc := calibrated_two_row_power_cost_tail hε hu hs fam (by positivity : 0<ε/8)
  rw [hcut] at hc
  exact lowLevelTail_of_polynomial_contact_costs hε hu hs fam (by linarith : ε/800≤(ε/8)/100) hc

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_two_full_decay` -/

section

/-! # Polynomial operator decay for the full two-shared-row branch

The large-cost estimate complements the critical-radius polynomial
sector estimate. Together they give a vanishing operator norm on the
whole two-row matrix with inverse-square exceptional probability. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

theorem calibrated_contracted_two_above_power {ε ξ B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hB : 0< B) :
    ∃ K : ℝ,0< K ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ 2≤ rowRepeats z.2.2 ∧ ¬twoRowPowerFits ξ z) →
      gaussianSample d (m d) {v | K/(d:ℝ)^(ξ/2)<‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨K,hK,h⟩ := calibrated_contracted_two_large_cost_tail hε hu hs fam hB
  refine ⟨K*Real.sqrt 2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with d he hd f a P ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hT (z : PairRecord f d (m d)) (hz : P z) : (d:ℝ)^ξ/2 ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) := by
    have hh := lt_of_not_ge (hp z hz).2.2
    change (d:ℝ)^ξ<((z.1.val.cost+z.2.1.val.cost:ℕ):ℝ) at hh
    rw [Nat.cast_add] at hh
    linarith only [hh,le_max_left (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ),le_max_right (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)]
  have hh := he ((d:ℝ)^ξ/2) a P (by positivity) ha (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1,hT z hz⟩)
  have heq : Real.sqrt ((d:ℝ)^ξ)=(d:ℝ)^(ξ/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd0.le]
    congr 1;ring
  simpa only [Real.sqrt_div (Real.rpow_nonneg hd0.le ξ),heq,div_div_eq_mul_div] using hh

/-- The norm of the full signed two-row contraction is at most a constant
times `d^(-ε/1600)` outside an event of inverse-square probability. -/
theorem calibrated_contracted_two_full_decay {ε B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hB : 0< B) :
    ∃ K : ℝ,0< K ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | K/(d:ℝ)^(ε/1600)<
        ‖glueSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=2) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  have hB' : 0<2*B := by positivity
  obtain ⟨K,hK,hhi⟩ := calibrated_contracted_two_above_power (ξ:=ε/800) hε hu hs fam hB'
  refine ⟨1+K,by positivity,?_⟩
  filter_upwards [hhi,calibrated_two_row_polynomial_tail hε hu hs fam (by positivity : 0<ε/8) (by norm_num : (0:ℝ)<1) hB',
    eventually_ge_atTop (1:ℕ)] with d hhi hlo hd f
  let M := fun z : PairRecord f d (m d) => terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=2
  let a := terminalAmplitude (d:=d) ε f
  let F := glueSector f a M 0
  let G := glueSector (m:=m d) f a (twoRowPowerPart (d:=d) (ε/800) (fun _ => True)) 0
  let H := glueSector f a (fun z => M z ∧ ¬twoRowPowerFits (ε/800) z) 0
  let r := (d:ℝ)^(ε/1600)
  let t := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have ht : t≤1/r := by
    change (d:ℝ)^(-(1/2:ℝ)+ε/8)≤1/(d:ℝ)^(ε/1600)
    rw [one_div ((d:ℝ)^(ε/1600)),←Real.rpow_neg (Nat.cast_nonneg d) (ε/1600)]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    linarith
  have hsum (v) : F v=G v+H v := by
    have heq : (fun z : PairRecord f d (m d) => M z ∧ twoRowPowerFits (ε/800) z) =
        twoRowPowerPart (ε/800) (fun _ => True) := by funext z; simp only [M,twoRowPowerPart,true_and]
    simpa only [heq] using glueSector_partition f a M (twoRowPowerFits (ε/800)) 0 v
  have hL : gaussianSample d (m d) {v | t<‖G v‖}≤ ENNReal.ofReal (1/(2*B*(d:ℝ)^2)) := by
    have hc := hlo (fun _ => True)
    change gaussianSample d (m d) {v | t/1<‖glueSector f a (twoRowPowerPart (min ((ε/8)/100) (1/100:ℝ)) (fun _ => True)) 0 v‖}≤_ at hc
    rw [div_one,min_eq_left (by linarith : (ε/8)/100≤(1/100:ℝ)),show (ε/8)/100=ε/800 by ring] at hc
    exact hc
  have hH : gaussianSample d (m d) {v | K/r<‖H v‖}≤ ENNReal.ofReal (1/(2*B*(d:ℝ)^2)) := by
    simpa only [show (ε/800)/2=ε/1600 by ring] using hhi a _ (terminalAmplitude_sq ε f)
      (fun z (hz : M z ∧ ¬twoRowPowerFits (ε/800) z) => ⟨hz.1.2.1,hz.1.2.2.ge,hz.2⟩)
  apply (measure_mono (t:={v | t<‖G v‖}∪{v | K/r<‖H v‖}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hL hH).trans ?_))
  · intro v hv
    by_contra hn
    have hn' : ¬(t<‖G v‖ ∨ K/r<‖H v‖) := hn
    have hh := (norm_add_le (G v) (H v)).trans (add_le_add ((le_of_not_gt (not_or.mp hn').1).trans ht) (le_of_not_gt (not_or.mp hn').2))
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((le_of_eq (congrArg norm (hsum v))).trans (hh.trans_eq (by ring)))
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end
