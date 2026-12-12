import graph.offdiag.gram.two.trace_flat_open_clean_chart
import graph.multi.walk.two.walk_other_no_leading
import graph.offdiag.gram.two.trace_flat_distinct_clean_native
import graph.offdiag.gram.two.trace_flat_original_crossing_count
import Mathlib.Data.Fintype.CardEmbedding
import graph.stationary.open_clean_row_fibers
import graph.stationary.open_clean_no_leading_iff
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.open.other_no_leading
import graph.multi.walk.gap_no_leading

/-!
# Trace flat open clean labels

This module collects the following parts, each in its own section:

- `trace_flat_distinct_selected_labels`
- `trace_flat_open_clean_labels`
-/

/-! ## `trace_flat_distinct_selected_labels` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctSelected
open InitialWrapHermite
open SchurSourcePhysical.TwoWalk (setLengths)
variable {n k d m : ℕ}
section Primitive
variable (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b  ≠  c)
  (e : Fin n) (f : Fin k) (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P)

noncomputable def insertedRaw : NativeRaw (setLengths l b c (n+1) (k+1)) :=
  rawChart l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

theorem clean_chartProper_iff
    (X : ChartLabels l b c (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m) :
    ChartProper l b c (n+1) (k+1) _ X.2  ↔ 
      ChartProper l b c n k P
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree l b c)
          (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥
          e f side π P hP X).old.2 ∧
      Function.Injective
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree l b c)
          (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥
          e f side π P hP X).freshCircle := by
  let Y := StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree l b c)
    (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥ e f side π P hP X
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  have hs (a : SourceCircle) :
      Y.old.2 (Quotient.mk _ (.inl (.inl a))) =
        X.2 (Quotient.mk _ (.inl (.inl a))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle (retainedDegree l b c)
      (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥
      e f side π P hP X (.inl (.inl a))
  have ho (a : StationaryTwoWalkSource.Edge n k) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (a,u))) =
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inl a),u))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle (retainedDegree l b c)
      (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥
      e f side π P hP X (.inr (a,u))
  have hn (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u)) =
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr j),u))) :=
    StationaryTwoWalkSource.cleanLabels_new_circle (retainedDegree l b c)
      (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥
      e f side π P hP X j u
  change ChartProper l b c (n+1) (k+1) _ X.2  ↔ 
    ChartProper l b c n k P Y.old.2 ∧ Function.Injective Y.freshCircle
  constructor
  · rintro ⟨hS,hG⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a he
      exact hS a ((hs (a,0)).symm.trans (he.trans (hs (a,1))))
    · intro a he
      exact hG (StationaryTwoWalkSource.edgeEquiv p q (.inl a))
        ((ho a 0).symm.trans (he.trans (ho a 1)))
    · intro u v he
      have hh : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u)) =
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := he
      have hx := (hn 0 u).symm.trans (hh.trans (hn 0 v))
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hG (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx)
      · exact False.elim (hG (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx.symm)
      · rfl
  · rintro ⟨⟨hS,hG⟩,hF⟩
    constructor
    · intro a he
      exact hS a ((hs (a,0)).trans (he.trans (hs (a,1)).symm))
    · intro a he
      obtain ⟨z,rfl⟩ := (StationaryTwoWalkSource.edgeEquiv p q).surjective a
      cases z with
      | inl a => exact hG a ((ho a 0).trans (he.trans (ho a 1).symm))
      | inr j =>
        have hh := hF ((hn j 0).trans (he.trans (hn j 1).symm))
        fin_cases j
        · change (0 : Fin 2) = 1 at hh
          norm_num at hh
        · change π.symm 0 = π.symm 1 at hh
          have h01 := π.symm.injective hh
          norm_num at h01

noncomputable def cleanProperDataEquiv :
    {Y : StationaryTwoWalkSource.CleanNumericalLabels (retainedDegree l b c)
      (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥ n k P d m //
      ChartProper l b c n k P Y.old.2 ∧ Function.Injective Y.freshCircle} ≃
      {Y : ChartLabels l b c n k P d m // ChartProper l b c n k P Y.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun Y := ⟨⟨Y.1.val,Y.2.1,Y.2.2⟩,Y.1.property,Y.2.2.injective⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryTwoWalkSource.CleanNumericalLabels.ext <;> rfl
  right_inv Y := rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels l b c (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m //
      ChartProper l b c (n+1) (k+1) _ X.2} ≃
      {X : ChartLabels l b c n k P d m // ChartProper l b c n k P X.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree l b c)
      (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥ e f side π P hP)
    (clean_chartProper_iff l b c e f side π P hP)).trans
      (cleanProperDataEquiv l b c P)

/-- The actual source/target order is b,c, including b=1,c=0. -/
noncomputable def cleanNumericLabelProductEquiv :
    ProperNumericLabels (setLengths l b c (n+1) (k+1))
      (insertedRaw l b c hbc e f side π P) d m ≃
    ProperNumericLabels (setLengths l b c n k)
      (rawChart l b c hbc n k P) d m × (Fin m × (Fin 2 ↪ Fin d)) :=
  (properNumericalLabelsChart l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).trans
    ((cleanChartLabelProductEquiv l b c e f side π P hP).trans
      (Equiv.prodCongr (properNumericalLabelsChart l b c hbc n k P).symm (Equiv.refl _)))

theorem cleanNumericLabelProduct_card
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    Nat.card (ProperNumericLabels (setLengths l b c (n+1) (k+1))
      (insertedRaw l b c hbc e f side π P) d m) =
    Nat.card (ProperNumericLabels (setLengths l b c n k)
      (rawChart l b c hbc n k P) d m) * (m*d.descFactorial 2) := by
  have hf : Nat.card (Fin m × (Fin 2 ↪ Fin d)) = m*d.descFactorial 2 := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.card_congr (cleanNumericLabelProductEquiv l b c hbc e f side π P hP)).trans
    ((Nat.card_prod _ _).trans (congrArg
      (fun a => Nat.card (ProperNumericLabels (setLengths l b c n k)
        (rawChart l b c hbc n k P) d m)*a) hf))

/-- This is a full inverse, so every arbitrary signed old-label kernel is
reindexed before any absolute value. Zero fresh fibers remain zero. -/
noncomputable local instance selectedDistinct78ProperFintype
    (L : Fin 2  →  ℕ) (Q : NativeRaw L) (d m : ℕ) :
    Fintype (ProperNumericLabels L Q d m) := Fintype.ofFinite _

theorem cleanNumericLabelProduct_sum
    (W : ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m  →  ℝ) :
    (∑X : ProperNumericLabels (setLengths l b c (n+1) (k+1))
      (insertedRaw l b c hbc e f side π P) d m,
      W (cleanNumericLabelProductEquiv l b c hbc e f side π P hP X).1) =
    ((m : ℝ)*(d.descFactorial 2 : ℝ)) *
      ∑Y : ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m,W Y := by
  let E := cleanNumericLabelProductEquiv l b c hbc e f side π P hP (d:=d) (m:=m)
  calc
    _ = ∑Y : ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m ×
        (Fin m × (Fin 2 ↪ Fin d)),W Y.1 := E.sum_comp (fun Y => W Y.1)
    _ = ∑Y : ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m,
        ∑_z : Fin m × (Fin 2 ↪ Fin d),W Y := by rw [Fintype.sum_prod_type]
    _ = ∑Y : ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m,
        ((m : ℝ)*(d.descFactorial 2 : ℝ))*W Y := by
      apply Finset.sum_congr rfl
      intro Y _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_embedding_eq,nsmul_eq_mul,Nat.cast_mul]
    _ = _ := by rw [Finset.mul_sum]


/-- The primitive used by the actual multi-walk writer, not a supplied
raw equivalence. Both selected path orientations are retained. -/
theorem insertedRaw_eq_actualWriter :
    insertedRaw l b c hbc e f side π P =
      MultiWalkSource.TwoWalk.rawInsert sourceDegree l b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
        (rawChart l b c hbc n k P) := by
  change rawChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) =
    rawChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
        ((rawChart l b c hbc n k).symm (rawChart l b c hbc n k P)))
  rw [Equiv.symm_apply_apply]

/-- The SAME original held source pair survives in both directions. -/
theorem insertedRaw_source_mate_iff (a a' : SourceFactor) :
    (insertedRaw l b c hbc e f side π P).val
        (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLengths l b c (n+1) (k+1))) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩  ↔ 
      (rawChart l b c hbc n k P).val
        (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLengths l b c n k)) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩ := by
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  let za : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k) :=
    ⟨.inl (.inl a),⟨0,by change 0<1;omega⟩⟩
  let za' : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k) :=
    ⟨.inl (.inl a'),⟨0,by change 0<1;omega⟩⟩
  let H := fun z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k) =>
    slotChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree l b c) p q (.inl z))
  have hi : Function.Injective H := by
    intro z w he
    exact Sum.inl.inj ((StationaryTwoWalkSource.slotEquiv (retainedDegree l b c) p q).injective
      ((slotChart l b c hbc (n+1) (k+1)).injective he))
  have hs (x : SourceFactor) : H ⟨.inl (.inl x),⟨0,by change 0<1;omega⟩⟩ = ⟨.inl x,⟨0,by change 0<1;omega⟩⟩ := by
    exact (congrArg (slotChart l b c hbc (n+1) (k+1))
      (StationaryTwoWalkSource.slotEquiv_source (retainedDegree l b c) p q (.inl x)
        ⟨0,by change 0<1;omega⟩)).trans
      (MultiWalkSource.TwoWalk.slotEquiv_source sourceDegree l b c hbc (n+1) (k+1)
        x ⟨0,by change 0<1;omega⟩)
  have hm (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
      (insertedRaw l b c hbc e f side π P).val (H z) = H (P.val z) := by
    change (rawChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c) p q side π P)).val
      (slotChart l b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv (retainedDegree l b c) p q (.inl z))) = _
    rw [rawChart_mate,StationaryTwoWalkSource.rawInsert_old]
  have hu : (insertedRaw l b c hbc e f side π P).val
      (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLengths l b c (n+1) (k+1))) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩  ↔ 
      P.val za = za' := by
    constructor
    · intro h
      apply hi
      exact (hm za).symm.trans
        ((congrArg (insertedRaw l b c hbc e f side π P).val (hs a)).trans
          (h.trans (hs a').symm))
    · intro h
      exact (congrArg (insertedRaw l b c hbc e f side π P).val (hs a).symm).trans
        ((hm za).trans ((congrArg H h).trans (hs a')))
  have ho : (rawChart l b c hbc n k P).val
      (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLengths l b c n k)) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩  ↔  P.val za = za' := by
    have ha : slotChart l b c hbc n k za=⟨.inl a,⟨0,by change 0<1;omega⟩⟩ :=
      MultiWalkSource.TwoWalk.slotEquiv_source sourceDegree l b c hbc n k a
        ⟨0,by change 0<1;omega⟩
    have ha' : slotChart l b c hbc n k za'=⟨.inl a',⟨0,by change 0<1;omega⟩⟩ :=
      MultiWalkSource.TwoWalk.slotEquiv_source sourceDegree l b c hbc n k a'
        ⟨0,by change 0<1;omega⟩
    have hmate := rawChart_mate l b c hbc n k P za
    constructor
    · intro h
      apply (slotChart l b c hbc n k).injective
      exact hmate.symm.trans
        ((congrArg (rawChart l b c hbc n k P).val ha).trans (h.trans ha'.symm))
    · intro h
      exact (congrArg (rawChart l b c hbc n k P).val ha.symm).trans
        (hmate.trans ((congrArg (slotChart l b c hbc n k) h).trans ha'))
  exact hu.trans ho.symm

/-- The checked generic selected-copy interval theorem supplies both
copies. No third copy is hidden by a two-copy convention. -/
theorem clean_allNoLeading_iff
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    MultiWalkSource.AllNoLeading sourceDegree (setLengths l b c (n+1) (k+1))
      (insertedRaw l b c hbc e f side π P)  ↔ 
      MultiWalkSource.AllNoLeading sourceDegree (setLengths l b c n k)
        (rawChart l b c hbc n k P) := by
  have hb := MultiWalkSource.TwoWalk.clean_left_noLeadingWalk_iff
    sourceDegree l b c hbc e f side π P hP
  have hc := MultiWalkSource.TwoWalk.clean_right_noLeadingWalk_iff
    sourceDegree l b c hbc e f side π P hP
  have he (a : Fin 2) : a = b ∨ a = c := by
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      apply Fin.ext
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      omega
  constructor
  · intro h a
    rcases he a with ha | ha
    · subst a
      exact hb.mp (h b)
    · subst a
      exact hc.mp (h c)
  · intro h a
    rcases he a with ha | ha
    · subst a
      exact hb.mpr (h b)
    · subst a
      exact hc.mpr (h c)

/-- Four fresh original-copy crossing slots, independently of π and of
which selected path happens to be original copy zero. -/
theorem insertedRaw_originalCrossingCount :
    MultiWalkSource.twoTraceCrossingCount (fun a : SourceFactor => a.1)
      (setLengths l b c (n+1) (k+1)) (insertedRaw l b c hbc e f side π P) =
    MultiWalkSource.twoTraceCrossingCount (fun a : SourceFactor => a.1)
      (setLengths l b c n k) (rawChart l b c hbc n k P) + 4 := by
  rw [insertedRaw_eq_actualWriter]
  exact MultiWalkSource.twoTraceCrossingCount_distinct (fun a : SourceFactor => a.1)
    l b c hbc _ _ side π (rawChart l b c hbc n k P)

theorem insertedRaw_actualA
    (eUp : ∀a,Fin (setLengths l b c (n+1) (k+1) a+1))
    (eOld : ∀a,Fin (setLengths l b c n k a+1)) :
    leftCrossingCount (FlatTwoPath.rawSumChart (setLengths l b c (n+1) (k+1)) eUp
      (insertedRaw l b c hbc e f side π P)) =
    leftCrossingCount (FlatTwoPath.rawSumChart (setLengths l b c n k) eOld
      (rawChart l b c hbc n k P)) + 4 := by
  rw [actualA_rawSumChart,actualA_rawSumChart,insertedRaw_originalCrossingCount]

end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctSelected

end

/-! ## `trace_flat_open_clean_labels` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.OpenClean
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other openCleanSelectedOriginalEdge)
variable {n d m : ℕ}

section Primitive
variable (l : Fin 2  →  ℕ) (b : Fin 2) (B : FiniteOpenDoubleGap.Boundary n)
  (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree l b) B P)

noncomputable def insertedRaw : NativeRaw (setLength l b (n+2)) :=
  rawChart l b (n+2) (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P)

theorem clean_chartProper_iff
    (X : ChartLabels l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P) d m) :
    ChartProper l b (n+2) _ X.2  ↔ 
      ChartProper l b n P
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree l b)
          (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X).old.2 ∧
      Function.Injective
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree l b)
          (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X).freshCircle := by
  let Y := StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X
  have hr (c : RetainedCircle l b) :
      Y.old.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle (retainedDegree l b)
      (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X (.inl c)
  have ho (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle (retainedDegree l b)
      (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X (.inr (e,u))
  have hn (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr j),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_new_circle (retainedDegree l b)
      (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP X j u
  change ChartProper l b (n+2) _ X.2  ↔  ChartProper l b n P Y.old.2 ∧ Function.Injective Y.freshCircle
  constructor
  · rintro ⟨⟨hS,hO⟩,hG⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro a he
      exact hS a ((hr (.inl (a,0))).symm.trans (he.trans (hr (.inl (a,1)))))
    · intro c e he
      exact hO c e ((hr (.inr ⟨c,(e,0)⟩)).symm.trans (he.trans (hr (.inr ⟨c,(e,1)⟩))))
    · intro e he
      exact hG (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e))
        ((ho e 0).symm.trans (he.trans (ho e 1)))
    · intro u v he
      have hh : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := he
      have hx := (hn 0 u).symm.trans (hh.trans (hn 0 v))
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hG (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) hx)
      · exact False.elim (hG (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) hx.symm)
      · rfl
  · rintro ⟨⟨⟨hS,hO⟩,hG⟩,hF⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a he
      exact hS a ((hr (.inl (a,0))).trans (he.trans (hr (.inl (a,1))).symm))
    · intro c e he
      exact hO c e ((hr (.inr ⟨c,(e,0)⟩)).trans (he.trans (hr (.inr ⟨c,(e,1)⟩)).symm))
    · intro e he
      obtain ⟨z,rfl⟩ := (FiniteOpenDoubleGap.edgeEquiv B.layout).surjective e
      cases z with
      | inl e => exact hG e ((ho e 0).trans (he.trans (ho e 1).symm))
      | inr j =>
        have hh := hF ((hn j 0).trans (he.trans (hn j 1).symm))
        fin_cases j
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01 := π.symm.injective hh
          norm_num at h01

noncomputable def cleanProperDataEquiv :
    {Y : StationaryGramSource.OpenClean.CleanNumericalLabels (retainedDegree l b)
      (retainedAttachment l b) (retainedFactorCircle l b) ⊥ n P d m //
      ChartProper l b n P Y.old.2 ∧ Function.Injective Y.freshCircle} ≃
      {Y : ChartLabels l b n P d m // ChartProper l b n P Y.2} × (Fin m × (Fin 2 ↪ Fin d)) where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun Y := ⟨⟨Y.1.val,Y.2.1,Y.2.2⟩,Y.1.property,Y.2.2.injective⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryGramSource.OpenClean.CleanNumericalLabels.ext <;> rfl
  right_inv Y := rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P) d m //
      ChartProper l b (n+2) _ X.2} ≃
      {Y : ChartLabels l b n P d m // ChartProper l b n P Y.2} × (Fin m × (Fin 2 ↪ Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree l b)
      (retainedAttachment l b) (retainedFactorCircle l b) ⊥ B π P hP)
    (clean_chartProper_iff l b B π P hP)).trans (cleanProperDataEquiv l b P)

/-- The TRUE same-copy OPEN numerical product, for either original copy. -/
noncomputable def cleanNumericLabelProductEquiv :
    ProperNumericLabels (setLength l b (n+2)) (insertedRaw l b B π P) d m ≃
      ProperNumericLabels (setLength l b n) (rawChart l b n P) d m × (Fin m × (Fin 2 ↪ Fin d)) :=
  (properNumericalLabelsChart l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P)).trans
      ((cleanChartLabelProductEquiv l b B π P hP).trans
        (Equiv.prodCongr (properNumericalLabelsChart l b n P).symm (Equiv.refl _)))

/-- Exact original two-cycle labels, using actual protected edge addresses. -/
noncomputable def cleanActualNumericLabelProductEquiv
    (eUp : ∀c,Fin (setLength l b (n+2) c+1))
    (eOld : ∀c,Fin (setLength l b n c+1)) :
    TwoTraceLeading.NumericLabels
      (FlatTwoPath.rawSumChart (setLength l b (n+2)) eUp (insertedRaw l b B π P)) d m ≃
      TwoTraceLeading.NumericLabels
        (FlatTwoPath.rawSumChart (setLength l b n) eOld (rawChart l b n P)) d m ×
          (Fin m × (Fin 2 ↪ Fin d)) :=
  (FlatTwoPath.properNumericLabelsEquiv (setLength l b (n+2)) eUp (insertedRaw l b B π P)).trans
    ((cleanNumericLabelProductEquiv l b B π P hP).trans
      (Equiv.prodCongr (FlatTwoPath.properNumericLabelsEquiv (setLength l b n) eOld
        (rawChart l b n P)).symm (Equiv.refl _)))

theorem cleanNumericLabelProduct_card
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree l b) B P) :
    Nat.card (ProperNumericLabels (setLength l b (n+2)) (insertedRaw l b B π P) d m)=
      Nat.card (ProperNumericLabels (setLength l b n) (rawChart l b n P) d m) * (m*d.descFactorial 2) := by
  have hf : Nat.card (Fin m × (Fin 2 ↪ Fin d))=m*d.descFactorial 2 := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.card_congr (cleanNumericLabelProductEquiv l b B π P hP)).trans
    ((Nat.card_prod _ _).trans (congrArg (fun c => Nat.card (ProperNumericLabels (setLength l b n) (rawChart l b n P) d m)*c) hf))

noncomputable local instance openClean77ProperFintype (L : Fin 2  →  ℕ) (Q : NativeRaw L) (d m : ℕ) :
    Fintype (ProperNumericLabels L Q d m) := Fintype.ofFinite _

/-- Complete signed old-kernel sum; no absolute value or independence oracle. -/
theorem cleanNumericLabelProduct_sum
    (W : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m  →  ℝ) :
    (∑X : ProperNumericLabels (setLength l b (n+2)) (insertedRaw l b B π P) d m,
      W (cleanNumericLabelProductEquiv l b B π P hP X).1)=
        ((m : ℝ)*(d.descFactorial 2 : ℝ))*
          ∑Y : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m,W Y := by
  let E := cleanNumericLabelProductEquiv l b B π P hP (d:=d) (m:=m)
  calc
    _ = ∑Y : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m ×
        (Fin m × (Fin 2 ↪ Fin d)),W Y.1 := E.sum_comp (fun Y => W Y.1)
    _ = ∑Y : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m,
        ∑_z : Fin m × (Fin 2 ↪ Fin d),W Y := by rw [Fintype.sum_prod_type]
    _ = ∑Y : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m,
        ((m : ℝ)*(d.descFactorial 2 : ℝ))*W Y := by
      apply Finset.sum_congr rfl
      intro Y _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_embedding_eq,nsmul_eq_mul,Nat.cast_mul]
    _ = _ := by rw [Finset.mul_sum]
/-- Every protected original source mate is retained in the old summand.
In particular the original held crossing cannot disappear at erasure. -/
theorem insertedRaw_source_mate_iff (a c : SourceFactor) :
    (insertedRaw l b B π P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength l b (n+2)))=⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔ 
      (rawChart l b n P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength l b n))=⟨.inl c,⟨0,by change 0<1;omega⟩⟩ := by
  let za : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) := ⟨.inl (.inl a),⟨0,by change 0<1;omega⟩⟩
  let zc : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) := ⟨.inl (.inl c),⟨0,by change 0<1;omega⟩⟩
  let H := fun z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) =>
    slotChart l b (n+2) (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree l b) B.layout (.inl z))
  have hi : Function.Injective H := by
    intro z w h
    exact Sum.inl.inj ((StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree l b) B.layout).injective
      ((slotChart l b (n+2)).injective h))
  have hs (x : SourceFactor) : H ⟨.inl (.inl x),⟨0,by change 0<1;omega⟩⟩=⟨.inl x,⟨0,by change 0<1;omega⟩⟩ := by
    exact (congrArg (slotChart l b (n+2))
      (StationaryGramSource.OpenClean.cleanSlotEquiv_source (retainedDegree l b) B.layout (.inl x)
        ⟨0,by change 0<1;omega⟩)).trans
      (slotChart_source l b (n+2) x ⟨0,by change 0<1;omega⟩)
  have hm (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
      (insertedRaw l b B π P).val (H z)=H (P.val z) := by
    change (rawChart l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P)).val
        (slotChart l b (n+2)
          (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree l b) B.layout (.inl z)))=_
    rw [rawChart_mate,StationaryGramSource.OpenClean.cleanRawInsert_old]
  have hu : (insertedRaw l b B π P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength l b (n+2)))=
      ⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔  P.val za=zc := by
    constructor
    · intro h
      apply hi
      exact (hm za).symm.trans
        ((congrArg (insertedRaw l b B π P).val (hs a)).trans (h.trans (hs c).symm))
    · intro h
      exact (congrArg (insertedRaw l b B π P).val (hs a).symm).trans
        ((hm za).trans ((congrArg H h).trans (hs c)))
  have ho : (rawChart l b n P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength l b n))=
      ⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔  P.val za=zc := by
    have ha : slotChart l b n za=⟨.inl a,⟨0,by change 0<1;omega⟩⟩ :=
      slotChart_source l b n a ⟨0,by change 0<1;omega⟩
    have hc : slotChart l b n zc=⟨.inl c,⟨0,by change 0<1;omega⟩⟩ :=
      slotChart_source l b n c ⟨0,by change 0<1;omega⟩
    have hmate := rawChart_mate l b n P za
    constructor
    · intro h
      apply (slotChart l b n).injective
      exact hmate.symm.trans
        ((congrArg (rawChart l b n P).val ha).trans (h.trans hc.symm))
    · intro h
      exact (congrArg (rawChart l b n P).val ha.symm).trans
        (hmate.trans ((congrArg (slotChart l b n) h).trans hc))
  exact hu.trans ho.symm

/-- The native selected GramProper certificate comes from the SAME actual
proper numerical labels; it is not an extra domain oracle. -/
theorem gramProper_of_properNumeric
    (X : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree l b)
      (retainedFactorCircle l b) ⊥ P :=
  StationaryGramSource.LeadingInterval.gramProper_of_label_distinct (retainedDegree l b)
    (retainedFactorCircle l b) ⊥ P
    (properNumericalLabelsChart l b n P X).val.2
    (properNumericalLabelsChart l b n P X).property.2

/-- The literal writer used by the intrinsic MultiWalk clean codec. -/
theorem insertedRaw_eq_actualWriter :
    insertedRaw l b B π P=MultiWalkSource.OpenClean.rawInsert sourceDegree l b
      B.layout B.side π (rawChart l b n P) := by
  change rawChart l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P)=
    rawChart l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π
        ((rawChart l b n).symm (rawChart l b n P)))
  rw [Equiv.symm_apply_apply]

/-- Both source/response H1 original copy addresses are used. A same-copy
OPEN unit adds ZERO original cross-copy pairs, independently of π. -/
theorem insertedRaw_originalCrossingCount :
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1)
      (setLength l b (n+2)) (insertedRaw l b B π P)=
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1)
      (setLength l b n) (rawChart l b n P) := by
  rw [insertedRaw_eq_actualWriter]
  exact MultiWalkSource.twoTraceCrossingCount_open (fun f : SourceFactor => f.1)
    l b B.layout B.side π (rawChart l b n P)

/-- Actual original two-word crossing multiplicity, independent of the
canonical protected-edge chart choices on either side. -/
theorem insertedRaw_actualA
    (eUp : ∀c,Fin (setLength l b (n+2) c+1))
    (eOld : ∀c,Fin (setLength l b n c+1)) :
    leftCrossingCount (FlatTwoPath.rawSumChart (setLength l b (n+2)) eUp (insertedRaw l b B π P))=
      leftCrossingCount (FlatTwoPath.rawSumChart (setLength l b n) eOld (rawChart l b n P)) := by
  rw [actualA_rawSumChart,actualA_rawSumChart,insertedRaw_originalCrossingCount]

/-- Selected OPEN NoLeading uses actual proper labels on BOTH sides and
the distinct-gap fact derived from actual State rows and its clean anchor. -/
theorem clean_selected_noLeadingWalk_iff
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree l b) B P)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment
      (setLength l b n) (rawChart l b n P))
    (a : MultiWalkSource.CleanEdge sourceDegree (setLength l b n) (rawChart l b n P))
    (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
    (X : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m)
    (Y : ProperNumericLabels (setLength l b (n+2)) (insertedRaw l b B π P) d m) :
    MultiWalkSource.NoLeadingWalk sourceDegree (setLength l b (n+2)) (insertedRaw l b B π P) b  ↔ 
      MultiWalkSource.NoLeadingWalk sourceDegree (setLength l b n) (rawChart l b n P) b := by
  let Q := StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree l b) B.layout B.side π P
  have hp := gramProper_of_properNumeric l b P X
  have hp' := gramProper_of_properNumeric l b (n:=n+2) Q Y
  have hg := MultiWalkSource.OpenClean.clean_distinct_gaps_of_noSingleton
    sourceDegree sourceAttachment l b B P hP hrows a ha
  exact (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff sourceDegree l b (n+2) Q).trans
    ((StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree l b)
      (retainedFactorCircle l b) ⊥ Q hp').trans
      ((StationaryGramSource.OpenClean.Interval.noLeading_cleanRawInsert_iff (retainedDegree l b)
        (retainedFactorCircle l b) ⊥ B π P hP hp hp' hg).trans
        ((StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree l b)
          (retainedFactorCircle l b) ⊥ P hp).symm.trans
          (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff sourceDegree l b n P).symm)))

/-- All native paths, including the genuinely retained opposite copy.
Original cyclic gates then use the protected-held chart, not an oracle. -/
theorem clean_allNoLeading_iff
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree l b) B P)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment
      (setLength l b n) (rawChart l b n P))
    (a : MultiWalkSource.CleanEdge sourceDegree (setLength l b n) (rawChart l b n P))
    (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
    (X : ProperNumericLabels (setLength l b n) (rawChart l b n P) d m)
    (Y : ProperNumericLabels (setLength l b (n+2)) (insertedRaw l b B π P) d m) :
    MultiWalkSource.AllNoLeading sourceDegree (setLength l b (n+2)) (insertedRaw l b B π P)  ↔ 
      MultiWalkSource.AllNoLeading sourceDegree (setLength l b n) (rawChart l b n P) := by
  have heach (c : Fin 2) :
      MultiWalkSource.NoLeadingWalk sourceDegree (setLength l b (n+2)) (insertedRaw l b B π P) c  ↔ 
        MultiWalkSource.NoLeadingWalk sourceDegree (setLength l b n) (rawChart l b n P) c := by
    by_cases hc : c=b
    · subst c
      exact clean_selected_noLeadingWalk_iff l b B π P hP hrows a ha X Y
    · rw [insertedRaw_eq_actualWriter]
      exact MultiWalkSource.OpenClean.clean_other_noLeadingWalk_iff sourceDegree l b c hc
        B.layout B.side π (rawChart l b n P)
  constructor
  · intro h c
    exact (heach c).mp (h c)
  · intro h c
    exact (heach c).mpr (h c)

end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.OpenClean

end
