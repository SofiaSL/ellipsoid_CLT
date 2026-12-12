import graph.offdiag.gram.two.trace_flat
import Mathlib.Data.Fintype.CardEmbedding
import graph.multi.walk.selected.two_walk
import graph.offdiag.schur.two.walk
import graph.multi.walk.selected.one_walk
import graph.stationary.source

/-!
# Trace flat open clean chart

This module collects the following parts, each in its own section:

- `trace_flat_distinct_clean_labels`
- `trace_flat_distinct_selected_numeric`
- `trace_flat_open_clean_chart`
-/

/-! ## `trace_flat_distinct_clean_labels` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean
open InitialWrapHermite
variable {n k d m : ℕ}

section Primitive
variable (e : Fin n) (f : Fin k) (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationRaw n k)
  (hP : StationaryTwoWalkSource.CrossMates sourceDegree e f side P)

noncomputable def insertedRaw : NativeRaw (lengths (n+1) (k+1)) :=
  rawChart (n+1) (k+1) (StationaryTwoWalkSource.rawInsert sourceDegree
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

/-- Source protected pairs, all old path pairs, and both new path pairs
are exactly old properness and an ordered unequal fresh pair. -/
theorem clean_chartProper_iff
    (X : ChartLabels (StationaryTwoWalkSource.rawInsert sourceDegree
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m) :
    ChartProper _ X.2  ↔ 
      ChartProper P
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv sourceDegree sourceAttachment
          sourceFactorCircle ⊥ e f side π P hP X).old.2 ∧
      Function.Injective
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv sourceDegree sourceAttachment
          sourceFactorCircle ⊥ e f side π P hP X).freshCircle := by
  let Y := StationaryTwoWalkSource.cleanNumericalLabelsEquiv sourceDegree sourceAttachment
    sourceFactorCircle ⊥ e f side π P hP X
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  have hs (c : SourceCircle) :
      Y.old.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) :=
    StationaryTwoWalkSource.cleanLabels_old_circle sourceDegree sourceAttachment
      sourceFactorCircle ⊥ e f side π P hP X (.inl c)
  have ho (a : StationaryTwoWalkSource.Edge n k) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (a,u)))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inl a),u))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle sourceDegree sourceAttachment
      sourceFactorCircle ⊥ e f side π P hP X (.inr (a,u))
  have hn (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr j),u))) :=
    StationaryTwoWalkSource.cleanLabels_new_circle sourceDegree sourceAttachment
      sourceFactorCircle ⊥ e f side π P hP X j u
  change ChartProper _ X.2  ↔  ChartProper P Y.old.2 ∧ Function.Injective Y.freshCircle
  constructor
  · rintro ⟨hS,hG⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro b he
      exact hS b ((hs (b,0)).symm.trans (he.trans (hs (b,1))))
    · intro a he
      exact hG (StationaryTwoWalkSource.edgeEquiv p q (.inl a))
        ((ho a 0).symm.trans (he.trans (ho a 1)))
    · intro u v he
      have hh : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := he
      have hx := (hn 0 u).symm.trans (hh.trans (hn 0 v))
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hG (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx)
      · exact False.elim (hG (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx.symm)
      · rfl
  · rintro ⟨⟨hS,hG⟩,hF⟩
    constructor
    · intro b he
      exact hS b ((hs (b,0)).trans (he.trans (hs (b,1)).symm))
    · intro a he
      obtain ⟨z,rfl⟩ := (StationaryTwoWalkSource.edgeEquiv p q).surjective a
      cases z with
      | inl a => exact hG a ((ho a 0).trans (he.trans (ho a 1).symm))
      | inr j =>
        have hh := hF ((hn j 0).trans (he.trans (hn j 1).symm))
        fin_cases j
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01 := π.symm.injective hh
          norm_num at h01

noncomputable def cleanProperDataEquiv :
    {Y : StationaryTwoWalkSource.CleanNumericalLabels sourceDegree sourceAttachment
      sourceFactorCircle ⊥ n k P d m // ChartProper P Y.old.2 ∧ Function.Injective Y.freshCircle} ≃
      {Y : ChartLabels P d m // ChartProper P Y.2} × (Fin m × (Fin 2 ↪ Fin d)) where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun Y := ⟨⟨Y.1.val,Y.2.1,Y.2.2⟩,Y.1.property,Y.2.2.injective⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryTwoWalkSource.CleanNumericalLabels.ext <;> rfl
  right_inv Y := rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels (StationaryTwoWalkSource.rawInsert sourceDegree
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m // ChartProper _ X.2} ≃
      {X : ChartLabels P d m // ChartProper P X.2} × (Fin m × (Fin 2 ↪ Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryTwoWalkSource.cleanNumericalLabelsEquiv sourceDegree sourceAttachment
      sourceFactorCircle ⊥ e f side π P hP)
    (clean_chartProper_iff e f side π P hP)).trans (cleanProperDataEquiv P)

/-- Exact complete flat-F8 proper label fiber, with a true inverse. -/
noncomputable def cleanNumericLabelProductEquiv :
    ProperNumericLabels (lengths (n+1) (k+1)) (insertedRaw e f side π P) d m ≃
      ProperNumericLabels (lengths n k) (rawChart n k P) d m × (Fin m × (Fin 2 ↪ Fin d)) :=
  (properNumericalLabelsChart (StationaryTwoWalkSource.rawInsert sourceDegree
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).trans
      ((cleanChartLabelProductEquiv e f side π P hP).trans
        (Equiv.prodCongr (properNumericalLabelsChart P).symm (Equiv.refl _)))

/-- Both ORIGINAL cyclic words and every original proper pair are kept.
The chosen protected edge of each word is an actual chart address. -/
noncomputable def cleanActualNumericLabelProductEquiv
    (eUp : ∀b,Fin (lengths (n+1) (k+1) b+1))
    (eOld : ∀b,Fin (lengths n k b+1)) :
    TwoTraceLeading.NumericLabels
      (FlatTwoPath.rawSumChart (lengths (n+1) (k+1)) eUp (insertedRaw e f side π P)) d m ≃
      TwoTraceLeading.NumericLabels
        (FlatTwoPath.rawSumChart (lengths n k) eOld (rawChart n k P)) d m ×
          (Fin m × (Fin 2 ↪ Fin d)) :=
  (FlatTwoPath.properNumericLabelsEquiv (lengths (n+1) (k+1)) eUp
    (insertedRaw e f side π P)).trans
      ((cleanNumericLabelProductEquiv e f side π P hP).trans
        (Equiv.prodCongr (FlatTwoPath.properNumericLabelsEquiv (lengths n k) eOld
          (rawChart n k P)).symm (Equiv.refl _)))

/-- No positivity or d ≥ 2 premise: the fresh fiber is EMPTY when appropriate. -/
theorem cleanNumericLabelProduct_card
    (hP : StationaryTwoWalkSource.CrossMates sourceDegree e f side P) :
    Nat.card (ProperNumericLabels (lengths (n+1) (k+1)) (insertedRaw e f side π P) d m)=
      Nat.card (ProperNumericLabels (lengths n k) (rawChart n k P) d m) *
        (m*d.descFactorial 2) := by
  have hf : Nat.card (Fin m × (Fin 2 ↪ Fin d))=m*d.descFactorial 2 := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.card_congr (cleanNumericLabelProductEquiv e f side π P hP)).trans
    ((Nat.card_prod _ _).trans (congrArg (fun c => Nat.card (ProperNumericLabels (lengths n k) (rawChart n k P) d m)*c) hf))

noncomputable local instance distinctClean77ProperFintype (L : Fin 2  →  ℕ) (Q : NativeRaw L) (d m : ℕ) :
    Fintype (ProperNumericLabels L Q d m) := Fintype.ofFinite _

/-- Complete signed retained-kernel sum; absolute values have not been taken. -/
theorem cleanNumericLabelProduct_sum
    (W : ProperNumericLabels (lengths n k) (rawChart n k P) d m  →  ℝ) :
    (∑X : ProperNumericLabels (lengths (n+1) (k+1)) (insertedRaw e f side π P) d m,
      W (cleanNumericLabelProductEquiv e f side π P hP X).1)=
        ((m : ℝ)*(d.descFactorial 2 : ℝ))*
          ∑Y : ProperNumericLabels (lengths n k) (rawChart n k P) d m,W Y := by
  let E := cleanNumericLabelProductEquiv e f side π P hP (d:=d) (m:=m)
  calc
    _ = ∑Y : ProperNumericLabels (lengths n k) (rawChart n k P) d m ×
        (Fin m × (Fin 2 ↪ Fin d)), W Y.1 := E.sum_comp (fun Y => W Y.1)
    _ = ∑Y : ProperNumericLabels (lengths n k) (rawChart n k P) d m,
        ∑_z : Fin m × (Fin 2 ↪ Fin d), W Y := by rw [Fintype.sum_prod_type]
    _ = ∑Y : ProperNumericLabels (lengths n k) (rawChart n k P) d m,
        ((m : ℝ)*(d.descFactorial 2 : ℝ))*W Y := by
      apply Finset.sum_congr rfl
      intro Y _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_embedding_eq,nsmul_eq_mul,Nat.cast_mul]
    _ = _ := by rw [Finset.mul_sum]

/-- The held ORIGINAL source mate stays the SAME two protected colors.
This literal equality is stronger than preservation of a crossing count. -/
theorem insertedRaw_source_mate_iff (a c : SourceFactor) :
    (insertedRaw e f side π P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (lengths (n+1) (k+1)))=
      ⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔ 
    (rawChart n k P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (lengths n k))=⟨.inl c,⟨0,by change 0<1;omega⟩⟩ := by
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  let za : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) := ⟨.inl a,⟨0,by change 0<1;omega⟩⟩
  let zc : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) := ⟨.inl c,⟨0,by change 0<1;omega⟩⟩
  let H := fun z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) =>
    slotChart (n+1) (k+1) (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl z))
  have hi : Function.Injective H := by
    intro z w h
    exact Sum.inl.inj ((StationaryTwoWalkSource.slotEquiv sourceDegree p q).injective
      ((slotChart (n+1) (k+1)).injective h))
  have hs (x : SourceFactor) : H ⟨.inl x,⟨0,by change 0<1;omega⟩⟩=⟨.inl x,⟨0,by change 0<1;omega⟩⟩ := by
    exact (congrArg (slotChart (n+1) (k+1))
      (StationaryTwoWalkSource.slotEquiv_source sourceDegree p q x
        ⟨0,by change 0<1;omega⟩)).trans
      (slotChart_source (n:=n+1) (k:=k+1) x ⟨0,by change 0<1;omega⟩)
  have hm (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k)) :
      (insertedRaw e f side π P).val (H z)=H (P.val z) := by
    change (rawChart (n+1) (k+1) (StationaryTwoWalkSource.rawInsert sourceDegree p q side π P)).val
      (slotChart (n+1) (k+1) (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl z)))=_
    rw [rawChart_mate,StationaryTwoWalkSource.rawInsert_old]
  have hu : (insertedRaw e f side π P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (lengths (n+1) (k+1)))=
      ⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔  P.val za=zc := by
    constructor
    · intro h
      apply hi
      exact (hm za).symm.trans
        ((congrArg (insertedRaw e f side π P).val (hs a)).trans (h.trans (hs c).symm))
    · intro h
      exact (congrArg (insertedRaw e f side π P).val (hs a).symm).trans
        ((hm za).trans ((congrArg H h).trans (hs c)))
  have ho : (rawChart n k P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (lengths n k))=
      ⟨.inl c,⟨0,by change 0<1;omega⟩⟩  ↔  P.val za=zc := by
    have ha : slotChart n k za=⟨.inl a,⟨0,by change 0<1;omega⟩⟩ :=
      slotChart_source (n:=n) (k:=k) a ⟨0,by change 0<1;omega⟩
    have hc : slotChart n k zc=⟨.inl c,⟨0,by change 0<1;omega⟩⟩ :=
      slotChart_source (n:=n) (k:=k) c ⟨0,by change 0<1;omega⟩
    have hmate := rawChart_mate P za
    constructor
    · intro h
      apply (slotChart n k).injective
      exact hmate.symm.trans
        ((congrArg (rawChart n k P).val ha).trans (h.trans hc.symm))
    · intro h
      exact (congrArg (rawChart n k P).val ha.symm).trans
        (hmate.trans ((congrArg (slotChart n k) h).trans hc))
  exact hu.trans ho.symm

end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean

end

/-! ## `trace_flat_distinct_selected_numeric` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctSelected
open InitialWrapHermite
open SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right)
variable {n k d m : ℕ}

abbrev RetainedFactor (l : Fin 2  →  ℕ) (b c : Fin 2) :=
  MultiWalkSource.TwoWalk.RetainedFactor (F:=SourceFactor) l b c
noncomputable abbrev retainedDegree (l : Fin 2  →  ℕ) (b c : Fin 2) :=
  MultiWalkSource.TwoWalk.retainedDegree sourceDegree l b c
abbrev RetainedRow (l : Fin 2  →  ℕ) (b c : Fin 2) :=
  MultiWalkSource.TwoWalk.RetainedRow (R:=Empty) l b c
abbrev RetainedCircle (l : Fin 2  →  ℕ) (b c : Fin 2) := NativeCircle (setLengths l b c 0 0)
noncomputable abbrev retainedAttachment (l : Fin 2  →  ℕ) (b c : Fin 2) :=
  MultiWalkSource.TwoWalk.retainedAttachment sourceAttachment l b c
noncomputable def retainedFactorCircle (l : Fin 2  →  ℕ) (b c : Fin 2) :
    RetainedFactor l b c  →  RetainedCircle l b c := nativeFactorCircle (setLengths l b c 0 0)
noncomputable abbrev factorChart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :=
  MultiWalkSource.TwoWalk.factorEquiv (F:=SourceFactor) l b c hbc n k
noncomputable abbrev slotChart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :=
  MultiWalkSource.TwoWalk.slotEquiv sourceDegree l b c hbc n k
noncomputable abbrev rawChart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :=
  MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree l b c hbc n k

private theorem eq_left_or_right (b c a : Fin 2) (hbc : b ≠ c) : a=b ∨ a=c := by
  fin_cases b <;> fin_cases c <;> fin_cases a <;> simp_all

/-- There is no third copy, so the zero-selected base contains NO Gram
factor/circle. All four retained protected circles remain present. -/
private theorem baseEdge_false (l : Fin 2  →  ℕ) (b c a : Fin 2) (hbc : b ≠ c)
    (e : Fin (setLengths l b c 0 0 a)) : False := by
  rcases eq_left_or_right b c a hbc with ha | ha
  · subst a
    have he : e.val < 0 := by simpa only [setLengths_left l b c hbc 0 0] using e.isLt
    omega
  · subst a
    have he : e.val < 0 := by simpa only [setLengths_right] using e.isLt
    omega

noncomputable def circleForward (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k  →  NativeCircle (setLengths l b c n k)
  | .inl (.inl a) => .inl a
  | .inl (.inr ⟨a,(e,u)⟩) => (baseEdge_false l b c a hbc e).elim
  | .inr (.inl e,u) => .inr ⟨b,(⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩,u)⟩
  | .inr (.inr e,u) => .inr ⟨c,(⟨e.val,by simpa only [setLengths_right] using e.isLt⟩,u)⟩

noncomputable def circleBackward (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :
    NativeCircle (setLengths l b c n k)  →  StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k
  | .inl a => .inl (.inl a)
  | .inr ⟨a,(e,u)⟩ => if ha : a=b then .inr (.inl ⟨e.val,by simpa only [ha,setLengths_left l b c hbc n k] using e.isLt⟩,u)
      else .inr (.inr ⟨e.val,by
        have hc : a=c := (eq_left_or_right b c a hbc).resolve_left ha
        simpa only [hc,setLengths_right] using e.isLt⟩,u)

noncomputable def circleChart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k ≃ NativeCircle (setLengths l b c n k) where
  toFun := circleForward l b c hbc n k
  invFun := circleBackward l b c hbc n k
  left_inv x := by
    cases x with
    | inl x => cases x with
      | inl a => rfl
      | inr x => rcases x with ⟨a,e,u⟩;exact (baseEdge_false l b c a hbc e).elim
    | inr x => rcases x with ⟨e,u⟩;cases e <;> simp [circleForward,circleBackward,Ne.symm hbc]
  right_inv x := by
    cases x with
    | inl a => rfl
    | inr x =>
      rcases x with ⟨a,e,u⟩
      rcases eq_left_or_right b c a hbc with rfl | rfl
      · simp [circleBackward,circleForward]
      · simp [circleBackward,circleForward,Ne.symm hbc]

theorem factorCircle_chart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k) :
    circleChart l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k f)=
      nativeFactorCircle (setLengths l b c n k) (factorChart l b c hbc n k f) := by
  cases f with
  | inl f => cases f with
    | inl a => rfl
    | inr f => rcases f with ⟨a,e,u⟩;exact (baseEdge_false l b c a hbc e).elim
  | inr f => rcases f with ⟨e,u⟩;cases e <;> fin_cases u <;> rfl

theorem rawChart_mate (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    (rawChart l b c hbc n k P).val (slotChart l b c hbc n k z)=slotChart l b c hbc n k (P.val z) :=
  MultiWalkSource.TwoWalk.rawPairingEquiv_mate sourceDegree l b c hbc n k P z

theorem slotCircle_chart (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    circleChart l b c hbc n k (StationaryTwoWalkSource.factorCircle (retainedFactorCircle l b c) n k z.1)=
      nativeFactorCircle (setLengths l b c n k) (slotChart l b c hbc n k z).1 :=
  factorCircle_chart l b c hbc n k z.1

section Generated
variable (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c) (n k : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)

noncomputable def rowQuotientChart :
    Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree l b c) (retainedAttachment l b c) n k P) ≃
      Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (setLengths l b c n k) (rawChart l b c hbc n k P)) :=
  MultiWalkSource.TwoWalk.rowQuotientChartEquiv sourceDegree sourceAttachment l b c hbc n k P

theorem circleSetoid_forward :
    StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c) n k ⊥ P  ≤ 
      Setoid.comap (circleChart l b c hbc n k) (fullCircleSetoid (setLengths l b c n k) (rawChart l b c hbc n k P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hh := fullCircleSetoid_mate (setLengths l b c n k) (rawChart l b c hbc n k P) (slotChart l b c hbc n k z)
    rw [rawChart_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h =>
    change x=y at h
    subst y
    exact (fullCircleSetoid _ _).refl _

theorem circleSetoid_backward :
    fullCircleSetoid (setLengths l b c n k) (rawChart l b c hbc n k P)  ≤ 
      Setoid.comap (circleChart l b c hbc n k).symm
        (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c) n k ⊥ P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate w =>
    obtain ⟨z,rfl⟩ := (slotChart l b c hbc n k).surjective w
    change (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c) n k ⊥ P).r
      ((circleChart l b c hbc n k).symm (nativeFactorCircle (setLengths l b c n k)
        ((rawChart l b c hbc n k P).val (slotChart l b c hbc n k z)).1))
      ((circleChart l b c hbc n k).symm (nativeFactorCircle (setLengths l b c n k) (slotChart l b c hbc n k z).1))
    rw [rawChart_mate,←slotCircle_chart,←slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.circleSetoid_mate _ _ _ _ _ P z

noncomputable def circleQuotientChart :
    Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c) n k ⊥ P) ≃
      Quotient (fullCircleSetoid (setLengths l b c n k) (rawChart l b c hbc n k P)) :=
  Quotient.congr (circleChart l b c hbc n k) (fun x y => by
    constructor
    · intro h
      have hh := circleSetoid_forward l b c hbc n k P h
      change (fullCircleSetoid (setLengths l b c n k) (rawChart l b c hbc n k P)).r
        (circleChart l b c hbc n k x) (circleChart l b c hbc n k y) at hh
      exact hh
    · intro h
      have hh := circleSetoid_backward l b c hbc n k P h
      change (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c) (retainedFactorCircle l b c) n k ⊥ P).r
        ((circleChart l b c hbc n k).symm (circleChart l b c hbc n k x))
        ((circleChart l b c hbc n k).symm (circleChart l b c hbc n k y)) at hh
      simpa only [Equiv.symm_apply_apply] using hh)

@[simp] theorem circleQuotientChart_mk (x : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle l b c) n k) :
    circleQuotientChart l b c hbc n k P (Quotient.mk _ x)=Quotient.mk _ (circleChart l b c hbc n k x) := rfl

abbrev ChartLabels (d m : ℕ) := StationaryTwoWalkSource.NumericalLabels (retainedDegree l b c)
  (retainedAttachment l b c) (retainedFactorCircle l b c) ⊥ n k P d m

def ChartProper (g : Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree l b c)
    (retainedFactorCircle l b c) n k ⊥ P)  →  Fin d) : Prop :=
  (∀a : Fin 2,g (Quotient.mk _ (.inl (.inl (a,0)))) ≠ g (Quotient.mk _ (.inl (.inl (a,1))))) ∧
  ∀e : StationaryTwoWalkSource.Edge n k,g (Quotient.mk _ (.inr (e,0))) ≠ g (Quotient.mk _ (.inr (e,1)))

noncomputable def numericalLabelsChart :
    NumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m ≃ ChartLabels l b c n k P d m where
  toFun X := (fun q => X.1 (rowQuotientChart l b c hbc n k P q),fun q => X.2 (circleQuotientChart l b c hbc n k P q))
  invFun X := (fun q => X.1 ((rowQuotientChart l b c hbc n k P).symm q),fun q => X.2 ((circleQuotientChart l b c hbc n k P).symm q))
  left_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

theorem fullProper_chart_iff (g : Quotient (fullCircleSetoid (setLengths l b c n k) (rawChart l b c hbc n k P))  →  Fin d) :
    FullProper (setLengths l b c n k) (rawChart l b c hbc n k P) g  ↔ 
      ChartProper l b c n k P (fun q => g (circleQuotientChart l b c hbc n k P q)) := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨hs,?_⟩
    intro e
    cases e with
    | inl e => exact hg b ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
    | inr e => exact hg c ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
  · rintro ⟨hs,hg⟩
    refine ⟨hs,?_⟩
    intro a e
    rcases eq_left_or_right b c a hbc with ha | ha
    · subst a
      let e0 : Fin n := ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
      have hh := hg (.inl e0)
      have heval (u : Fin 2) :
          g (circleQuotientChart l b c hbc n k P (Quotient.mk _ (.inr (.inl e0,u))))=
            g (Quotient.mk _ (.inr ⟨b,(e,u)⟩)) := rfl
      exact fun he => hh ((heval 0).trans (he.trans (heval 1).symm))
    · subst a
      let e0 : Fin k := ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
      have hh := hg (.inr e0)
      have heval (u : Fin 2) :
          g (circleQuotientChart l b c hbc n k P (Quotient.mk _ (.inr (.inr e0,u))))=
            g (Quotient.mk _ (.inr ⟨c,(e,u)⟩)) := rfl
      exact fun he => hh ((heval 0).trans (he.trans (heval 1).symm))

noncomputable def properNumericalLabelsChart :
    ProperNumericLabels (setLengths l b c n k) (rawChart l b c hbc n k P) d m ≃
      {X : ChartLabels l b c n k P d m // ChartProper l b c n k P X.2} :=
  Equiv.subtypeEquiv (numericalLabelsChart l b c hbc n k P) (fun X => fullProper_chart_iff l b c hbc n k P X.2)
end Generated
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctSelected

end

/-! ## `trace_flat_open_clean_chart` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.OpenClean
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {n d m : ℕ}

abbrev RetainedFactor (l : Fin 2  →  ℕ) (b : Fin 2) :=
  MultiWalkSource.OpenClean.RetainedFactor (F:=SourceFactor) l b
noncomputable abbrev retainedDegree (l : Fin 2  →  ℕ) (b : Fin 2) :=
  MultiWalkSource.OpenClean.retainedDegree sourceDegree l b
abbrev RetainedRow (l : Fin 2  →  ℕ) (b : Fin 2) :=
  MultiWalkSource.OpenClean.RetainedRow (R:=Empty) l b
abbrev RetainedCircle (l : Fin 2  →  ℕ) (b : Fin 2) := NativeCircle (setLength l b 0)
noncomputable abbrev retainedAttachment (l : Fin 2  →  ℕ) (b : Fin 2) :=
  MultiWalkSource.OpenClean.retainedAttachment sourceAttachment l b
noncomputable def retainedFactorCircle (l : Fin 2  →  ℕ) (b : Fin 2) :
    RetainedFactor l b  →  RetainedCircle l b := nativeFactorCircle (setLength l b 0)

noncomputable abbrev factorChart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :=
  MultiWalkSource.OpenClean.factorEquiv (F:=SourceFactor) l b n
noncomputable abbrev slotChart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :=
  MultiWalkSource.OpenClean.slotEquiv sourceDegree l b n
noncomputable abbrev rawChart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :=
  MultiWalkSource.OpenClean.rawPairingEquiv sourceDegree l b n

theorem rawChart_mate (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    (rawChart l b n P).val (slotChart l b n z)=slotChart l b n (P.val z) :=
  MultiWalkSource.OpenClean.rawPairingEquiv_mate sourceDegree l b n P z

@[simp] theorem slotChart_source (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (f : SourceFactor) (v : Fin (sourceDegree f)) :
    slotChart l b n ⟨.inl (.inl f),v⟩=⟨.inl f,v⟩ :=
  MultiWalkSource.OpenClean.slotEquiv_source sourceDegree l b n f v

private theorem baseEdge_ne (l : Fin 2  →  ℕ) (b c : Fin 2)
    (e : Fin (setLength l b 0 c)) : c ≠ b := by
  intro h
  subst c
  have he := e.isLt
  simp [setLength] at he

noncomputable def circleForward (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle l b) n  →  NativeCircle (setLength l b n)
  | .inl (.inl a) => .inl a
  | .inl (.inr ⟨c,(e,u)⟩) => .inr ⟨c,(⟨e.val,by
      simpa only [setLength_other l b c 0 (baseEdge_ne l b c e),
        setLength_other l b c n (baseEdge_ne l b c e)] using e.isLt⟩,u)⟩
  | .inr (e,u) => .inr ⟨b,(⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u)⟩

noncomputable def circleBackward (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :
    NativeCircle (setLength l b n)  →  StationaryGramSource.PhysicalCircle (RetainedCircle l b) n
  | .inl a => .inl (.inl a)
  | .inr ⟨c,(e,u)⟩ => if hc : c=b then .inr (⟨e.val,by simpa [setLength,hc] using e.isLt⟩,u)
      else .inl (.inr ⟨c,(⟨e.val,by
        simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using e.isLt⟩,u)⟩)

theorem circleBackward_forward (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (x : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    circleBackward l b n (circleForward l b n x)=x := by
  cases x with
  | inl x => cases x with
    | inl a => rfl
    | inr x => rcases x with ⟨c,e,u⟩;simp only [circleForward,circleBackward,dite_eq_right (baseEdge_ne l b c e)]
  | inr x => rcases x with ⟨e,u⟩;simp [circleForward,circleBackward]

theorem circleForward_backward (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (x : NativeCircle (setLength l b n)) : circleForward l b n (circleBackward l b n x)=x := by
  cases x with
  | inl a => rfl
  | inr x =>
    rcases x with ⟨c,e,u⟩
    by_cases hc : c=b
    · subst c;simp [circleBackward,circleForward]
    · simp only [circleBackward,dite_eq_right hc,circleForward]

noncomputable def circleChart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle l b) n ≃ NativeCircle (setLength l b n) where
  toFun := circleForward l b n
  invFun := circleBackward l b n
  left_inv := circleBackward_forward l b n
  right_inv := circleForward_backward l b n

@[simp] theorem circleChart_source (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ) (a : SourceCircle) :
    circleChart l b n (.inl (.inl a))=.inl a := rfl

theorem factorCircle_chart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (f : StationaryGramSource.Factor (RetainedFactor l b) n) :
    circleChart l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n f)=
      nativeFactorCircle (setLength l b n) (factorChart l b n f) := by
  cases f with
  | inr f => rcases f with ⟨e,u⟩;fin_cases u <;> rfl
  | inl f => cases f with
    | inl a => rfl
    | inr f =>
      rcases f with ⟨c,e,u⟩
      have hc := baseEdge_ne l b c e
      change circleForward l b n (.inl (nativeFactorCircle (setLength l b 0) (.inr ⟨c,(e,u)⟩)))=
        nativeFactorCircle (setLength l b n)
          (MultiWalkSource.OpenClean.factorForward l b n (.inl (.inr ⟨c,(e,u)⟩)))
      rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right hc]
      fin_cases u <;> rfl

theorem slotCircle_chart (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    circleChart l b n (StationaryGramSource.factorCircle (retainedFactorCircle l b) n z.1)=
      nativeFactorCircle (setLength l b n) (slotChart l b n z).1 :=
  factorCircle_chart l b n z.1

section Generated
variable (l : Fin 2  →  ℕ) (b : Fin 2) (n : ℕ)
  (P : StationaryGramSource.RawPairing (retainedDegree l b) n)

noncomputable def rowQuotientChart :
    Quotient (StationaryGramSource.rowSetoid (retainedDegree l b) (retainedAttachment l b) n P) ≃
      Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment (setLength l b n) (rawChart l b n P)) :=
  MultiWalkSource.OpenClean.rowQuotientChartEquiv sourceDegree sourceAttachment l b n P

theorem circleSetoid_forward :
    StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P  ≤ 
      Setoid.comap (circleChart l b n) (fullCircleSetoid (setLength l b n) (rawChart l b n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hh := fullCircleSetoid_mate (setLength l b n) (rawChart l b n P) (slotChart l b n z)
    rw [rawChart_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h =>
    change x=y at h
    subst y
    exact (fullCircleSetoid _ _).refl _

theorem circleSetoid_backward :
    fullCircleSetoid (setLength l b n) (rawChart l b n P)  ≤ 
      Setoid.comap (circleChart l b n).symm
        (StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate w =>
    obtain ⟨z,rfl⟩ := (slotChart l b n).surjective w
    change (StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P).r
      ((circleChart l b n).symm (nativeFactorCircle (setLength l b n)
        ((rawChart l b n P).val (slotChart l b n z)).1))
      ((circleChart l b n).symm (nativeFactorCircle (setLength l b n) (slotChart l b n z).1))
    rw [rawChart_mate,←slotCircle_chart,←slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.circleSetoid_mate _ _ _ _ P z

theorem circleSetoid_chart_iff (x y : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    (StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P).r x y  ↔ 
      (fullCircleSetoid (setLength l b n) (rawChart l b n P)).r (circleChart l b n x) (circleChart l b n y) := by
  constructor
  · intro h
    have hh := circleSetoid_forward l b n P h
    change (fullCircleSetoid (setLength l b n) (rawChart l b n P)).r
      (circleChart l b n x) (circleChart l b n y) at hh
    exact hh
  · intro h
    have hh := circleSetoid_backward l b n P h
    change (StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P).r
      ((circleChart l b n).symm (circleChart l b n x))
      ((circleChart l b n).symm (circleChart l b n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChart :
    Quotient (StationaryGramSource.circleSetoid (retainedDegree l b) (retainedFactorCircle l b) n ⊥ P) ≃
      Quotient (fullCircleSetoid (setLength l b n) (rawChart l b n P)) :=
  Quotient.congr (circleChart l b n) (circleSetoid_chart_iff l b n P)

@[simp] theorem circleQuotientChart_mk (x : StationaryGramSource.PhysicalCircle (RetainedCircle l b) n) :
    circleQuotientChart l b n P (Quotient.mk _ x)=Quotient.mk _ (circleChart l b n x) := rfl

abbrev ChartLabels (d m : ℕ) := StationaryGramSource.NumericalLabels (retainedDegree l b)
  (retainedAttachment l b) (retainedFactorCircle l b) ⊥ n P d m

def ChartProper (g : Quotient (StationaryGramSource.circleSetoid (retainedDegree l b)
    (retainedFactorCircle l b) n ⊥ P)  →  Fin d) : Prop :=
  ((∀a : Fin 2,g (Quotient.mk _ (.inl (.inl (a,0)))) ≠ g (Quotient.mk _ (.inl (.inl (a,1))))) ∧
    ∀c : Fin 2,∀e : Fin (setLength l b 0 c),
      g (Quotient.mk _ (.inl (.inr ⟨c,(e,0)⟩))) ≠ g (Quotient.mk _ (.inl (.inr ⟨c,(e,1)⟩)))) ∧
  ∀e : Fin n,g (Quotient.mk _ (.inr (e,0))) ≠ g (Quotient.mk _ (.inr (e,1)))

noncomputable def numericalLabelsChart : NumericLabels (setLength l b n) (rawChart l b n P) d m ≃ ChartLabels l b n P d m where
  toFun X := (fun q => X.1 (rowQuotientChart l b n P q),fun q => X.2 (circleQuotientChart l b n P q))
  invFun X := (fun q => X.1 ((rowQuotientChart l b n P).symm q),fun q => X.2 ((circleQuotientChart l b n P).symm q))
  left_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X := by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

theorem fullProper_chart_iff (g : Quotient (fullCircleSetoid (setLength l b n) (rawChart l b n P))  →  Fin d) :
    FullProper (setLength l b n) (rawChart l b n P) g  ↔ 
      ChartProper l b n P (fun q => g (circleQuotientChart l b n P q)) := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨⟨hs,?_⟩,?_⟩
    · intro c e
      let e' : Fin (setLength l b n c) := ⟨e.val,by
        simpa only [setLength_other l b c 0 (baseEdge_ne l b c e),
          setLength_other l b c n (baseEdge_ne l b c e)] using e.isLt⟩
      exact hg c e'
    · intro e
      exact hg b ⟨e.val,by simpa only [setLength_same] using e.isLt⟩
  · rintro ⟨⟨hs,ho⟩,hg⟩
    refine ⟨hs,?_⟩
    intro c e
    by_cases hc : c=b
    · subst c
      exact hg ⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    · let e' : Fin (setLength l b 0 c) := ⟨e.val,by
        simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using e.isLt⟩
      exact ho c e'

noncomputable def properNumericalLabelsChart :
    ProperNumericLabels (setLength l b n) (rawChart l b n P) d m ≃
      {X : ChartLabels l b n P d m // ChartProper l b n P X.2} :=
  Equiv.subtypeEquiv (numericalLabelsChart l b n P) (fun X => fullProper_chart_iff l b n P X.2)
end Generated
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.OpenClean

end
