import graph.offdiag.schur.multi_walk_clean_chart
import graph.multi.walk.selected.one_walk
import graph.multi.walk.selected.two_walk
import graph.offdiag.schur.open.clean
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.Chart
open InitialWrapHermite
open MultiWalkChart
open Stationary (setLength)
open TwoWalk (setLengths)
variable {I : Type} [Fintype I]

private theorem slot_ext {F : Type} {r : F  →  ℕ}
    (z w : GlobalSlots r) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  exact congrArg (Sigma.mk f) (Fin.ext hv)


private theorem inserted_conjugacy {A B A' B' Z : Type*}
    (E : A≃B) (F : A'≃B') (S : A⊕Z≃A') (T : B⊕Z≃B')
    (p : A → A) (q : B → B) (p' : A' → A') (q' : B' → B') (r : Z → Z)
    (hE : ∀z,q (E z)=E (p z))
    (hOld : ∀z,F (S (.inl z))=T (.inl (E z)))
    (hNew : ∀z,F (S (.inr z))=T (.inr z))
    (hpOld : ∀z,p' (S (.inl z))=S (.inl (p z)))
    (hpNew : ∀z,p' (S (.inr z))=S (.inr (r z)))
    (hqOld : ∀z,q' (T (.inl z))=T (.inl (q z)))
    (hqNew : ∀z,q' (T (.inr z))=T (.inr (r z))) :
    ∀z,F (p' z)=q' (F z) := by
  intro z
  obtain ⟨z,rfl⟩ := S.surjective z
  cases z with
  | inl z =>
    exact (congrArg F (hpOld z)).trans ((hOld (p z)).trans
      ((congrArg (fun v=>T (.inl v)) (hE z).symm).trans
        ((hqOld (E z)).symm.trans (congrArg q' (hOld z).symm))))
  | inr z =>
    exact (congrArg F (hpNew z)).trans ((hNew (r z)).trans
      ((hqNew z).symm.trans (congrArg q' (hNew z).symm)))

section Open
variable (τ : I  →  FramedShape) (s : I  →  Fin 2) (l : I  →  ℕ) (b : I)

noncomputable def openFactorRename (n : ℕ) :
    StationaryGramSource.Factor
      (MultiWalkSource.OpenClean.RetainedFactor (F:=SourceFactor τ) l b) n ≃
    StationaryGramSource.Factor (Stationary.RetainedFactor τ l b) n :=
  Equiv.sumCongr (MultiWalkChart.factorEquiv τ (setLength l b 0)) (Equiv.refl _)

omit [Fintype I] in
theorem openFactorRename_degree (n : ℕ)
    (f : StationaryGramSource.Factor
      (MultiWalkSource.OpenClean.RetainedFactor (F:=SourceFactor τ) l b) n) :
    StationaryGramSource.degree (Stationary.retainedDegree τ l s b) n
      (openFactorRename τ l b n f)=
    StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n f := by
  cases f with
  | inl f => exact MultiWalkChart.factorEquiv_degree τ s (setLength l b 0) f
  | inr f => rfl

noncomputable def openSlotRename (n : ℕ) :=
  OriginalColorChart.slotEquiv _ _ (openFactorRename τ l b n)
    (openFactorRename_degree τ s l b n)
noncomputable def openRawRename (n : ℕ) :=
  OriginalColorChart.rawPairingEquiv _ _ (openFactorRename τ l b n)
    (openFactorRename_degree τ s l b n)

omit [Fintype I] in
theorem openRawRename_mate (n : ℕ)
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n)) :
    (openRawRename τ s l b n P).val (openSlotRename τ s l b n z)=
      openSlotRename τ s l b n (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (openFactorRename τ l b n)
    (openFactorRename_degree τ s l b n) P z

omit [Fintype I] in
theorem openSlotRename_endpoint (n : ℕ) (e : Fin n) (t u : Fin 2) :
    openSlotRename τ s l b n
      (StationaryGramSource.OpenClean.endpointSlot
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) (e,t) u)=
      StationaryGramSource.OpenClean.endpointSlot
        (Stationary.retainedDegree τ l s b) (e,t) u := by
  apply slot_ext
  · rfl
  · rfl

omit [Fintype I] in
theorem open_crossMates (n : ℕ) (B : FiniteOpenDoubleGap.Boundary n)
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B P) :
    StationaryGramSource.OpenClean.CrossMates (Stationary.retainedDegree τ l s b) B
      (openRawRename τ s l b n P) := by
  intro j u
  obtain ⟨v,hv⟩ := hP j u
  refine ⟨v,?_⟩
  have he := openRawRename_mate τ s l b n P
    (StationaryGramSource.OpenClean.endpointSlot
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) (B.endpoint j) u)
  rw [openSlotRename_endpoint,hv,openSlotRename_endpoint] at he
  exact he

omit [Fintype I] in
theorem open_factor_square (n : ℕ)
    (f : StationaryGramSource.Factor
      (MultiWalkSource.OpenClean.RetainedFactor (F:=SourceFactor τ) l b) n) :
    MultiWalkChart.factorEquiv τ (setLength l b n)
      (MultiWalkSource.OpenClean.factorEquiv l b n f)=
      Stationary.factorEquiv τ l b n (openFactorRename τ l b n f) := by
  cases f with
  | inr f => rcases f with ⟨e,u⟩;rfl
  | inl f =>
    cases f with
    | inl f =>
      cases f with
      | inr c => rfl
      | inl f => rcases f with ⟨c,f⟩;cases f <;> rfl
    | inr f =>
      rcases f with ⟨c,e,u⟩
      by_cases hc : c=b
      · have he : e.val < 0 := by simpa [setLength,hc] using e.isLt
        omega
      · change MultiWalkChart.factorEquiv τ (setLength l b n)
          (MultiWalkSource.OpenClean.factorForward l b n (.inl (.inr ⟨c,(e,u)⟩)))=
            Stationary.factorForward τ l b n (.inl (.inl ⟨c,.inr (e,u)⟩))
        rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right hc,
          Stationary.factorForward,dite_eq_right hc]
        rfl

omit [Fintype I] in
theorem open_slot_square (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n)) :
    MultiWalkChart.slotEquiv τ s (setLength l b n)
      (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ s) l b n z)=
      Stationary.slotEquiv τ l s b n (openSlotRename τ s l b n z) := by
  apply slot_ext
  · exact open_factor_square τ l b n z.1
  · rfl

omit [Fintype I] in
theorem open_raw_square (n : ℕ)
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n) :
    MultiWalkChart.rawPairingEquiv τ s (setLength l b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ s) l b n P)=
      Stationary.rawPairingEquiv τ l s b n (openRawRename τ s l b n P) := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ := ((MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ s) l b n).trans
    (MultiWalkChart.slotEquiv τ s (setLength l b n))).surjective w
  change (MultiWalkChart.rawPairingEquiv τ s (setLength l b n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (sourceDegree τ s) l b n P)).val
      (MultiWalkChart.slotEquiv τ s (setLength l b n)
        (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ s) l b n z))=_
  calc
    _=MultiWalkChart.slotEquiv τ s (setLength l b n)
        (MultiWalkSource.OpenClean.slotEquiv (sourceDegree τ s) l b n (P.val z)) := by
      rw [MultiWalkChart.rawPairingEquiv_mate,MultiWalkSource.OpenClean.rawPairingEquiv_mate]
    _=Stationary.slotEquiv τ l s b n (openSlotRename τ s l b n (P.val z)) :=
      open_slot_square τ s l b n (P.val z)
    _=(Stationary.rawPairingEquiv τ l s b n (openRawRename τ s l b n P)).val
        (Stationary.slotEquiv τ l s b n (openSlotRename τ s l b n z)) := by
      rw [Stationary.rawPairingEquiv_mate,openRawRename_mate]
    _=_ := congrArg (Stationary.rawPairingEquiv τ l s b n (openRawRename τ s l b n P)).val
      (open_slot_square τ s l b n z).symm

omit [Fintype I] in
theorem openSlotRename_clean_old {n : ℕ} (B : FiniteOpenDoubleGap.Boundary n)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n)) :
    openSlotRename τ s l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout (.inl z))=
      StationaryGramSource.OpenClean.cleanSlotEquiv (Stationary.retainedDegree τ l s b)
        B.layout (.inl (openSlotRename τ s l b n z)) := by
  apply slot_ext
  · rcases z with ⟨f,u⟩;cases f <;> rfl
  · rfl

omit [Fintype I] in
theorem openSlotRename_clean_new {n : ℕ} (B : FiniteOpenDoubleGap.Boundary n)
    (z : CompressedLiftGram.GramWickSlot 2) :
    openSlotRename τ s l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout (.inr z))=
      StationaryGramSource.OpenClean.cleanSlotEquiv (Stationary.retainedDegree τ l s b)
        B.layout (.inr z) := by
  apply slot_ext <;> rfl

omit [Fintype I] in
theorem openRawRename_insert {n : ℕ} (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) n) :
    openRawRename τ s l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout B.side π P)=
      StationaryGramSource.OpenClean.cleanRawInsert (Stationary.retainedDegree τ l s b)
        B.layout B.side π (openRawRename τ s l b n P) := by
  have hSquare := inserted_conjugacy
    (openSlotRename τ s l b n) (openSlotRename τ s l b (n+2))
    (StationaryGramSource.OpenClean.cleanSlotEquiv
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (Stationary.retainedDegree τ l s b) B.layout)
    P.val (openRawRename τ s l b n P).val
    (StationaryGramSource.OpenClean.cleanRawInsert
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout B.side π P).val
    (StationaryGramSource.OpenClean.cleanRawInsert (Stationary.retainedDegree τ l s b)
      B.layout B.side π (openRawRename τ s l b n P)).val
    (gramCorePathNewRawPairing B.side π).val
    (openRawRename_mate τ s l b n P)
    (openSlotRename_clean_old τ s l b B) (openSlotRename_clean_new τ s l b B)
    (StationaryGramSource.OpenClean.cleanRawInsert_old
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout B.side π P)
    (StationaryGramSource.OpenClean.cleanRawInsert_new
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout B.side π P)
    (StationaryGramSource.OpenClean.cleanRawInsert_old (Stationary.retainedDegree τ l s b)
      B.layout B.side π (openRawRename τ s l b n P))
    (StationaryGramSource.OpenClean.cleanRawInsert_new (Stationary.retainedDegree τ l s b)
      B.layout B.side π (openRawRename τ s l b n P))
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ := (openSlotRename τ s l b (n+2)).surjective w
  exact (openRawRename_mate τ s l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert
      (MultiWalkSource.OpenClean.retainedDegree (sourceDegree τ s) l b) B.layout B.side π P) z).trans
      (hSquare z)

end Open

section Distinct
variable (τ : I  →  FramedShape) (s : I  →  Fin 2) (l : I  →  ℕ) (b c : I) (hbc : b ≠ c)

noncomputable def distinctFactorRename (n k : ℕ) :
    StationaryTwoWalkSource.Factor
      (MultiWalkSource.TwoWalk.RetainedFactor (F:=SourceFactor τ) l b c) n k ≃
    StationaryTwoWalkSource.Factor (TwoWalk.RetainedFactor τ l b c) n k :=
  Equiv.sumCongr (MultiWalkChart.factorEquiv τ (setLengths l b c 0 0)) (Equiv.refl _)

omit [Fintype I] in
theorem distinctFactorRename_degree (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor
      (MultiWalkSource.TwoWalk.RetainedFactor (F:=SourceFactor τ) l b c) n k) :
    StationaryTwoWalkSource.degree (TwoWalk.retainedDegree τ l s b c) n k
      (distinctFactorRename τ l b c n k f)=
    StationaryTwoWalkSource.degree
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k f := by
  cases f with
  | inl f => exact MultiWalkChart.factorEquiv_degree τ s (setLengths l b c 0 0) f
  | inr f => rfl

noncomputable def distinctSlotRename (n k : ℕ) :=
  OriginalColorChart.slotEquiv _ _ (distinctFactorRename τ l b c n k)
    (distinctFactorRename_degree τ s l b c n k)
noncomputable def distinctRawRename (n k : ℕ) :=
  OriginalColorChart.rawPairingEquiv _ _ (distinctFactorRename τ l b c n k)
    (distinctFactorRename_degree τ s l b c n k)

omit [Fintype I] in
theorem distinctRawRename_mate (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k)
    (z : GlobalSlots (StationaryTwoWalkSource.degree
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k)) :
    (distinctRawRename τ s l b c n k P).val (distinctSlotRename τ s l b c n k z)=
      distinctSlotRename τ s l b c n k (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (distinctFactorRename τ l b c n k)
    (distinctFactorRename_degree τ s l b c n k) P z

omit [Fintype I] in
theorem distinctSlotRename_selected (n k : ℕ) (e : Fin n) (f : Fin k)
    (side : Fin 2  →  Fin 2) (j u : Fin 2) :
    distinctSlotRename τ s l b c n k
      (StationaryTwoWalkSource.selectedSlot
        (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) e f side j u)=
      StationaryTwoWalkSource.selectedSlot
        (TwoWalk.retainedDegree τ l s b c) e f side j u := by
  apply slot_ext <;> rfl

omit [Fintype I] in
theorem distinct_crossMates (n k : ℕ) (e : Fin n) (f : Fin k)
    (side : Fin 2  →  Fin 2)
    (P : StationaryTwoWalkSource.RawPairing
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) e f side P) :
    StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree τ l s b c) e f side
      (distinctRawRename τ s l b c n k P) := by
  intro j u
  obtain ⟨v,hv⟩ := hP j u
  refine ⟨v,?_⟩
  have he := distinctRawRename_mate τ s l b c n k P
    (StationaryTwoWalkSource.selectedSlot
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) e f side j u)
  rw [distinctSlotRename_selected,hv,distinctSlotRename_selected] at he
  exact he

omit [Fintype I] in
theorem distinct_factor_square (n k : ℕ)
    (f : StationaryTwoWalkSource.Factor
      (MultiWalkSource.TwoWalk.RetainedFactor (F:=SourceFactor τ) l b c) n k) :
    MultiWalkChart.factorEquiv τ (setLengths l b c n k)
      (MultiWalkSource.TwoWalk.factorEquiv l b c hbc n k f)=
      TwoWalk.factorEquiv τ l b c hbc n k (distinctFactorRename τ l b c n k f) := by
  cases f with
  | inr f => rcases f with ⟨e,u⟩;cases e <;> rfl
  | inl f =>
    cases f with
    | inl f =>
      cases f with
      | inr c => rfl
      | inl f => rcases f with ⟨c,f⟩;cases f <;> rfl
    | inr f =>
      rcases f with ⟨a,e,u⟩
      by_cases hab : a=b
      · have he : e.val < 0 := by simpa [setLengths,setLength,hab,hbc] using e.isLt
        omega
      · by_cases hac : a=c
        · have he : e.val < 0 := by simpa [setLengths,setLength,hac] using e.isLt
          omega
        · change MultiWalkChart.factorEquiv τ (setLengths l b c n k)
            (MultiWalkSource.TwoWalk.factorForward l b c hbc n k (.inl (.inr ⟨a,(e,u)⟩)))=
              TwoWalk.factorForward τ l b c hbc n k (.inl (.inl ⟨a,.inr (e,u)⟩))
          rw [MultiWalkSource.TwoWalk.factorForward,dite_eq_right hab,dite_eq_right hac,
            TwoWalk.factorForward,dite_eq_right hab,dite_eq_right hac]
          rfl

omit [Fintype I] in
theorem distinct_slot_square (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k)) :
    MultiWalkChart.slotEquiv τ s (setLengths l b c n k)
      (MultiWalkSource.TwoWalk.slotEquiv (sourceDegree τ s) l b c hbc n k z)=
      TwoWalk.slotEquiv τ l s b c hbc n k (distinctSlotRename τ s l b c n k z) := by
  apply slot_ext
  · exact distinct_factor_square τ l b c hbc n k z.1
  · rfl

omit [Fintype I] in
theorem distinct_raw_square (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k) :
    MultiWalkChart.rawPairingEquiv τ s (setLengths l b c n k)
      (MultiWalkSource.TwoWalk.rawPairingEquiv (sourceDegree τ s) l b c hbc n k P)=
      TwoWalk.rawPairingEquiv τ l s b c hbc n k (distinctRawRename τ s l b c n k P) := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ := ((MultiWalkSource.TwoWalk.slotEquiv
    (sourceDegree τ s) l b c hbc n k).trans
      (MultiWalkChart.slotEquiv τ s (setLengths l b c n k))).surjective w
  change (MultiWalkChart.rawPairingEquiv τ s (setLengths l b c n k)
    (MultiWalkSource.TwoWalk.rawPairingEquiv (sourceDegree τ s) l b c hbc n k P)).val
      (MultiWalkChart.slotEquiv τ s (setLengths l b c n k)
        (MultiWalkSource.TwoWalk.slotEquiv (sourceDegree τ s) l b c hbc n k z))=_
  calc
    _=MultiWalkChart.slotEquiv τ s (setLengths l b c n k)
        (MultiWalkSource.TwoWalk.slotEquiv (sourceDegree τ s) l b c hbc n k (P.val z)) := by
      rw [MultiWalkChart.rawPairingEquiv_mate,MultiWalkSource.TwoWalk.rawPairingEquiv_mate]
    _=TwoWalk.slotEquiv τ l s b c hbc n k
        (distinctSlotRename τ s l b c n k (P.val z)) :=
      distinct_slot_square τ s l b c hbc n k (P.val z)
    _=(TwoWalk.rawPairingEquiv τ l s b c hbc n k
        (distinctRawRename τ s l b c n k P)).val
        (TwoWalk.slotEquiv τ l s b c hbc n k (distinctSlotRename τ s l b c n k z)) := by
      rw [TwoWalk.rawPairingEquiv_mate,distinctRawRename_mate]
    _=_ := congrArg (TwoWalk.rawPairingEquiv τ l s b c hbc n k
      (distinctRawRename τ s l b c n k P)).val
        (distinct_slot_square τ s l b c hbc n k z).symm

omit [Fintype I] in
theorem distinctSlotRename_insert_old {n k : ℕ} (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (StationaryTwoWalkSource.degree
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k)) :
    distinctSlotRename τ s l b c (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv
        (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q (.inl z))=
      StationaryTwoWalkSource.slotEquiv (TwoWalk.retainedDegree τ l s b c) p q
        (.inl (distinctSlotRename τ s l b c n k z)) := by
  apply slot_ext
  · rcases z with ⟨f,u⟩;cases f <;> rfl
  · rfl

omit [Fintype I] in
theorem distinctSlotRename_insert_new {n k : ℕ} (p : Fin (n+1)) (q : Fin (k+1))
    (z : CompressedLiftGram.GramWickSlot 2) :
    distinctSlotRename τ s l b c (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv
        (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q (.inr z))=
      StationaryTwoWalkSource.slotEquiv (TwoWalk.retainedDegree τ l s b c) p q (.inr z) := by
  apply slot_ext <;> rfl

omit [Fintype I] in
theorem distinctRawRename_insert {n k : ℕ} (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) n k) :
    distinctRawRename τ s l b c (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert
        (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q side π P)=
      StationaryTwoWalkSource.rawInsert (TwoWalk.retainedDegree τ l s b c) p q side π
        (distinctRawRename τ s l b c n k P) := by
  have hSquare := inserted_conjugacy
    (distinctSlotRename τ s l b c n k) (distinctSlotRename τ s l b c (n+1) (k+1))
    (StationaryTwoWalkSource.slotEquiv
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q)
    (StationaryTwoWalkSource.slotEquiv (TwoWalk.retainedDegree τ l s b c) p q)
    P.val (distinctRawRename τ s l b c n k P).val
    (StationaryTwoWalkSource.rawInsert
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q side π P).val
    (StationaryTwoWalkSource.rawInsert (TwoWalk.retainedDegree τ l s b c) p q side π
      (distinctRawRename τ s l b c n k P)).val
    (gramCorePathNewRawPairing side π).val
    (distinctRawRename_mate τ s l b c n k P)
    (distinctSlotRename_insert_old τ s l b c p q)
    (distinctSlotRename_insert_new τ s l b c p q)
    (StationaryTwoWalkSource.rawInsert_old
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q side π P)
    (StationaryTwoWalkSource.rawInsert_new
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q side π P)
    (StationaryTwoWalkSource.rawInsert_old (TwoWalk.retainedDegree τ l s b c) p q side π
      (distinctRawRename τ s l b c n k P))
    (StationaryTwoWalkSource.rawInsert_new (TwoWalk.retainedDegree τ l s b c) p q side π
      (distinctRawRename τ s l b c n k P))
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ := (distinctSlotRename τ s l b c (n+1) (k+1)).surjective w
  exact (distinctRawRename_mate τ s l b c (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert
      (MultiWalkSource.TwoWalk.retainedDegree (sourceDegree τ s) l b c) p q side π P) z).trans
        (hSquare z)

end Distinct

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.Chart
