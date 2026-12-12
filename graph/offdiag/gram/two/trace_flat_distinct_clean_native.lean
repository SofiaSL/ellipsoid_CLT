import graph.offdiag.gram.two.trace_terminal_proper_numeric
import graph.offdiag.gram.two.trace_other_copy_singleton_transport
import graph.multi.walk.gap_no_leading
import graph.vertical.root.pair.full_no_leading_domain
import graph.offdiag.gram.two.trace_flat_open_clean_chart
import graph.multi.walk.two.walk_other_no_leading
import graph.offdiag.gram.two.trace_flat_original_crossing_count

/-!
# Trace flat distinct clean native

This module collects the following parts, each in its own section:

- `trace_flat_cyclic_no_leading`
- `trace_flat_distinct_clean_native`
-/

/-! ## `trace_flat_cyclic_no_leading` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval

noncomputable def selectedOriginalRawEquiv (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    NativeRaw l ≃ Raw (l b+1) (l (Fin.rev b)+1) :=
  Fin.cases (motive:=fun b=>NativeRaw l ≃ Raw (l b+1) (l (Fin.rev b)+1))
    (rawSumChart l e0)
    (fun i=>by have hi : i=(0 : Fin 1):=Subsingleton.elim _ _;subst i
               exact (rawSumChart l e0).trans rawSwapEquiv) b

noncomputable def selectedOriginalSlots (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    NativeSlots l ≃ Slots (l b+1) (l (Fin.rev b)+1) :=
  Fin.cases (motive:=fun b=>NativeSlots l ≃ Slots (l b+1) (l (Fin.rev b)+1))
    (originalSlots l e0)
    (fun i=>by have hi : i=(0 : Fin 1):=Subsingleton.elim _ _;subst i
               exact (originalSlots l e0).trans (Equiv.sumComm _ _)) b

theorem selectedOriginalSlots_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (P : NativeRaw l) (z : NativeSlots l) :
    (selectedOriginalRawEquiv l e0 b P).val (selectedOriginalSlots l e0 b z)=
      selectedOriginalSlots l e0 b (P.val z) := by
  fin_cases b
  · exact originalSlots_mate l e0 P z
  · change (rawSwap (rawSumChart l e0 P)).val (Sum.swap (originalSlots l e0 z))=_
    rw [rawSwap_mate,originalSlots_mate]
    rfl

theorem selectedOriginalSlots_path (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (b : Fin 2) (a : Fin (l b)) (u : Fin 4) (v : Fin 1) :
    selectedOriginalSlots l e0 b ⟨.inr ⟨b,(a,u)⟩,v⟩=
      .inl ⟨(ProtectedPath.rotation (e0 b) a.castSucc,u),v⟩ := by
  fin_cases b <;> rfl

noncomputable def selectedProtectedRaw (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    ProtectedPath.NativeRaw (l b) (l (Fin.rev b)+1) :=
  (ProtectedPath.rawEquiv (e0 b)).symm (selectedOriginalRawEquiv l e0 b P)

theorem selectedProtectedRaw_rebuild (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    ProtectedPath.rawEquiv (e0 b) (selectedProtectedRaw l e0 b P)=
      selectedOriginalRawEquiv l e0 b P :=
  (ProtectedPath.rawEquiv (e0 b)).apply_symm_apply _

noncomputable def selectedProtectedSlots (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) :
    GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) (l b)) ≃
    ProtectedPath.NativeSlots (l b) (l (Fin.rev b)+1) :=
  ((MultiWalkSource.OpenClean.selfSlots sourceDegree l b).trans
    (selectedOriginalSlots l e0 b)).trans (ProtectedPath.slotChart (e0 b)).symm

theorem selectedProtectedSlots_mate (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) (l b))) :
    (selectedProtectedRaw l e0 b P).val (selectedProtectedSlots l e0 b z)=
      selectedProtectedSlots l e0 b ((MultiWalkSource.OpenClean.selfRaw sourceDegree l b P).val z) := by
  let E:=ProtectedPath.slotChart (ell:=l (Fin.rev b)+1) (e0 b)
  let H:=selectedProtectedSlots l e0 b
  let S:=MultiWalkSource.OpenClean.selfSlots sourceDegree l b
  let A:=selectedOriginalSlots l e0 b
  have hH (w) : E (H w)=A (S w) := E.apply_symm_apply _
  have hQ:=selectedProtectedRaw_rebuild l e0 b P
  have hh:=ProtectedPath.rawEquiv_mate (e0 b) (selectedProtectedRaw l e0 b P) (H z)
  rw [hQ] at hh
  apply E.injective
  calc
    _ = (selectedOriginalRawEquiv l e0 b P).val (E (H z)) := hh.symm
    _ = (selectedOriginalRawEquiv l e0 b P).val (A (S z)) := by rw [hH]
    _ = A (P.val (S z)) := selectedOriginalSlots_mate l e0 b P (S z)
    _ = A (S ((MultiWalkSource.OpenClean.selfRaw sourceDegree l b P).val z)) := by
      rw [MultiWalkSource.OpenClean.selfSlots_mate]
    _ = _ := (hH _).symm

theorem selectedProtectedSlots_interval (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (J : Site (l b)) (z : GramWickSlot J.length) :
    selectedProtectedSlots l e0 b
      (slot (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) J z)=
    slot (ProtectedPath.retainedDegree (l (Fin.rev b)+1)) J z := by
  apply (ProtectedPath.slotChart (e0 b)).injective
  simp only [selectedProtectedSlots,Equiv.trans_apply,Equiv.apply_symm_apply]
  change selectedOriginalSlots l e0 b
    (MultiWalkSource.OpenClean.selfSlots sourceDegree l b
      (slot (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b) J z))=_
  rw [MultiWalkSource.OpenClean.selfSlots_interval]
  rcases z with ⟨⟨a,u⟩,v⟩
  have hv : v=(0 : Fin 1):=Subsingleton.elim _ _
  subst v
  change selectedOriginalSlots l e0 b
    ⟨.inr ⟨b,(edge J a,u)⟩,(0 : Fin 1)⟩=
      ProtectedPath.slotChart (e0 b) ⟨.inr (edge J a,u),(0 : Fin 1)⟩
  rw [selectedOriginalSlots_path,ProtectedPath.slotChart_gram]

/-- This chart computes the entire selected interval domain, not only
an image of signed streams. -/
theorem selectedProtected_noLeading_iff (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) :
    StationaryGramSource.IntrinsicLeading.NoLeading
      (ProtectedPath.retainedDegree (l (Fin.rev b)+1)) (selectedProtectedRaw l e0 b P)  ↔ 
    MultiWalkSource.NoLeadingWalk sourceDegree l P b := by
  exact StationaryGramSource.IntrinsicLeading.noLeading_iff_of_site_equiv
    (MultiWalkSource.OpenClean.retainedDegree sourceDegree l b)
    (ProtectedPath.retainedDegree (l (Fin.rev b)+1))
    (MultiWalkSource.OpenClean.selfRaw sourceDegree l b P) (selectedProtectedRaw l e0 b P)
    (Equiv.refl (Site (l b))) (selectedProtectedSlots l e0 b).toEmbedding
    (fun _ => rfl) (fun J z => (selectedProtectedSlots_interval l e0 b J z).symm)
    (selectedProtectedSlots_mate l e0 b P)

theorem cyclicNoLeading_iff_nativeWalk (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (b : Fin 2) (P : NativeRaw l) (u : Fin 4)
    (hz : Crossing (selectedOriginalRawEquiv l e0 b P) (.inl ⟨(e0 b,u),0⟩)) :
    CyclicNoLeading (Nat.zero_lt_succ (l b)) (selectedOriginalRawEquiv l e0 b P)  ↔ 
    MultiWalkSource.NoLeadingWalk sourceDegree l P b := by
  have hQ:=selectedProtectedRaw_rebuild l e0 b P
  have hz' : Crossing (ProtectedPath.rawEquiv (e0 b) (selectedProtectedRaw l e0 b P))
      (.inl ⟨(e0 b,u),0⟩) := by rw [hQ];exact hz
  have h:=cyclicNoLeading_iff_protectedPath (e0 b) (selectedProtectedRaw l e0 b P) u hz'
  rw [hQ] at h
  exact h.trans (selectedProtected_noLeading_iff l e0 b P)

theorem cyclicAllNoLeading_iff_native (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) (u : Fin 2  →  Fin 4)
    (hz : ∀b,Crossing (selectedOriginalRawEquiv l e0 b P) (.inl ⟨(e0 b,u b),0⟩)) :
    (∀b,CyclicNoLeading (Nat.zero_lt_succ (l b)) (selectedOriginalRawEquiv l e0 b P))  ↔ 
    MultiWalkSource.AllNoLeading sourceDegree l P := by
  constructor
  · intro h b;exact (cyclicNoLeading_iff_nativeWalk l e0 b P (u b) (hz b)).mp (h b)
  · intro h b;exact (cyclicNoLeading_iff_nativeWalk l e0 b P (u b) (hz b)).mpr (h b)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_distinct_clean_native` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean
open InitialWrapHermite
open SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right)
variable {n k : ℕ}

private def zeroProfile : Fin 2  →  ℕ := fun _ => 0
private theorem zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private abbrev SelectedRetained := MultiWalkSource.TwoWalk.RetainedFactor
  (F:=SourceFactor) zeroProfile (0 : Fin 2) 1
private noncomputable abbrev selectedDegree := MultiWalkSource.TwoWalk.retainedDegree
  sourceDegree zeroProfile (0 : Fin 2) 1

private theorem selectedProfile_eq (n k : ℕ) :
    setLengths zeroProfile (0 : Fin 2) 1 n k=lengths n k := by
  funext b
  fin_cases b
  · exact setLengths_left zeroProfile (0 : Fin 2) 1 zero_ne_one n k
  · exact setLengths_right zeroProfile (0 : Fin 2) 1 n k

private theorem selectedRetained_no_gram (b : Fin 2)
    (e : Fin (setLengths zeroProfile (0 : Fin 2) 1 0 0 b)) : False := by
  have hb : setLengths zeroProfile (0 : Fin 2) 1 0 0 b=0 :=
    (congrFun (selectedProfile_eq 0 0) b).trans (by fin_cases b <;> rfl)
  have he : e.val < 0 := lt_of_lt_of_eq e.isLt hb
  omega

/-- Both paths were selected; no other-copy Gram factor remains. -/
private noncomputable def retainedColorEquiv : SourceFactor ≃ SelectedRetained :=
  Equiv.ofBijective Sum.inl ⟨(fun _ _ h => Sum.inl.inj h),by
    intro f
    cases f with
    | inl f => exact ⟨f,rfl⟩
    | inr f => rcases f with ⟨b,e,u⟩;exact (selectedRetained_no_gram b e).elim⟩

private noncomputable def selectedSourceFactor (n k : ℕ) :
    StationaryTwoWalkSource.Factor SourceFactor n k ≃
      StationaryTwoWalkSource.Factor SelectedRetained n k :=
  Equiv.sumCongr retainedColorEquiv (Equiv.refl _)

private theorem selectedSource_degree (f : StationaryTwoWalkSource.Factor SourceFactor n k) :
    StationaryTwoWalkSource.degree selectedDegree n k (selectedSourceFactor n k f)=
      StationaryTwoWalkSource.degree sourceDegree n k f := by
  cases f <;> rfl

private noncomputable def selectedSourceSlots (n k : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) ≃
      GlobalSlots (StationaryTwoWalkSource.degree selectedDegree n k) :=
  OriginalColorChart.slotEquiv _ _ (selectedSourceFactor n k) selectedSource_degree
private noncomputable def selectedSourceRaw (n k : ℕ) :
    StationRaw n k ≃ StationaryTwoWalkSource.RawPairing selectedDegree n k :=
  OriginalColorChart.rawPairingEquiv _ _ (selectedSourceFactor n k) selectedSource_degree

private theorem selectedSourceRaw_mate (P : StationRaw n k)
    (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k)) :
    (selectedSourceRaw n k P).val (selectedSourceSlots n k z)=selectedSourceSlots n k (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (selectedSourceFactor n k) selectedSource_degree P z

private theorem selectedSourceSlots_source (f : SourceFactor) (v : Fin (sourceDegree f)) :
    selectedSourceSlots n k ⟨.inl f,v⟩=⟨.inl (.inl f),v⟩ := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl
private theorem selectedSourceSlots_gram (e : StationaryTwoWalkSource.Edge n k) (u : Fin 4) :
    selectedSourceSlots n k ⟨.inr (e,u),⟨0,by change 0<1;omega⟩⟩=⟨.inr (e,u),⟨0,by change 0<1;omega⟩⟩ := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl
private theorem selectedSourceSlots_selected (e : Fin n) (f : Fin k)
    (side : Fin 2  →  Fin 2) (j u : Fin 2) :
    selectedSourceSlots n k (StationaryTwoWalkSource.selectedSlot sourceDegree e f side j u)=
      StationaryTwoWalkSource.selectedSlot selectedDegree e f side j u := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  rfl

private theorem selectedSource_crossMates (e : Fin n) (f : Fin k) (side : Fin 2  →  Fin 2)
    (P : StationRaw n k) (hP : StationaryTwoWalkSource.CrossMates sourceDegree e f side P) :
    StationaryTwoWalkSource.CrossMates selectedDegree e f side (selectedSourceRaw n k P) := by
  intro j u
  obtain ⟨v,hv⟩ := hP j u
  refine ⟨v,?_⟩
  rw [←selectedSourceSlots_selected,selectedSourceRaw_mate,hv,selectedSourceSlots_selected]

private theorem selectedSource_insertSlots (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k) ⊕ GramWickSlot 2) :
    selectedSourceSlots (n+1) (k+1) (StationaryTwoWalkSource.slotEquiv sourceDegree p q z)=
      StationaryTwoWalkSource.slotEquiv selectedDegree p q
        ((Equiv.sumCongr (selectedSourceSlots n k) (Equiv.refl _)) z) := by
  cases z with
  | inl z =>
    rcases z with ⟨f,v⟩
    cases f with
    | inl f =>
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Fin.ext
      rfl
    | inr f =>
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Fin.ext
      rfl
  | inr z =>
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Fin.ext
    rfl

private theorem selectedSource_insertRaw (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2)) (P : StationRaw n k) :
    selectedSourceRaw (n+1) (k+1) (StationaryTwoWalkSource.rawInsert sourceDegree p q side π P)=
      StationaryTwoWalkSource.rawInsert selectedDegree p q side π (selectedSourceRaw n k P) := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨w,rfl⟩ := (selectedSourceSlots (n+1) (k+1)).surjective w
  obtain ⟨z,rfl⟩ := (StationaryTwoWalkSource.slotEquiv sourceDegree p q).surjective w
  cases z with
  | inl z =>
    have hin : selectedSourceSlots (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl z))=
        StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inl (selectedSourceSlots n k z)) :=
      selectedSource_insertSlots p q (.inl z)
    have hout : selectedSourceSlots (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl (P.val z)))=
        StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inl (selectedSourceSlots n k (P.val z))) :=
      selectedSource_insertSlots p q (.inl (P.val z))
    calc
      _ = selectedSourceSlots (n+1) (k+1)
          ((StationaryTwoWalkSource.rawInsert sourceDegree p q side π P).val
            (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl z))) :=
        selectedSourceRaw_mate _ _
      _ = selectedSourceSlots (n+1) (k+1)
          (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inl (P.val z))) :=
        congrArg (selectedSourceSlots (n+1) (k+1))
          (StationaryTwoWalkSource.rawInsert_old sourceDegree p q side π P z)
      _ = StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inl (selectedSourceSlots n k (P.val z))) := hout
      _ = StationaryTwoWalkSource.slotEquiv selectedDegree p q
          (.inl ((selectedSourceRaw n k P).val (selectedSourceSlots n k z))) :=
        congrArg (fun w => StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inl w))
          (selectedSourceRaw_mate P z).symm
      _ = (StationaryTwoWalkSource.rawInsert selectedDegree p q side π (selectedSourceRaw n k P)).val
          (StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inl (selectedSourceSlots n k z))) :=
        (StationaryTwoWalkSource.rawInsert_old selectedDegree p q side π (selectedSourceRaw n k P)
          (selectedSourceSlots n k z)).symm
      _ = _ := congrArg (StationaryTwoWalkSource.rawInsert selectedDegree p q side π
        (selectedSourceRaw n k P)).val hin.symm
  | inr z =>
    have hin : selectedSourceSlots (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inr z))=
        StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inr z) :=
      selectedSource_insertSlots p q (.inr z)
    have hout : selectedSourceSlots (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv sourceDegree p q
          (.inr ((gramCorePathNewRawPairing side π).val z)))=
        StationaryTwoWalkSource.slotEquiv selectedDegree p q
          (.inr ((gramCorePathNewRawPairing side π).val z)) :=
      selectedSource_insertSlots p q (.inr ((gramCorePathNewRawPairing side π).val z))
    calc
      _ = selectedSourceSlots (n+1) (k+1)
          ((StationaryTwoWalkSource.rawInsert sourceDegree p q side π P).val
            (StationaryTwoWalkSource.slotEquiv sourceDegree p q (.inr z))) :=
        selectedSourceRaw_mate _ _
      _ = selectedSourceSlots (n+1) (k+1)
          (StationaryTwoWalkSource.slotEquiv sourceDegree p q
            (.inr ((gramCorePathNewRawPairing side π).val z))) :=
        congrArg (selectedSourceSlots (n+1) (k+1))
          (StationaryTwoWalkSource.rawInsert_new sourceDegree p q side π P z)
      _ = StationaryTwoWalkSource.slotEquiv selectedDegree p q
          (.inr ((gramCorePathNewRawPairing side π).val z)) := hout
      _ = (StationaryTwoWalkSource.rawInsert selectedDegree p q side π (selectedSourceRaw n k P)).val
          (StationaryTwoWalkSource.slotEquiv selectedDegree p q (.inr z)) :=
        (StationaryTwoWalkSource.rawInsert_new selectedDegree p q side π (selectedSourceRaw n k P) z).symm
      _ = _ := congrArg (StationaryTwoWalkSource.rawInsert selectedDegree p q side π
        (selectedSourceRaw n k P)).val hin.symm

private theorem selectedNative_slots (n k : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree sourceDegree n k)) :
    MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
      (MultiWalkSource.TwoWalk.slotEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
        (selectedSourceSlots n k z))=slotChart n k z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    change Fin (sourceDegree f) at v
    calc
      _ = MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
          (MultiWalkSource.TwoWalk.slotEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
            ⟨.inl (.inl f),v⟩) :=
        congrArg (fun w => MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
          (MultiWalkSource.TwoWalk.slotEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k w))
          (selectedSourceSlots_source f v)
      _ = MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k) ⟨.inl f,v⟩ :=
        congrArg (MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k))
          (MultiWalkSource.TwoWalk.slotEquiv_source sourceDegree zeroProfile 0 1 zero_ne_one n k f v)
      _ = ⟨.inl f,v⟩ := MultiWalkSource.slotLengthCast_source sourceDegree (selectedProfile_eq n k) f v
      _ = _ := (slotChart_source (n:=n) (k:=k) f v).symm
  | inr f =>
    rcases f with ⟨e,u⟩
    change Fin 1 at v
    have hv : v=0 := Subsingleton.elim _ _
    subst v
    refine (congrArg (fun w : GlobalSlots (StationaryTwoWalkSource.degree selectedDegree n k) =>
      MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
        (MultiWalkSource.TwoWalk.slotEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k w))
      (selectedSourceSlots_gram (n:=n) (k:=k) e u)).trans ?_
    cases e with
    | inl e =>
      change MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
        (⟨.inr ⟨0,(⟨e.val,_⟩,u)⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots
          (MultiWalkSource.degree sourceDegree (setLengths zeroProfile (0 : Fin 2) 1 n k)))=_
      rw [MultiWalkSource.OpenClean.slotLengthCast_fourPort]
      apply Sigma.ext
      · change (.inr ⟨(0 : Fin 2),(_ ,u)⟩ : NativeFactor (lengths n k))=.inr ⟨0,(e,u)⟩
        apply congrArg Sum.inr
        apply Sigma.ext rfl
        exact heq_of_eq (Prod.ext (Fin.ext rfl) rfl)
      · apply heq_of_eq
        apply Fin.ext
        rfl
    | inr e =>
      change MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
        (⟨.inr ⟨1,(⟨e.val,_⟩,u)⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots
          (MultiWalkSource.degree sourceDegree (setLengths zeroProfile (0 : Fin 2) 1 n k)))=_
      rw [MultiWalkSource.OpenClean.slotLengthCast_fourPort]
      apply Sigma.ext
      · change (.inr ⟨(1 : Fin 2),(_ ,u)⟩ : NativeFactor (lengths n k))=.inr ⟨1,(e,u)⟩
        apply congrArg Sum.inr
        apply Sigma.ext rfl
        exact heq_of_eq (Prod.ext (Fin.ext rfl) rfl)
      · apply heq_of_eq
        apply Fin.ext
        rfl

private theorem selectedNative_raw (P : StationRaw n k) :
    MultiWalkSource.rawLengthCast sourceDegree (selectedProfile_eq n k)
      (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
        (selectedSourceRaw n k P))=rawChart n k P := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ := (slotChart n k).surjective w
  let G := selectedSourceRaw n k P
  let Q := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k G
  let C := MultiWalkSource.slotLengthCast sourceDegree (selectedProfile_eq n k)
  let E := MultiWalkSource.TwoWalk.slotEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
  have h0 := MultiWalkSource.rawLengthCast_mate sourceDegree (selectedProfile_eq n k) Q
    (E (selectedSourceSlots n k z))
  have h1 := congrArg C
    (MultiWalkSource.TwoWalk.rawPairingEquiv_mate sourceDegree zeroProfile 0 1 zero_ne_one n k G
      (selectedSourceSlots n k z))
  have h2 := congrArg (fun w => C (E w)) (selectedSourceRaw_mate P z)
  exact (congrArg (MultiWalkSource.rawLengthCast sourceDegree (selectedProfile_eq n k) Q).val
    (selectedNative_slots n k z).symm).trans
      (h0.trans (h1.trans (h2.trans ((selectedNative_slots n k (P.val z)).trans
        (rawChart_mate P z).symm))))

private theorem allNoLeading_lengthCast {l v : Fin 2  →  ℕ} (h : l=v)
    (P : NativeRaw l) :
    MultiWalkSource.AllNoLeading sourceDegree v (MultiWalkSource.rawLengthCast sourceDegree h P)  ↔ 
      MultiWalkSource.AllNoLeading sourceDegree l P := by
  cases h
  rfl
private theorem crossingCount_lengthCast {l v : Fin 2  →  ℕ} (h : l=v)
    (P : NativeRaw l) :
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) v
        (MultiWalkSource.rawLengthCast sourceDegree h P)=
      MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) l P := by
  cases h
  rfl

section Primitive
variable (e : Fin n) (f : Fin k) (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationRaw n k) (hP : StationaryTwoWalkSource.CrossMates sourceDegree e f side P)

/-- Every source color, original old slot, fresh slot and common π matches
the true MultiWalk DISTINCT writer after the proved-empty color collapse. -/
private theorem insertedRaw_eq_actualWriter :
    insertedRaw e f side π P=
      MultiWalkSource.rawLengthCast sourceDegree (selectedProfile_eq (n+1) (k+1))
        (MultiWalkSource.TwoWalk.rawInsert sourceDegree zeroProfile 0 1 zero_ne_one
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
          (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
            (selectedSourceRaw n k P))) := by
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  change rawChart (n+1) (k+1) (StationaryTwoWalkSource.rawInsert sourceDegree p q side π P)=
    MultiWalkSource.rawLengthCast sourceDegree (selectedProfile_eq (n+1) (k+1))
      (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert selectedDegree p q side π
          ((MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k).symm
            (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k
              (selectedSourceRaw n k P)))))
  rw [Equiv.symm_apply_apply,←selectedSource_insertRaw,selectedNative_raw]

/-- No properness or leading-domain oracle: checked generic DISTINCT
interval closure/exclusion applies to the SAME actual native raw word. -/
theorem clean_allNoLeading_iff
    (hP : StationaryTwoWalkSource.CrossMates sourceDegree e f side P) :
    MultiWalkSource.AllNoLeading sourceDegree (lengths (n+1) (k+1)) (insertedRaw e f side π P)  ↔ 
      MultiWalkSource.AllNoLeading sourceDegree (lengths n k) (rawChart n k P) := by
  let G := selectedSourceRaw n k P
  let Q := StationaryTwoWalkSource.rawInsert selectedDegree
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π G
  have hg := selectedSource_crossMates e f side P hP
  have h0 := MultiWalkSource.TwoWalk.clean_left_noLeadingWalk_iff sourceDegree zeroProfile 0 1
    zero_ne_one e f side π G hg
  have h1 := MultiWalkSource.TwoWalk.clean_right_noLeadingWalk_iff sourceDegree zeroProfile 0 1
    zero_ne_one e f side π G hg
  have ha : MultiWalkSource.AllNoLeading sourceDegree
      (setLengths zeroProfile (0 : Fin 2) 1 (n+1) (k+1))
      (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one (n+1) (k+1) Q)  ↔ 
    MultiWalkSource.AllNoLeading sourceDegree (setLengths zeroProfile (0 : Fin 2) 1 n k)
      (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k G) := by
    constructor
    · intro h b
      fin_cases b
      · exact h0.mp (h 0)
      · exact h1.mp (h 1)
    · intro h b
      fin_cases b
      · exact h0.mpr (h 0)
      · exact h1.mpr (h 1)
  have hu := allNoLeading_lengthCast (selectedProfile_eq (n+1) (k+1))
    (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one (n+1) (k+1) Q)
  have hl := allNoLeading_lengthCast (selectedProfile_eq n k)
    (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k G)
  have he : MultiWalkSource.rawLengthCast sourceDegree (selectedProfile_eq (n+1) (k+1))
      (MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one (n+1) (k+1) Q)=
      insertedRaw e f side π P := by
    dsimp only [Q,G]
    rw [←selectedSource_insertRaw,selectedNative_raw]
    rfl
  rw [he] at hu
  rw [selectedNative_raw] at hl
  exact hu.trans (ha.trans hl.symm)

/-- ONE DISTINCT clean unit adds four original left crossing slots.
The same unit is shared by the two original copy lengths. -/
theorem insertedRaw_originalCrossingCount :
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1)
      (lengths (n+1) (k+1)) (insertedRaw e f side π P)=
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1)
      (lengths n k) (rawChart n k P)+4 := by
  let G := selectedSourceRaw n k P
  let Q := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree zeroProfile 0 1 zero_ne_one n k G
  let U := MultiWalkSource.TwoWalk.rawInsert sourceDegree zeroProfile 0 1 zero_ne_one
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q
  have hc := MultiWalkSource.twoTraceCrossingCount_distinct (fun f : SourceFactor => f.1)
    zeroProfile 0 1 zero_ne_one (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q
  have hu := crossingCount_lengthCast (selectedProfile_eq (n+1) (k+1)) U
  have hl := crossingCount_lengthCast (selectedProfile_eq n k) Q
  have hold : MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1)
      (setLengths zeroProfile (0 : Fin 2) 1 n k) Q=
      MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) (lengths n k) (rawChart n k P) :=
    hl.symm.trans (congrArg (fun R : NativeRaw (lengths n k) =>
      MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) (lengths n k) R)
      (selectedNative_raw P))
  exact (congrArg (fun R : NativeRaw (lengths (n+1) (k+1)) =>
    MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) (lengths (n+1) (k+1)) R)
    (insertedRaw_eq_actualWriter e f side π P)).trans
      (hu.trans (hc.trans (congrArg (fun a : ℕ => a+4) hold)))
/-- The SAME actual original crossing count gains four, through the
whole-slot chart with both retained protected H1 edges present. -/
theorem insertedRaw_actualA
    (eUp : ∀b,Fin (lengths (n+1) (k+1) b+1))
    (eOld : ∀b,Fin (lengths n k b+1)) :
    leftCrossingCount (FlatTwoPath.rawSumChart (lengths (n+1) (k+1)) eUp (insertedRaw e f side π P))=
      leftCrossingCount (FlatTwoPath.rawSumChart (lengths n k) eOld (rawChart n k P))+4 := by
  rw [actualA_rawSumChart,actualA_rawSumChart,insertedRaw_originalCrossingCount]

end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.DistinctClean

end
