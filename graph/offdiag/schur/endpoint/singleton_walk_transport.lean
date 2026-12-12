import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.multi.walk.gap_no_leading
import graph.stationary.source_singleton

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointInterior
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
open StationaryGramSource.LeadingInterval
variable {j n : ℕ}

private theorem endpointSlot_ext {F : Type} {r : F → ℕ}
    (z w : GlobalSlots r) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  dsimp only at hf
  subst g
  have hu : u=v := Fin.ext hv
  subst v
  rfl

/-- The two actual color changes cancel on every original ordinal. -/
theorem multiWalk_slotChart (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n)) :
    multiWalkSlotEquiv (setLength l b n) (slotChart l b n z)=
      MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n z := by
  apply endpointSlot_ext
  · change (Equiv.sumComm _ _) ((Equiv.sumComm _ _)
      (MultiWalkSource.OpenClean.factorEquiv l b n z.1))=
        MultiWalkSource.OpenClean.factorEquiv l b n z.1
    cases MultiWalkSource.OpenClean.factorEquiv l b n z.1 <;> rfl
  · rfl

/-- Equality of the actual original colored raw matchings, rather than
only equality of generated kernel/cardinality data. -/
theorem multiWalk_rawChart (l : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n) :
    multiWalkRawEquiv (setLength l b n) (rawChart l b n P)=
      MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P := by
  apply Wick.Pairing.ext
  intro w
  obtain ⟨z,rfl⟩ :=
    (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n).surjective w
  calc
    (multiWalkRawEquiv (setLength l b n) (rawChart l b n P)).val
        (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n z)=
      (multiWalkRawEquiv (setLength l b n) (rawChart l b n P)).val
        (multiWalkSlotEquiv (setLength l b n) (slotChart l b n z)) :=
      congrArg (multiWalkRawEquiv (setLength l b n) (rawChart l b n P)).val
        (multiWalk_slotChart l b n z).symm
    _=multiWalkSlotEquiv (setLength l b n)
        ((rawChart l b n P).val (slotChart l b n z)) :=
      multiWalkRawEquiv_mate (setLength l b n) (rawChart l b n P) (slotChart l b n z)
    _=multiWalkSlotEquiv (setLength l b n) (slotChart l b n (P.val z)) :=
      congrArg (multiWalkSlotEquiv (setLength l b n)) (rawChart_mate l b n P z)
    _=MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n (P.val z) :=
      multiWalk_slotChart l b n (P.val z)
    _=(MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val
        (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n z) :=
      (MultiWalkSource.OpenClean.rawPairingEquiv_mate
        (endpointSourceDegree j) l b n P z).symm

/-- Computed old-slot embedding for the true one-edge subdivision. -/
noncomputable def singletonOldSlots (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n)) ↪
      GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b (n+1))) where
  toFun z := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+1)
    (StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π
      (.inl ((MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n).symm z)))
  inj' := by
    intro z w h
    have h1 := (MultiWalkSource.OpenClean.slotEquiv
      (endpointSourceDegree j) l b (n+1)).injective h
    have h2 := (StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π).injective h1
    exact (MultiWalkSource.OpenClean.slotEquiv
      (endpointSourceDegree j) l b n).symm.injective (Sum.inl.inj h2)

theorem singletonOldSlots_mate (l : Fin j → ℕ) (b : Fin j) (e : Fin n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n)
    (z : GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n))) :
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)).val
        (singletonOldSlots l b e π z)=
      singletonOldSlots l b e π
        ((MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val z) := by
  let E0 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n
  let E1 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+1)
  let U := StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π
  have hback : E0.symm
      ((MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val z)=
        P.val (E0.symm z) := by
    have h := MultiWalkSource.OpenClean.rawPairingEquiv_mate
      (endpointSourceDegree j) l b n P (E0.symm z)
    change (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val
      (E0 (E0.symm z))=E0 (P.val (E0.symm z)) at h
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg E0.symm h).trans (E0.symm_apply_apply (P.val (E0.symm z)))
  change (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)).val
        (E1 (U (.inl (E0.symm z))))=
      E1 (U (.inl (E0.symm
        ((MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val z))))
  have h1 := MultiWalkSource.OpenClean.rawPairingEquiv_mate
    (endpointSourceDegree j) l b (n+1)
    (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)
    (U (.inl (E0.symm z)))
  have h2 := StationaryGramSource.singletonRawInsert_old
    (retainedDegree l b) e π P (E0.symm z)
  exact h1.trans ((congrArg E1 h2).trans
    (congrArg (fun w => E1 (U (.inl w))) hback.symm))

private noncomputable def singletonOtherSlot (l : Fin j → ℕ) (b c : Fin j)
    (k : ℕ) (e : Fin (setLength l b 0 c)) (u : Fin 4) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree l b) k) :=
  ⟨.inl (.inr ⟨c,(e,u)⟩),⟨0,by change 0 < 1;omega⟩⟩

private theorem singletonOtherSlot_chart (l : Fin j → ℕ) (b c : Fin j) (hc : c≠b)
    (k : ℕ) (e : Fin (setLength l b 0 c)) (u : Fin 4) :
    MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b k
      (singletonOtherSlot l b c k e u)=
      (⟨.inr ⟨c,(⟨e.val,by
        simpa only [setLength_other l b c 0 hc,setLength_other l b c k hc] using e.isLt⟩,u)⟩,
        ⟨0,by change 0 < 1;omega⟩⟩ :
        GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b k))) := by
  apply endpointSlot_ext
  · change MultiWalkSource.OpenClean.factorForward l b k (.inl (.inr ⟨c,(e,u)⟩))=_
    rw [MultiWalkSource.OpenClean.factorForward,dite_eq_right hc]
  · rfl

/-- Every four-port slot in an unselected path is unchanged, including
its literal ordinal; only the endpoint equality cast changes. -/
theorem singletonOldSlots_other_fourPort (l : Fin j → ℕ) (b c : Fin j) (hc : c≠b)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (a : Fin (setLength l b n c)) (u : Fin 4) :
    singletonOldSlots l b e π ⟨.inr ⟨c,(a,u)⟩,⟨0,by change 0 < 1;omega⟩⟩=
      (⟨.inr ⟨c,(Fin.cast ((setLength_other l b c n hc).trans
        (setLength_other l b c (n+1) hc).symm) a,u)⟩,⟨0,by change 0 < 1;omega⟩⟩ :
        GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b (n+1)))) := by
  let a0 : Fin (setLength l b 0 c) := ⟨a.val,by
    simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using a.isLt⟩
  have hlo : MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n
      (singletonOtherSlot l b c n a0 u)=
      (⟨.inr ⟨c,(a,u)⟩,⟨0,by change 0 < 1;omega⟩⟩ :
        GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n))) :=
    (singletonOtherSlot_chart l b c hc n a0 u).trans (by
      apply endpointSlot_ext <;> rfl)
  rw [←hlo]
  change MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+1)
    (StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π
      (.inl ((MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n).symm
        (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n
          (singletonOtherSlot l b c n a0 u)))))=_
  have hfix : StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π
      (.inl (singletonOtherSlot l b c n a0 u))=
        singletonOtherSlot l b c (n+1) a0 u :=
    StationaryGramSource.singletonSlotEquiv_source (retainedDegree l b) e π
      (Sum.inr ⟨c,(a0,u)⟩ : Retained l b) ⟨0,by change 0 < 1;omega⟩
  have hcancel := congrArg
    (fun w : GlobalSlots (StationaryGramSource.degree (retainedDegree l b) n) =>
      MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+1)
        (StationaryGramSource.singletonSlotEquiv (retainedDegree l b) e π (.inl w)))
    ((MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n).symm_apply_apply
      (singletonOtherSlot l b c n a0 u))
  exact hcancel.trans
    ((congrArg (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+1)) hfix).trans
      ((singletonOtherSlot_chart l b c hc (n+1) a0 u).trans (by
        apply endpointSlot_ext <;> rfl)))

theorem singleton_other_noLeadingWalk_iff (l : Fin j → ℕ) (b c : Fin j) (hc : c≠b)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree l b) n) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+1))
      (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+1)
        (StationaryGramSource.singletonRawInsert (retainedDegree l b) e π P)) c ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) c := by
  let lo := setLength l b n
  let up := setLength l b (n+1)
  let hn : lo c=up c :=
    (setLength_other l b c n hc).trans (setLength_other l b c (n+1) hc).symm
  apply MultiWalkSource.OpenClean.noLeadingWalk_transport_iff (endpointSourceDegree j)
    lo up c c _ _ (singletonOldSlots l b e π) hn ?_ (singletonOldSlots_mate l b e π P)
  intro J z
  let K := MultiWalkSource.OpenClean.siteLengthEquiv hn J
  let hK := MultiWalkSource.OpenClean.siteLengthEquiv_length hn J
  let E := gramWickSlotLengthCast hK
  have he : edge K z.1.1=Fin.cast hn (edge J (E z).1.1) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+(E z).1.1.val
    have hs : K.start=J.start := MultiWalkSource.OpenClean.siteLengthEquiv_start hn J
    rw [hs]
    exact congrArg (fun a : ℕ => J.start+a) (gramWickSlotLengthCast_edge_val hK z).symm
  have hp : z.1.2=(E z).1.2 := (gramWickSlotLengthCast_port hK z).symm
  have hleft : MultiWalkSource.OpenClean.intervalSlot (endpointSourceDegree j) up c K z=
      (⟨.inr ⟨c,(Fin.cast hn (edge J (E z).1.1),(E z).1.2)⟩,
        ⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) up)) :=
    congrArg (fun eu : Fin (up c)×Fin 4 =>
      (⟨.inr ⟨c,eu⟩,⟨0,by change 0 < 1;omega⟩⟩ :
        GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) up))) (Prod.ext he hp)
  exact hleft.trans
    (singletonOldSlots_other_fourPort l b c hc e π (edge J (E z).1.1) (E z).1.2).symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointInterior
