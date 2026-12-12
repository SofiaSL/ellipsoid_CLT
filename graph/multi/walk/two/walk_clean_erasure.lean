import graph.multi.walk.selected.two_walk
import graph.multi.walk.clean.ends
import graph.stationary.two_walk_clean

/-! A real clean original cell determines all eight fresh mates in the
selected-copy chart. Restriction yields a genuine shorter original raw
word, and the computed orientation rebuilds the complete input. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right)
variable {F I : Type} {n m : ℕ}

private theorem slot_ext {r : F→ℕ} {l : I→ℕ}
    (z w : GlobalSlots (MultiWalkSource.degree r l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext hv
  subst b
  rfl

private theorem newPort_value (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (gramCorePathNewSlotEquiv side ((j,t),u)).1.2.val=
      u.val+2*(gramCorePathSidePerm (side j) t).val:=by
  rw [gramCorePathNewSlotEquiv_apply]
  generalize gramCorePathSidePerm (side j) t=v
  fin_cases v <;> fin_cases u <;> rfl

private theorem newSlot_factor {G : Type} (r : G→ℕ) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=
      .inr (StationaryTwoWalkSource.edgeEquiv p q (.inr j),(gramCorePathNewSlotEquiv side ((j,t),u)).1.2):=by
  rw [StationaryTwoWalkSource.slotEquiv_new_factor,StationaryTwoWalkSource.factorEquiv_new]
  simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot_edge]

section Erasure
variable (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (m+1))
local notation "up" => setLengths l b c (n+1) (m+1)
local notation "leftEdge" => (Sigma.mk b (Fin.cast (Eq.symm (setLengths_left l b c hbc (n+1) (m+1))) p) : MultiWalkSource.Edge up)
local notation "rightEdge" => (Sigma.mk c (Fin.cast (Eq.symm (setLengths_right l b c (n+1) (m+1))) q) : MultiWalkSource.Edge up)
local notation "E" => slotEquiv r l b c hbc (n+1) (m+1)
local notation "S" => StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q

theorem freshSlot_left (side : Fin 2→ Fin 2) (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),u))))=
      gramSlot r up leftEdge u (gramCorePathSidePerm (side 0) t):=by
  apply slot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward l b c hbc (n+1) (m+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 0),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_zero]
    exact congrArg (fun v : Fin 4=>(Sum.inr ⟨b,(Fin.cast
      (setLengths_left l b c hbc (n+1) (m+1)).symm p,v)⟩ : MultiWalkSource.Factor F I up))
      (Fin.ext (newPort_value side 0 t u))
  · change (gramCorePathNewSlotEquiv side ((0,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

theorem freshSlot_right (side : Fin 2→ Fin 2) (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),u))))=
      gramSlot r up rightEdge u (gramCorePathSidePerm (side 1) t):=by
  apply slot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward l b c hbc (n+1) (m+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 1),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_one]
    exact congrArg (fun v : Fin 4=>(Sum.inr ⟨c,(Fin.cast
      (setLengths_right l b c (n+1) (m+1)).symm q,v)⟩ : MultiWalkSource.Factor F I up))
      (Fin.ext (newPort_value side 1 t u))
  · change (gramCorePathNewSlotEquiv side ((1,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

theorem cleanFreshMates_of_eight (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hf : ∀u t : Fin 2,U.val (gramSlot r up leftEdge u (gramCorePathSidePerm (side 0) t))=
      gramSlot r up rightEdge (π u) (gramCorePathSidePerm (side 1) t))
    (hr : ∀u t : Fin 2,U.val (gramSlot r up rightEdge u (gramCorePathSidePerm (side 1) t))=
      gramSlot r up leftEdge (π.symm u) (gramCorePathSidePerm (side 0) t)) :
    StationaryTwoWalkSource.CleanFreshMates (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U):=by
  let Q:=(rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U
  have hQ : rawPairingEquiv r l b c hbc (n+1) (m+1) Q=U:=Equiv.apply_symm_apply _ _
  intro z
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  apply (slotEquiv r l b c hbc (n+1) (m+1)).injective
  have hm:=rawPairingEquiv_mate r l b c hbc (n+1) (m+1) Q
    (S (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))
  rw [hQ] at hm
  rw [←hm,gramCorePathNewRawPairing_apply]
  fin_cases j
  · change U.val (E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),u)))))=
      E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),π u))))
    rw [freshSlot_left,freshSlot_right]
    exact hf u t
  · change U.val (E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),u)))))=
      E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),π.symm u))))
    rw [freshSlot_right,freshSlot_left]
    exact hr u t

noncomputable def rawInsert (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLengths l b c n m)) : MultiWalkSource.RawPairing r up:=
  rawPairingEquiv r l b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc n m).symm P))

noncomputable def rawEraseClean (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U)) :
    MultiWalkSource.RawPairing r (setLengths l b c n m):=
  rawPairingEquiv r l b c hbc n m
    (StationaryTwoWalkSource.rawEraseClean (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U) hnew)

theorem rawEraseClean_rebuild (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U)) :
    rawInsert r l b c hbc p q side π (rawEraseClean r l b c hbc p q side π U hnew)=U:=by
  unfold rawInsert rawEraseClean
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.rawEraseClean_rebuild,Equiv.apply_symm_apply]
private theorem finTwo_eq_rev_of_ne (u v : Fin 2) (h : u≠v) : u=v.rev:=by
  fin_cases u <;> fin_cases v <;> simp_all
private theorem finTwoPerm_rev (η : Equiv.Perm (Fin 2)) (t : Fin 2) : η t.rev=(η t).rev:=by
  apply finTwo_eq_rev_of_ne
  intro h
  have he:=η.injective h
  fin_cases t <;> norm_num at he
private theorem sidePerm_one (s : Fin 2) : gramCorePathSidePerm s 1=s.rev:=by
  fin_cases s <;> simp [gramCorePathSidePerm]
private theorem perm_sidePerm (η : Equiv.Perm (Fin 2)) (s t : Fin 2) :
    η (gramCorePathSidePerm s t)=gramCorePathSidePerm (η s) t:=by
  fin_cases t
  · change η (gramCorePathSidePerm s (0 : Fin 2))=gramCorePathSidePerm (η s) (0 : Fin 2)
    rw [gramCorePathSidePerm_zero,gramCorePathSidePerm_zero]
  · change η (gramCorePathSidePerm s (1 : Fin 2))=gramCorePathSidePerm (η s) (1 : Fin 2)
    rw [sidePerm_one,finTwoPerm_rev,sidePerm_one]

/-- Both endpoint states use the actual endpoint permutation of the one
entered clean cell. There is no independent endpoint orientation symbol. -/
noncomputable def primarySide (η : Equiv.Perm (Fin 2)) (j : Fin 2) : Fin 2:=
  if j=0 then 1 else η 1

theorem cleanFreshMates_of_cleanCell (U : MultiWalkSource.RawPairing r up)
    (a : CleanEdge r up U) (ha : a.val=leftEdge)
    (hb : (cleanMate r up U a).val=rightEdge) :
    StationaryTwoWalkSource.CleanFreshMates (retainedDegree r l b c) p q
      (primarySide (cleanCellData r up U a).2) (cleanCellData r up U a).1
      ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U):=by
  apply cleanFreshMates_of_eight r l b c hbc p q
  · intro u t
    have h:=cleanCellData_mates r up U a u (gramCorePathSidePerm (1 : Fin 2) t)
    rw [ha,hb,perm_sidePerm] at h
    exact h
  · intro u t
    have h:=cleanCellData_mates r up U a ((cleanCellData r up U a).1.symm u)
      (gramCorePathSidePerm (1 : Fin 2) t)
    rw [ha,hb,perm_sidePerm,Equiv.apply_symm_apply] at h
    have hh:=congrArg U.val h
    rw [U.property.1] at hh
    exact hh.symm

noncomputable def cleanCellErasedRaw (U : MultiWalkSource.RawPairing r up)
    (a : CleanEdge r up U) (ha : a.val=leftEdge)
    (hb : (cleanMate r up U a).val=rightEdge) :
    MultiWalkSource.RawPairing r (setLengths l b c n m):=
  rawEraseClean r l b c hbc p q (primarySide (cleanCellData r up U a).2)
    (cleanCellData r up U a).1 U (cleanFreshMates_of_cleanCell r l b c hbc p q U a ha hb)

theorem cleanCellErasedRaw_rebuild (U : MultiWalkSource.RawPairing r up)
    (a : CleanEdge r up U) (ha : a.val=leftEdge)
    (hb : (cleanMate r up U a).val=rightEdge) :
    rawInsert r l b c hbc p q (primarySide (cleanCellData r up U a).2)
      (cleanCellData r up U a).1 (cleanCellErasedRaw r l b c hbc p q U a ha hb)=U:=
  rawEraseClean_rebuild r l b c hbc p q _ _ U _
end Erasure
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
