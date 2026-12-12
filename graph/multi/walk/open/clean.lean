import graph.multi.walk.selected.one_walk
import graph.multi.walk.clean.ends
import graph.stationary.open_clean
import graph.stationary.open_clean_row_fibers
import graph.multi.walk.clean.length_profile

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_erasure`: A literal same-copy clean cell determines the common endpoint and port permutations. Its eight true mates give a shorter original pairing and rebuilding recovers the whole original input, including ev
- `clean_outward_orientation`: The genuine clean cell permits the actual outward endpoint on either sorted deleted edge. Its original endpoint permutation determines the other side; no extra orientation symbol or lower-eligibility 
- `clean_nonsingleton`: The true generated-row nonsingleton domain is preserved by the actual OPEN insertion, retaining every source row and every other walk.
-/

/-! ## `clean_erasure` -/

section

/-! A literal same-copy clean cell determines the common endpoint and
port permutations. Its eight true mates give a shorter original pairing
and rebuilding recovers the whole original input, including every source. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F I : Type} {n : ℕ}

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

private theorem newSlot_factor {G : Type} (r : G→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (StationaryGramSource.OpenClean.cleanSlotEquiv r L
      (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=
      .inr (FiniteOpenDoubleGap.edgeEquiv L (.inr j),(gramCorePathNewSlotEquiv side ((j,t),u)).1.2):=by
  rw [StationaryGramSource.OpenClean.cleanSlotEquiv_new_factor,
    StationaryGramSource.OpenClean.cleanFactorEquiv_new]
  simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot_edge]

section Erasure
variable (r : F→ℕ) (l : I→ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
local notation "up" => setLength l b (n+2)
local notation "leftEdge" => (Sigma.mk b (Fin.cast (Eq.symm (setLength_same l b (n+2)))
  (FiniteOpenDoubleGap.edgeEquiv L (Sum.inr (0 : Fin 2)))) : MultiWalkSource.Edge up)
local notation "rightEdge" => (Sigma.mk b (Fin.cast (Eq.symm (setLength_same l b (n+2)))
  (FiniteOpenDoubleGap.edgeEquiv L (Sum.inr (1 : Fin 2)))) : MultiWalkSource.Edge up)
local notation "E" => slotEquiv r l b (n+2)
local notation "S" => StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L

theorem freshSlot (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))=
      gramSlot r up
        (Sigma.mk b (Fin.cast (Eq.symm (setLength_same l b (n+2)))
          (FiniteOpenDoubleGap.edgeEquiv L (.inr j))))
        u (gramCorePathSidePerm (side j) t):=by
  apply slot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward l b (n+2) (.inr (_,_))=_
    exact congrArg (fun v : Fin 4=>(Sum.inr ⟨b,(Fin.cast
      (setLength_same l b (n+2)).symm (FiniteOpenDoubleGap.edgeEquiv L (.inr j)),v)⟩ :
      MultiWalkSource.Factor F I up)) (Fin.ext (newPort_value side j t u))
  · change (gramCorePathNewSlotEquiv side ((j,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

theorem freshSlot_left (side : Fin 2→ Fin 2) (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),u))))=
      gramSlot r up leftEdge u (gramCorePathSidePerm (side 0) t):=
  freshSlot r l b L side 0 t u

theorem freshSlot_right (side : Fin 2→ Fin 2) (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),u))))=
      gramSlot r up rightEdge u (gramCorePathSidePerm (side 1) t):=
  freshSlot r l b L side 1 t u

theorem cleanFreshMates_of_eight (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hf : ∀u t : Fin 2,U.val (gramSlot r up leftEdge u (gramCorePathSidePerm (side 0) t))=
      gramSlot r up rightEdge (π u) (gramCorePathSidePerm (side 1) t))
    (hr : ∀u t : Fin 2,U.val (gramSlot r up rightEdge u (gramCorePathSidePerm (side 1) t))=
      gramSlot r up leftEdge (π.symm u) (gramCorePathSidePerm (side 0) t)) :
    StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U):=by
  let Q:=(rawPairingEquiv r l b (n+2)).symm U
  have hQ : rawPairingEquiv r l b (n+2) Q=U:=Equiv.apply_symm_apply _ _
  intro z
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  apply (slotEquiv r l b (n+2)).injective
  have hm:=rawPairingEquiv_mate r l b (n+2) Q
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
    (P : MultiWalkSource.RawPairing r (setLength l b n)) : MultiWalkSource.RawPairing r up:=
  rawPairingEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b n).symm P))

noncomputable def rawEraseClean (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hnew : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U)) :
    MultiWalkSource.RawPairing r (setLength l b n):=
  rawPairingEquiv r l b n
    (StationaryGramSource.OpenClean.rawEraseClean (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U) hnew)

theorem rawEraseClean_rebuild (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : MultiWalkSource.RawPairing r up)
    (hnew : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U)) :
    rawInsert r l b L side π (rawEraseClean r l b L side π U hnew)=U:=by
  unfold rawInsert rawEraseClean
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rawEraseClean_rebuild,Equiv.apply_symm_apply]
private theorem finTwo_eq_rev_of_ne (u v : Fin 2) (h : u≠v) : u=v.rev:=by
  fin_cases u <;> fin_cases v <;> simp_all
private theorem finTwoPerm_rev (η : Equiv.Perm (Fin 2)) (t : Fin 2) : η t.rev=(η t).rev:=by
  apply finTwo_eq_rev_of_ne
  intro h
  have he:=η.injective h
  fin_cases t <;> norm_num at he
private theorem sidePerm_one (s : Fin 2) : gramCorePathSidePerm s 1=s.rev:=by
  fin_cases s <;> simp [gramCorePathSidePerm]
theorem perm_sidePerm (η : Equiv.Perm (Fin 2)) (s t : Fin 2) :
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
    StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L
      (primarySide (cleanCellData r up U a).2) (cleanCellData r up U a).1
      ((rawPairingEquiv r l b (n+2)).symm U):=by
  apply cleanFreshMates_of_eight r l b L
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
    MultiWalkSource.RawPairing r (setLength l b n):=
  rawEraseClean r l b L (primarySide (cleanCellData r up U a).2)
    (cleanCellData r up U a).1 U (cleanFreshMates_of_cleanCell r l b L U a ha hb)

theorem cleanCellErasedRaw_rebuild (U : MultiWalkSource.RawPairing r up)
    (a : CleanEdge r up U) (ha : a.val=leftEdge)
    (hb : (cleanMate r up U a).val=rightEdge) :
    rawInsert r l b L (primarySide (cleanCellData r up U a).2)
      (cleanCellData r up U a).1 (cleanCellErasedRaw r l b L U a ha hb)=U:=
  rawEraseClean_rebuild r l b L _ _ U _
end Erasure
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_outward_orientation` -/

section

/-! The genuine clean cell permits the actual outward endpoint on either
sorted deleted edge. Its original endpoint permutation determines the
other side; no extra orientation symbol or lower-eligibility oracle occurs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F I : Type} {n : ℕ}

private theorem finTwoPerm_rev_clean_outward_orientation (η : Equiv.Perm (Fin 2)) (t : Fin 2) : η t.rev=(η t).rev:=by
  have hn : η t.rev≠η t:=by
    intro h
    have he:=η.injective h
    fin_cases t <;> norm_num at he
  generalize hv : η t.rev=v at hn ⊢
  generalize hw : η t=w at hn ⊢
  fin_cases v <;> fin_cases w <;> simp_all

private theorem sidePerm_one_clean_outward_orientation (s : Fin 2) : gramCorePathSidePerm s 1=s.rev:=by
  fin_cases s <;> simp [gramCorePathSidePerm]

theorem cleanFreshMates_of_cleanCell_outward (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2)
    (U : MultiWalkSource.RawPairing r (setLength l b (n+2)))
    (a : CleanEdge r (setLength l b (n+2)) U)
    (ha : a.val=(Sigma.mk b (Fin.cast (setLength_same l b (n+2)).symm
      (FiniteOpenDoubleGap.edgeEquiv L (.inr 0)))))
    (hb : (cleanMate r (setLength l b (n+2)) U a).val=
      (Sigma.mk b (Fin.cast (setLength_same l b (n+2)).symm
        (FiniteOpenDoubleGap.edgeEquiv L (.inr 1)))))
    (hside : (cleanCellData r (setLength l b (n+2)) U a).2 (side 0)=side 1) :
    StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side
      (cleanCellData r (setLength l b (n+2)) U a).1
      ((rawPairingEquiv r l b (n+2)).symm U):=by
  have hd (t : Fin 2) :
      (cleanCellData r (setLength l b (n+2)) U a).2 (gramCorePathSidePerm (side 0) t)=
        gramCorePathSidePerm (side 1) t:=by
    rw [perm_sidePerm,hside]
  apply cleanFreshMates_of_eight r l b L
  · intro u t
    have h:=cleanCellData_mates r (setLength l b (n+2)) U a u
      (gramCorePathSidePerm (side 0) t)
    rw [ha,hb,hd] at h
    exact h
  · intro u t
    have h:=cleanCellData_mates r (setLength l b (n+2)) U a
      ((cleanCellData r (setLength l b (n+2)) U a).1.symm u)
      (gramCorePathSidePerm (side 0) t)
    rw [ha,hb,hd,Equiv.apply_symm_apply] at h
    have hh:=congrArg U.val h
    rw [U.property.1] at hh
    exact hh.symm
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_nonsingleton` -/

section

/-! The true generated-row nonsingleton domain is preserved by the
actual OPEN insertion, retaining every source row and every other walk. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

omit [Fintype R] [Fintype I] in
private theorem noSingletonPhysicalRows_chart_iff (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n) :
    NoSingletonRows r α (setLength l b n) (rawPairingEquiv r l b n P)↔
      ∀v : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n,∃w,w≠v ∧
        (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P).r w v := by
  let E:=rowEquiv (R:=R) l b n
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E v)
    refine ⟨E.symm w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E he
      simpa only [Equiv.apply_symm_apply] using hh
    · apply (rowSetoid_chart_iff r α l b n P _ _).mpr
      simpa only [E,Equiv.apply_symm_apply] using hr
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E.symm v)
    refine ⟨E w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E.symm he
      simpa only [Equiv.symm_apply_apply] using hh
    · have hh:=(rowSetoid_chart_iff r α l b n P _ _).mp hr
      simpa only [E,Equiv.apply_symm_apply] using hh

omit [Fintype R] [Fintype I] in
theorem clean_noSingletonRows_iff (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P) :
    NoSingletonRows r α (setLength l b (n+2)) (rawInsert r l b B.layout B.side π (rawPairingEquiv r l b n P))↔
      NoSingletonRows r α (setLength l b n) (rawPairingEquiv r l b n P) := by
  unfold rawInsert
  rw [Equiv.symm_apply_apply,noSingletonPhysicalRows_chart_iff,noSingletonPhysicalRows_chart_iff]
  exact StationaryGramSource.OpenClean.noSingletonPhysicalRows_iff
    (retainedDegree r l b) (retainedAttachment α l b) B π P hP

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
