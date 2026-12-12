import graph.stationary.two_walk_clean
import graph.offdiag.schur.stationary.source
import graph.stationary.two_walk_clean_row_fibers

/-!
# Walk clean

This module collects the following parts, each in its own section:

- `walk_clean_raw`: The two-open-walk clean raw primitive inside the genuine coupled Schur source.  All other original factors, including both output sectors and every source Hermite factor, remain literal retained facto
- `walk_clean_circles`: Genuine generated circle classes for the actual distinct-copy clean primitive. Original source circles and output root circles retain their literal addresses; the two new proper colors are genuinely s
- `walk_clean_rows`: Generated row classes for the actual distinct-copy clean insertion. The conditional statement refers to literal original endpoint mates; no sample quotient, support size, or label minimum is supplied 
-/

/-! ## `walk_clean_raw` -/

section

/-! The two-open-walk clean raw primitive inside the genuine coupled
Schur source.  All other original factors, including both output sectors
and every source Hermite factor, remain literal retained factors. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type}

noncomputable def setLengths (l : I → ℕ) (b c : I) (n m : ℕ) : I → ℕ :=
  Stationary.setLength (Stationary.setLength l b n) c m

@[simp] theorem setLengths_left (l : I → ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    setLengths l b c n m b=n := by simp [setLengths,Stationary.setLength,hbc]
@[simp] theorem setLengths_right (l : I → ℕ) (b c : I) (n m : ℕ) :
    setLengths l b c n m c=m := by simp [setLengths,Stationary.setLength]
@[simp] theorem setLengths_other (l : I → ℕ) (b c j : I) (n m : ℕ)
    (hjb : j≠b) (hjc : j≠c) : setLengths l b c n m j=l j := by
  simp [setLengths,Stationary.setLength,hjb,hjc]

theorem setLengths_restore (l : I → ℕ) (b c : I) :
    setLengths l b c (l b) (l c)=l := by
  funext j
  by_cases hjc : j=c
  · subst j
    simp [setLengths,Stationary.setLength]
  · by_cases hjb : j=b
    · subst j
      simp [setLengths,Stationary.setLength,hjc]
    · simp [setLengths,Stationary.setLength,hjb,hjc]

abbrev RetainedFactor (τ : I → FramedShape) (l : I → ℕ) (b c : I) :=
  Factor τ (setLengths l b c 0 0)
noncomputable def retainedDegree (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b c : I) : RetainedFactor τ l b c → ℕ :=
  sectorDegree τ (setLengths l b c 0 0) s

noncomputable def factorForward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m → Factor τ (setLengths l b c n m)
  | .inl (.inr j)=>.inr j
  | .inl (.inl ⟨j,.inl f⟩)=>.inl ⟨j,.inl f⟩
  | .inl (.inl ⟨j,.inr (e,u)⟩)=>
      if hjb : j=b then False.elim (by
        have he:=e.isLt
        simp [setLengths,Stationary.setLength,hjb,hbc] at he)
      else if hjc : j=c then False.elim (by
        have he:=e.isLt
        simp [setLengths,Stationary.setLength,hjc] at he)
      else .inl ⟨j,.inr (⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩
  | .inr (.inl e,u)=>.inl ⟨b,.inr (⟨e.val,by
      simpa [setLengths,Stationary.setLength,hbc] using e.isLt⟩,u)⟩
  | .inr (.inr e,u)=>.inl ⟨c,.inr (⟨e.val,by
      simpa [setLengths,Stationary.setLength] using e.isLt⟩,u)⟩

noncomputable def factorBackward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    Factor τ (setLengths l b c n m) → StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m
  | .inr j=>.inl (.inr j)
  | .inl ⟨j,.inl f⟩=>.inl (.inl ⟨j,.inl f⟩)
  | .inl ⟨j,.inr (e,u)⟩=>
      if hjb : j=b then .inr (.inl ⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt⟩,u)
      else if hjc : j=c then .inr (.inr ⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjc] using e.isLt⟩,u)
      else .inl (.inl ⟨j,.inr (⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩)

theorem factorBackward_forward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m) :
    factorBackward τ l b c hbc n m (factorForward τ l b c hbc n m f)=f := by
  cases f with
  | inr f=>
    rcases f with ⟨e,u⟩
    cases e <;> simp [factorForward,factorBackward,Ne.symm hbc]
  | inl f=>
    cases f with
    | inr j=>rfl
    | inl f=>
      rcases f with ⟨j,f⟩
      cases f with
      | inl f=>rfl
      | inr f=>
        rcases f with ⟨e,u⟩
        by_cases hjb : j=b
        · have he : False := by simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt
          exact he.elim
        · by_cases hjc : j=c
          · have he : False := by simpa [setLengths,Stationary.setLength,hjc] using e.isLt
            exact he.elim
          · simp only [factorForward,factorBackward,dite_eq_right hjb,dite_eq_right hjc]

theorem factorForward_backward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) (f : Factor τ (setLengths l b c n m)) :
    factorForward τ l b c hbc n m (factorBackward τ l b c hbc n m f)=f := by
  cases f with
  | inr j=>rfl
  | inl f=>
    rcases f with ⟨j,f⟩
    cases f with
    | inl f=>rfl
    | inr f=>
      rcases f with ⟨e,u⟩
      by_cases hjb : j=b
      · subst j
        simp [factorBackward,factorForward]
      · by_cases hjc : j=c
        · subst j
          simp [factorBackward,factorForward,Ne.symm hbc]
        · simp only [factorBackward,factorForward,dite_eq_right hjb,dite_eq_right hjc]

noncomputable def factorEquiv (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m ≃ Factor τ (setLengths l b c n m) where
  toFun:=factorForward τ l b c hbc n m
  invFun:=factorBackward τ l b c hbc n m
  left_inv:=factorBackward_forward τ l b c hbc n m
  right_inv:=factorForward_backward τ l b c hbc n m

theorem factorEquiv_degree (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (f : StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m) :
    sectorDegree τ (setLengths l b c n m) s (factorEquiv τ l b c hbc n m f)=
      StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m f := by
  cases f with
  | inr f=>
    rcases f with ⟨e,u⟩
    cases e <;> rfl
  | inl f=>
    cases f with
    | inr j=>rfl
    | inl f=>
      rcases f with ⟨j,f⟩
      cases f with
      | inl f=>rfl
      | inr f=>
        rcases f with ⟨e,u⟩
        by_cases hjb : j=b
        · have he : False := by simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt
          exact he.elim
        · by_cases hjc : j=c
          · have he : False := by simpa [setLengths,Stationary.setLength,hjc] using e.isLt
            exact he.elim
          · change sectorDegree τ _ s (factorForward τ l b c hbc n m (.inl (.inl ⟨j,.inr (e,u)⟩)))=_
            rw [factorForward,dite_eq_right hjb,dite_eq_right hjc]
            rfl

noncomputable def slotEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m) ≃
      GlobalSlots (sectorDegree τ (setLengths l b c n m) s) :=
  Equiv.sigmaCongr (factorEquiv τ l b c hbc n m)
    (fun f=>finCongr (factorEquiv_degree τ l s b c hbc n m f).symm)

theorem slotEquiv_factor (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m)) :
    (slotEquiv τ l s b c hbc n m z).1=factorEquiv τ l b c hbc n m z.1 := rfl

/-- Output-root original factors retain their actual sector and original
slot address; the degree-zero sector is included literally. -/
@[simp] theorem slotEquiv_root (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ) (j : I) (a : Fin (sectorDegree τ (setLengths l b c 0 0) s (.inr j))) :
    slotEquiv τ l s b c hbc n m ⟨.inl (.inr j),a⟩=⟨.inr j,a⟩ := rfl

/-- Every original source Hermite factor and source boundary H₁ factor
keeps its original identity and original within-factor slot. -/
@[simp] theorem slotEquiv_source (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ) (j : I)
    (f : (Fin (τ j).squares × Fin ((τ j).interior+2)) ⊕ Fin 2)
    (a : Fin (sectorDegree τ (setLengths l b c 0 0) s (.inl ⟨j,.inl f⟩))) :
    slotEquiv τ l s b c hbc n m ⟨.inl (.inl ⟨j,.inl f⟩),a⟩=⟨.inl ⟨j,.inl f⟩,a⟩ := rfl

noncomputable def rawColorEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m ≃
      Wick.Pairing (fun z=>(slotEquiv τ l s b c hbc n m z).1) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    apply (factorEquiv τ l b c hbc n m).injective
    simpa only [slotEquiv_factor] using hz
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    simpa only [slotEquiv_factor] using congrArg (factorEquiv τ l b c hbc n m) hz

noncomputable def rawPairingEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m ≃
      RawPairing τ (setLengths l b c n m) s :=
  (rawColorEquiv τ l s b c hbc n m).trans
    (Wick.slotPairingEquiv (slotEquiv τ l s b c hbc n m) (fun z=>z.1))

theorem rawPairingEquiv_mate (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m)) :
    (rawPairingEquiv τ l s b c hbc n m P).val (slotEquiv τ l s b c hbc n m z)=
      slotEquiv τ l s b c hbc n m (P.val z) :=
  Wick.slotPairingEquiv_apply (slotEquiv τ l s b c hbc n m) (fun z=>z.1)
    (rawColorEquiv τ l s b c hbc n m P) z

noncomputable def rawInsert (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing τ (setLengths l b c n m) s) :
    RawPairing τ (setLengths l b c (n+1) (m+1)) s :=
  rawPairingEquiv τ l s b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π
      ((rawPairingEquiv τ l s b c hbc n m).symm P))

/-- At a fixed pair of genuine copy/gap charts the complete old raw word
and the common original two-port orientation are jointly recoverable. -/
theorem rawInsert_data_injective (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2 → Fin 2) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × RawPairing τ (setLengths l b c n m) s=>
      rawInsert τ l s b c hbc p q side x.1 x.2) := by
  have hin := (Equiv.prodCongr (Equiv.refl (Equiv.Perm (Fin 2)))
    (rawPairingEquiv τ l s b c hbc n m).symm).injective
  have hmid := (StationaryTwoWalkSource.rawInsert_data_injective
    (retainedDegree τ l s b c) p q side).comp hin
  exact (rawPairingEquiv τ l s b c hbc (n+1) (m+1)).injective.comp hmid

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_circles` -/

section

/-! Genuine generated circle classes for the actual distinct-copy clean
primitive. Original source circles and output root circles retain their
literal addresses; the two new proper colors are genuinely separate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type}

abbrev RetainedCircle (τ : I → FramedShape) (l : I → ℕ) (b c : I) :=
  Circle τ (setLengths l b c 0 0)
noncomputable def retainedFactorCircle (τ : I → FramedShape) (l : I → ℕ) (b c : I) :
    RetainedFactor τ l b c → RetainedCircle τ l b c := factorCircle τ (setLengths l b c 0 0)

noncomputable def circleForward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m → Circle τ (setLengths l b c n m)
  | .inl (.inl a)=>.inl a
  | .inl (.inr (.inr j))=>.inr (.inr j)
  | .inl (.inr (.inl ⟨j,(e,u)⟩))=>
      if hjb : j=b then False.elim (by
        have he:=e.isLt
        simp [setLengths,Stationary.setLength,hjb,hbc] at he)
      else if hjc : j=c then False.elim (by
        have he:=e.isLt
        simp [setLengths,Stationary.setLength,hjc] at he)
      else .inr (.inl ⟨j,(⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩)
  | .inr (.inl e,u)=>.inr (.inl ⟨b,(⟨e.val,by
      simpa [setLengths,Stationary.setLength,hbc] using e.isLt⟩,u)⟩)
  | .inr (.inr e,u)=>.inr (.inl ⟨c,(⟨e.val,by
      simpa [setLengths,Stationary.setLength] using e.isLt⟩,u)⟩)

noncomputable def circleBackward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    Circle τ (setLengths l b c n m) → StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m
  | .inl a=>.inl (.inl a)
  | .inr (.inr j)=>.inl (.inr (.inr j))
  | .inr (.inl ⟨j,(e,u)⟩)=>
      if hjb : j=b then .inr (.inl ⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt⟩,u)
      else if hjc : j=c then .inr (.inr ⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjc] using e.isLt⟩,u)
      else .inl (.inr (.inl ⟨j,(⟨e.val,by
        simpa [setLengths,Stationary.setLength,hjb,hjc] using e.isLt⟩,u)⟩))

theorem circleBackward_forward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (a : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m) :
    circleBackward τ l b c hbc n m (circleForward τ l b c hbc n m a)=a := by
  cases a with
  | inr a=>
    rcases a with ⟨e,u⟩
    cases e <;> simp [circleForward,circleBackward,Ne.symm hbc]
  | inl a=>
    cases a with
    | inl a=>rfl
    | inr a=>
      cases a with
      | inr j=>rfl
      | inl a=>
        rcases a with ⟨j,e,u⟩
        by_cases hjb : j=b
        · have he : False := by simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt
          exact he.elim
        · by_cases hjc : j=c
          · have he : False := by simpa [setLengths,Stationary.setLength,hjc] using e.isLt
            exact he.elim
          · simp only [circleForward,circleBackward,dite_eq_right hjb,dite_eq_right hjc]

theorem circleForward_backward (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) (a : Circle τ (setLengths l b c n m)) :
    circleForward τ l b c hbc n m (circleBackward τ l b c hbc n m a)=a := by
  cases a with
  | inl a=>rfl
  | inr a=>
    cases a with
    | inr j=>rfl
    | inl a=>
      rcases a with ⟨j,e,u⟩
      by_cases hjb : j=b
      · subst j
        simp [circleBackward,circleForward]
      · by_cases hjc : j=c
        · subst j
          simp [circleBackward,circleForward,Ne.symm hbc]
        · simp only [circleBackward,circleForward,dite_eq_right hjb,dite_eq_right hjc]

noncomputable def circleEquiv (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m ≃ Circle τ (setLengths l b c n m) where
  toFun:=circleForward τ l b c hbc n m
  invFun:=circleBackward τ l b c hbc n m
  left_inv:=circleBackward_forward τ l b c hbc n m
  right_inv:=circleForward_backward τ l b c hbc n m

@[simp] theorem circleEquiv_source (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) (a : SourceCircles τ) :
    circleEquiv τ l b c hbc n m (.inl (.inl a))=.inl a := rfl
@[simp] theorem circleEquiv_output (τ : I → FramedShape) (l : I → ℕ) (b c : I)
    (hbc : b≠c) (n m : ℕ) (j : I) :
    circleEquiv τ l b c hbc n m (.inl (.inr (.inr j)))=.inr (.inr j) := rfl

theorem slotCircle_chart (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m)) :
    factorCircle τ (setLengths l b c n m) (slotEquiv τ l s b c hbc n m z).1=
      circleEquiv τ l b c hbc n m
        (StationaryTwoWalkSource.factorCircle (retainedFactorCircle τ l b c) n m z.1) := by
  rw [slotEquiv_factor]
  rcases z with ⟨f,a⟩
  cases f with
  | inr f=>
    rcases f with ⟨e,u⟩
    cases e <;> rfl
  | inl f=>
    cases f with
    | inr j=>rfl
    | inl f=>
      rcases f with ⟨j,f⟩
      cases f with
      | inl f=>cases f <;> rfl
      | inr f=>
        rcases f with ⟨e,u⟩
        by_cases hjb : j=b
        · have he : False := by simpa [setLengths,Stationary.setLength,hjb,hbc] using e.isLt
          exact he.elim
        · by_cases hjc : j=c
          · have he : False := by simpa [setLengths,Stationary.setLength,hjc] using e.isLt
            exact he.elim
          · change factorCircle τ _ (factorForward τ l b c hbc n m (.inl (.inl ⟨j,.inr (e,u)⟩)))=_
            simp [factorForward,StationaryTwoWalkSource.factorCircle,retainedFactorCircle,
              factorCircle,circleEquiv,circleForward,hjb,hjc]

section ChartKernel
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I)
  (hbc : b≠c) (n m : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)

theorem circleSetoid_forward_le :
    StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c) (retainedFactorCircle τ l b c) n m ⊥ P ≤
      Setoid.comap (circleEquiv τ l b c hbc n m)
        (circleSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)) := by
  apply Setoid.eqvGen_le
  intro a d h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)
      (slotEquiv τ l s b c hbc n m z)
    rw [rawPairingEquiv_mate,slotCircle_chart,slotCircle_chart] at hh
    exact hh
  | retained a d h=>
    change a=d at h
    subst d
    exact (circleSetoid _ _ _ _).refl _

theorem circleSetoid_backward_le :
    circleSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P) ≤
      Setoid.comap (circleEquiv τ l b c hbc n m).symm
        (StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c)
          (retainedFactorCircle τ l b c) n m ⊥ P) := by
  apply Setoid.eqvGen_le
  intro a d h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv τ l s b c hbc n m).surjective z
    change (StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c)
      (retainedFactorCircle τ l b c) n m ⊥ P).r
      ((circleEquiv τ l b c hbc n m).symm (factorCircle τ _
        ((rawPairingEquiv τ l s b c hbc n m P).val (slotEquiv τ l s b c hbc n m z)).1))
      ((circleEquiv τ l b c hbc n m).symm (factorCircle τ _ (slotEquiv τ l s b c hbc n m z).1))
    rw [rawPairingEquiv_mate,slotCircle_chart,slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.circleSetoid_mate _ _ _ _ _ _ z

theorem circleSetoid_chart_iff
    (a d : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m) :
    (StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c) (retainedFactorCircle τ l b c) n m ⊥ P).r a d ↔
      (circleSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)).r
        (circleEquiv τ l b c hbc n m a) (circleEquiv τ l b c hbc n m d) := by
  constructor
  · intro h
    exact circleSetoid_forward_le τ l s b c hbc n m P h
  · intro h
    have hh:=circleSetoid_backward_le τ l s b c hbc n m P h
    change (StationaryTwoWalkSource.circleSetoid _ _ _ _ _ P).r
      ((circleEquiv τ l b c hbc n m).symm (circleEquiv τ l b c hbc n m a))
      ((circleEquiv τ l b c hbc n m).symm (circleEquiv τ l b c hbc n m d)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c)
      (retainedFactorCircle τ l b c) n m ⊥ P) ≃
      Quotient (circleSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)) :=
  Quotient.congr (circleEquiv τ l b c hbc n m) (circleSetoid_chart_iff τ l s b c hbc n m P)
end ChartKernel

/-- The genuine actual old-circle quotient and the two fresh coordinate
classes, without any sample boundary or numerical-label premise. -/
noncomputable def insertedCircleQuotientEquiv (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b c : I) (hbc : b≠c) {n m : ℕ}
    (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m) :
    Quotient (circleSetoid τ (setLengths l b c (n+1) (m+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (m+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P))) ≃
      Quotient (circleSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)) ⊕ Fin 2 :=
  (circleQuotientChartEquiv τ l s b c hbc (n+1) (m+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)).symm.trans
    ((StationaryTwoWalkSource.circleQuotientEquiv (retainedDegree τ l s b c)
      (retainedFactorCircle τ l b c) ⊥ p q side π P).trans
        (Equiv.sumCongr (circleQuotientChartEquiv τ l s b c hbc n m P) (Equiv.refl _)))

noncomputable def actualInsertedCircleQuotientEquiv (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b c : I) (hbc : b≠c) {n m : ℕ}
    (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing τ (setLengths l b c n m) s) :
    Quotient (circleSetoid τ (setLengths l b c (n+1) (m+1)) s (rawInsert τ l s b c hbc p q side π P)) ≃
      Quotient (circleSetoid τ (setLengths l b c n m) s P) ⊕ Fin 2 := by
  simpa only [rawInsert,Equiv.apply_symm_apply] using
    insertedCircleQuotientEquiv τ l s b c hbc p q side π ((rawPairingEquiv τ l s b c hbc n m).symm P)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_rows` -/

section

/-! Generated row classes for the actual distinct-copy clean insertion.
The conditional statement refers to literal original endpoint mates; no
sample quotient, support size, or label minimum is supplied as a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type}

abbrev OtherWalkRows (l : I→ℕ) (b c : I) := Σj:{j:I // j≠b ∧ j≠c},Fin (l j.val+1)
abbrev RetainedRow (τ : I→ FramedShape) (l : I→ℕ) (b c : I) := VerticalRootPairGramWick.SourceRows τ ⊕ OtherWalkRows l b c

noncomputable def rowForward (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m→ Row τ (setLengths l b c n m)
  | .inl (.inl v)=>.inl v
  | .inl (.inr ⟨j,v⟩)=>.inr ⟨j.val,⟨v.val,by
      simpa only [setLengths_other l b c j.val n m j.property.1 j.property.2] using v.isLt⟩⟩
  | .inr (.inl v)=>.inr ⟨b,⟨v.val,by simpa only [setLengths_left l b c hbc n m] using v.isLt⟩⟩
  | .inr (.inr v)=>.inr ⟨c,⟨v.val,by simpa only [setLengths_right] using v.isLt⟩⟩

noncomputable def rowBackward (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    Row τ (setLengths l b c n m)→ StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m
  | .inl v=>.inl (.inl v)
  | .inr ⟨j,v⟩=>if hjb : j=b then .inr (.inl ⟨v.val,by
      simpa [setLengths,Stationary.setLength,hjb,hbc] using v.isLt⟩)
      else if hjc : j=c then .inr (.inr ⟨v.val,by
        simpa [setLengths,Stationary.setLength,hjc] using v.isLt⟩)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,⟨v.val,by
        simpa [setLengths,Stationary.setLength,hjb,hjc] using v.isLt⟩⟩)

 theorem rowBackward_forward (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m) :
    rowBackward τ l b c hbc n m (rowForward τ l b c hbc n m v)=v := by
  cases v with
  | inl v=>cases v with
    | inl v=>rfl
    | inr v=>
      rcases v with ⟨j,v⟩
      simp only [rowForward,rowBackward,dite_eq_right j.property.1,dite_eq_right j.property.2]
  | inr v=>cases v <;> simp [rowForward,rowBackward,Ne.symm hbc]

 theorem rowForward_backward (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (v : Row τ (setLengths l b c n m)) : rowForward τ l b c hbc n m (rowBackward τ l b c hbc n m v)=v := by
  cases v with
  | inl v=>rfl
  | inr v=>
    rcases v with ⟨j,v⟩
    by_cases hjb : j=b
    · subst j;simp [rowForward,rowBackward]
    · by_cases hjc : j=c
      · subst j;simp [rowForward,rowBackward,Ne.symm hbc]
      · simp only [rowBackward,dite_eq_right hjb,dite_eq_right hjc,rowForward]

noncomputable def rowEquiv (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m≃Row τ (setLengths l b c n m) where
  toFun:=rowForward τ l b c hbc n m
  invFun:=rowBackward τ l b c hbc n m
  left_inv:=rowBackward_forward τ l b c hbc n m
  right_inv:=rowForward_backward τ l b c hbc n m

noncomputable def retainedAttachment (τ : I→ FramedShape) (l : I→ℕ) (b c : I) :
    RetainedFactor τ l b c→ RetainedRow τ l b c ⊕ (Fin 2×Fin 2)
  | .inl ⟨j,.inl (.inl z)⟩=>.inl (.inl ⟨j,z.1⟩)
  | .inl ⟨j,.inl (.inr _)⟩=>if hjb : j=b then .inr (0,1)
      else if hjc : j=c then .inr (1,1)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,Fin.last (l j)⟩)
  | .inl ⟨j,.inr (e,u)⟩=>if hjb : j=b then False.elim (by
      have he:=e.isLt;simp [setLengths,Stationary.setLength,hjb] at he)
      else if hjc : j=c then False.elim (by
        have he:=e.isLt;simp [setLengths,Stationary.setLength,hjc] at he)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,⟨if u.val<2 then e.val else e.val+1,by
        change (if u.val<2 then e.val else e.val+1)< l j+1
        have he : e.val< l j:=by simpa [setLengths,Stationary.setLength,hjb,hjc] using e.isLt
        split_ifs <;> omega⟩⟩)
  | .inr j=>if hjb : j=b then .inr (0,0) else if hjc : j=c then .inr (1,0)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,0⟩)

 theorem factorRow_chart (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c) (n m : ℕ)
    (z : StationaryTwoWalkSource.Factor (RetainedFactor τ l b c) n m) :
    rowEquiv τ l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n m z)=
      factorRow τ (setLengths l b c n m) (factorEquiv τ l b c hbc n m z) := by
  cases z with
  | inr z=>
    rcases z with ⟨ed,u⟩
    cases ed <;> simp only [StationaryTwoWalkSource.factorRow,rowEquiv,Equiv.coe_fn_mk,rowForward,
      factorEquiv,factorForward,factorRow]
    all_goals split_ifs <;> rfl
  | inl z=>
    cases z with
    | inr j=>
      by_cases hjb : j=b
      · subst j
        simp [StationaryTwoWalkSource.factorRow,retainedAttachment,StationaryTwoWalkSource.walkEndpoint,
          rowEquiv,rowForward,factorEquiv,factorForward,factorRow]
      · by_cases hjc : j=c
        · subst j
          simp [StationaryTwoWalkSource.factorRow,retainedAttachment,StationaryTwoWalkSource.walkEndpoint,
            rowEquiv,rowForward,factorEquiv,factorForward,factorRow,Ne.symm hbc]
        · simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hjb,hjc,rowEquiv,rowForward,
            factorEquiv,factorForward,factorRow]
    | inl z=>
      rcases z with ⟨j,z⟩
      cases z with
      | inl z=>
        cases z with
        | inl z=>rfl
        | inr u=>
          by_cases hjb : j=b
          · subst j
            simp [StationaryTwoWalkSource.factorRow,retainedAttachment,StationaryTwoWalkSource.walkEndpoint,
              rowEquiv,rowForward,factorEquiv,factorForward,factorRow]
            apply Fin.ext;simp [setLengths,Stationary.setLength,hbc]
          · by_cases hjc : j=c
            · subst j
              simp [StationaryTwoWalkSource.factorRow,retainedAttachment,StationaryTwoWalkSource.walkEndpoint,
                rowEquiv,rowForward,factorEquiv,factorForward,factorRow,Ne.symm hbc]
              apply Fin.ext;simp [setLengths,Stationary.setLength]
            · simp [StationaryTwoWalkSource.factorRow,retainedAttachment,hjb,hjc,rowEquiv,rowForward,
                factorEquiv,factorForward,factorRow]
              apply Fin.ext;simp [setLengths,Stationary.setLength,hjb,hjc]
      | inr z=>
        rcases z with ⟨ed,u⟩
        by_cases hjb : j=b
        · have he : False:=by simpa [setLengths,Stationary.setLength,hjb,hbc] using ed.isLt
          exact he.elim
        · by_cases hjc : j=c
          · have he : False:=by simpa [setLengths,Stationary.setLength,hjc] using ed.isLt
            exact he.elim
          · simp only [StationaryTwoWalkSource.factorRow,retainedAttachment,dite_eq_right hjb,dite_eq_right hjc,
              Sum.map_inl,id_eq]
            dsimp only [rowEquiv,factorEquiv]
            simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hjb,dite_eq_right hjc,rowForward,factorRow]
            split_ifs <;> rfl

 theorem slotRow_chart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I)
    (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n m)) :
    rowEquiv τ l b c hbc n m (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n m z.1)=
      factorRow τ (setLengths l b c n m) (slotEquiv τ l s b c hbc n m z).1 := by
  rw [slotEquiv_factor,factorRow_chart]

section Chart
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c) (n m : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)

 theorem rowSetoid_forward_le :
    StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c) (retainedAttachment τ l b c) n m P≤
      Setoid.comap (rowEquiv τ l b c hbc n m)
        (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have he:=rowSetoid_mate τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)
      (slotEquiv τ l s b c hbc n m z)
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart] at he
    exact he

 theorem rowSetoid_backward_le :
    rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)≤
      Setoid.comap (rowEquiv τ l b c hbc n m).symm
        (StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c) (retainedAttachment τ l b c) n m P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv τ l s b c hbc n m).surjective z
    change (StationaryTwoWalkSource.rowSetoid _ _ _ _ P).r
      ((rowEquiv τ l b c hbc n m).symm (factorRow τ _
        ((rawPairingEquiv τ l s b c hbc n m P).val (slotEquiv τ l s b c hbc n m z)).1))
      ((rowEquiv τ l b c hbc n m).symm (factorRow τ _ (slotEquiv τ l s b c hbc n m z).1))
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.rowSetoid_mate _ _ _ _ P z

 theorem rowSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m) :
    (StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c) (retainedAttachment τ l b c) n m P).r x y↔
      (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)).r
        (rowEquiv τ l b c hbc n m x) (rowEquiv τ l b c hbc n m y) := by
  constructor
  · intro h;exact rowSetoid_forward_le τ l s b c hbc n m P h
  · intro h
    have he:=rowSetoid_backward_le τ l s b c hbc n m P h
    change (StationaryTwoWalkSource.rowSetoid _ _ _ _ P).r
      ((rowEquiv τ l b c hbc n m).symm (rowEquiv τ l b c hbc n m x))
      ((rowEquiv τ l b c hbc n m).symm (rowEquiv τ l b c hbc n m y)) at he
    simpa only [Equiv.symm_apply_apply] using he

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c) (retainedAttachment τ l b c) n m P)≃
      Quotient (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)) :=
  Quotient.congr (rowEquiv τ l b c hbc n m) (rowSetoid_chart_iff τ l s b c hbc n m P)
end Chart

/-- The premise lists actual original cross-copy selected endpoint mates
in the literal old-slot chart. -/
def CrossMates (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
    {n m : ℕ} (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (P : RawPairing τ (setLengths l b c n m) s) : Prop :=
  StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side
    ((rawPairingEquiv τ l s b c hbc n m).symm P)

noncomputable def insertedRowQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) {n m : ℕ} (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P) :
    Quotient (rowSetoid τ (setLengths l b c (n+1) (m+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (m+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)))≃
      Quotient (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P))⊕Fin 1 :=
  (rowQuotientChartEquiv τ l s b c hbc (n+1) (m+1) (StationaryTwoWalkSource.rawInsert _ _ _ side π P)).symm.trans
    ((StationaryTwoWalkSource.rowQuotientEquiv (retainedDegree τ l s b c) (retainedAttachment τ l b c)
        e f side π P hP).trans (Equiv.sumCongr (rowQuotientChartEquiv τ l s b c hbc n m P) (Equiv.refl _)))

noncomputable def actualInsertedRowQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) {n m : ℕ} (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing τ (setLengths l b c n m) s)
    (hP : CrossMates τ l s b c hbc e f side P) :
    Quotient (rowSetoid τ (setLengths l b c (n+1) (m+1)) s
      (rawInsert τ l s b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))≃
      Quotient (rowSetoid τ (setLengths l b c n m) s P)⊕Fin 1 := by
  simpa only [rawInsert,Equiv.apply_symm_apply] using insertedRowQuotientEquiv τ l s b c hbc e f side π
    ((rawPairingEquiv τ l s b c hbc n m).symm P) hP

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
