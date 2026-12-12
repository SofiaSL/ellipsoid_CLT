import graph.offdiag.gram.two.trace_terminal_proper_numeric
import graph.stationary.source_singleton_no_leading
import graph.stationary.source_terminal_singleton_labels
import graph.offdiag.gram.two.trace_native_crossing_count

/-!
# Trace one held singleton sites

This module collects the following parts, each in its own section:

- `trace_one_held_terminal_primitive`: INERT76, UNCOMPILED. Actual H1 one-held-root terminal numerical reader/writer. This is a local dependency of the complete Option scanner, not that scanner or a whole covariance estimate. All labels ar
- `trace_interior_proper_numeric`: INERT76. Genuine H1 interior proper-label and numerical word primitive. Only protected/copy1/path proper pairs occur, never source injections.
- `trace_one_held_singleton_sites`: INERT76. Actual H1 singleton primitive at EVERY unheld site, including last. Held source pair and SAME numerical NoLeading domain are preserved.
-/

/-! ## `trace_one_held_terminal_primitive` -/

section

/-! INERT76, UNCOMPILED. Actual H1 one-held-root terminal numerical
reader/writer. This is a local dependency of the complete Option scanner,
not that scanner or a whole covariance estimate. All labels are the real
proper quotient labels, permitting arbitrary unrelated coincidences. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof StationaryGramSource.LeadingInterval
variable {n ell d m : ℕ}

abbrev OneHeldWord (n ell d m : ℕ) :=
  ΣP : NativeRaw n ell,{Y : ChartLabels P d m // ChartCircleProper P Y.2}

noncomputable def oneHeldActualWordEquiv (e0 : Fin (n+1)) :
    OneHeldWord n ell d m≃ActualNumericWord (n+1) ell d m :=
  ((Equiv.sigmaCongr (Equiv.refl _) (fun P=>(numericLabelsEquiv e0 P).symm)).trans
    (Equiv.sigmaCongr (rawEquiv e0) (fun _=>Equiv.refl _)))

abbrev TerminalPrimitiveInput (n ell d m : ℕ) :=
  Equiv.Perm (Fin 2)×(OneHeldWord n ell d m×Fin m)

abbrev TerminalPrimitiveOutput (n ell d m : ℕ) :=
  {W : OneHeldWord (n+1) ell d m //
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
      (retainedAttachment ell) W.1
        (StationaryGramSource.terminalRowEquiv (RetainedRow ell) n (.inr (0 : Fin 1)))}

noncomputable def terminalPrimitiveWord (X : TerminalPrimitiveInput n ell d m) :
    OneHeldWord (n+1) ell d m :=
  ⟨StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell)
      (fun _=>rfl) X.1 X.2.1.1,
    (terminalProperNumericalLabelsEquiv X.1 X.2.1.1).symm (X.2.1.2,X.2.2)⟩

noncomputable def terminalPrimitiveOutput (X : TerminalPrimitiveInput n ell d m) :
    TerminalPrimitiveOutput n ell d m :=
  ⟨terminalPrimitiveWord X,StationaryGramSource.terminalRawInsert_generated_singleton
    (retainedDegree ell) (retainedAttachment ell) (terminalBoundary ell)
    (fun _=>rfl) terminalBoundary_attachment terminalBoundary_exhaustive X.1 X.2.1.1⟩

private theorem terminalPrimitiveOutput_injective :
    Function.Injective (terminalPrimitiveOutput (n:=n) (ell:=ell) (d:=d) (m:=m)) := by
  rintro ⟨π,⟨⟨P,Y⟩,v⟩⟩ ⟨ρ,⟨⟨Q,Z⟩,w⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hr:=congrArg (fun W : OneHeldWord (n+1) ell d m=>W.1) hw
  change StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell)
      (fun _=>rfl) π P=StationaryGramSource.terminalRawInsert (retainedDegree ell)
        (terminalBoundary ell) (fun _=>rfl) ρ Q at hr
  have hp : (π,P)=(ρ,Q) := StationaryGramSource.terminalRawInsert_joint_injective
    (retainedDegree ell) (terminalBoundary ell) (fun _=>rfl) hr
  have hπ:=congrArg Prod.fst hp
  have hP:=congrArg Prod.snd hp
  dsimp only at hπ hP
  subst ρ
  subst Q
  have hY:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (terminalProperNumericalLabelsEquiv π P).symm (Y,v)=
    (terminalProperNumericalLabelsEquiv π P).symm (Z,w) at hY
  have hz:=(terminalProperNumericalLabelsEquiv π P).symm.injective hY
  cases hz
  rfl

theorem oneHeldWord_cast_eq {P Q : NativeRaw (n+1) ell} (h : P=Q)
    (Y : {Y : ChartLabels Q d m // ChartCircleProper Q Y.2}) :
    (⟨P,h.symm ▸ Y⟩ : OneHeldWord (n+1) ell d m)=⟨Q,Y⟩ := by
  cases h
  rfl

private theorem terminalPrimitiveOutput_surjective :
    Function.Surjective (terminalPrimitiveOutput (n:=n) (ell:=ell) (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,hs⟩
  have hd : Y.val.2 (Quotient.mk _ (.inl (retainedFactorCircle ell (terminalBoundary ell 0)))) ≠ 
      Y.val.2 (Quotient.mk _ (.inl (retainedFactorCircle ell (terminalBoundary ell 1)))) := by
    exact Y.property.1
  let E:=StationaryGramSource.terminalActualPortEquiv (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ (terminalBoundary ell) (fun _=>rfl)
    terminalBoundary_attachment terminalBoundary_exhaustive Q Y.val hs hd
  let P:=StationaryGramSource.terminalActualErasedRaw (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ (terminalBoundary ell) (fun _=>rfl)
    terminalBoundary_attachment terminalBoundary_exhaustive Q Y.val hs hd
  have hr : StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell)
      (fun _=>rfl) E P=Q := StationaryGramSource.terminalActualErasedRaw_rebuild
    (retainedDegree ell) (retainedAttachment ell) (retainedFactorCircle ell) ⊥
    (terminalBoundary ell) (fun _=>rfl) terminalBoundary_attachment terminalBoundary_exhaustive Q Y.val hs hd
  let Y' : {Z : ChartLabels (StationaryGramSource.terminalRawInsert (retainedDegree ell)
      (terminalBoundary ell) (fun _=>rfl) E P) d m // ChartCircleProper _ Z.2} := hr.symm ▸ Y
  let Z:=(terminalProperNumericalLabelsEquiv E P) Y'
  refine ⟨(E,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell)
    (fun _=>rfl) E P,(terminalProperNumericalLabelsEquiv E P).symm Z⟩ :
      OneHeldWord (n+1) ell d m)=⟨Q,Y⟩
  have hz:=(terminalProperNumericalLabelsEquiv E P).symm_apply_apply Y'
  change (terminalProperNumericalLabelsEquiv E P).symm Z=Y' at hz
  rw [hz]
  exact oneHeldWord_cast_eq hr Y

/-- Every actual terminal singleton and every proper lower word occurs
exactly once, with the true recovered pi and one sample label. -/
noncomputable def oneHeldTerminalPrimitiveEquiv :
    TerminalPrimitiveInput n ell d m≃TerminalPrimitiveOutput n ell d m :=
  Equiv.ofBijective terminalPrimitiveOutput
    ⟨terminalPrimitiveOutput_injective,terminalPrimitiveOutput_surjective⟩

theorem oneHeldTerminalPrimitiveEquiv_raw (X : TerminalPrimitiveInput n ell d m) :
    (oneHeldTerminalPrimitiveEquiv X).val.1=StationaryGramSource.terminalRawInsert
      (retainedDegree ell) (terminalBoundary ell) (fun _=>rfl) X.1 X.2.1.1 := rfl

/-- The properness certificate is derived from this SAME numerical word. -/
def oneHeldWordGramProper (W : OneHeldWord n ell d m) :
    GramProper (retainedDegree ell) (retainedFactorCircle ell) ⊥ W.1 :=
  gramProper_of_label_distinct (retainedDegree ell) (retainedFactorCircle ell) ⊥ W.1
    W.2.val.2 W.2.property.2.2

def OneHeldNoLeading (W : OneHeldWord n ell d m) : Prop :=
  NoLeading (retainedDegree ell) (retainedFactorCircle ell) ⊥ W.1 (oneHeldWordGramProper W)

theorem terminalPrimitiveWord_noLeading_iff (X : TerminalPrimitiveInput n ell d m) :
    OneHeldNoLeading (terminalPrimitiveWord X) ↔ OneHeldNoLeading X.2.1 :=
  StationaryGramSource.LeadingInterval.terminalRawInsert_noLeading_iff
    (retainedDegree ell) (retainedFactorCircle ell) ⊥ (terminalBoundary ell)
    (fun _=>rfl) X.1 X.2.1.1 (oneHeldWordGramProper X.2.1)
      (oneHeldWordGramProper (terminalPrimitiveWord X))

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_interior_proper_numeric` -/

section

/-! INERT76. Genuine H1 interior proper-label and numerical word primitive.
Only protected/copy1/path proper pairs occur, never source injections. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
open VerticalRootPairGramWick.FreeInterval
variable {n ell d m : ℕ}
section Interior
variable (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell)
abbrev InteriorUpperLabels := ChartLabels (StationaryGramSource.singletonRawInsert (retainedDegree ell) e π P) d m
noncomputable def interiorSplit (X : InteriorUpperLabels e π P (d:=d) (m:=m)) : ChartLabels P d m×Fin m :=
  StationaryGramSource.singletonLabelsSplit (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ e π P X
noncomputable def interiorMerge (Y : ChartLabels P d m×Fin m) : InteriorUpperLabels e π P (d:=d) (m:=m) :=
  StationaryGramSource.singletonLabelsMerge (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ e π P Y
private theorem interiorSplit_source (X : InteriorUpperLabels e π P (d:=d) (m:=m)) (c : RetainedCircle ell) :
    (interiorSplit e π P X).1.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) := by
  change (StationaryGramSource.singletonLabelsSplit _ _ _ _ e π P X).1.2 (Quotient.mk _ (.inl c))=_
  rw [StationaryGramSource.singletonLabelsSplit_old_circle,StationaryGramSource.singletonCircleSection_source]
private theorem interiorMerge_source (Y : ChartLabels P d m) (x : Fin m) (c : RetainedCircle ell) :
    (interiorMerge e π P (Y,x)).2 (Quotient.mk _ (.inl c))=Y.2 (Quotient.mk _ (.inl c)) := by
  change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inl c)))=_
  rw [StationaryGramSource.singletonCircleCollapse_source]
theorem interiorSplit_proper (X : InteriorUpperLabels e π P (d:=d) (m:=m))
    (hX : ChartCircleProper _ X.2) : ChartCircleProper P (interiorSplit e π P X).1.2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [interiorSplit_source] using hX.1
  · intro a;simpa only [interiorSplit_source] using hX.2.1 a
  · intro a
    change X.2 ((StationaryGramSource.singletonCircleQuotientEquiv _ _ ⊥ e π P).symm (Quotient.mk _ (.inr (a,0)))) ≠ 
      X.2 ((StationaryGramSource.singletonCircleQuotientEquiv _ _ ⊥ e π P).symm (Quotient.mk _ (.inr (a,1))))
    rw [StationaryGramSource.singletonCircleQuotient_symm_old,StationaryGramSource.singletonCircleQuotient_symm_old,
      StationaryGramSource.singletonCircleSection_gram,StationaryGramSource.singletonCircleSection_gram]
    exact hX.2.2 (oldEdge (t:=1) e.succ a)
private theorem interior_port_injective (Y : ChartLabels P d m) (hY : ChartCircleProper P Y.2) :
    Function.Injective (fun u : Fin 2=>Y.2 (Quotient.mk _ (.inr (e,u)))) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hY.2.2 e h)
  · exact False.elim (hY.2.2 e h.symm)
  · rfl
theorem interiorMerge_proper (Y : ChartLabels P d m) (hY : ChartCircleProper P Y.2) (x : Fin m) :
    ChartCircleProper _ (interiorMerge e π P (Y,x)).2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [interiorMerge_source] using hY.1
  · intro a;simpa only [interiorMerge_source] using hY.2.1 a
  · intro a
    change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,0)))) ≠ 
      Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,1))))
    obtain ⟨w,hw⟩:=(edgeEquiv (t:=1) e.succ).surjective a
    cases w with
    | inl w=>
      change oldEdge (t:=1) e.succ w=a at hw
      subst a
      rw [StationaryGramSource.singletonCircleCollapse_old,StationaryGramSource.singletonCircleCollapse_old]
      exact hY.2.2 w
    | inr w=>
      have hw0 : w=0 := Subsingleton.elim _ _
      subst w
      have ha : a=e.succ := hw.symm.trans (by apply Fin.ext;rfl)
      rw [ha,StationaryGramSource.singletonCircleCollapse_new,StationaryGramSource.singletonCircleCollapse_new]
      intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (π.symm.injective (interior_port_injective e P Y hY h))
noncomputable def interiorProperLabelsEquiv :
    {X : InteriorUpperLabels e π P (d:=d) (m:=m) // ChartCircleProper _ X.2}≃
      {Y : ChartLabels P d m // ChartCircleProper P Y.2}×Fin m where
  toFun X:=(⟨(interiorSplit e π P X.val).1,interiorSplit_proper e π P X.val X.property⟩,(interiorSplit e π P X.val).2)
  invFun Y:=⟨interiorMerge e π P (Y.1.val,Y.2),interiorMerge_proper e π P Y.1.val Y.1.property Y.2⟩
  left_inv X:=by apply Subtype.ext;exact StationaryGramSource.singletonLabelsMerge_split _ _ _ _ e π P X.val
  right_inv Y:=by
    have h : interiorSplit e π P (interiorMerge e π P (Y.1.val,Y.2))=(Y.1.val,Y.2) :=
      StationaryGramSource.singletonLabelsSplit_merge _ _ _ _ e π P (Y.1.val,Y.2)
    apply Prod.ext
    · apply Subtype.ext
      change (interiorSplit e π P (interiorMerge e π P (Y.1.val,Y.2))).1=Y.1.val
      exact congrArg (fun Z : ChartLabels P d m×Fin m=>Z.1) h
    · change (interiorSplit e π P (interiorMerge e π P (Y.1.val,Y.2))).2=Y.2
      exact congrArg (fun Z : ChartLabels P d m×Fin m=>Z.2) h
end Interior

section Primitive
variable (e : Fin n)
abbrev InteriorPrimitiveOutput := {W : OneHeldWord (n+1) ell d m //
  StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) W.1
    (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))}
noncomputable def interiorPrimitiveWord (X : TerminalPrimitiveInput n ell d m) : OneHeldWord (n+1) ell d m :=
  ⟨StationaryGramSource.singletonRawInsert (retainedDegree ell) e X.1 X.2.1.1,
    (interiorProperLabelsEquiv e X.1 X.2.1.1).symm (X.2.1.2,X.2.2)⟩
noncomputable def interiorPrimitiveOutput (X : TerminalPrimitiveInput n ell d m) : InteriorPrimitiveOutput e (ell:=ell) (d:=d) (m:=m) :=
  ⟨interiorPrimitiveWord e X,StationaryGramSource.singletonRawInsert_generated_singleton
    (retainedDegree ell) (retainedAttachment ell) e X.1 X.2.1.1⟩
private theorem interiorPrimitiveOutput_injective : Function.Injective (interiorPrimitiveOutput e (ell:=ell) (d:=d) (m:=m)) := by
  rintro ⟨π,⟨⟨P,Y⟩,v⟩⟩ ⟨ρ,⟨⟨Q,Z⟩,w⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hr:=congrArg (fun W : OneHeldWord (n+1) ell d m=>W.1) hw
  change StationaryGramSource.singletonRawInsert (retainedDegree ell) e π P=
    StationaryGramSource.singletonRawInsert (retainedDegree ell) e ρ Q at hr
  have hp : (π,P)=(ρ,Q) := StationaryGramSource.singletonRawInsert_joint_injective (retainedDegree ell) e hr
  have hπ:=congrArg Prod.fst hp
  have hP:=congrArg Prod.snd hp
  dsimp only at hπ hP
  subst ρ;subst Q
  have hy:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (interiorProperLabelsEquiv e π P).symm (Y,v)=(interiorProperLabelsEquiv e π P).symm (Z,w) at hy
  have hz:=(interiorProperLabelsEquiv e π P).symm.injective hy
  cases hz;rfl
private theorem interiorPrimitiveOutput_surjective : Function.Surjective (interiorPrimitiveOutput e (ell:=ell) (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,hs⟩
  let hd:=Y.property.2.2 e.succ
  let E:=StationaryGramSource.singletonActualPortEquiv (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ e Q Y.val hs hd
  let P:=StationaryGramSource.singletonActualErasedRaw (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ e Q Y.val hs hd
  have hr : StationaryGramSource.singletonRawInsert (retainedDegree ell) e E.symm P=Q :=
    StationaryGramSource.singletonActualErasedRaw_rebuild (retainedDegree ell) (retainedAttachment ell)
      (retainedFactorCircle ell) ⊥ e Q Y.val hs hd
  let Y' : {Z : ChartLabels (StationaryGramSource.singletonRawInsert (retainedDegree ell) e E.symm P) d m //
      ChartCircleProper _ Z.2} := hr.symm ▸ Y
  let Z:=(interiorProperLabelsEquiv e E.symm P) Y'
  refine ⟨(E.symm,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨StationaryGramSource.singletonRawInsert (retainedDegree ell) e E.symm P,
    (interiorProperLabelsEquiv e E.symm P).symm Z⟩ : OneHeldWord (n+1) ell d m)=⟨Q,Y⟩
  have hz:=(interiorProperLabelsEquiv e E.symm P).symm_apply_apply Y'
  change (interiorProperLabelsEquiv e E.symm P).symm Z=Y' at hz
  rw [hz]
  exact oneHeldWord_cast_eq hr Y
noncomputable def oneHeldInteriorPrimitiveEquiv : TerminalPrimitiveInput n ell d m≃InteriorPrimitiveOutput e (ell:=ell) (d:=d) (m:=m) :=
  Equiv.ofBijective (interiorPrimitiveOutput e (ell:=ell))
    ⟨interiorPrimitiveOutput_injective e (ell:=ell),interiorPrimitiveOutput_surjective e (ell:=ell)⟩
end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_one_held_singleton_sites` -/

section

/-! INERT76. Actual H1 singleton primitive at EVERY unheld site, including
last. Held source pair and SAME numerical NoLeading domain are preserved. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
open VerticalRootPairGramWick.FreeInterval
variable {n ell d m : ℕ}

abbrev OneHeldToken (m : ℕ) := Equiv.Perm (Fin 2)×Fin m

def oneHeldSiteRow (i : Fin (n+1)) : NativeRow (n+1) ell := .inr ⟨i.val+1,by have hi:=i.isLt;omega⟩
private theorem siteRow_internal (i : Fin (n+1)) (hi : i.val < n) :
    StationaryGramSource.singletonRowEquiv (R:=RetainedRow ell) (⟨i.val,hi⟩ : Fin n) (.inr (0 : Fin 1))=
      oneHeldSiteRow (ell:=ell) i := by
  change StationaryGramSource.rowEquiv (t:=1) (⟨i.val,hi⟩ : Fin n).castSucc (.inr (0 : Fin 1))=_
  rw [StationaryGramSource.rowEquiv_new]
  apply congrArg Sum.inr;apply Fin.ext;rfl
private theorem siteRow_terminal (i : Fin (n+1)) (hi : ¬i.val < n) :
    StationaryGramSource.terminalRowEquiv (RetainedRow ell) n (.inr (0 : Fin 1))=
      oneHeldSiteRow (ell:=ell) i := by
  rw [StationaryGramSource.terminalRowEquiv_new]
  apply congrArg Sum.inr;apply Fin.ext;have h:=i.isLt;change n+1=i.val+1;omega
abbrev OneHeldSiteOutput (i : Fin (n+1)) := {W : OneHeldWord (n+1) ell d m //
  StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) W.1 (oneHeldSiteRow i)}
noncomputable def oneHeldSiteEquiv (i : Fin (n+1)) : TerminalPrimitiveInput n ell d m≃OneHeldSiteOutput i (ell:=ell) (d:=d) (m:=m) := by
  by_cases hi : i.val < n
  · let e : Fin n:=⟨i.val,hi⟩
    refine (oneHeldInteriorPrimitiveEquiv e).trans (Equiv.subtypeEquivRight (fun W=>?_))
    change StationaryGramSource.PhysicalRowSingleton _ _ W.1
      (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1))) ↔ _
    rw [siteRow_internal i hi]
  · refine oneHeldTerminalPrimitiveEquiv.trans (Equiv.subtypeEquivRight (fun W=>?_))
    change StationaryGramSource.PhysicalRowSingleton _ _ W.1
      (StationaryGramSource.terminalRowEquiv _ n (.inr (0 : Fin 1))) ↔ _
    rw [siteRow_terminal i hi]
noncomputable def oneHeldSiteWord (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) : OneHeldWord (n+1) ell d m :=
  (oneHeldSiteEquiv i X).val
theorem oneHeldSiteWord_injective (i : Fin (n+1)) : Function.Injective (oneHeldSiteWord i (ell:=ell) (d:=d) (m:=m)) := by
  intro X Y h;exact (oneHeldSiteEquiv i).injective (Subtype.ext h)
theorem oneHeldSiteWord_singleton (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (oneHeldSiteWord i X).1 (oneHeldSiteRow i) := (oneHeldSiteEquiv i X).property
theorem oneHeldSiteWord_internal (i : Fin (n+1)) (hi : i.val < n) (X : TerminalPrimitiveInput n ell d m) :
    oneHeldSiteWord i X=interiorPrimitiveWord (⟨i.val,hi⟩ : Fin n) X := by
  unfold oneHeldSiteWord oneHeldSiteEquiv;simp only [dite_eq_left hi,Equiv.trans_apply];rfl
theorem oneHeldSiteWord_terminal (i : Fin (n+1)) (hi : ¬i.val < n) (X : TerminalPrimitiveInput n ell d m) :
    oneHeldSiteWord i X=terminalPrimitiveWord X := by
  unfold oneHeldSiteWord oneHeldSiteEquiv;simp only [dite_eq_right hi,Equiv.trans_apply];rfl

def oneHeldRetainedRow (i : Fin (n+1)) : NativeRow n ell → NativeRow (n+1) ell
  | .inl r=>.inl r
  | .inr q=>.inr ⟨if i.val < q.val then q.val+1 else q.val,by have hq:=q.isLt;split_ifs <;> omega⟩
private theorem retainedRow_internal (i : Fin (n+1)) (hi : i.val < n) (v : NativeRow n ell) :
    StationaryGramSource.singletonRowEquiv (⟨i.val,hi⟩ : Fin n) (.inl v)=oneHeldRetainedRow i v := by
  cases v with
  | inl r=>rfl
  | inr q=>
    change StationaryGramSource.rowEquiv (t:=1) (⟨i.val,hi⟩ : Fin n).castSucc (.inl (.inr q))=_
    rw [StationaryGramSource.rowEquiv_walk]
    apply congrArg Sum.inr;apply Fin.ext;rfl
private theorem retainedRow_terminal (i : Fin (n+1)) (hi : ¬i.val < n) (v : NativeRow n ell) :
    StationaryGramSource.terminalRowEquiv (RetainedRow ell) n (.inl v)=oneHeldRetainedRow i v := by
  cases v with
  | inl r=>rfl
  | inr q=>
    rw [StationaryGramSource.terminalRowEquiv_walk]
    apply congrArg Sum.inr;apply Fin.ext
    change q.val=(if i.val < q.val then q.val+1 else q.val)
    rw [ite_eq_right (by have hi':=i.isLt;have hq:=q.isLt;omega)]
theorem oneHeldSiteWord_old_singleton_iff (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) (v : NativeRow n ell) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (oneHeldSiteWord i X).1 (oneHeldRetainedRow i v) ↔ 
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) X.2.1.1 v := by
  by_cases hi : i.val < n
  · rw [oneHeldSiteWord_internal i hi X,←retainedRow_internal i hi v]
    exact StationaryGramSource.singletonPhysicalRow_old_iff _ _ (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1 v
  · rw [oneHeldSiteWord_terminal i hi X,←retainedRow_terminal i hi v]
    exact StationaryGramSource.terminalPhysicalRow_old_iff _ _ (terminalBoundary ell) (fun _=>rfl)
      terminalBoundary_attachment terminalBoundary_exhaustive X.1 X.2.1.1 v

theorem oneHeldSiteWord_noLeading_iff (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) :
    OneHeldNoLeading (oneHeldSiteWord i X) ↔ OneHeldNoLeading X.2.1 := by
  by_cases hi : i.val < n
  · rw [oneHeldSiteWord_internal i hi X]
    exact StationaryGramSource.LeadingInterval.singletonRawInsert_noLeading_iff _ _ ⊥
      (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1 (oneHeldWordGramProper X.2.1)
        (oneHeldWordGramProper (interiorPrimitiveWord (⟨i.val,hi⟩ : Fin n) X))
  · rw [oneHeldSiteWord_terminal i hi X]
    exact terminalPrimitiveWord_noLeading_iff X

def heldAnchor (W : OneHeldWord n ell d m) (u : Fin 4) (z : GramWickSlot ell) : Prop :=
  W.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z

private theorem interior_held_anchor_iff (e : Fin n) (X : TerminalPrimitiveInput n ell d m) (u : Fin 4) (z : GramWickSlot ell) :
    heldAnchor (interiorPrimitiveWord e X) u z ↔ heldAnchor X.2.1 u z := by
  let E:=StationaryGramSource.singletonSlotEquiv (retainedDegree ell) e X.1
  have hheld : E (.inl (protectedSourceSlot ell n u))=protectedSourceSlot ell (n+1) u :=
    StationaryGramSource.singletonSlotEquiv_source (retainedDegree ell) e X.1
      (Sum.inl u : RetainedFactor ell) (0 : Fin 1)
  have hright : E (.inl (nativeRightSlot ell n z))=nativeRightSlot ell (n+1) z :=
    StationaryGramSource.singletonSlotEquiv_source (retainedDegree ell) e X.1
      (Sum.inr z.1 : RetainedFactor ell) z.2
  change (StationaryGramSource.singletonRawInsert _ e X.1 X.2.1.1).val
    (protectedSourceSlot ell (n+1) u)=nativeRightSlot ell (n+1) z ↔
      X.2.1.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z
  rw [←hheld,StationaryGramSource.singletonRawInsert_old,←hright]
  constructor
  · intro h;exact Sum.inl.inj (E.injective h)
  · intro h;exact congrArg E (congrArg Sum.inl h)
theorem oneHeldSiteWord_anchor_iff (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m)
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    heldAnchor (oneHeldSiteWord i X) u z ↔ heldAnchor X.2.1 u z := by
  by_cases hi : i.val < n
  · rw [oneHeldSiteWord_internal i hi X]
    exact interior_held_anchor_iff (⟨i.val,hi⟩ : Fin n) X u z
  · rw [oneHeldSiteWord_terminal i hi X]
    change (StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell)
      (fun _=>rfl) X.1 X.2.1.1).val (protectedSourceSlot ell (n+1) u)=
        nativeRightSlot ell (n+1) z ↔
      X.2.1.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z
    exact terminal_held_cross_anchor_iff X.1 X.2.1.1 u hu z

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end
