import graph.vertical.root.pair.leading.graft_maximality
import graph.vertical.root.pair.retained.leading_graft_iff
import graph.vertical.root.pair.independent.gap_builder

/-!
# Leading interval lift

This module collects the following parts, each in its own section:

- `gap_parser_stability`: Genuine maximal-parser stability for descending native gap insertion. A lower prefix without leading intervals gives the new component its true maximality. Every actual later maximal component remains
- `gap_component_transport`: Existing actual maximal components survive all earlier native gaps. The only interval address here is the literal translated original interval; no component correspondence is supplied as a hypothesis.
- `gap_late_recovery`: The literal retained boundary between the native inserted prefix and an existing later component cannot be the end of a new maximal component. This is derived by reflecting true maximal intervals thro
- `leading_interval_lift`: A genuine leading interval survives a leading graft in its own copy, with every retained original slot still on the resulting leading interval. The three cases use literal before/after/containing inte
-/

/-! ## `gap_parser_stability` -/

section

/-! Genuine maximal-parser stability for descending native gap insertion.
A lower prefix without leading intervals gives the new component its true
maximality. Every actual later maximal component remains maximal, with
its literal interval shifted by the inserted length. These are statements
about the actual original raw decoder, with no parser or inverse premise. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 def LeadingStartLowerBound (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {d m : ℕ} (X : Word τ k next d m l) (b : B) (r : ℕ) : Prop :=
  ∀ I : LinearSite l,I.1=b → LeadingAt τ k next X.1 X.2 I → r ≤ I.start

 theorem rawInsert_leading_start_lower_bound (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {t d m d' m' : ℕ} (b : B) (p : Fin (l b+1))
    (ht : 0 < t) (C : GramZeroDefectSlice t) (X : Word τ k next d m l)
    (Y : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) d' m')
    (hf : LeadingStartLowerBound τ k next X b (p.val+1)) :
    LeadingStartLowerBound τ k next (⟨rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1,Y⟩ :
      Word τ k next d' m' (growLength l b t)) b p.val := by
  have hfree : NoLeadingAtGap τ k next X.1 X.2 b p := by
    intro I hc hI hg
    have h:=hf I hc hI
    omega
  have hmax:=rawInsert_graftSite_maximal τ k next b p ht C X.1 X.2 Y hfree
  intro I hc hI
  by_contra hb
  have hs : I.start < p.val := by omega
  obtain ⟨J,hJ,hIJ⟩ := exists_maximal_leading τ k next _ Y I hI
  have hJc : J.1=b := hIJ.1.symm.trans hc
  have hJs : J.start < p.val := lt_of_le_of_lt hIJ.2.1 hs
  have hne : graftSite l b p ht ≠ J := by
    intro he
    have he':=(congrArg LinearSite.start he)
    change p.val=J.start at he'
    omega
  have hsep:=maximal_leading_separated τ k next _ Y (graftSite l b p ht) J hmax hJ hJc.symm hne
  have hJt : J.stop < p.val := by
    rcases hsep with hsep|hsep
    · change p.val+t < J.start at hsep
      omega
    · exact hsep
  rcases J with ⟨c,⟨⟨a,z⟩,haz⟩⟩
  change c=b at hJc
  subst c
  change z.val < p.val at hJt
  change a.val < z.val at haz
  have hp:=p.isLt
  have haz' : a.val < z.val := haz
  let K : LinearSite l := ⟨b,⟨(⟨a.val,by omega⟩,⟨z.val,by omega⟩),haz'⟩⟩
  have hKp : K.stop ≤ p.val := by change z.val ≤ p.val;exact Nat.le_of_lt hJt
  have he : beforeGraftSite (t:=t) K p hKp=⟨b,⟨(a,z),haz⟩⟩ := by
    refine site_ext _ _ ?_ ?_ ?_ <;> rfl
  have hKL:= (beforeGraftSite_leading_iff τ k next K p hKp (gramMinimalConfigurationRaw C.val)
    X.1 X.2 Y).mp (he.symm ▸ hJ.1)
  have hh:=hf K rfl hKL
  change p.val+1 ≤ a.val at hh
  change a.val < p.val at hJs
  omega

 theorem rawInsert_later_maximal (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {t d m d' m' : ℕ} (I : LinearSite l) (p : Fin (l I.1+1))
    (hp : p.val < I.start) (ht : 0 < t) (C : GramZeroDefectSlice t)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l I.1 t) next
      (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) d' m')
    (hI : MaximalLeading τ k next P X I)
    (hgraft : MaximalLeading τ k next (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) Y
      (graftSite l I.1 p ht)) :
    MaximalLeading τ k next (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) Y
      (afterGraftSite (t:=t) I p hp.le) := by
  let U:=afterGraftSite (t:=t) I p hp.le
  have hUL:=afterGraftSite_leading τ k next I p hp.le (gramMinimalConfigurationRaw C.val) P X Y hI.1
  obtain ⟨J,hJ,hUJ⟩ := exists_maximal_leading τ k next _ Y U hUL
  have hJc : J.1=I.1 := hUJ.1.symm
  have hUne : graftSite l I.1 p ht ≠ J := by
    intro he
    have hs:=hUJ.2.2
    rw [←he] at hs
    change I.stop+t ≤ p.val+t at hs
    have hpos:=I.2.property
    change I.start < I.stop at hpos
    omega
  have hsep:=maximal_leading_separated τ k next _ Y (graftSite l I.1 p ht) J hgraft hJ hJc.symm hUne
  have hJs : p.val+t < J.start := by
    rcases hsep with hsep|hsep
    · exact hsep
    · have hs:=hUJ.2.2
      have hpos:=I.2.property
      change I.start < I.stop at hpos
      change I.stop+t ≤ J.stop at hs
      change J.stop < p.val at hsep
      omega
  rcases J with ⟨c,⟨⟨a,z⟩,haz⟩⟩
  change c=I.1 at hJc
  subst c
  change a.val < z.val at haz
  have hp0:=p.isLt
  have hz0 : z.val < l I.1+t+1 := by
    simpa only [growLength_same] using z.isLt
  have haz' : a.val-t < z.val-t := by
    change p.val+t < a.val at hJs
    omega
  let K : LinearSite l := ⟨I.1,⟨(⟨a.val-t,by
      have ha : a.val < l I.1+t+1 := by simpa only [growLength_same] using a.isLt
      omega⟩,
    ⟨z.val-t,by omega⟩),haz'⟩⟩
  have hKp : p.val ≤ K.start := by change p.val ≤ a.val-t;change p.val+t < a.val at hJs;omega
  have he : afterGraftSite (t:=t) K p hKp=⟨I.1,⟨(a,z),haz⟩⟩ := by
    refine site_ext _ _ ?_ ?_ ?_
    · rfl
    · change a.val-t+t=a.val
      change p.val+t < a.val at hJs
      omega
    · change z.val-t+t=z.val
      change p.val+t < a.val at hJs
      omega
  have hKL:= (afterGraftSite_leading_iff τ k next K p hKp (gramMinimalConfigurationRaw C.val)
    P X Y).mp (he.symm ▸ hJ.1)
  have hIK : Inside I K := by
    refine ⟨rfl,?_,?_⟩
    · have h:=hUJ.2.1
      change a.val ≤ I.start+t at h
      change a.val-t ≤ I.start
      omega
    · have h:=hUJ.2.2
      change I.stop+t ≤ z.val at h
      change I.stop ≤ z.val-t
      omega
  have hKI:=hI.2 K hKL hIK
  have hJU : (⟨I.1,⟨(a,z),haz⟩⟩ : LinearSite (growLength l I.1 t))=U := by
    have hs:=congrArg LinearSite.start hKI
    have hz:=congrArg LinearSite.stop hKI
    change a.val-t=I.start at hs
    change z.val-t=I.stop at hz
    refine site_ext _ _ ?_ ?_ ?_
    · rfl
    · change a.val=I.start+t
      change p.val+t < a.val at hJs
      omega
    · change z.val=I.stop+t
      change p.val+t < a.val at hJs
      omega
  exact (congrArg (fun V : LinearSite (growLength l I.1 t) =>
    MaximalLeading τ k next (rawInsert τ k l I.1 p (gramMinimalConfigurationRaw C.val) P) Y V) hJU).mp hJ

 theorem rawInsert_maximal_leading_iff (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {t d m d' m' : ℕ} (b : B) (p : Fin (l b+1))
    (ht : 0 < t) (C : GramZeroDefectSlice t) (X : Word τ k next d m l)
    (Y : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) d' m')
    (hf : LeadingStartLowerBound τ k next X b (p.val+1))
    (J : LinearSite (growLength l b t)) (hc : J.1=b) :
    MaximalLeading τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y J ↔
      J=graftSite l b p ht ∨
      ∃ (az : {az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val})
        (hpK : p.val < LinearSite.start (⟨b,az⟩ : LinearSite l)),
        MaximalLeading τ k next X.1 X.2 (⟨b,az⟩ : LinearSite l) ∧
          afterGraftSite (t:=t) (⟨b,az⟩ : LinearSite l) p hpK.le=J := by
  have hfree : NoLeadingAtGap τ k next X.1 X.2 b p := by
    intro I hI hL hg
    have h:=hf I hI hL
    omega
  have hg:=rawInsert_graftSite_maximal τ k next b p ht C X.1 X.2 Y hfree
  constructor
  · intro hJ
    by_cases he : J=graftSite l b p ht
    · exact Or.inl he
    right
    have hs:=maximal_leading_separated τ k next _ Y (graftSite l b p ht) J hg hJ hc.symm (Ne.symm he)
    have hJs : p.val+t < J.start := by
      rcases hs with hs|hs
      · exact hs
      · have hf':=rawInsert_leading_start_lower_bound τ k next b p ht C X Y hf J hc hJ.1
        have hpos:=J.2.property
        change J.start < J.stop at hpos
        change J.stop < p.val at hs
        omega
    rcases J with ⟨c,⟨⟨a,z⟩,haz⟩⟩
    change c=b at hc
    subst c
    change a.val < z.val at haz
    have hzb : z.val < l b+t+1 := by simpa only [growLength_same] using z.isLt
    have hab : a.val < l b+t+1 := by simpa only [growLength_same] using a.isLt
    have hp0:=p.isLt
    have hKpos : a.val-t < z.val-t := by
      change p.val+t < a.val at hJs
      omega
    let K : LinearSite l := ⟨b,⟨(⟨a.val-t,by omega⟩,⟨z.val-t,by omega⟩),hKpos⟩⟩
    have hpK : p.val ≤ K.start := by change p.val ≤ a.val-t;change p.val+t < a.val at hJs;omega
    have hKJ : afterGraftSite (t:=t) K p hpK=⟨b,⟨(a,z),haz⟩⟩ := by
      refine site_ext _ _ ?_ ?_ ?_
      · rfl
      · change a.val-t+t=a.val
        change p.val+t < a.val at hJs
        omega
      · change z.val-t+t=z.val
        change p.val+t < a.val at hJs
        omega
    have hKL:= (afterGraftSite_leading_iff τ k next K p hpK (gramMinimalConfigurationRaw C.val)
      X.1 X.2 Y).mp (hKJ.symm ▸ hJ.1)
    obtain ⟨M,hM,hKM⟩ := exists_maximal_leading τ k next X.1 X.2 K hKL
    have hMc : M.1=b := hKM.1.symm
    have hpM : p.val < M.start := by have h:=hf M hMc hM.1;omega
    rcases M with ⟨c,az⟩
    change c=b at hMc
    subst c
    refine ⟨az,hpM,hM,?_⟩
    have hML:=afterGraftSite_leading τ k next (⟨b,az⟩ : LinearSite l) p hpM.le
      (gramMinimalConfigurationRaw C.val) X.1 X.2 Y hM.1
    have hJM : Inside (⟨b,⟨(a,z),haz⟩⟩ : LinearSite (growLength l b t))
        (afterGraftSite (t:=t) (⟨b,az⟩ : LinearSite l) p hpM.le) := by
      refine ⟨rfl,?_,?_⟩
      · have h:=hKM.2.1
        change az.val.1.val ≤ a.val-t at h
        change az.val.1.val+t ≤ a.val
        change p.val+t < a.val at hJs
        omega
      · have h:=hKM.2.2
        change z.val-t ≤ az.val.2.val at h
        change z.val ≤ az.val.2.val+t
        change p.val+t < a.val at hJs
        omega
    exact hJ.2 _ hML hJM
  · intro h
    rcases h with rfl|⟨az,hpK,hK,he⟩
    · exact hg
    · exact he ▸ rawInsert_later_maximal τ k next (⟨b,az⟩ : LinearSite l) p hpK ht C
        X.1 X.2 Y hK hg

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_component_transport` -/

section

/-! Existing actual maximal components survive all earlier native gaps.
The only interval address here is the literal translated original interval;
no component correspondence is supplied as a hypothesis. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

omit [Fintype B] in
noncomputable def siteLengthCast {l r : B → ℕ} (h : l=r) (I : LinearSite l) : LinearSite r :=
  cast (congrArg LinearSite h) I

 omit [Fintype B] in
 theorem siteLengthCast_copy {l r : B → ℕ} (h : l=r) (I : LinearSite l) :
    (siteLengthCast h I).1=I.1 := by cases h;rfl

 omit [Fintype B] in
 theorem siteLengthCast_start {l r : B → ℕ} (h : l=r) (I : LinearSite l) :
    (siteLengthCast h I).start=I.start := by cases h;rfl

 omit [Fintype B] in
 theorem siteLengthCast_stop {l r : B → ℕ} (h : l=r) (I : LinearSite l) :
    (siteLengthCast h I).stop=I.stop := by cases h;rfl

 omit [Fintype B] in
 theorem siteLengthCast_apply_symm {l L : B → ℕ} (h : l=L) (I : LinearSite L) :
    siteLengthCast h (siteLengthCast h.symm I)=I := by cases h;rfl

 omit [Fintype B] in
 theorem wordCast_maximal_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) (I : LinearSite l) :
    MaximalLeading τ k next (wordCast τ k next h X).1 (wordCast τ k next h X).2
      (siteLengthCast h I) ↔ MaximalLeading τ k next X.1 X.2 I := by cases h;rfl

 omit [Fintype B] in
 theorem wordCast_startLowerBound_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) (b : B) (a : ℕ) :
    LeadingStartLowerBound τ k next (wordCast τ k next h X) b a ↔
      LeadingStartLowerBound τ k next X b a := by cases h;rfl

omit [Fintype B] in
noncomputable def shiftSite {l : B → ℕ} (I : LinearSite l) (n : ℕ) :
    LinearSite (growLength l I.1 n) :=
  ⟨I.1,⟨(⟨I.start+n,by rw [growLength_same];have h:=I.2.val.1.isLt;change I.start < l I.1+1 at h;omega⟩,
    ⟨I.stop+n,by rw [growLength_same];have h:=I.2.val.2.isLt;change I.stop < l I.1+1 at h;omega⟩),by
      have h:=I.2.property;change I.start < I.stop at h;dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem shiftSite_start {l : B → ℕ} (I : LinearSite l) (n : ℕ) :
    (shiftSite I n).start=I.start+n := rfl

 omit [Fintype B] in
 theorem shiftSite_stop {l : B → ℕ} (I : LinearSite l) (n : ℕ) :
    (shiftSite I n).stop=I.stop+n := rfl

 theorem leadingNumericGraft_startLowerBound (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b (p.val+1)) :
    LeadingStartLowerBound τ k next (leadingNumericGraft τ k l next b p t C F X) b p.val := by
  cases t with
  | zero =>
    apply (wordCast_startLowerBound_iff τ k next (growLength_zero l b).symm X b p.val).mpr
    intro I hc hI
    have h:=hf I hc hI
    omega
  | succ t =>
    exact rawInsert_leading_start_lower_bound τ k next b p (by omega) C X
      (leadingNumericGraft τ k l next b p (t+1) C F X).2 hf

 theorem leadingNumericGraft_later_maximal (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (I : LinearSite l) (p : Fin (l I.1+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X I.1 (p.val+1))
    (hI : MaximalLeading τ k next X.1 X.2 I) (hp : p.val < I.start) :
    MaximalLeading τ k next (leadingNumericGraft τ k l next I.1 p t C F X).1
      (leadingNumericGraft τ k l next I.1 p t C F X).2 (shiftSite I t) := by
  cases t with
  | zero =>
    have he : siteLengthCast (growLength_zero l I.1).symm I=shiftSite I 0 := by
      refine site_ext _ _ ?_ ?_ ?_
      · exact (siteLengthCast_copy _ _)
      · rw [siteLengthCast_start,shiftSite_start,Nat.add_zero]
      · rw [siteLengthCast_stop,shiftSite_stop,Nat.add_zero]
    exact he ▸ (wordCast_maximal_iff τ k next (growLength_zero l I.1).symm X I).mpr hI
  | succ t =>
    let Y:=leadingNumericGraft τ k l next I.1 p (t+1) C F X
    have hfree : NoLeadingAtGap τ k next X.1 X.2 I.1 p := by
      intro J hc hJ hg
      have h:=hf J hc hJ
      omega
    have hg:=rawInsert_graftSite_maximal τ k next I.1 p (by omega) C X.1 X.2 Y.2 hfree
    have h:=rawInsert_later_maximal τ k next I p hp (by omega) C X.1 X.2 Y.2 hI hg
    have he : afterGraftSite (t:=t+1) I p hp.le=shiftSite I (t+1) := by
      refine site_ext _ _ ?_ ?_ ?_ <;> rfl
    exact he ▸ h

 theorem leadingNumericGapArrayInsert_later_maximal (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
    (I : LinearSite l) (r n : ℕ) (hr : r ≤ l I.1+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X I.1 r)
    (hI : MaximalLeading τ k next X.1 X.2 I) (hi : r ≤ I.start) :
    MaximalLeading τ k next
      (leadingNumericGapArrayInsert τ k next I.1 r n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next I.1 r n l hr C F X).2 (shiftSite I n) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      have he : siteLengthCast (growLength_zero l I.1).symm I=shiftSite I 0 := by
        refine site_ext _ _ ?_ ?_ ?_
        · exact (siteLengthCast_copy _ _)
        · rw [siteLengthCast_start,shiftSite_start,Nat.add_zero]
        · rw [siteLengthCast_stop,shiftSite_stop,Nat.add_zero]
      exact he ▸ (wordCast_maximal_iff τ k next (growLength_zero l I.1).symm X I).mpr hI
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l I.1+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next I.1 p C.1.val C.2.1 F.1 X
    have hY:=leadingNumericGraft_startLowerBound τ k next I.1 p C.1.val C.2.1 F.1 X hf
    have hp : p.val < I.start := by change r < I.start;omega
    have hJ:=leadingNumericGraft_later_maximal τ k next I p C.1.val C.2.1 F.1 X hf hI hp
    let J:=shiftSite I C.1.val
    let hr' : r ≤ growLength l I.1 C.1.val I.1+1 := by rw [growLength_same];omega
    have hiJ : r ≤ J.start := by change r ≤ I.start+C.1.val;omega
    have htail:=ih J (n-C.1.val) hr' C.2.2 F.2 Y hY hJ hiJ
    let h:=growLength_comp_of_le l I.1 n C.1.val (by have hc:=C.1.isLt;omega)
    have hcast:=(wordCast_maximal_iff τ k next h
      (leadingNumericGapArrayInsert τ k next I.1 r (n-C.1.val) (growLength l I.1 C.1.val)
        hr' C.2.2 F.2 Y) (shiftSite J (n-C.1.val))).mpr htail
    have he : siteLengthCast h (shiftSite J (n-C.1.val))=shiftSite I n := by
      refine site_ext _ _ ?_ ?_ ?_
      · exact (siteLengthCast_copy _ _)
      · calc
          (siteLengthCast h (shiftSite J (n-C.1.val))).start=
              (shiftSite J (n-C.1.val)).start := siteLengthCast_start h _
          _=J.start+(n-C.1.val) := shiftSite_start J _
          _=(I.start+C.1.val)+(n-C.1.val) :=
            congrArg (fun a : ℕ => a+(n-C.1.val)) (shiftSite_start I C.1.val)
          _=(shiftSite I n).start := by
            change (I.start+C.1.val)+(n-C.1.val)=I.start+n
            have hc:=C.1.isLt
            omega
      · calc
          (siteLengthCast h (shiftSite J (n-C.1.val))).stop=
              (shiftSite J (n-C.1.val)).stop := siteLengthCast_stop h _
          _=J.stop+(n-C.1.val) := shiftSite_stop J _
          _=(I.stop+C.1.val)+(n-C.1.val) :=
            congrArg (fun a : ℕ => a+(n-C.1.val)) (shiftSite_stop I C.1.val)
          _=(shiftSite I n).stop := by
            change (I.stop+C.1.val)+(n-C.1.val)=I.stop+n
            have hc:=C.1.isLt
            omega
    exact he ▸ hcast

omit [Fintype B] in
noncomputable def nativeHeadSite (l : B → ℕ) (b : B) (r n t : ℕ)
    (hr : r+1 ≤ l b+1) (ht : 0 < t) (htn : t ≤ n) : LinearSite (growLength l b n) :=
  ⟨b,⟨(⟨r+(n-t),by rw [growLength_same];omega⟩,
    ⟨r+n,by rw [growLength_same];omega⟩),by dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem nativeHeadSite_length (l : B → ℕ) (b : B) (r n t : ℕ)
    (hr : r+1 ≤ l b+1) (ht : 0 < t) (htn : t ≤ n) :
    (nativeHeadSite l b r n t hr ht htn).length=t := by
  change (r+n)-(r+(n-t))=t
  omega

 theorem leadingNumericGapArrayInsert_head_maximal (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (l : B → ℕ) (b : B)
    (r n : ℕ) (hr : r+1 ≤ l b+1) (C : IndependentLeadingGapArray (r+1) n)
    (F : IndependentLeadingGapLabels d m (r+1) n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b (r+1)) (ht : 0 < C.1.val) :
    MaximalLeading τ k next
      (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).2
      (nativeHeadSite l b r n C.1.val hr ht (by have _h:=C.1.isLt;omega)) := by
  rcases C with ⟨⟨t,htn⟩,C,T⟩
  rcases F with ⟨F,G⟩
  cases t with
  | zero =>
    change 0 < 0 at ht
    omega
  | succ t =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p (t+1) C F X
    have hfree : NoLeadingAtGap τ k next X.1 X.2 b p := by
      intro J hc hJ hg
      have h:=hf J hc hJ
      change J.start ≤ r ∧ r ≤ J.stop at hg
      omega
    have hG:=rawInsert_graftSite_maximal τ k next b p (by omega) C X.1 X.2 Y.2 hfree
    have hY:=leadingNumericGraft_startLowerBound τ k next b p (t+1) C F X hf
    let I:=graftSite l b p (show 0 < t+1 by omega)
    let hr' : r ≤ growLength l b (t+1) b+1 := by rw [growLength_same];omega
    have hT:=leadingNumericGapArrayInsert_later_maximal τ k next I r (n-(t+1)) hr' T G Y hY hG
      (show r ≤ I.start by exact Nat.le_refl r)
    let h:=growLength_comp_of_le l b n (t+1) (by omega)
    have hcast:=(wordCast_maximal_iff τ k next h
      (leadingNumericGapArrayInsert τ k next b r (n-(t+1)) (growLength l b (t+1)) hr' T G Y)
      (shiftSite I (n-(t+1)))).mpr hT
    have he : siteLengthCast h (shiftSite I (n-(t+1)))=
        nativeHeadSite l b r n (t+1) hr (by omega) (by omega) := by
      refine site_ext _ _ ?_ ?_ ?_
      · exact (siteLengthCast_copy _ _)
      · calc
          (siteLengthCast h (shiftSite I (n-(t+1)))).start=
              (shiftSite I (n-(t+1))).start := siteLengthCast_start h _
          _=I.start+(n-(t+1)) := shiftSite_start I _
          _=(nativeHeadSite l b r n (t+1) hr (by omega) (by omega)).start := rfl
      · calc
          (siteLengthCast h (shiftSite I (n-(t+1)))).stop=
              (shiftSite I (n-(t+1))).stop := siteLengthCast_stop h _
          _=I.stop+(n-(t+1)) := shiftSite_stop I _
          _=(nativeHeadSite l b r n (t+1) hr (by omega) (by omega)).stop := by
            change (r+(t+1))+(n-(t+1))=r+n
            omega
    exact he ▸ hcast

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_late_recovery` -/

section

/-! The literal retained boundary between the native inserted prefix and
an existing later component cannot be the end of a new maximal component.
This is derived by reflecting true maximal intervals through the actual
descending grafts. It supplies head-length recovery for the full family. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

omit [Fintype B] in
private theorem wordCast_maximal_at_copy (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l L : B → ℕ} (h : l=L) (X : Word τ k next d m l)
    (b : B) (J : LinearSite L) (hc : J.1=b)
    (hJ : MaximalLeading τ k next (wordCast τ k next h X).1 (wordCast τ k next h X).2 J) :
    ∃ az : {az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val},
      MaximalLeading τ k next X.1 X.2 (⟨b,az⟩ : LinearSite l) ∧
      LinearSite.start (⟨b,az⟩ : LinearSite l)=J.start ∧ LinearSite.stop (⟨b,az⟩ : LinearSite l)=J.stop := by
  cases h
  rcases J with ⟨c,az⟩
  change c=b at hc
  subst c
  exact ⟨az,hJ,rfl,rfl⟩

private theorem leadingNumericGraft_late_maximal_reflect (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (F : LeadingWordLabels d m t C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b (p.val+1))
    (J : LinearSite (growLength l b t)) (hc : J.1=b)
    (hJ : MaximalLeading τ k next (leadingNumericGraft τ k l next b p t C F X).1
      (leadingNumericGraft τ k l next b p t C F X).2 J)
    (hs : p.val+t < J.stop) :
    ∃ az : {az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val},
      MaximalLeading τ k next X.1 X.2 (⟨b,az⟩ : LinearSite l) ∧
      shiftSite (⟨b,az⟩ : LinearSite l) t=J := by
  cases t with
  | zero =>
    obtain ⟨az,hI,ha,hz⟩ := wordCast_maximal_at_copy τ k next (growLength_zero l b).symm X b J hc hJ
    refine ⟨az,hI,?_⟩
    refine site_ext _ _ ?_ ?_ ?_
    · exact hc.symm
    · rw [shiftSite_start,Nat.add_zero]
      exact ha
    · rw [shiftSite_stop,Nat.add_zero]
      exact hz
  | succ t =>
    have hcases := (rawInsert_maximal_leading_iff τ k next b p (by omega) C X
      (leadingNumericGraft τ k l next b p (t+1) C F X).2 hf J hc).mp hJ
    rcases hcases with he|⟨az,hp,hI,he⟩
    · have hh:=congrArg LinearSite.stop he
      change J.stop=p.val+(t+1) at hh
      omega
    · refine ⟨az,hI,?_⟩
      have hs' : shiftSite (⟨b,az⟩ : LinearSite l) (t+1)=
          afterGraftSite (t:=t+1) (⟨b,az⟩ : LinearSite l) p hp.le := by
        refine site_ext _ _ ?_ ?_ ?_ <;> rfl
      exact hs'.trans he

 theorem leadingNumericGapArrayInsert_late_maximal_reflect (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (b : B) (r n : ℕ)
    (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b r)
    (J : LinearSite (growLength l b n)) (hc : J.1=b)
    (hJ : MaximalLeading τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b r n l hr C F X).2 J)
    (hs : r+n ≤ J.stop) :
    ∃ az : {az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val},
      MaximalLeading τ k next X.1 X.2 (⟨b,az⟩ : LinearSite l) ∧
      shiftSite (⟨b,az⟩ : LinearSite l) n=J := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      obtain ⟨az,hI,ha,hz⟩ := wordCast_maximal_at_copy τ k next (growLength_zero l b).symm X b J hc hJ
      refine ⟨az,hI,?_⟩
      refine site_ext _ _ ?_ ?_ ?_
      · exact hc.symm
      · rw [shiftSite_start,Nat.add_zero]
        exact ha
      · rw [shiftSite_stop,Nat.add_zero]
        exact hz
    | succ n => exact Empty.elim C
  | succ r ih =>
    let q:=C.1.val
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Y:=leadingNumericGraft τ k l next b p q C.2.1 F.1 X
    let hr' : r ≤ growLength l b q b+1 := by rw [growLength_same];omega
    let U:=leadingNumericGapArrayInsert τ k next b r (n-q) (growLength l b q) hr' C.2.2 F.2 Y
    let h:=growLength_comp_of_le l b n q (by have hq:=C.1.isLt;dsimp [q];omega)
    let J':=siteLengthCast h.symm J
    have hJJ : siteLengthCast h J'=J := siteLengthCast_apply_symm h J
    have hJ' : MaximalLeading τ k next U.1 U.2 J' := by
      apply (wordCast_maximal_iff τ k next h U J').mp
      exact hJJ.symm ▸ hJ
    have hc' : J'.1=b := (siteLengthCast_copy h.symm J).trans hc
    have hs' : r+(n-q) ≤ J'.stop := by
      rw [siteLengthCast_stop]
      omega
    have hY:=leadingNumericGraft_startLowerBound τ k next b p q C.2.1 F.1 X hf
    obtain ⟨azK,hK,heK⟩ := ih (n-q) (growLength l b q) hr' C.2.2 F.2 Y hY J' hc' hJ' hs'
    let K : LinearSite (growLength l b q) := ⟨b,azK⟩
    have hKs : p.val+q < K.stop := by
      have hh:=congrArg LinearSite.stop heK
      rw [shiftSite_stop,siteLengthCast_stop] at hh
      have hq:=C.1.isLt
      dsimp only [q,p,K] at *
      omega
    obtain ⟨azI,hI,heI⟩ := leadingNumericGraft_late_maximal_reflect τ k next l b p q C.2.1 F.1 X hf K rfl hK hKs
    refine ⟨azI,hI,?_⟩
    refine site_ext _ _ ?_ ?_ ?_
    · exact hc.symm
    · have h1:=congrArg LinearSite.start heI
      have h2:=congrArg LinearSite.start heK
      rw [shiftSite_start] at h1
      rw [shiftSite_start,siteLengthCast_start] at h2
      rw [shiftSite_start]
      have hq:=C.1.isLt
      dsimp only [q,K] at *
      omega
    · have h1:=congrArg LinearSite.stop heI
      have h2:=congrArg LinearSite.stop heK
      rw [shiftSite_stop] at h1
      rw [shiftSite_stop,siteLengthCast_stop] at h2
      rw [shiftSite_stop]
      have hq:=C.1.isLt
      dsimp only [q,K] at *
      omega

 theorem leadingNumericGapArrayInsert_no_maximal_at_boundary (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (b : B) (r n : ℕ)
    (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (F : IndependentLeadingGapLabels d m r n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b r)
    (J : LinearSite (growLength l b n)) (hc : J.1=b)
    (hJ : MaximalLeading τ k next (leadingNumericGapArrayInsert τ k next b r n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b r n l hr C F X).2 J) : J.stop ≠ r+n := by
  intro he
  obtain ⟨az,hI,hIJ⟩ := leadingNumericGapArrayInsert_late_maximal_reflect τ k next b r n l hr C F X hf J hc hJ he.ge
  have hstart:=hf (⟨b,az⟩ : LinearSite l) rfl hI.1
  have hstop:=congrArg LinearSite.stop hIJ
  rw [shiftSite_stop] at hstop
  have hpos:=az.property
  change LinearSite.start (⟨b,az⟩ : LinearSite l) < LinearSite.stop (⟨b,az⟩ : LinearSite l) at hpos
  omega

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_interval_lift` -/

section

/-! A genuine leading interval survives a leading graft in its own copy,
with every retained original slot still on the resulting leading interval.
The three cases use literal before/after/containing interval charts. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

 omit [Fintype B] in
 theorem wordCast_leading_iff (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l L : B → ℕ} (h : l=L) (X : Word τ k next d m l) (I : LinearSite l) :
    LeadingAt τ k next (wordCast τ k next h X).1 (wordCast τ k next h X).2 (siteLengthCast h I) ↔
      LeadingAt τ k next X.1 X.2 I := by cases h;rfl

 omit [Fintype B] in
 theorem siteLengthCast_on_iff (τ : B → FramedShape) (k : B → Fin 3)
    {l L : B → ℕ} (h : l=L) (I : LinearSite l) (z : GlobalSlots (productDegree τ k l)) :
    On τ k (siteLengthCast h I) (slotLengthEquiv τ k h z) ↔ On τ k I z := by cases h;rfl

 theorem leadingNumericGraft_lift_leading (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (I : LinearSite l)
    (p : Fin (l I.1+1)) (t : ℕ) (C : GramRootedLeadingWord t) (F : LeadingWordLabels d m t C)
    (X : Word τ k next d m l) (hI : LeadingAt τ k next X.1 X.2 I) :
    ∃ J : LinearSite (growLength l I.1 t),
      LeadingAt τ k next (leadingNumericGraft τ k l next I.1 p t C F X).1
        (leadingNumericGraft τ k l next I.1 p t C F X).2 J ∧
      ∀ z : GlobalSlots (productDegree τ k l),On τ k I z →
        On τ k J (leadingRawOldSlots τ k l I.1 p t C z) := by
  cases t with
  | zero =>
    let h:=(growLength_zero l I.1).symm
    refine ⟨siteLengthCast h I,(wordCast_leading_iff τ k next h X I).mpr hI,?_⟩
    intro z hz
    exact (siteLengthCast_on_iff τ k h I z).mpr hz
  | succ t =>
    let Y:=leadingNumericGraft τ k l next I.1 p (t+1) C F X
    by_cases hp : I.stop ≤ p.val
    · let J:=beforeGraftSite (t:=t+1) I p hp
      refine ⟨J,beforeGraftSite_leading τ k next I p hp (gramMinimalConfigurationRaw C.val) X.1 X.2 Y.2 hI,?_⟩
      intro z hz
      obtain ⟨w,rfl⟩:=hz
      let E:=gramWickSlotLengthCast (beforeGraftSite_length (t:=t+1) I p hp)
      refine ⟨E.symm w,?_⟩
      have he:=beforeGraftSite_slot (t:=t+1) τ k I p hp (E.symm w)
      change slot τ k J (E.symm w)=slotEquiv (t:=t+1) τ k l I.1 p (Sum.inl (slot τ k I (E (E.symm w)))) at he
      change slot τ k J (E.symm w)=slotEquiv (t:=t+1) τ k l I.1 p (Sum.inl (slot τ k I w))
      simpa only [E.apply_symm_apply] using he
    · by_cases hl : p.val ≤ I.start
      · let J:=afterGraftSite (t:=t+1) I p hl
        refine ⟨J,afterGraftSite_leading τ k next I p hl (gramMinimalConfigurationRaw C.val) X.1 X.2 Y.2 hI,?_⟩
        intro z hz
        obtain ⟨w,rfl⟩:=hz
        let E:=gramWickSlotLengthCast (afterGraftSite_length (t:=t+1) I p hl)
        refine ⟨E.symm w,?_⟩
        have he:=afterGraftSite_slot (t:=t+1) τ k I p hl (E.symm w)
        change slot τ k J (E.symm w)=slotEquiv (t:=t+1) τ k l I.1 p (Sum.inl (slot τ k I (E (E.symm w)))) at he
        change slot τ k J (E.symm w)=slotEquiv (t:=t+1) τ k l I.1 p (Sum.inl (slot τ k I w))
        simpa only [E.apply_symm_apply] using he
      · have hL : I.start ≤ p.val:=by omega
        have hR : p.val ≤ I.stop:=by omega
        let J:=aroundGraftSite (t:=t+1) I
        refine ⟨J,(leading_aroundGraftSite_iff τ k next I p hL hR (by omega) C X.1 X.2 Y.2).mpr hI,?_⟩
        intro z hz
        obtain ⟨w,rfl⟩:=hz
        exact ⟨aroundGraftSlotEquiv I p hL hR (Sum.inl w),aroundGraftSite_slot_old τ k I p hL hR w⟩

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
