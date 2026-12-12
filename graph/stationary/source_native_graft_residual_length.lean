import graph.stationary.source_native

/-!
# Source native graft residual length

This module collects the following parts, each in its own section:

- `source_native_graft_maximality`: A genuine leading graft at the next empty residual gap is exactly a new maximal component. All later actual components remain maximal. The classification is proved from the literal interval parser and
- `source_native_component_transport`: Existing true maximal components survive earlier independent native gaps. Their physical start and stop translate by the actual total length.
- `source_native_gap_late_recovery`: The retained chronological boundary cannot end an inserted maximal component. This makes the native last head length observable in the output.
- `source_native_gap_joint_recovery`: The actual output recovers every independent local word and the complete shorter raw matching. The only domain condition is the genuine empty-prefix frontier. No local restriction or decoder equation 
- `source_native_graft_residual_length`: An actual stationary native leading graft preserves the computed residual length. Every retained original edge has the same removal status, while all genuinely inserted edges are actually removed.
-/

/-! ## `source_native_graft_maximality` -/

section

/-! A genuine leading graft at the next empty residual gap is exactly a
new maximal component. All later actual components remain maximal. The
classification is proved from the literal interval parser and merge law. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n t : ℕ}

 def LeadingStartLowerBound (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (r : ℕ) : Prop:=
  ∀I : Site n,Leading dgr fc V I P hp → r ≤ I.start

 def NoLeadingAtGap (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (p : Fin (n+1)) : Prop:=
  ∀I : Site n,Leading dgr fc V I P hp → ¬(I.start ≤ p.val ∧ p.val ≤ I.stop)

 theorem rawInsert_graftSite_maximal (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
    (hf : NoLeadingAtGap dgr fc V P hp p) :
    MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' (graftSite p ht):=by
  refine ⟨graftSite_leading dgr fc V p ht Q P hp',?_⟩
  intro J hJ hIJ
  by_contra hne
  have hs : J.start ≤ p.val:=hIJ.2.1
  have hz : p.val+t ≤ J.stop:=hIJ.2.2
  have hstop : J.stop < n+t+1:=J.2.val.2.isLt
  have hstart : J.start < n+t+1:=J.2.val.1.isLt
  have hp0:=p.isLt
  have hpos : J.start < J.stop-t:=by
    by_contra hh
    have hs' : J.start=p.val:=by omega
    have hz' : J.stop=p.val+t:=by omega
    apply hne
    exact site_ext _ _ (Subsingleton.elim _ _) hs' hz'
  let K : Site n:=⟨(),⟨(⟨J.start,by change J.start< n+1;omega⟩,⟨J.stop-t,by change J.stop-t< n+1;omega⟩),hpos⟩⟩
  have hKL : K.start ≤ p.val:=hs
  have hKR : p.val ≤ K.stop:=by change p.val ≤ J.stop-t;omega
  have he : aroundGraftSite (t:=t) K=J:=by
    refine site_ext _ _ (Subsingleton.elim _ _) rfl ?_
    change J.stop-t+t=J.stop
    omega
  have hK:= (aroundGraftSite_leading_iff dgr fc V K p hKL hKR ht Q P hp hp').mp (he.symm ▸ hJ)
  exact hf K hK ⟨hKL,hKR⟩

 theorem rawInsert_leading_start_lower_bound (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1)) :
    LeadingStartLowerBound dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' p.val:=by
  have hfree : NoLeadingAtGap dgr fc V P hp p:=by
    intro I hI hgap
    have h:=hf I hI
    omega
  have hmax:=rawInsert_graftSite_maximal dgr fc V p ht Q P hp hp' hfree
  intro I hI
  by_contra hb
  have hs : I.start < p.val:=by omega
  obtain ⟨J,hJ,hIJ⟩:=exists_maximal_leading dgr fc V _ hp' I hI
  have hJs : J.start < p.val:=lt_of_le_of_lt hIJ.2.1 hs
  have hne : graftSite p ht≠J:=by
    intro he
    have hh:=congrArg LinearSite.start he
    change p.val=J.start at hh
    omega
  have hsep:=maximal_leading_separated dgr fc V _ hp' (graftSite p ht) J hmax hJ (Subsingleton.elim _ _) hne
  have hJt : J.stop < p.val:=by
    rcases hsep with hsep|hsep
    · change p.val+t < J.start at hsep
      omega
    · exact hsep
  have hz : J.stop < n+1:=by have hp0:=p.isLt;omega
  have hs : J.start < n+1:=by have hp0:=p.isLt;omega
  let K : Site n:=⟨(),⟨(⟨J.start,hs⟩,⟨J.stop,hz⟩),J.2.property⟩⟩
  have hKp : K.stop ≤ p.val:=Nat.le_of_lt hJt
  have he : beforeGraftSite (t:=t) K p hKp=J:=site_ext _ _ (Subsingleton.elim _ _) rfl rfl
  have hKL:=(beforeGraftSite_leading_iff dgr fc V K p hKp _ P hp hp').mp (he.symm ▸ hJ.1)
  have hh:=hf K hKL
  change p.val+1 ≤ J.start at hh
  omega

 theorem rawInsert_later_maximal (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hafter : p.val < I.start) (ht : 0< t) (Q : GramZeroDefectSlice t)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
    (hI : MaximalLeading dgr fc V P hp I)
    (hgraft : MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' (graftSite p ht)) :
    MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
      (afterGraftSite (t:=t) I p hafter.le):=by
  let U:=afterGraftSite (t:=t) I p hafter.le
  have hUL:=(afterGraftSite_leading_iff dgr fc V I p hafter.le _ P hp hp').mpr hI.1
  obtain ⟨J,hJ,hUJ⟩:=exists_maximal_leading dgr fc V _ hp' U hUL
  have hUne : graftSite p ht≠J:=by
    intro he
    have hs:=hUJ.2.2
    rw [←he] at hs
    change I.stop+t ≤ p.val+t at hs
    have hpos:=I.2.property
    change I.start < I.stop at hpos
    omega
  have hsep:=maximal_leading_separated dgr fc V _ hp' (graftSite p ht) J hgraft hJ (Subsingleton.elim _ _) hUne
  have hJs : p.val+t < J.start:=by
    rcases hsep with hs|hs
    · exact hs
    · have hz:=hUJ.2.2
      have hpos:=I.2.property
      change I.start < I.stop at hpos
      change I.stop+t ≤ J.stop at hz
      change J.stop < p.val at hs
      omega
  have hz0 : J.stop < n+t+1:=J.2.val.2.isLt
  have ha0 : J.start < n+t+1:=J.2.val.1.isLt
  have haz : J.start < J.stop:=J.2.property
  let K : Site n:=⟨(),⟨(⟨J.start-t,by change J.start-t< n+1;omega⟩,⟨J.stop-t,by change J.stop-t< n+1;omega⟩),by dsimp;omega⟩⟩
  have hKp : p.val ≤ K.start:=by change p.val ≤ J.start-t;omega
  have he : afterGraftSite (t:=t) K p hKp=J:=by
    refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_ <;> change _-t+t=_ <;> omega
  have hKL:=(afterGraftSite_leading_iff dgr fc V K p hKp _ P hp hp').mp (he.symm ▸ hJ.1)
  have hIK : Inside I K:=by
    refine ⟨Subsingleton.elim _ _,?_,?_⟩
    · have h:=hUJ.2.1
      change J.start ≤ I.start+t at h
      change J.start-t ≤ I.start
      omega
    · have h:=hUJ.2.2
      change I.stop+t ≤ J.stop at h
      change I.stop ≤ J.stop-t
      omega
  have hKI:=hI.2 K hKL hIK
  have hJU : J=U:=by
    have hs:=congrArg LinearSite.start hKI
    have hz:=congrArg LinearSite.stop hKI
    change J.start-t=I.start at hs
    change J.stop-t=I.stop at hz
    refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
    · change J.start=I.start+t
      omega
    · change J.stop=I.stop+t
      omega
  exact (congrArg (MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp') hJU).mp hJ

 theorem rawInsert_maximal_leading_iff (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1)) (J : Site (n+t)) :
    MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' J ↔
      J=graftSite p ht ∨ ∃(I : Site n) (hafter : p.val < I.start),
        MaximalLeading dgr fc V P hp I ∧ afterGraftSite (t:=t) I p hafter.le=J:=by
  have hfree : NoLeadingAtGap dgr fc V P hp p:=by
    intro I hI hgap
    have h:=hf I hI
    omega
  have hg:=rawInsert_graftSite_maximal dgr fc V p ht Q P hp hp' hfree
  constructor
  · intro hJ
    by_cases he : J=graftSite p ht
    · exact Or.inl he
    right
    have hs:=maximal_leading_separated dgr fc V _ hp' (graftSite p ht) J hg hJ (Subsingleton.elim _ _) (Ne.symm he)
    have hJs : p.val+t < J.start:=by
      rcases hs with hs|hs
      · exact hs
      · have hf':=rawInsert_leading_start_lower_bound dgr fc V p ht Q P hp hp' hf J hJ.1
        have hpos:=J.2.property
        change J.start < J.stop at hpos
        change J.stop < p.val at hs
        omega
    have hzb : J.stop < n+t+1:=J.2.val.2.isLt
    have hab : J.start < n+t+1:=J.2.val.1.isLt
    have haz : J.start < J.stop:=J.2.property
    let K : Site n:=⟨(),⟨(⟨J.start-t,by change J.start-t< n+1;omega⟩,⟨J.stop-t,by change J.stop-t< n+1;omega⟩),by dsimp;omega⟩⟩
    have hpK : p.val ≤ K.start:=by change p.val ≤ J.start-t;omega
    have hKJ : afterGraftSite (t:=t) K p hpK=J:=by
      refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_ <;> change _-t+t=_ <;> omega
    have hKL:=(afterGraftSite_leading_iff dgr fc V K p hpK _ P hp hp').mp (hKJ.symm ▸ hJ.1)
    obtain ⟨M,hM,hKM⟩:=exists_maximal_leading dgr fc V P hp K hKL
    have hpM : p.val < M.start:=by have h:=hf M hM.1;omega
    refine ⟨M,hpM,hM,?_⟩
    have hML:=(afterGraftSite_leading_iff dgr fc V M p hpM.le _ P hp hp').mpr hM.1
    have hJM : Inside J (afterGraftSite (t:=t) M p hpM.le):=by
      refine ⟨Subsingleton.elim _ _,?_,?_⟩
      · have h:=hKM.2.1
        change M.start ≤ J.start-t at h
        change M.start+t ≤ J.start
        omega
      · have h:=hKM.2.2
        change J.stop-t ≤ M.stop at h
        change J.stop ≤ M.stop+t
        omega
    exact hJ.2 _ hML hJM
  · rintro (rfl|⟨I,hi,hI,he⟩)
    · exact hg
    · exact he ▸ rawInsert_later_maximal dgr fc V I p hi ht Q P hp hp' hI hg

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_component_transport` -/

section

/-! Existing true maximal components survive earlier independent native
gaps. Their physical start and stop translate by the actual total length. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n N t : ℕ}

 theorem siteLengthCast_start (h : n=N) (I : Site n) : (siteLengthCast h I).start=I.start:=by cases h;rfl
 theorem siteLengthCast_stop (h : n=N) (I : Site n) : (siteLengthCast h I).stop=I.stop:=by cases h;rfl
 theorem siteLengthCast_apply_symm (h : n=N) (I : Site N) : siteLengthCast h (siteLengthCast h.symm I)=I:=by cases h;rfl

 theorem rawLengthCast_maximal_iff (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (h : n=N)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawLengthCast dgr h P))
    (I : Site n) : MaximalLeading dgr fc V (rawLengthCast dgr h P) hp' (siteLengthCast h I) ↔
      MaximalLeading dgr fc V P hp I:=by cases h;rfl

 theorem rawLengthCast_startLowerBound_iff (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (h : n=N)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawLengthCast dgr h P)) (r : ℕ) :
    LeadingStartLowerBound dgr fc V (rawLengthCast dgr h P) hp' r ↔ LeadingStartLowerBound dgr fc V P hp r:=by cases h;rfl

 theorem rawLengthCast_injective (dgr : F → ℕ) (h : n=N) : Function.Injective (rawLengthCast dgr h):=by
  cases h
  exact fun _ _ h=>h

noncomputable def shiftedSite (I : Site n) (t : ℕ) : Site (n+t):=
  afterGraftSite (t:=t) I 0 (Nat.zero_le _)

 theorem shiftedSite_start (I : Site n) (t : ℕ) : (shiftedSite I t).start=I.start+t:=rfl
 theorem shiftedSite_stop (I : Site n) (t : ℕ) : (shiftedSite I t).stop=I.stop+t:=rfl

 theorem leadingRawGraft_startLowerBound (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGraft dgr n p t Q P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1)) :
    LeadingStartLowerBound dgr fc V (leadingRawGraft dgr n p t Q P) hp' p.val:=by
  cases t with
  | zero=>
    apply (rawLengthCast_startLowerBound_iff dgr fc V (Nat.add_zero n).symm P hp hp' p.val).mpr
    intro I hI
    have h:=hf I hI
    omega
  | succ t=>exact rawInsert_leading_start_lower_bound dgr fc V p (by omega) Q P hp hp' hf

 theorem leadingRawGraft_later_maximal (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (I : Site n) (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGraft dgr n p t Q P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1))
    (hI : MaximalLeading dgr fc V P hp I) (hi : p.val < I.start) :
    MaximalLeading dgr fc V (leadingRawGraft dgr n p t Q P) hp' (shiftedSite I t):=by
  cases t with
  | zero=>
    have he : siteLengthCast (Nat.add_zero n).symm I=shiftedSite I 0:=by
      refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
      · rw [siteLengthCast_start,shiftedSite_start,Nat.add_zero]
      · rw [siteLengthCast_stop,shiftedSite_stop,Nat.add_zero]
    exact he ▸ (rawLengthCast_maximal_iff dgr fc V (Nat.add_zero n).symm P hp hp' I).mpr hI
  | succ t=>
    have hfree : NoLeadingAtGap dgr fc V P hp p:=by
      intro J hJ hgap
      have h:=hf J hJ
      omega
    have hg:=rawInsert_graftSite_maximal dgr fc V p (by omega) Q P hp hp' hfree
    have hh:=rawInsert_later_maximal dgr fc V I p hi (by omega) Q P hp hp' hI hg
    have he : afterGraftSite (t:=t+1) I p hi.le=shiftedSite I (t+1):=site_ext _ _ (Subsingleton.elim _ _) rfl rfl
    exact he ▸ hh

 theorem leadingRawGapArrayInsert_later_maximal (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (I : Site n) (g total : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp g) (hI : MaximalLeading dgr fc V P hp I) (hi : g ≤ I.start) :
    MaximalLeading dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P) hp' (shiftedSite I total):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>
      have he : siteLengthCast (Nat.add_zero n).symm I=shiftedSite I 0:=by
        refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
        · rw [siteLengthCast_start,shiftedSite_start,Nat.add_zero]
        · rw [siteLengthCast_stop,shiftedSite_stop,Nat.add_zero]
      exact he ▸ (rawLengthCast_maximal_iff dgr fc V (Nat.add_zero n).symm P hp hp' I).mpr hI
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p A.1.val A.2.1 P
    let hpQ : GramProper dgr fc V Q:=(leadingRawGraft_gramProper_iff dgr fc V n p A.1.val A.2.1 P).mpr hp
    have hQ:=leadingRawGraft_startLowerBound dgr fc V p A.1.val A.2.1 P hp hpQ hf
    have hpi : p.val < I.start:=by change g < I.start;omega
    have hJ:=leadingRawGraft_later_maximal dgr fc V I p A.1.val A.2.1 P hp hpQ hf hI hpi
    let J:=shiftedSite I A.1.val
    let hg' : g ≤ n+A.1.val+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q
    let hpR : GramProper dgr fc V R:=(leadingRawGapArrayInsert_gramProper_iff dgr fc V g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q).mpr hpQ
    have hiJ : g ≤ J.start:=by change g ≤ I.start+A.1.val;omega
    have htail:=ih J (total-A.1.val) hg' A.2.2 Q hpQ hpR hQ hJ hiJ
    let h:=length_comp n total A.1.val (by have hc:=A.1.isLt;omega)
    have hcast:=(rawLengthCast_maximal_iff dgr fc V h R hpR hp' (shiftedSite J (total-A.1.val))).mpr htail
    have he : siteLengthCast h (shiftedSite J (total-A.1.val))=shiftedSite I total:=by
      refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
      · rw [siteLengthCast_start,shiftedSite_start,shiftedSite_start,shiftedSite_start]
        have hc:=A.1.isLt
        omega
      · rw [siteLengthCast_stop,shiftedSite_stop,shiftedSite_stop,shiftedSite_stop]
        have hc:=A.1.isLt
        omega
    exact he ▸ hcast

noncomputable def nativeHeadSite (n g total t : ℕ) (hg : g+1 ≤ n+1) (ht : 0< t) (htt : t ≤ total) : Site (n+total):=
  ⟨(),⟨(⟨g+(total-t),by change g+(total-t)< n+total+1;omega⟩,
    ⟨g+total,by change g+total< n+total+1;omega⟩),by dsimp;omega⟩⟩

 theorem nativeHeadSite_length (n g total t : ℕ) (hg : g+1 ≤ n+1) (ht : 0< t) (htt : t ≤ total) :
    (nativeHeadSite n g total t hg ht htt).length=t:=by change (g+total)-(g+(total-t))=t;omega

 theorem leadingRawGapArrayInsert_head_maximal (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g+1 ≤ n+1) (A : IndependentLeadingGapArray (g+1) total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp (g+1)) (ht : 0< A.1.val) :
    MaximalLeading dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg A P) hp'
      (nativeHeadSite n g total A.1.val hg ht (by have _h:=A.1.isLt;omega)):=by
  rcases A with ⟨⟨t,htt⟩,H,T⟩
  cases t with
  | zero=>exact False.elim (Nat.lt_irrefl 0 ht)
  | succ t=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p (t+1) H P
    let hpQ : GramProper dgr fc V Q:=(leadingRawGraft_gramProper_iff dgr fc V n p (t+1) H P).mpr hp
    have hfree : NoLeadingAtGap dgr fc V P hp p:=by
      intro J hJ hgap
      have h:=hf J hJ
      change J.start ≤ g ∧ g ≤ J.stop at hgap
      omega
    have hG:=rawInsert_graftSite_maximal dgr fc V p (by omega) H P hp hpQ hfree
    have hQ:=leadingRawGraft_startLowerBound dgr fc V p (t+1) H P hp hpQ hf
    let I:=graftSite p (show 0< t+1 by omega)
    let hg' : g ≤ n+(t+1)+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-(t+1)) (n+(t+1)) hg' T Q
    let hpR : GramProper dgr fc V R:=(leadingRawGapArrayInsert_gramProper_iff dgr fc V g (total-(t+1)) (n+(t+1)) hg' T Q).mpr hpQ
    have hT:=leadingRawGapArrayInsert_later_maximal dgr fc V I g (total-(t+1)) hg' T Q hpQ hpR hQ hG (le_refl g)
    let h:=length_comp n total (t+1) (by omega)
    have hcast:=(rawLengthCast_maximal_iff dgr fc V h R hpR hp' (shiftedSite I (total-(t+1)))).mpr hT
    have he : siteLengthCast h (shiftedSite I (total-(t+1)))=nativeHeadSite n g total (t+1) hg (by omega) (by omega):=by
      refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
      · rw [siteLengthCast_start,shiftedSite_start]
        rfl
      · rw [siteLengthCast_stop,shiftedSite_stop]
        change (g+(t+1))+(total-(t+1))=g+total
        omega
    exact he ▸ hcast

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_gap_late_recovery` -/

section

/-! The retained chronological boundary cannot end an inserted maximal
component. This makes the native last head length observable in the output. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n N : ℕ}

 theorem leadingRawGraft_late_maximal_reflect (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGraft dgr n p t Q P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1)) (J : Site (n+t))
    (hJ : MaximalLeading dgr fc V (leadingRawGraft dgr n p t Q P) hp' J) (hs : p.val+t < J.stop) :
    ∃I : Site n,MaximalLeading dgr fc V P hp I ∧ shiftedSite I t=J:=by
  cases t with
  | zero=>
    let I:=siteLengthCast (Nat.add_zero n) J
    have he : siteLengthCast (Nat.add_zero n).symm I=J:=siteLengthCast_apply_symm _ J
    have hI : MaximalLeading dgr fc V P hp I:=
      (rawLengthCast_maximal_iff dgr fc V (Nat.add_zero n).symm P hp hp' I).mp (he.symm ▸ hJ)
    refine ⟨I,hI,?_⟩
    refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
    · rw [shiftedSite_start,Nat.add_zero,siteLengthCast_start]
    · rw [shiftedSite_stop,Nat.add_zero,siteLengthCast_stop]
  | succ t=>
    rcases (rawInsert_maximal_leading_iff dgr fc V p (by omega) Q P hp hp' hf J).mp hJ with he|⟨I,hi,hI,he⟩
    · have hh:=congrArg LinearSite.stop he
      change J.stop=p.val+(t+1) at hh
      omega
    · refine ⟨I,hI,?_⟩
      have hh : shiftedSite I (t+1)=afterGraftSite (t:=t+1) I p hi.le:=site_ext _ _ (Subsingleton.elim _ _) rfl rfl
      exact hh.trans he

 theorem leadingRawGapArrayInsert_late_maximal_reflect (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp g) (J : Site (n+total))
    (hJ : MaximalLeading dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P) hp' J) (hs : g+total ≤ J.stop) :
    ∃I : Site n,MaximalLeading dgr fc V P hp I ∧ shiftedSite I total=J:=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>
      let I:=siteLengthCast (Nat.add_zero n) J
      have he : siteLengthCast (Nat.add_zero n).symm I=J:=siteLengthCast_apply_symm _ J
      have hI : MaximalLeading dgr fc V P hp I:=
        (rawLengthCast_maximal_iff dgr fc V (Nat.add_zero n).symm P hp hp' I).mp (he.symm ▸ hJ)
      refine ⟨I,hI,?_⟩
      refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
      · rw [shiftedSite_start,Nat.add_zero,siteLengthCast_start]
      · rw [shiftedSite_stop,Nat.add_zero,siteLengthCast_stop]
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let q:=A.1.val
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p q A.2.1 P
    let hpQ : GramProper dgr fc V Q:=(leadingRawGraft_gramProper_iff dgr fc V n p q A.2.1 P).mpr hp
    have hQ:=leadingRawGraft_startLowerBound dgr fc V p q A.2.1 P hp hpQ hf
    let hg' : g ≤ n+q+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-q) (n+q) hg' A.2.2 Q
    let hpR : GramProper dgr fc V R:=(leadingRawGapArrayInsert_gramProper_iff dgr fc V g (total-q) (n+q) hg' A.2.2 Q).mpr hpQ
    let h:=length_comp n total q (by have h:=A.1.isLt;dsimp [q];omega)
    let J':=siteLengthCast h.symm J
    have hJJ : siteLengthCast h J'=J:=siteLengthCast_apply_symm h J
    have hJ' : MaximalLeading dgr fc V R hpR J':=
      (rawLengthCast_maximal_iff dgr fc V h R hpR hp' J').mp (hJJ.symm ▸ hJ)
    have hs' : g+(total-q) ≤ J'.stop:=by rw [siteLengthCast_stop];omega
    obtain ⟨K,hK,heK⟩:=ih (total-q) (n+q) hg' A.2.2 Q hpQ hpR hQ J' hJ' hs'
    have hKs : p.val+q < K.stop:=by
      have hh:=congrArg LinearSite.stop heK
      rw [shiftedSite_stop,siteLengthCast_stop] at hh
      have hq:=A.1.isLt
      dsimp only [p,q] at *
      omega
    obtain ⟨I,hI,heI⟩:=leadingRawGraft_late_maximal_reflect dgr fc V p q A.2.1 P hp hpQ hf K hK hKs
    refine ⟨I,hI,?_⟩
    refine site_ext _ _ (Subsingleton.elim _ _) ?_ ?_
    · have h1:=congrArg LinearSite.start heI
      have h2:=congrArg LinearSite.start heK
      rw [shiftedSite_start] at h1
      rw [shiftedSite_start,siteLengthCast_start] at h2
      rw [shiftedSite_start]
      have hq:=A.1.isLt
      dsimp only [q] at *
      omega
    · have h1:=congrArg LinearSite.stop heI
      have h2:=congrArg LinearSite.stop heK
      rw [shiftedSite_stop] at h1
      rw [shiftedSite_stop,siteLengthCast_stop] at h2
      rw [shiftedSite_stop]
      have hq:=A.1.isLt
      dsimp only [q] at *
      omega

 theorem leadingRawGapArrayInsert_no_maximal_at_boundary (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp g) (J : Site (n+total))
    (hJ : MaximalLeading dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P) hp' J) : J.stop≠g+total:=by
  intro he
  obtain ⟨I,hI,hIJ⟩:=leadingRawGapArrayInsert_late_maximal_reflect dgr fc V g total n hg A P hp hp' hf J hJ he.ge
  have hstart:=hf I hI.1
  have hstop:=congrArg LinearSite.stop hIJ
  rw [shiftedSite_stop] at hstop
  have hpos:=I.2.property
  change I.start < I.stop at hpos
  omega

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_gap_joint_recovery` -/

section

/-! The actual output recovers every independent local word and the
complete shorter raw matching. The only domain condition is the genuine
empty-prefix frontier. No local restriction or decoder equation is input. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n : ℕ}

 theorem maximal_congr_raw (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (I : Site n)
    {P Q : RawPairing dgr n} (hp : GramProper dgr fc V P) (hq : GramProper dgr fc V Q) (he : P=Q) :
    MaximalLeading dgr fc V P hp I ↔ MaximalLeading dgr fc V Q hq I:=by cases he;rfl

private theorem maximal_eq_of_stop_eq (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (I J : Site n)
    (hI : MaximalLeading dgr fc V P hp I) (hJ : MaximalLeading dgr fc V P hp J) (hs : I.stop=J.stop) : I=J:=by
  by_contra hne
  have hsep:=maximal_leading_separated dgr fc V P hp I J hI hJ (Subsingleton.elim _ _) hne
  have hi:=I.2.property
  have hj:=J.2.property
  change I.start < I.stop at hi
  change J.start < J.stop at hj
  rcases hsep with hs'|hs' <;> omega

private theorem head_zero_no_maximal_end (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g+1 ≤ n+1) (A : IndependentLeadingGapArray (g+1) total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp (g+1)) (hzero : A.1.val=0) (J : Site (n+total))
    (hJ : MaximalLeading dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg A P) hp' J) : J.stop≠g+total:=by
  rcases A with ⟨⟨q,hq⟩,H,T⟩
  change q=0 at hzero
  subst q
  let p : Fin (n+1):=⟨g,by omega⟩
  let Q:=leadingRawGraft dgr n p 0 H P
  let hpQ : GramProper dgr fc V Q:=(leadingRawGraft_gramProper_iff dgr fc V n p 0 H P).mpr hp
  let hg' : g ≤ n+0+1:=by omega
  let R:=leadingRawGapArrayInsert dgr g total (n+0) hg' T Q
  let hpR : GramProper dgr fc V R:=(leadingRawGapArrayInsert_gramProper_iff dgr fc V g total (n+0) hg' T Q).mpr hpQ
  let h:=length_comp n total 0 (Nat.zero_le _)
  let J':=siteLengthCast h.symm J
  have hJJ : siteLengthCast h J'=J:=siteLengthCast_apply_symm h J
  have hJ' : MaximalLeading dgr fc V R hpR J':=
    (rawLengthCast_maximal_iff dgr fc V h R hpR hp' J').mp (hJJ.symm ▸ hJ)
  have hQ:=leadingRawGraft_startLowerBound dgr fc V p 0 H P hp hpQ hf
  have hne:=leadingRawGapArrayInsert_no_maximal_at_boundary dgr fc V g total (n+0) hg' T Q hpQ hpR hQ J' hJ'
  intro he
  exact hne ((siteLengthCast_stop h.symm J).trans he)

 theorem leadingRawGapArrayInsert_equal_head_length (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g+1 ≤ n+1) (A B : IndependentLeadingGapArray (g+1) total) (P Q : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hq : GramProper dgr fc V Q)
    (hf : LeadingStartLowerBound dgr fc V P hp (g+1)) (hh : LeadingStartLowerBound dgr fc V Q hq (g+1))
    (he : leadingRawGapArrayInsert dgr (g+1) total n hg A P=leadingRawGapArrayInsert dgr (g+1) total n hg B Q) : A.1.val=B.1.val:=by
  let hpA : GramProper dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg A P):=
    (leadingRawGapArrayInsert_gramProper_iff dgr fc V (g+1) total n hg A P).mpr hp
  let hpB : GramProper dgr fc V (leadingRawGapArrayInsert dgr (g+1) total n hg B Q):=
    (leadingRawGapArrayInsert_gramProper_iff dgr fc V (g+1) total n hg B Q).mpr hq
  by_cases hA : 0< A.1.val
  · have hAM:=leadingRawGapArrayInsert_head_maximal dgr fc V g total n hg A P hp hpA hf hA
    by_cases hB : 0< B.1.val
    · have hBM:=leadingRawGapArrayInsert_head_maximal dgr fc V g total n hg B Q hq hpB hh hB
      have hBM':=(maximal_congr_raw dgr fc V _ hpA hpB he).mpr hBM
      have hs:=maximal_eq_of_stop_eq dgr fc V _ hpA _ _ hAM hBM' rfl
      exact (nativeHeadSite_length n g total A.1.val hg hA (by have h:=A.1.isLt;omega)).symm.trans
        ((congrArg LinearSite.length hs).trans (nativeHeadSite_length n g total B.1.val hg hB (by have h:=B.1.isLt;omega)))
    · have hAM':=(maximal_congr_raw dgr fc V _ hpA hpB he).mp hAM
      exact False.elim ((head_zero_no_maximal_end dgr fc V g total n hg B Q hq hpB hh (by omega) _ hAM') rfl)
  · by_cases hB : 0< B.1.val
    · have hBM:=leadingRawGapArrayInsert_head_maximal dgr fc V g total n hg B Q hq hpB hh hB
      have hBM':=(maximal_congr_raw dgr fc V _ hpA hpB he).mpr hBM
      exact False.elim ((head_zero_no_maximal_end dgr fc V g total n hg A P hp hpA hf (by omega) _ hBM') rfl)
    · omega

 theorem leadingRawGraft_joint_injective (dgr : F → ℕ) (p : Fin (n+1)) (t : ℕ) :
    Function.Injective (fun x : GramRootedLeadingWord t × RawPairing dgr n=>leadingRawGraft dgr n p t x.1 x.2):=by
  cases t with
  | zero=>
    rintro ⟨H,P⟩ ⟨J,Q⟩ he
    have hp : P=Q:=rawLengthCast_injective dgr (Nat.add_zero n).symm he
    have hH : H=J:=by
      change @Eq Unit H J
      exact Subsingleton.elim _ _
    cases hp
    cases hH
    rfl
  | succ t=>
    rintro ⟨H,P⟩ ⟨J,Q⟩ he
    have hpair : (gramMinimalConfigurationRaw H.val,P)=(gramMinimalConfigurationRaw J.val,Q):=
      rawInsert_joint_injective dgr p he
    have hp : P=Q:=congrArg Prod.snd hpair
    have hH : H=J:=Subtype.ext (gramMinimalConfigurationRaw_injective (congrArg Prod.fst hpair))
    cases hp
    cases hH
    rfl

abbrev ProperRaw (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (n : ℕ) :=
  {P : RawPairing dgr n // GramProper dgr fc V P}

abbrev NativeRawFrontierInput (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (g total n : ℕ) :=
  Σ_A : IndependentLeadingGapArray g total,
    {P : ProperRaw dgr fc V n // LeadingStartLowerBound dgr fc V P.val P.property g}

noncomputable def nativeRawFrontierDecode (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) (Z : NativeRawFrontierInput dgr fc V g total n) : RawPairing dgr (n+total):=
  leadingRawGapArrayInsert dgr g total n hg Z.1 Z.2.val.val

 theorem nativeRawFrontierDecode_injective (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) : Function.Injective (nativeRawFrontierDecode dgr fc V g total n hg):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>
      rintro ⟨A,⟨⟨P,hp⟩,hf⟩⟩ ⟨B,⟨⟨Q,hq⟩,hh⟩⟩ he
      have hAB : A=B:=by
        change @Eq Unit A B
        exact Subsingleton.elim _ _
      cases hAB
      have hpq : P=Q:=rawLengthCast_injective dgr (Nat.add_zero n).symm he
      cases hpq
      rfl
    | succ total=>rintro ⟨A,_⟩;exact Empty.elim A
  | succ g ih=>
    rintro ⟨A,⟨⟨P,hp⟩,hf⟩⟩ ⟨B,⟨⟨Q,hq⟩,hh⟩⟩ he
    have ht:=leadingRawGapArrayInsert_equal_head_length dgr fc V g total n hg A B P Q hp hq hf hh he
    rcases A with ⟨a,H,T⟩
    rcases B with ⟨b,J,U⟩
    have hab : a=b:=Fin.ext ht
    subst b
    let p : Fin (n+1):=⟨g,by omega⟩
    let HP:=leadingRawGraft dgr n p a.val H P
    let JQ:=leadingRawGraft dgr n p a.val J Q
    let hpH : GramProper dgr fc V HP:=(leadingRawGraft_gramProper_iff dgr fc V n p a.val H P).mpr hp
    let hqJ : GramProper dgr fc V JQ:=(leadingRawGraft_gramProper_iff dgr fc V n p a.val J Q).mpr hq
    have hpf:=leadingRawGraft_startLowerBound dgr fc V p a.val H P hp hpH hf
    have hqf:=leadingRawGraft_startLowerBound dgr fc V p a.val J Q hq hqJ hh
    let hg' : g ≤ n+a.val+1:=by omega
    let h:=length_comp n total a.val (by have ha:=a.isLt;omega)
    change rawLengthCast dgr h (leadingRawGapArrayInsert dgr g (total-a.val) (n+a.val) hg' T HP)=
      rawLengthCast dgr h (leadingRawGapArrayInsert dgr g (total-a.val) (n+a.val) hg' U JQ) at he
    have htail : (⟨T,⟨⟨HP,hpH⟩,hpf⟩⟩ : NativeRawFrontierInput dgr fc V g (total-a.val) (n+a.val))=
        ⟨U,⟨⟨JQ,hqJ⟩,hqf⟩⟩:=ih (total-a.val) (n+a.val) hg' (rawLengthCast_injective dgr h he)
    have hTU : T=U:=congrArg Sigma.fst htail
    subst U
    have hPQ : HP=JQ:=congrArg (fun Z : NativeRawFrontierInput dgr fc V g (total-a.val) (n+a.val)=>Z.2.val.val) htail
    have hhead : (H,P)=(J,Q):=leadingRawGraft_joint_injective dgr p a.val hPQ
    have hHJ : H=J:=congrArg Prod.fst hhead
    have hpq : P=Q:=congrArg Prod.snd hhead
    cases hHJ
    cases hpq
    rfl

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_graft_residual_length` -/

section

/-! An actual stationary native leading graft preserves the computed
residual length. Every retained original edge has the same removal
status, while all genuinely inserted edges are actually removed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n t : ℕ}
section Actual
variable (dgr : F→ℕ) (fc : F→ C) (V : Setoid C) (p : Fin (n+1))
  (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing dgr n)
  (hp : GramProper dgr fc V P)
  (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
  (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1))

include ht hf in
 theorem native_graft_removed_retained_iff (e : Fin n) :
    Removed dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
      (gramSlot dgr (oldEdge (t:=t) p e) 0) ↔ Removed dgr fc V P hp (gramSlot dgr e 0):=by
  rw [removed_gramSlot_iff,removed_gramSlot_iff]
  constructor
  · rintro ⟨J,hs,hz⟩
    have hc:=(rawInsert_maximal_leading_iff dgr fc V p ht Q P hp hp' hf J.val).mp J.property
    rcases hc with he|⟨I,hpI,hM,he⟩
    · rw [he] at hs hz
      change p.val≤(if e.val< p.val then e.val else e.val+t) at hs
      change (if e.val< p.val then e.val else e.val+t)< p.val+t at hz
      split_ifs at hs hz <;> omega
    · refine ⟨⟨I,hM⟩,?_,?_⟩
      all_goals
        rw [←he] at hs hz
        change I.start+t≤(if e.val< p.val then e.val else e.val+t) at hs
        change (if e.val< p.val then e.val else e.val+t)< I.stop+t at hz
      · change I.start≤ e.val
        split_ifs at hs hz <;> omega
      · change e.val< I.stop
        split_ifs at hs hz <;> omega
  · rintro ⟨I,hs,hz⟩
    have hi:=hf I.val I.property.1
    have hpI : p.val< I.val.start:=by omega
    have hM : MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
        (afterGraftSite (t:=t) I.val p hpI.le):=
      (rawInsert_maximal_leading_iff dgr fc V p ht Q P hp hp' hf _).mpr
        (Or.inr ⟨I.val,hpI,I.property,rfl⟩)
    refine ⟨⟨_,hM⟩,?_,?_⟩
    · change I.val.start+t≤(if e.val< p.val then e.val else e.val+t)
      have hne : ¬e.val< p.val:=by omega
      rw [ite_eq_right hne]
      omega
    · change (if e.val< p.val then e.val else e.val+t)< I.val.stop+t
      have hne : ¬e.val< p.val:=by omega
      rw [ite_eq_right hne]
      omega

include ht hf in
 theorem native_graft_removed_new (e : Fin t) :
    Removed dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
      (gramSlot dgr (newEdge (t:=t) p e) 0):=by
  have hM : MaximalLeading dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
      (graftSite p ht):=
    (rawInsert_maximal_leading_iff dgr fc V p ht Q P hp hp' hf _).mpr (Or.inl rfl)
  rw [removed_gramSlot_iff]
  refine ⟨⟨_,hM⟩,?_,?_⟩
  · change p.val≤ p.val+e.val
    omega
  · change p.val+e.val< p.val+t
    have h:=e.isLt
    omega

include ht hf in
 theorem native_graft_retained_mem_iff (e : Fin n) :
    oldEdge (t:=t) p e∈forestRetainedEdges dgr fc V
      (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' ↔
    e∈forestRetainedEdges dgr fc V P hp:=by
  simp only [forestRetainedEdges,forestRemovedEdges,Finset.mem_sdiff,Finset.mem_univ,
    Finset.mem_filter,true_and,native_graft_removed_retained_iff dgr fc V p ht Q P hp hp' hf]

include ht hf in
 theorem native_graft_forestResidualLength :
    forestResidualLength dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'=
      forestResidualLength dgr fc V P hp:=by
  unfold forestResidualLength
  symm
  apply Finset.card_bij (fun e _=>oldEdge (t:=t) p e)
  · intro e he
    exact (native_graft_retained_mem_iff dgr fc V p ht Q P hp hp' hf e).mpr he
  · intro e he f hf' h
    exact Sum.inl.inj ((edgeEquiv (t:=t) p).injective h)
  · intro f hf'
    obtain ⟨z,hz⟩:=(edgeEquiv (t:=t) p).surjective f
    cases z with
    | inl e=>
      change oldEdge (t:=t) p e=f at hz
      refine ⟨e,?_,hz⟩
      exact (native_graft_retained_mem_iff dgr fc V p ht Q P hp hp' hf e).mp (hz.symm ▸ hf')
    | inr e=>
      change newEdge (t:=t) p e=f at hz
      have hn : ¬Removed dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp'
          (gramSlot dgr f 0):=by
        simpa only [forestRetainedEdges,forestRemovedEdges,Finset.mem_sdiff,Finset.mem_univ,
          Finset.mem_filter,true_and] using hf'
      exact False.elim (hn (hz ▸ native_graft_removed_new dgr fc V p ht Q P hp hp' hf e))
end Actual
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
