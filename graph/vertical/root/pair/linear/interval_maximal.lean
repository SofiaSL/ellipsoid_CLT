import graph.vertical.root.pair.linear.interval

/-!
# Interval maximal

This module collects the following parts, each in its own section:

- `interval_adjacent`: Adjacent leading intervals in a genuine mixed word merge. Direct original-slot charts supply the whole union matching. The proof transfers its two actual restrictions into the pure overlap theorem, in
- `interval_span`: Exact original-position geometry of an ordered interval union.
- `interval_union`: Actual mixed leading intervals merge whenever they overlap or touch. The ordered span and both charts are computed from original positions.
- `interval_maximal`: The genuine maximal leading intervals of an actual mixed word. Every leading interval has one maximal owner. Distinct maximal owners in one original walk are strictly separated, including a retained e
-/

/-! ## `interval_adjacent` -/

section

/-! Adjacent leading intervals in a genuine mixed word merge. Direct
original-slot charts supply the whole union matching. The proof transfers
its two actual restrictions into the pure overlap theorem, including all
arithmetic index casts, then returns to the actual mixed generated kernel. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram OriginalEstimatesProof
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

 omit [Fintype B] in
 theorem leading_adjacent_cover (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (I : LinearSite l) (r : Fin (I.length+1))
    (hr0 : 0 < r.val) (hr : r.val < I.length)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (hfirst : Closed τ k (subsite I 0 r hr0) P)
    (hsecond : Closed τ k (subsite I r (Fin.last I.length) hr) P)
    (hδfirst : gramDimensionDeficit (pattern τ k next (subsite I 0 r hr0) P X hfirst)=0)
    (hδsecond : gramDimensionDeficit
      (pattern τ k next (subsite I r (Fin.last I.length) hr) P X hsecond)=0) :
    gramDimensionDeficit (pattern τ k next I P X
      (closed_cover τ k I r r (Nat.le_refl r.val) hr0 hr P hfirst hsecond))=0 := by
  let hU := closed_cover τ k I r r (Nat.le_refl r.val) hr0 hr P hfirst hsecond
  let U := pattern τ k next I P X hU
  let W := pairing τ k next I P X hU
  let a : Fin I.length := ⟨0,I.length_pos⟩
  have hNle : r.val ≤ I.length := by have h := r.isLt;omega
  have hAstart : subsitePureStart I 0 r hr0=a := by apply Fin.ext;rfl
  have hCstart : subsitePureStart I r (Fin.last I.length) hr=
      gramChronologicalEdgeAt I.length_pos a r.val := by
    apply Fin.ext
    change r.val=(0+r.val)%I.length
    simp only [zero_add,Nat.mod_eq_of_lt hr]
  have hAlen : (subsite I 0 r hr0).length=r.val := by
    change (I.start+r.val)-(I.start+0)=r.val
    omega
  have hClen : (subsite I r (Fin.last I.length) hr).length=I.length-r.val := by
    change (I.start+I.length)-(I.start+r.val)=I.length-r.val
    omega
  have hA0 := closed_subsite_pure τ k I 0 r hr0 P hU hfirst
  rw [hAstart] at hA0
  have hAN : GramLocalIntervalMateClosed I.length_pos a hNle W.val := by
    change GramLocalIntervalMateClosed I.length_pos a hNle (raw τ k I P hU)
    simpa only [hAlen] using hA0
  have hC0 := closed_subsite_pure τ k I r (Fin.last I.length) hr P hU hsecond
  rw [hCstart] at hC0
  have hCN : GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) W.val := by
    change GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) (raw τ k I P hU)
    simpa only [hClen] using hC0
  have hrawA := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I 0 r hr0) a (subsite_length_le I 0 r hr0) (raw τ k I P hU)
    (closed_subsite_pure τ k I 0 r hr0 P hU hfirst) hA0 hAstart).symm.trans
      (raw_subsite τ k I 0 r hr0 P hU hfirst)
  have hrawC := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I r (Fin.last I.length) hr) (gramChronologicalEdgeAt I.length_pos a r.val)
    (subsite_length_le I r (Fin.last I.length) hr) (raw τ k I P hU)
    (closed_subsite_pure τ k I r (Fin.last I.length) hr P hU hsecond) hC0 hCstart).symm.trans
      (raw_subsite τ k I r (Fin.last I.length) hr P hU hsecond)
  have hAP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos a hAlen
    (subsite_length_le I 0 r hr0) hNle W.val hA0 hAN
  have hCP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos
    (gramChronologicalEdgeAt I.length_pos a r.val) hClen
    (subsite_length_le I r (Fin.last I.length) hr) (Nat.sub_le I.length r.val) W.val hC0 hCN
  have hδA : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (subsite I 0 r hr0) P X hfirst)
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)
      (pairing τ k next (subsite I 0 r hr0) P X hfirst)
      (gramLocalGeneratedIntervalPairing U W I.length_pos a hNle hAN)
      (minimal τ k next (subsite I 0 r hr0) P X hfirst)
      (gramLocalGeneratedInterval_minimal U W I.length_pos a hNle hAN)
      hAlen ((heq_of_eq hrawA).symm.trans hAP)
    exact he.symm.trans hδfirst
  have hδC : gramDimensionDeficit (gramLocalGeneratedIntervalPattern U W I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (subsite I r (Fin.last I.length) hr) P X hsecond)
      (gramLocalGeneratedIntervalPattern U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (pairing τ k next (subsite I r (Fin.last I.length) hr) P X hsecond)
      (gramLocalGeneratedIntervalPairing U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (minimal τ k next (subsite I r (Fin.last I.length) hr) P X hsecond)
      (gramLocalGeneratedInterval_minimal U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      hClen ((heq_of_eq hrawC).symm.trans hCP)
    exact he.symm.trans hδsecond
  have hfull : GramLocalIntervalMateClosed I.length_pos a (Nat.le_refl I.length) W.val := by
    intro z _
    refine Finset.mem_image.mpr ⟨(W.val.val z).1.1,Finset.mem_univ _,?_⟩
    apply Fin.ext
    change (0+(W.val.val z).1.1.val)%I.length=(W.val.val z).1.1.val
    simp only [zero_add,Nat.mod_eq_of_lt (W.val.val z).1.1.isLt]
  have hz := gramLocalGeneratedInterval_append_zero_deficit U W I.length_pos a
    (Nat.le_refl I.length) hNle hr0 hr hAN hCN hδA hδC
  rw [gramLocalGeneratedInterval_full_deficit U W (minimal τ k next I P X hU)
    I.length_pos a hfull] at hz
  exact hz

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_span` -/

section

/-! Exact original-position geometry of an ordered interval union. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

 omit [Fintype B] in
 theorem site_ext (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start=J.start) (ht : I.stop=J.stop) : I=J := by
  rcases I with ⟨b,I⟩
  rcases J with ⟨c,J⟩
  dsimp only at hc
  subst c
  apply congrArg (Sigma.mk b)
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    exact hs
  · apply Fin.ext
    exact ht

omit [Fintype B] in
noncomputable def span (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) : LinearSite l :=
  ⟨I.1,⟨(I.2.val.1,Fin.cast (congrArg (fun b => l b+1) hc.symm) J.2.val.2),by
    have hJ := J.2.property
    change I.start < J.stop
    change J.start < J.stop at hJ
    omega⟩⟩

 omit [Fintype B] in
 theorem span_start (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) :
    (span I J hc hs).start=I.start := rfl

 omit [Fintype B] in
 theorem span_stop (I J : LinearSite l) (hc : I.1=J.1) (hs : I.start ≤ J.start) :
    (span I J hc hs).stop=J.stop := rfl

noncomputable def spanFirstEnd (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop) : Fin ((span I J hc hs).length+1) :=
  ⟨I.length,by
    have hspan := start_add_length (span I J hc hs)
    have hI := start_add_length I
    rw [span_start,span_stop] at hspan
    omega⟩

noncomputable def spanSecondStart (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) : Fin ((span I J hc hs).length+1) :=
  ⟨J.start-I.start,by
    have hspan := start_add_length (span I J hc hs)
    have hJ := J.2.property
    rw [span_start,span_stop] at hspan
    change J.start < J.stop at hJ
    omega⟩

 omit [Fintype B] in
 theorem spanSecondStart_lt (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) : (spanSecondStart I J hc hs).val < (span I J hc hs).length := by
  have hspan := start_add_length (span I J hc hs)
  have hJ := J.2.property
  rw [span_start,span_stop] at hspan
  change J.start < J.stop at hJ
  change J.start-I.start < (span I J hc hs).length
  omega

 omit [Fintype B] in
 theorem span_subsite_first (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop) :
    subsite (span I J hc hs) 0 (spanFirstEnd I J hc hs ht) I.length_pos=I := by
  apply site_ext
  · rfl
  · change I.start+0=I.start
    omega
  · change I.start+I.length=I.stop
    exact start_add_length I

 omit [Fintype B] in
 theorem span_subsite_second (I J : LinearSite l) (hc : I.1=J.1)
    (hs : I.start ≤ J.start) :
    subsite (span I J hc hs) (spanSecondStart I J hc hs)
      (Fin.last (span I J hc hs).length) (spanSecondStart_lt I J hc hs)=J := by
  apply site_ext
  · exact hc
  · change I.start+(J.start-I.start)=J.start
    omega
  · change I.start+(span I J hc hs).length=J.stop
    have hspan := start_add_length (span I J hc hs)
    simpa only [span_start,span_stop] using hspan

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_union` -/

section

/-! Actual mixed leading intervals merge whenever they overlap or touch.
The ordered span and both charts are computed from original positions. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

 def LeadingAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (P : RawPairing τ k l)
    (X : SameRawNumericLabels τ k l next P d m) (I : LinearSite l) : Prop :=
  ∃ h : Closed τ k I P,gramDimensionDeficit (pattern τ k next I P X h)=0

 omit [Fintype B] in
 theorem LeadingAt.span (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (P : RawPairing τ k l)
    (X : SameRawNumericLabels τ k l next P d m) (I J : LinearSite l)
    (hc : I.1=J.1) (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop)
    (hoverlap : J.start ≤ I.stop) (hI : LeadingAt τ k next P X I)
    (hJ : LeadingAt τ k next P X J) : LeadingAt τ k next P X (FreeLinearInterval.span I J hc hs) := by
  by_cases heq : I.start=J.start
  · have hu : FreeLinearInterval.span I J hc hs=J := site_ext _ _ hc heq rfl
    rw [hu]
    exact hJ
  · let U := FreeLinearInterval.span I J hc hs
    let r := spanSecondStart I J hc hs
    let N := spanFirstEnd I J hc hs ht
    have hr0 : 0 < r.val := by change 0 < J.start-I.start;omega
    have hN : 0 < N.val := I.length_pos
    have hr : r.val < U.length := spanSecondStart_lt I J hc hs
    have hrN : r.val ≤ N.val := by
      change J.start-I.start ≤ I.length
      have hlen := start_add_length I
      omega
    have hfirst : LeadingAt τ k next P X (subsite U 0 N hN) := by
      rw [span_subsite_first]
      exact hI
    have hsecond : LeadingAt τ k next P X (subsite U r (Fin.last U.length) hr) := by
      rw [span_subsite_second]
      exact hJ
    by_cases he : r.val=N.val
    · have her : r=N := Fin.ext he
      have hfirstR : LeadingAt τ k next P X (subsite U 0 r hr0) := by
        simpa only [her] using hfirst
      obtain ⟨hA,hδA⟩ := hfirstR
      obtain ⟨hC,hδC⟩ := hsecond
      refine ⟨closed_cover τ k U r r (Nat.le_refl _) hr0 hr P hA hC,?_⟩
      exact leading_adjacent_cover τ k next U r hr0 hr P X hA hC hδA hδC
    · have hrN' : r.val < N.val := by omega
      obtain ⟨hA,hδA⟩ := hfirst
      obtain ⟨hC,hδC⟩ := hsecond
      refine ⟨closed_cover τ k U r N hrN hN hr P hA hC,?_⟩
      exact leading_cover τ k next U r N hr0 hrN' hN hr P X hA hC hδA hδC

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_maximal` -/

section

/-! The genuine maximal leading intervals of an actual mixed word.
Every leading interval has one maximal owner. Distinct maximal owners in
one original walk are strictly separated, including a retained edge
between them. This is an original-position partition, not an ear history. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

 def Inside (I J : LinearSite l) : Prop := I.1=J.1 ∧ J.start ≤ I.start ∧ I.stop ≤ J.stop

 omit [Fintype B] in
 theorem inside_refl (I : LinearSite l) : Inside I I := ⟨rfl,le_refl _,le_refl _⟩

 omit [Fintype B] in
 theorem Inside.trans {I J K : LinearSite l} (h : Inside I J) (h' : Inside J K) : Inside I K :=
  ⟨h.1.trans h'.1,h'.2.1.trans h.2.1,h.2.2.trans h'.2.2⟩

 omit [Fintype B] in
 theorem Inside.eq_of_length_eq {I J : LinearSite l} (h : Inside I J)
    (he : I.length=J.length) : I=J := by
  have hI := start_add_length I
  have hJ := start_add_length J
  have hs := h.2.1
  have ht := h.2.2
  apply site_ext I J h.1 <;> omega

 omit [Fintype B] in
 theorem Inside.length_le {I J : LinearSite l} (h : Inside I J) : I.length ≤ J.length := by
  have hI := start_add_length I
  have hJ := start_add_length J
  have hs := h.2.1
  have ht := h.2.2
  omega

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 def MaximalLeading (I : LinearSite l) : Prop := LeadingAt τ k next P X I ∧
  ∀ J : LinearSite l,LeadingAt τ k next P X J → Inside I J → J=I

 theorem exists_maximal_leading (I : LinearSite l) (hI : LeadingAt τ k next P X I) :
    ∃ J : LinearSite l,MaximalLeading τ k next P X J ∧ Inside I J := by
  let A : Finset (LinearSite l) := Finset.univ.filter (fun J => LeadingAt τ k next P X J ∧ Inside I J)
  have hA : A.Nonempty := ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI,inside_refl I⟩⟩
  obtain ⟨J,hJ,hmax⟩ := A.exists_max_image LinearSite.length hA
  obtain ⟨hJL,hIJ⟩ := (Finset.mem_filter.mp hJ).2
  refine ⟨J,⟨hJL,?_⟩,hIJ⟩
  intro K hK hJK
  have hKmem : K ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK,hIJ.trans hJK⟩
  have hlen : J.length=K.length := Nat.le_antisymm hJK.length_le (hmax K hKmem)
  exact (hJK.eq_of_length_eq hlen).symm

 omit [Fintype B] in
 theorem maximal_leading_ordered_separated (I J : LinearSite l)
    (hI : MaximalLeading τ k next P X I) (hJ : MaximalLeading τ k next P X J)
    (hc : I.1=J.1) (hs : I.start ≤ J.start) (hne : I ≠ J) : I.stop < J.start := by
  by_contra hgap
  have hoverlap : J.start ≤ I.stop := by omega
  have ht : I.stop ≤ J.stop := by
    by_contra h
    have hJI : Inside J I := ⟨hc.symm,hs,by omega⟩
    exact hne (hJ.2 I hI.1 hJI)
  have hU := LeadingAt.span τ k next P X I J hc hs ht hoverlap hI.1 hJ.1
  have hIU : Inside I (span I J hc hs) := ⟨rfl,le_refl _,ht⟩
  have hJU : Inside J (span I J hc hs) := ⟨hc.symm,hs,le_refl _⟩
  have hi := hI.2 _ hU hIU
  have hj := hJ.2 _ hU hJU
  exact hne (hi.symm.trans hj)

 omit [Fintype B] in
 theorem maximal_leading_separated (I J : LinearSite l)
    (hI : MaximalLeading τ k next P X I) (hJ : MaximalLeading τ k next P X J)
    (hc : I.1=J.1) (hne : I ≠ J) : I.stop < J.start ∨ J.stop < I.start := by
  by_cases hs : I.start ≤ J.start
  · exact Or.inl (maximal_leading_ordered_separated τ k next P X I J hI hJ hc hs hne)
  · exact Or.inr (maximal_leading_ordered_separated τ k next P X J I hJ hI hc.symm (by omega) hne.symm)

 theorem exists_unique_maximal_owner (I : LinearSite l) (hI : LeadingAt τ k next P X I) :
    ∃! J : LinearSite l,MaximalLeading τ k next P X J ∧ Inside I J := by
  obtain ⟨J,hJ,hIJ⟩ := exists_maximal_leading τ k next P X I hI
  refine ⟨J,⟨hJ,hIJ⟩,?_⟩
  intro K hK
  by_contra hne
  have hc : J.1=K.1 := hIJ.1.symm.trans hK.2.1
  have hs := maximal_leading_separated τ k next P X J K hJ hK.1 hc (fun h => hne h.symm)
  have hp := I.2.property
  change I.start < I.stop at hp
  rcases hs with hs|hs <;> have hinside := hK.2 <;> have hinside' := hIJ <;> dsimp [Inside] at hinside hinside' <;> omega

noncomputable def maximalLeadingIntervals : Finset (LinearSite l) :=
  Finset.univ.filter (MaximalLeading τ k next P X)

 theorem mem_maximalLeadingIntervals (I : LinearSite l) :
    I ∈ maximalLeadingIntervals τ k next P X ↔ MaximalLeading τ k next P X I := by
  simp only [maximalLeadingIntervals,Finset.mem_filter,Finset.mem_univ,true_and]
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
