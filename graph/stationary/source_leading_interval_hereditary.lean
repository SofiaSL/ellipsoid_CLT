import graph.stationary.source_leading
import graph.stationary.source_gram
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.linear.interval_maximal
import graph.offdiag.gram.leading.word_glue

/-!
# Source leading interval hereditary

This module collects the following parts, each in its own section:

- `source_leading_proper_transport`: Proper original Gram ports survive genuine independent insertion in both directions. This uses the proved literal coordinate coproduct, not numerical distinctness of unrelated classes.
- `source_maximal_leading_intervals`: The actual maximal leading intervals of an arbitrary stationary source form a canonical separated forest. Local restriction and pure Gram overlap supply merge closure; no maximality or partition premi
- `source_leading_interval_hereditary`: A positive original mate-closed subinterval of a genuine stationary leading interval is leading. The proof uses the true pure restriction, not a supplied deficit/kernel statement for the subinterval.
-/

/-! ## `source_leading_proper_transport` -/

section

/-! Proper original Gram ports survive genuine independent insertion in
both directions. This uses the proved literal coordinate coproduct,
not numerical distinctness of unrelated classes. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n t : ℕ}

 def LocalProper (Q : GramRawPairing t) : Prop:=
  ∀e,¬(gramCoordinateSetoid Q).r (e,0) (e,1)

 theorem gramProper_rawInsert_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (p : Fin (n+1)) (Q : GramRawPairing t) (P : RawPairing r n) :
    GramProper r fc U (rawInsert r p Q P)↔GramProper r fc U P ∧ LocalProper Q:=by
  let E:=circleQuotientEquiv r fc U p Q P
  have ho (c : PhysicalCircle C n) :
      E (Quotient.mk _ (circleEquiv (t:=t) p (.inl c)))=.inl (Quotient.mk _ c):=
    quotientCircleLabel_old r fc U p Q P c
  have hn (c : GramCoordinateOccurrence t) :
      E (Quotient.mk _ (circleEquiv (C:=C) (t:=t) p (.inr c)))=.inr (Quotient.mk _ c):=
    quotientCircleLabel_new r fc U p Q P c
  constructor
  · intro h
    constructor
    · intro e he
      apply h (oldEdge (t:=t) p e)
      apply Quotient.exact
      apply E.injective
      change E (Quotient.mk _ (circleEquiv p (.inl (.inr (e,0)))))=
        E (Quotient.mk _ (circleEquiv p (.inl (.inr (e,1)))))
      rw [ho,ho]
      exact congrArg Sum.inl (Quotient.sound he)
    · intro e he
      apply h (newEdge (t:=t) p e)
      apply Quotient.exact
      apply E.injective
      change E (Quotient.mk _ (circleEquiv p (.inr (e,0))))=
        E (Quotient.mk _ (circleEquiv p (.inr (e,1))))
      rw [hn,hn]
      exact congrArg Sum.inr (Quotient.sound he)
  · rintro ⟨hP,hQ⟩ e he
    obtain ⟨x,rfl⟩:=(edgeEquiv (t:=t) p).surjective e
    cases x with
    | inl e=>
      apply hP e
      have hh:=congrArg E (Quotient.sound he)
      change E (Quotient.mk _ (circleEquiv p (.inl (.inr (e,0)))))=
        E (Quotient.mk _ (circleEquiv p (.inl (.inr (e,1))))) at hh
      rw [ho,ho] at hh
      exact Quotient.exact (Sum.inl.inj hh)
    | inr e=>
      apply hQ e
      have hh:=congrArg E (Quotient.sound he)
      change E (Quotient.mk _ (circleEquiv p (.inr (e,0))))=
        E (Quotient.mk _ (circleEquiv p (.inr (e,1)))) at hh
      rw [hn,hn] at hh
      exact Quotient.exact (Sum.inr.inj hh)

 theorem minimalConfiguration_localProper (Q : GramMinimalConfiguration t) :
    LocalProper (gramMinimalConfigurationRaw Q):=by
  intro e
  exact (gramMinimalPattern Q.2.val).coordinate_distinct e

 theorem leading_rawInsert_gramProper_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (p : Fin (n+1)) (Q : GramZeroDefectSlice t) (P : RawPairing r n) :
    GramProper r fc U (rawInsert r p (gramMinimalConfigurationRaw Q.val) P)↔GramProper r fc U P:=by
  rw [gramProper_rawInsert_iff]
  exact and_iff_left (minimalConfiguration_localProper Q.val)

/-- The actual erasure yields a structurally proper lower original word. -/
 theorem retainedRaw_gramProper (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P) :
    GramProper r fc U (retainedRaw r I P h):=by
  have hraw:=raw_rebuild r I P h
  have hproper : GramProper r fc U
      (rawInsert r (position I) (raw r I P h) (retainedRaw r I P h)):=by
    apply (gramProper_rawLengthCast_iff r fc U (lower_add_length I) _).mp
    rw [hraw]
    exact hp
  exact ((gramProper_rawInsert_iff r fc U (position I) _ _).mp hproper).1

/-- A literal one-edge interval, including either boundary of the walk. -/
 def singleEdgeSite (e : Fin n) : Site n:=
  ⟨(),⟨(e.castSucc,e.succ),by change e.val< e.val+1;omega⟩⟩

 theorem singleEdgeSite_length (e : Fin n) : (singleEdgeSite e).length=1:=by
  change e.val+1-e.val=1
  omega

private theorem deficit_eq_zero_of_length_one {L : ℕ} (h : L=1) (g : GramWickPattern L) :
    gramDimensionDeficit g=0:=by
  cases h
  exact gramOnePattern_deficit g

/-- Actual one-edge mate closure is already a genuine leading interval.
In particular a no-leading residual cannot contain an internal loop. -/
 theorem singleEdge_leading_of_closed (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (e : Fin n) (P : RawPairing r n) (hp : GramProper r fc U P)
    (hc : Closed r (singleEdgeSite e) P) : Leading r fc U (singleEdgeSite e) P hp:=
  ⟨hc,deficit_eq_zero_of_length_one (singleEdgeSite_length e) _⟩

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_maximal_leading_intervals` -/

section

/-! The actual maximal leading intervals of an arbitrary stationary
source form a canonical separated forest. Local restriction and pure
Gram overlap supply merge closure; no maximality or partition premise
is assumed. The only copied geometry is the source-free Unit-index
chronology. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram OriginalEstimatesProof
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n : ℕ}

 def LeadingAt (dgr : F→ℕ) (fc : F→ C) (V : Setoid C)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) (I : Site n) : Prop:=
  Leading dgr fc V I P hp

 theorem slot_subsite (dgr : F→ℕ) (I : Site n)
    (a z : Fin (I.length+1)) (haz : a.val < z.val)
    (w : GramWickSlot (subsite I a z haz).length) :
    slot dgr I (gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz)
      (subsite_length_le I a z haz) w)=slot dgr (subsite I a z haz) w:=by
  apply Sigma.ext
  · apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have hb:=subsite_bound I a z haz
      have hw:=w.1.1.isLt
      have hlt : a.val+w.1.1.val < I.length:=by
        change a.val+(subsite I a z haz).length ≤ I.length at hb
        omega
      change I.start+(a.val+w.1.1.val)%I.length=(I.start+a.val)+w.1.1.val
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · rfl
  · rfl

section Raw
variable (dgr : F→ℕ) (I : Site n)
  (a z : Fin (I.length+1)) (haz : a.val < z.val) (P : RawPairing dgr n)
  (hI : Closed dgr I P) (hJ : Closed dgr (subsite I a z haz) P)

 theorem raw_subsite_mate (w : GramWickSlot (subsite I a z haz).length) :
    (raw dgr I P hI).val
      (gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz) (subsite_length_le I a z haz) w)=
    gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz) (subsite_length_le I a z haz)
      ((raw dgr (subsite I a z haz) P hJ).val w) := by
  apply slot_injective dgr I
  rw [raw_original,slot_subsite,slot_subsite,raw_original]

include hJ in
 theorem closed_subsite_pure : GramLocalIntervalMateClosed I.length_pos
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) (raw dgr I P hI) := by
  intro w hw
  obtain ⟨v,rfl⟩ := (gramLocalCyclicSlot_range_iff I.length_pos
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) w).mpr hw
  rw [raw_subsite_mate dgr I a z haz P hI hJ]
  exact Finset.mem_image.mpr ⟨((raw dgr (subsite I a z haz) P hJ).val v).1.1,
    Finset.mem_univ _,rfl⟩

 theorem raw_subsite : gramLocalClosedRawPairing I.length_pos (subsitePureStart I a z haz)
    (subsite_length_le I a z haz) (raw dgr I P hI)
      (closed_subsite_pure dgr I a z haz P hI hJ)=raw dgr (subsite I a z haz) P hJ := by
  apply Wick.Pairing.ext
  intro w
  apply gramLocalCyclicSlot_injective I.length_pos (subsitePureStart I a z haz)
    (subsite_length_le I a z haz)
  rw [gramLocalClosedRawPairing_original,raw_subsite_mate dgr I a z haz P hI hJ]
end Raw
 def gramSlot (dgr : F→ℕ) (e : Fin n) (u : Fin 4) : GlobalSlots (degree dgr n):=
  ⟨.inr (e,u),⟨0,by change 0 < 1;omega⟩⟩

section Cover
variable (dgr : F→ℕ)

 def On (I : Site n) (z : GlobalSlots (degree dgr n)) : Prop :=
  ∃ w : GramWickSlot I.length,slot dgr I w=z

 theorem on_iff (I : Site n) (z : GlobalSlots (degree dgr n)) :
    On dgr I z ↔ ∃ (e : Fin n) (u : Fin 4),gramSlot dgr e u=z ∧
      I.start ≤ e.val ∧ e.val < I.stop := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨edge I w.1.1,w.1.2,rfl,?_,?_⟩
    · change I.start ≤ I.start+w.1.1.val
      omega
    · change I.start+w.1.1.val < I.stop
      have he := start_add_length I
      have hw := w.1.1.isLt
      omega
  · rintro ⟨e,u,rfl,he,hstop⟩
    have hlt : e.val-I.start < I.length := by
      have hlen := start_add_length I
      omega
    refine ⟨⟨(⟨e.val-I.start,hlt⟩,u),0⟩,?_⟩
    apply Sigma.ext
    · apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change I.start+(e.val-I.start)=e.val
        omega
      · rfl
    · rfl

 theorem Closed.on (I : Site n) (P : RawPairing dgr n) (h : Closed dgr I P)
    {z : GlobalSlots (degree dgr n)} (hz : On dgr I z) : On dgr I (P.val z) := by
  obtain ⟨w,rfl⟩ := hz
  exact h w

 theorem on_cover (I : Site n) (r N : Fin (I.length+1)) (hrN : r.val ≤ N.val)
    (hN : 0 < N.val) (hr : r.val < I.length)
    (z : GlobalSlots (degree dgr n)) : On dgr I z ↔
      On dgr (subsite I 0 N hN) z ∨
      On dgr (subsite I r (Fin.last I.length) hr) z := by
  constructor
  · intro hz
    obtain ⟨e,u,he,hs,ht⟩ := (on_iff dgr I z).mp hz
    by_cases hleft : e.val < I.start+N.val
    · left
      apply (on_iff dgr (subsite I 0 N hN) z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+0 ≤ e.val
        omega
      · exact hleft
    · right
      apply (on_iff dgr (subsite I r (Fin.last I.length) hr) z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+r.val ≤ e.val
        omega
      · change e.val < I.start+I.length
        rw [start_add_length]
        exact ht
  · intro hz
    rcases hz with hz|hz
    · obtain ⟨e,u,he,hs,ht⟩ := (on_iff dgr (subsite I 0 N hN) z).mp hz
      apply (on_iff dgr I z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+0 ≤ e.val at hs
        omega
      · change e.val < I.start+N.val at ht
        have hlast := N.isLt
        have hlen := start_add_length I
        omega
    · obtain ⟨e,u,he,hs,ht⟩ :=
        (on_iff dgr (subsite I r (Fin.last I.length) hr) z).mp hz
      apply (on_iff dgr I z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+r.val ≤ e.val at hs
        omega
      · change e.val < I.start+I.length at ht
        rwa [start_add_length] at ht

 theorem closed_cover (I : Site n) (r N : Fin (I.length+1)) (hrN : r.val ≤ N.val)
    (hN : 0 < N.val) (hr : r.val < I.length) (P : RawPairing dgr n)
    (hfirst : Closed dgr (subsite I 0 N hN) P)
    (hsecond : Closed dgr (subsite I r (Fin.last I.length) hr) P) : Closed dgr I P := by
  intro w
  have hw := (on_cover dgr I r N hrN hN hr (slot dgr I w)).mp ⟨w,rfl⟩
  apply (on_cover dgr I r N hrN hN hr _).mpr
  exact hw.elim (fun h => Or.inl (hfirst.on dgr _ P h))
    (fun h => Or.inr (hsecond.on dgr _ P h))

end Cover

 theorem leading_cover (dgr : F→ℕ) (fc : F→ C) (V : Setoid C) (I : Site n) (r N : Fin (I.length+1))
    (hr0 : 0 < r.val) (hrN : r.val < N.val) (hN : 0 < N.val) (hr : r.val < I.length)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hfirst : Closed dgr (subsite I 0 N hN) P)
    (hsecond : Closed dgr (subsite I r (Fin.last I.length) hr) P)
    (hδfirst : gramDimensionDeficit (pattern dgr fc V (subsite I 0 N hN) P hp hfirst)=0)
    (hδsecond : gramDimensionDeficit
      (pattern dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)=0) :
    gramDimensionDeficit (pattern dgr fc V I P hp
      (closed_cover dgr I r N (Nat.le_of_lt hrN) hN hr P hfirst hsecond))=0 := by
  let hU := closed_cover dgr I r N (Nat.le_of_lt hrN) hN hr P hfirst hsecond
  let U := pattern dgr fc V I P hp hU
  let W := pairing dgr fc V I P hp hU
  let a : Fin I.length := ⟨0,I.length_pos⟩
  have hNle : N.val ≤ I.length := by have h := N.isLt;omega
  have hAstart : subsitePureStart I 0 N hN=a := by apply Fin.ext;rfl
  have hCstart : subsitePureStart I r (Fin.last I.length) hr=
      gramChronologicalEdgeAt I.length_pos a r.val := by
    apply Fin.ext
    change r.val=(0+r.val)%I.length
    simp only [zero_add,Nat.mod_eq_of_lt hr]
  have hAlen : (subsite I 0 N hN).length=N.val := by
    change (I.start+N.val)-(I.start+0)=N.val
    omega
  have hClen : (subsite I r (Fin.last I.length) hr).length=I.length-r.val := by
    change (I.start+I.length)-(I.start+r.val)=I.length-r.val
    omega
  have hA0 := closed_subsite_pure dgr I 0 N hN P hU hfirst
  rw [hAstart] at hA0
  have hAN : GramLocalIntervalMateClosed I.length_pos a hNle W.val := by
    change GramLocalIntervalMateClosed I.length_pos a hNle (raw dgr I P hU)
    simpa only [hAlen] using hA0
  have hC0 := closed_subsite_pure dgr I r (Fin.last I.length) hr P hU hsecond
  rw [hCstart] at hC0
  have hCN : GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) W.val := by
    change GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) (raw dgr I P hU)
    simpa only [hClen] using hC0
  have hrawA := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I 0 N hN) a (subsite_length_le I 0 N hN) (raw dgr I P hU)
    (closed_subsite_pure dgr I 0 N hN P hU hfirst) hA0 hAstart).symm.trans
      (raw_subsite dgr I 0 N hN P hU hfirst)
  have hrawC := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I r (Fin.last I.length) hr) (gramChronologicalEdgeAt I.length_pos a r.val)
    (subsite_length_le I r (Fin.last I.length) hr) (raw dgr I P hU)
    (closed_subsite_pure dgr I r (Fin.last I.length) hr P hU hsecond) hC0 hCstart).symm.trans
      (raw_subsite dgr I r (Fin.last I.length) hr P hU hsecond)
  have hAP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos a hAlen
    (subsite_length_le I 0 N hN) hNle W.val hA0 hAN
  have hCP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos
    (gramChronologicalEdgeAt I.length_pos a r.val) hClen
    (subsite_length_le I r (Fin.last I.length) hr) (Nat.sub_le I.length r.val) W.val hC0 hCN
  have hδA : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr fc V (subsite I 0 N hN) P hp hfirst)
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)
      (pairing dgr fc V (subsite I 0 N hN) P hp hfirst)
      (gramLocalGeneratedIntervalPairing U W I.length_pos a hNle hAN)
      (minimal dgr fc V (subsite I 0 N hN) P hp hfirst)
      (gramLocalGeneratedInterval_minimal U W I.length_pos a hNle hAN)
      hAlen ((heq_of_eq hrawA).symm.trans hAP)
    exact he.symm.trans hδfirst
  have hδC : gramDimensionDeficit (gramLocalGeneratedIntervalPattern U W I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
      (gramLocalGeneratedIntervalPattern U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (pairing dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
      (gramLocalGeneratedIntervalPairing U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (minimal dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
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
  have hz := gramLocalGeneratedInterval_overlap_zero_deficit U W I.length_pos a hNle
    hr0 hrN hNle (Nat.le_refl I.length) hAN hCN hfull hδA hδC
  rw [gramLocalGeneratedInterval_full_deficit U W (minimal dgr fc V I P hp hU)
    I.length_pos a hfull] at hz
  exact hz

 theorem leading_adjacent_cover (dgr : F→ℕ) (fc : F→ C) (V : Setoid C) (I : Site n) (r : Fin (I.length+1))
    (hr0 : 0 < r.val) (hr : r.val < I.length)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hfirst : Closed dgr (subsite I 0 r hr0) P)
    (hsecond : Closed dgr (subsite I r (Fin.last I.length) hr) P)
    (hδfirst : gramDimensionDeficit (pattern dgr fc V (subsite I 0 r hr0) P hp hfirst)=0)
    (hδsecond : gramDimensionDeficit
      (pattern dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)=0) :
    gramDimensionDeficit (pattern dgr fc V I P hp
      (closed_cover dgr I r r (Nat.le_refl r.val) hr0 hr P hfirst hsecond))=0 := by
  let hU := closed_cover dgr I r r (Nat.le_refl r.val) hr0 hr P hfirst hsecond
  let U := pattern dgr fc V I P hp hU
  let W := pairing dgr fc V I P hp hU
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
  have hA0 := closed_subsite_pure dgr I 0 r hr0 P hU hfirst
  rw [hAstart] at hA0
  have hAN : GramLocalIntervalMateClosed I.length_pos a hNle W.val := by
    change GramLocalIntervalMateClosed I.length_pos a hNle (raw dgr I P hU)
    simpa only [hAlen] using hA0
  have hC0 := closed_subsite_pure dgr I r (Fin.last I.length) hr P hU hsecond
  rw [hCstart] at hC0
  have hCN : GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) W.val := by
    change GramLocalIntervalMateClosed I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) (raw dgr I P hU)
    simpa only [hClen] using hC0
  have hrawA := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I 0 r hr0) a (subsite_length_le I 0 r hr0) (raw dgr I P hU)
    (closed_subsite_pure dgr I 0 r hr0 P hU hfirst) hA0 hAstart).symm.trans
      (raw_subsite dgr I 0 r hr0 P hU hfirst)
  have hrawC := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I r (Fin.last I.length) hr) (gramChronologicalEdgeAt I.length_pos a r.val)
    (subsite_length_le I r (Fin.last I.length) hr) (raw dgr I P hU)
    (closed_subsite_pure dgr I r (Fin.last I.length) hr P hU hsecond) hC0 hCstart).symm.trans
      (raw_subsite dgr I r (Fin.last I.length) hr P hU hsecond)
  have hAP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos a hAlen
    (subsite_length_le I 0 r hr0) hNle W.val hA0 hAN
  have hCP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos
    (gramChronologicalEdgeAt I.length_pos a r.val) hClen
    (subsite_length_le I r (Fin.last I.length) hr) (Nat.sub_le I.length r.val) W.val hC0 hCN
  have hδA : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr fc V (subsite I 0 r hr0) P hp hfirst)
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)
      (pairing dgr fc V (subsite I 0 r hr0) P hp hfirst)
      (gramLocalGeneratedIntervalPairing U W I.length_pos a hNle hAN)
      (minimal dgr fc V (subsite I 0 r hr0) P hp hfirst)
      (gramLocalGeneratedInterval_minimal U W I.length_pos a hNle hAN)
      hAlen ((heq_of_eq hrawA).symm.trans hAP)
    exact he.symm.trans hδfirst
  have hδC : gramDimensionDeficit (gramLocalGeneratedIntervalPattern U W I.length_pos
      (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
      (gramLocalGeneratedIntervalPattern U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (pairing dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
      (gramLocalGeneratedIntervalPairing U W I.length_pos
        (gramChronologicalEdgeAt I.length_pos a r.val) (Nat.sub_le I.length r.val) hCN)
      (minimal dgr fc V (subsite I r (Fin.last I.length) hr) P hp hsecond)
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
  rw [gramLocalGeneratedInterval_full_deficit U W (minimal dgr fc V I P hp hU)
    I.length_pos a hfull] at hz
  exact hz

 theorem LeadingAt.span (dgr : F→ℕ) (fc : F→ C) (V : Setoid C) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (I J : Site n)
    (hc : I.1=J.1) (hs : I.start ≤ J.start) (ht : I.stop ≤ J.stop)
    (hoverlap : J.start ≤ I.stop) (hI : LeadingAt dgr fc V P hp I)
    (hJ : LeadingAt dgr fc V P hp J) : LeadingAt dgr fc V P hp (VerticalRootPairGramWick.FreeLinearInterval.span I J hc hs) := by
  by_cases heq : I.start=J.start
  · have hu : VerticalRootPairGramWick.FreeLinearInterval.span I J hc hs=J := site_ext _ _ hc heq rfl
    rw [hu]
    exact hJ
  · let U := VerticalRootPairGramWick.FreeLinearInterval.span I J hc hs
    let r := spanSecondStart I J hc hs
    let N := spanFirstEnd I J hc hs ht
    have hr0 : 0 < r.val := by change 0 < J.start-I.start;omega
    have hN : 0 < N.val := I.length_pos
    have hr : r.val < U.length := spanSecondStart_lt I J hc hs
    have hrN : r.val ≤ N.val := by
      change J.start-I.start ≤ I.length
      have hlen := start_add_length I
      omega
    have hfirst : LeadingAt dgr fc V P hp (subsite U 0 N hN) := by
      rw [span_subsite_first]
      exact hI
    have hsecond : LeadingAt dgr fc V P hp (subsite U r (Fin.last U.length) hr) := by
      rw [span_subsite_second]
      exact hJ
    by_cases he : r.val=N.val
    · have her : r=N := Fin.ext he
      have hfirstR : LeadingAt dgr fc V P hp (subsite U 0 r hr0) := by
        simpa only [her] using hfirst
      obtain ⟨hA,hδA⟩ := hfirstR
      obtain ⟨hC,hδC⟩ := hsecond
      refine ⟨closed_cover dgr U r r (Nat.le_refl _) hr0 hr P hA hC,?_⟩
      exact leading_adjacent_cover dgr fc V U r hr0 hr P hp hA hC hδA hδC
    · have hrN' : r.val < N.val := by omega
      obtain ⟨hA,hδA⟩ := hfirst
      obtain ⟨hC,hδC⟩ := hsecond
      refine ⟨closed_cover dgr U r N hrN hN hr P hA hC,?_⟩
      exact leading_cover dgr fc V U r N hr0 hrN' hN hr P hp hA hC hδA hδC

section Actual
variable (dgr : F→ℕ) (fc : F→ C) (V : Setoid C)
  (P : RawPairing dgr n) (hp : GramProper dgr fc V P)

 def MaximalLeading (I : Site n) : Prop := LeadingAt dgr fc V P hp I ∧
  ∀ J : Site n,LeadingAt dgr fc V P hp J → Inside I J → J=I

 theorem exists_maximal_leading (I : Site n) (hI : LeadingAt dgr fc V P hp I) :
    ∃ J : Site n,MaximalLeading dgr fc V P hp J ∧ Inside I J := by
  let A : Finset (Site n) := Finset.univ.filter (fun J => LeadingAt dgr fc V P hp J ∧ Inside I J)
  have hA : A.Nonempty := ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI,inside_refl I⟩⟩
  obtain ⟨J,hJ,hmax⟩ := A.exists_max_image LinearSite.length hA
  obtain ⟨hJL,hIJ⟩ := (Finset.mem_filter.mp hJ).2
  refine ⟨J,⟨hJL,?_⟩,hIJ⟩
  intro K hK hJK
  have hKmem : K ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK,hIJ.trans hJK⟩
  have hlen : J.length=K.length := Nat.le_antisymm hJK.length_le (hmax K hKmem)
  exact (hJK.eq_of_length_eq hlen).symm

 theorem maximal_leading_ordered_separated (I J : Site n)
    (hI : MaximalLeading dgr fc V P hp I) (hJ : MaximalLeading dgr fc V P hp J)
    (hc : I.1=J.1) (hs : I.start ≤ J.start) (hne : I ≠ J) : I.stop < J.start := by
  by_contra hgap
  have hoverlap : J.start ≤ I.stop := by omega
  have ht : I.stop ≤ J.stop := by
    by_contra h
    have hJI : Inside J I := ⟨hc.symm,hs,by omega⟩
    exact hne (hJ.2 I hI.1 hJI)
  have hU := LeadingAt.span dgr fc V P hp I J hc hs ht hoverlap hI.1 hJ.1
  have hIU : Inside I (span I J hc hs) := ⟨rfl,le_refl _,ht⟩
  have hJU : Inside J (span I J hc hs) := ⟨hc.symm,hs,le_refl _⟩
  have hi := hI.2 _ hU hIU
  have hj := hJ.2 _ hU hJU
  exact hne (hi.symm.trans hj)

 theorem maximal_leading_separated (I J : Site n)
    (hI : MaximalLeading dgr fc V P hp I) (hJ : MaximalLeading dgr fc V P hp J)
    (hc : I.1=J.1) (hne : I ≠ J) : I.stop < J.start ∨ J.stop < I.start := by
  by_cases hs : I.start ≤ J.start
  · exact Or.inl (maximal_leading_ordered_separated dgr fc V P hp I J hI hJ hc hs hne)
  · exact Or.inr (maximal_leading_ordered_separated dgr fc V P hp J I hJ hI hc.symm (by omega) hne.symm)

 theorem exists_unique_maximal_owner (I : Site n) (hI : LeadingAt dgr fc V P hp I) :
    ∃! J : Site n,MaximalLeading dgr fc V P hp J ∧ Inside I J := by
  obtain ⟨J,hJ,hIJ⟩ := exists_maximal_leading dgr fc V P hp I hI
  refine ⟨J,⟨hJ,hIJ⟩,?_⟩
  intro K hK
  by_contra hne
  have hc : J.1=K.1 := hIJ.1.symm.trans hK.2.1
  have hs := maximal_leading_separated dgr fc V P hp J K hJ hK.1 hc (fun h => hne h.symm)
  have hp := I.2.property
  change I.start < I.stop at hp
  rcases hs with hs|hs <;> have hinside := hK.2 <;> have hinside' := hIJ <;> dsimp [Inside] at hinside hinside' <;> omega

noncomputable def maximalLeadingIntervals : Finset (Site n) :=
  Finset.univ.filter (MaximalLeading dgr fc V P hp)

 theorem mem_maximalLeadingIntervals (I : Site n) :
    I ∈ maximalLeadingIntervals dgr fc V P hp ↔ MaximalLeading dgr fc V P hp I := by
  simp only [maximalLeadingIntervals,Finset.mem_filter,Finset.mem_univ,true_and]
end Actual

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_leading_interval_hereditary` -/

section

/-! A positive original mate-closed subinterval of a genuine stationary
leading interval is leading. The proof uses the true pure restriction,
not a supplied deficit/kernel statement for the subinterval. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.LeadingInterval
open InitialWrapHermite CompressedLiftGram OriginalEstimatesProof
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n : ℕ}

theorem leading_subsite_of_closed (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (a z : Fin (I.length+1)) (haz : a.val< z.val)
    (P : RawPairing r n) (hp : GramProper r fc U P)
    (hI : Leading r fc U I P hp) (hJ : Closed r (subsite I a z haz) P) :
    Leading r fc U (subsite I a z haz) P hp := by
  obtain ⟨hclosed,hδ⟩:=hI
  let p:=pattern r fc U I P hp hclosed
  let W:=pairing r fc U I P hp hclosed
  let J:=subsite I a z haz
  let hc:=closed_subsite_pure r I a z haz P hclosed hJ
  let L:=gramLeadingClosedIntervalPairing p W I.length_pos hδ
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) hc
  have hd:=gramLeadingClosedInterval_minimal_zero_deficit p W I.length_pos hδ
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) J.length_pos hc
  have hraw : L.val=(pairing r fc U J P hp hJ).val :=
    raw_subsite r I a z haz P hclosed hJ
  have hm : gramMinimalPattern L=pattern r fc U J P hp hJ :=
    (gramMinimalPattern_eq_of_pairing_eq L (pairing r fc U J P hp hJ) hraw).trans
      (minimal r fc U J P hp hJ)
  exact ⟨hJ,hm ▸ hd⟩

theorem leading_of_closed_subinterval (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I J : Site n) (P : RawPairing r n) (hp : GramProper r fc U P)
    (hstart : I.start≤ J.start) (hstop : J.stop≤ I.stop)
    (hI : Leading r fc U I P hp) (hJ : Closed r J P) : Leading r fc U J P hp := by
  have hlen:=start_add_length I
  have hJpos:=J.2.property
  change J.start< J.stop at hJpos
  let a : Fin (I.length+1):=⟨J.start-I.start,by omega⟩
  let z : Fin (I.length+1):=⟨J.stop-I.start,by omega⟩
  have haz : a.val< z.val := by dsimp [a,z];omega
  have he : subsite I a z haz=J := by
    apply site_ext _ _ (Subsingleton.elim _ _)
    · change I.start+(J.start-I.start)=J.start
      omega
    · change I.start+(J.stop-I.start)=J.stop
      omega
  have hc : Closed r (subsite I a z haz) P := he.symm ▸ hJ
  exact he ▸ leading_subsite_of_closed r fc U I a z haz P hp hI hc

end EllipsoidFitting.Graph.StationaryGramSource.LeadingInterval

end
