import graph.offdiag.gram.two.trace
import graph.multi.walk.gap_no_leading
import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.offdiag.gram.two.trace_terminal_proper_numeric
import graph.offdiag.gram.two.trace_one_held_singleton_sites

/-!
# Trace other copy singleton transport

This module collects the following parts, each in its own section:

- `trace_protected_cyclic_intervals`: INERT75, UNCOMPILED. Literal cyclic interval geometry at the actual edge of a cross-copy H1 slot. This is the finite chronology portion of the true cyclic-NoLeading/protected-path adapter. No H2 exclu
- `trace_other_copy_leading_transport`
- `trace_other_copy_singleton_transport`: INERT76. Actual singleton-only OTHER-copy cyclic NoLeading transport. Both internal and terminal slot/mate maps are computed from the genuine original surgery; the public application has no chart/orac
-/

/-! ## `trace_protected_cyclic_intervals` -/

section

/-! INERT75, UNCOMPILED. Literal cyclic interval geometry at the actual
edge of a cross-copy H1 slot. This is the finite chronology portion of
the true cyclic-NoLeading/protected-path adapter. No H2 exclusion. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval
variable {n ell k d m : ℕ}

structure CyclicSite (k : ℕ) where
  start : Fin k
  length : ℕ
  positive : 0 < length
  bound : length ≤ k

namespace CyclicSite

theorem eq_of_start_length {J K : CyclicSite k} (hs : J.start=K.start) (hl : J.length=K.length) : J=K := by
  cases J
  cases K
  cases hs
  cases hl
  rfl

noncomputable def edges (J : CyclicSite k) (hk : 0 < k) : Finset (Fin k) :=
  gramLocalCyclicEdges hk J.start J.bound

def Closed (J : CyclicSite k) (hk : 0 < k) (P : Raw k ell) : Prop :=
  IntervalClosed hk J.start J.bound P

noncomputable def Leading (J : CyclicSite k) (hk : 0 < k) (P : Raw k ell) : Prop :=
  ∃h : J.Closed hk P,
    StationaryGramSource.IntrinsicLeading.rawDeficit (localRaw hk J.start J.bound P h)=0

end CyclicSite

noncomputable def CyclicNoLeading (hk : 0 < k) (P : Raw k ell) : Prop :=
  ∀J : CyclicSite k,¬J.Leading hk P

/-- Every genuine mate-closed interval avoids the edge of an actual
crossing slot. This uses the original mate, not an endpoint exception. -/
theorem crossing_closed_avoids (hk : 0 < k) (P : Raw k ell)
    (z : GramWickSlot k) (hz : Crossing P (.inl z))
    (J : CyclicSite k) (hJ : J.Closed hk P) : z.1.1∉J.edges hk := by
  intro he
  have hi : intervalHit hk J.start J.bound (.inl z : Slots k ell) := he
  have hm:=hJ (.inl z) hi
  exact hz (intervalHit_copy hk J.start J.bound (P.val (.inl z)) hm)

/-- The selected path starts immediately AFTER the original protected
edge. Its last row occurrence returns to that edge's source. -/
def cutChron (e : Fin (n+1)) (t : ℕ) : Fin (n+1) :=
  gramChronologicalEdgeAt (Nat.zero_lt_succ n) (nextIndex e) t

@[simp] theorem cutChron_end (e : Fin (n+1)) : cutChron e n=e := by
  have he : nextIndex e=gramChronologicalEdgeAt (Nat.zero_lt_succ n) e 1 := by
    simpa only [gramChronologicalEdgeAt_zero] using
      (gramChronologicalEdgeAt_next (Nat.zero_lt_succ n) e 0)
  unfold cutChron
  rw [he,gramChronologicalEdgeAt_add,show 1+n=n+1 by omega,gramChronologicalEdgeAt_period]

noncomputable def cutOffset (e a : Fin (n+1)) : Fin (n+1) :=
  (gramChronologicalIndexEquiv (Nat.zero_lt_succ n) (nextIndex e)).symm a

@[simp] theorem cutChron_offset (e a : Fin (n+1)) : cutChron e (cutOffset e a).val=a :=
  (gramChronologicalIndexEquiv (Nat.zero_lt_succ n) (nextIndex e)).apply_symm_apply a

/-- Avoiding the protected edge is precisely what prevents a positive
cyclic interval from wrapping across the selected path boundary. -/
theorem avoid_cut_bound (e : Fin (n+1)) (J : CyclicSite (n+1))
    (hJ : e∉J.edges (Nat.zero_lt_succ n)) : (cutOffset e J.start).val+J.length ≤ n := by
  let δ:=cutOffset e J.start
  have hδ : δ.val ≤ n := by have h:=δ.isLt;omega
  by_contra hbound
  have ht : n-δ.val < J.length := by omega
  have ha : cutChron e δ.val=J.start := cutChron_offset e J.start
  have hedge : gramLocalCyclicEdge (Nat.zero_lt_succ n) J.start J.bound ⟨n-δ.val,ht⟩=e := by
    calc
      _=gramChronologicalEdgeAt (Nat.zero_lt_succ n) J.start (n-δ.val) := rfl
      _=gramChronologicalEdgeAt (Nat.zero_lt_succ n) (cutChron e δ.val) (n-δ.val) :=
        congrArg (fun a=>gramChronologicalEdgeAt (Nat.zero_lt_succ n) a (n-δ.val)) ha.symm
      _=cutChron e (δ.val+(n-δ.val)) := gramChronologicalEdgeAt_add _ _ _ _
      _=e := by rw [Nat.add_sub_of_le hδ];exact cutChron_end e
  exact hJ (Finset.mem_image.mpr ⟨⟨n-δ.val,ht⟩,Finset.mem_univ _,hedge⟩)

noncomputable def cyclicPathSite (e : Fin (n+1)) (J : CyclicSite (n+1))
    (hJ : e∉J.edges (Nat.zero_lt_succ n)) : Site n := by
  let δ:=cutOffset e J.start
  have hb : δ.val+J.length ≤ n := avoid_cut_bound e J hJ
  exact ⟨(),⟨(δ,⟨δ.val+J.length,Nat.lt_succ_of_le hb⟩),
    by change δ.val<δ.val+J.length;have h:=J.positive;omega⟩⟩

theorem cyclicPathSite_start (e : Fin (n+1)) (J : CyclicSite (n+1))
    (hJ : e∉J.edges (Nat.zero_lt_succ n)) : (cyclicPathSite e J hJ).start=(cutOffset e J.start).val := rfl

theorem cyclicPathSite_length (e : Fin (n+1)) (J : CyclicSite (n+1))
    (hJ : e∉J.edges (Nat.zero_lt_succ n)) : (cyclicPathSite e J hJ).length=J.length := by
  change (cutOffset e J.start).val+J.length-(cutOffset e J.start).val=J.length
  omega

noncomputable def pathCyclicSite (e : Fin (n+1)) (I : Site n) : CyclicSite (n+1) where
  start:=cutChron e I.start
  length:=I.length
  positive:=I.length_pos
  bound:=I.length_le.trans (Nat.le_succ n)

/-- Every path interval really avoids the protected original edge. -/
theorem pathCyclicSite_avoids (e : Fin (n+1)) (I : Site n) :
    e∉(pathCyclicSite e I).edges (Nat.zero_lt_succ n) := by
  intro he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
  have hs:=start_add_length I
  have hstop:=I.2.val.2.isLt
  have hjlt:=j.isLt
  change j.val < I.length at hjlt
  have hb : I.start+j.val < n+1 := by change I.stop < n+1 at hstop;omega
  have hstrict : I.start+j.val < n := by change I.stop < n+1 at hstop;omega
  have hh : cutChron e (I.start+j.val)=cutChron e n := by
    calc
      _=gramChronologicalEdgeAt (Nat.zero_lt_succ n) (cutChron e I.start) j.val :=
        (gramChronologicalEdgeAt_add _ _ _ _).symm
      _=e := hj
      _=cutChron e n := (cutChron_end e).symm
  have hv:=congrArg Fin.val (gramChronologicalEdgeAt_injective (Nat.zero_lt_succ n) (nextIndex e)
    (show gramChronologicalEdgeAt (Nat.zero_lt_succ n) (nextIndex e)
        (⟨I.start+j.val,hb⟩ : Fin (n+1)).val=
      gramChronologicalEdgeAt (Nat.zero_lt_succ n) (nextIndex e) (Fin.last n).val from hh))
  change I.start+j.val=n at hv
  omega

/-- Exact actual interval slot map; this will compose with Marked's
computed protected-edge selected-path slotChart, never a supplied H. -/
theorem pathCyclicSite_slot (e : Fin (n+1)) (I : Site n) (z : GramWickSlot I.length) :
    localSlot (ell:=ell) (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound z=
      .inl (gramLocalCyclicSlot (Nat.zero_lt_succ n) (nextIndex e) (Nat.le_succ n)
        ⟨(StationaryGramSource.LeadingInterval.edge I z.1.1,z.1.2),z.2⟩) := by
  apply congrArg Sum.inl
  apply Sigma.ext
  · apply Prod.ext
    · apply Fin.ext
      change ((cutChron e I.start).val+z.1.1.val)%(n+1)=
        ((nextIndex e).val+(I.start+z.1.1.val))%(n+1)
      unfold cutChron
      simp only [gramChronologicalEdgeAt,Fin.val_mk,Nat.mod_add_mod]
      congr 1
      omega
    · rfl
  · exact heq_of_eq (Subsingleton.elim _ _)


private theorem pathSite_ext (I J : Site n) (hs : I.start=J.start) (hl : I.length=J.length) : I=J := by
  rcases I with ⟨i,⟨⟨a,b⟩,hab⟩⟩
  rcases J with ⟨j,⟨⟨c,d⟩,hcd⟩⟩
  cases i
  cases j
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      exact hs
    · apply Fin.ext
      change b.val=d.val
      change b.val-a.val=d.val-c.val at hl
      change a.val=c.val at hs
      change a.val < b.val at hab
      change c.val < d.val at hcd
      omega

theorem cyclicPathSite_pathCyclicSite (e : Fin (n+1)) (I : Site n) :
    cyclicPathSite e (pathCyclicSite e I) (pathCyclicSite_avoids e I)=I := by
  apply pathSite_ext
  · rw [cyclicPathSite_start]
    have hs : I.start < n+1 := by
      have h:=I.2.val.1.isLt
      exact h
    have he:=(gramChronologicalIndexEquiv (Nat.zero_lt_succ n) (nextIndex e)).symm_apply_apply
      (⟨I.start,hs⟩ : Fin (n+1))
    exact congrArg Fin.val he
  · exact cyclicPathSite_length e (pathCyclicSite e I) (pathCyclicSite_avoids e I)

theorem pathCyclicSite_cyclicPathSite (e : Fin (n+1)) (J : CyclicSite (n+1))
    (hJ : e∉J.edges (Nat.zero_lt_succ n)) : pathCyclicSite e (cyclicPathSite e J hJ)=J := by
  apply CyclicSite.eq_of_start_length
  · change cutChron e (cyclicPathSite e J hJ).start=J.start
    rw [cyclicPathSite_start,cutChron_offset]
  · exact cyclicPathSite_length e J hJ

/-- Every positive cyclic interval avoiding the ACTUAL crossing edge is
one and only one literal positive linear selected-path interval. -/
noncomputable def pathCyclicSiteEquiv (e : Fin (n+1)) :
    Site n≃{J : CyclicSite (n+1) // e∉J.edges (Nat.zero_lt_succ n)} where
  toFun I:=⟨pathCyclicSite e I,pathCyclicSite_avoids e I⟩
  invFun J:=cyclicPathSite e J.val J.property
  left_inv:=cyclicPathSite_pathCyclicSite e
  right_inv J:=by apply Subtype.ext;exact pathCyclicSite_cyclicPathSite e J.val J.property


/-- The two actual source charts meet at the SAME original H1 slot.
Only Marked's computed protected-edge chart is used, not a supplied map. -/
theorem pathCyclicSite_chart_slot (e : Fin (n+1)) (I : Site n) (z : GramWickSlot I.length) :
    localSlot (ell:=ell) (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound z=
      ProtectedPath.slotChart (ell:=ell) e
        (StationaryGramSource.LeadingInterval.slot (ProtectedPath.retainedDegree ell) I z) := by
  rcases z with ⟨⟨i,u⟩,v⟩
  have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
  subst v
  rw [pathCyclicSite_slot]
  change .inl (gramLocalCyclicSlot (Nat.zero_lt_succ n) (nextIndex e) (Nat.le_succ n)
    ⟨(StationaryGramSource.LeadingInterval.edge I i,u),0⟩)=
      ProtectedPath.slotChart (ell:=ell) e
        ⟨.inr (StationaryGramSource.LeadingInterval.edge I i,u),(0 : Fin 1)⟩
  rw [ProtectedPath.slotChart_gram,ProtectedPath.rotation_apply]
  rfl

/-- Actual cyclic interval closure iff actual selected path closure,
proved from original mates on every slot. -/
theorem pathCyclicSite_chart_closed_iff (e : Fin (n+1)) (I : Site n)
    (P : StationaryGramSource.RawPairing (ProtectedPath.retainedDegree ell) n) :
    (pathCyclicSite e I).Closed (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) ↔ 
      StationaryGramSource.LeadingInterval.Closed (ProtectedPath.retainedDegree ell) I P := by
  have hs (z : GramWickSlot I.length) := pathCyclicSite_chart_slot (ell:=ell) e I z
  constructor
  · intro h z
    have hz : intervalHit (ell:=ell) (Nat.zero_lt_succ n)
        (pathCyclicSite e I).start (pathCyclicSite e I).bound
        (localSlot (ell:=ell) (Nat.zero_lt_succ n)
          (pathCyclicSite e I).start (pathCyclicSite e I).bound z) :=
      (localSlot_range_iff (ell:=ell) _ _ _ _).mp ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := (localSlot_range_iff (ell:=ell) _ _ _ _).mpr (h _ hz)
    refine ⟨w,?_⟩
    apply (ProtectedPath.slotChart (ell:=ell) e).injective
    exact (hs w).symm.trans (hw.trans
      ((congrArg (fun x : Slots (n+1) ell => (ProtectedPath.rawEquiv e P).val x)
        (hs z)).trans (ProtectedPath.rawEquiv_mate e P _)))
  · intro h z hz
    obtain ⟨w,rfl⟩ := (localSlot_range_iff (ell:=ell) _ _ _ z).mpr hz
    obtain ⟨v,hv⟩ := h w
    have hm : (ProtectedPath.rawEquiv e P).val
        (localSlot (ell:=ell) (Nat.zero_lt_succ n)
          (pathCyclicSite e I).start (pathCyclicSite e I).bound w)=
      localSlot (ell:=ell) (Nat.zero_lt_succ n)
        (pathCyclicSite e I).start (pathCyclicSite e I).bound v :=
      (congrArg (fun x : Slots (n+1) ell => (ProtectedPath.rawEquiv e P).val x) (hs w)).trans
        ((ProtectedPath.rawEquiv_mate e P _).trans
          ((congrArg (ProtectedPath.slotChart (ell:=ell) e) hv.symm).trans (hs v).symm))
    rw [hm]
    exact (localSlot_range_iff (ell:=ell) _ _ _ _).mp ⟨v,rfl⟩

/-- The complete induced ORIGINAL local mate is the same in both charts;
there is no cardinal-only or deficit-invariance premise. -/
theorem pathCyclicSite_chart_raw (e : Fin (n+1)) (I : Site n)
    (P : StationaryGramSource.RawPairing (ProtectedPath.retainedDegree ell) n)
    (hC : (pathCyclicSite e I).Closed (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P))
    (hI : StationaryGramSource.LeadingInterval.Closed (ProtectedPath.retainedDegree ell) I P) :
    localRaw (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound
      (ProtectedPath.rawEquiv e P) hC=
      StationaryGramSource.LeadingInterval.raw (ProtectedPath.retainedDegree ell) I P hI := by
  apply Wick.Pairing.ext
  intro z
  apply localSlot_injective (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound
  calc
    _=(ProtectedPath.rawEquiv e P).val
        (localSlot (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound z) :=
      localRaw_original _ _ _ _ _ z
    _=ProtectedPath.slotChart (ell:=ell) e
        (P.val (StationaryGramSource.LeadingInterval.slot (ProtectedPath.retainedDegree ell) I z)) := by
      exact (congrArg (fun x : Slots (n+1) ell => (ProtectedPath.rawEquiv e P).val x)
        (pathCyclicSite_chart_slot (ell:=ell) e I z)).trans
          (ProtectedPath.rawEquiv_mate e P _)
    _=ProtectedPath.slotChart (ell:=ell) e
        (StationaryGramSource.LeadingInterval.slot (ProtectedPath.retainedDegree ell) I
          ((StationaryGramSource.LeadingInterval.raw (ProtectedPath.retainedDegree ell) I P hI).val z)) :=
      congrArg (ProtectedPath.slotChart (ell:=ell) e)
        (StationaryGramSource.LeadingInterval.raw_original (ProtectedPath.retainedDegree ell) I P hI z).symm
    _=_ := (pathCyclicSite_chart_slot (ell:=ell) e I _).symm

theorem pathCyclicSite_chart_leading_iff (e : Fin (n+1)) (I : Site n)
    (P : StationaryGramSource.RawPairing (ProtectedPath.retainedDegree ell) n) :
    (pathCyclicSite e I).Leading (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) ↔ 
      StationaryGramSource.IntrinsicLeading.Leading (ProtectedPath.retainedDegree ell) I P := by
  have hc:=pathCyclicSite_chart_closed_iff e I P
  constructor
  · rintro ⟨h,hδ⟩
    refine ⟨hc.mp h,?_⟩
    change StationaryGramSource.IntrinsicLeading.rawDeficit
      (StationaryGramSource.LeadingInterval.raw (ProtectedPath.retainedDegree ell) I P (hc.mp h))=0
    rw [←pathCyclicSite_chart_raw e I P h (hc.mp h)]
    exact hδ
  · rintro ⟨h,hδ⟩
    refine ⟨hc.mpr h,?_⟩
    change StationaryGramSource.IntrinsicLeading.rawDeficit
      (localRaw (Nat.zero_lt_succ n) (pathCyclicSite e I).start (pathCyclicSite e I).bound
        (ProtectedPath.rawEquiv e P) (hc.mpr h))=0
    rw [pathCyclicSite_chart_raw e I P (hc.mpr h) h]
    exact hδ

/-- ALL positive original cyclic intervals are covered. An actual original
crossing mate excludes the protected edge, so the full cyclic predicate
is exactly the existing intrinsic selected-path predicate. No state field
or NoLeading preservation oracle has been added. -/
theorem cyclicNoLeading_iff_protectedPath (e : Fin (n+1))
    (P : StationaryGramSource.RawPairing (ProtectedPath.retainedDegree ell) n) (u : Fin 4)
    (hz : Crossing (ProtectedPath.rawEquiv e P) (.inl ⟨(e,u),0⟩)) :
    CyclicNoLeading (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) ↔ 
      StationaryGramSource.IntrinsicLeading.NoLeading (ProtectedPath.retainedDegree ell) P := by
  constructor
  · intro h I hI
    exact h (pathCyclicSite e I) ((pathCyclicSite_chart_leading_iff e I P).mpr hI)
  · intro h J hJ
    have havoid : e∉J.edges (Nat.zero_lt_succ n) :=
      crossing_closed_avoids (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) ⟨(e,u),0⟩ hz J hJ.1
    let I:=cyclicPathSite e J havoid
    have he : pathCyclicSite e I=J := pathCyclicSite_cyclicPathSite e J havoid
    have hlead : (pathCyclicSite e I).Leading (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) :=
      he.symm ▸ hJ
    exact h I ((pathCyclicSite_chart_leading_iff e I P).mp hlead)


/-- The exact EXISTING proper native parser domain, with GramProper
DERIVED from the same actual numerical word by the proved chart. -/
theorem cyclicNoLeading_iff_actualProper (e : Fin (n+1))
    (P : StationaryGramSource.RawPairing (ProtectedPath.retainedDegree ell) n)
    (L : NumericLabels (ProtectedPath.rawEquiv e P) d m) (u : Fin 4)
    (hz : Crossing (ProtectedPath.rawEquiv e P) (.inl ⟨(e,u),0⟩)) :
    CyclicNoLeading (Nat.zero_lt_succ n) (ProtectedPath.rawEquiv e P) ↔ 
      StationaryGramSource.LeadingInterval.NoLeading (ProtectedPath.retainedDegree ell)
        (ProtectedPath.retainedFactorCircle ell) ⊥ P (ProtectedPath.native_gramProper_of_numeric e P L) :=
  (cyclicNoLeading_iff_protectedPath e P u hz).trans
    (StationaryGramSource.IntrinsicLeading.noLeading_iff (ProtectedPath.retainedDegree ell)
      (ProtectedPath.retainedFactorCircle ell) ⊥ P (ProtectedPath.native_gramProper_of_numeric e P L))

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_other_copy_leading_transport` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
variable {k ell a b n total d m : ℕ}

noncomputable def rawSwap (P : Raw k ell) : Raw ell k := by
  let E : Slots ell k≃Slots k ell:=Equiv.sumComm _ _
  refine ⟨E.trans (P.val.trans E.symm),?_,?_⟩
  · intro z
    change E.symm (P.val (E (E.symm (P.val (E z)))))=z
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro z hz
    have hh:=congrArg (Sum.swap : Factors ell k → Factors k ell) hz
    have hs (w : Slots k ell) : Sum.swap (color (E.symm w))=color w := by cases w <;> rfl
    change Sum.swap (color (E.symm (P.val (E z))))=Sum.swap (color z) at hh
    have hEz : Sum.swap (color z)=color (E z) := by cases z <;> rfl
    rw [hs,hEz] at hh
    exact P.property.2 (E z) hh

@[simp] theorem rawSwap_apply (P : Raw k ell) (z : Slots ell k) :
    (rawSwap P).val z=Sum.swap (P.val (Sum.swap z)) := rfl

@[simp] theorem rawSwap_mate (P : Raw k ell) (z : Slots k ell) :
    (rawSwap P).val (Sum.swap z)=Sum.swap (P.val z) := by simp only [rawSwap_apply,Sum.swap_swap]

@[simp] theorem rawSwap_swap (P : Raw k ell) : rawSwap (rawSwap P)=P := by
  apply Wick.Pairing.ext
  intro z
  simp only [rawSwap_apply,Sum.swap_swap]

noncomputable def rawSwapEquiv : Raw k ell≃Raw ell k where
  toFun:=rawSwap
  invFun:=rawSwap
  left_inv:=rawSwap_swap
  right_inv:=rawSwap_swap

theorem numericCoordinate_swap (L : PairLabels k ell d m) (z : Slots ell k) :
    numericCoordinate L.2 L.1 z=numericCoordinate L.1 L.2 (Sum.swap z) := by cases z <;> rfl

private theorem numericSwap_iff (P : Raw k ell) (L : PairLabels k ell d m) :
    Wick.PreservesPartition (numericCoordinate L.1 L.2) P  ↔ 
      Wick.PreservesPartition (numericCoordinate L.2 L.1) (rawSwap P) := by
  constructor
  · intro h z
    rw [numericCoordinate_swap,numericCoordinate_swap,rawSwap_apply,Sum.swap_swap]
    exact h (Sum.swap z)
  · intro h z
    have hh:=h (Sum.swap z)
    rw [numericCoordinate_swap,numericCoordinate_swap,rawSwap_mate,Sum.swap_swap] at hh
    simpa only [Sum.swap_swap] using hh

noncomputable def numericSwapEquiv (P : Raw k ell) :
    NumericLabels P d m≃NumericLabels (rawSwap P) d m :=
  (Equiv.prodComm (GramWickLabeling k d m) (GramWickLabeling ell d m)).subtypeEquiv
    (fun L=>numericSwap_iff P L)

noncomputable def actualNumericWordSwapEquiv :
    ProtectedPath.ActualNumericWord k ell d m≃ProtectedPath.ActualNumericWord ell k d m :=
  Equiv.sigmaCongr rawSwapEquiv (fun P=>numericSwapEquiv P)

theorem rawSwap_leftCrossingCount (P : Raw k ell) :
    leftCrossingCount (rawSwap P)=leftCrossingCount P := by
  rw [leftCrossingCount_eq_right P]
  have hcard : Nat.card (LeftCrossAnchor (rawSwap P))=Nat.card (RightCrossAnchor P) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro z
    rw [mem_leftCrossingSlots]
    cases h : P.val (.inr z) <;>
      simp only [rawSwap_apply,Sum.swap_inl,Sum.swap_inr,h,copy,Sum.elim_inl,Sum.elim_inr]; decide
  simpa only [LeftCrossAnchor,leftCrossingCount,Nat.card_eq_fintype_card,Fintype.card_coe] using hcard

namespace ProtectedPath
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)

/-- Computed old-slot map, conjugated by the TRUE original H1 chart. -/
noncomputable def nativeArrayActualOldSlots (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) : Slots (n+1) ell↪Slots (n+total+1) ell :=
  (slotChart (ell:=ell) (Fin.last n)).symm.toEmbedding.trans
    ((leadingArrayOldSlots (retainedDegree ell) g total n hg A).trans
      (slotChart (ell:=ell) (Fin.last (n+total))).toEmbedding)

theorem nativeArrayActualOldSlots_mate (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) (P : NativeRaw n ell) (z : Slots (n+1) ell) :
    (rawEquiv (Fin.last (n+total))
      (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P)).val
        (nativeArrayActualOldSlots g total n hg A z)=
      nativeArrayActualOldSlots g total n hg A ((rawEquiv (Fin.last n) P).val z) := by
  let E0:=slotChart (ell:=ell) (Fin.last n)
  let E1:=slotChart (ell:=ell) (Fin.last (n+total))
  let H:=leadingArrayOldSlots (retainedDegree ell) g total n hg A
  have hback : E0.symm ((rawEquiv (Fin.last n) P).val z)=P.val (E0.symm z) := by
    have h:=rawEquiv_mate (Fin.last n) P (E0.symm z)
    rw [E0.apply_symm_apply] at h
    exact (congrArg E0.symm h).trans (E0.symm_apply_apply _)
  change (rawEquiv (Fin.last (n+total))
    (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P)).val
      (E1 (H (E0.symm z)))=E1 (H (E0.symm ((rawEquiv (Fin.last n) P).val z)))
  exact (rawEquiv_mate (Fin.last (n+total))
    (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P) (H (E0.symm z))).trans
      ((congrArg E1 (leadingRawGapArrayInsert_old_mate _ _ _ _ _ _ _ (E0.symm z))).trans
        (congrArg (fun w=>E1 (H w)) hback.symm))

theorem nativeArrayActualOldSlots_copy1 (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) (z : GramWickSlot ell) :
    nativeArrayActualOldSlots g total n hg A (.inr z)=.inr z := by
  rcases z with ⟨f,v⟩
  let w : NativeSlots n ell:=⟨.inl (.inr f),v⟩
  have h0 : slotChart (ell:=ell) (Fin.last n) w=.inr ⟨f,v⟩:=slotChart_copy1 _ f v
  have hh:=leadingArrayOldSlots_source (retainedDegree ell) g total n hg A (.inr f) v
  change slotChart (ell:=ell) (Fin.last (n+total))
    (leadingArrayOldSlots (retainedDegree ell) g total n hg A
      ((slotChart (ell:=ell) (Fin.last n)).symm (.inr ⟨f,v⟩)))=_
  rw [←h0,Equiv.symm_apply_apply,hh,slotChart_copy1]

noncomputable def nativeArrayOtherOldSlots (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) : Slots ell (n+1)↪Slots ell (n+total+1) :=
  (Equiv.sumComm _ _).toEmbedding.trans
    ((nativeArrayActualOldSlots g total n hg A).trans (Equiv.sumComm _ _).toEmbedding)

theorem nativeArrayOtherOldSlots_inl (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) (z : GramWickSlot ell) :
    nativeArrayOtherOldSlots g total n hg A (.inl z)=.inl z := by
  change Sum.swap (nativeArrayActualOldSlots g total n hg A (.inr z))=.inl z
  rw [nativeArrayActualOldSlots_copy1]
  rfl

theorem nativeArrayOtherOldSlots_mate (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) (P : NativeRaw n ell) (z : Slots ell (n+1)) :
    (rawSwap (rawEquiv (Fin.last (n+total))
      (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P))).val
        (nativeArrayOtherOldSlots g total n hg A z)=
      nativeArrayOtherOldSlots g total n hg A ((rawSwap (rawEquiv (Fin.last n) P)).val z) := by
  change (rawSwap _).val (Sum.swap (nativeArrayActualOldSlots g total n hg A (Sum.swap z)))=
    Sum.swap (nativeArrayActualOldSlots g total n hg A (Sum.swap ((rawSwap _).val z)))
  rw [rawSwap_mate,nativeArrayActualOldSlots_mate,rawSwap_apply,Sum.swap_swap]

end ProtectedPath

theorem cyclic_closed_embedding_iff (P : Raw k a) (Q : Raw k b)
    (E : Slots k a↪Slots k b) (hE : ∀z : GramWickSlot k,E (.inl z)=.inl z)
    (hm : ∀z,Q.val (E z)=E (P.val z)) (hk : 0 < k) (J : CyclicSite k) :
    J.Closed hk Q ↔ J.Closed hk P := by
  have hs (z : GramWickSlot J.length) :
      E (localSlot (ell:=a) hk J.start J.bound z)=localSlot (ell:=b) hk J.start J.bound z := hE _
  constructor
  · intro h z hz
    obtain ⟨v,rfl⟩:=(localSlot_range_iff hk J.start J.bound z).mpr hz
    have hv : intervalHit hk J.start J.bound (localSlot (ell:=b) hk J.start J.bound v) :=
      (localSlot_range_iff _ _ _ _).mp ⟨v,rfl⟩
    obtain ⟨w,hw⟩:=(localSlot_range_iff _ _ _ _).mpr (h _ hv)
    have he : E (P.val (localSlot (ell:=a) hk J.start J.bound v))=
        E (localSlot (ell:=a) hk J.start J.bound w) :=
      (hm _).symm.trans ((congrArg Q.val (hs v)).trans (hw.symm.trans (hs w).symm))
    have he':=E.injective he
    rw [he']
    exact (localSlot_range_iff _ _ _ _).mp ⟨w,rfl⟩
  · intro h z hz
    obtain ⟨v,rfl⟩:=(localSlot_range_iff hk J.start J.bound z).mpr hz
    have hv : intervalHit hk J.start J.bound (localSlot (ell:=a) hk J.start J.bound v) :=
      (localSlot_range_iff _ _ _ _).mp ⟨v,rfl⟩
    obtain ⟨w,hw⟩:=(localSlot_range_iff _ _ _ _).mpr (h _ hv)
    have he : Q.val (localSlot (ell:=b) hk J.start J.bound v)=
        localSlot (ell:=b) hk J.start J.bound w :=
      (congrArg Q.val (hs v).symm).trans ((hm _).trans
        ((congrArg E hw.symm).trans (hs w)))
    rw [he]
    exact (localSlot_range_iff _ _ _ _).mp ⟨w,rfl⟩

theorem cyclic_local_raw_embedding (P : Raw k a) (Q : Raw k b)
    (E : Slots k a↪Slots k b) (hE : ∀z : GramWickSlot k,E (.inl z)=.inl z)
    (hm : ∀z,Q.val (E z)=E (P.val z)) (hk : 0 < k) (J : CyclicSite k)
    (hP : J.Closed hk P) (hQ : J.Closed hk Q) :
    localRaw hk J.start J.bound P hP=localRaw hk J.start J.bound Q hQ := by
  have hs (z : GramWickSlot J.length) :
      E (localSlot (ell:=a) hk J.start J.bound z)=localSlot (ell:=b) hk J.start J.bound z := hE _
  apply Wick.Pairing.ext
  intro z
  apply localSlot_injective (ell:=a) hk J.start J.bound
  apply E.injective
  calc
    _=E (P.val (localSlot (ell:=a) hk J.start J.bound z)) := congrArg E (localRaw_original _ _ _ _ _ _)
    _=Q.val (E (localSlot (ell:=a) hk J.start J.bound z)) := (hm _).symm
    _=Q.val (localSlot (ell:=b) hk J.start J.bound z) := congrArg Q.val (hs z)
    _=localSlot (ell:=b) hk J.start J.bound ((localRaw hk J.start J.bound Q hQ).val z) :=
      (localRaw_original _ _ _ _ _ _).symm
    _=E (localSlot (ell:=a) hk J.start J.bound ((localRaw hk J.start J.bound Q hQ).val z)) := (hs _).symm

namespace ProtectedPath
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)

/-- Literal OTHER-copy cyclic intervals have the SAME induced raw mate. -/
theorem nativeArray_other_cyclic_noLeading_iff (g total n : ℕ) (hg : g  ≤  n+1)
    (A : IndependentLeadingGapArray g total) (P : NativeRaw n ell) (hEll : 0 < ell) :
    CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last (n+total))
      (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P))) ↔ 
      CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last n) P)) := by
  let L:=rawSwap (rawEquiv (Fin.last n) P)
  let U:=rawSwap (rawEquiv (Fin.last (n+total))
    (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P))
  let E:=nativeArrayOtherOldSlots (ell:=ell) g total n hg A
  have hc (J : CyclicSite ell) :=cyclic_closed_embedding_iff L U E
    (nativeArrayOtherOldSlots_inl g total n hg A)
    (nativeArrayOtherOldSlots_mate g total n hg A P) hEll J
  have hlead (J : CyclicSite ell) : J.Leading hEll U ↔ J.Leading hEll L := by
    constructor
    · rintro ⟨h,hdelta⟩
      refine ⟨(hc J).mp h,?_⟩
      rw [cyclic_local_raw_embedding L U E
        (nativeArrayOtherOldSlots_inl g total n hg A)
        (nativeArrayOtherOldSlots_mate g total n hg A P) hEll J ((hc J).mp h) h]
      exact hdelta
    · rintro ⟨h,hdelta⟩
      refine ⟨(hc J).mpr h,?_⟩
      rw [←cyclic_local_raw_embedding L U E
        (nativeArrayOtherOldSlots_inl g total n hg A)
        (nativeArrayOtherOldSlots_mate g total n hg A P) hEll J h ((hc J).mpr h)]
      exact hdelta
  constructor
  · intro h J hJ
    exact h J ((hlead J).mpr hJ)
  · intro h J hJ
    exact h J ((hlead J).mp hJ)

/-- Complete native forest version; the lower other-copy length is literal. -/
theorem nativeForest_other_cyclic_noLeading_iff (N : ℕ) (Z : NativeH1Forest N ell)
    (hEll : 0 < ell) :
    CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last N)
      (nativeRawForestDecode (retainedDegree ell) (retainedFactorCircle ell) ⊥ Z).val)) ↔ 
      CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last Z.1.val) Z.2.2.val.val)) := by
  change CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last N)
    (rawLengthCast (retainedDegree ell) (nativeRawForestLengthEq N Z.1)
      (leadingRawGapArrayInsert (retainedDegree ell) (Z.1.val+1) (N-Z.1.val)
        Z.1.val le_rfl Z.2.1 Z.2.2.val.val)))) ↔ _
  have hcast {r s : ℕ} (h : r=s) (Q : NativeRaw r ell) :
      CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last s) (rawLengthCast (retainedDegree ell) h Q))) ↔ 
        CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last r) Q)) := by cases h;rfl
  rw [hcast]
  exact nativeArray_other_cyclic_noLeading_iff _ _ _ _ _ _ hEll

end ProtectedPath
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_other_copy_singleton_transport` -/

section

/-! INERT76. Actual singleton-only OTHER-copy cyclic NoLeading transport.
Both internal and terminal slot/mate maps are computed from the genuine
original surgery; the public application has no chart/oracle argument. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}
private theorem nativeSiteTerminalDegree (ell : ℕ) (u : Fin 2) :
    retainedDegree ell (terminalBoundary ell u)=1 := rfl
noncomputable def nativeSiteRawInsert (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell) : NativeRaw (n+1) ell :=
  if hi : i.val < n then StationaryGramSource.singletonRawInsert (retainedDegree ell) ⟨i.val,hi⟩ π P
  else StationaryGramSource.terminalRawInsert (retainedDegree ell) (terminalBoundary ell) (nativeSiteTerminalDegree ell) π P
noncomputable def nativeSiteSlotEquiv (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) :
    NativeSlots n ell⊕GramWickSlot 1≃NativeSlots (n+1) ell :=
  if hi : i.val < n then StationaryGramSource.singletonSlotEquiv (retainedDegree ell) ⟨i.val,hi⟩ π
  else StationaryGramSource.terminalSlotEquiv (retainedDegree ell) (terminalBoundary ell) (nativeSiteTerminalDegree ell) π

theorem nativeSiteRawInsert_old (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell) (z : NativeSlots n ell) :
    (nativeSiteRawInsert i π P).val (nativeSiteSlotEquiv i π (.inl z))=
      nativeSiteSlotEquiv i π (.inl (P.val z)) := by
  by_cases hi : i.val < n
  · simp only [nativeSiteRawInsert,nativeSiteSlotEquiv,dite_eq_left hi]
    exact StationaryGramSource.singletonRawInsert_old _ _ _ _ _
  · simp only [nativeSiteRawInsert,nativeSiteSlotEquiv,dite_eq_right hi]
    exact StationaryGramSource.terminalRawInsert_old _ _ _ _ _ _

private theorem siteSlot_copy1 (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot ell) :
    nativeSiteSlotEquiv i π (.inl (nativeRightSlot ell n z))=nativeRightSlot ell (n+1) z := by
  by_cases hi : i.val < n
  · simp only [nativeSiteSlotEquiv,dite_eq_left hi]
    exact StationaryGramSource.singletonSlotEquiv_source (retainedDegree ell)
      (⟨i.val,hi⟩ : Fin n) π (Sum.inr z.1 : RetainedFactor ell) z.2
  · simp only [nativeSiteSlotEquiv,dite_eq_right hi]
    apply terminalSlot_ext
    · rw [StationaryGramSource.terminalSlotEquiv_factor]
      change StationaryGramSource.terminalFactorEquiv (n:=n) (terminalBoundary ell) π
        (.inl (.inl (.inr z.1)))=.inl (.inr z.1)
      apply StationaryGramSource.terminalFactorEquiv_source_other
      rintro ⟨u,h⟩
      cases h
    · rfl

noncomputable def nativeSiteActualOldSlots (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) : Slots (n+1) ell↪Slots (n+2) ell :=
  (slotChart (ell:=ell) (Fin.last n)).symm.toEmbedding.trans
    ((Function.Embedding.inl.trans (nativeSiteSlotEquiv i π).toEmbedding).trans
      (slotChart (ell:=ell) (Fin.last (n+1))).toEmbedding)
theorem nativeSiteActualOldSlots_copy1 (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot ell) :
    nativeSiteActualOldSlots i π (.inr z)=.inr z := by
  rcases z with ⟨f,v⟩
  let w : NativeSlots n ell:=⟨.inl (.inr f),v⟩
  have h0 : slotChart (ell:=ell) (Fin.last n) w=.inr ⟨f,v⟩ := slotChart_copy1 _ f v
  change slotChart (ell:=ell) (Fin.last (n+1))
    (nativeSiteSlotEquiv i π (.inl ((slotChart (ell:=ell) (Fin.last n)).symm (.inr ⟨f,v⟩))))=_
  rw [←h0,Equiv.symm_apply_apply]
  change slotChart (ell:=ell) (Fin.last (n+1))
    (nativeSiteSlotEquiv i π (.inl (nativeRightSlot ell n ⟨f,v⟩)))=Sum.inr ⟨f,v⟩
  rw [siteSlot_copy1]
  exact slotChart_copy1 _ f v
theorem nativeSiteActualOldSlots_mate (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell) (z : Slots (n+1) ell) :
    (rawEquiv (Fin.last (n+1)) (nativeSiteRawInsert i π P)).val (nativeSiteActualOldSlots i π z)=
      nativeSiteActualOldSlots i π ((rawEquiv (Fin.last n) P).val z) := by
  let E0:=slotChart (ell:=ell) (Fin.last n)
  let E1:=slotChart (ell:=ell) (Fin.last (n+1))
  let H:=fun z : NativeSlots n ell=>nativeSiteSlotEquiv i π (.inl z)
  have hback : E0.symm ((rawEquiv (Fin.last n) P).val z)=P.val (E0.symm z) := by
    have h:=rawEquiv_mate (Fin.last n) P (E0.symm z)
    rw [E0.apply_symm_apply] at h
    exact (congrArg E0.symm h).trans (E0.symm_apply_apply _)
  change (rawEquiv (Fin.last (n+1)) (nativeSiteRawInsert i π P)).val (E1 (H (E0.symm z)))=
    E1 (H (E0.symm ((rawEquiv (Fin.last n) P).val z)))
  exact (rawEquiv_mate (Fin.last (n+1)) (nativeSiteRawInsert i π P) (H (E0.symm z))).trans
    ((congrArg E1 (nativeSiteRawInsert_old i π P (E0.symm z))).trans
      (congrArg (fun w=>E1 (H w)) hback.symm))

noncomputable def nativeSiteOtherOldSlots (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) : Slots ell (n+1)↪Slots ell (n+2) :=
  (Equiv.sumComm _ _).toEmbedding.trans ((nativeSiteActualOldSlots i π).trans (Equiv.sumComm _ _).toEmbedding)
private theorem siteOther_inl (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot ell) :
    nativeSiteOtherOldSlots i π (.inl z)=.inl z := by
  change Sum.swap (nativeSiteActualOldSlots i π (.inr z))=.inl z
  rw [nativeSiteActualOldSlots_copy1];rfl
private theorem siteOther_mate (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell) (z : Slots ell (n+1)) :
    (rawSwap (rawEquiv (Fin.last (n+1)) (nativeSiteRawInsert i π P))).val (nativeSiteOtherOldSlots i π z)=
      nativeSiteOtherOldSlots i π ((rawSwap (rawEquiv (Fin.last n) P)).val z) := by
  change (rawSwap _).val (Sum.swap (nativeSiteActualOldSlots i π (Sum.swap z)))=
    Sum.swap (nativeSiteActualOldSlots i π (Sum.swap ((rawSwap _).val z)))
  rw [rawSwap_mate,nativeSiteActualOldSlots_mate,rawSwap_apply,Sum.swap_swap]

theorem nativeSite_other_cyclic_noLeading_iff (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell) (hEll : 0 < ell) :
    CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last (n+1)) (nativeSiteRawInsert i π P))) ↔ 
      CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last n) P)) := by
  let L:=rawSwap (rawEquiv (Fin.last n) P)
  let U:=rawSwap (rawEquiv (Fin.last (n+1)) (nativeSiteRawInsert i π P))
  let E:=nativeSiteOtherOldSlots (ell:=ell) i π
  have hc (J : CyclicSite ell) :=cyclic_closed_embedding_iff L U E (siteOther_inl i π) (siteOther_mate i π P) hEll J
  have hlead (J : CyclicSite ell) : J.Leading hEll U ↔ J.Leading hEll L := by
    constructor
    · rintro ⟨h,hd⟩
      refine ⟨(hc J).mp h,?_⟩
      rw [cyclic_local_raw_embedding L U E (siteOther_inl i π) (siteOther_mate i π P) hEll J ((hc J).mp h) h]
      exact hd
    · rintro ⟨h,hd⟩
      refine ⟨(hc J).mpr h,?_⟩
      rw [←cyclic_local_raw_embedding L U E (siteOther_inl i π) (siteOther_mate i π P) hEll J h ((hc J).mpr h)]
      exact hd
  constructor
  · intro h J hJ;exact h J ((hlead J).mpr hJ)
  · intro h J hJ;exact h J ((hlead J).mp hJ)

theorem oneHeldSiteWord_raw (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) :
    (oneHeldSiteWord i X).1=nativeSiteRawInsert i X.1 X.2.1.1 := by
  by_cases hi : i.val < n
  · rw [oneHeldSiteWord_internal i hi X];simp only [nativeSiteRawInsert,dite_eq_left hi];rfl
  · rw [oneHeldSiteWord_terminal i hi X];simp only [nativeSiteRawInsert,dite_eq_right hi];rfl

def OneHeldOtherCyclicNoLeading (hEll : 0 < ell) (W : OneHeldWord n ell d m) : Prop :=
  CyclicNoLeading hEll (rawSwap (rawEquiv (Fin.last n) W.1))

theorem oneHeldSiteWord_other_noLeading_iff (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) (hEll : 0 < ell) :
    OneHeldOtherCyclicNoLeading hEll (oneHeldSiteWord i X) ↔ OneHeldOtherCyclicNoLeading hEll X.2.1 := by
  unfold OneHeldOtherCyclicNoLeading
  rw [oneHeldSiteWord_raw]
  exact nativeSite_other_cyclic_noLeading_iff i X.1 X.2.1.1 hEll

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end
