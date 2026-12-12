import graph.stationary.open_clean_leading_lift_inside
import graph.stationary.source_leading_interval_hereditary
import graph.offdiag.schur.leading
import graph.finite.open.adjacent_boundary
import graph.stationary.open_clean
import graph.stationary.source_singleton_containing_slots
import graph.offdiag.gram.open

/-!
# Open clean no leading iff

This module collects the following parts, each in its own section:

- `open_clean_outside_cap`: If both selected original endpoints lie outside a containing interval, the two fresh edges form its literal outer cap. Its positive closed middle is leading by heredity, and has exactly the old compre
- `open_clean_retained_intervals`: Intervals disjoint from the two fresh edges compress to one literal old interval, with unchanged original matching and leading status. Thus a new leading interval over a NoLeading lower word must cont
- `open_clean_no_leading`: Actual selected-copy NoLeading preservation for a genuine open clean cell at distinct physical gaps. The proof exhausts no-fresh, inside and outside-cap intervals. Equal-gap caps and terminal-only rec
- `open_clean_equal_gap_cap`: Equal genuine OPEN gaps create a literal positive leading cap. The cap minimum is the actual fresh-inserted one-loop configuration; closure and all original mates are reconstructed in the physical sit
- `open_clean_no_leading_iff`: Exact NoLeading transport at distinct OPEN gaps. A lower closed interval either contains both selected old edges or avoids both. The former lifts by two new edges; the latter is translated by its lite
-/

/-! ## `open_clean_outside_cap` -/

section

/-! If both selected original endpoints lie outside a containing interval,
the two fresh edges form its literal outer cap. Its positive closed middle
is leading by heredity, and has exactly the old compressed raw word. The
empty/equal-gap cap is deliberately excluded by the genuine gap condition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F C : Type} {n : ℕ}

theorem outside_cap_gaps (B : FiniteOpenDoubleGap.Boundary n) (I : Site (n+2))
    (h0 : ContainsEdge I (FiniteOpenDoubleGap.left B.layout))
    (h1 : ContainsEdge I (FiniteOpenDoubleGap.right B.layout))
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (hB : ∀j : Fin 2,¬ContainsEdge (compressedSite B.layout I h0 h1 hgap) (B.endpoint j).1) :
    B.layout.leftGap.val=I.start ∧ B.layout.rightGap.val=I.stop-2 := by
  have hn0:=hB 0
  have hn1:=hB 1
  rw [containsEdge_iff] at hn0 hn1
  change ¬(I.start≤(B.endpoint 0).1.val ∧ (B.endpoint 0).1.val< I.stop-2) at hn0
  change ¬(I.start≤(B.endpoint 1).1.val ∧ (B.endpoint 1).1.val< I.stop-2) at hn1
  have hleft:=(containsEdge_iff I _).mp h0
  have hright:=(containsEdge_iff I _).mp h1
  change I.start≤ B.layout.leftGap.val ∧ B.layout.leftGap.val< I.stop at hleft
  change I.start≤ B.layout.rightGap.val+1 ∧ B.layout.rightGap.val+1< I.stop at hright
  have hidx0:=FiniteOpenDoubleGap.Boundary.endpointIndex_val (B.endpoint 0)
  have hidx1:=FiniteOpenDoubleGap.Boundary.endpointIndex_val (B.endpoint 1)
  change B.layout.leftGap.val=(B.endpoint 0).1.val+(B.endpoint 0).2.val at hidx0
  change B.layout.rightGap.val=(B.endpoint 1).1.val+(B.endpoint 1).2.val at hidx1
  have hs0:=(B.endpoint 0).2.isLt
  have hs1:=(B.endpoint 1).2.isLt
  have hord:=B.ordered
  rw [FiniteOpenDoubleGap.Boundary.endpointKey_eq,FiniteOpenDoubleGap.Boundary.endpointKey_eq] at hord
  have hpos:=compressed_positive B.layout I h0 h1 hgap
  omega

private theorem originalSlot_ext {r : F→ℕ} {N : ℕ}
    (z w : GlobalSlots (degree r N)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

theorem containing_outside_leading (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (I : Site (n+2))
    (h0 : ContainsEdge I (FiniteOpenDoubleGap.left B.layout))
    (h1 : ContainsEdge I (FiniteOpenDoubleGap.right B.layout))
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (hB : ∀j : Fin 2,¬ContainsEdge (compressedSite B.layout I h0 h1 hgap) (B.endpoint j).1)
    (hI : Leading r fc U I (cleanRawInsert r B.layout B.side π P) hp') :
    Leading r fc U (compressedSite B.layout I h0 h1 hgap) P hp := by
  let J:=compressedSite B.layout I h0 h1 hgap
  have hg:=outside_cap_gaps B I h0 h1 hgap hB
  have hpos:=compressed_positive B.layout I h0 h1 hgap
  have hstop:=I.2.val.2.isLt
  change I.stop< n+3 at hstop
  let K : Site (n+2):=⟨(),⟨(⟨I.start+1,by change I.start+1< n+3;omega⟩,
    ⟨I.stop-1,by change I.stop-1< n+3;omega⟩),by dsimp;omega⟩⟩
  have hl : K.length=J.length := by
    change I.stop-1-(I.start+1)=I.stop-2-I.start
    omega
  let E:=gramWickSlotLengthCast hl
  let H : GlobalSlots (degree r n)↪GlobalSlots (degree r (n+2)):=
    Function.Embedding.inl.trans (cleanSlotEquiv r B.layout).toEmbedding
  have hslot (w : GramWickSlot K.length) : slot r K w=H (slot r J (E w)) := by
    change slot r K w=cleanSlotEquiv r B.layout (.inl (slot r J (E w)))
    apply originalSlot_ext
    · rw [cleanSlotEquiv_old_factor]
      change Sum.inr (edge K w.1.1,w.1.2)=cleanFactorEquiv B.layout (.inl (.inr (edge J (E w).1.1,(E w).1.2)))
      rw [cleanFactorEquiv_old]
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        have hw:=w.1.1.isLt
        have hlen:=start_add_length K
        change (I.start+1)+K.length=I.stop-1 at hlen
        change I.start+1+w.1.1.val=FiniteOpenDoubleGap.oldValue B.layout
          (I.start+(gramWickSlotLengthCast hl w).1.1.val)
        rw [gramWickSlotLengthCast_edge_val]
        unfold FiniteOpenDoubleGap.oldValue
        rw [hg.1,hg.2,ite_eq_right (by omega),ite_eq_left (by omega)]
        omega
      · exact (gramWickSlotLengthCast_port hl w).symm
    · rfl
  have hm (z : GlobalSlots (degree r n)) :
      (cleanRawInsert r B.layout B.side π P).val (H z)=H (P.val z) :=
    cleanRawInsert_old r B.layout B.side π P z
  have hJ:=compressed_closed r B.layout I h0 h1 hgap B.side π P hI.choose
  have hK : Closed r K (cleanRawInsert r B.layout B.side π P) := by
    intro z
    obtain ⟨w,hw⟩:=hJ (E z)
    refine ⟨E.symm w,?_⟩
    rw [hslot,hslot,hm,E.apply_symm_apply]
    exact congrArg H hw
  have hlead : Leading r fc U K (cleanRawInsert r B.layout B.side π P) hp' :=
    leading_of_closed_subinterval r fc U I K _ hp' (by change I.start≤ I.start+1;omega)
      (by change I.stop-1≤ I.stop;omega) hI hK
  exact (SchurSourcePhysical.Stationary.embedded_leading_iff r fc U r fc U J K P
    (cleanRawInsert r B.layout B.side π P) H hl hslot hm hp hp').mp hlead

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_retained_intervals` -/

section

/-! Intervals disjoint from the two fresh edges compress to one literal
old interval, with unchanged original matching and leading status. Thus
a new leading interval over a NoLeading lower word must contain BOTH
fresh edges. Terminal/open gaps are included in the arithmetic. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
variable {F C : Type} {n : ℕ}

private theorem retained_interval_offset (L : FiniteOpenDoubleGap.Layout n)
    (I : Site (n+2)) (h0 : ¬ContainsEdge I (FiniteOpenDoubleGap.left L))
    (h1 : ¬ContainsEdge I (FiniteOpenDoubleGap.right L)) :
    ∃c : ℕ,c≤ I.start ∧ I.stop-c≤ n ∧
      ∀k : ℕ,I.start≤ k→ k< I.stop→ FiniteOpenDoubleGap.oldValue L (k-c)=k := by
  have hI:=I.2.property
  change I.start< I.stop at hI
  have hN:=I.2.val.2.isLt
  change I.stop< n+3 at hN
  have hL:=L.leftGap.isLt
  have hR:=L.rightGap.isLt
  have hord : L.leftGap.val≤ L.rightGap.val:=L.ordered
  rw [containsEdge_iff] at h0 h1
  change ¬(I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop) at h0
  change ¬(I.start≤ L.rightGap.val+1 ∧ L.rightGap.val+1< I.stop) at h1
  by_cases hb : I.stop≤ L.leftGap.val
  · refine ⟨0,by omega,by omega,?_⟩
    intro k hk0 hk1
    unfold FiniteOpenDoubleGap.oldValue
    rw [Nat.sub_zero,ite_eq_left (by omega)]
  · have hs : L.leftGap.val< I.start:=by omega
    by_cases hm : I.stop≤ L.rightGap.val+1
    · refine ⟨1,by omega,by omega,?_⟩
      intro k hk0 hk1
      unfold FiniteOpenDoubleGap.oldValue
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      omega
    · have hs' : L.rightGap.val+1< I.start:=by omega
      refine ⟨2,by omega,by omega,?_⟩
      intro k hk0 hk1
      unfold FiniteOpenDoubleGap.oldValue
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      omega

private theorem originalSlot_ext_open_clean_retained_intervals {r : F→ℕ} {N : ℕ}
    (z w : GlobalSlots (degree r N)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

/-- Compression is constructed from the literal interval, without any
mate, kernel or desired leading-status assumption. -/
theorem exists_retained_interval (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (I : Site (n+2)) (h0 : ¬ContainsEdge I (FiniteOpenDoubleGap.left L))
    (h1 : ¬ContainsEdge I (FiniteOpenDoubleGap.right L)) :
    ∃J : Site n,∃hL : I.length=J.length,
      ∀w : GramWickSlot I.length,slot r I w=
        cleanSlotEquiv r L (.inl (slot r J (gramWickSlotLengthCast hL w))) := by
  obtain ⟨c,hc,hN,hshift⟩:=retained_interval_offset L I h0 h1
  have hI:=I.2.property
  change I.start< I.stop at hI
  let J : Site n:=⟨(),⟨(⟨I.start-c,by change I.start-c< n+1;omega⟩,
    ⟨I.stop-c,by change I.stop-c< n+1;omega⟩),by dsimp;omega⟩⟩
  have hL : I.length=J.length := by
    change I.stop-I.start=(I.stop-c)-(I.start-c)
    omega
  refine ⟨J,hL,?_⟩
  intro w
  apply originalSlot_ext_open_clean_retained_intervals
  · rw [cleanSlotEquiv_old_factor]
    change Sum.inr (edge I w.1.1,w.1.2)=cleanFactorEquiv L (.inl (.inr
      (edge J (gramWickSlotLengthCast hL w).1.1,(gramWickSlotLengthCast hL w).1.2)))
    rw [cleanFactorEquiv_old]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have hw:=w.1.1.isLt
      have hsum:=start_add_length I
      have hv:=gramWickSlotLengthCast_edge_val hL w
      have hh:=hshift (I.start+w.1.1.val) (by omega) (by omega)
      change I.start+w.1.1.val=FiniteOpenDoubleGap.oldValue L
        ((I.start-c)+(gramWickSlotLengthCast hL w).1.1.val)
      have he : (I.start-c)+(gramWickSlotLengthCast hL w).1.1.val=
          I.start+w.1.1.val-c := by omega
      rw [he,hh]
    · exact (gramWickSlotLengthCast_port hL w).symm
  · rfl

/-- The no-fresh branch of an upper leading interval is an actual lower
leading interval, preserving the whole restricted raw word. -/
theorem exists_lower_leading_of_no_fresh (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n) (hp : GramProper r fc U P)
    (hp' : GramProper r fc U (cleanRawInsert r L side π P))
    (I : Site (n+2)) (hI : Leading r fc U I (cleanRawInsert r L side π P) hp')
    (h0 : ¬ContainsEdge I (FiniteOpenDoubleGap.left L))
    (h1 : ¬ContainsEdge I (FiniteOpenDoubleGap.right L)) :
    ∃J : Site n,Leading r fc U J P hp := by
  obtain ⟨J,hL,hslot⟩:=exists_retained_interval r L I h0 h1
  let H : GlobalSlots (degree r n)↪GlobalSlots (degree r (n+2)):=
    Function.Embedding.inl.trans (cleanSlotEquiv r L).toEmbedding
  have hm (z : GlobalSlots (degree r n)) :
      (cleanRawInsert r L side π P).val (H z)=H (P.val z) :=
    cleanRawInsert_old r L side π P z
  exact ⟨J,(SchurSourcePhysical.Stationary.embedded_leading_iff r fc U r fc U J I P
    (cleanRawInsert r L side π P) H hL hslot hm hp hp').mp hI⟩

/-- A leading interval newly seen over a genuine NoLeading old word must
contain both fresh edges. The containing/cap branch is kept explicit. -/
theorem leading_contains_both_fresh (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n) (hp : GramProper r fc U P)
    (hp' : GramProper r fc U (cleanRawInsert r L side π P))
    (hno : NoLeading r fc U P hp) (I : Site (n+2))
    (hI : Leading r fc U I (cleanRawInsert r L side π P) hp') :
    ContainsEdge I (FiniteOpenDoubleGap.left L) ∧ ContainsEdge I (FiniteOpenDoubleGap.right L) := by
  have h0 : ContainsEdge I (FiniteOpenDoubleGap.left L) := by
    by_contra hn
    have h1 : ¬ContainsEdge I (FiniteOpenDoubleGap.right L) :=
      fun h=>hn ((closed_contains_fresh_iff r L side π P I hI.choose).mpr h)
    obtain ⟨J,hJ⟩:=exists_lower_leading_of_no_fresh r fc U L side π P hp hp' I hI hn h1
    exact hno J hJ
  exact ⟨h0,(closed_contains_fresh_iff r L side π P I hI.choose).mp h0⟩

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_no_leading` -/

section

/-! Actual selected-copy NoLeading preservation for a genuine open clean
cell at distinct physical gaps. The proof exhausts no-fresh, inside and
outside-cap intervals. Equal-gap caps and terminal-only reconstruction
are not silently included in this local chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F C : Type} {n : ℕ}

theorem noLeading_cleanRawInsert_of_distinct_gaps (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (hgap : B.layout.leftGap≠B.layout.rightGap) (hno : NoLeading r fc U P hp) :
    NoLeading r fc U (cleanRawInsert r B.layout B.side π P) hp' := by
  intro I hI
  have hf:=leading_contains_both_fresh r fc U B.layout B.side π P hp hp' hno I hI
  let J:=compressedSite B.layout I hf.1 hf.2 hgap
  have hrev (j : Fin 2) (hj : ContainsEdge J (B.endpoint j).1) :
      ContainsEdge J (B.endpoint j.rev).1 := by
    have hu:=(contains_old_iff B.layout I hf.1 hf.2 hgap (B.endpoint j).1).mpr hj
    have hv:=closed_contains_selected_reverse r B π P hP I hI.choose j hu
    exact (contains_old_iff B.layout I hf.1 hf.2 hgap (B.endpoint j.rev).1).mp hv
  by_cases h0 : ContainsEdge J (B.endpoint 0).1
  · have h1 : ContainsEdge J (B.endpoint 1).1:=hrev 0 h0
    have hB (j : Fin 2) : ContainsEdge J (B.endpoint j).1 := by
      fin_cases j
      · exact h0
      · exact h1
    have hJ:=containing_inside_leading r fc U B π P hP hp hp' I hf.1 hf.2 hgap hB hI
    exact hno J hJ
  · have h1 : ¬ContainsEdge J (B.endpoint 1).1:=fun h=>h0 (hrev 1 h)
    have hB (j : Fin 2) : ¬ContainsEdge J (B.endpoint j).1 := by
      fin_cases j
      · exact h0
      · exact h1
    have hJ:=containing_outside_leading r fc U B π P hp hp' I hf.1 hf.2 hgap hB hI
    exact hno J hJ

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_equal_gap_cap` -/

section

/-! Equal genuine OPEN gaps create a literal positive leading cap.
The cap minimum is the actual fresh-inserted one-loop configuration;
closure and all original mates are reconstructed in the physical site.
Consequently an actual NoLeading upper word has distinct gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
variable {F C : Type} {n : ℕ}

def freshCapSite (B : Boundary n) : Site (n+2) :=
  ⟨(),⟨(⟨B.layout.leftGap.val,by
    change B.layout.leftGap.val< n+3
    have h:=B.layout.leftGap.isLt
    omega⟩,⟨B.layout.leftGap.val+2,by
    change B.layout.leftGap.val+2< n+3
    have h:=B.layout.leftGap.isLt
    omega⟩),by change B.layout.leftGap.val< B.layout.leftGap.val+2;omega⟩⟩

theorem freshCapSite_length (B : Boundary n) : (freshCapSite B).length=2 := by
  change (B.layout.leftGap.val+2)-B.layout.leftGap.val=2
  omega

private theorem originalSlot_ext_open_clean_equal_gap_cap {r : F→ℕ} {N : ℕ}
    (z w : GlobalSlots (degree r N)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

private theorem freshCap_slot (r : F→ℕ) (B : Boundary n)
    (hgap : B.layout.leftGap=B.layout.rightGap) (z : GramWickSlot 2) :
    slot r (freshCapSite B) (gramWickSlotLengthCast (freshCapSite_length B).symm z)=
      cleanSlotEquiv r B.layout (.inr z) := by
  let E:=gramWickSlotLengthCast (freshCapSite_length B).symm
  apply originalSlot_ext_open_clean_equal_gap_cap
  · rw [cleanSlotEquiv_new_factor,cleanFactorEquiv_new]
    change Sum.inr (edge (freshCapSite B) (E z).1.1,(E z).1.2)=
      Sum.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr z.1.1),z.1.2)
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change B.layout.leftGap.val+(gramWickSlotLengthCast (freshCapSite_length B).symm z).1.1.val=_
      rw [gramWickSlotLengthCast_edge_val]
      have hg:=congrArg (fun x : Fin (n+1)=>x.val) hgap
      rcases z with ⟨⟨j,u⟩,v⟩
      fin_cases j
      · change B.layout.leftGap.val+0=B.layout.leftGap.val
        omega
      · change B.layout.leftGap.val+1=B.layout.rightGap.val+1
        omega
    · exact gramWickSlotLengthCast_port (freshCapSite_length B).symm z
  · change 0=z.2.val
    have hz:=z.2.isLt
    change z.2.val<1 at hz
    omega

theorem equal_gap_cap_leading (r : F→ℕ) (fc : F→ C) (V : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc V (cleanRawInsert r B.layout B.side π P))
    (hgap : B.layout.leftGap=B.layout.rightGap) :
    Leading r fc V (freshCapSite B) (cleanRawInsert r B.layout B.side π P) hp := by
  let I:=freshCapSite B
  let hl:=freshCapSite_length B
  let E:=gramWickSlotLengthCast hl.symm
  have hs : B.side=gramOpenCleanCapSide := by
    have h:=B.equal_gap_sides hgap
    funext j
    fin_cases j
    · exact h.1
    · exact h.2
  have hclosed : Closed r I (cleanRawInsert r B.layout B.side π P) := by
    intro z
    obtain ⟨z,rfl⟩:=E.surjective z
    refine ⟨E ((gramCorePathNewRawPairing B.side π).val z),?_⟩
    rw [freshCap_slot r B hgap,freshCap_slot r B hgap,cleanRawInsert_new]
  let A : GramMinimalConfiguration I.length:=
    ⟨pattern r fc V I (cleanRawInsert r B.layout B.side π P) hp hclosed,
      ⟨pairing r fc V I (cleanRawInsert r B.layout B.side π P) hp hclosed,
        minimal r fc V I (cleanRawInsert r B.layout B.side π P) hp hclosed⟩⟩
  let Q:=gramMinimalConfigurationLengthEquiv hl.symm (gramOpenCleanCapConfiguration π)
  have hraw : gramMinimalConfigurationRaw Q=gramMinimalConfigurationRaw A := by
    rw [gramMinimalConfigurationLengthEquiv_raw,gramOpenCleanCapConfiguration_raw]
    apply Wick.Pairing.ext
    intro z
    obtain ⟨z,rfl⟩:=E.surjective z
    rw [gramRawLengthCast_mate]
    apply slot_injective r I
    change slot r I (E ((gramCorePathNewRawPairing gramOpenCleanCapSide π).val z))=
      slot r I ((raw r I (cleanRawInsert r B.layout B.side π P) hclosed).val (E z))
    rw [raw_original]
    rw [freshCap_slot r B hgap,freshCap_slot r B hgap,cleanRawInsert_new,hs]
  have he : Q=A:=gramMinimalConfigurationRaw_injective hraw
  have hd : gramDimensionDeficit Q.1=0:=
    (gramMinimalConfigurationLengthEquiv_deficit hl.symm (gramOpenCleanCapConfiguration π)).trans
      (gramOpenCleanCapConfiguration_deficit π)
  exact ⟨hclosed,by change gramDimensionDeficit A.1=0;rw [←he];exact hd⟩

theorem distinct_gaps_of_noLeading (r : F→ℕ) (fc : F→ C) (V : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc V (cleanRawInsert r B.layout B.side π P))
    (hno : NoLeading r fc V (cleanRawInsert r B.layout B.side π P) hp) :
    B.layout.leftGap≠B.layout.rightGap :=
  fun hgap=>hno (freshCapSite B) (equal_gap_cap_leading r fc V B π P hp hgap)

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_no_leading_iff` -/

section

/-! Exact NoLeading transport at distinct OPEN gaps. A lower closed
interval either contains both selected old edges or avoids both. The
former lifts by two new edges; the latter is translated by its literal
constant offset. Equal-gap empty caps remain an excluded real branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap.AvoidedInterval
open StationaryGramSource.LeadingInterval StationaryGramSource.OpenClean.Interval
variable {n : ℕ}

def shift (B : Boundary n) (J : Site n) : ℕ :=
  if B.layout.rightGap.val≤ J.start then 2 else if B.layout.leftGap.val≤ J.start then 1 else 0

theorem shift_le_two (B : Boundary n) (J : Site n) : shift B J≤2 := by
  unfold shift
  split_ifs <;> omega

theorem gap_bounds (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,¬ContainsEdge J (B.endpoint j).1) :
    (B.layout.leftGap.val≤ J.start ∨ J.stop≤ B.layout.leftGap.val) ∧
      (B.layout.rightGap.val≤ J.start ∨ J.stop≤ B.layout.rightGap.val) := by
  have h0:=hB 0
  have h1:=hB 1
  rw [containsEdge_iff] at h0 h1
  have hs0:=(B.endpoint 0).2.isLt
  have hs1:=(B.endpoint 1).2.isLt
  have hi0:=Boundary.endpointIndex_val (B.endpoint 0)
  have hi1:=Boundary.endpointIndex_val (B.endpoint 1)
  change B.layout.leftGap.val=(B.endpoint 0).1.val+(B.endpoint 0).2.val at hi0
  change B.layout.rightGap.val=(B.endpoint 1).1.val+(B.endpoint 1).2.val at hi1
  constructor <;> omega

theorem oldValue_eq_shift (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,¬ContainsEdge J (B.endpoint j).1)
    (i : ℕ) (hi : J.start ≤ i) (hi' : i < J.stop) :
    oldValue B.layout i=i+shift B J := by
  have hg:=gap_bounds B J hB
  have ho:=B.layout.ordered
  change B.layout.leftGap.val≤ B.layout.rightGap.val at ho
  unfold oldValue shift
  split_ifs <;> omega

def translatedSite (B : Boundary n) (J : Site n) : Site (n+2) :=
  ⟨(),⟨(⟨J.start+shift B J,by
    change J.start+shift B J< n+3
    have hs:=J.2.val.1.isLt
    change J.start< n+1 at hs
    have ht:=shift_le_two B J
    omega⟩,⟨J.stop+shift B J,by
    change J.stop+shift B J< n+3
    have hs:=J.2.val.2.isLt
    change J.stop< n+1 at hs
    have ht:=shift_le_two B J
    omega⟩),by
      change J.start+shift B J< J.stop+shift B J
      have hp:=J.2.property
      change J.start< J.stop at hp
      omega⟩⟩

theorem translatedSite_length (B : Boundary n) (J : Site n) :
    (translatedSite B J).length=J.length := by
  change (J.stop+shift B J)-(J.start+shift B J)=J.stop-J.start
  omega

theorem translatedSite_edge (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,¬ContainsEdge J (B.endpoint j).1)
    (i : Fin (translatedSite B J).length) :
    StationaryGramSource.LeadingInterval.edge (translatedSite B J) i=
      old B.layout (StationaryGramSource.LeadingInterval.edge J
        (Fin.cast (translatedSite_length B J) i)) := by
  apply Fin.ext
  have hi : i.val < J.length := lt_of_lt_of_eq i.isLt (translatedSite_length B J)
  have hlen:=start_add_length J
  change J.start+shift B J+i.val=oldValue B.layout (J.start+i.val)
  rw [oldValue_eq_shift B J hB _ (by omega) (by omega)]
  omega

end EllipsoidFitting.Graph.FiniteOpenDoubleGap.AvoidedInterval

namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval FiniteOpenDoubleGap.AvoidedInterval
variable {F C : Type} {n : ℕ}

private theorem originalSlot_ext_open_clean_no_leading_iff {r : F→ℕ} {N : ℕ}
    (z w : GlobalSlots (degree r N)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

theorem translated_outside_leading (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (J : Site n) (hB : ∀j : Fin 2,¬ContainsEdge J (B.endpoint j).1)
    (hJ : Leading r fc U J P hp) :
    Leading r fc U (translatedSite B J) (cleanRawInsert r B.layout B.side π P) hp' := by
  let I:=translatedSite B J
  let hl:=translatedSite_length B J
  let E:=gramWickSlotLengthCast hl
  let H : GlobalSlots (degree r n)↪GlobalSlots (degree r (n+2)):=
    Function.Embedding.inl.trans (cleanSlotEquiv r B.layout).toEmbedding
  have hslot (w : GramWickSlot I.length) : slot r I w=H (slot r J (E w)) := by
    change slot r I w=cleanSlotEquiv r B.layout (.inl (slot r J (E w)))
    apply originalSlot_ext_open_clean_no_leading_iff
    · rw [cleanSlotEquiv_old_factor]
      change Sum.inr (edge I w.1.1,w.1.2)=
        cleanFactorEquiv B.layout (.inl (.inr (edge J (E w).1.1,(E w).1.2)))
      rw [cleanFactorEquiv_old]
      apply congrArg Sum.inr
      apply Prod.ext
      · change edge I w.1.1=FiniteOpenDoubleGap.old B.layout (edge J (E w).1.1)
        have he : (E w).1.1=Fin.cast hl w.1.1 :=
          Fin.ext (gramWickSlotLengthCast_edge_val hl w)
        rw [he]
        exact translatedSite_edge B J hB w.1.1
      · exact (gramWickSlotLengthCast_port hl w).symm
    · rfl
  have hm (z : GlobalSlots (degree r n)) :
      (cleanRawInsert r B.layout B.side π P).val (H z)=H (P.val z) :=
    cleanRawInsert_old r B.layout B.side π P z
  exact (SchurSourcePhysical.Stationary.embedded_leading_iff r fc U r fc U J I P
    (cleanRawInsert r B.layout B.side π P) H hl hslot hm hp hp').mpr hJ

theorem closed_contains_selected_old_reverse (r : F→ℕ) (B : Boundary n)
    (P : RawPairing r n) (hP : CrossMates r B P) (J : Site n) (hJ : Closed r J P)
    (j : Fin 2) (hj : ContainsEdge J (B.endpoint j).1) :
    ContainsEdge J (B.endpoint j.rev).1 := by
  obtain ⟨v,hv⟩:=hP j 0
  exact closed_mate_contains r J P hJ (endpointSlot r (B.endpoint j) 0)
    (B.endpoint j).1 (B.endpoint j.rev).1
    (gramEndpointSlot (B.endpoint j) 0).1.2 (gramEndpointSlot (B.endpoint j.rev) v).1.2
    (endpointSlot_factor r (B.endpoint j) 0)
    ((congrArg Sigma.fst hv).trans (endpointSlot_factor r (B.endpoint j.rev) v)) hj

theorem noLeading_cleanRawInsert_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (hgap : B.layout.leftGap≠B.layout.rightGap) :
    NoLeading r fc U (cleanRawInsert r B.layout B.side π P) hp'↔NoLeading r fc U P hp := by
  constructor
  · intro hno J hJ
    have hrev (j : Fin 2) (hj : ContainsEdge J (B.endpoint j).1) :
        ContainsEdge J (B.endpoint j.rev).1 :=
      closed_contains_selected_old_reverse r B P hP J hJ.choose j hj
    by_cases h0 : ContainsEdge J (B.endpoint 0).1
    · have h1 : ContainsEdge J (B.endpoint 1).1:=hrev 0 h0
      have hB (j : Fin 2) : ContainsEdge J (B.endpoint j).1 := by
        fin_cases j
        · exact h0
        · exact h1
      exact hno (expandedSite J) (expanded_inside_leading r fc U B π P hP hp hp' J hB hgap hJ)
    · have h1 : ¬ContainsEdge J (B.endpoint 1).1:=fun h=>h0 (hrev 1 h)
      have hB (j : Fin 2) : ¬ContainsEdge J (B.endpoint j).1 := by
        fin_cases j
        · exact h0
        · exact h1
      exact hno (translatedSite B J) (translated_outside_leading r fc U B π P hp hp' J hB hJ)
  · exact noLeading_cleanRawInsert_of_distinct_gaps r fc U B π P hP hp hp' hgap

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end
