import graph.offdiag.gram.coordinate.class_transport

/-! # One actual orientation bit per discovery-tree edge

All coordinate names are actual representatives in one fixed literal
non-tree pool. A sparse anchor record recovers their equality relation.
After full edge supports are reconstructed, the two coordinate classes on
a tree edge can differ only by exchange; comparing their representative
ranks records exactly that exchange with one Boolean cell.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance orientationQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramCoordinateAnchorOn {k : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (C : Quotient p.coordinate) : GramNonTreeCoordinateOccurrence base :=
  Function.surjInv (gramCoordinateProjectionOn_surjective base p W hs) C

theorem gramCoordinateAnchorOn_class {k : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (C : Quotient p.coordinate) :
    Quotient.mk p.coordinate (gramCoordinateAnchorOn base p W hs C).val=C :=
  Function.rightInverse_surjInv (gramCoordinateProjectionOn_surjective base p W hs) C

noncomputable def gramCoordinateRecordOn {k : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (e : ℕ) (hloss : Nat.card (GramNonTreeCoordinateOccurrence base)-
      Nat.card (Quotient p.coordinate)≤ e) :
    SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e :=
  ExcessAnchors.record (gramCoordinateProjectionOn base p)
    (gramCoordinateProjectionOn_surjective base p W hs) e hloss

theorem gramCoordinateRecordOn_rel_iff {k : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (e : ℕ) (hloss : Nat.card (GramNonTreeCoordinateOccurrence base)-
      Nat.card (Quotient p.coordinate)≤ e)
    (a b : GramNonTreeCoordinateOccurrence base) :
    p.coordinate.r a.val b.val ↔
      ExcessAnchors.lookup (gramCoordinateRecordOn base p W hs e hloss) a=
        ExcessAnchors.lookup (gramCoordinateRecordOn base p W hs e hloss) b := by
  have hh := ExcessAnchors.lookup_record_eq_iff (gramCoordinateProjectionOn base p)
    (gramCoordinateProjectionOn_surjective base p W hs) e hloss a b
  simpa only [gramCoordinateRecordOn,gramCoordinateProjectionOn,Quotient.eq] using hh.symm

/-- A class key is a literal pool occurrence, not a separately stored class
address. Any actual non-tree representative gives the same lookup result. -/
noncomputable def gramCoordinateClassKeyOn {k e : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (C : Quotient p.coordinate) : GramNonTreeCoordinateOccurrence base :=
  ExcessAnchors.lookup R (gramCoordinateAnchorOn base p W hs C)

noncomputable def gramCoordinateClassRankOn {k e : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (C : Quotient p.coordinate) : ℕ :=
  ((Fintype.equivFin (GramNonTreeCoordinateOccurrence base))
    (gramCoordinateClassKeyOn base p W hs R C)).val

noncomputable def gramCoordinateTreeOrientationOn {k e : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e) :
    gramDiscoveryTreeEdges base → Bool :=
  fun a => decide (gramCoordinateClassRankOn base p W hs R (Quotient.mk p.coordinate (a.val,0))<
    gramCoordinateClassRankOn base p W hs R (Quotient.mk p.coordinate (a.val,1)))

def GramRecordRealizes {k e : ℕ} (base p : GramWickPattern k)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e) : Prop :=
  ∀ a b : GramNonTreeCoordinateOccurrence base,
    p.coordinate.r a.val b.val ↔ ExcessAnchors.lookup R a=ExcessAnchors.lookup R b

theorem gramCoordinateClassKeyOn_injective {k e : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (hR : GramRecordRealizes base p R) :
    Function.Injective (gramCoordinateClassKeyOn base p W hs R) := by
  intro C D h
  have hr := (hR _ _).mpr h
  have he := Quotient.sound hr
  simpa only [gramCoordinateAnchorOn_class] using he

theorem gramCoordinateClassRankOn_injective {k e : ℕ}
    (base p : GramWickPattern k) (W : GramPatternPairing p) (hs : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (hR : GramRecordRealizes base p R) :
    Function.Injective (gramCoordinateClassRankOn base p W hs R) := by
  intro C D h
  apply gramCoordinateClassKeyOn_injective base p W hs R hR
  apply (Fintype.equivFin (GramNonTreeCoordinateOccurrence base)).injective
  exact Fin.ext h

theorem gramRestrictedClassEquiv_common_pool {k : ℕ}
    (base p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hsp : base.sample=p.sample) (hsq : base.sample=q.sample)
    (hr : GramCommonNonTreeRelations p q) (a : GramNonTreeCoordinateOccurrence base) :
    gramRestrictedClassEquiv p q W V (hsp.symm.trans hsq) hr
      (Quotient.mk p.coordinate a.val)=Quotient.mk q.coordinate a.val := by
  have ha : a.val.1∉gramDiscoveryTreeEdges p := by
    rw [←gramDiscoveryTreeEdges_eq_of_sample_eq base p hsp]
    exact a.property
  exact gramRestrictedClassEquiv_nonTree p q W V _ hr ⟨a.val,ha⟩

theorem gramCommonNonTreeRelations_of_common_record {k e : ℕ}
    (base p q : GramWickPattern k) (hsp : base.sample=p.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (hp : GramRecordRealizes base p R) (hq : GramRecordRealizes base q R) :
    GramCommonNonTreeRelations p q := by
  intro a b
  have ha : a.val.1∉gramDiscoveryTreeEdges base := by
    rw [gramDiscoveryTreeEdges_eq_of_sample_eq base p hsp]
    exact a.property
  have hb : b.val.1∉gramDiscoveryTreeEdges base := by
    rw [gramDiscoveryTreeEdges_eq_of_sample_eq base p hsp]
    exact b.property
  exact (hp ⟨a.val,ha⟩ ⟨b.val,hb⟩).trans (hq ⟨a.val,ha⟩ ⟨b.val,hb⟩).symm

/-- The same sparse record fixes the same numeric rank for corresponding
classes, despite their different quotient types. -/
theorem gramCoordinateClassRankOn_transport {k e : ℕ}
    (base p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hsp : base.sample=p.sample) (hsq : base.sample=q.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (hp : GramRecordRealizes base p R) (hq : GramRecordRealizes base q R)
    (C : Quotient p.coordinate) :
    gramCoordinateClassRankOn base p W hsp R C=
      gramCoordinateClassRankOn base q V hsq R
        (gramRestrictedClassEquiv p q W V (hsp.symm.trans hsq)
          (gramCommonNonTreeRelations_of_common_record base p q hsp R hp hq) C) := by
  let hr := gramCommonNonTreeRelations_of_common_record base p q hsp R hp hq
  let E := gramRestrictedClassEquiv p q W V (hsp.symm.trans hsq) hr
  let a := gramCoordinateAnchorOn base p W hsp C
  let b := gramCoordinateAnchorOn base q V hsq (E C)
  have ha : E (Quotient.mk p.coordinate a.val)=Quotient.mk q.coordinate a.val :=
    gramRestrictedClassEquiv_common_pool base p q W V hsp hsq hr a
  rw [gramCoordinateAnchorOn_class] at ha
  have hb : Quotient.mk q.coordinate b.val=E C := gramCoordinateAnchorOn_class base q V hsq _
  have hab : q.coordinate.r a.val b.val := Quotient.exact (ha.symm.trans hb.symm)
  have hk := (hq a b).mp hab
  exact congrArg (fun z : GramNonTreeCoordinateOccurrence base =>
    ((Fintype.equivFin (GramNonTreeCoordinateOccurrence base)) z).val) hk

/-- A shared actual sparse relation record and one Boolean per tree edge
recover the entire coordinate relation. No coordinate-class permutation or
extra tree-port address is stored. -/
theorem gramCoordinate_eq_of_common_record_orientation {k e : ℕ}
    (base p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hsp : base.sample=p.sample) (hsq : base.sample=q.sample)
    (R : SparseAnchorRecord (GramNonTreeCoordinateOccurrence base) e)
    (hp : GramRecordRealizes base p R) (hq : GramRecordRealizes base q R)
    (hbits : gramCoordinateTreeOrientationOn base p W hsp R=
      gramCoordinateTreeOrientationOn base q V hsq R) : p.coordinate=q.coordinate := by
  let hr := gramCommonNonTreeRelations_of_common_record base p q hsp R hp hq
  let E := gramRestrictedClassEquiv p q W V (hsp.symm.trans hsq) hr
  have hport (a : GramCoordinateOccurrence k) :
      E (Quotient.mk p.coordinate a)=Quotient.mk q.coordinate a := by
    by_cases ht : a.1∈gramDiscoveryTreeEdges base
    · let C0 := Quotient.mk p.coordinate (a.1,0)
      let C1 := Quotient.mk p.coordinate (a.1,1)
      let D0 := Quotient.mk q.coordinate (a.1,0)
      let D1 := Quotient.mk q.coordinate (a.1,1)
      have hp0 : a.1∈coordinateEdgeSupport p C0 :=
        (mem_coordinateEdgeSupport_iff_exists p C0 a.1).mpr ⟨0,rfl⟩
      have hp1 : a.1∈coordinateEdgeSupport p C1 :=
        (mem_coordinateEdgeSupport_iff_exists p C1 a.1).mpr ⟨1,rfl⟩
      rw [gramRestrictedClassEquiv_support p q W V (hsp.symm.trans hsq) hr C0] at hp0
      rw [gramRestrictedClassEquiv_support p q W V (hsp.symm.trans hsq) hr C1] at hp1
      obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists q (E C0) a.1).mp hp0
      obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists q (E C1) a.1).mp hp1
      have hc : C0≠C1 := fun h => p.coordinate_distinct a.1 (Quotient.exact h)
      have hd : D0≠D1 := fun h => q.coordinate_distinct a.1 (Quotient.exact h)
      have h0 := gramCoordinateClassRankOn_transport base p q W V hsp hsq R hp hq C0
      have h1 := gramCoordinateClassRankOn_transport base p q W V hsp hsq R hp hq C1
      have hb := congrFun hbits ⟨a.1,ht⟩
      change decide (gramCoordinateClassRankOn base p W hsp R C0<
        gramCoordinateClassRankOn base p W hsp R C1)=
        decide (gramCoordinateClassRankOn base q V hsq R D0<
          gramCoordinateClassRankOn base q V hsq R D1) at hb
      have hrne : gramCoordinateClassRankOn base q V hsq R D0≠
          gramCoordinateClassRankOn base q V hsq R D1 :=
        fun h => hd (gramCoordinateClassRankOn_injective base q V hsq R hq h)
      fin_cases u <;> fin_cases v
      · exact False.elim (hc (E.injective (hu.symm.trans hv)))
      · rcases a with ⟨edge,t⟩
        fin_cases t
        · exact hu.symm
        · exact hv.symm
      · rw [←hu] at h0
        rw [←hv] at h1
        rw [h0,h1] at hb
        change decide (gramCoordinateClassRankOn base q V hsq R D1<
          gramCoordinateClassRankOn base q V hsq R D0)=
          decide (gramCoordinateClassRankOn base q V hsq R D0<
            gramCoordinateClassRankOn base q V hsq R D1) at hb
        by_cases hlt : gramCoordinateClassRankOn base q V hsq R D0<
            gramCoordinateClassRankOn base q V hsq R D1
        · have hgt : ¬gramCoordinateClassRankOn base q V hsq R D1<
              gramCoordinateClassRankOn base q V hsq R D0 := by omega
          simp only [hlt,hgt,decide_true,decide_false] at hb
          cases hb
        · have hgt : gramCoordinateClassRankOn base q V hsq R D1<
              gramCoordinateClassRankOn base q V hsq R D0 := by omega
          simp only [hlt,hgt,decide_true,decide_false] at hb
          cases hb
      · exact False.elim (hc (E.injective (hu.symm.trans hv)))
    · exact gramRestrictedClassEquiv_common_pool base p q W V hsp hsq hr ⟨a,ht⟩
  apply Setoid.ext
  intro a b
  constructor
  · intro h
    exact Quotient.exact ((hport a).symm.trans ((congrArg E (Quotient.sound h)).trans (hport b)))
  · intro h
    exact Quotient.exact (E.injective ((hport a).trans ((Quotient.sound h).trans (hport b).symm)))

/-- Both common-record hypotheses above are discharged by genuine writer
records. This is an actual pair of finite codes, not a supplied decoder. -/
theorem gramCoordinate_eq_of_record_orientationOn {k : ℕ}
    (base p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hsp : base.sample=p.sample) (hsq : base.sample=q.sample)
    (e : ℕ)
    (hlp : Nat.card (GramNonTreeCoordinateOccurrence base)-Nat.card (Quotient p.coordinate)≤ e)
    (hlq : Nat.card (GramNonTreeCoordinateOccurrence base)-Nat.card (Quotient q.coordinate)≤ e)
    (hrecord : gramCoordinateRecordOn base p W hsp e hlp=gramCoordinateRecordOn base q V hsq e hlq)
    (hbits : gramCoordinateTreeOrientationOn base p W hsp
        (gramCoordinateRecordOn base p W hsp e hlp)=
      gramCoordinateTreeOrientationOn base q V hsq (gramCoordinateRecordOn base q V hsq e hlq)) :
    p.coordinate=q.coordinate := by
  apply gramCoordinate_eq_of_common_record_orientation base p q W V hsp hsq
    (gramCoordinateRecordOn base p W hsp e hlp)
  · exact gramCoordinateRecordOn_rel_iff base p W hsp e hlp
  · intro a b
    rw [hrecord]
    exact gramCoordinateRecordOn_rel_iff base q V hsq e hlq a b
  · rw [hrecord]
    rw [hrecord] at hbits
    exact hbits

end EllipsoidFitting.Graph.CompressedLiftGram
