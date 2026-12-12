import graph.vertical.root.pair.free.squeeze_primitive_mass
import graph.offdiag.gram.leading.interval
import graph.offdiag.gram.pattern_eq_segment_metadata

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_raw`: Direct original-slot charts for linear mixed Gram intervals. These charts use the actual upper word length and its two original positions, so nested and overlapping charts require no lower-length cast
- `interval_nested_raw`: Direct mixed interval charts commute with genuine nested original Gram restrictions. Both raw restrictions retain the same original mates; no generated-kernel or leading premise is needed for this geo
- `interval_pattern`: Genuine generated interval minima directly in an actual mixed word. Only original mate closure is tested. Coordinate distinctness is inherited from actual admissible labels, and a zero computed defici
- `interval_cover`: Exact original-slot coverage by overlapping mixed Gram intervals. A union inherits mate closure from the literal two pieces, without a sample or generated-kernel premise.
- `interval_graft_chart`: Direct original-position interval charts agree with the genuine lower-word graft charts. Length casts act only on original local slots; all original upper factor colors and mates agree literally.
- `interval_graft_deficit`: The direct original-position leading test is the same genuine test used by the checked actual interval eraser. No raw or kernel agreement is assumed: the previous original-slot chart equality supplies
- `interval_hereditary`: Leading heredity for actual mixed-word intervals. Both sites refer directly to original mixed slots; the inner raw word is proved to be the literal nested restriction of the outer raw word.
- `interval_merge`: Overlapping leading intervals in a genuine mixed word merge. Direct original-slot charts supply the whole union matching. The proof transfers its two actual restrictions into the pure overlap theorem,
-/

/-! ## `interval_raw` -/

section

/-! Direct original-slot charts for linear mixed Gram intervals. These
charts use the actual upper word length and its two original positions,
so nested and overlapping charts require no lower-length casts. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}

 omit [Fintype B] in
 theorem start_add_length (I : LinearSite l) : I.start+I.length=I.stop := by
  have h := I.2.property
  dsimp [LinearSite.start,LinearSite.stop,LinearSite.length]
  omega

 def factor (I : LinearSite l) (x : GramTraceFactor I.length) : ProductFactor τ l :=
  ⟨I.1,Sum.inr (⟨I.start+x.1.val,by
    have h := I.2.val.2.isLt
    have hx := x.1.isLt
    have he := start_add_length I
    change I.stop < l I.1+1 at h
    omega⟩,x.2)⟩

 def slot (I : LinearSite l) (x : GramWickSlot I.length) : GlobalSlots (productDegree τ k l) :=
  ⟨factor τ I x.1,⟨0,by change 0 < 1;omega⟩⟩

 omit [Fintype B] in
 theorem factor_injective (I : LinearSite l) : Function.Injective (factor τ I) := by
  intro x y h
  have hh := Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  apply Prod.ext
  · apply Fin.ext
    have hv := congrArg (fun z : GramTraceFactor (l I.1) => z.1.val) hh
    change I.start+x.1.val=I.start+y.1.val at hv
    omega
  · exact congrArg (fun z : GramTraceFactor (l I.1) => z.2) hh

 omit [Fintype B] in
 theorem slot_injective (I : LinearSite l) : Function.Injective (slot τ k I) := by
  intro x y h
  apply Sigma.ext (factor_injective τ I (congrArg Sigma.fst h))
  exact heq_of_eq (Subsingleton.elim _ _)

 def Closed (I : LinearSite l) (P : RawPairing τ k l) : Prop :=
  ∀ z : GramWickSlot I.length,∃ w : GramWickSlot I.length,slot τ k I w=P.val (slot τ k I z)

noncomputable def mate (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P)
    (z : GramWickSlot I.length) : GramWickSlot I.length := Classical.choose (h z)

 omit [Fintype B] in
 theorem mate_original (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P)
    (z : GramWickSlot I.length) : slot τ k I (mate τ k I P h z)=P.val (slot τ k I z) :=
  Classical.choose_spec (h z)

 omit [Fintype B] in
 theorem mate_involutive (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P) :
    Function.Involutive (mate τ k I P h) := by
  intro z
  apply slot_injective τ k I
  rw [mate_original,mate_original,P.property.1]

noncomputable def raw (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P) :
    GramRawPairing I.length := by
  let f := mate τ k I P h
  have hf : Function.Involutive f := mate_involutive τ k I P h
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hcolor
  have hh := congrArg (factor τ I) hcolor
  change (slot τ k I (f z)).1=(slot τ k I z).1 at hh
  rw [mate_original] at hh
  exact P.property.2 _ hh

 omit [Fintype B] in
 theorem raw_original (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P)
    (z : GramWickSlot I.length) : slot τ k I ((raw τ k I P h).val z)=P.val (slot τ k I z) :=
  mate_original τ k I P h z

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_nested_raw` -/

section

/-! Direct mixed interval charts commute with genuine nested original
Gram restrictions. Both raw restrictions retain the same original mates;
no generated-kernel or leading premise is needed for this geometry. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram OriginalEstimatesProof
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {l : B → ℕ}

 def subsite (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) : LinearSite l :=
  ⟨I.1,⟨(⟨I.start+a.val,by
    have hs := I.2.val.2.isLt
    have he := start_add_length I
    have hz := z.isLt
    change I.stop < l I.1+1 at hs
    omega⟩,⟨I.start+z.val,by
    have hs := I.2.val.2.isLt
    have he := start_add_length I
    have hz := z.isLt
    change I.stop < l I.1+1 at hs
    omega⟩),by dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem subsite_start (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).start=I.start+a.val := rfl

 omit [Fintype B] in
 theorem subsite_stop (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).stop=I.start+z.val := rfl

 omit [Fintype B] in
 theorem subsite_length (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).length=z.val-a.val := by
  change (I.start+z.val)-(I.start+a.val)=z.val-a.val
  omega

 def subsitePureStart (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    Fin I.length := ⟨a.val,by have hz := z.isLt;omega⟩

 omit [Fintype B] in
 theorem subsite_length_le (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsite I a z haz).length ≤ I.length := by
  rw [subsite_length]
  have hz := z.isLt
  omega

 omit [Fintype B] in
 theorem subsite_bound (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val) :
    (subsitePureStart I a z haz).val+(subsite I a z haz).length ≤ I.length := by
  rw [subsite_length]
  change a.val+(z.val-a.val) ≤ I.length
  have hz := z.isLt
  omega

 omit [Fintype B] in
 theorem slot_subsite (τ : B → FramedShape) (k : B → Fin 3)
    (I : LinearSite l) (a z : Fin (I.length+1)) (haz : a.val < z.val)
    (w : GramWickSlot (subsite I a z haz).length) :
    slot τ k I (gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz)
      (subsite_length_le I a z haz) w)=slot τ k (subsite I a z haz) w := by
  apply Sigma.ext
  · apply congrArg (fun f : Factor (τ I.1) (l I.1) => (⟨I.1,f⟩ : ProductFactor τ l))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have hb := subsite_bound I a z haz
      have hw := w.1.1.isLt
      have hlt : a.val+w.1.1.val < I.length := by
        change a.val+(subsite I a z haz).length ≤ I.length at hb
        omega
      change I.start+(a.val+w.1.1.val)%I.length=(I.start+a.val)+w.1.1.val
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · rfl
  · rfl

section Raw
variable (τ : B → FramedShape) (k : B → Fin 3) (I : LinearSite l)
  (a z : Fin (I.length+1)) (haz : a.val < z.val) (P : RawPairing τ k l)
  (hI : Closed τ k I P) (hJ : Closed τ k (subsite I a z haz) P)

 omit [Fintype B] in
 theorem raw_subsite_mate (w : GramWickSlot (subsite I a z haz).length) :
    (raw τ k I P hI).val
      (gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz) (subsite_length_le I a z haz) w)=
    gramLocalCyclicSlot I.length_pos (subsitePureStart I a z haz) (subsite_length_le I a z haz)
      ((raw τ k (subsite I a z haz) P hJ).val w) := by
  apply slot_injective τ k I
  rw [raw_original,slot_subsite,slot_subsite,raw_original]

include hJ in
 omit [Fintype B] in
 theorem closed_subsite_pure : GramLocalIntervalMateClosed I.length_pos
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) (raw τ k I P hI) := by
  intro w hw
  obtain ⟨v,rfl⟩ := (gramLocalCyclicSlot_range_iff I.length_pos
    (subsitePureStart I a z haz) (subsite_length_le I a z haz) w).mpr hw
  rw [raw_subsite_mate τ k I a z haz P hI hJ]
  exact Finset.mem_image.mpr ⟨((raw τ k (subsite I a z haz) P hJ).val v).1.1,
    Finset.mem_univ _,rfl⟩

 omit [Fintype B] in
 theorem raw_subsite : gramLocalClosedRawPairing I.length_pos (subsitePureStart I a z haz)
    (subsite_length_le I a z haz) (raw τ k I P hI)
      (closed_subsite_pure τ k I a z haz P hI hJ)=raw τ k (subsite I a z haz) P hJ := by
  apply Wick.Pairing.ext
  intro w
  apply gramLocalCyclicSlot_injective I.length_pos (subsitePureStart I a z haz)
    (subsite_length_le I a z haz)
  rw [gramLocalClosedRawPairing_original,raw_subsite_mate τ k I a z haz P hI hJ]
end Raw
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_pattern` -/

section

/-! Genuine generated interval minima directly in an actual mixed word.
Only original mate closure is tested. Coordinate distinctness is inherited
from actual admissible labels, and a zero computed deficit derives the
literal global endpoint join through original opened mate paths. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}

 def edge (I : LinearSite l) (i : Fin I.length) : Fin (l I.1) :=
  ⟨I.start+i.val,by
    have h := I.2.val.2.isLt
    have hi := i.isLt
    have he := start_add_length I
    change I.stop < l I.1+1 at h
    omega⟩

 def circle (I : LinearSite l) (c : GramCoordinateOccurrence I.length) : PhysicalCircle τ l :=
  Sum.inr (Sum.inr ⟨I.1,edge I c.1,c.2⟩)

 def row (I : LinearSite l) (i : Fin (I.length+1)) : PhysicalRow τ l :=
  Sum.inr ⟨I.1,⟨I.start+i.val,by
    have h := I.2.val.2.isLt
    have hi := i.isLt
    have he := start_add_length I
    change I.stop < l I.1+1 at h
    omega⟩⟩

 omit [Fintype B] in
 theorem factor_circle (I : LinearSite l) (x : GramTraceFactor I.length) :
    factorCircle τ l (factor τ I x)=circle τ I (gramFactorCoordinate x) := by
  rcases x with ⟨i,u⟩
  fin_cases u <;> norm_num [factorCircle,factor,circle,gramFactorCoordinate,edge]

 omit [Fintype B] in
 theorem factor_row (I : LinearSite l) (x : GramTraceFactor I.length) :
    factorRow τ l (factor τ I x)=row τ I (gramFactorOpenedSample x) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · rfl
  · rfl
  · apply congrArg Sum.inr
    apply congrArg (fun a : Fin (l I.1+1) => (⟨I.1,a⟩ : WalkRows l))
    apply Fin.ext
    change I.start+i.val+1=I.start+(i.val+1)
    omega
  · apply congrArg Sum.inr
    apply congrArg (fun a : Fin (l I.1+1) => (⟨I.1,a⟩ : WalkRows l))
    apply Fin.ext
    change I.start+i.val+1=I.start+(i.val+1)
    omega

 omit [Fintype B] in
 theorem coordinate_le (next : B → B) (I : LinearSite l) (P : RawPairing τ k l)
    (h : Closed τ k I P) : gramCoordinateSetoid (raw τ k I P h) ≤
      Setoid.comap (circle τ I) (generatedCircleSetoid τ k l next P) := by
  apply Setoid.eqvGen_le
  intro a b hab
  cases hab with
  | mate z =>
    have hh := generatedCircleSetoid_mate τ k l next P (slot τ k I z)
    rw [←raw_original τ k I P h z] at hh
    change (generatedCircleSetoid τ k l next P).r
      (factorCircle τ l (factor τ I ((raw τ k I P h).val z).1))
      (factorCircle τ l (factor τ I z.1)) at hh
    rw [factor_circle,factor_circle] at hh
    exact hh

 omit [Fintype B] in
 theorem opened_le (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P) :
    gramOpenedSampleSetoid (raw τ k I P h) ≤
      Setoid.comap (row τ I) (generatedRowSetoid τ k l P) := by
  apply Setoid.eqvGen_le
  intro a b hab
  cases hab with
  | mate z =>
    have hh := generatedRowSetoid_mate τ k l P (slot τ k I z)
    rw [←raw_original τ k I P h z] at hh
    change (generatedRowSetoid τ k l P).r
      (factorRow τ l (factor τ I ((raw τ k I P h).val z).1))
      (factorRow τ l (factor τ I z.1)) at hh
    rw [factor_row,factor_row] at hh
    exact hh

noncomputable def pattern (next : B → B) {d m : ℕ} (I : LinearSite l)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (h : Closed τ k I P) : GramWickPattern I.length where
  sample := gramSampleSetoid (raw τ k I P h)
  coordinate := gramCoordinateSetoid (raw τ k I P h)
  coordinate_distinct i hi := by
    have hg := coordinate_le τ k next I P h hi
    have he := congrArg X.toGenerated.circle (Quotient.sound hg)
    exact X.toGenerated.gram_distinct I.1 (edge I i) he

noncomputable def pairing (next : B → B) {d m : ℕ} (I : LinearSite l)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (h : Closed τ k I P) : GramPatternPairing (pattern τ k next I P X h) := by
  refine ⟨raw τ k I P h,?_⟩
  intro z
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate z))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z))

 omit [Fintype B] in
 theorem minimal (next : B → B) {d m : ℕ} (I : LinearSite l)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (h : Closed τ k I P) : gramMinimalPattern (pairing τ k next I P X h)=pattern τ k next I P X h :=
  GramWickPattern.ext rfl rfl

 omit [Fintype B] in
 theorem leading_boundary (next : B → B) {d m : ℕ} (I : LinearSite l)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (h : Closed τ k I P) (hδ : gramDimensionDeficit (pattern τ k next I P X h)=0) :
    (generatedRowSetoid τ k l P).r (row τ I 0) (row τ I (Fin.last I.length)) :=
  opened_le τ k I P h (gramOpenedSample_root_connected_of_zero_deficit
    (pattern τ k next I P X h) (pairing τ k next I P X h) I.length_pos hδ)

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_cover` -/

section

/-! Exact original-slot coverage by overlapping mixed Gram intervals.
A union inherits mate closure from the literal two pieces, without a
sample or generated-kernel premise. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}

 def gramSlot (b : B) (e : Fin (l b)) (u : Fin 4) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨b,Sum.inr (e,u)⟩,⟨0,by change 0 < 1;omega⟩⟩

 def On (I : LinearSite l) (z : GlobalSlots (productDegree τ k l)) : Prop :=
  ∃ w : GramWickSlot I.length,slot τ k I w=z

 omit [Fintype B] in
 theorem on_iff (I : LinearSite l) (z : GlobalSlots (productDegree τ k l)) :
    On τ k I z ↔ ∃ (e : Fin (l I.1)) (u : Fin 4),gramSlot τ k I.1 e u=z ∧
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
    · apply congrArg (fun f : Factor (τ I.1) (l I.1) => (⟨I.1,f⟩ : ProductFactor τ l))
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change I.start+(e.val-I.start)=e.val
        omega
      · rfl
    · rfl

 omit [Fintype B] in
 theorem Closed.on (I : LinearSite l) (P : RawPairing τ k l) (h : Closed τ k I P)
    {z : GlobalSlots (productDegree τ k l)} (hz : On τ k I z) : On τ k I (P.val z) := by
  obtain ⟨w,rfl⟩ := hz
  exact h w

 omit [Fintype B] in
 theorem on_cover (I : LinearSite l) (r N : Fin (I.length+1)) (hrN : r.val ≤ N.val)
    (hN : 0 < N.val) (hr : r.val < I.length)
    (z : GlobalSlots (productDegree τ k l)) : On τ k I z ↔
      On τ k (subsite I 0 N hN) z ∨
      On τ k (subsite I r (Fin.last I.length) hr) z := by
  constructor
  · intro hz
    obtain ⟨e,u,he,hs,ht⟩ := (on_iff τ k I z).mp hz
    by_cases hleft : e.val < I.start+N.val
    · left
      apply (on_iff τ k (subsite I 0 N hN) z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+0 ≤ e.val
        omega
      · exact hleft
    · right
      apply (on_iff τ k (subsite I r (Fin.last I.length) hr) z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+r.val ≤ e.val
        omega
      · change e.val < I.start+I.length
        rw [start_add_length]
        exact ht
  · intro hz
    rcases hz with hz|hz
    · obtain ⟨e,u,he,hs,ht⟩ := (on_iff τ k (subsite I 0 N hN) z).mp hz
      apply (on_iff τ k I z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+0 ≤ e.val at hs
        omega
      · change e.val < I.start+N.val at ht
        have hlast := N.isLt
        have hlen := start_add_length I
        omega
    · obtain ⟨e,u,he,hs,ht⟩ :=
        (on_iff τ k (subsite I r (Fin.last I.length) hr) z).mp hz
      apply (on_iff τ k I z).mpr
      refine ⟨e,u,he,?_,?_⟩
      · change I.start+r.val ≤ e.val at hs
        omega
      · change e.val < I.start+I.length at ht
        rwa [start_add_length] at ht

 omit [Fintype B] in
 theorem closed_cover (I : LinearSite l) (r N : Fin (I.length+1)) (hrN : r.val ≤ N.val)
    (hN : 0 < N.val) (hr : r.val < I.length) (P : RawPairing τ k l)
    (hfirst : Closed τ k (subsite I 0 N hN) P)
    (hsecond : Closed τ k (subsite I r (Fin.last I.length) hr) P) : Closed τ k I P := by
  intro w
  have hw := (on_cover τ k I r N hrN hN hr (slot τ k I w)).mp ⟨w,rfl⟩
  apply (on_cover τ k I r N hrN hN hr _).mpr
  exact hw.elim (fun h => Or.inl (hfirst.on τ k _ P h))
    (fun h => Or.inr (hsecond.on τ k _ P h))

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_graft_chart` -/

section

/-! Direct original-position interval charts agree with the genuine
lower-word graft charts. Length casts act only on original local slots;
all original upper factor colors and mates agree literally. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {t : ℕ}

omit [Fintype B] in
noncomputable def graftSite (l : B → ℕ) (b : B) (p : Fin (l b+1)) (ht : 0 < t) :
    LinearSite (growLength l b t) :=
  ⟨b,⟨(⟨p.val,by rw [growLength_same];have hp := p.isLt;omega⟩,
    ⟨p.val+t,by rw [growLength_same];have hp := p.isLt;omega⟩),by dsimp;omega⟩⟩

 omit [Fintype B] in
 theorem graftSite_length (l : B → ℕ) (b : B) (p : Fin (l b+1)) (ht : 0 < t) :
    (graftSite l b p ht).length=t := by
  change (p.val+t)-p.val=t
  omega

omit [Fintype B] in
private theorem originalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

 omit [Fintype B] in
 theorem graftSite_slot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (ht : 0 < t) (w : GramWickSlot (graftSite l b p ht).length) :
    slot τ k (graftSite l b p ht) w=
      slotEquiv (t:=t) τ k l b p (Sum.inr (gramWickSlotLengthCast (graftSite_length l b p ht) w)) := by
  apply originalSlot_ext
  · rw [slotEquiv_new_factor,factorEquiv_new_literal]
    apply congrArg (fun f : Factor (τ b) (growLength l b t b) => (⟨b,f⟩ : ProductFactor τ (growLength l b t)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change p.val+w.1.1.val=p.val+(gramWickSlotLengthCast (graftSite_length l b p ht) w).1.1.val
      rw [gramWickSlotLengthCast_edge_val]
    · exact (gramWickSlotLengthCast_port (graftSite_length l b p ht) w).symm
  · rw [slotEquiv_new_ordinal]
    change 0=(gramWickSlotLengthCast (graftSite_length l b p ht) w).2.val
    have h := (gramWickSlotLengthCast (graftSite_length l b p ht) w).2.isLt
    change _ < 1 at h
    omega

 omit [Fintype B] in
 theorem graftSite_closed_iff (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (ht : 0 < t) (Q : RawPairing τ k (growLength l b t)) :
    Closed τ k (graftSite l b p ht) Q ↔ IntervalMateClosed τ k l b p Q := by
  let E := gramWickSlotLengthCast (graftSite_length l b p ht)
  constructor
  · intro h z
    obtain ⟨w,rfl⟩ := E.surjective z
    obtain ⟨v,hv⟩ := h w
    refine ⟨E v,?_⟩
    exact (graftSite_slot τ k l b p ht v).symm.trans
      (hv.trans (congrArg Q.val (graftSite_slot τ k l b p ht w)))
  · intro h w
    obtain ⟨v,hv⟩ := h (E w)
    refine ⟨E.symm v,?_⟩
    calc
      slot τ k (graftSite l b p ht) (E.symm v)=slotEquiv (t:=t) τ k l b p (Sum.inr v) := by
        have hs := graftSite_slot τ k l b p ht (E.symm v)
        change slot τ k (graftSite l b p ht) (E.symm v)=slotEquiv (t:=t) τ k l b p (Sum.inr (E (E.symm v))) at hs
        rw [E.apply_symm_apply] at hs
        exact hs
      _=Q.val (slotEquiv (t:=t) τ k l b p (Sum.inr (E w))) := hv
      _=Q.val (slot τ k (graftSite l b p ht) w) := congrArg Q.val (graftSite_slot τ k l b p ht w).symm

 omit [Fintype B] in
 theorem graftSite_raw (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (ht : 0 < t) (Q : RawPairing τ k (growLength l b t))
    (h : Closed τ k (graftSite l b p ht) Q) :
    gramRawLengthCast (graftSite_length l b p ht) (raw τ k (graftSite l b p ht) Q h)=
      intervalLocalRaw τ k l b p Q ((graftSite_closed_iff τ k l b p ht Q).mp h) := by
  let E := gramWickSlotLengthCast (graftSite_length l b p ht)
  have hinj : Function.Injective (fun z : GramWickSlot t => slotEquiv (t:=t) τ k l b p (Sum.inr z)) := by
    intro z w hz
    exact Sum.inr.inj ((slotEquiv (t:=t) τ k l b p).injective hz)
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := E.surjective z
  apply hinj
  dsimp only
  rw [gramRawLengthCast_mate]
  change slotEquiv (t:=t) τ k l b p (Sum.inr (E ((raw τ k (graftSite l b p ht) Q h).val w)))=
    slotEquiv (t:=t) τ k l b p (Sum.inr
      ((intervalLocalRaw τ k l b p Q ((graftSite_closed_iff τ k l b p ht Q).mp h)).val (E w)))
  calc
    _=slot τ k (graftSite l b p ht) ((raw τ k (graftSite l b p ht) Q h).val w) :=
      (graftSite_slot τ k l b p ht _).symm
    _=Q.val (slot τ k (graftSite l b p ht) w) := raw_original τ k (graftSite l b p ht) Q h w
    _=Q.val (slotEquiv (t:=t) τ k l b p (Sum.inr (E w))) :=
      congrArg Q.val (graftSite_slot τ k l b p ht w)
    _=_ := (intervalLocalMate_spec τ k l b p Q ((graftSite_closed_iff τ k l b p ht Q).mp h) (E w)).symm

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_graft_deficit` -/

section

/-! The direct original-position leading test is the same genuine test
used by the checked actual interval eraser. No raw or kernel agreement is
assumed: the previous original-slot chart equality supplies it. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
variable {t d m : ℕ}

 omit [Fintype B] in
 theorem graftSite_deficit (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (ht : 0 < t)
    (Q : RawPairing τ k (growLength l b t))
    (X : SameRawNumericLabels τ k (growLength l b t) next Q d m)
    (h : Closed τ k (graftSite l b p ht) Q) :
    gramDimensionDeficit (pattern τ k next (graftSite l b p ht) Q X h)=
      gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X
        ((graftSite_closed_iff τ k l b p ht Q).mp h)).1 := by
  let C := closedIntervalLocalConfiguration τ k l next b p Q X
    ((graftSite_closed_iff τ k l b p ht Q).mp h)
  have hr : HEq (raw τ k (graftSite l b p ht) Q h) (gramMinimalConfigurationRaw C) :=
    (gramRawLengthCast_heq (graftSite_length l b p ht) _).trans
      (heq_of_eq (graftSite_raw τ k l b p ht Q h))
  exact gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern τ k next (graftSite l b p ht) Q X h) C.1
    (pairing τ k next (graftSite l b p ht) Q X h) C.2.val
    (minimal τ k next (graftSite l b p ht) Q X h) C.2.property
    (graftSite_length l b p ht) hr

 theorem graftSite_not_reduced (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (ht : 0 < t)
    (Q : RawPairing τ k (growLength l b t))
    (X : SameRawNumericLabels τ k (growLength l b t) next Q d m)
    (h : Closed τ k (graftSite l b p ht) Q)
    (hδ : gramDimensionDeficit (pattern τ k next (graftSite l b p ht) Q X h)=0) :
    ¬ProtectedFreePruning.Reduced τ k next
      (⟨Q,X⟩ : ProtectedFreeEar.Word τ k next d m (growLength l b t)) := by
  intro hr
  exact terminal_closedInterval_not_zero_deficit τ k l next b p Q X
    ((graftSite_closed_iff τ k l b p ht Q).mp h) ht hr
    ((graftSite_deficit τ k l next b p ht Q X h).symm.trans hδ)

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_hereditary` -/

section

/-! Leading heredity for actual mixed-word intervals. Both sites refer
directly to original mixed slots; the inner raw word is proved to be the
literal nested restriction of the outer raw word. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval

 omit [Fintype B] in
 theorem leading_subsite (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (I : LinearSite l) (a z : Fin (I.length+1))
    (haz : a.val < z.val) (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (hI : Closed τ k I P) (hJ : Closed τ k (subsite I a z haz) P)
    (hδ : gramDimensionDeficit (pattern τ k next I P X hI)=0) :
    gramDimensionDeficit (pattern τ k next (subsite I a z haz) P X hJ)=0 := by
  let L := pairing τ k next I P X hI
  have hc : GramLocalIntervalMateClosed I.length_pos (subsitePureStart I a z haz)
      (subsite_length_le I a z haz) L.val := closed_subsite_pure τ k I a z haz P hI hJ
  have hr := raw_subsite τ k I a z haz P hI hJ
  have hp : gramLocalGeneratedIntervalPattern (pattern τ k next I P X hI) L I.length_pos
      (subsitePureStart I a z haz) (subsite_length_le I a z haz) hc=
      pattern τ k next (subsite I a z haz) P X hJ := by
    apply GramWickPattern.ext
    · change gramSampleSetoid (gramLocalClosedRawPairing I.length_pos
        (subsitePureStart I a z haz) (subsite_length_le I a z haz) (raw τ k I P hI) hc)=
          gramSampleSetoid (raw τ k (subsite I a z haz) P hJ)
      rw [hr]
    · change gramCoordinateSetoid (gramLocalClosedRawPairing I.length_pos
        (subsitePureStart I a z haz) (subsite_length_le I a z haz) (raw τ k I P hI) hc)=
          gramCoordinateSetoid (raw τ k (subsite I a z haz) P hJ)
      rw [hr]
  rw [←hp]
  exact gramLeadingClosedInterval_generated_deficit (pattern τ k next I P X hI) L I.length_pos
    hδ (subsitePureStart I a z haz) (subsite_length_le I a z haz)
    (subsite I a z haz).length_pos hc

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_merge` -/

section

/-! Overlapping leading intervals in a genuine mixed word merge. Direct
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
 theorem leading_cover (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (I : LinearSite l) (r N : Fin (I.length+1))
    (hr0 : 0 < r.val) (hrN : r.val < N.val) (hN : 0 < N.val) (hr : r.val < I.length)
    (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
    (hfirst : Closed τ k (subsite I 0 N hN) P)
    (hsecond : Closed τ k (subsite I r (Fin.last I.length) hr) P)
    (hδfirst : gramDimensionDeficit (pattern τ k next (subsite I 0 N hN) P X hfirst)=0)
    (hδsecond : gramDimensionDeficit
      (pattern τ k next (subsite I r (Fin.last I.length) hr) P X hsecond)=0) :
    gramDimensionDeficit (pattern τ k next I P X
      (closed_cover τ k I r N (Nat.le_of_lt hrN) hN hr P hfirst hsecond))=0 := by
  let hU := closed_cover τ k I r N (Nat.le_of_lt hrN) hN hr P hfirst hsecond
  let U := pattern τ k next I P X hU
  let W := pairing τ k next I P X hU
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
  have hA0 := closed_subsite_pure τ k I 0 N hN P hU hfirst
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
    (subsitePureStart I 0 N hN) a (subsite_length_le I 0 N hN) (raw τ k I P hU)
    (closed_subsite_pure τ k I 0 N hN P hU hfirst) hA0 hAstart).symm.trans
      (raw_subsite τ k I 0 N hN P hU hfirst)
  have hrawC := (gramLocalClosedRawPairing_start_congr I.length_pos
    (subsitePureStart I r (Fin.last I.length) hr) (gramChronologicalEdgeAt I.length_pos a r.val)
    (subsite_length_le I r (Fin.last I.length) hr) (raw τ k I P hU)
    (closed_subsite_pure τ k I r (Fin.last I.length) hr P hU hsecond) hC0 hCstart).symm.trans
      (raw_subsite τ k I r (Fin.last I.length) hr P hU hsecond)
  have hAP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos a hAlen
    (subsite_length_le I 0 N hN) hNle W.val hA0 hAN
  have hCP := gramLocalClosedRawPairing_heq_of_length_eq I.length_pos
    (gramChronologicalEdgeAt I.length_pos a r.val) hClen
    (subsite_length_le I r (Fin.last I.length) hr) (Nat.sub_le I.length r.val) W.val hC0 hCN
  have hδA : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)=0 := by
    have he := gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern τ k next (subsite I 0 N hN) P X hfirst)
      (gramLocalGeneratedIntervalPattern U W I.length_pos a hNle hAN)
      (pairing τ k next (subsite I 0 N hN) P X hfirst)
      (gramLocalGeneratedIntervalPairing U W I.length_pos a hNle hAN)
      (minimal τ k next (subsite I 0 N hN) P X hfirst)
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
  have hz := gramLocalGeneratedInterval_overlap_zero_deficit U W I.length_pos a hNle
    hr0 hrN hNle (Nat.le_refl I.length) hAN hCN hfull hδA hδC
  rw [gramLocalGeneratedInterval_full_deficit U W (minimal τ k next I P X hU)
    I.length_pos a hfull] at hz
  exact hz

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
