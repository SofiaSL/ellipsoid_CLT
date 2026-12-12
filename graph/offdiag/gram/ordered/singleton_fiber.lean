import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.ordered.gap_mp_series
import graph.offdiag.gram.ordered.leading

/-!
# Singleton fiber

This module collects the following parts, each in its own section:

- `gap_decoder`: Independent gap records reconstruct genuine original raw words
- `gap_prepend`: Prepending the genuine first complete unit to an independent gap
- `singleton_fiber`: Literal sample fibers recover the end of a fresh decoration
-/

/-! ## `gap_decoder` -/

section

/-! # Independent gap records reconstruct genuine original raw words

The final M-corner is grafted before the next old outgoing edge. Its
ordered unit list is then inserted after the selected old edge, in the
prescribed order. The retained root and prefix charts supply all addresses.
The resulting generated minimum has the exact total original length and
finite weight, and retains the exterior's actual numeric deficit.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 noncomputable def gramOrderedGapInsert {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) :
    GramMinimalConfiguration (q+n) :=
  let R := gramOrderedTreeInsert hq (nextIndex i) (n-C.1.val) C.2.2 Q
  gramMinimalConfigurationLengthEquiv (by have hc:=C.1.isLt;omega :
    (q+(n-C.1.val))+C.1.val=q+n)
    (gramOrderedUnitListInsert C.1.val (by omega)
      (Fin.castLE (by omega : q≤ q+(n-C.1.val)) i) C.2.1 R)

 theorem gramOrderedGapInsert_weight {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedGapInsert hq i n C Q) d m =
      gramIndependentGapDecorationWeight n d m C * gramMinimalColorWeight Q d m := by
  rw [gramOrderedGapInsert,gramMinimalConfigurationLengthEquiv_weight,
    gramOrderedUnitListInsert_weight,gramOrderedTreeInsert_weight]
  unfold gramIndependentGapDecorationWeight
  ring

 theorem gramOrderedGapInsert_deficit {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedGapInsert hq i n C Q).1=gramDimensionDeficit Q.1 := by
  rw [gramOrderedGapInsert,gramMinimalConfigurationLengthEquiv_deficit,
    gramOrderedUnitListInsert_deficit,gramOrderedTreeInsert_deficit]

 theorem gramOrderedGapInsert_signed_weight {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (d m : ℕ) (f : ℤ→ℝ) :
    f (gramDimensionDeficit (gramOrderedGapInsert hq i n C Q).1)*
      gramMinimalColorWeight (gramOrderedGapInsert hq i n C Q) d m =
      gramIndependentGapDecorationWeight n d m C *
        (f (gramDimensionDeficit Q.1)*gramMinimalColorWeight Q d m) := by
  rw [gramOrderedGapInsert_deficit,gramOrderedGapInsert_weight]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_prepend` -/

section

/-! # Prepending the genuine first complete unit to an independent gap

These are operations on the actual independent finite records. Their
decoders agree on every original mate, by the defining chronological
list recursion and harmless equality transports of trace lengths.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramOrderedUnitListLengthEquiv {s t : ℕ} (h : s=t) :
    GramOrderedOffcoreUnitList s ≃ GramOrderedOffcoreUnitList t :=
  Equiv.cast (congrArg GramOrderedOffcoreUnitList h)

 def gramRootedLeadingWordLengthEquiv {s t : ℕ} (h : s=t) :
    GramRootedLeadingWord s ≃ GramRootedLeadingWord t :=
  Equiv.cast (congrArg GramRootedLeadingWord h)

 theorem gramOrderedUnitInsert_parent_transport {q r : ℕ} (hq : 0< q) (hr : 0< r)
    (hlen : q=r) (i : Fin q) (j : Fin r) (hij : i.val=j.val)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q) :
    gramMinimalConfigurationLengthEquiv (congrArg (fun x=>x+n) hlen)
      (gramOrderedUnitInsert hq i n C Q)=
      gramOrderedUnitInsert hr j n C (gramMinimalConfigurationLengthEquiv hlen Q) := by
  subst r
  have he : i=j := Fin.ext hij
  subst j
  rfl

 theorem gramOrderedGapInsert_parent_transport {q r : ℕ} (hq : 0< q) (hr : 0< r)
    (hlen : q=r) (i : Fin q) (j : Fin r) (hij : i.val=j.val)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) :
    gramMinimalConfigurationLengthEquiv (congrArg (fun x=>x+n) hlen)
      (gramOrderedGapInsert hq i n C Q)=
      gramOrderedGapInsert hr j n C (gramMinimalConfigurationLengthEquiv hlen Q) := by
  subst r
  have he : i=j := Fin.ext hij
  subst j
  rfl

 theorem gramOrderedUnitListInsert_length_transport {s t : ℕ} (h : s=t)
    {q : ℕ} (hq : 0< q) (i : Fin q) (L : GramOrderedOffcoreUnitList s)
    (Q : GramMinimalConfiguration q) :
    gramOrderedUnitListInsert t hq i (gramOrderedUnitListLengthEquiv h L) Q=
      gramMinimalConfigurationLengthEquiv (congrArg (fun x=>q+x) h)
        (gramOrderedUnitListInsert s hq i L Q) := by
  subst t;rfl

 theorem gramOrderedTreeInsert_length_transport {s t : ℕ} (h : s=t)
    {q : ℕ} (hq : 0< q) (i : Fin q) (P : GramRootedLeadingWord s)
    (Q : GramMinimalConfiguration q) :
    gramOrderedTreeInsert hq i t (gramRootedLeadingWordLengthEquiv h P) Q=
      gramMinimalConfigurationLengthEquiv (congrArg (fun x=>q+x) h)
        (gramOrderedTreeInsert hq i s P Q) := by
  subst t;rfl

 theorem gramOrderedUnitListInsert_parent_transport {q r : ℕ} (hq : 0< q) (hr : 0< r)
    (hlen : q=r) (i : Fin q) (j : Fin r) (hij : i.val=j.val)
    (n : ℕ) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q) :
    gramMinimalConfigurationLengthEquiv (congrArg (fun x=>x+n) hlen)
      (gramOrderedUnitListInsert n hq i C Q)=
      gramOrderedUnitListInsert n hr j C (gramMinimalConfigurationLengthEquiv hlen Q) := by
  subst r
  have he : i=j := Fin.ext hij
  subst j
  rfl

 noncomputable def gramOrderedUnitListPrepend (h t : ℕ)
    (C : GramCompleteOffcoreUnit (h+1)) (L : GramOrderedOffcoreUnitList t) :
    GramOrderedOffcoreUnitList ((h+t)+1) :=
  (gramOrderedUnitListSuccEquiv (h+t)).symm
    ⟨⟨h,by omega⟩,C,gramOrderedUnitListLengthEquiv (by omega : t=h+t-h) L⟩

 theorem gramOrderedUnitListInsert_prepend (h t : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramCompleteOffcoreUnit (h+1)) (L : GramOrderedOffcoreUnitList t)
    (Q : GramMinimalConfiguration q) :
    gramOrderedUnitListInsert ((h+t)+1) hq i (gramOrderedUnitListPrepend h t C L) Q=
      gramMinimalConfigurationLengthEquiv (by omega : (q+t)+(h+1)=q+((h+t)+1))
        (gramOrderedUnitInsert (by omega) (Fin.castLE (by omega : q≤ q+t) i)
          (h+1) C (gramOrderedUnitListInsert t hq i L Q)) := by
  let F (Z : Σ b : Fin (h+t+1),
      GramCompleteOffcoreUnit (b.val+1) × GramOrderedOffcoreUnitList (h+t-b.val)) :
      GramMinimalConfiguration (q+((h+t)+1)) :=
    gramMinimalConfigurationLengthEquiv (by have hz:=Z.1.isLt;omega :
      (q+(h+t-Z.1.val))+(Z.1.val+1)=q+((h+t)+1))
      (gramOrderedUnitInsert (by omega)
        (Fin.castLE (by omega : q≤ q+(h+t-Z.1.val)) i) (Z.1.val+1) Z.2.1
        (gramOrderedUnitListInsert (h+t-Z.1.val) hq i Z.2.2 Q))
  let Z : Σ b : Fin (h+t+1),
      GramCompleteOffcoreUnit (b.val+1) × GramOrderedOffcoreUnitList (h+t-b.val) :=
    ⟨⟨h,by omega⟩,C,gramOrderedUnitListLengthEquiv (by omega : t=h+t-h) L⟩
  have hs : gramOrderedUnitListSuccEquiv (h+t) (gramOrderedUnitListPrepend h t C L)=Z :=
    (gramOrderedUnitListSuccEquiv (h+t)).apply_symm_apply Z
  rw [gramOrderedUnitListInsert]
  change F (gramOrderedUnitListSuccEquiv (h+t) (gramOrderedUnitListPrepend h t C L))=_
  refine (congrArg F hs).trans ?_
  change gramMinimalConfigurationLengthEquiv
      (by omega : (q+(h+t-h))+(h+1)=q+((h+t)+1))
      (gramOrderedUnitInsert (by omega)
        (Fin.castLE (by omega : q≤ q+(h+t-h)) i) (h+1) C
        (gramOrderedUnitListInsert (h+t-h) hq i
          (gramOrderedUnitListLengthEquiv (by omega : t=h+t-h) L) Q))=_
  rw [gramOrderedUnitListInsert_length_transport]
  rw [←gramOrderedUnitInsert_parent_transport (q:=q+t) (r:=q+(h+t-h))
    (by omega) (by omega) (by omega)
    (Fin.castLE (by omega : q≤ q+t) i) (Fin.castLE (by omega : q≤ q+(h+t-h)) i)
    rfl (h+1) C (gramOrderedUnitListInsert t hq i L Q)]
  rw [gramMinimalConfigurationLengthEquiv_trans]

 noncomputable def gramIndependentGapPrepend (h n : ℕ)
    (U : GramCompleteOffcoreUnit (h+1)) (C : GramIndependentGapDecoration n) :
    GramIndependentGapDecoration ((h+n)+1) :=
  ⟨⟨(h+C.1.val)+1,by have hc:=C.1.isLt;omega⟩,
    gramOrderedUnitListPrepend h C.1.val U C.2.1,
    gramRootedLeadingWordLengthEquiv (by omega : n-C.1.val=((h+n)+1)-((h+C.1.val)+1)) C.2.2⟩

 theorem gramOrderedGapInsert_prepend (h n : ℕ) {q : ℕ} (hq : 0< q) (i : Fin q)
    (U : GramCompleteOffcoreUnit (h+1)) (C : GramIndependentGapDecoration n)
    (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i ((h+n)+1) (gramIndependentGapPrepend h n U C) Q=
      gramMinimalConfigurationLengthEquiv (by omega : (q+n)+(h+1)=q+((h+n)+1))
        (gramOrderedUnitInsert (by omega) (Fin.castLE (by omega : q≤ q+n) i)
          (h+1) U (gramOrderedGapInsert hq i n C Q)) := by
  let t:=C.1.val
  let w:=n-t
  let v:=((h+n)+1)-((h+t)+1)
  have hv : w=v := by dsimp [w,v,t];omega
  have hw : 0< q+w := by omega
  have hvq : 0< q+v := by omega
  let iw : Fin (q+w):=Fin.castLE (by omega : q≤ q+w) i
  let iv : Fin (q+v):=Fin.castLE (by omega : q≤ q+v) i
  let Rw:=gramOrderedTreeInsert hq (OriginalEstimatesProof.nextIndex i) w C.2.2 Q
  let Rv:=gramOrderedTreeInsert hq (OriginalEstimatesProof.nextIndex i) v
    (gramRootedLeadingWordLengthEquiv hv C.2.2) Q
  let Lw:=gramOrderedUnitListInsert t hw iw C.2.1 Rw
  let Lv:=gramOrderedUnitListInsert t hvq iv C.2.1 Rv
  have hL : Lv=gramMinimalConfigurationLengthEquiv (by omega : (q+w)+t=(q+v)+t) Lw := by
    dsimp only [Lv,Rv,Lw,Rw]
    rw [gramOrderedTreeInsert_length_transport]
    exact (gramOrderedUnitListInsert_parent_transport hw hvq
      (congrArg (fun x=>q+x) hv) iw iv rfl t C.2.1 Rw).symm
  change gramMinimalConfigurationLengthEquiv
      (by have hc:=C.1.isLt;dsimp [v,t];omega : (q+v)+((h+t)+1)=q+((h+n)+1))
      (gramOrderedUnitListInsert ((h+t)+1) hvq iv (gramOrderedUnitListPrepend h t U C.2.1) Rv)=
    gramMinimalConfigurationLengthEquiv (by omega : (q+n)+(h+1)=q+((h+n)+1))
      (gramOrderedUnitInsert (by omega) (Fin.castLE (by omega : q≤ q+n) i) (h+1) U
        (gramMinimalConfigurationLengthEquiv (by have hc:=C.1.isLt;dsimp [w,t];omega : (q+w)+t=q+n) Lw))
  rw [gramOrderedUnitListInsert_prepend,gramMinimalConfigurationLengthEquiv_trans]
  have hL' : gramOrderedUnitListInsert t hvq iv C.2.1 Rv=
      gramMinimalConfigurationLengthEquiv (by omega : (q+w)+t=(q+v)+t) Lw := hL
  rw [hL']
  rw [←gramOrderedUnitInsert_parent_transport (q:=(q+w)+t) (r:=(q+v)+t)
    (by omega) (by omega) (by omega)
    (Fin.castLE (by omega : q+w≤(q+w)+t) iw)
    (Fin.castLE (by omega : q+v≤(q+v)+t) iv) rfl (h+1) U Lw]
  rw [←gramOrderedUnitInsert_parent_transport (q:=(q+w)+t) (r:=q+n)
    (by omega) (by omega) (by have hc:=C.1.isLt;dsimp [w,t];omega)
    (Fin.castLE (by omega : q+w≤(q+w)+t) iw)
    (Fin.castLE (by omega : q≤ q+n) i) rfl (h+1) U Lw]
  simp only [gramMinimalConfigurationLengthEquiv_trans]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_fiber` -/

section

/-! # Literal sample fibers recover the end of a fresh decoration

An actual singleton exterior root cannot acquire sample positions outside
its grafted leading interval and the one retained cut. The ordered chart
therefore supplies an attained maximum original position. All relations
are generated by the original raw mate involution.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A singleton exterior contributes only its cut to the shared root
fiber. This uses the genuine generated gluing relation, not an assumed
sample quotient description. -/
theorem gramGluedSample_root_fiber_of_singleton {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hs : ∀j,(gramSampleSetoid Q).r j (⟨0,hq⟩ : Fin (k-n)) → j=⟨0,hq⟩)
    (x : Fin k)
    (hx : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r a x) :
    (∃j : Fin n,gramLocalCyclicEdge hk a hn j=x) ∨
      x=gramChronologicalEdgeAt hk a n := by
  have hh := gramGluedSampleSetoid_le_label_kernel hk a hn hn0 hq P Q hx
  change gramGluedSampleLabel hk a hn hn0 hq P Q a=
    gramGluedSampleLabel hk a hn hn0 hq P Q x at hh
  obtain ⟨y,rfl⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective x
  cases y with
  | inl j => exact Or.inl ⟨j,rfl⟩
  | inr j =>
    right
    rw [gramGluedSampleLabel_start,gramClosedIntervalEdgeEquiv_inr,
      gramGluedSampleLabel_exterior] at hh
    have hj := (sharedRoot_inl_eq_right _ _ _ _).mp hh
    have he := hs j (Quotient.exact hj.2)
    rw [he,gramClosedIntervalEdgeEquiv_inr]
    exact gramChronologicalEdgeAt_zero hk (gramChronologicalEdgeAt hk a n)

/-- The literal cut is represented without wrapping when the ordered
old position is positive. -/
theorem gramOrderedLeadingStart_cut_val {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (hi : 0 < i.val) :
    (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n).val=
      i.val+n := by
  change ((if i.val=0 then k-n else i.val)+n)%k=i.val+n
  have hlt : i.val+n < k := by have := i.isLt;omega
  rw [ite_eq_right (by omega : ¬i.val=0),Nat.mod_eq_of_lt hlt]

/-- Every position in the actual grafted singleton sample fiber is at
or before the determined last position of the inserted leading word. -/
theorem gramOrderedLeadingInsert_singleton_fiber_le {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (hi : 0 < i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (hs : ∀j,Q.1.sample.r i j → j=i) (x : Fin k)
    (hx : (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramOrderedLeadingStart hk hn hn0 hq i) x) : x.val ≤ i.val+n := by
  let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
  have hz : finCycle i (⟨0,hq⟩ : Fin (k-n))=i := by
    apply Fin.ext
    change (0+i.val)%(k-n)=i.val
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hsR : ∀j,(gramSampleSetoid (gramMinimalConfigurationRaw R)).r
      j (⟨0,hq⟩ : Fin (k-n)) → j=⟨0,hq⟩ := by
    intro j hj
    have hr := gramSampleSetoid_le R.2.val hj
    change Q.1.sample.r (finCycle i j) (finCycle i ⟨0,hq⟩) at hr
    rw [hz] at hr
    have he := hs (finCycle i j) (Q.1.sample.symm hr)
    apply (finCycle i).injective
    exact he.trans hz.symm
  change (gramSampleSetoid (gramClosedIntervalGlue hk
    (gramOrderedLeadingStart hk hn hn0 hq i) hn
    (gramMinimalConfigurationRaw P.val) (gramMinimalConfigurationRaw R))).r
      (gramOrderedLeadingStart hk hn hn0 hq i) x at hx
  have h := gramGluedSample_root_fiber_of_singleton hk
    (gramOrderedLeadingStart hk hn hn0 hq i) hn hn0 hq
    (gramMinimalConfigurationRaw P.val) (gramMinimalConfigurationRaw R) hsR x hx
  rcases h with ⟨j,hj⟩|rfl
  · rw [←hj]
    change ((if i.val=0 then k-n else i.val)+j.val)%k ≤ i.val+n
    have hlt : i.val+j.val < k := by
      have := i.isLt
      have := j.isLt
      omega
    rw [ite_eq_right (by omega : ¬i.val=0),Nat.mod_eq_of_lt hlt]
    have := j.isLt
    omega
  · rw [gramOrderedLeadingStart_cut_val hk hn hn0 hq i hi]

/-- The upper bound is attained by the actual retained outgoing edge:
the leading word connects its original first sample to its cut. -/
theorem gramOrderedLeadingInsert_singleton_fiber_max {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (hi : 0 < i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (hs : ∀j,Q.1.sample.r i j → j=i) :
    (∃x : Fin k,(gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramOrderedLeadingStart hk hn hn0 hq i) x ∧ x.val=i.val+n) ∧
    (∀x : Fin k,(gramOrderedLeadingInsert hk hn hn0 hq i P Q).1.sample.r
      (gramOrderedLeadingStart hk hn hn0 hq i) x → x.val ≤ i.val+n) := by
  constructor
  · refine ⟨gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n,?_,
      gramOrderedLeadingStart_cut_val hk hn hn0 hq i hi⟩
    let R := gramMinimalConfigurationReindex Q (finCycle i) (finCycle_nextIndex i)
    exact (gramSampleSetoid (gramMinimalConfigurationRaw
      (gramOrderedLeadingInsert hk hn hn0 hq i P Q))).symm
      (gramClosedIntervalGlue_root_connected_of_zero_deficit hk
        (gramOrderedLeadingStart hk hn hn0 hq i) hn hn0 P.val.1 P.val.2.val
        P.property (gramMinimalConfigurationRaw R))
  · intro x hx
    exact gramOrderedLeadingInsert_singleton_fiber_le hk hn hn0 hq i hi P Q hs x hx

end EllipsoidFitting.Graph.CompressedLiftGram

end
