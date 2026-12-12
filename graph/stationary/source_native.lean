import graph.stationary.source_maximal_forest_gap_arrays
import graph.vertical.root.pair.native.gap

/-!
# Source native

This module collects the following parts, each in its own section:

- `source_native_forest_retained_slots`: Literal retained source factors and original Gram positions of the stationary native array decoder. The source map is the already proved pure chronological prefix sum, not an independent address field
- `source_native_gap_inserted_slots`: The actual inserted local words act on their literal stationary original slots. Only source-free finite prefix arithmetic is reused.
- `source_native_forest_raw_rebuild`: The independently decoded native gap array computed from an actual maximal leading forest rebuilds the same original matching on every slot.
- `source_native_forest_no_leading`: Every genuine lower leading interval survives independent leading insertion with its retained original slots. Consequently the computed maximal-forest residual has no positive leading interval.
-/

/-! ## `source_native_forest_retained_slots` -/

section

/-! Literal retained source factors and original Gram positions of the
stationary native array decoder. The source map is the already proved
pure chronological prefix sum, not an independent address field. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
open VerticalRootPairGramWick.ProtectedFreeEar
variable {F C : Type} {n N : ℕ}

 theorem slotLengthEquiv_source (dgr : F → ℕ) (h : n=N) (f : F) (a : Fin (dgr f)) :
    slotLengthEquiv dgr h ⟨.inl f,a⟩=⟨.inl f,a⟩:=by cases h;rfl

 theorem slotLengthEquiv_gram (dgr : F → ℕ) (h : n=N) (e : Fin n) (u : Fin 4) :
    slotLengthEquiv dgr h (gramSlot dgr e u)=gramSlot dgr (Fin.cast h e) u:=by cases h;rfl

 theorem leadingRawOldSlots_source (dgr : F → ℕ) (n : ℕ) (p : Fin (n+1))
    (t : ℕ) (Q : GramRootedLeadingWord t) (f : F) (a : Fin (dgr f)) :
    leadingRawOldSlots dgr n p t Q ⟨.inl f,a⟩=⟨.inl f,a⟩:=by
  cases t with
  | zero=>exact slotLengthEquiv_source dgr (Nat.add_zero n).symm f a
  | succ t=>exact StationaryGramSource.slotEquiv_source dgr p f a

private theorem originalSlot_ext {dgr : F → ℕ} {N : ℕ} (z w : GlobalSlots (degree dgr N))
    (hf : z.1=w.1) (ho : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext ho
  subst b
  rfl

 theorem leadingRawOldSlots_gram (dgr : F → ℕ) (n : ℕ) (p : Fin (n+1))
    (t : ℕ) (Q : GramRootedLeadingWord t) (e : Fin n) (u : Fin 4) :
    leadingRawOldSlots dgr n p t Q (gramSlot dgr e u)=gramSlot dgr (oldEdge (t:=t) p e) u:=by
  cases t with
  | zero=>
    change slotLengthEquiv dgr (Nat.add_zero n).symm (gramSlot dgr e u)=_
    rw [slotLengthEquiv_gram]
    apply congrArg (fun a=>gramSlot dgr a u)
    apply Fin.ext
    change e.val=(if e.val < p.val then e.val else e.val+0)
    simp
  | succ t=>
    apply originalSlot_ext
    · change (StationaryGramSource.slotEquiv (t:=t+1) dgr p (.inl (gramSlot dgr e u))).1=_
      rw [StationaryGramSource.slotEquiv_old_factor]
      exact StationaryGramSource.factorEquiv_old p e u
    · rfl

 theorem leadingArrayOldSlots_source (dgr : F → ℕ) (g total n : ℕ) (hg : g ≤ n+1)
    (Q : IndependentLeadingGapArray g total) (f : F) (a : Fin (dgr f)) :
    leadingArrayOldSlots dgr g total n hg Q ⟨.inl f,a⟩=⟨.inl f,a⟩:=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact slotLengthEquiv_source dgr (Nat.add_zero n).symm f a
    | succ total=>exact Empty.elim Q
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let h:=length_comp n total Q.1.val (by have h:=Q.1.isLt;omega)
    change slotLengthEquiv dgr h
      (leadingArrayOldSlots dgr g (total-Q.1.val) (n+Q.1.val) _ Q.2.2
        (leadingRawOldSlots dgr n p Q.1.val Q.2.1 ⟨.inl f,a⟩))=⟨.inl f,a⟩
    exact (congrArg (fun z=>slotLengthEquiv dgr h
      (leadingArrayOldSlots dgr g (total-Q.1.val) (n+Q.1.val) (by omega) Q.2.2 z))
      (leadingRawOldSlots_source dgr n p Q.1.val Q.2.1 f a)).trans
        ((congrArg (slotLengthEquiv dgr h)
          (ih (total-Q.1.val) (n+Q.1.val) (by omega) Q.2.2)).trans
            (slotLengthEquiv_source dgr h f a))

 theorem leadingArrayOldSlots_gram (dgr : F → ℕ) (g total n : ℕ) (hg : g ≤ n+1)
    (Q : IndependentLeadingGapArray g total) (e : Fin n) (u : Fin 4) :
    ∃f : Fin (n+total),leadingArrayOldSlots dgr g total n hg Q (gramSlot dgr e u)=gramSlot dgr f u ∧
      f.val+1=gramOrderedGapArraySourceMap g total
        (gramRestrictedGapArrayEmbed g total (fun _=>false) Q) (e.val+1):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>
      refine ⟨Fin.cast (Nat.add_zero n).symm e,?_,rfl⟩
      exact slotLengthEquiv_gram dgr (Nat.add_zero n).symm e u
    | succ total=>exact Empty.elim Q
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let q:=Q.1.val
    let e':=oldEdge (t:=q) p e
    let hg' : g ≤ n+q+1:=by omega
    obtain ⟨f,hf,hv⟩:=ih (total-q) (n+q) hg' Q.2.2 e'
    let h:=length_comp n total q (by have h:=Q.1.isLt;dsimp [q];omega)
    refine ⟨Fin.cast h f,?_,?_⟩
    · change slotLengthEquiv dgr h
        (leadingArrayOldSlots dgr g (total-q) (n+q) hg' Q.2.2
          (leadingRawOldSlots dgr n p q Q.2.1 (gramSlot dgr e u)))=_
      exact (congrArg (fun z=>slotLengthEquiv dgr h
        (leadingArrayOldSlots dgr g (total-q) (n+q) hg' Q.2.2 z))
        (leadingRawOldSlots_gram dgr n p q Q.2.1 e u)).trans
          ((congrArg (slotLengthEquiv dgr h) hf).trans (slotLengthEquiv_gram dgr h f u))
    · have he : e'.val+1=gramSourceAfterShift g q (e.val+1):=by
        change (if e.val < g then e.val else e.val+q)+1=_
        dsimp only [gramSourceAfterShift]
        split_ifs <;> omega
      change f.val+1=gramOrderedGapArraySourceMap g (total-q)
        (gramRestrictedGapArrayEmbed g (total-q) (fun _=>false) Q.2.2)
        (gramSourceAfterShift g q (e.val+1))
      exact hv.trans (congrArg (gramOrderedGapArraySourceMap g (total-q)
        (gramRestrictedGapArrayEmbed g (total-q) (fun _=>false) Q.2.2)) he)

 theorem leadingArrayOldSlots_full_gram (dgr : F → ℕ) (n total : ℕ)
    (Q : IndependentLeadingGapArray (n+1) total) (e : Fin n) (u : Fin 4) :
    ∃f : Fin (n+total),leadingArrayOldSlots dgr (n+1) total n le_rfl Q (gramSlot dgr e u)=gramSlot dgr f u ∧
      f.val=e.val+independentLeadingGapPrefix (n+1) total Q (e.val+1):=by
  obtain ⟨f,hf,hv⟩:=leadingArrayOldSlots_gram dgr (n+1) total n le_rfl Q e u
  have hp:=independentLeadingGapSourceMap_eq_prefix (n+1) total Q (e.val+1) (by have he:=e.isLt;omega)
  refine ⟨f,hf,?_⟩
  omega

section Actual
variable (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (P : RawPairing dgr n) (hp : GramProper dgr fc V P)

 theorem forestResidualLength_le : forestResidualLength dgr fc V P hp ≤ n:=by
  have h:=Finset.card_le_card (Finset.subset_univ (forestRetainedEdges dgr fc V P hp))
  change (forestRetainedEdges dgr fc V P hp).card ≤ n
  simpa only [Finset.card_univ,Fintype.card_fin] using h

 theorem forestNativeLengthEq : forestResidualLength dgr fc V P hp+(n-forestResidualLength dgr fc V P hp)=n:=by
  have h:=forestResidualLength_le dgr fc V P hp
  omega

 theorem forestNativeGapPrefix (j : Fin (forestResidualLength dgr fc V P hp+1)) :
    independentLeadingGapPrefix (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
      (forestNativeGapArray dgr fc V P hp) j.val=
      ∑i∈Finset.Iio j,(chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding i).card:=by
  unfold independentLeadingGapPrefix
  rw [←Finset.sum_filter]
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  · intro i _
    exact (congrArg Sigma.fst (forestNativeGapArray_lookup dgr fc V P hp i)).trans
      (forestGapWord_length dgr fc V P hp i)

 theorem forestNativeOldSlots_gram (e : Fin (forestResidualLength dgr fc V P hp)) (u : Fin 4) :
    slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp)
      (leadingArrayOldSlots dgr (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
        (forestResidualLength dgr fc V P hp) le_rfl (forestNativeGapArray dgr fc V P hp) (gramSlot dgr e u))=
      forestRetainedSlotMap dgr fc V P hp (gramSlot dgr e u):=by
  obtain ⟨f,hf,hv⟩:=leadingArrayOldSlots_full_gram dgr (forestResidualLength dgr fc V P hp)
    (n-forestResidualLength dgr fc V P hp) (forestNativeGapArray dgr fc V P hp) e u
  have hE:=retainedEmbedding_eq_index_add_gap_prefix (forestRetainedEmbedding dgr fc V P hp) e
  have hpre:=forestNativeGapPrefix dgr fc V P hp e.succ
  have he : Fin.cast (forestNativeLengthEq dgr fc V P hp) f=forestRetainedEmbedding dgr fc V P hp e:=by
    apply Fin.ext
    change f.val=(forestRetainedEmbedding dgr fc V P hp e).val
    change independentLeadingGapPrefix (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
      (forestNativeGapArray dgr fc V P hp) (e.val+1)=_ at hpre
    omega
  rw [hf,slotLengthEquiv_gram,he]
  rfl

 theorem forestNativeOldSlots (z : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp))) :
    slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp)
      (leadingArrayOldSlots dgr (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
        (forestResidualLength dgr fc V P hp) le_rfl (forestNativeGapArray dgr fc V P hp) z)=
      forestRetainedSlotMap dgr fc V P hp z:=by
  rcases z with ⟨f,a⟩
  cases f with
  | inl f=>
    change slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp)
      (leadingArrayOldSlots dgr (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
        (forestResidualLength dgr fc V P hp) le_rfl (forestNativeGapArray dgr fc V P hp) ⟨.inl f,a⟩)=⟨.inl f,a⟩
    exact (congrArg (slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp))
      (leadingArrayOldSlots_source dgr (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp)
        (forestResidualLength dgr fc V P hp) le_rfl (forestNativeGapArray dgr fc V P hp) f a)).trans
          (slotLengthEquiv_source dgr (forestNativeLengthEq dgr fc V P hp) f a)
  | inr f=>
    rcases f with ⟨e,u⟩
    have hz : (⟨.inr (e,u),a⟩ : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp)))=gramSlot dgr e u:=by
      apply originalSlot_ext
      · rfl
      · have ha:=a.isLt
        change a.val < 1 at ha
        change a.val=0
        omega
    rw [hz]
    exact forestNativeOldSlots_gram dgr fc V P hp e u

 theorem removed_false_of_noLeading (hno : NoLeading dgr fc V P hp) (z : GlobalSlots (degree dgr n)) :
    ¬Removed dgr fc V P hp z:=by
  rintro ⟨I,_⟩
  exact hno I.val I.property.1

 theorem forestRetainedEdges_eq_univ_of_noLeading (hno : NoLeading dgr fc V P hp) :
    forestRetainedEdges dgr fc V P hp=Finset.univ:=by
  ext e
  have hn:=removed_false_of_noLeading dgr fc V P hp hno (gramSlot dgr e 0)
  simp only [forestRetainedEdges,Finset.mem_sdiff,Finset.mem_univ,forestRemovedEdges,
    Finset.mem_filter,true_and,hn,not_false_eq_true]

 theorem forestResidualLength_of_noLeading (hno : NoLeading dgr fc V P hp) :
    forestResidualLength dgr fc V P hp=n:=by
  change (forestRetainedEdges dgr fc V P hp).card=n
  rw [forestRetainedEdges_eq_univ_of_noLeading dgr fc V P hp hno,Finset.card_univ,Fintype.card_fin]

end Actual

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_gap_inserted_slots` -/

section

/-! The actual inserted local words act on their literal stationary
original slots. Only source-free finite prefix arithmetic is reused. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.ProtectedFreeEar
variable {F : Type}

noncomputable def leadingRawNewSlot (dgr : F → ℕ) (L : ℕ) (p : Fin (L+1)) : (t : ℕ) → GramWickSlot t →
      GlobalSlots (degree dgr (L+t))
  | 0,z => Fin.elim0 z.1.1
  | t+1,z => StationaryGramSource.slotEquiv (t:=t+1) dgr p (Sum.inr z)

 theorem leadingRawGraft_new_mate (dgr : F → ℕ) (L : ℕ) (p : Fin (L+1)) (t : ℕ) (C : GramRootedLeadingWord t)
    (P : RawPairing dgr L) (z : GramWickSlot t) :
    (leadingRawGraft dgr L p t C P).val (leadingRawNewSlot dgr L p t z)=
      leadingRawNewSlot dgr L p t (rootedLeadingMate t C z) := by
  cases t with
  | zero => exact Fin.elim0 z.1.1
  | succ t => exact rawInsert_new dgr p (gramMinimalConfigurationRaw C.val) P z

private theorem mixedSlot_ext {dgr : F → ℕ} {L : ℕ}
    (x y : GlobalSlots (degree dgr L)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  change x=y at hf
  subst y
  have he : a=b := Fin.ext hv
  subst b
  rfl

 theorem newEdge_val (L : ℕ) (p : Fin (L+1)) {t : ℕ} (e : Fin t) :
    (newEdge p e).val=p.val+e.val:=rfl

 theorem leadingRawNewSlot_gram (dgr : F → ℕ) (L : ℕ) (p : Fin (L+1)) (t : ℕ) (z : GramWickSlot t) :
    leadingRawNewSlot dgr L p t z=
      gramSlot dgr (newEdge p z.1.1) z.1.2 := by
  cases t with
  | zero => exact Fin.elim0 z.1.1
  | succ t =>
    apply mixedSlot_ext
    · exact (StationaryGramSource.slotEquiv_new_factor dgr p z).trans (StationaryGramSource.factorEquiv_new p z.1.1 z.1.2)
    · change z.2.val=0
      have hz:=z.2.isLt
      change z.2.val<1 at hz
      omega

noncomputable def nativeWordEdge (L : ℕ)  (r n : ℕ) (hr : r ≤ L+1)
    (C : IndependentLeadingGapArray r n) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (e : Fin W.1) : Fin (L+n) := by
  let e' : Fin (independentLeadingGapLookup C j).1 := ⟨e.val,by
    have he : (independentLeadingGapLookup C j).1=W.1 := congrArg Sigma.fst hw
    exact he.symm ▸ e.isLt⟩
  let a:=FiniteGapInterleaving.newPosition (l:=L)
    (fun i => (independentLeadingGapLookup C i).1) hr (independentLeadingGapLookup_sum C) j e'
  exact ⟨a.val,by exact a.isLt⟩

 theorem nativeWordEdge_val (L : ℕ)  (r n : ℕ) (hr : r ≤ L+1)
    (C : IndependentLeadingGapArray r n) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (e : Fin W.1) :
    (nativeWordEdge L r n hr C j W hw e).val=j.val+independentLeadingGapPrefix r n C j.val+e.val := by
  change j.val+FiniteGapInterleaving.gapPrefix (fun i => (independentLeadingGapLookup C i).1) j.val+e.val=_
  exact congrArg (fun a : ℕ => j.val+a+e.val) (independentLeadingGapPrefix_eq_gapPrefix r n C j.val).symm

noncomputable def nativeWordSlot (dgr : F → ℕ) (L : ℕ)
    (r n : ℕ) (hr : r ≤ L+1) (C : IndependentLeadingGapArray r n) (j : Fin r)
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup C j=W)
    (z : GramWickSlot W.1) : GlobalSlots (degree dgr (L+n)) :=
  gramSlot dgr (nativeWordEdge L r n hr C j W hw z.1.1) z.1.2

private theorem nativeWordSlot_tail (dgr : F → ℕ) (L : ℕ) (r n : ℕ) (hr : r+1 ≤ L+1)
    (C : IndependentLeadingGapArray (r+1) n) (j : Fin r)
    (W : Σt : ℕ,GramRootedLeadingWord t) (hw : independentLeadingGapLookup C j.castSucc=W)
    (z : GramWickSlot W.1) :
    nativeWordSlot dgr L (r+1) n hr C j.castSucc W hw z=
      slotLengthEquiv dgr (length_comp L n C.1.val (by have h:=C.1.isLt;omega))
        (nativeWordSlot dgr (L+C.1.val) r (n-C.1.val)
          (by omega) C.2.2 j W
          ((independentLeadingGapLookup_castSucc C j).symm.trans hw) z) := by
  let h:=length_comp L n C.1.val (by have h:=C.1.isLt;omega)
  let hr' : r ≤ L+C.1.val+1 := by omega
  let hwT:=(independentLeadingGapLookup_castSucc C j).symm.trans hw
  have he : nativeWordEdge L (r+1) n hr C j.castSucc W hw z.1.1=
      Fin.cast h
        (nativeWordEdge (L+C.1.val) r (n-C.1.val) hr' C.2.2 j W hwT z.1.1) := by
    apply Fin.ext
    change (nativeWordEdge L (r+1) n hr C j.castSucc W hw z.1.1).val=
      (nativeWordEdge (L+C.1.val) r (n-C.1.val) hr' C.2.2 j W hwT z.1.1).val
    have h1:=nativeWordEdge_val L (r+1) n hr C j.castSucc W hw z.1.1
    have h2:=nativeWordEdge_val (L+C.1.val) r (n-C.1.val) hr' C.2.2 j W hwT z.1.1
    have hp:=independentLeadingGapPrefix_succ_of_le r n C j.val (Nat.le_of_lt j.isLt)
    change (nativeWordEdge L (r+1) n hr C j.castSucc W hw z.1.1).val=
      j.val+independentLeadingGapPrefix (r+1) n C j.val+z.1.1.val at h1
    omega
  exact (congrArg (fun e => gramSlot dgr e z.1.2) he).trans
    (slotLengthEquiv_gram dgr h _ z.1.2).symm

private theorem nativeWordSlot_head (dgr : F → ℕ) (L : ℕ) (r n : ℕ) (hr : r+1 ≤ L+1)
    (C : IndependentLeadingGapArray (r+1) n)
    (hw : independentLeadingGapLookup C (Fin.last r)=⟨C.1.val,C.2.1⟩)
    (z : GramWickSlot C.1.val) :
    nativeWordSlot dgr L (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z=
      slotLengthEquiv dgr (length_comp L n C.1.val (by have h:=C.1.isLt;omega))
        (leadingArrayOldSlots dgr r (n-C.1.val) (L+C.1.val)
          (by omega) C.2.2
          (leadingRawNewSlot dgr L ⟨r,by omega⟩ C.1.val z)) := by
  let p : Fin (L+1) := ⟨r,by omega⟩
  let h:=length_comp L n C.1.val (by have h:=C.1.isLt;omega)
  let hr' : r ≤ L+C.1.val+1 := by omega
  obtain ⟨f,hf,hfv⟩:=leadingArrayOldSlots_gram dgr r (n-C.1.val) (L+C.1.val)
    hr' C.2.2 (newEdge p z.1.1) z.1.2
  have hs:=gramOrderedGapArraySourceMap_above r (n-C.1.val)
    (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun _ => false) C.2.2)
    ((newEdge p z.1.1).val+1) (by
      have he : (newEdge p z.1.1).val=r+z.1.1.val := newEdge_val L p z.1.1
      omega)
  have hp:=independentLeadingGapPrefix_last r n C
  have hv:=nativeWordEdge_val L (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1
  have he : nativeWordEdge L (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1=
      Fin.cast h f := by
    apply Fin.ext
    change (nativeWordEdge L (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1).val=f.val
    have hnew:=newEdge_val L p z.1.1
    have hff:=hfv.trans hs
    change (nativeWordEdge L (r+1) n hr C (Fin.last r) ⟨C.1.val,C.2.1⟩ hw z.1.1).val=
      r+independentLeadingGapPrefix (r+1) n C r+z.1.1.val at hv
    change (newEdge p z.1.1).val=r+z.1.1.val at hnew
    omega
  have hm :
      slotLengthEquiv dgr h
        (leadingArrayOldSlots dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2
          (leadingRawNewSlot dgr L p C.1.val z))=
        gramSlot dgr (Fin.cast h f) z.1.2 :=
    (congrArg (fun v => slotLengthEquiv dgr h
        (leadingArrayOldSlots dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2 v))
      (leadingRawNewSlot_gram dgr L p C.1.val z)).trans
        ((congrArg (slotLengthEquiv dgr h) hf).trans (slotLengthEquiv_gram dgr h f z.1.2))
  exact (congrArg (fun e => gramSlot dgr e z.1.2) he).trans hm.symm

 theorem leadingRawGapArrayInsert_inserted_mate (dgr : F → ℕ) (r n : ℕ) (L : ℕ) (hr : r ≤ L+1) (C : IndependentLeadingGapArray r n)
    (P : RawPairing dgr L) (j : Fin r) (W : Σt : ℕ,GramRootedLeadingWord t)
    (hw : independentLeadingGapLookup C j=W) (z : GramWickSlot W.1) :
    (leadingRawGapArrayInsert dgr r n L hr C P).val (nativeWordSlot dgr L r n hr C j W hw z)=
      nativeWordSlot dgr L r n hr C j W hw (rootedLeadingMate W.1 W.2 z) := by
  induction r generalizing n L W with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    revert hw
    refine Fin.lastCases ?_ (fun a => ?_) j
    · intro hw
      have he : (⟨C.1.val,C.2.1⟩ : Σt : ℕ,GramRootedLeadingWord t)=W :=
        (independentLeadingGapLookup_last C).symm.trans hw
      cases he
      let p : Fin (L+1) := ⟨r,by omega⟩
      let hr' : r ≤ L+C.1.val+1 := by omega
      let h:=length_comp L n C.1.val (by have h:=C.1.isLt;omega)
      let Q:=leadingRawGraft dgr L p C.1.val C.2.1 P
      let R:=leadingRawGapArrayInsert dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2 Q
      let E (v : GramWickSlot C.1.val):=slotLengthEquiv dgr h
        (leadingArrayOldSlots dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2
          (leadingRawNewSlot dgr L p C.1.val v))
      have hm : (rawLengthCast dgr h R).val (E z)=E (rootedLeadingMate C.1.val C.2.1 z) :=
        (rawLengthCast_mate dgr h R _).trans
          ((congrArg (slotLengthEquiv dgr h)
            (leadingRawGapArrayInsert_old_mate dgr r (n-C.1.val) (L+C.1.val)
              hr' C.2.2 Q (leadingRawNewSlot dgr L p C.1.val z))).trans
            (congrArg (fun v => slotLengthEquiv dgr h
              (leadingArrayOldSlots dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2 v))
                (leadingRawGraft_new_mate dgr L p C.1.val C.2.1 P z)))
      exact (congrArg (leadingRawGapArrayInsert dgr (r+1) n L hr C P).val
          (nativeWordSlot_head dgr L r n hr C hw z)).trans
        (hm.trans (nativeWordSlot_head dgr L r n hr C hw _).symm)
    · intro hw
      let p : Fin (L+1) := ⟨r,by omega⟩
      let hr' : r ≤ L+C.1.val+1 := by omega
      let h:=length_comp L n C.1.val (by have h:=C.1.isLt;omega)
      let Q:=leadingRawGraft dgr L p C.1.val C.2.1 P
      let R:=leadingRawGapArrayInsert dgr r (n-C.1.val) (L+C.1.val) hr' C.2.2 Q
      let hwT:=(independentLeadingGapLookup_castSucc C a).symm.trans hw
      have hm:=ih (n-C.1.val) (L+C.1.val) hr' C.2.2 Q a W hwT z
      exact (congrArg (leadingRawGapArrayInsert dgr (r+1) n L hr C P).val
          (nativeWordSlot_tail dgr L r n hr C a W hw z)).trans
        ((rawLengthCast_mate dgr h R _).trans
          ((congrArg (slotLengthEquiv dgr h) hm).trans
            (nativeWordSlot_tail dgr L r n hr C a W hw _).symm))


end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_forest_raw_rebuild` -/

section

/-! The independently decoded native gap array computed from an actual
maximal leading forest rebuilds the same original matching on every slot. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.ProtectedFreeEar
variable {F C : Type} {n : ℕ}

private theorem originalSlot_ext_source_native_forest_raw_rebuild {dgr : F → ℕ} {L : ℕ} (x y : GlobalSlots (degree dgr L))
    (hf : x.1=y.1) (ho : x.2.val=y.2.val) : x=y:=by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,b⟩
  change f=g at hf
  subst g
  have h : a=b:=Fin.ext ho
  subst b
  rfl

private theorem leadingWordOfPositive_mate {t : ℕ} (ht : 0< t) (Q : GramZeroDefectSlice t)
    (z : GramWickSlot t) : rootedLeadingMate t (leadingWordOfPositive ht Q) z=
      (gramMinimalConfigurationRaw Q.val).val z:=by
  cases t with
  | zero=>exact False.elim (Nat.lt_irrefl 0 ht)
  | succ t=>rfl

section Actual
variable (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (P : RawPairing dgr n) (hp : GramProper dgr fc V P)

noncomputable def forestNativeRaw : RawPairing dgr n:=
  rawLengthCast dgr (forestNativeLengthEq dgr fc V P hp)
    (leadingRawGapArrayInsert dgr (forestResidualLength dgr fc V P hp+1)
      (n-forestResidualLength dgr fc V P hp) (forestResidualLength dgr fc V P hp) le_rfl
      (forestNativeGapArray dgr fc V P hp) (forestResidualRaw dgr fc V P hp))

noncomputable def forestNativeLocalSlot (I : MaximalSite dgr fc V P hp) (z : GramWickSlot I.val.length) :
    GlobalSlots (degree dgr n):=
  slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp)
    (nativeWordSlot dgr (forestResidualLength dgr fc V P hp)
      (forestResidualLength dgr fc V P hp+1) (n-forestResidualLength dgr fc V P hp) le_rfl
      (forestNativeGapArray dgr fc V P hp) (maximalGapAt dgr fc V P hp I)
      ⟨I.val.length,leadingWordOfPositive I.val.length_pos (maximalLocalLeading dgr fc V P hp I)⟩
      ((forestNativeGapArray_lookup dgr fc V P hp _).trans (forestGapWord_at_maximal dgr fc V P hp I)) z)

 theorem forestNativeLocalSlot_eq (I : MaximalSite dgr fc V P hp) (z : GramWickSlot I.val.length) :
    forestNativeLocalSlot dgr fc V P hp I z=slot dgr I.val z:=by
  let q:=forestResidualLength dgr fc V P hp
  let t:=n-q
  let A:=forestNativeGapArray dgr fc V P hp
  let j:=maximalGapAt dgr fc V P hp I
  let W : Σt : ℕ,GramRootedLeadingWord t:=
    ⟨I.val.length,leadingWordOfPositive I.val.length_pos (maximalLocalLeading dgr fc V P hp I)⟩
  let hw : independentLeadingGapLookup A j=W:=
    (forestNativeGapArray_lookup dgr fc V P hp j).trans (forestGapWord_at_maximal dgr fc V P hp I)
  have hb:=maximalGapAt_boundaries dgr fc V P hp I
  have hpos:=retainedPositionMap_eq_index_add_gap_prefix (forestRetainedEmbedding dgr fc V P hp) j
  have hpre:=forestNativeGapPrefix dgr fc V P hp j
  have hs : j.val+independentLeadingGapPrefix (q+1) t A j.val=I.val.start:=by
    have hb1 : (retainedPositionMap (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).val=I.val.start:=hb.1
    exact (congrArg (fun a : ℕ=>j.val+a) hpre).trans (hpos.symm.trans hb1)
  let e:=nativeWordEdge q (q+1) t le_rfl A j W hw z.1.1
  have he : e.val=I.val.start+z.1.1.val:=
    (nativeWordEdge_val q (q+1) t le_rfl A j W hw z.1.1).trans
      (congrArg (fun a : ℕ=>a+z.1.1.val) hs)
  change slotLengthEquiv dgr (forestNativeLengthEq dgr fc V P hp) (gramSlot dgr e z.1.2)=_
  rw [slotLengthEquiv_gram]
  apply originalSlot_ext_source_native_forest_raw_rebuild
  · apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      exact he
    · rfl
  · rfl

 theorem forestNativeRaw_retained_mate (z : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp))) :
    (forestNativeRaw dgr fc V P hp).val (forestRetainedSlotMap dgr fc V P hp z)=
      forestRetainedSlotMap dgr fc V P hp ((forestResidualRaw dgr fc V P hp).val z):=by
  let q:=forestResidualLength dgr fc V P hp
  let t:=n-q
  let A:=forestNativeGapArray dgr fc V P hp
  let h:=forestNativeLengthEq dgr fc V P hp
  let R:=leadingRawGapArrayInsert dgr (q+1) t q le_rfl A (forestResidualRaw dgr fc V P hp)
  exact (congrArg (fun w=>(rawLengthCast dgr h R).val w) (forestNativeOldSlots dgr fc V P hp z).symm).trans
    ((rawLengthCast_mate dgr h R _).trans
      ((congrArg (slotLengthEquiv dgr h) (leadingRawGapArrayInsert_old_mate dgr (q+1) t q le_rfl A
        (forestResidualRaw dgr fc V P hp) z)).trans
          (forestNativeOldSlots dgr fc V P hp ((forestResidualRaw dgr fc V P hp).val z))))

 theorem forestNativeRaw_local_mate (I : MaximalSite dgr fc V P hp) (z : GramWickSlot I.val.length) :
    (forestNativeRaw dgr fc V P hp).val (slot dgr I.val z)=
      slot dgr I.val ((raw dgr I.val P (maximalClosed dgr fc V P hp I)).val z):=by
  let q:=forestResidualLength dgr fc V P hp
  let t:=n-q
  let A:=forestNativeGapArray dgr fc V P hp
  let j:=maximalGapAt dgr fc V P hp I
  let W : Σt : ℕ,GramRootedLeadingWord t:=
    ⟨I.val.length,leadingWordOfPositive I.val.length_pos (maximalLocalLeading dgr fc V P hp I)⟩
  let hw : independentLeadingGapLookup A j=W:=
    (forestNativeGapArray_lookup dgr fc V P hp j).trans (forestGapWord_at_maximal dgr fc V P hp I)
  let h:=forestNativeLengthEq dgr fc V P hp
  let R:=leadingRawGapArrayInsert dgr (q+1) t q le_rfl A (forestResidualRaw dgr fc V P hp)
  have hm : rootedLeadingMate W.1 W.2 z=(raw dgr I.val P (maximalClosed dgr fc V P hp I)).val z:=
    leadingWordOfPositive_mate I.val.length_pos (maximalLocalLeading dgr fc V P hp I) z
  exact (congrArg (fun w=>(rawLengthCast dgr h R).val w) (forestNativeLocalSlot_eq dgr fc V P hp I z).symm).trans
    ((rawLengthCast_mate dgr h R _).trans
      ((congrArg (slotLengthEquiv dgr h) (leadingRawGapArrayInsert_inserted_mate dgr (q+1) t q le_rfl A
        (forestResidualRaw dgr fc V P hp) j W hw z)).trans
          ((congrArg (fun w=>slotLengthEquiv dgr h (nativeWordSlot dgr q (q+1) t le_rfl A j W hw w)) hm).trans
            (forestNativeLocalSlot_eq dgr fc V P hp I _))))

 theorem forestNativeRaw_eq : forestNativeRaw dgr fc V P hp=P:=by
  apply Wick.Pairing.ext
  intro z
  rcases forestSlot_partition dgr fc V P hp z with ⟨w,rfl⟩|⟨I,w,rfl⟩
  · exact (forestNativeRaw_retained_mate dgr fc V P hp w).trans (forestResidualRaw_original dgr fc V P hp w).symm
  · exact (forestNativeRaw_local_mate dgr fc V P hp I w).trans (raw_original dgr I.val P (maximalClosed dgr fc V P hp I) w)

end Actual
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_forest_no_leading` -/

section

/-! Every genuine lower leading interval survives independent leading
insertion with its retained original slots. Consequently the computed
maximal-forest residual has no positive leading interval. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n N t : ℕ}

noncomputable def siteLengthCast (h : n=N) (I : Site n) : Site N:=by cases h;exact I

 theorem siteLengthCast_on (dgr : F → ℕ) (h : n=N) (I : Site n) (z : GlobalSlots (degree dgr n)) :
    On dgr (siteLengthCast h I) (slotLengthEquiv dgr h z) ↔ On dgr I z:=by cases h;rfl

 theorem siteLengthCast_leading (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (h : n=N)
    (I : Site n) (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hp' : GramProper dgr fc V (rawLengthCast dgr h P)) :
    Leading dgr fc V (siteLengthCast h I) (rawLengthCast dgr h P) hp' ↔ Leading dgr fc V I P hp:=by cases h;rfl

 theorem leading_congr_raw (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (I : Site n)
    {P Q : RawPairing dgr n} (hp : GramProper dgr fc V P) (hq : GramProper dgr fc V Q) (he : P=Q) :
    Leading dgr fc V I P hp ↔ Leading dgr fc V I Q hq:=by cases he;rfl

 theorem rawInsert_leading_lift (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P))
    (I : Site n) (hI : Leading dgr fc V I P hp) :
    ∃J : Site (n+t),Leading dgr fc V J (rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P) hp' ∧
      ∀z,On dgr I z → On dgr J (StationaryGramSource.slotEquiv (t:=t) dgr p (.inl z)):=by
  by_cases hb : I.stop ≤ p.val
  · refine ⟨beforeGraftSite I p hb,(beforeGraftSite_leading_iff dgr fc V I p hb _ P hp hp').mpr hI,?_⟩
    rintro z ⟨w,rfl⟩
    let E:=gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hb)
    refine ⟨E.symm w,?_⟩
    exact (beforeGraftSite_slot dgr I p hb (E.symm w)).trans
      (congrArg (fun v=>StationaryGramSource.slotEquiv (t:=t) dgr p (.inl (slot dgr I v))) (E.apply_symm_apply w))
  · by_cases ha : p.val ≤ I.start
    · refine ⟨afterGraftSite I p ha,(afterGraftSite_leading_iff dgr fc V I p ha _ P hp hp').mpr hI,?_⟩
      rintro z ⟨w,rfl⟩
      let E:=gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p ha)
      refine ⟨E.symm w,?_⟩
      exact (afterGraftSite_slot dgr I p ha (E.symm w)).trans
        (congrArg (fun v=>StationaryGramSource.slotEquiv (t:=t) dgr p (.inl (slot dgr I v))) (E.apply_symm_apply w))
    · have hl : I.start ≤ p.val:=by omega
      have hr : p.val ≤ I.stop:=by omega
      refine ⟨aroundGraftSite I,(aroundGraftSite_leading_iff dgr fc V I p hl hr ht Q P hp hp').mpr hI,?_⟩
      rintro z ⟨w,rfl⟩
      exact ⟨aroundGraftSlotEquiv I p hl hr (.inl w),aroundGraftSite_slot_old dgr I p hl hr w⟩

 theorem leadingRawGraft_leading_lift (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGraft dgr n p t Q P))
    (I : Site n) (hI : Leading dgr fc V I P hp) :
    ∃J : Site (n+t),Leading dgr fc V J (leadingRawGraft dgr n p t Q P) hp' ∧
      ∀z,On dgr I z → On dgr J (leadingRawOldSlots dgr n p t Q z):=by
  cases t with
  | zero=>
    refine ⟨siteLengthCast (Nat.add_zero n).symm I,
      (siteLengthCast_leading dgr fc V (Nat.add_zero n).symm I P hp hp').mpr hI,?_⟩
    intro z hz
    exact (siteLengthCast_on dgr (Nat.add_zero n).symm I z).mpr hz
  | succ t=>exact rawInsert_leading_lift dgr fc V p (by omega) Q P hp hp' I hI

 theorem leadingRawGapArrayInsert_leading_lift (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (I : Site n) (hI : Leading dgr fc V I P hp) :
    ∃J : Site (n+total),Leading dgr fc V J (leadingRawGapArrayInsert dgr g total n hg A P) hp' ∧
      ∀z,On dgr I z → On dgr J (leadingArrayOldSlots dgr g total n hg A z):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>
      refine ⟨siteLengthCast (Nat.add_zero n).symm I,
        (siteLengthCast_leading dgr fc V (Nat.add_zero n).symm I P hp hp').mpr hI,?_⟩
      intro z hz
      exact (siteLengthCast_on dgr (Nat.add_zero n).symm I z).mpr hz
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p A.1.val A.2.1 P
    let hpQ : GramProper dgr fc V Q:=(leadingRawGraft_gramProper_iff dgr fc V n p A.1.val A.2.1 P).mpr hp
    let hg' : g ≤ n+A.1.val+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q
    let hpR : GramProper dgr fc V R:=
      (leadingRawGapArrayInsert_gramProper_iff dgr fc V g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q).mpr hpQ
    let h:=length_comp n total A.1.val (by have h:=A.1.isLt;omega)
    obtain ⟨J,hJ,hIJ⟩:=leadingRawGraft_leading_lift dgr fc V p A.1.val A.2.1 P hp hpQ I hI
    obtain ⟨K,hK,hJK⟩:=ih (total-A.1.val) (n+A.1.val) hg' A.2.2 Q hpQ hpR J hJ
    refine ⟨siteLengthCast h K,(siteLengthCast_leading dgr fc V h K R hpR hp').mpr hK,?_⟩
    intro z hz
    exact (siteLengthCast_on dgr h K _).mpr (hJK _ (hIJ z hz))

 theorem forestResidualRaw_noLeading (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P) :
    NoLeading dgr fc V (forestResidualRaw dgr fc V P hp) (forestResidualRaw_gramProper dgr fc V P hp):=by
  intro I hI
  let q:=forestResidualLength dgr fc V P hp
  let t:=n-q
  let A:=forestNativeGapArray dgr fc V P hp
  let Q:=forestResidualRaw dgr fc V P hp
  let hpQ:=forestResidualRaw_gramProper dgr fc V P hp
  let R:=leadingRawGapArrayInsert dgr (q+1) t q le_rfl A Q
  let hpR : GramProper dgr fc V R:=(leadingRawGapArrayInsert_gramProper_iff dgr fc V (q+1) t q le_rfl A Q).mpr hpQ
  let h:=forestNativeLengthEq dgr fc V P hp
  obtain ⟨J,hJ,hIJ⟩:=leadingRawGapArrayInsert_leading_lift dgr fc V (q+1) t q le_rfl A Q hpQ hpR I hI
  let K:=siteLengthCast h J
  have he : rawLengthCast dgr h R=P:=forestNativeRaw_eq dgr fc V P hp
  have hpOut : GramProper dgr fc V (rawLengthCast dgr h R):=(gramProper_rawLengthCast_iff dgr fc V h R).mpr hpR
  have hK : Leading dgr fc V K P hp:=by
    have hh:=(siteLengthCast_leading dgr fc V h J R hpR hpOut).mpr hJ
    exact (leading_congr_raw dgr fc V K hpOut hp he).mp hh
  let z : GramWickSlot I.length:=⟨(⟨0,I.length_pos⟩,0),0⟩
  let w:=slot dgr I z
  have hOn : On dgr K (forestRetainedSlotMap dgr fc V P hp w):=by
    have hh:=(siteLengthCast_on dgr h J (leadingArrayOldSlots dgr (q+1) t q le_rfl A w)).mpr (hIJ w ⟨z,rfl⟩)
    exact (congrArg (On dgr K) (forestNativeOldSlots dgr fc V P hp w)).mp hh
  obtain ⟨L,hL,hKL⟩:=exists_maximal_leading dgr fc V P hp K hK
  have hRemoved : Removed dgr fc V P hp (forestRetainedSlotMap dgr fc V P hp w):=by
    obtain ⟨e,u,he,hs,ht⟩:=(on_iff dgr K _).mp hOn
    exact ⟨⟨L,hL⟩,(on_iff dgr L _).mpr
      ⟨e,u,he,Nat.le_trans hKL.2.1 hs,lt_of_lt_of_le ht hKL.2.2⟩⟩
  exact ((forestRetainedSlotMap_range_iff dgr fc V P hp _).mp ⟨w,rfl⟩) hRemoved

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
