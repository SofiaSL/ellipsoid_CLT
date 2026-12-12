import graph.offdiag.gram.intrinsic.zero_deficit_tree
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.labeled.segment_representatives
import graph.offdiag.gram.intrinsic.segment
import graph.offdiag.gram.short.core
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Short core mass

This module collects the following parts, each in its own section:

- `invariant_weight_root`: Nonfree cyclic rooting at genuine attachment-tagged endpoints
- `port_ext`: Literal endpoint and attachment kind determine an actual core tag
- `segment_status`: True segment kind at an original attachment tag
- `short_core_mass`: Actual tagged short cores have a bounded finite-label mass
-/

/-! ## `invariant_weight_root` -/

section

/-! # Nonfree cyclic rooting at genuine attachment-tagged endpoints

The weight may contain an entire signed polynomial kernel. Its cyclic
invariance is the only requirement. Every S/B tag is counted even when
several tags have the same original endpoint. A single surviving tagged
root therefore replaces repeated positional chart addresses.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gram_actual_tagged_invariant_weight_root_count {k : ℕ} [NeZero k]
    (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀(A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A) :
    (∑A : GramMinimalConfiguration k,(Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)*w A)=
      (k : ℝ)*∑A : GramMinimalConfiguration k,
        (gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A := by
  have heach (s : Fin k) :
      (∑A : GramMinimalConfiguration k,(gramIntrinsicCorePortMultiplicity A.1 s : ℝ)*w A)=
        ∑A : GramMinimalConfiguration k,(gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A := by
    calc
      _=∑A : GramMinimalConfiguration k,
          (gramIntrinsicCorePortMultiplicity (gramMinimalRotate s A).1 0 : ℝ)*w (gramMinimalRotate s A):=by
        apply Finset.sum_congr rfl
        intro A _
        rw [hw,←gramIntrinsicCorePortMultiplicity_rotate A s]
      _=_:=Equiv.sum_comp (gramMinimalRotate s)
        (fun A : GramMinimalConfiguration k=>(gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A)
  calc
    _=∑A : GramMinimalConfiguration k,∑s : Fin k,
        (gramIntrinsicCorePortMultiplicity A.1 s : ℝ)*w A:=by
      simp only [←gramIntrinsicCorePortMultiplicity_sum,Nat.cast_sum,Finset.sum_mul]
    _=∑s : Fin k,∑A : GramMinimalConfiguration k,
        (gramIntrinsicCorePortMultiplicity A.1 s : ℝ)*w A:=Finset.sum_comm
    _=∑_s : Fin k,∑A : GramMinimalConfiguration k,
        (gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A:=
      Finset.sum_congr rfl (fun s _=>heach s)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

 theorem gramIntrinsicTaggedCorePort_card_rotate {k : ℕ} (A : GramMinimalConfiguration k) (s : Fin k) :
    Nat.card (GramIntrinsicTaggedCorePort (gramMinimalRotate s A).1)=
      Nat.card (GramIntrinsicTaggedCorePort A.1) :=
  gramIntrinsicTaggedCorePort_card_cyclic A.1 A.2.val (finCycle s) (finCycle_nextIndex s)

 theorem gram_actual_tagged_invariant_weight_eq_rooted {k : ℕ} [NeZero k]
    (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀(A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A)
    (hp : ∀A : GramMinimalConfiguration k,w A≠0 → 0 < Nat.card (GramIntrinsicTaggedCorePort A.1)) :
    (∑A : GramMinimalConfiguration k,w A)=
      (k : ℝ)*∑A : GramMinimalConfiguration k,
        (gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*
          (w A/(Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)) := by
  have h:=gram_actual_tagged_invariant_weight_root_count
    (fun A=>w A/(Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ))
    (by intro A s;rw [hw,gramIntrinsicTaggedCorePort_card_rotate])
  calc
    _=∑A : GramMinimalConfiguration k,
        (Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)*
          (w A/(Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)):=by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hz : w A=0
      · simp only [hz,zero_div,mul_zero]
      · have ht : (Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)≠0:=by
          exact_mod_cast (Nat.ne_of_gt (hp A hz))
        field_simp [ht]
    _=_:=h

 abbrev GramActualTaggedRootConfiguration (k : ℕ) [NeZero k] :=
  ΣA : GramMinimalConfiguration k,
    {z : GramIntrinsicTaggedCorePort A.1 // (gramIntrinsicTaggedCorePort_original z).1=(0 : Fin k)}

 noncomputable instance gramActualTaggedRootPortFiberFintype (k : ℕ) [NeZero k]
    (A : GramMinimalConfiguration k) :
    Fintype {z : GramIntrinsicTaggedCorePort A.1 //
      (gramIntrinsicTaggedCorePort_original z).1=(0 : Fin k)}:=Fintype.ofFinite _

 noncomputable instance gramActualTaggedRootConfigurationFintype (k : ℕ) [NeZero k] :
    Fintype (GramActualTaggedRootConfiguration k):=
  inferInstanceAs (Fintype (ΣA : GramMinimalConfiguration k,
    {z : GramIntrinsicTaggedCorePort A.1 // (gramIntrinsicTaggedCorePort_original z).1=(0 : Fin k)}))

 theorem gramActualTaggedRootConfiguration_sum {k : ℕ} [NeZero k]
    (w : GramMinimalConfiguration k → ℝ) :
    (∑A : GramMinimalConfiguration k,(gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A)=
      ∑X : GramActualTaggedRootConfiguration k,w X.1 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro A _
  change (gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*w A=
    ∑_z : {z : GramIntrinsicTaggedCorePort A.1 //
      (gramIntrinsicTaggedCorePort_original z).1=(0 : Fin k)},w A
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [gramIntrinsicCorePortMultiplicity,Nat.card_eq_fintype_card]

 theorem gram_actual_tagged_invariant_weight_eq_tagged_family {k : ℕ} [NeZero k]
    (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀(A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A)
    (hp : ∀A : GramMinimalConfiguration k,w A≠0 → 0 < Nat.card (GramIntrinsicTaggedCorePort A.1)) :
    (∑A : GramMinimalConfiguration k,w A)=
      (k : ℝ)*∑X : GramActualTaggedRootConfiguration k,
        w X.1/(Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ) := by
  rw [gram_actual_tagged_invariant_weight_eq_rooted w hw hp,
    gramActualTaggedRootConfiguration_sum]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `port_ext` -/

section

/-! # Literal endpoint and attachment kind determine an actual core tag

Duplicate sample/block tags over one original endpoint remain distinct:
one Bool records which actual incident vertex is the attachment. This
extensionality avoids equating dependent quotient casts by assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance taggedExtQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance taggedExtCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def gramIntrinsicDamagedVertexKind {k : ℕ} {p : GramWickPattern k}
    (v : GramIntrinsicDamagedVertex p) : Bool :=
  match v with | .inl _ => false | .inr _ => true

def gramIntrinsicTaggedCorePortKind {k : ℕ} {p : GramWickPattern k}
    (z : GramIntrinsicTaggedCorePort p) : Bool :=
  gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val

/-- Original endpoint together with the S/B attachment bit is faithful;
it never silently identifies the two genuine tags over one endpoint. -/
theorem gramIntrinsicTaggedCorePort_ext_original_kind {k : ℕ} {p : GramWickPattern k}
    (z w : GramIntrinsicTaggedCorePort p)
    (he : gramIntrinsicTaggedCorePort_original z = gramIntrinsicTaggedCorePort_original w)
    (hk : gramIntrinsicTaggedCorePortKind z = gramIntrinsicTaggedCorePortKind w) : z = w := by
  rcases z with ⟨u,a⟩
  rcases w with ⟨v,b⟩
  change a.val = b.val at he
  change gramIntrinsicDamagedVertexKind u.val.val = gramIntrinsicDamagedVertexKind v.val.val at hk
  have hu := (gramIntrinsicCoreAttachmentPortsAt_mem_iff p u.val a.val).mp a.property
  have hv := (gramIntrinsicCoreAttachmentPortsAt_mem_iff p v.val b.val).mp b.property
  have huv : u.val.val = v.val.val := by
    rcases hu.2.2 with hs|hs <;> rcases hv.2.2 with ht|ht
    · exact hs.trans ((congrArg
        (fun c : GramSampleEndpoint k => (Sum.inl (gramSampleEndpointClass p c) :
          GramIntrinsicDamagedVertex p)) he).trans ht.symm)
    · rw [hs,ht] at hk
      cases hk
    · rw [hs,ht] at hk
      cases hk
    · exact hs.trans ((congrArg
        (fun c : GramSampleEndpoint k => (Sum.inr (gramIntrinsicDamagedBlockOfEdge p c.1) :
          GramIntrinsicDamagedVertex p)) he).trans ht.symm)
  have hA : u = v := Subtype.ext (Subtype.ext huv)
  subst v
  exact congrArg (fun t=>Sigma.mk u t) (Subtype.ext he)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_status` -/

section

/-! # True segment kind at an original attachment tag

The unique original block at the tagged incidence determines its actual
clean/dirty segment kind. This bridges computed segment status and literal
original-edge status without an independent status assignment.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramIntrinsicDamagedBlockOfEdge_dirty_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) :
    (∃d : gramIntrinsicDirtyOriginalEdges p,gramIntrinsicDamagedBlockOfEdge p i=Sum.inr d) ↔
      i∈gramIntrinsicDirtyOriginalEdges p := by
  constructor
  · rintro ⟨d,hd⟩
    have h:=gramIntrinsicDamagedBlockOfEdge_mem p i
    rw [hd] at h
    have he : i=d.val:=Finset.mem_singleton.mp h
    exact he.symm ▸ d.property
  · intro hi
    let d : gramIntrinsicDirtyOriginalEdges p:=⟨i,hi⟩
    exact ⟨d,gramIntrinsicDamagedBlock_mem_unique p W i _ (Sum.inr d)
      (gramIntrinsicDamagedBlockOfEdge_mem p i) (Finset.mem_singleton_self _)⟩

theorem gramIntrinsicTaggedCorePort_segment_dirty_iff {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicSegmentIsDirty p W (gramIntrinsicTaggedCorePortSegment p z) ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p := by
  let b:=gramIntrinsicTaggedCorePortBoundary p z
  let a:=gramIntrinsicTaggedCorePort_original z
  have he : gramIntrinsicEndpointEdge p a=s(b.val.fst.val,b.val.snd.val):=
    gramIntrinsicTaggedCorePortBoundary_edge p z
  change GramIntrinsicCoreDartIsDirty p b.val ↔ a.1∈gramIntrinsicDirtyOriginalEdges p
  rw [←gramIntrinsicDamagedBlockOfEdge_dirty_iff p W a.1]
  constructor
  · rintro (⟨d,hd⟩|⟨d,hd⟩)
    · have hm : (Sum.inr (Sum.inr d) : GramIntrinsicDamagedVertex p)∈gramIntrinsicEndpointEdge p a:=by
        rw [he,←hd]
        exact Sym2.mem_iff.mpr (Or.inl rfl)
      unfold gramIntrinsicEndpointEdge at hm
      rcases Sym2.mem_iff.mp hm with h|h
      · cases h
      · exact ⟨d,(Sum.inr.inj h).symm⟩
    · have hm : (Sum.inr (Sum.inr d) : GramIntrinsicDamagedVertex p)∈gramIntrinsicEndpointEdge p a:=by
        rw [he,←hd]
        exact Sym2.mem_iff.mpr (Or.inr rfl)
      unfold gramIntrinsicEndpointEdge at hm
      rcases Sym2.mem_iff.mp hm with h|h
      · cases h
      · exact ⟨d,(Sum.inr.inj h).symm⟩
  · rintro ⟨d,hd⟩
    have hm : (Sum.inr (Sum.inr d) : GramIntrinsicDamagedVertex p)∈gramIntrinsicEndpointEdge p a:=by
      unfold gramIntrinsicEndpointEdge
      rw [hd]
      exact Sym2.mem_iff.mpr (Or.inr rfl)
    rw [he] at hm
    rcases Sym2.mem_iff.mp hm with h|h
    · exact Or.inl ⟨d,h.symm⟩
    · exact Or.inr ⟨d,h.symm⟩

/-- Status naturality follows from actual tag coverage and actual tag
transport, so it need not be supplied as a separate segment invariant. -/
theorem gramIntrinsicSegmentKind_transport_of_tagged {j k : ℕ}
    (p : GramWickPattern j) (q : GramWickPattern k)
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hj : 0 < j) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (T : GramIntrinsicTaggedCorePort p≃GramIntrinsicTaggedCorePort q)
    (E : GramIntrinsicCoreSegmentClass p≃GramIntrinsicCoreSegmentClass q)
    (hsegment : ∀z,gramIntrinsicTaggedCorePortSegment q (T z)=E (gramIntrinsicTaggedCorePortSegment p z))
    (hdirty : ∀z,(gramIntrinsicTaggedCorePort_original (T z)).1∈gramIntrinsicDirtyOriginalEdges q ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (C : GramIntrinsicCoreSegmentClass p) :
    gramIntrinsicSegmentIsDirty q V (E C) ↔ gramIntrinsicSegmentIsDirty p W C := by
  obtain ⟨z,rfl⟩:=gramIntrinsicTaggedCorePortSegment_surjective p W hj hA C
  rw [←hsegment,gramIntrinsicTaggedCorePort_segment_dirty_iff,
    gramIntrinsicTaggedCorePort_segment_dirty_iff]
  exact hdirty z

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `short_core_mass` -/

section

/-! # Actual tagged short cores have a bounded finite-label mass

The terminal tag is an actual enriched attachment and original endpoint.
Its multiplicity is bounded by the proved original 56δ port ledger;
coincident S/B tags remain distinct. No whole strip fiber is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 abbrev GramActualTaggedShortCoreScheme (δ : ℕ) :=
  ΣS : GramActualShortCoreScheme δ,GramIntrinsicTaggedCorePort S.2.val.1

 noncomputable instance gramActualTaggedShortCoreSchemeFintype (δ : ℕ) :
    Fintype (GramActualTaggedShortCoreScheme δ):=Fintype.ofFinite _

 theorem gramActualShortCoreScheme_tag_card_le {δ : ℕ} (S : GramActualShortCoreScheme δ) :
    Nat.card (GramIntrinsicTaggedCorePort S.2.val.1) ≤ 56*δ := by
  have h:=gramIntrinsicTaggedCorePort_card_le S.2.val.1 S.2.val.2.val
    (congrArg GramWickPattern.coordinate S.2.val.2.property) S.2.property.1
  rw [S.2.property.2.2.2.1] at h
  exact h

 theorem gramActualTaggedShortCoreScheme_card_le (δ : ℕ) :
    Nat.card (GramActualTaggedShortCoreScheme δ) ≤
      (56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) := by
  rw [Nat.card_sigma]
  calc
    _≤∑_S : GramActualShortCoreScheme δ,56*δ:=
      Finset.sum_le_sum (fun S _=>gramActualShortCoreScheme_tag_card_le S)
    _=(56*δ)*Nat.card (GramActualShortCoreScheme δ):=by
      simp [Nat.card_eq_fintype_card,Nat.mul_comm]
    _≤(56*δ)*((56*δ+1)*(4*(56*δ+1))^(112*δ)):=
      Nat.mul_le_mul_left _ (gramActualShortCoreScheme_card_le δ)
    _=_:=by ring

 noncomputable def gramActualTaggedShortCoreMass (δ d m : ℕ) : ℝ :=
  ∑S : GramActualTaggedShortCoreScheme δ,gramMinimalColorWeight S.1.2.val d m

 theorem gramActualTaggedShortCoreMass_le (δ d m : ℕ) (hd : 0 < d)
    (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1) :
    gramActualTaggedShortCoreMass δ d m ≤
      (((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ)*(d : ℝ)^(2-(δ : ℤ)) := by
  unfold gramActualTaggedShortCoreMass
  calc
    _≤∑_S : GramActualTaggedShortCoreScheme δ,(d : ℝ)^(2-(δ : ℤ)):=
      Finset.sum_le_sum (fun S _=>gramActualShortCoreScheme_weight_le hd hm S.1)
    _=(Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)*(d : ℝ)^(2-(δ : ℤ)):=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _≤_:=mul_le_mul_of_nonneg_right
      (by exact_mod_cast gramActualTaggedShortCoreScheme_card_le δ)
      (zpow_nonneg (Nat.cast_nonneg d) _)

end EllipsoidFitting.Graph.CompressedLiftGram

end
