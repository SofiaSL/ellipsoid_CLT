import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.dirty.support_core

/-!
# Sample dirty

This module collects the following parts, each in its own section:

- `sample_dirty_endpoints`: Actual dirty endpoint fibers at an interior core sample
- `sample_dirty_propagation`: Original two-state mate and class-pair propagation at core samples
-/

/-! ## `sample_dirty_endpoints` -/

section

/-! # Actual dirty endpoint fibers at an interior core sample

All original dirty blocks are protected. At a sample outside the enriched
attachment set, dirty loops are excluded and the core degree is two.
One original mate supplies a second dirty endpoint; those two core neighbors
exhaust the fiber. Hanging clean incidences are unrestricted throughout.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance coreDirtyEndpointQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance coreDirtyEndpointVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramIntrinsicCoreDirtyBlockVertex {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) : GramIntrinsicCoreVertex p :=
  ⟨Sum.inr (Sum.inr e),gramIntrinsicDirtyBlock_mem_core p e⟩

theorem gramIntrinsicCoreDirtyBlockVertex_injective {k : ℕ} (p : GramWickPattern k) :
    Function.Injective (gramIntrinsicCoreDirtyBlockVertex p) := by
  intro e f h
  exact Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))

private theorem endpoint_class_port_injective {k : ℕ} (p : GramWickPattern k) (e : Fin k)
    (hne : Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e)) :
    Function.Injective (fun u : Fin 2 => gramSampleEndpointClass p (e,u)) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hne (by simpa [gramSampleEndpointClass] using h))
  · exact False.elim (hne (by simpa [gramSampleEndpointClass] using h.symm))
  · rfl

private theorem endpoint_eq_of_edge_and_class {k : ℕ} (p : GramWickPattern k)
    (a b : GramSampleEndpoint k) (he : a.1=b.1)
    (hs : gramSampleEndpointClass p a=gramSampleEndpointClass p b)
    (hn : Quotient.mk p.sample a.1≠Quotient.mk p.sample (nextIndex a.1)) : a=b := by
  rcases a with ⟨e,u⟩
  rcases b with ⟨f,v⟩
  change e=f at he
  subst f
  exact Prod.ext rfl (endpoint_class_port_injective p e hn hs)

private theorem endpoint_active {k : ℕ} (p : GramWickPattern k) (a : GramSampleEndpoint k) :
    gramSampleEndpointClass p a∈gramActiveSamples p {a.1} := by
  rcases a with ⟨e,u⟩
  fin_cases u
  · exact (mem_gramActiveSamples p _ _).mpr
      (gramSampleDegree_source_pos p {e} e (Finset.mem_singleton_self _))
  · exact (mem_gramActiveSamples p _ _).mpr
      (gramSampleDegree_target_pos p {e} e (Finset.mem_singleton_self _))

/-- Loop-neighbor attachments exclude BOTH literal endpoint tags of a
sample loop, even though its simple incidence graph has just one edge. -/
theorem gramIntrinsicCoreSample_dirty_endpoint_not_loop {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample) (hS : v.val=Sum.inl S)
    (hv : v∉gramIntrinsicCoreAttachments p) (a : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hsa : gramSampleEndpointClass p a=S) :
    ¬GramIntrinsicDirtyLoop p ⟨a.1,ha⟩ := by
  intro hl
  have hsource : gramSampleEndpointClass p a=Quotient.mk p.sample a.1 := by
    rcases a with ⟨e,u⟩
    fin_cases u
    · rfl
    · have he : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e) := hl
      simpa [gramSampleEndpointClass] using he.symm
  have hV : v.val=Sum.inl (Quotient.mk p.sample a.1) :=
    hS.trans (congrArg Sum.inl (hsa.symm.trans hsource))
  have hmem : v∈gramIntrinsicCoreLoopNeighborAttachments p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨a.1,ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,hV⟩⟩
  exact hv (Finset.mem_union_right _ hmem)

theorem gramIntrinsicCoreSample_dirty_endpoint_neighbor {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample) (hS : v.val=Sum.inl S)
    (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hsa : gramSampleEndpointClass p a=S) :
    (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p ⟨a.1,ha⟩) := by
  change (gramIntrinsicDamagedGraph p).Adj v.val (Sum.inr (Sum.inr ⟨a.1,ha⟩))
  rw [hS]
  exact hsa ▸ endpoint_active p a

/-- The fiber is DERIVED from an original mate and actual two-neighbor
geometry. Neither a desired endpoint cover nor a clean-excursion cutoff
is supplied as a hypothesis. The two dirty edges are distinct nonloops. -/
theorem gramIntrinsicCoreSample_two_dirty_endpoints {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hsa : gramSampleEndpointClass p a=S) :
    ∃ b : GramSampleEndpoint k,b.1∈gramIntrinsicDirtyOriginalEdges p ∧
      gramSampleEndpointClass p b=S ∧ b.1≠a.1 ∧
      ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
        gramSampleEndpointClass p c=S → c=a ∨ c=b := by
  classical
  let y := W.val.val (gramEndpointSlot a 0)
  let b := gramSlotEndpoint y
  have hb : b.1∈gramIntrinsicDirtyOriginalEdges p := by
    apply (gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W (gramEndpointSlot a 0)).mpr
    simpa only [gramEndpointSlot_edge] using ha
  have hsb : gramSampleEndpointClass p b=S := by
    rw [gramSlotEndpoint_sample_class]
    have hs := congrArg Prod.fst (W.property (gramEndpointSlot a 0))
    change Quotient.mk p.sample (gramFactorSample y.1)=
      Quotient.mk p.sample (gramFactorSample (gramEndpointSlot a 0).1) at hs
    rw [gramEndpointSlot_sample_class] at hs
    exact hs.trans hsa
  have hba : b≠a := gram_same_endpoint_mate_impossible p W a 0
  have hbNonloop : Quotient.mk p.sample b.1≠Quotient.mk p.sample (nextIndex b.1) :=
    gramIntrinsicCoreSample_dirty_endpoint_not_loop p v S hS hv b hb hsb
  have hbe : b.1≠a.1 := by
    intro he
    exact hba (endpoint_eq_of_edge_and_class p b a he (hsb.trans hsa.symm) hbNonloop)
  let u := gramIntrinsicCoreDirtyBlockVertex p ⟨a.1,ha⟩
  let t := gramIntrinsicCoreDirtyBlockVertex p ⟨b.1,hb⟩
  have hne : u≠t := by
    intro h
    have he := congrArg Subtype.val (gramIntrinsicCoreDirtyBlockVertex_injective p h)
    exact hbe he.symm
  have hu : u∈(gramIntrinsicCoreGraph p).neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using
      gramIntrinsicCoreSample_dirty_endpoint_neighbor p v S hS a ha hsa
  have ht : t∈(gramIntrinsicCoreGraph p).neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using
      gramIntrinsicCoreSample_dirty_endpoint_neighbor p v S hS b hb hsb
  have hsub : ({u,t} : Finset (GramIntrinsicCoreVertex p))⊆
      (gramIntrinsicCoreGraph p).neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · exact hz.symm ▸ hu
    · exact (Finset.mem_singleton.mp hz).symm ▸ ht
  have hcard : ({u,t} : Finset (GramIntrinsicCoreVertex p)).card=2 := Finset.card_pair hne
  have hdeg := gramIntrinsicCore_degree_two_of_not_attachment p v hv
  have hEq : ({u,t} : Finset (GramIntrinsicCoreVertex p))=
      (gramIntrinsicCoreGraph p).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by
      change (gramIntrinsicCoreGraph p).degree v≤({u,t} : Finset _).card
      rw [hdeg,hcard])
  refine ⟨b,hb,hsb,hbe,?_⟩
  intro c hc hsc
  let w := gramIntrinsicCoreDirtyBlockVertex p ⟨c.1,hc⟩
  have hw : w∈(gramIntrinsicCoreGraph p).neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using
      gramIntrinsicCoreSample_dirty_endpoint_neighbor p v S hS c hc hsc
  rw [←hEq] at hw
  have hcNonloop : Quotient.mk p.sample c.1≠Quotient.mk p.sample (nextIndex c.1) :=
    gramIntrinsicCoreSample_dirty_endpoint_not_loop p v S hS hv c hc hsc
  rcases Finset.mem_insert.mp hw with hw|hw
  · have he : c.1=a.1 := congrArg Subtype.val (gramIntrinsicCoreDirtyBlockVertex_injective p hw)
    exact Or.inl (endpoint_eq_of_edge_and_class p c a he (hsc.trans hsa.symm) hcNonloop)
  · have he : c.1=b.1 := congrArg Subtype.val
      (gramIntrinsicCoreDirtyBlockVertex_injective p (Finset.mem_singleton.mp hw))
    exact Or.inr (endpoint_eq_of_edge_and_class p c b he (hsc.trans hsb.symm) hcNonloop)

noncomputable def gramIntrinsicCoreDirtyEndpointFiber {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) : Finset (GramSampleEndpoint k) :=
  Finset.univ.filter (fun a => a.1∈gramIntrinsicDirtyOriginalEdges p ∧ gramSampleEndpointClass p a=S)

theorem gramIntrinsicCoreSample_dirty_endpoint_fiber {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hsa : gramSampleEndpointClass p a=S) :
    ∃ b : GramSampleEndpoint k,b.1∈gramIntrinsicDirtyOriginalEdges p ∧
      gramSampleEndpointClass p b=S ∧ b.1≠a.1 ∧
      gramIntrinsicCoreDirtyEndpointFiber p S={a,b} := by
  obtain ⟨b,hb,hsb,hbe,hcover⟩ := gramIntrinsicCoreSample_two_dirty_endpoints p W v S hS hv a ha hsa
  refine ⟨b,hb,hsb,hbe,?_⟩
  ext c
  simp only [gramIntrinsicCoreDirtyEndpointFiber,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hc,hsc⟩
    exact hcover c hc hsc
  · rintro (rfl|rfl)
    · exact ⟨ha,hsa⟩
    · exact ⟨hb,hsb⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_dirty_propagation` -/

section

/-! # Original two-state mate and class-pair propagation at core samples

The endpoint cover is constructed from actual core geometry and the
original W. The Fin 2 permutation below is the actual original mate-port
map, including arbitrary hanging clean excursions at the same sample.
No desired two-endpoint fiber is a premise of these theorems.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance corePropagationQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance corePropagationVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramIntrinsicCoreSample_dirty_endpoint_fiber_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hsa : gramSampleEndpointClass p a=S) :
    (gramIntrinsicCoreDirtyEndpointFiber p S).card=2 := by
  obtain ⟨b,_,_,hbe,hF⟩ := gramIntrinsicCoreSample_dirty_endpoint_fiber p W v S hS hv a ha hsa
  rw [hF]
  exact Finset.card_pair (fun h => hbe (congrArg Prod.fst h.symm))

/-- One actual incident dirty block supplies the original first endpoint. -/
theorem gramIntrinsicCoreSample_incident_dirty_endpoint_fiber {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e)) :
    ∃ a b : GramSampleEndpoint k,a.1=e.val ∧ gramSampleEndpointClass p a=S ∧
      b.1∈gramIntrinsicDirtyOriginalEdges p ∧ gramSampleEndpointClass p b=S ∧ b.1≠a.1 ∧
      gramIntrinsicCoreDirtyEndpointFiber p S={a,b} := by
  change S∈gramActiveSamples p {e.val} at he
  obtain ⟨f,hf,hfs⟩ := gramActiveSample_exists_endpoint p {e.val} S he
  have hfe : f=e.val := Finset.mem_singleton.mp hf
  subst f
  rcases hfs with hsrc|htgt
  · obtain ⟨b,hb,hsb,hbe,hF⟩ := gramIntrinsicCoreSample_dirty_endpoint_fiber p W v S hS hv
      (e.val,0) e.property hsrc
    exact ⟨(e.val,0),b,rfl,hsrc,hb,hsb,hbe,hF⟩
  · obtain ⟨b,hb,hsb,hbe,hF⟩ := gramIntrinsicCoreSample_dirty_endpoint_fiber p W v S hS hv
      (e.val,1) e.property htgt
    exact ⟨(e.val,1),b,rfl,htgt,hb,hsb,hbe,hF⟩

/-- The cover is also derived for ANY two given distinct original dirty
edges at this sample; it is not supplied by a scheme or decoder. -/
theorem gramIntrinsicCoreSample_dirty_endpoint_cover {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a b : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hb : b.1∈gramIntrinsicDirtyOriginalEdges p) (hsa : gramSampleEndpointClass p a=S)
    (hsb : gramSampleEndpointClass p b=S) (hab : b.1≠a.1) :
    ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b := by
  obtain ⟨t,_,_,_,hcover⟩ := gramIntrinsicCoreSample_two_dirty_endpoints p W v S hS hv a ha hsa
  have hbt : b=t := by
    rcases hcover b hb hsb with h|h
    · exact False.elim (hab (congrArg Prod.fst h))
    · exact h
  simpa only [←hbt] using hcover

private theorem coordinate_pair_eq_of_port_equiv {k : ℕ} (p : GramWickPattern k)
    (a b : Fin k) (E : Equiv.Perm (Fin 2))
    (h : ∀ u : Fin 2,Quotient.mk p.coordinate (b,E u)=Quotient.mk p.coordinate (a,u)) :
    ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} : Finset _) =
      {Quotient.mk p.coordinate (a,0),Quotient.mk p.coordinate (a,1)} := by
  classical
  have hfun : (fun u : Fin 2 => Quotient.mk p.coordinate (b,E u))=
      (fun u : Fin 2 => Quotient.mk p.coordinate (a,u)) := funext h
  have him : Finset.univ.image (fun u : Fin 2 => Quotient.mk p.coordinate (b,u))=
      Finset.univ.image (fun u : Fin 2 => Quotient.mk p.coordinate (a,u)) := by
    calc
      _=(Finset.univ.image E).image (fun u : Fin 2 => Quotient.mk p.coordinate (b,u)) := by
        rw [Finset.image_univ_equiv]
      _=Finset.univ.image (fun u : Fin 2 => Quotient.mk p.coordinate (b,E u)) := by
        simp only [Finset.image_image,Function.comp_def]
      _=_ := by rw [hfun]
  simpa only [Finset.univ_fin2,Finset.image_insert,Finset.image_singleton] using him

/-- This is the SAME original Fin 2 mate permutation in both directions;
all displayed Gaussian slots retain their original factor colors. -/
theorem gramIntrinsicCoreSample_dirty_two_state_mates {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hsa : gramSampleEndpointClass p a=S) :
    ∃ b : GramSampleEndpoint k,b.1∈gramIntrinsicDirtyOriginalEdges p ∧
      gramSampleEndpointClass p b=S ∧ b.1≠a.1 ∧ ∃ E : Equiv.Perm (Fin 2),
      (∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
        gramSampleEndpointClass p c=S → c=a ∨ c=b) ∧
      (∀ u : Fin 2,W.val.val (gramEndpointSlot a u)=gramEndpointSlot b (E u)) ∧
      (∀ u : Fin 2,W.val.val (gramEndpointSlot b u)=gramEndpointSlot a (E.symm u)) ∧
      (∀ u : Fin 2,Quotient.mk p.coordinate (b.1,E u)=Quotient.mk p.coordinate (a.1,u)) ∧
      ({Quotient.mk p.coordinate (a.1,0),Quotient.mk p.coordinate (a.1,1)} : Finset _) =
        {Quotient.mk p.coordinate (b.1,0),Quotient.mk p.coordinate (b.1,1)} := by
  obtain ⟨b,hb,hsb,hbe,hcover⟩ := gramIntrinsicCoreSample_two_dirty_endpoints p W v S hS hv a ha hsa
  let E := gramDirtyEndpointPortEquiv p W S a b ha hsa hcover
  have hcoord (u : Fin 2) : Quotient.mk p.coordinate (b.1,E u)=Quotient.mk p.coordinate (a.1,u) :=
    gram_dirty_endpoint_coordinate_eq p W S a b ha hsa hcover u
  refine ⟨b,hb,hsb,hbe,E,hcover,?_,?_,hcoord,?_⟩
  · intro u
    exact gram_dirty_endpoint_mate p W S a b ha hsa hcover u
  · intro u
    exact gram_dirty_endpoint_reverse_mate p W S a b ha hsa hcover u
  · exact (coordinate_pair_eq_of_port_equiv p a.1 b.1 E hcoord).symm

/-- Unordered coordinate-pair propagation between arbitrary two actual
nonloop dirty edges at an interior core sample. -/
theorem gramIntrinsicCoreSample_dirty_pair_propagates {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (a b : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicDirtyOriginalEdges p)
    (hb : b.1∈gramIntrinsicDirtyOriginalEdges p) (hsa : gramSampleEndpointClass p a=S)
    (hsb : gramSampleEndpointClass p b=S) (hab : b.1≠a.1) :
    ({Quotient.mk p.coordinate (a.1,0),Quotient.mk p.coordinate (a.1,1)} : Finset _) =
      {Quotient.mk p.coordinate (b.1,0),Quotient.mk p.coordinate (b.1,1)} := by
  have hcover := gramIntrinsicCoreSample_dirty_endpoint_cover p W v S hS hv a b ha hb hsa hsb hab
  let E := gramDirtyEndpointPortEquiv p W S a b ha hsa hcover
  exact (coordinate_pair_eq_of_port_equiv p a.1 b.1 E
    (gram_dirty_endpoint_coordinate_eq p W S a b ha hsa hcover)).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
