import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.glued.intrinsic_tagged_ports

/-! # Source core ports survive an actual leading interval insertion

The retained edge map preserves the literal outgoing endpoint. Every
core source port is exterior; a local leading block cannot lie in the
canonical core. The equality is on the original edge-position sets.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
variable (p : GramWickPattern n) (q : GramWickPattern (k-n))
variable (W : GramPatternPairing p) (V : GramPatternPairing q)
variable (hδ : gramDimensionDeficit p=0)
include hn0 hq0 hδ

local notation "G" => gramClosedIntervalGluedPattern hk a hn p q W V
local notation "H" => gramMinimalPattern V
local notation "E" => gramClosedIntervalIntrinsicGraphWedge hk a hn hn0 hq0 p q W V hδ
local notation "C" => gramGluedIntrinsicCoreVertexEquiv hk a hn hn0 hq0 p q W V hδ
local notation "ι" => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
local notation "hc" => gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ V.val

theorem gramGluedCoreSourcePort_mem_iff (i : Fin (k-n)) :
    ι i∈gramIntrinsicCoreSourcePorts G ↔ i∈gramIntrinsicCoreSourcePorts H := by
  rw [mem_gramIntrinsicCoreSourcePorts_iff_endpoint,
    mem_gramIntrinsicCoreSourcePorts_iff_endpoint]
  constructor
  · rintro ⟨u,v,he⟩
    obtain ⟨u,rfl⟩ := (C).surjective u
    obtain ⟨v,rfl⟩ := (C).surjective v
    refine ⟨u,v,?_⟩
    apply Sym2.map.injective (E).right.injective
    have ht := gramGluedExteriorEndpointEdge hk a hn hn0 hq0 p q W V hc (i,0)
    change gramIntrinsicEndpointEdge G (ι i,0)=Sym2.map (E).right
      (gramIntrinsicEndpointEdge H (i,0)) at ht
    rw [←ht,he]
    rw [Sym2.map_mk,
      gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ u,
      gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ v]
  · rintro ⟨u,v,he⟩
    refine ⟨C u,C v,?_⟩
    have ht := gramGluedExteriorEndpointEdge hk a hn hn0 hq0 p q W V hc (i,0)
    change gramIntrinsicEndpointEdge G (ι i,0)=Sym2.map (E).right
      (gramIntrinsicEndpointEdge H (i,0)) at ht
    rw [ht,he,Sym2.map_mk,
      gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ u,
      gramGluedIntrinsicCoreVertexEquiv_val hk a hn hn0 hq0 p q W V hδ v]

theorem gramGluedCoreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts G=(gramIntrinsicCoreSourcePorts H).image ι := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,v,he⟩ := (mem_gramIntrinsicCoreSourcePorts_iff_endpoint G i).mp hi
    obtain ⟨y,hy⟩ := gramGluedCoreEndpoint_is_exterior hk a hn hn0 hq0 p q W V hδ
      (i,0) u v he
    have hside : y.2=0 := congrArg Prod.snd hy
    have hedge : ι y.1=i := congrArg Prod.fst hy
    refine Finset.mem_image.mpr ⟨y.1,?_,hedge⟩
    exact (gramGluedCoreSourcePort_mem_iff hk a hn hn0 hq0 p q W V hδ y.1).mp
      (hedge.symm ▸ hi)
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (gramGluedCoreSourcePort_mem_iff hk a hn hn0 hq0 p q W V hδ j).mpr hj

theorem gramGluedCoreSourcePorts_card :
    (gramIntrinsicCoreSourcePorts G).card=(gramIntrinsicCoreSourcePorts H).card := by
  rw [gramGluedCoreSourcePorts_eq_image hk a hn hn0 hq0 p q W V hδ]
  exact Finset.card_image_of_injective _ (ι).injective

end
end EllipsoidFitting.Graph.CompressedLiftGram
