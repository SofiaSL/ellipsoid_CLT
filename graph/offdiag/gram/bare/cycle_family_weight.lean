import graph.offdiag.gram.bare.core
import graph.offdiag.gram.minimal
import graph.offdiag.gram.bare.cycle_intrinsic_blocks

/-!
# Cycle family weight

This module collects the following parts, each in its own section:

- `cycle_configurations`: Literal minimal bare-cycle configurations
- `cycle_is_bare`: The canonical raw family genuinely is a bare intrinsic cycle
- `cycle_orientation_code`: Faithful original orientation code of a literal bare cycle
- `cycle_family_equiv`: Exact actual bare-cycle family, with its original two-state choices
- `cycle_family_weight`: Exact numerical weight of all actual undecorated bare configurations
-/

/-! ## `cycle_configurations` -/

section

/-! # Literal minimal bare-cycle configurations

The domain retains the actual original colored matching and its generated
sample and coordinate quotients. Full core coverage is an explicit structural
condition; it is not inferred merely from the absence of attachments.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramBareCycleConfiguration (ell : ℕ) :=
  {C : GramMinimalConfiguration (ell+ell) //
    (∀ v : GramIntrinsicDamagedVertex C.1,GramIntrinsicBridgeCore C.1 v) ∧
      gramIntrinsicCoreAttachments C.1=∅}

noncomputable instance gramBareCycleConfigurationFintype (ell : ℕ) :
    Fintype (GramBareCycleConfiguration ell) := Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_is_bare` -/

section

/-! # The canonical raw family genuinely is a bare intrinsic cycle

Explicit generated sample fibers and actual intrinsic twin blocks force
degree two in the FULL graph. Finite cycle continuation excludes every
bridge, so the canonical core is full; its attachment set is actually empty.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance canonicalBareQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance canonicalBareCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramBareCycle_sample_positions (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (i : Fin ell) :
    gramSamplePositions (gramBareCyclePattern ell π) (Quotient.mk _ (i.castAdd ell))=
      {i.castAdd ell,i.natAdd ell} := by
  classical
  have hpos : 0 < ell := by omega
  let p := gramBareCyclePattern ell π
  let E := gramBareCycleSampleQuotientEquiv ell hpos π
  apply Finset.Subset.antisymm
  · intro e he
    have hh := congrArg E ((mem_gramSamplePositions p _ e).mp he)
    change gramBareCycleSampleLabel ell hpos e=
      gramBareCycleSampleLabel ell hpos (i.castAdd ell) at hh
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
    cases j with
    | inl j =>
        simp only [finSumFinEquiv_apply_left,gramBareCycleSampleLabel_left] at hh ⊢
        subst j
        exact Finset.mem_insert_self _ _
    | inr j =>
        simp only [finSumFinEquiv_apply_right,gramBareCycleSampleLabel_right,
          gramBareCycleSampleLabel_left] at hh ⊢
        subst j
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro e he
    apply (mem_gramSamplePositions p _ e).mpr
    apply E.injective
    rcases Finset.mem_insert.mp he with he|he
    · subst e;rfl
    · have hej : e=i.natAdd ell := Finset.mem_singleton.mp he
      subst e
      exact (gramBareCycleSampleLabel_right ell hpos i).trans
        (gramBareCycleSampleLabel_left ell hpos i).symm

theorem gramBareCycle_sample_positions_card_two (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2))
    (S : Quotient (gramBareCyclePattern ell π).sample) :
    (gramSamplePositions (gramBareCyclePattern ell π) S).card=2 := by
  have hpos : 0 < ell := by omega
  let E := gramBareCycleSampleQuotientEquiv ell hpos π
  let i := E S
  have hS : S=Quotient.mk _ (i.castAdd ell) := E.injective
    (gramBareCycleSampleLabel_left ell hpos i).symm
  rw [hS,gramBareCycle_sample_positions ell hell π]
  apply Finset.card_pair
  intro h
  have hh := congrArg Fin.val h
  change i.val=ell+i.val at hh
  omega

private theorem canonicalBare_block_clean (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2))
    (b : GramIntrinsicDamagedBlock (gramBareCyclePattern ell π)) :
    ∃ B : GramIntrinsicCleanBlocks (gramBareCyclePattern ell π),b=Sum.inl B := by
  cases b with
  | inl B => exact ⟨B,rfl⟩
  | inr e =>
      have hz := congrArg Finset.card (gramBareCycle_dirty_edges_eq_empty ell hell π)
      have hp := Finset.card_pos.mpr ⟨e.val,e.property⟩
      simp only [Finset.card_empty] at hz
      exact False.elim (by omega)

private theorem canonicalBare_block_sample_degree (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2))
    (S : Quotient (gramBareCyclePattern ell π).sample)
    (b : GramIntrinsicDamagedBlock (gramBareCyclePattern ell π)) :
    gramSampleDegree (gramBareCyclePattern ell π)
      (gramIntrinsicDamagedBlockEdges (gramBareCyclePattern ell π) b) S=
      if b∈gramIntrinsicSampleNeighborBlocks (gramBareCyclePattern ell π) S then 2 else 0 := by
  let p := gramBareCyclePattern ell π
  change gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S=
    if b∈gramIntrinsicSampleNeighborBlocks p S then 2 else 0
  obtain ⟨B,rfl⟩ := canonicalBare_block_clean ell hell π b
  have hmem : (Sum.inl B : GramIntrinsicDamagedBlock p)∈gramIntrinsicSampleNeighborBlocks p S ↔
      S∈gramIntrinsicDamagedBlockSamples p (Sum.inl B) := by
    simp only [gramIntrinsicSampleNeighborBlocks,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [hmem]
  change gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=
    if S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) then 2 else 0
  have hd := gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S
  by_cases hm : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)
  · rw [ite_eq_left hm]
    have hp := (mem_gramActiveSamples p _ _).mp hm
    omega
  · rw [ite_eq_right hm]
    have hz : gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=0 := by
      by_contra hz
      exact hm ((mem_gramActiveSamples p _ _).mpr (by omega))
    exact hz

theorem gramBareCycle_full_graph_degree_two (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2))
    (v : GramIntrinsicDamagedVertex (gramBareCyclePattern ell π)) :
    (gramIntrinsicDamagedGraph (gramBareCyclePattern ell π)).degree v=2 := by
  classical
  let p := gramBareCyclePattern ell π
  cases v with
  | inl S =>
      rw [gramIntrinsic_sample_degree]
      have hsum : (∑ b : GramIntrinsicDamagedBlock p,
          gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S)=
            2*(gramIntrinsicSampleNeighborBlocks p S).card := by
        calc
          _=(∑ b : GramIntrinsicDamagedBlock p,
              if b∈gramIntrinsicSampleNeighborBlocks p S then 2 else 0) := by
            apply Finset.sum_congr rfl
            intro b _
            exact canonicalBare_block_sample_degree ell hell π S b
          _=_ := by
            rw [←Finset.sum_filter]
            simp [Nat.mul_comm]
      have hpart := sum_gramIntrinsicBlock_sample_degree p (gramBareCyclePairing ell π) S
      have hp := gramSampleDegree_univ_eq_twice_positions p S
      have hc := gramBareCycle_sample_positions_card_two ell hell π S
      dsimp only [p] at hsum hpart hp
      omega
  | inr b =>
      obtain ⟨B,rfl⟩ := canonicalBare_block_clean ell hell π b
      rw [gramIntrinsic_block_degree]
      change (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)).card=2
      exact (gramIntrinsicCleanBlock_active_card p (gramBareCyclePairing ell π) B).trans
        (gramBareCycle_any_block_support_card_two ell hell π B)

theorem gramBareCycle_full_core (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2))
    (v : GramIntrinsicDamagedVertex (gramBareCyclePattern ell π)) :
    GramIntrinsicBridgeCore (gramBareCyclePattern ell π) v := by
  let p := gramBareCyclePattern ell π
  have hcyc : (gramIntrinsicDamagedGraph p).IsCycles := by
    intro u _
    rw [SimpleGraph.ncard_neighborSet]
    exact gramBareCycle_full_graph_degree_two ell hell π u
  intro x y hxy hbr
  exact False.elim ((SimpleGraph.isBridge_iff.mp hbr)
    (SimpleGraph.IsCycles.reachable_deleteEdges hxy hcyc))

theorem gramBareCycle_attachments_eq_empty (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramIntrinsicCoreAttachments (gramBareCyclePattern ell π)=∅ := by
  classical
  let p := gramBareCyclePattern ell π
  have hd (v : GramIntrinsicCoreVertex p) : (gramIntrinsicCoreGraph p).degree v=2 := by
    have he := (gramBareCoreGraphIso p (gramBareCycle_full_core ell hell π)).degree_eq v
    change (gramIntrinsicDamagedGraph p).degree v.val=(gramIntrinsicCoreGraph p).degree v at he
    exact he.symm.trans (gramBareCycle_full_graph_degree_two ell hell π v.val)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  rcases Finset.mem_union.mp hv with hv|hv
  · have hb := (Finset.mem_filter.mp hv).2
    change (gramIntrinsicCoreGraph p).degree v≤1 ∨3≤(gramIntrinsicCoreGraph p).degree v at hb
    rw [hd] at hb
    omega
  · obtain ⟨e,_,_⟩ := (Finset.mem_filter.mp hv).2
    have hz := congrArg Finset.card (gramBareCycle_dirty_edges_eq_empty ell hell π)
    have hp := Finset.card_pos.mpr ⟨e.val,e.property⟩
    simp only [Finset.card_empty] at hz
    omega

noncomputable def gramBareCycleConfigurationOfOrientation (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) : GramBareCycleConfiguration ell :=
  ⟨⟨gramBareCyclePattern ell π,gramBareCyclePairing ell π,gramBareCyclePattern_minimal ell π⟩,
    gramBareCycle_full_core ell hell π,gramBareCycle_attachments_eq_empty ell hell π⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_orientation_code` -/

section

/-! # Faithful original orientation code of a literal bare cycle

The two-state code is read from the actual original matching. Equality of
this code recovers every original mate, hence also both generated kernels.
Neither the sample kernel nor a separately chosen cyclic ordering is an oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Both source and target use the SAME permutation on each antipodal
pair of original edges. -/
def GramBareCycleOrientationSpec {ell : ℕ} (C : GramBareCycleConfiguration ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) : Prop :=
  (∀ (i : Fin ell) (s u : Fin 2),
    C.val.2.val.val.val (gramEndpointSlot (i.castAdd ell,s) u)=
      gramEndpointSlot (i.natAdd ell,s) (π i u)) ∧
  (∀ (i : Fin ell) (s u : Fin 2),
    C.val.2.val.val.val (gramEndpointSlot (i.natAdd ell,s) u)=
      gramEndpointSlot (i.castAdd ell,s) ((π i).symm u))

theorem gramBareCycle_exists_orientation (ell : ℕ) (hell : 2 ≤ ell)
    (C : GramBareCycleConfiguration ell) :
    ∃ π : Fin ell → Equiv.Perm (Fin 2),GramBareCycleOrientationSpec C π := by
  classical
  have hk : 0 < ell+ell := by omega
  let a : Fin (ell+ell) := ⟨0,hk⟩
  obtain ⟨l,hl,hlen,hm⟩ := gramBareCore_actual_antipodal_mates C.val.1 C.val.2.val
    C.val.2.property hk C.property.1 C.property.2 a
  have he : l=ell := by omega
  subst l
  have hleft (i : Fin ell) : gramChronologicalEdgeAt hk a i.val=i.castAdd ell := by
    apply Fin.ext
    change (0+i.val) % (ell+ell)=i.val
    have hi : i.val < ell+ell := by have hh := i.isLt;omega
    simp only [Nat.zero_add,Nat.mod_eq_of_lt hi]
  have hright (i : Fin ell) : gramChronologicalEdgeAt hk a (i.val+ell)=i.natAdd ell := by
    apply Fin.ext
    change (0+(i.val+ell)) % (ell+ell)=ell+i.val
    have hi : i.val+ell < ell+ell := by have hh := i.isLt;omega
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
    omega
  have hex (i : Fin ell) : ∃ E : Equiv.Perm (Fin 2),
      (∀ s u : Fin 2,C.val.2.val.val.val (gramEndpointSlot (i.castAdd ell,s) u)=
        gramEndpointSlot (i.natAdd ell,s) (E u)) ∧
      (∀ s u : Fin 2,C.val.2.val.val.val (gramEndpointSlot (i.natAdd ell,s) u)=
        gramEndpointSlot (i.castAdd ell,s) (E.symm u)) := by
    have hh := hm i
    dsimp only at hh
    rw [hleft i,hright i] at hh
    obtain ⟨E,hf,hr,_⟩ := hh
    exact ⟨E,hf,hr⟩
  choose π hπ using hex
  exact ⟨π,(fun i => (hπ i).1),(fun i => (hπ i).2)⟩

noncomputable def gramBareCycleOrientationCode (ell : ℕ) (hell : 2 ≤ ell)
    (C : GramBareCycleConfiguration ell) : Fin ell → Equiv.Perm (Fin 2) :=
  Classical.choose (gramBareCycle_exists_orientation ell hell C)

theorem gramBareCycleOrientationCode_spec (ell : ℕ) (hell : 2 ≤ ell)
    (C : GramBareCycleConfiguration ell) :
    GramBareCycleOrientationSpec C (gramBareCycleOrientationCode ell hell C) :=
  Classical.choose_spec (gramBareCycle_exists_orientation ell hell C)

/-- The code reconstructs the original raw colored matching, so its
injectivity recovers the entire generated minimal configuration. -/
theorem gramBareCycleOrientationCode_injective (ell : ℕ) (hell : 2 ≤ ell) :
    Function.Injective (gramBareCycleOrientationCode ell hell) := by
  intro C D hcode
  apply Subtype.ext
  apply gramMinimalConfigurationRaw_injective
  apply Wick.Pairing.ext
  intro x
  change C.val.2.val.val.val x=D.val.2.val.val.val x
  rw [←gramEndpointSlot_eta x]
  rcases gramSlotEndpoint x with ⟨e,s⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  cases j with
  | inl i =>
      simp only [finSumFinEquiv_apply_left]
      rw [(gramBareCycleOrientationCode_spec ell hell C).1,
        (gramBareCycleOrientationCode_spec ell hell D).1,hcode]
  | inr i =>
      simp only [finSumFinEquiv_apply_right]
      rw [(gramBareCycleOrientationCode_spec ell hell C).2,
        (gramBareCycleOrientationCode_spec ell hell D).2,hcode]

theorem gramBareCycleConfiguration_card_le (ell : ℕ) (hell : 2 ≤ ell) :
    Fintype.card (GramBareCycleConfiguration ell) ≤ 2^ell := by
  classical
  have h := Fintype.card_le_of_injective _ (gramBareCycleOrientationCode_injective ell hell)
  simpa only [Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_family_equiv` -/

section

/-! # Exact actual bare-cycle family, with its original two-state choices

The canonical raw constructor is an actual bare minimal configuration.
The actual original orientation code is its inverse, so no extra cycle,
ordering, quotient, or matching multiplicity occurs in this family.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramBareCycleOrientationCode_ofOrientation (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramBareCycleOrientationCode ell hell
      (gramBareCycleConfigurationOfOrientation ell hell π)=π := by
  funext i
  apply Equiv.ext
  intro u
  have h := (gramBareCycleOrientationCode_spec ell hell
    (gramBareCycleConfigurationOfOrientation ell hell π)).1 i 0 u
  change (gramBareCycleRawPairing ell π).val (gramEndpointSlot (i.castAdd ell,0) u)=
    gramEndpointSlot (i.natAdd ell,0)
      (gramBareCycleOrientationCode ell hell
        (gramBareCycleConfigurationOfOrientation ell hell π) i u) at h
  rw [gramBareCycleRawPairing_left] at h
  simpa only [gramEndpointSlot_port] using (congrArg gramSlotPort h).symm

noncomputable def gramBareCycleOrientationEquiv (ell : ℕ) (hell : 2 ≤ ell) :
    GramBareCycleConfiguration ell ≃ (Fin ell → Equiv.Perm (Fin 2)) where
  toFun := gramBareCycleOrientationCode ell hell
  invFun := gramBareCycleConfigurationOfOrientation ell hell
  left_inv C := gramBareCycleOrientationCode_injective ell hell
    (gramBareCycleOrientationCode_ofOrientation ell hell (gramBareCycleOrientationCode ell hell C))
  right_inv := gramBareCycleOrientationCode_ofOrientation ell hell

theorem gramBareCycleConfiguration_card (ell : ℕ) (hell : 2 ≤ ell) :
    Fintype.card (GramBareCycleConfiguration ell)=2^ell := by
  rw [Fintype.card_congr (gramBareCycleOrientationEquiv ell hell)]
  simp only [Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl]

/-- Every actual bare minimal configuration is literally reconstructed,
including both generated kernels and the original raw colored mate. -/
theorem gramBareCycleConfiguration_reconstruct (ell : ℕ) (hell : 2 ≤ ell)
    (C : GramBareCycleConfiguration ell) :
    gramBareCycleConfigurationOfOrientation ell hell
      (gramBareCycleOrientationCode ell hell C)=C :=
  (gramBareCycleOrientationEquiv ell hell).left_inv C

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_family_weight` -/

section

/-! # Exact numerical weight of all actual undecorated bare configurations

The same original configurations are reindexed by their genuine Fin2 code.
All finite numerical coincidences are retained. This supplies the bare core
coefficient; attachment summation is still needed before a spectral bound.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramBareCycleConfiguration_weight_sum (ell : ℕ) (hell : 2≤ ell)
    (d m : ℕ) (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑ C : GramBareCycleConfiguration ell,
      gramGeneratedColorWeight (gramMinimalConfigurationRaw C.val) d m)=
        (gramFiniteFeatureScale d*γ)^ell := by
  calc
    _=∑π : Fin ell → Equiv.Perm (Fin 2),
        gramGeneratedColorWeight (gramMinimalConfigurationRaw
          (gramBareCycleConfigurationOfOrientation ell hell π).val) d m :=
      (((gramBareCycleOrientationEquiv ell hell).symm).sum_comp
        (fun C => gramGeneratedColorWeight (gramMinimalConfigurationRaw C.val) d m)).symm
    _=∑π : Fin ell → Equiv.Perm (Fin 2),
        gramGeneratedColorWeight (gramBareCycleRawPairing ell π) d m := by
      apply Finset.sum_congr rfl
      intro π _
      rfl
    _=_ := gramBareCycleGeneratedColorWeight_sum_orientations ell (by omega) d m hd hcal

end EllipsoidFitting.Graph.CompressedLiftGram

end
