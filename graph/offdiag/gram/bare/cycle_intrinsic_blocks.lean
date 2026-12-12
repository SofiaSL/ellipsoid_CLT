import graph.offdiag.gram.bare.cycle
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.finite.leading
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Cycle intrinsic blocks

This module collects the following parts, each in its own section:

- `cycle_finite_weight`: Exact finite numerical weight of the actual bare-cycle orientation family
- `cycle_intrinsic_blocks`: The actual intrinsic clean blocks of the canonical two-revolution raw family
-/

/-! ## `cycle_finite_weight` -/

section

/-! # Exact finite numerical weight of the actual bare-cycle orientation family

Sample labels are arbitrary. Every actual two-class block has its own proper
ordered pair of coordinate colors; colors from different blocks may coincide.
The two original port orientations per block give exactly (a*gamma)^ell.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem bare_color_port_injective {ell d : ℕ} (π : Fin ell → Equiv.Perm (Fin 2))
    (L : GramGeneratedCoordinateClassLabels (gramBareCycleRawPairing ell π) d) (i : Fin ell) :
    Function.Injective (fun u : Fin 2 => L.val (Quotient.mk _ (i.castAdd ell,u))) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (L.property (i.castAdd ell) h)
  · exact False.elim (L.property (i.castAdd ell) h.symm)
  · rfl

noncomputable def gramBareCycleCoordinateColorsEquiv (ell d : ℕ)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramGeneratedCoordinateClassLabels (gramBareCycleRawPairing ell π) d ≃
      (Fin ell → (Fin 2 ↪ Fin d)) where
  toFun L i := ⟨fun u => L.val (Quotient.mk _ (i.castAdd ell,u)),bare_color_port_injective π L i⟩
  invFun F := ⟨fun C => F (gramBareCycleCoordinateQuotientEquiv ell π C).1
      (gramBareCycleCoordinateQuotientEquiv ell π C).2,by
    intro e he
    obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
    cases e with
    | inl i =>
      simp only [finSumFinEquiv_apply_left,gramBareCycleCoordinateQuotientEquiv_mk,
        gramBareCycleCoordinateLabel_left] at he
      have hh : (0 : Fin 2)=1 := (F i).injective he
      norm_num at hh
    | inr i =>
      simp only [finSumFinEquiv_apply_right,gramBareCycleCoordinateQuotientEquiv_mk,
        gramBareCycleCoordinateLabel_right] at he
      have hh : (0 : Fin 2)=1 := (π i).symm.injective ((F i).injective he)
      norm_num at hh⟩
  left_inv L := by
    apply Subtype.ext
    funext C
    induction C using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨e,u⟩
      obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
      cases e with
      | inl i =>
        simp only [finSumFinEquiv_apply_left,gramBareCycleCoordinateQuotientEquiv_mk,
          gramBareCycleCoordinateLabel_left]
        rfl
      | inr i =>
        simp only [finSumFinEquiv_apply_right,gramBareCycleCoordinateQuotientEquiv_mk,
          gramBareCycleCoordinateLabel_right]
        change L.val (Quotient.mk _ (i.castAdd ell,(π i).symm u))=
          L.val (Quotient.mk _ (i.natAdd ell,u))
        simpa only [gramBareCycleCoordinateLabel_right] using
          congrArg L.val (Quotient.sound (gramBareCycleCoordinateSetoid_normalize ell π
            (i.natAdd ell,u))).symm
  right_inv F := by
    funext i
    apply Function.Embedding.ext
    intro u
    simp only [gramBareCycleCoordinateQuotientEquiv_mk,gramBareCycleCoordinateLabel_left]
    rfl

 theorem gramBareCycleCoordinateColors_card (ell d : ℕ) (π : Fin ell → Equiv.Perm (Fin 2)) :
    Nat.card (GramGeneratedCoordinateClassLabels (gramBareCycleRawPairing ell π) d)=
      (d*(d-1))^ell := by
  rw [Nat.card_congr (gramBareCycleCoordinateColorsEquiv ell d π),Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  rw [Nat.mul_comm]

 theorem gramBareCycleGeneratedClassLabels_card (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (d m : ℕ) :
    Nat.card (GramGeneratedClassLabels (gramBareCycleRawPairing ell π) d m)=
      m^ell*(d*(d-1))^ell := by
  rw [gramGeneratedClassLabels_card,gramBareCycleSampleClasses_card ell hℓ π,gramBareCycleCoordinateColors_card]

 theorem gramBareCycleGeneratedColorWeight (ell : ℕ) (hℓ : 0< ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (d m : ℕ) :
    gramGeneratedColorWeight (gramBareCycleRawPairing ell π) d m=
      ((m : ℝ)*(d : ℝ)*((d-1 : ℕ) : ℝ)*(d : ℝ)⁻¹^4)^ell := by
  unfold gramGeneratedColorWeight
  rw [gramBareCycleGeneratedClassLabels_card ell hℓ π]
  simp only [Nat.cast_mul,Nat.cast_pow,show 2*(ell+ell)=4*ell by omega,pow_mul,mul_pow]
  ring

 theorem gramBareCycleGeneratedColorWeight_sum_orientations (ell : ℕ) (hℓ : 0< ell)
    (d m : ℕ) (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑π : Fin ell → Equiv.Perm (Fin 2),gramGeneratedColorWeight (gramBareCycleRawPairing ell π) d m)=
      (gramFiniteFeatureScale d*γ)^ell := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  simp only [gramBareCycleGeneratedColorWeight ell hℓ,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_pow]
  congr 1
  rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_one,←hcal]
  unfold gramFiniteFeatureScale
  field_simp [hd0]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_intrinsic_blocks` -/

section

/-! # The actual intrinsic clean blocks of the canonical two-revolution raw family

Every original coordinate support consists of its two original half-period
edges. The actual generated coordinate relation proves connectivity; literal
sample endpoints prove two-regularity. Thus these are genuine intrinsic
blocks rather than an externally supplied block decomposition.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance bareBlockQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramBareCycle_coordinate_support (ell : ℕ) (π : Fin ell → Equiv.Perm (Fin 2))
    (i : Fin ell) (u : Fin 2) :
    coordinateEdgeSupport (gramBareCyclePattern ell π)
      (Quotient.mk _ (i.castAdd ell,u))={i.castAdd ell,i.natAdd ell} := by
  classical
  let p := gramBareCyclePattern ell π
  let E := gramBareCycleCoordinateQuotientEquiv ell π
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ e).mp he
    have hh := congrArg E hv
    change gramBareCycleCoordinateLabel ell π (e,v)=
      gramBareCycleCoordinateLabel ell π (i.castAdd ell,u) at hh
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
    cases j with
    | inl j =>
        simp only [finSumFinEquiv_apply_left,gramBareCycleCoordinateLabel_left] at hh ⊢
        have hj : j=i := congrArg Prod.fst hh
        subst j
        exact Finset.mem_insert_self _ _
    | inr j =>
        simp only [finSumFinEquiv_apply_right,gramBareCycleCoordinateLabel_right,
          gramBareCycleCoordinateLabel_left] at hh ⊢
        have hj : j=i := congrArg Prod.fst hh
        subst j
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro e he
    rcases Finset.mem_insert.mp he with he|he
    · subst e
      exact (mem_coordinateEdgeSupport_iff_exists p _ _).mpr ⟨u,rfl⟩
    · have hej : e=i.natAdd ell := Finset.mem_singleton.mp he
      subst e
      apply (mem_coordinateEdgeSupport_iff_exists p _ _).mpr
      refine ⟨π i u,E.injective ?_⟩
      change gramBareCycleCoordinateLabel ell π (i.natAdd ell,π i u)=
        gramBareCycleCoordinateLabel ell π (i.castAdd ell,u)
      simp only [gramBareCycleCoordinateLabel_right,gramBareCycleCoordinateLabel_left,
        Equiv.symm_apply_apply]

theorem gramBareCycle_endpoints_align (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (i : Fin ell) :
    Quotient.mk (gramBareCyclePattern ell π).sample (i.natAdd ell)=
      Quotient.mk (gramBareCyclePattern ell π).sample (i.castAdd ell) ∧
    Quotient.mk (gramBareCyclePattern ell π).sample (nextIndex (i.natAdd ell))=
      Quotient.mk (gramBareCyclePattern ell π).sample (nextIndex (i.castAdd ell)) ∧
    Quotient.mk (gramBareCyclePattern ell π).sample (i.castAdd ell)≠
      Quotient.mk (gramBareCyclePattern ell π).sample (nextIndex (i.castAdd ell)) := by
  have hpos : 0 < ell := by omega
  let E := gramBareCycleSampleQuotientEquiv ell hpos π
  refine ⟨E.injective ?_,E.injective ?_,?_⟩
  · exact (gramBareCycleSampleLabel_right ell hpos i).trans
      (gramBareCycleSampleLabel_left ell hpos i).symm
  · exact (gramBareCycleSampleLabel_next_right ell hpos i).trans
      (gramBareCycleSampleLabel_next_left ell hpos i).symm
  · intro h
    have hh := congrArg E h
    change gramBareCycleSampleLabel ell hpos (i.castAdd ell)=
      gramBareCycleSampleLabel ell hpos (nextIndex (i.castAdd ell)) at hh
    rw [gramBareCycleSampleLabel_left,gramBareCycleSampleLabel_next_left] at hh
    have hv := congrArg Fin.val hh
    change i.val=(i.val+1)%ell at hv
    have hi : i.val+1≤ ell := by omega
    rcases lt_or_eq_of_le hi with hi|hi
    · rw [Nat.mod_eq_of_lt hi] at hv;omega
    · rw [hi,Nat.mod_self] at hv;omega

private theorem bareCycle_pair_degree_zero_or_two (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (i : Fin ell)
    (S : Quotient (gramBareCyclePattern ell π).sample) :
    gramSampleDegree (gramBareCyclePattern ell π) {i.castAdd ell,i.natAdd ell} S=0 ∨
      gramSampleDegree (gramBareCyclePattern ell π) {i.castAdd ell,i.natAdd ell} S=2 := by
  have hne : i.castAdd ell≠i.natAdd ell := by
    intro h
    have hh := congrArg Fin.val h
    change i.val=ell+i.val at hh
    omega
  obtain ⟨hsrc,htgt,hn⟩ := gramBareCycle_endpoints_align ell hell π i
  rw [gramSampleDegree_eq_sum_edges,Finset.sum_pair hne,hsrc,htgt]
  by_cases hs : Quotient.mk (gramBareCyclePattern ell π).sample (i.castAdd ell)=S
  · have ht : Quotient.mk (gramBareCyclePattern ell π).sample (nextIndex (i.castAdd ell))≠S :=
      fun ht => hn (hs.trans ht.symm)
    simp only [hs,ht,ite_true,ite_false,add_zero]
    exact Or.inr trivial
  · by_cases ht : Quotient.mk (gramBareCyclePattern ell π).sample (nextIndex (i.castAdd ell))=S
    · simp only [hs,ht,ite_true,ite_false,zero_add]
      exact Or.inr trivial
    · simp only [hs,ht,ite_false,zero_add]
      exact Or.inl trivial

noncomputable def gramBareCycleIntrinsicBlock (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (i : Fin ell) :
    GramIntrinsicCleanBlocks (gramBareCyclePattern ell π) := by
  let p := gramBareCyclePattern ell π
  let C0 := Quotient.mk p.coordinate (i.castAdd ell,0)
  let C1 := Quotient.mk p.coordinate (i.castAdd ell,1)
  have hne : C0≠C1 := fun h => p.coordinate_distinct _ (Quotient.exact h)
  refine ⟨{C0,C1},Finset.card_pair hne,?_⟩
  have hs (C : Quotient p.coordinate) (hC : C∈({C0,C1} : Finset _)) :
      coordinateEdgeSupport p C={i.castAdd ell,i.natAdd ell} := by
    rcases Finset.mem_insert.mp hC with hC|hC
    · rw [hC];exact gramBareCycle_coordinate_support ell π i 0
    · rw [Finset.mem_singleton.mp hC];exact gramBareCycle_coordinate_support ell π i 1
  intro C hC
  refine ⟨gramCoordinateSupport_nonempty p C,
    gramCoordinateSupport_connected_of_generated_coordinate p (gramBareCyclePairing ell π) rfl C,?_,?_⟩
  · intro S
    rw [hs C hC]
    exact bareCycle_pair_degree_zero_or_two ell hell π i S
  · intro D hD
    exact (hs D hD).trans (hs C hC).symm

theorem gramBareCycleIntrinsicBlock_edges (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (i : Fin ell) :
    gramIntrinsicCleanBlockEdges (gramBareCyclePattern ell π)
      (gramBareCycleIntrinsicBlock ell hell π i)={i.castAdd ell,i.natAdd ell} := by
  rw [gramIntrinsicCleanBlockEdges_eq_support _ _ (Quotient.mk _ (i.castAdd ell,0))
    (Finset.mem_insert_self _ _)]
  exact gramBareCycle_coordinate_support ell π i 0

theorem gramBareCycle_dirty_edges_eq_empty (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    gramIntrinsicDirtyOriginalEdges (gramBareCyclePattern ell π)=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hn := (Finset.mem_sdiff.mp he).2
  apply hn
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  cases j with
  | inl i =>
      apply Finset.mem_biUnion.mpr
      refine ⟨gramBareCycleIntrinsicBlock ell hell π i,Finset.mem_univ _,?_⟩
      rw [gramBareCycleIntrinsicBlock_edges,finSumFinEquiv_apply_left]
      exact Finset.mem_insert_self _ _
  | inr i =>
      apply Finset.mem_biUnion.mpr
      refine ⟨gramBareCycleIntrinsicBlock ell hell π i,Finset.mem_univ _,?_⟩
      rw [gramBareCycleIntrinsicBlock_edges,finSumFinEquiv_apply_right]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem gramBareCycle_any_block_support_card_two (ell : ℕ) (hell : 2 ≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramBareCyclePattern ell π)) :
    (gramIntrinsicCleanBlockEdges (gramBareCyclePattern ell π) B).card=2 := by
  let p := gramBareCyclePattern ell π
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty p B
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin ell⊕Fin ell≃Fin (ell+ell)).surjective e
  let i : Fin ell := match j with | .inl i => i | .inr i => i
  have hEq : B=gramBareCycleIntrinsicBlock ell hell π i := by
    apply Subtype.ext
    cases j with
    | inl i =>
        exact (gramIntrinsicCleanBlock_edge_pair p B _ he).symm
    | inr i =>
        have heD : i.natAdd ell∈gramIntrinsicCleanBlockEdges p
            (gramBareCycleIntrinsicBlock ell hell π i) := by
          rw [gramBareCycleIntrinsicBlock_edges]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (gramIntrinsicCleanBlock_edge_pair p B _ he).symm.trans
          (gramIntrinsicCleanBlock_edge_pair p _ _ heD)
  rw [hEq,gramBareCycleIntrinsicBlock_edges]
  apply Finset.card_pair
  intro h
  have hh := congrArg Fin.val h
  change i.val=ell+i.val at hh
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
