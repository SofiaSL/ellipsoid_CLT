import graph.offdiag.gram.clean.block_restriction

/-! # Isolated clean coordinate pairs and the true dirty class domain

Every clean anchor contributes two distinct classes that occur only as a
paired conflict. The remaining coordinate classes are the actual complement,
not a new partition. There are at most three times the original deficit.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance cleanClassQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramCleanCoordinatePort {k : ℕ} (p : GramWickPattern k) :=
  (gramCleanAnchorEdges p)×Fin 2

def gramCleanCoordinateClass {k : ℕ} (p : GramWickPattern k)
    (a : GramCleanCoordinatePort p) : Quotient p.coordinate :=
  Quotient.mk p.coordinate (a.1.val,a.2)

theorem gramCleanCoordinateClass_injective {k : ℕ} (p : GramWickPattern k) :
    Function.Injective (gramCleanCoordinateClass p) := by
  intro a b h
  have hm : a.1.val∈coordinateEdgeSupport p (gramCleanCoordinateClass p b)\gramDiscoveryTreeEdges p :=
    Finset.mem_sdiff.mpr ⟨(mem_coordinateEdgeSupport_iff_exists p _ _).mpr ⟨a.2,h⟩,
      ((mem_gramCleanAnchorEdges p _).mp a.1.property).1⟩
  change a.1.val∈coordinateEdgeSupport p (Quotient.mk p.coordinate (b.1.val,b.2))\gramDiscoveryTreeEdges p at hm
  rw [gramCoordinateSupport_singleton_of_portCount_one p b.1.val
    ((mem_gramCleanAnchorEdges p _).mp b.1.property).1 b.2
    (gramCleanAnchor_portCount p _ b.1.property b.2)] at hm
  have he : a.1.val=b.1.val := Finset.mem_singleton.mp hm
  apply Prod.ext
  · exact Subtype.ext he
  · apply gramCoordinateClass_port_injective p a.1.val
    change Quotient.mk p.coordinate (a.1.val,a.2)=Quotient.mk p.coordinate (b.1.val,b.2) at h
    simpa only [he] using h

noncomputable def gramCleanCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) := Finset.univ.image (gramCleanCoordinateClass p)
noncomputable def gramDirtyCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) := Finset.univ\gramCleanCoordinateClasses p
noncomputable abbrev GramDirtyCoordinateClass {k : ℕ} (p : GramWickPattern k) := gramDirtyCoordinateClasses p

theorem mem_gramCleanCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    C∈gramCleanCoordinateClasses p ↔ ∃ a : GramCleanCoordinatePort p,gramCleanCoordinateClass p a=C := by
  simp only [gramCleanCoordinateClasses,Finset.mem_image,Finset.mem_univ,true_and]
theorem mem_gramDirtyCoordinateClasses {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) :
    C∈gramDirtyCoordinateClasses p ↔ C∉gramCleanCoordinateClasses p := by
  simp only [gramDirtyCoordinateClasses,Finset.mem_sdiff,Finset.mem_univ,true_and]

theorem gramCleanCoordinateClass_edge_pair {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (b : Fin k) (v : Fin 2)
    (hc : Quotient.mk p.coordinate (b,v)∈gramCleanCoordinateClasses p) :
    ∃ e : gramCleanAnchorEdges p,
      ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
        Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)} := by
  obtain ⟨⟨e,u⟩,hu⟩ := (mem_gramCleanCoordinateClasses p _).mp hc
  have hm : b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,u)) :=
    (mem_coordinateEdgeSupport_iff_exists p _ b).mpr ⟨v,hu.symm⟩
  have hb : b∈gramCleanSupport p e.val := by
    fin_cases u
    · exact hm
    · change b∈coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,1)) at hm
      rw [←gramCleanSupport_twins p W e.val e.property] at hm
      exact hm
  exact ⟨e,gramCleanSupport_twin_capacity p W e.val e.property b hb⟩

/-- Every original coordinate conflict is an isolated clean pair or lies
entirely in the actual dirty class domain. -/
theorem gramCoordinateConflict_clean_or_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (b : Fin k) :
    (∃ e : gramCleanAnchorEdges p,
      ({Quotient.mk p.coordinate (b,0),Quotient.mk p.coordinate (b,1)} :
        Finset (Quotient p.coordinate))=
      {Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)}) ∨
    (Quotient.mk p.coordinate (b,0)∈gramDirtyCoordinateClasses p ∧
      Quotient.mk p.coordinate (b,1)∈gramDirtyCoordinateClasses p) := by
  by_cases h0 : Quotient.mk p.coordinate (b,0)∈gramCleanCoordinateClasses p
  · exact Or.inl (gramCleanCoordinateClass_edge_pair p W b 0 h0)
  by_cases h1 : Quotient.mk p.coordinate (b,1)∈gramCleanCoordinateClasses p
  · exact Or.inl (gramCleanCoordinateClass_edge_pair p W b 1 h1)
  exact Or.inr ⟨(mem_gramDirtyCoordinateClasses p _).mpr h0,
    (mem_gramDirtyCoordinateClasses p _).mpr h1⟩

noncomputable def gramSingletonDirtyCoordinateClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.coordinate) :=
  (gramDirtyCoordinateClasses p).filter (fun C => gramCoordinateNonTreePortCount p C=1)

noncomputable def gramSingletonDirtyAnchor {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : gramSingletonDirtyCoordinateClasses p) : Fin k :=
  Classical.choose (Finset.card_pos.mp (gramCoordinateSupport_nonTree_card_pos p W C.val))

theorem gramSingletonDirtyAnchor_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : gramSingletonDirtyCoordinateClasses p) :
    gramSingletonDirtyAnchor p W C∈coordinateEdgeSupport p C.val\gramDiscoveryTreeEdges p :=
  Classical.choose_spec (Finset.card_pos.mp (gramCoordinateSupport_nonTree_card_pos p W C.val))

theorem gramSingletonDirtyAnchor_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : gramSingletonDirtyCoordinateClasses p) :
    gramSingletonDirtyAnchor p W C∈gramDirtyAnchorEdges p := by
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp (gramSingletonDirtyAnchor_mem p W C)
  refine (mem_gramDirtyAnchorEdges p _).mpr ⟨hn,?_⟩
  intro hclean
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ _).mp hs
  have hc := (mem_gramCleanCoordinateClasses p C.val).mpr ⟨(⟨_,hclean⟩,u),hu⟩
  exact (mem_gramDirtyCoordinateClasses p C.val).mp (Finset.mem_filter.mp C.property).1 hc

theorem gramSingletonDirtyAnchor_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) : Function.Injective (gramSingletonDirtyAnchor p W) := by
  intro C D he
  by_contra hne
  have hCD : C.val≠D.val := fun h => hne (Subtype.ext h)
  obtain ⟨hCs,hn⟩ := Finset.mem_sdiff.mp (gramSingletonDirtyAnchor_mem p W C)
  obtain ⟨hDs,_⟩ := Finset.mem_sdiff.mp (gramSingletonDirtyAnchor_mem p W D)
  rw [←he] at hDs
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ _).mp hCs
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p _ _).mp hDs
  have hC := (Finset.mem_filter.mp C.property).2
  have hD := (Finset.mem_filter.mp D.property).2
  have hclean : gramSingletonDirtyAnchor p W C∈gramCleanAnchorEdges p := by
    apply (mem_gramCleanAnchorEdges p _).mpr
    refine ⟨hn,?_⟩
    fin_cases u <;> fin_cases v
    · exact False.elim (hCD (hu.symm.trans hv))
    · change Quotient.mk p.coordinate (gramSingletonDirtyAnchor p W C,0)=C.val at hu
      change Quotient.mk p.coordinate (gramSingletonDirtyAnchor p W C,1)=D.val at hv
      exact ⟨by rw [hu];exact hC,by rw [hv];exact hD⟩
    · change Quotient.mk p.coordinate (gramSingletonDirtyAnchor p W C,1)=C.val at hu
      change Quotient.mk p.coordinate (gramSingletonDirtyAnchor p W C,0)=D.val at hv
      exact ⟨by rw [hv];exact hD,by rw [hu];exact hC⟩
    · exact False.elim (hCD (hu.symm.trans hv))
  exact ((mem_gramDirtyAnchorEdges p _).mp (gramSingletonDirtyAnchor_dirty p W C)).2 hclean

theorem gramSingletonDirtyCoordinateClasses_card_le_dirtyAnchors {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    (gramSingletonDirtyCoordinateClasses p).card≤(gramDirtyAnchorEdges p).card := by
  let f : gramSingletonDirtyCoordinateClasses p → gramDirtyAnchorEdges p :=
    fun C => ⟨gramSingletonDirtyAnchor p W C,gramSingletonDirtyAnchor_dirty p W C⟩
  have hi : Function.Injective f := by
    intro C D h
    exact gramSingletonDirtyAnchor_injective p W (congrArg Subtype.val h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- The full remaining conflict graph has at most three delta vertices;
its coloring condition remains the genuine original-edge condition. -/
theorem gramDirtyCoordinateClasses_card_le_three_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyCoordinateClasses p).card≤3*(gramDimensionDeficit p).toNat := by
  have hsub : gramDirtyCoordinateClasses p⊆
      gramBadCoordinateClasses p∪gramSingletonDirtyCoordinateClasses p := by
    intro C hC
    have hp := gramCoordinateSupport_nonTree_card_pos p W C
    change 0 < gramCoordinateNonTreePortCount p C at hp
    by_cases hb : 2≤ gramCoordinateNonTreePortCount p C
    · exact Finset.mem_union_left _ ((mem_gramBadCoordinateClasses p C).mpr hb)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC,by omega⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hb := gramBadCoordinateClasses_card_le_deficit p W hk
  have hs := gramSingletonDirtyCoordinateClasses_card_le_dirtyAnchors p W
  have hd := gramDirtyAnchorEdges_card_le_two_deficit p W hk
  omega

theorem gramCleanCoordinateClasses_card {k : ℕ} (p : GramWickPattern k) :
    (gramCleanCoordinateClasses p).card=2*(gramCleanAnchorEdges p).card := by
  rw [gramCleanCoordinateClasses,Finset.card_image_of_injective _
    (gramCleanCoordinateClass_injective p)]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  omega

theorem gramCoordinateClasses_clean_dirty_card {k : ℕ} (p : GramWickPattern k) :
    2*(gramCleanAnchorEdges p).card+(gramDirtyCoordinateClasses p).card=
      Nat.card (Quotient p.coordinate) := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (gramCleanCoordinateClasses p))
  change (gramDirtyCoordinateClasses p).card+(gramCleanCoordinateClasses p).card=_ at h
  rw [gramCleanCoordinateClasses_card p] at h
  simpa only [Nat.card_eq_fintype_card,Finset.card_univ,Nat.add_comm] using h

end EllipsoidFitting.Graph.CompressedLiftGram
