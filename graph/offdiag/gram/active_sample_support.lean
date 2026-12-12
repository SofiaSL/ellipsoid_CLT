import graph.offdiag.gram.quotient_extensions
import graph.offdiag.gram.coordinate.ports

/-!
# Active sample support

This module collects the following parts, each in its own section:

- `dimension_deficit`: Nonnegative Gram Wick deficit from the actual chronological tree
- `even_incidence`: Actual even incidence of a Gram coordinate class
- `active_sample_support`: The discovery forest omits an active sample class
-/

/-! ## `dimension_deficit` -/

section

/-! # Nonnegative Gram Wick deficit from the actual chronological tree

A coordinate class supported only on discovery-tree edges has a sample
class of maximal first rank. Both ends of any mate there must lie on its
unique incoming tree edge. Distinct coordinates and the target-side port
then force equality of original Hermite colors, a contradiction. Each
coordinate class therefore consumes a non-tree coordinate occurrence.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

private noncomputable def gramSampleRank {k : ℕ} (p : GramWickPattern k) (x : GramTraceFactor k) : ℕ :=
  (gramSampleFirst p (Quotient.mk p.sample (gramFactorSample x))).val

private theorem maximal_tree_factor_is_target {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (R : ℕ) (x : GramTraceFactor k)
    (he : x.1∈gramDiscoveryTreeEdges p)
    (hc : Quotient.mk p.coordinate (gramFactorCoordinate x)=C)
    (hrank : gramSampleRank p x=R)
    (hmax : ∀ z : GramTraceFactor k,
      Quotient.mk p.coordinate (gramFactorCoordinate z)=C → gramSampleRank p z≤ R) :
    ¬x.2.val<2 := by
  intro hleft
  have hco : Quotient.mk p.coordinate (gramFactorCoordinate (gramCoordinateFlipFactor x))=C := by
    rw [gramCoordinateFlipFactor_coordinate]
    exact hc
  have hb := hmax (gramCoordinateFlipFactor x) hco
  have ht := gramDiscoveryTree_rank_lt p x.1 he
  dsimp only [gramSampleRank] at hb hrank
  rw [gramCoordinateFlipFactor_sample_of_source x hleft] at hb
  rw [gramFactorSample_of_source x hleft] at hrank
  omega

/-- Every full numerical coordinate class has an actual physical occurrence
outside the chronological discovery tree. No cycle cover is supplied. -/
theorem gram_coordinate_class_has_nonTree_occurrence {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    ∃ a : GramCoordinateOccurrence k,Quotient.mk p.coordinate a=C ∧
      a.1∉gramDiscoveryTreeEdges p := by
  by_contra hn
  have hall (x : GramTraceFactor k)
      (hx : Quotient.mk p.coordinate (gramFactorCoordinate x)=C) :
      x.1∈gramDiscoveryTreeEdges p := by
    by_contra he
    exact hn ⟨gramFactorCoordinate x,hx,he⟩
  let F : Finset (GramTraceFactor k) :=
    Finset.univ.filter (fun x => Quotient.mk p.coordinate (gramFactorCoordinate x)=C)
  have hF : F.Nonempty := by
    induction C using Quotient.inductionOn with
    | h a =>
      refine ⟨gramCoordinateLeftFactor a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [gramCoordinateLeftFactor_coordinate]
  obtain ⟨x,hx,hmax⟩ := F.exists_max_image (gramSampleRank p) hF
  have hxc : Quotient.mk p.coordinate (gramFactorCoordinate x)=C := (Finset.mem_filter.mp hx).2
  have hmax' (z : GramTraceFactor k)
      (hz : Quotient.mk p.coordinate (gramFactorCoordinate z)=C) :
      gramSampleRank p z≤ gramSampleRank p x :=
    hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  have hxt : ¬x.2.val<2 :=
    maximal_tree_factor_is_target p C _ x (hall x hxc) hxc rfl hmax'
  let a := gramFactorSlot x
  let y : GramTraceFactor k := (W.val.val a).1
  have hys : Quotient.mk p.sample (gramFactorSample y)=
      Quotient.mk p.sample (gramFactorSample x) := congrArg Prod.fst (W.property a)
  have hyc : Quotient.mk p.coordinate (gramFactorCoordinate y)=C :=
    (congrArg Prod.snd (W.property a)).trans hxc
  have hyrank : gramSampleRank p y=gramSampleRank p x :=
    congrArg (fun A => (gramSampleFirst p A).val) hys
  have hyt : ¬y.2.val<2 :=
    maximal_tree_factor_is_target p C _ y (hall y hyc) hyc hyrank hmax'
  have htarget : Quotient.mk p.sample (nextIndex x.1)=
      Quotient.mk p.sample (nextIndex y.1) := by
    rw [←gramFactorSample_of_target x hxt,←gramFactorSample_of_target y hyt]
    exact hys.symm
  have he : x.1=y.1 := gramDiscoveryTree_target_injective p (hall x hxc) (hall y hyc) htarget
  have hxy : x=y := gram_target_factors_eq p x y hxt hyt he (hxc.trans hyc.symm)
  have hne := W.val.property.2 a
  change y≠x at hne
  exact hne hxy.symm

noncomputable def gramNonTreeCoordinateAnchor {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    {a : GramCoordinateOccurrence k // a.1∉gramDiscoveryTreeEdges p} :=
  ⟨Classical.choose (gram_coordinate_class_has_nonTree_occurrence p W C),
    (Classical.choose_spec (gram_coordinate_class_has_nonTree_occurrence p W C)).2⟩

theorem gramNonTreeCoordinateAnchor_class {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    Quotient.mk p.coordinate (gramNonTreeCoordinateAnchor p W C).val=C :=
  (Classical.choose_spec (gram_coordinate_class_has_nonTree_occurrence p W C)).1

theorem gramNonTreeCoordinateAnchor_injective {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Function.Injective (gramNonTreeCoordinateAnchor p W) := by
  intro C D h
  have hh := congrArg (fun a : {a : GramCoordinateOccurrence k //
    a.1∉gramDiscoveryTreeEdges p} => Quotient.mk p.coordinate a.val) h
  simpa only [gramNonTreeCoordinateAnchor_class] using hh

private def gramNonTreeOccurrenceEquiv {k : ℕ} (p : GramWickPattern k) :
    {a : GramCoordinateOccurrence k // a.1∉gramDiscoveryTreeEdges p} ≃
      {e : Fin k // e∉gramDiscoveryTreeEdges p}×Fin 2 where
  toFun a := (⟨a.val.1,a.property⟩,a.val.2)
  invFun a := ⟨(a.1.val,a.2),a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are only two available coordinate occurrences per non-tree edge.
The mate-based anchor injection pays every actual coordinate class once. -/
theorem gram_coordinate_classes_le_nonTree_budget {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    Nat.card (Quotient p.coordinate)≤2*(k-(gramDiscoveryTreeEdges p).card) := by
  have hc : Nat.card {e : Fin k // e∉gramDiscoveryTreeEdges p}=
      k-(gramDiscoveryTreeEdges p).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun e : Fin k => e∈gramDiscoveryTreeEdges p)]
    simp only [Fintype.card_fin,Fintype.card_coe]
  calc
    _≤ Nat.card {a : GramCoordinateOccurrence k // a.1∉gramDiscoveryTreeEdges p} :=
      Nat.card_le_card_of_injective _ (gramNonTreeCoordinateAnchor_injective p W)
    _=Nat.card ({e : Fin k // e∉gramDiscoveryTreeEdges p}×Fin 2) :=
      Nat.card_congr (gramNonTreeOccurrenceEquiv p)
    _=_ := by rw [Nat.card_prod,hc,Nat.card_fin];ring

/-- The natural d-suppression exponent of every actual positive Gram trace
Wick pattern is nonnegative. This includes full numerical kernels. -/
theorem gram_dimension_deficit_nonneg {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) : 0≤ gramDimensionDeficit p := by
  have hc := gram_coordinate_classes_le_nonTree_budget p W
  have ht := gramDiscoveryTree_card p hk
  have hb := Finset.card_le_univ (gramDiscoveryTreeEdges p)
  simp only [Fintype.card_fin] at hb
  have hw : 2*Nat.card (Quotient p.sample)+Nat.card (Quotient p.coordinate)≤2*k+2 := by omega
  have hwi : 2*(Nat.card (Quotient p.sample) : ℤ)+(Nat.card (Quotient p.coordinate) : ℤ)≤
      2*(k : ℤ)+2 := by exact_mod_cast hw
  exact sub_nonneg.mpr hwi

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `even_incidence` -/

section

/-! # Actual even incidence of a Gram coordinate class

A coordinate class selects at most one coordinate port of each physical
Gram edge. Its two sample incidences are the four original factor slots
restricted to that coordinate. Restricting the actual Wick pairing at
sample and coordinate class proves even degree in the quotient multigraph.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def coordinateEdgeSupport {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : Finset (Fin k) :=
  Finset.univ.filter (fun e => Quotient.mk p.coordinate (e,0)=C ∨
    Quotient.mk p.coordinate (e,1)=C)

theorem mem_coordinateEdgeSupport {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (e : Fin k) :
    e∈coordinateEdgeSupport p C ↔ Quotient.mk p.coordinate (e,0)=C ∨
      Quotient.mk p.coordinate (e,1)=C := by simp only [coordinateEdgeSupport,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_coordinateEdgeSupport_iff_exists {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) (e : Fin k) :
    e∈coordinateEdgeSupport p C ↔ ∃ u : Fin 2,Quotient.mk p.coordinate (e,u)=C := by
  rw [mem_coordinateEdgeSupport]
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨u,hu⟩
    fin_cases u
    · exact Or.inl hu
    · exact Or.inr hu

/-- A loop contributes twice; no simplicity assumption on the sample
quotient multigraph is imposed. -/
noncomputable def gramSampleDegree {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) : ℕ :=
  ∑ e : Fin k,if e∈F then
    (if Quotient.mk p.sample e=S then 1 else 0)+
      (if Quotient.mk p.sample (nextIndex e)=S then 1 else 0) else 0

noncomputable def gramEdgeIncidence {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (S : Quotient p.sample) : ZMod 2 :=
  (if Quotient.mk p.sample e=S then 1 else 0)+
    (if Quotient.mk p.sample (nextIndex e)=S then 1 else 0)

noncomputable def gramSupportBoundary {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) : ZMod 2 :=
  ∑ e : Fin k,(if e∈F then 1 else 0)*gramEdgeIncidence p e S

abbrev GramCoordinateSampleFactorFiber {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) :=
  {x : GramTraceFactor k // gramPatternCoordinate p x=(S,C)}

private def gramCoordinateSampleSlotEquiv {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Wick.PartitionFiber (fun x : GramWickSlot k => gramPatternCoordinate p x.1) (S,C) ≃
      GramCoordinateSampleFactorFiber p S C where
  toFun x := ⟨x.val.1,x.property⟩
  invFun x := ⟨gramFactorSlot x.val,x.property⟩
  left_inv x := by
    rcases x with ⟨⟨f,r⟩,hr⟩
    have hz : r=0 := Subsingleton.elim _ _
    subst r
    rfl
  right_inv x := by apply Subtype.ext;rfl

/-- A literal fiber of the original factor slots is paired internally by
W, so its cardinality is even before any graph-count bound is used. -/
theorem gramCoordinateSampleFactor_even {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Even (Nat.card (GramCoordinateSampleFactorFiber p S C)) := by
  have h := Wick.pairing_card_even (Wick.restrictPartition
    (fun x : GramWickSlot k => gramPatternCoordinate p x.1) W.val W.property (S,C))
  rw [Fintype.card_congr (gramCoordinateSampleSlotEquiv p S C)] at h
  simpa only [Nat.card_eq_fintype_card] using h

private theorem gramFactorIncidence_at_edge {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) (e : Fin k) :
    (∑ u : Fin 4,if gramPatternCoordinate p (e,u)=(S,C) then (1 : ℕ) else 0)=
      if e∈coordinateEdgeSupport p C then
        (if Quotient.mk p.sample e=S then 1 else 0)+
          (if Quotient.mk p.sample (nextIndex e)=S then 1 else 0) else 0 := by
  conv_lhs => simp only [Fin.sum_univ_succ]
  have hne : Quotient.mk p.coordinate (e,0)≠Quotient.mk p.coordinate (e,1) :=
    fun h => p.coordinate_distinct e (Quotient.exact h)
  by_cases h0 : Quotient.mk p.coordinate (e,0)=C
  all_goals by_cases h1 : Quotient.mk p.coordinate (e,1)=C
  all_goals by_cases hl : Quotient.mk p.sample e=S
  all_goals by_cases hr : Quotient.mk p.sample (nextIndex e)=S
  all_goals simp_all [gramPatternCoordinate,gramFactorSample,
    gramFactorCoordinate,coordinateEdgeSupport]

/-- Exact factor-fiber cardinality equals multigraph sample degree. The
within-edge coordinate distinctness is used to avoid double edge selection. -/
theorem gramCoordinateSampleFactor_card {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Nat.card (GramCoordinateSampleFactorFiber p S C)=
      gramSampleDegree p (coordinateEdgeSupport p C) S := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  change (∑ x : Fin k×Fin 4,if gramPatternCoordinate p x=(S,C) then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  unfold gramSampleDegree
  apply Finset.sum_congr rfl
  intro e _
  exact gramFactorIncidence_at_edge p S C e

/-- Every actual coordinate support is an even multigraph at every sample
quotient class, including arbitrary repeated sample labels and loops. -/
theorem gramCoordinateSupport_degree_even {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : Quotient p.coordinate) (S : Quotient p.sample) :
    Even (gramSampleDegree p (coordinateEdgeSupport p C) S) := by
  rw [←gramCoordinateSampleFactor_card]
  exact gramCoordinateSampleFactor_even p W S C

theorem gramSampleDegree_cast {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) :
    (gramSampleDegree p F S : ZMod 2)=gramSupportBoundary p F S := by
  simp only [gramSampleDegree,gramSupportBoundary,Nat.cast_sum,Nat.cast_ite,Nat.cast_add,
    Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e∈F <;> simp only [he,ite_true,ite_false,one_mul,zero_mul,gramEdgeIncidence]

/-- The actual supports have zero mod-two boundary, ready for the
chronological discovery-tree circulation argument. -/
theorem gramCoordinateSupport_boundary_zero {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : Quotient p.coordinate) (S : Quotient p.sample) :
    gramSupportBoundary p (coordinateEdgeSupport p C) S=0 := by
  rw [←gramSampleDegree_cast]
  exact ZMod.natCast_eq_zero_iff_even.mpr (gramCoordinateSupport_degree_even p W C S)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `active_sample_support` -/

section

/-! # The discovery forest omits an active sample class

The discovery edges in any nonempty physical support inject into their
target sample classes. A class of minimal chronological first rank is
omitted, since its selected incoming edge would have an active source of
smaller rank. This is an actual finite incidence argument, without a
supplied spanning-tree or connectedness premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance activeSampleQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramActiveSamples {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) : Finset (Quotient p.sample) :=
  Finset.univ.filter (fun S => 0< gramSampleDegree p F S)

theorem mem_gramActiveSamples {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) :
    S∈gramActiveSamples p F ↔ 0< gramSampleDegree p F S := by
  simp only [gramActiveSamples,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramSampleDegree_source_pos {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (e : Fin k) (he : e∈F) :
    0< gramSampleDegree p F (Quotient.mk p.sample e) := by
  have hh := Finset.single_le_sum
    (f := fun a : Fin k => if a∈F then
      (if Quotient.mk p.sample a=Quotient.mk p.sample e then 1 else 0)+
        (if Quotient.mk p.sample (nextIndex a)=Quotient.mk p.sample e then 1 else 0) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  change _≤ gramSampleDegree p F (Quotient.mk p.sample e) at hh
  simp only [he,ite_true] at hh
  omega

theorem gramSampleDegree_target_pos {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (e : Fin k) (he : e∈F) :
    0< gramSampleDegree p F (Quotient.mk p.sample (nextIndex e)) := by
  have hh := Finset.single_le_sum
    (f := fun a : Fin k => if a∈F then
      (if Quotient.mk p.sample a=Quotient.mk p.sample (nextIndex e) then 1 else 0)+
        (if Quotient.mk p.sample (nextIndex a)=Quotient.mk p.sample (nextIndex e) then 1 else 0) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  change _≤ gramSampleDegree p F (Quotient.mk p.sample (nextIndex e)) at hh
  simp only [he,ite_true] at hh
  omega

theorem gramActiveSamples_nonempty {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (hF : F.Nonempty) : (gramActiveSamples p F).Nonempty := by
  obtain ⟨e,he⟩ := hF
  exact ⟨Quotient.mk p.sample e,(mem_gramActiveSamples p F _).mpr
    (gramSampleDegree_source_pos p F e he)⟩

/-- Literal incidence counts loops twice and all other edges once at each
of their two endpoint classes. -/
theorem sum_gramSampleDegree {k : ℕ} (p : GramWickPattern k) (F : Finset (Fin k)) :
    (∑ S : Quotient p.sample,gramSampleDegree p F S)=2*F.card := by
  unfold gramSampleDegree
  rw [Finset.sum_comm]
  calc
    _=∑ e : Fin k,if e∈F then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈F
      · simp only [he,ite_true,Finset.sum_add_distrib]
        simp
      · simp only [he,ite_false,Finset.sum_const_zero]
    _=2*F.card := by
      rw [←Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
        smul_eq_mul]
      ring

/-- An actual discovery forest has one fewer edge than active sample
classes, without assuming any graph-theoretic forest interface. -/
theorem gramDiscovery_support_card_lt_active {k : ℕ}
    (p : GramWickPattern k) (F : Finset (Fin k)) (hF : F.Nonempty) :
    (F∩gramDiscoveryTreeEdges p).card+1≤(gramActiveSamples p F).card := by
  let A := gramActiveSamples p F
  let rank : Quotient p.sample → ℕ := fun S => (gramSampleFirst p S).val
  obtain ⟨S,hS,hmin⟩ := A.exists_min_image rank (gramActiveSamples_nonempty p F hF)
  have htarget (e : ↥(F∩gramDiscoveryTreeEdges p)) :
      Quotient.mk p.sample (nextIndex e.val)∈A.erase S := by
    have heF := (Finset.mem_inter.mp e.property).1
    have heT := (Finset.mem_inter.mp e.property).2
    have hs : Quotient.mk p.sample e.val∈A :=
      (mem_gramActiveSamples p F _).mpr (gramSampleDegree_source_pos p F e.val heF)
    have ht : Quotient.mk p.sample (nextIndex e.val)∈A :=
      (mem_gramActiveSamples p F _).mpr (gramSampleDegree_target_pos p F e.val heF)
    have hne : Quotient.mk p.sample (nextIndex e.val)≠S := by
      intro h
      have hr := gramDiscoveryTree_rank_lt p e.val heT
      have hm := hmin _ hs
      rw [h] at hr
      change (gramSampleFirst p S).val≤(gramSampleFirst p (Quotient.mk p.sample e.val)).val at hm
      omega
    exact Finset.mem_erase.mpr ⟨hne,ht⟩
  let f : ↥(F∩gramDiscoveryTreeEdges p) → ↥(A.erase S) :=
    fun e => ⟨Quotient.mk p.sample (nextIndex e.val),htarget e⟩
  have hf : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    exact gramDiscoveryTree_target_injective p
      (Finset.mem_inter.mp e.property).2 (Finset.mem_inter.mp g.property).2
      (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  rw [Finset.card_erase_of_mem hS] at hc
  change (F∩gramDiscoveryTreeEdges p).card+1≤ A.card
  have hA : 0< A.card := Finset.card_pos.mpr ⟨S,hS⟩
  omega

/-- Every actual coordinate support is nonempty; it contains the physical
edge of any representative of its coordinate class. -/
theorem gramCoordinateSupport_nonempty {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.coordinate) : (coordinateEdgeSupport p C).Nonempty := by
  induction C using Quotient.inductionOn with
  | h a =>
    exact ⟨a.1,(mem_coordinateEdgeSupport_iff_exists p _ a.1).mpr ⟨a.2,rfl⟩⟩

/-- Even degrees imply that their half-degrees sum to the actual number
of physical support edges. -/
theorem gramCoordinate_half_degree_sum {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    (∑ S : Quotient p.sample,gramSampleDegree p (coordinateEdgeSupport p C) S/2)=
      (coordinateEdgeSupport p C).card := by
  have hh : 2*(∑ S : Quotient p.sample,gramSampleDegree p (coordinateEdgeSupport p C) S/2)=
      2*(coordinateEdgeSupport p C).card := by
    calc
      _=∑ S : Quotient p.sample,2*(gramSampleDegree p (coordinateEdgeSupport p C) S/2) :=
        Finset.mul_sum _ _ _
      _=∑ S : Quotient p.sample,gramSampleDegree p (coordinateEdgeSupport p C) S := by
        apply Finset.sum_congr rfl
        intro S _
        obtain ⟨t,ht⟩ := gramCoordinateSupport_degree_even p W C S
        omega
      _=_ := sum_gramSampleDegree p _
  omega

/-- The excess half-degree is exactly support edges minus active sample
classes. Empty factor fibers contribute zero to this identity. -/
theorem gramCoordinate_branching_add_active {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    (∑ S : Quotient p.sample,(gramSampleDegree p (coordinateEdgeSupport p C) S/2-1))+
      (gramActiveSamples p (coordinateEdgeSupport p C)).card=(coordinateEdgeSupport p C).card := by
  have hlocal (S : Quotient p.sample) :
      gramSampleDegree p (coordinateEdgeSupport p C) S/2=
      (gramSampleDegree p (coordinateEdgeSupport p C) S/2-1)+
        (if 0< gramSampleDegree p (coordinateEdgeSupport p C) S then 1 else 0) := by
    obtain ⟨t,ht⟩ := gramCoordinateSupport_degree_even p W C S
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Quotient p.sample))) rfl
    (fun S _ => hlocal S)
  rw [Finset.sum_add_distrib,gramCoordinate_half_degree_sum p W C] at hs
  have hactive : (∑ S : Quotient p.sample,
      if 0< gramSampleDegree p (coordinateEdgeSupport p C) S then 1 else 0)=
      (gramActiveSamples p (coordinateEdgeSupport p C)).card := by
    simp only [gramActiveSamples,Finset.card_filter]
  rw [hactive] at hs
  omega

/-- Every coordinate class's Wick branching is paid by all but one of its
actual non-tree physical coordinate occurrences. -/
theorem gramCoordinate_branching_le_nonTree_sub_one {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (C : Quotient p.coordinate) :
    (∑ S : Quotient p.sample,(gramSampleDegree p (coordinateEdgeSupport p C) S/2-1))≤
      (coordinateEdgeSupport p C\gramDiscoveryTreeEdges p).card-1 := by
  have hf := gramDiscovery_support_card_lt_active p (coordinateEdgeSupport p C)
    (gramCoordinateSupport_nonempty p C)
  have hb := gramCoordinate_branching_add_active p W C
  have hs := Finset.card_sdiff_add_card_inter (coordinateEdgeSupport p C) (gramDiscoveryTreeEdges p)
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
