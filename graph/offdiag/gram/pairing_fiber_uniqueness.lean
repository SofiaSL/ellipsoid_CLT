import graph.offdiag.gram.active_sample_support

/-!
# Pairing fiber uniqueness

This module collects the following parts, each in its own section:

- `forest_support`: Even support is determined by its non-discovery edges
- `even_support_cut`: Exact even-support cut localization in the original sample multigraph
- `pairing_fiber_uniqueness`: Uniqueness from literal two-slot sample-coordinate fibers
-/

/-! ## `forest_support` -/

section

/-! # Even support is determined by its non-discovery edges

The actual chronological tree has a leaf of maximal first rank in every
nonempty selected edge set. Hence its incidence kernel is trivial. Applying
this to the difference of two even support indicators reconstructs all tree
edges from the non-tree edges, with no graph decoder hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A circulation supported on actual discovery edges is identically zero.
The proof uses literal cyclic endpoints and their proved strict first ranks. -/
theorem gramDiscoveryTree_weight_kernel {k : ℕ} (p : GramWickPattern k)
    (w : Fin k → ZMod 2)
    (htree : ∀ e,w e≠0 → e∈gramDiscoveryTreeEdges p)
    (hboundary : ∀ S : Quotient p.sample,∑ e : Fin k,w e*gramEdgeIncidence p e S=0) :
    ∀ e,w e=0 := by
  intro a
  by_contra hwa
  let F : Finset (Fin k) := Finset.univ.filter (fun e => w e≠0)
  let rank : Fin k → ℕ := fun e =>
    (gramSampleFirst p (Quotient.mk p.sample (nextIndex e))).val
  have hF : F.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩⟩
  obtain ⟨e,he,hmax⟩ := F.exists_max_image rank hF
  have hwe : w e≠0 := (Finset.mem_filter.mp he).2
  have heT := htree e hwe
  let S := Quotient.mk p.sample (nextIndex e)
  have hsource : Quotient.mk p.sample e≠S := by
    intro h
    have hr := gramDiscoveryTree_rank_lt p e heT
    exact (ne_of_lt hr) (congrArg (fun C => (gramSampleFirst p C).val) h)
  have hother (f : Fin k) (hfe : f≠e) : w f*gramEdgeIncidence p f S=0 := by
    by_cases hw : w f=0
    · simp only [hw,zero_mul]
    have hfT := htree f hw
    have hfF : f∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    have hs : Quotient.mk p.sample f≠S := by
      intro h
      have hr := gramDiscoveryTree_rank_lt p f hfT
      rw [h] at hr
      have hm : (gramSampleFirst p (Quotient.mk p.sample (nextIndex f))).val≤
          (gramSampleFirst p S).val := hmax f hfF
      exact (not_lt_of_ge hm) hr
    have ht : Quotient.mk p.sample (nextIndex f)≠S := by
      intro h
      exact hfe (gramDiscoveryTree_target_injective p hfT heT h)
    simp only [gramEdgeIncidence,hs,ht,ite_false,zero_add,mul_zero]
  have hsum : (∑ f : Fin k,w f*gramEdgeIncidence p f S)=w e := by
    calc
      _=w e*gramEdgeIncidence p e S :=
        Finset.sum_eq_single e (fun f _ hfe => hother f hfe) (by simp)
      _=w e := by
        have ht : Quotient.mk p.sample (nextIndex e)=S := rfl
        simp only [gramEdgeIncidence,hsource,ht,ite_false,ite_true,zero_add,mul_one]
  have hz := hboundary S
  rw [hsum] at hz
  exact hwe hz

/-- Two even supports agree everywhere if they agree off the actual
chronological discovery tree. Loops and repeated sample labels are allowed. -/
theorem gram_even_support_eq_of_nonTree_agreement {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k))
    (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (hG : ∀ S : Quotient p.sample,gramSupportBoundary p G S=0)
    (houtside : ∀ e,e∉gramDiscoveryTreeEdges p → (e∈F ↔ e∈G)) : F=G := by
  let w : Fin k → ZMod 2 := fun e =>
    (if e∈F then 1 else 0)-(if e∈G then 1 else 0)
  have htree : ∀ e,w e≠0 → e∈gramDiscoveryTreeEdges p := by
    intro e hw
    by_contra he
    have hi := houtside e he
    by_cases hf : e∈F
    · have hg := hi.mp hf
      simp only [w,hf,hg,ite_true,sub_self,ne_eq,not_true_eq_false] at hw
    · have hg : e∉G := fun hg => hf (hi.mpr hg)
      simp only [w,hf,hg,ite_false,sub_self,ne_eq,not_true_eq_false] at hw
  have hboundary : ∀ S : Quotient p.sample,∑ e : Fin k,w e*gramEdgeIncidence p e S=0 := by
    intro S
    change (∑ e : Fin k,((if e∈F then 1 else 0)-(if e∈G then 1 else 0))*
      gramEdgeIncidence p e S)=0
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    change gramSupportBoundary p F S-gramSupportBoundary p G S=0
    rw [hF S,hG S,sub_self]
  have hw := gramDiscoveryTree_weight_kernel p w htree hboundary
  apply Finset.ext
  intro e
  by_cases hf : e∈F
  · by_cases hg : e∈G
    · simp only [hf,hg]
    · have hh := hw e
      norm_num [w,hf,hg] at hh
  · by_cases hg : e∈G
    · have hh := hw e
      norm_num [w,hf,hg] at hh
    · simp only [hf,hg]

theorem gram_even_support_eq_of_nonTree_eq {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k))
    (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (hG : ∀ S : Quotient p.sample,gramSupportBoundary p G S=0)
    (heq : F\gramDiscoveryTreeEdges p=G\gramDiscoveryTreeEdges p) : F=G := by
  apply gram_even_support_eq_of_nonTree_agreement p F G hF hG
  intro e he
  have hh := Finset.ext_iff.mp heq e
  simpa only [Finset.mem_sdiff,he,not_false_eq_true,and_true] using hh

/-- Actual coordinate classes with the same non-tree EDGE support have the
same full physical edge support. No zero-deficit hypothesis is required. -/
theorem gramCoordinateSupport_eq_of_nonTree_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C D : Quotient p.coordinate)
    (heq : coordinateEdgeSupport p C\gramDiscoveryTreeEdges p=
      coordinateEdgeSupport p D\gramDiscoveryTreeEdges p) :
    coordinateEdgeSupport p C=coordinateEdgeSupport p D :=
  gram_even_support_eq_of_nonTree_eq p _ _ (gramCoordinateSupport_boundary_zero p W C)
    (gramCoordinateSupport_boundary_zero p W D) heq

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `even_support_cut` -/

section

/-! # Exact even-support cut localization in the original sample multigraph

A loop has two endpoints, hence never crosses a cut. An even support cannot
have exactly one crossing edge. If all non-discovery endpoints are outside
a cut component and at most one support edge crosses, that component is
empty of support. These are literal original edges and sample classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance supportCutQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramSupportCrossing {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (U : Finset (Quotient p.sample)) : Finset (Fin k) :=
  F.filter (fun e => ¬(Quotient.mk p.sample e∈U ↔ Quotient.mk p.sample (nextIndex e)∈U))

noncomputable def gramSupportInternal {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (U : Finset (Quotient p.sample)) : Finset (Fin k) :=
  F.filter (fun e => Quotient.mk p.sample e∈U ∧ Quotient.mk p.sample (nextIndex e)∈U)

theorem gramSupportBoundary_sum_eq_zero {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) : (∑ S : Quotient p.sample,gramSupportBoundary p F S)=0 := by
  unfold gramSupportBoundary
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [←Finset.mul_sum]
  have hsum : (∑ S : Quotient p.sample,gramEdgeIncidence p e S)=0 := by
    norm_num [gramEdgeIncidence,Finset.sum_add_distrib]; exact ZMod.natCast_self 2
  rw [hsum,mul_zero]

/-- Summing mod-two sample boundaries over U counts exactly original
crossing edges; internal loops and internal edges contribute twice. -/
theorem gramSupportBoundary_cut_sum {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (U : Finset (Quotient p.sample)) :
    (∑ S∈U,gramSupportBoundary p F S)=((gramSupportCrossing p F U).card : ZMod 2) := by
  unfold gramSupportBoundary
  rw [Finset.sum_comm]
  have hlocal (e : Fin k) :
      (∑ S∈U,(if e∈F then (1 : ZMod 2) else 0)*gramEdgeIncidence p e S)=
      if e∈gramSupportCrossing p F U then (1 : ZMod 2) else 0 := by
    rw [←Finset.mul_sum]
    have hsum : (∑ S∈U,gramEdgeIncidence p e S)=
        (if Quotient.mk p.sample e∈U then 1 else 0)+
          (if Quotient.mk p.sample (nextIndex e)∈U then 1 else 0) := by
      simp [gramEdgeIncidence,Finset.sum_add_distrib]
    rw [hsum]
    by_cases he : e∈F <;>
      by_cases hs : Quotient.mk p.sample e∈U <;>
      by_cases ht : Quotient.mk p.sample (nextIndex e)∈U <;>
      simp [gramSupportCrossing,he,hs,ht]; norm_num; exact ZMod.natCast_self 2
  simp_rw [hlocal]
  simp only [Finset.sum_boole]
  congr 1
  exact congrArg Finset.card (Finset.filter_mem_eq_inter.trans (Finset.univ_inter _))

theorem gramSupportCrossing_even {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (U : Finset (Quotient p.sample)) : Even (gramSupportCrossing p F U).card := by
  have hs := gramSupportBoundary_cut_sum p F U
  simp only [hF,Finset.sum_const_zero] at hs
  exact ZMod.natCast_eq_zero_iff_even.mp hs.symm

theorem gramSupportCrossing_eq_empty_of_card_le_one {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (U : Finset (Quotient p.sample)) (hcard : (gramSupportCrossing p F U).card≤1) :
    gramSupportCrossing p F U=∅ := by
  obtain ⟨n,hn⟩ := gramSupportCrossing_even p F hF U
  apply Finset.card_eq_zero.mp
  omega

theorem gramSupportInternal_boundary {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (U : Finset (Quotient p.sample))
    (hcross : gramSupportCrossing p F U=∅) (S : Quotient p.sample) :
    gramSupportBoundary p (gramSupportInternal p F U) S=
      if S∈U then gramSupportBoundary p F S else 0 := by
  have hc (e : Fin k) (he : e∈F) :
      Quotient.mk p.sample e∈U ↔ Quotient.mk p.sample (nextIndex e)∈U := by
    by_contra hn
    have hm : e∈gramSupportCrossing p F U := Finset.mem_filter.mpr ⟨he,hn⟩
    rw [hcross] at hm
    exact Finset.notMem_empty _ hm
  have hterm (e : Fin k) :
      (if e∈gramSupportInternal p F U then (1 : ZMod 2) else 0)*gramEdgeIncidence p e S=
      if S∈U then (if e∈F then (1 : ZMod 2) else 0)*gramEdgeIncidence p e S else 0 := by
    by_cases he : e∈F
    · have hce := hc e he
      by_cases hs : S∈U <;>
        by_cases hsource : Quotient.mk p.sample e=S <;>
        by_cases htarget : Quotient.mk p.sample (nextIndex e)=S <;>
        by_cases hu : Quotient.mk p.sample e∈U <;>
        by_cases hv : Quotient.mk p.sample (nextIndex e)∈U <;>
        simp_all [gramSupportInternal,gramEdgeIncidence]
    · simp [gramSupportInternal,he]
  unfold gramSupportBoundary
  calc
    _=∑ e : Fin k,if S∈U then (if e∈F then (1 : ZMod 2) else 0)*gramEdgeIncidence p e S else 0 :=
      Finset.sum_congr rfl (fun e _ => hterm e)
    _=_ := by by_cases hs : S∈U <;> simp only [hs,ite_true,ite_false,Finset.sum_const_zero]

/-- A cut component with no non-tree endpoint and at most one crossing
cannot contain any original edge endpoint of an even support. -/
theorem gramEvenSupport_no_endpoint_inside {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (hF : ∀ S : Quotient p.sample,gramSupportBoundary p F S=0)
    (U : Finset (Quotient p.sample))
    (hnontree : ∀ e∈F,e∉gramDiscoveryTreeEdges p →
      Quotient.mk p.sample e∉U ∧ Quotient.mk p.sample (nextIndex e)∉U)
    (hcard : (gramSupportCrossing p F U).card≤1) :
    ∀ e∈F,Quotient.mk p.sample e∉U ∧ Quotient.mk p.sample (nextIndex e)∉U := by
  have hcross := gramSupportCrossing_eq_empty_of_card_le_one p F hF U hcard
  have hzero (S : Quotient p.sample) : gramSupportBoundary p (gramSupportInternal p F U) S=0 := by
    rw [gramSupportInternal_boundary p F U hcross,hF S]
    simp
  have hinter : gramSupportInternal p F U=∅ := by
    apply gram_even_support_eq_of_nonTree_agreement p _ ∅ hzero (by intro S;simp [gramSupportBoundary])
    intro e he
    have hn : e∉gramSupportInternal p F U := by
      intro hm
      obtain ⟨hf,hu,hv⟩ := Finset.mem_filter.mp hm
      exact (hnontree e hf he).1 hu
    simp only [hn,Finset.notMem_empty]
  intro e he
  have hc : Quotient.mk p.sample e∈U ↔ Quotient.mk p.sample (nextIndex e)∈U := by
    by_contra hn
    have hm : e∈gramSupportCrossing p F U := Finset.mem_filter.mpr ⟨he,hn⟩
    rw [hcross] at hm
    exact Finset.notMem_empty _ hm
  constructor
  · intro hs
    have hm : e∈gramSupportInternal p F U := Finset.mem_filter.mpr ⟨he,hs,hc.mp hs⟩
    rw [hinter] at hm
    exact Finset.notMem_empty _ hm
  · intro ht
    have hm : e∈gramSupportInternal p F U := Finset.mem_filter.mpr ⟨he,hc.mpr ht,ht⟩
    rw [hinter] at hm
    exact Finset.notMem_empty _ hm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pairing_fiber_uniqueness` -/

section

/-! # Uniqueness from literal two-slot sample-coordinate fibers

Every actual mate stays in its original sample-coordinate factor fiber and
has a different original factor color. If the fiber has at most two factors,
the mate is the unique other factor. No deficit or counting bound is assumed
in these local deterministic helpers.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

private theorem eq_of_card_le_two {A : Type*} [Fintype A]
    (hcard : Nat.card A≤2) {a b c : A} (hab : a≠b) (hac : a≠c) : b=c := by
  classical
  by_contra hbc
  have ha : a∉({b,c} : Finset A) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hab,hac⟩
  have hpair : ({b,c} : Finset A).card=2 := by simp [hbc]
  have hthree : (insert a ({b,c} : Finset A)).card=3 := by
    rw [Finset.card_insert_of_notMem ha,hpair]
  have hle := Finset.card_le_card
    (Finset.subset_univ (insert a ({b,c} : Finset A)))
  have hh : (Finset.univ : Finset A).card≤2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card] using hcard
  omega

/-- At a literal source factor, any two admissible Wick pairings have the
same mate whenever its actual sample-coordinate factor fiber has at most
two members. -/
theorem gram_pairing_mate_eq_of_factorFiber_card_le_two {k : ℕ}
    (p : GramWickPattern k) (W V : GramPatternPairing p) (x : GramTraceFactor k)
    (hcard : Nat.card (GramCoordinateSampleFactorFiber p
      (gramPatternCoordinate p x).1 (gramPatternCoordinate p x).2)≤2) :
    W.val.val (gramFactorSlot x)=V.val.val (gramFactorSlot x) := by
  let a : GramCoordinateSampleFactorFiber p
      (gramPatternCoordinate p x).1 (gramPatternCoordinate p x).2 := ⟨x,rfl⟩
  let b : GramCoordinateSampleFactorFiber p
      (gramPatternCoordinate p x).1 (gramPatternCoordinate p x).2 :=
    ⟨(W.val.val (gramFactorSlot x)).1,W.property (gramFactorSlot x)⟩
  let c : GramCoordinateSampleFactorFiber p
      (gramPatternCoordinate p x).1 (gramPatternCoordinate p x).2 :=
    ⟨(V.val.val (gramFactorSlot x)).1,V.property (gramFactorSlot x)⟩
  have hab : a≠b := by
    intro h
    exact W.val.property.2 (gramFactorSlot x) (congrArg Subtype.val h).symm
  have hac : a≠c := by
    intro h
    exact V.val.property.2 (gramFactorSlot x) (congrArg Subtype.val h).symm
  have heq := congrArg Subtype.val (eq_of_card_le_two hcard hab hac)
  apply Sigma.ext heq
  exact heq_of_eq (Subsingleton.elim _ _)

/-- A pattern with only empty or two-factor fibers has at most one actual
original colored Wick pairing. -/
theorem gramPatternPairing_subsingleton_of_factorFiber_card_le_two {k : ℕ}
    (p : GramWickPattern k)
    (hcard : ∀ S C,Nat.card (GramCoordinateSampleFactorFiber p S C)≤2) :
    Subsingleton (GramPatternPairing p) := by
  refine ⟨?_⟩
  intro W V
  apply Subtype.ext
  apply Wick.Pairing.ext
  intro a
  rcases a with ⟨x,r⟩
  have hr : r=0 := Subsingleton.elim _ _
  subst r
  exact gram_pairing_mate_eq_of_factorFiber_card_le_two p W V x (hcard _ _)

theorem gramPatternPairing_card_le_one_of_factorFiber_card_le_two {k : ℕ}
    (p : GramWickPattern k)
    (hcard : ∀ S C,Nat.card (GramCoordinateSampleFactorFiber p S C)≤2) :
    Nat.card (GramPatternPairing p)≤1 := by
  exact Finite.card_le_one_iff_subsingleton.mpr
    (gramPatternPairing_subsingleton_of_factorFiber_card_le_two p hcard)

end EllipsoidFitting.Graph.CompressedLiftGram

end
