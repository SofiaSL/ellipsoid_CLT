import graph.offdiag.gram.source.gap_successor
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.intrinsic.far_interval_edges
import graph.offdiag.gram.incidence_tree

/-!
# Interval phase geometry

This module collects the following parts, each in its own section:

- `avoiding_intervals`: Actual source-avoiding intervals are confined to one original gap
- `interval_core_steps`: Actual core states along a source-avoiding original interval
- `interval_phases`: The actual B-prefix and S-suffix of an original source gap
- `interval_phase_geometry`: Literal vertices at the actual source-gap phase switch
-/

/-! ## `avoiding_intervals` -/

section

/-! # Actual source-avoiding intervals are confined to one original gap

If the retained source vector starts at the original root, a literal
interval avoiding all its sources cannot wrap past that root or cross a
source-gap boundary. Retention in the complementary word gives avoidance.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalCyclicEdge_ne_complement {k L : ℕ} (hk : 0 < k)
    (a : Fin k) (hL : L ≤ k) (i : Fin L) (j : Fin (k-L)) :
    gramLocalCyclicEdge hk a hL i ≠
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a L) (Nat.sub_le k L) j := by
  intro h
  have hi : gramLocalCyclicEdge hk a hL i ∈ gramLocalCyclicEdges hk a hL :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hj : gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a L) (Nat.sub_le k L) j ∈
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a L) (Nat.sub_le k L) :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [gramLocalCyclicComplementEdges hk a hL] at hj
  exact (Finset.mem_sdiff.mp hj).2 (h ▸ hi)

 theorem gramLocalInterval_avoids_retained_sources {n k L : ℕ}
    (hk : 0 < k) (a : Fin k) (hL : L ≤ k) (f : Fin n → Fin k)
    (T : Finset (Fin (k-L)))
    (hretain : ∀ j : Fin n, f j ∈ T.image
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a L) (Nat.sub_le k L)))
    (i : Fin L) (j : Fin n) : gramLocalCyclicEdge hk a hL i ≠ f j := by
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (hretain j)
  rw [←ht]
  exact gramLocalCyclicEdge_ne_complement hk a hL i t

section
variable {n k L : ℕ} (hn : 0 < n) (hk : 0 < k)
variable (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
variable (a : Fin k) (hL : L ≤ k)
variable (havoid : ∀ (i : Fin L) (j : Fin n), gramLocalCyclicEdge hk a hL i ≠ f j)
include hzero havoid

 theorem gramSourceAvoidingInterval_no_wrap : a.val + L ≤ k := by
  by_contra h
  have ha := a.isLt
  have ht : k-a.val < L := by omega
  let t : Fin L := ⟨k-a.val,ht⟩
  apply havoid t ⟨0,hn⟩
  apply Fin.ext
  change (a.val + (k-a.val)) % k = (f ⟨0,hn⟩).val
  rw [Nat.add_sub_of_le ha.le,Nat.mod_self,hzero]

 theorem gramSourceAvoidingInterval_edge_val (i : Fin L) :
    (gramLocalCyclicEdge hk a hL i).val = a.val + i.val := by
  have hw := gramSourceAvoidingInterval_no_wrap hn hk f hzero a hL havoid
  have hi := i.isLt
  change (a.val + i.val) % k = a.val + i.val
  exact Nat.mod_eq_of_lt (by omega)

 theorem gramSourceAvoidingInterval_gapIndex_eq (i j : Fin L) :
    gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL i) =
      gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL j) := by
  suffices hs : ∀ (i j : Fin L), i ≤ j →
      gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL i) =
        gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL j) by
    rcases le_total i j with hij|hji
    · exact hs i j hij
    · exact (hs j i hji).symm
  intro u v huv
  have hu := gramSourceAvoidingInterval_edge_val hn hk f hzero a hL havoid u
  have hv := gramSourceAvoidingInterval_edge_val hn hk f hzero a hL havoid v
  have hw := gramSourceAvoidingInterval_no_wrap hn hk f hzero a hL havoid
  apply gramOriginalSourceGapIndex_eq_of_no_source hn f hf hzero
  · change (gramLocalCyclicEdge hk a hL u).val ≤ (gramLocalCyclicEdge hk a hL v).val
    have huv' : u.val ≤ v.val := huv
    omega
  · intro q hx hy
    have hx' : (gramLocalCyclicEdge hk a hL u).val < (f q).val := hx
    have hy' : (f q).val ≤ (gramLocalCyclicEdge hk a hL v).val := hy
    have hvL := v.isLt
    have ht : (f q).val - a.val < L := by omega
    let t : Fin L := ⟨(f q).val-a.val,ht⟩
    apply havoid t q
    apply Fin.ext
    rw [gramSourceAvoidingInterval_edge_val hn hk f hzero a hL havoid t]
    change a.val + ((f q).val-a.val) = (f q).val
    omega

/-- Every actual positive removed word has a unique original source gap. -/
 theorem gramSourceAvoidingInterval_exists_unique_gap (hpos : 0 < L) :
    ∃! b : Fin n, ∀ i : Fin L,
      gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL i) = b := by
  let z : Fin L := ⟨0,hpos⟩
  refine ⟨gramOriginalSourceGapIndex hn f hf hzero (gramLocalCyclicEdge hk a hL z),?_,?_⟩
  · intro i
    exact gramSourceAvoidingInterval_gapIndex_eq hn hk f hf hzero a hL havoid i z
  · intro b hb
    exact (hb z).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_core_steps` -/

section

/-! # Actual core states along a source-avoiding original interval

After the initial core source edge, the state at each original sample
position is its genuine core projection. Every interior source edge
collapses; a target edge either collapses or moves core block to core
sample. Thus the finite two-phase argument can use actual original
indices, rather than a supplied contour or erasure schedule.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSourceIntervalCoreState {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (t : ℕ) :
    GramIntrinsicDamagedVertex p :=
  if t=0 then
    (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val
  else
    (gramIntrinsicCoreRetraction p hk v0
      (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))).val

 theorem gramSourceIntervalCoreState_start {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k)
    (ha : a∈gramIntrinsicCoreSourcePorts p) :
    gramSourceIntervalCoreState p hk v0 a 0=.inr (gramIntrinsicDamagedBlockOfEdge p a) := by
  change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=_
  exact gramIntrinsicCoreRetraction_of_core p hk v0 _
    ((mem_gramIntrinsicCoreSourcePorts p a).mp ha).2

 theorem gramSourceIntervalCoreState_end {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ) (hL : 0< L)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p) :
    gramSourceIntervalCoreState p hk v0 a L=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) := by
  rw [gramSourceIntervalCoreState,ite_eq_right (Nat.ne_of_gt hL)]
  exact gramIntrinsicCoreRetraction_of_core p hk v0 _
    ((mem_gramIntrinsicCoreSourcePorts p _).mp hend).1

 theorem gramSourceIntervalCoreState_step {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (ht : t< L) :
    gramSourceIntervalCoreState p hk v0 a t=gramSourceIntervalCoreState p hk v0 a (t+1) ∨
      ∃(B : GramIntrinsicDamagedBlock p)(S : Quotient p.sample),
        gramSourceIntervalCoreState p hk v0 a t=.inr B ∧
          gramSourceIntervalCoreState p hk v0 a (t+1)=.inl S := by
  have hstate : gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))).val := by
    by_cases hz : t=0
    · subst t
      change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=
        (gramIntrinsicCoreRetraction p hk v0
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a 0)))).val
      rw [gramChronologicalEdgeAt_zero]
    · rw [gramSourceIntervalCoreState,ite_eq_right hz]
      exact congrArg Subtype.val
        (gramIntrinsicCoreRetraction_source_eq_of_not_source p hk v0
          (gramChronologicalEdgeAt hk a t) (havoid t (Nat.pos_of_ne_zero hz) ht))
  have hnext : gramSourceIntervalCoreState p hk v0 a (t+1)=
      (gramIntrinsicCoreRetraction p hk v0
        (.inl (Quotient.mk p.sample (nextIndex (gramChronologicalEdgeAt hk a t))))).val := by
    rw [gramSourceIntervalCoreState,ite_eq_right (by omega : t+1≠0),
      ←gramChronologicalEdgeAt_next hk a t]
  rcases gramIntrinsicCoreRetraction_target_step p hk v0 (gramChronologicalEdgeAt hk a t)
    with heq|⟨hB,hS⟩
  · exact Or.inl (hstate.trans (heq.trans hnext.symm))
  · exact Or.inr ⟨_,_,hstate.trans hB,hnext.trans hS⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_phases` -/

section

/-! # The actual B-prefix and S-suffix of an original source gap

All transition premises are discharged by the true core retraction on
original trace positions. The source-gap wrapper derives endpoint and
interior avoidance from the complete actual source image, rather than
assuming a phase or an erasure-order description.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem exists_unique_gramSourceIntervalCorePhaseCut {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L : ℕ) (hL : 0< L)
    (ha : a∈gramIntrinsicCoreSourcePorts p)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p) :
    ∃! β : ℕ,GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β :=
  exists_unique_gramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
    (gramIntrinsicDamagedBlockOfEdge p a)
    (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L))
    (gramSourceIntervalCoreState_start p hk v0 a ha)
    (gramSourceIntervalCoreState_end p hk v0 a L hL hend)
    (gramSourceIntervalCoreState_step p hk v0 a L havoid)

 theorem gramOriginalSourceGap_chronological_edge {n k : ℕ}
    (hn : 0< n) (hk : 0< k) (f : Fin n→ Fin k) (hf : StrictMono f)
    (hzero : (f ⟨0,hn⟩).val=0) (i : Fin n)
    (t : Fin (gramOriginalSourceGapLength f i)) :
    gramChronologicalEdgeAt hk (f i) t.val=gramOriginalSourceGapEdge hn f hf hzero i t := by
  apply Fin.ext
  change ((f i).val+t.val)%k=(f i).val+t.val
  exact Nat.mod_eq_of_lt (gramOriginalSourceGapEdge hn f hf hzero i t).isLt

 theorem gramOriginalSourceGap_chronological_end {n k : ℕ}
    (hn : 0< n) (hk : 0< k) (f : Fin n→ Fin k) (hf : StrictMono f)
    (hzero : (f ⟨0,hn⟩).val=0) (i : Fin n) :
    gramChronologicalEdgeAt hk (f i) (gramOriginalSourceGapLength f i)=f (nextIndex i) := by
  have hp := gramOriginalSourceGapLength_pos f hf i
  have hl := gramOriginalSourceGapLength_eq_end hn f hzero i
  have he : (f i).val+gramOriginalSourceGapLength f i=gramOriginalSourceGapEnd f i := by omega
  apply Fin.ext
  change ((f i).val+gramOriginalSourceGapLength f i)%k=(f (nextIndex i)).val
  rw [he]
  by_cases hw : (nextIndex i).val=0
  · have hz : nextIndex i=⟨0,hn⟩ := Fin.ext hw
    simp [gramOriginalSourceGapEnd,hz,hzero]
  · simp only [gramOriginalSourceGapEnd,ite_eq_right hw]
    exact Nat.mod_eq_of_lt (f (nextIndex i)).isLt

 theorem exists_unique_gramOriginalSourceGapCorePhaseCut {n k : ℕ}
    (p : GramWickPattern k) (hn : 0< n) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (f : Fin n→ Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val=0)
    (himage : Finset.univ.image f=gramIntrinsicCoreSourcePorts p) (i : Fin n) :
    ∃! β : ℕ,GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 (f i))
      (gramOriginalSourceGapLength f i) (gramIntrinsicDamagedBlockOfEdge p (f i))
      (Quotient.mk p.sample (f (nextIndex i))) β := by
  have ha : f i∈gramIntrinsicCoreSourcePorts p :=
    himage ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hend : gramChronologicalEdgeAt hk (f i) (gramOriginalSourceGapLength f i)∈
      gramIntrinsicCoreSourcePorts p := by
    rw [gramOriginalSourceGap_chronological_end hn hk f hf hzero i]
    exact himage ▸ Finset.mem_image.mpr ⟨nextIndex i,Finset.mem_univ _,rfl⟩
  have havoid : ∀t : ℕ,0< t → t< gramOriginalSourceGapLength f i →
      gramChronologicalEdgeAt hk (f i) t∉gramIntrinsicCoreSourcePorts p := by
    intro t ht0 ht hh
    have hh' : gramChronologicalEdgeAt hk (f i) t∈Finset.univ.image f := himage.symm ▸ hh
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh'
    have he : gramOriginalSourceGapEdge hn f hf hzero i ⟨t,ht⟩=f j :=
      (gramOriginalSourceGap_chronological_edge hn hk f hf hzero i ⟨t,ht⟩).symm.trans hj.symm
    have hz := ((gramOriginalSourceGapEdge_eq_source_iff hn f hf hzero i ⟨t,ht⟩ j).mp he).2
    change t=0 at hz
    omega
  have h := exists_unique_gramSourceIntervalCorePhaseCut p hk v0 (f i)
    (gramOriginalSourceGapLength f i) (gramOriginalSourceGapLength_pos f hf i) ha hend havoid
  simpa only [gramOriginalSourceGap_chronological_end hn hk f hf hzero i] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_phase_geometry` -/

section

/-! # Literal vertices at the actual source-gap phase switch

The projected B/S phase determines actual original core endpoints at its
switch. Before that switch the interior samples are offcore; after it the
original blocks are offcore. These are consequences of the true core
retraction, rather than assumptions on an erasure history.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramSourceIntervalCoreState_at_sample {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (t : ℕ) (ht : 0< t) :
    gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))).val := by
  simp only [gramSourceIntervalCoreState,ite_eq_right (by omega : t≠0)]

theorem gramSourceIntervalCoreState_at_block {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (ht : t< L) :
    gramSourceIntervalCoreState p hk v0 a t=
      (gramIntrinsicCoreRetraction p hk v0
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))).val := by
  by_cases hz : t=0
  · subst t
    change (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p a))).val=_
    rw [gramChronologicalEdgeAt_zero]
  · exact (gramSourceIntervalCoreState_at_sample p hk v0 a t (Nat.pos_of_ne_zero hz)).trans
      (congrArg Subtype.val (gramIntrinsicCoreRetraction_source_eq_of_not_source p hk v0
        (gramChronologicalEdgeAt hk a t) (havoid t (Nat.pos_of_ne_zero hz) ht)))

theorem gramSourceIntervalCorePhaseCut_switch {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β) :
    GramIntrinsicBridgeCore p
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (β-1)))) ∧
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a β))) ∧
      gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (β-1))=
        gramIntrinsicDamagedBlockOfEdge p a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) (gramChronologicalEdgeAt hk a L) := by
  have hβpos := hcut.1
  have hβL := hcut.2.1
  let e := gramChronologicalEdgeAt hk a (β-1)
  have hnext : nextIndex e=gramChronologicalEdgeAt hk a β := by
    dsimp only [e]
    rw [gramChronologicalEdgeAt_next]
    congr 1
    omega
  have hpre := hcut.2.2.1 (β-1) (by omega)
  have hsuf := hcut.2.2.2 β le_rfl hcut.2.1
  have hB : (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p e))).val=
      .inr (gramIntrinsicDamagedBlockOfEdge p a) :=
    (gramSourceIntervalCoreState_at_block p hk v0 a L havoid (β-1) (by omega)).symm.trans hpre
  have hS : (gramIntrinsicCoreRetraction p hk v0
      (.inl (Quotient.mk p.sample (nextIndex e)))).val=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) := by
    rw [hnext]
    exact (gramSourceIntervalCoreState_at_sample p hk v0 a β hcut.1).symm.trans hsuf
  have hboth : GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p e)) ∧
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (nextIndex e))) := by
    by_contra hn
    have hf : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
        (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
      (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_target_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e))
    have he := congrArg Subtype.val
      (gramIntrinsicCoreRetraction_eq_of_not_both_core p hk v0 _ _ hf.symm hn)
    have hbad := hB.symm.trans (he.trans hS)
    cases hbad
  have hBe := gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.1
  have hSe := gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.2
  have hblock := Sum.inr.inj (hBe.symm.trans hB)
  have hsample := Sum.inl.inj (hSe.symm.trans hS)
  rw [hnext] at hsample
  refine ⟨hboth.1,?_,hblock,Quotient.exact hsample⟩
  rw [←hnext]
  exact hboth.2

theorem gramSourceIntervalCorePhaseCut_prefix_sample_offcore {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L β : ℕ)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (t : ℕ) (ht0 : 0< t) (htβ : t<β) :
    ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) := by
  intro hc
  have he := (gramSourceIntervalCoreState_at_sample p hk v0 a t ht0).symm.trans
    (hcut.2.2.1 t htβ)
  rw [gramIntrinsicCoreRetraction_of_core p hk v0 _ hc] at he
  cases he

theorem gramSourceIntervalCorePhaseCut_suffix_block_offcore {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (t : ℕ) (hβt : β≤ t) (htL : t< L) :
    ¬GramIntrinsicBridgeCore p
      (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) := by
  intro hc
  have he := (gramSourceIntervalCoreState_at_block p hk v0 a L havoid t htL).symm.trans
    (hcut.2.2.2 t hβt (Nat.le_of_lt htL))
  rw [gramIntrinsicCoreRetraction_of_core p hk v0 _ hc] at he
  cases he

end EllipsoidFitting.Graph.CompressedLiftGram

end
