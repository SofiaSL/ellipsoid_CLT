import roadmap.critical_saturated_leaf_pairs
import roadmap.critical_nonback_deficit_mass
import graph.reference.quotient_extension_weight

/-! # Additional identifications above a native first minimum

Coarsening a fixed trace pattern by at most e units of dimension deficit
costs at most two original occurrence addresses per unit. In particular
this gives a wordwise count at all positive deficits above a genuine
minimum. At deficit five the only possible change is a single merger of
two of the minimum's column classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open MinimalMarkedWick
open private pool_le from roadmap.critical_nonback_deficit_mass

private def enlarge {α : Type*} {u v : ℕ} (h : u ≤ v) (q : SparseAnchorRecord α u) :
    SparseAnchorRecord α v := ⟨⟨q.1.val,q.1.property.trans h⟩,q.2⟩

/-- The sparse record counts actual merged classes, charging a row merger once. -/
theorem first_pattern_coarsenings_unweighted_card {k : ℕ} (ts : Fin k → DerivationTree)
    (b : TraceOverlapPattern (Shapes ts)) (e : ℕ) :
    (Finset.univ.filter (fun p : TraceOverlapPattern (Shapes ts) =>
      b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ extraClassLoss b p ≤ e)).card ≤
      (64*(1+∑ i,(ts i).cost))^(2*e) := by
  let S := Finset.univ.filter (fun p : TraceOverlapPattern (Shapes ts) =>
    b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ extraClassLoss b p ≤ e)
  let lift (p : S) : BoundedPatternExtensions b (2*e) := ⟨p.val,by
    obtain ⟨hr,hc,size⟩ := (Finset.mem_filter.mp p.property).2
    exact ⟨hr,hc, by unfold extraClassLoss at size; unfold weightedClassLoss; omega⟩⟩
  let code (p : S) : SparseAnchorRecord (PooledClass b) e :=
    let recd := extensionRecord b (2*e) (lift p)
    ⟨⟨recd.1.val,(extensionRecord_support_card b (2*e) (lift p)).le.trans (Finset.mem_filter.mp p.property).2.2.2⟩,recd.2⟩
  have inj : Function.Injective code := by
    intro x y h
    have same := congrArg (enlarge (show e ≤ 2*e by omega) (α:=PooledClass b)) h
    have eq := extensionRecord_injective b (2*e) same
    exact Subtype.ext (congrArg (fun v : BoundedPatternExtensions b (2*e) => v.val) eq)
  have bound := (Nat.card_le_card_of_injective code inj).trans (sparseAnchorRecord_natCard_le (PooledClass b) e)
  let R := ∑ i,(ts i).cost
  have hcard : Nat.card (PooledClass b) ≤ 4*R := (pooledClass_card_le_occurrencePool b).trans (pool_le ts)
  have ha : e+1 ≤ 2^(2*e) := (show e+1 ≤ 2^e from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsize : max 1 (Nat.card (PooledClass b)) ≤ 32*(1+R) := by omega
  have cap := Nat.mul_le_mul ha (Nat.pow_le_pow_left hsize (2*e))
  rw [←mul_pow,show 2*(32*(1+R)) = 64*(1+R) by omega] at cap
  simpa only [S,Nat.card_eq_finsetCard] using bound.trans cap

/-- A cumulative bound for all coarsenings of one fixed original trace
pattern at relative deficit at most e, uniformly in its shape or arity. -/
theorem first_pattern_coarsenings_card {k : ℕ} (ts : Fin k → DerivationTree)
    (b : TraceOverlapPattern (Shapes ts)) (e : ℕ) :
    (Finset.univ.filter (fun p : TraceOverlapPattern (Shapes ts) =>
      b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ dimensionDeficit ts p ≤ dimensionDeficit ts b + (e:ℤ))).card ≤
      (64*(1+∑ i,(ts i).cost))^(2*e) := by
  apply (Finset.card_le_card _).trans (first_pattern_coarsenings_unweighted_card ts b e)
  intro p hp
  obtain ⟨hs,hc,hz⟩ := (Finset.mem_filter.mp hp).2
  have deficit := dimensionDeficit_sub_of_refinement ts b p hs hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hc,(extraClassLoss_le_weightedClassLoss b p).trans (by omega)⟩

private abbrev Pos := Fin (2*4*(0+2))

/-- All actual patterns with both relations coarser than those of some
native minimum for the same sixteen original trees. -/
noncomputable def firstMinimumCoarsenings (ts : Pos → DerivationTree) :=
  Finset.univ.filter fun p : TraceOverlapPattern (Shapes ts) => ∃ b ∈ minimumNativePatterns (q:=4) (n:=0) ts,
    b.square ≤ p.square ∧ b.circle ≤ p.circle

/-- At deficits through five plus j every coarsening of a genuine minimum
costs at most two original addresses for each unit of weighted class loss. -/
theorem first_excess_minimum_coarsenings_card (ts : Pos → DerivationTree) (j : ℕ) :
    ((firstMinimumCoarsenings ts).filter (fun p => dimensionDeficit ts p ≤ (5+j : ℕ))).card ≤
      (minimumNativePatterns (q:=4) (n:=0) ts).card * (64*(1+∑ i,(ts i).cost))^(2*(1+j)) := by
  let B := minimumNativePatterns (q:=4) (n:=0) ts
  let F := fun b : TraceOverlapPattern (Shapes ts) => Finset.univ.filter (fun p : TraceOverlapPattern (Shapes ts) =>
    b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ dimensionDeficit ts p ≤ dimensionDeficit ts b + (1+j:ℕ))
  have cover : (firstMinimumCoarsenings ts).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ)) ⊆ B.biUnion F := by
    intro p hp
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hb,hs,hc⟩ := (Finset.mem_filter.mp hm).2
    have hbase := (Finset.mem_filter.mp hb).2.1
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hc,by omega⟩⟩
  apply ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
  calc ∑ b ∈ B, (F b).card ≤ ∑ _b ∈ B, (64*(1+∑ i,(ts i).cost))^(2*(1+j)) :=
         Finset.sum_le_sum (fun b _ => first_pattern_coarsenings_card ts b (1+j))
       _ = _ := by simp [B]

private theorem same_relation_of_rank {α : Type} [Finite α] {r s : Setoid α}
    (h : r ≤ s) (size : Nat.card (Quotient r) ≤ Nat.card (Quotient s)) : r=s := by
  let : Fintype (Quotient r) := Fintype.ofFinite _
  let : Fintype (Quotient s) := Fintype.ofFinite _
  have onto := quotientProjection_surjective h
  have le := Fintype.card_le_of_surjective _ onto
  simp only [Nat.card_eq_fintype_card] at size
  have inj := ((Fintype.bijective_iff_surjective_and_card (quotientProjection h)).mpr ⟨onto,by omega⟩).1
  exact le_antisymm h (fun a c hc => Quotient.exact (inj (a₁:=Quotient.mk r a) (a₂:=Quotient.mk r c) (Quotient.sound hc)))

/-- The relation generated by the old partition and one additional
identification of two named occurrences. -/
def firstMergeClass {α : Type} (r : Setoid α) (a c : α) : Setoid α :=
  Relation.EqvGen.setoid (fun u v => r.r u v ∨ u=a ∧ v=c)

private theorem one_merge {α : Type} [Finite α] {r s : Setoid α}
    (le : r ≤ s) (loss : Nat.card (Quotient s)+1 = Nat.card (Quotient r)) :
    ∃ a c, ¬r.r a c ∧ s.r a c ∧ firstMergeClass r a c = s := by
  have witness : ∃ a c, ¬r.r a c ∧ s.r a c := by
    by_contra! h
    have eq : r=s := le_antisymm le (fun a c hc => by_contra (fun hr => h a c hr hc))
    rw [eq] at loss
    omega
  obtain ⟨a,c,ne,old⟩ := witness
  let t := firstMergeClass r a c
  have l₁ : r ≤ t := fun i j hi => Relation.EqvGen.rel i j (Or.inl hi)
  have l₂ : t ≤ s := by
    apply Setoid.eqvGen_le
    rintro u v (h|⟨rfl,rfl⟩)
    · exact le h
    · exact old
  have strict : Nat.card (Quotient t) < Nat.card (Quotient r) := by
    by_contra! bad
    have eq := same_relation_of_rank l₁ bad
    have hit : t.r a c := Relation.EqvGen.rel a c (Or.inr ⟨rfl,rfl⟩)
    exact ne (eq ▸ hit)
  have size : Nat.card (Quotient t) ≤ Nat.card (Quotient s) := by omega
  exact ⟨a,c,ne,old,same_relation_of_rank l₂ size⟩

/-- At deficit five an extension of any given native minimum keeps all its
row classes and merges precisely two distinct column classes. -/
theorem first_deficit_five_coarsening_one_column (ts : Pos → DerivationTree) (b p : TraceOverlapPattern (Shapes ts))
    (hb : b ∈ minimumNativePatterns (q:=4) (n:=0) ts) (hs : b.square ≤ p.square) (hc : b.circle ≤ p.circle)
    (hz : dimensionDeficit ts p=5) :
    b.square=p.square ∧ ∃ a c, ¬b.circle.r a c ∧ p.circle.r a c ∧ firstMergeClass b.circle a c=p.circle := by
  have h := dimensionDeficit_sub_of_refinement ts b p hs hc
  have row := quotient_card_antitone hs
  have col := quotient_card_antitone hc
  have base := (Finset.mem_filter.mp hb).2.1
  unfold weightedClassLoss at h
  exact ⟨same_relation_of_rank hs (by omega),one_merge hc (by omega)⟩

end EllipsoidFitting.Roadmap.ShortCollision
