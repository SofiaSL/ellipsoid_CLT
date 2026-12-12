import graph.polynomial.horizontal.chain
import graph.polynomial.horizontal.chain_pairs
import graph.polynomial.horizontal.pinned_labels
import graph.polynomial.horizontal.chain_factorials
import graph.overlap.dimension_bound
import graph.polynomial.horizontal.fourier_contraction

/-!
# Native support

This module collects the following parts, each in its own section:

- `chain_surplus`: Exact grouped vertex incidence surplus in a recovered horizontal sector
- `native_split`: Actual partner arrays of the eight labeled native horizontal groups
- `native_norm`: Hermite normalization of the native fourth-moment tables
- `native_support`: Occupied pins and components of the physical Gaussian-frequency table
-/

/-! ## `chain_surplus` -/

section

/-! # Exact grouped vertex incidence surplus in a recovered horizontal sector

Each square belongs to its original factor. For circles, every source and
every full tail chain contributes its own two outer boundaries and its
internal circles, with all consecutive tail seams counted once. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative FramedShape CorePhysical HorizontalChainLabelsExact ActualMixedCollision

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _
private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

private theorem sum_vertexGroups_card {O Q G : Type} [Fintype O] [Fintype Q] [Fintype G] [DecidableEq G]
    (q : O → Q) (g : O → G) :
    (∑ z, (vertexGroups q g z).card) =
      ∑ a : G, (Finset.univ.filter (fun z : Q => a ∈ vertexGroups q g z)).card := by
  have hs (z : Q) : (vertexGroups q g z).card = ∑ a : G, if a ∈ vertexGroups q g z then 1 else 0 := by
    simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_boole,Nat.cast_id]

section
variable {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree} {centered flip : Fin c → Bool}
    {p : TraceOverlapPattern (Shapes ts)} (h : recoveredPatternSector ts centered flip p)

include h

theorem recoveredPatternSector_row_group_incidence :
    (∑ z, (vertexGroups (Quotient.mk p.square) (fun x => horizontalChainGroup flip x.1) z).card) =
      ∑ i, (ts i).cost := by
  let q := Quotient.mk p.square
  let g := fun x : SquareOccurrence (Shapes ts) => horizontalChainGroup flip x.1
  let A := Σ z, vertexGroups q g z
  let f : SquareOccurrence (Shapes ts) → A :=
    fun x => ⟨q x,⟨g x,(mem_vertexGroups ..).mpr ⟨x,rfl,rfl⟩⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply recoveredPatternSector_chain_row h x y (congrArg (fun u : A => u.2.val) hxy)
      (congrArg Sigma.fst hxy)
  have hsur : Function.Surjective f := by
    rintro ⟨z,⟨a,ha⟩⟩
    obtain ⟨x,rfl,rfl⟩ := (mem_vertexGroups ..).mp ha
    exact ⟨x,rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)
  rw [square_occurrence_card_eq_total_cost] at hcard
  simpa only [A,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_coe] using hcard.symm

/-- The native source circles embed in the original quotient. -/
noncomputable def horizontalSourceCircleClasses (i : Fin c) :
    Fin (horizontalSourceShape ts flip i).toShape.circles ↪ Quotient p.circle where
  toFun x := Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i,⟨0,x⟩⟩)
  inj' x y he := by
    apply Fin.ext
    have hh := (recoveredPatternSector_chain_circle_iff h _ _
      (show horizontalChainGroup flip (horizontalCopyCircleEquiv ts flip ⟨i,⟨0,x⟩⟩).1 =
        horizontalChainGroup flip (horizontalCopyCircleEquiv ts flip ⟨i,⟨0,y⟩⟩).1 by
        rw [horizontalCopyCircle_group,horizontalCopyCircle_group])).mp he
    simpa only [horizontalChainCircleCoordinate_source ts flip i x,
      horizontalChainCircleCoordinate_source ts flip i y] using hh

private theorem source_circle_group_card (i : Fin c) :
    (Finset.univ.filter (fun z => (i,true) ∈ vertexGroups (Quotient.mk p.circle)
      (fun x => horizontalChainGroup flip x.1) z)).card =
      (horizontalSourceShape ts flip i).toShape.circles := by
  let e := horizontalSourceCircleClasses h i
  have he : (Finset.univ.filter (fun z => (i,true) ∈ vertexGroups (Quotient.mk p.circle)
        (fun x => horizontalChainGroup flip x.1) z)) = Finset.univ.map e := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,mem_vertexGroups]
    constructor
    · rintro ⟨a,ha,hg⟩
      obtain ⟨⟨j,⟨k,x⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective a
      rw [horizontalCopyCircle_group] at hg
      obtain ⟨hji,hk⟩ := Prod.mk.inj hg
      subst j
      have hk' : k=0 := of_decide_eq_true hk
      subst k
      exact ⟨x,ha⟩
    · rintro ⟨x,rfl⟩
      exact ⟨horizontalCopyCircleEquiv ts flip ⟨i,⟨0,x⟩⟩,rfl,
        by rw [horizontalCopyCircle_group]; rfl⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem tail_circle_group_card (i : Fin c) :
    (Finset.univ.filter (fun z => (i,false) ∈ vertexGroups (Quotient.mk p.circle)
      (fun x => horizontalChainGroup flip x.1) z)).card =
      (chain (List.ofFn (horizontalTailShapes ts flip i))).toShape.circles := by
  let τ := horizontalTailShapes ts flip i
  let e := horizontalTailCircleClasses h i
  have he : (Finset.univ.filter (fun z => (i,false) ∈ vertexGroups (Quotient.mk p.circle)
        (fun x => horizontalChainGroup flip x.1) z)) = Finset.univ.map e := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,mem_vertexGroups]
    constructor
    · rintro ⟨a,ha,hg⟩
      obtain ⟨⟨j,⟨k,x⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective a
      rw [horizontalCopyCircle_group] at hg
      obtain ⟨hji,hk⟩ := Prod.mk.inj hg
      subst j
      have hk' : k≠0 := of_decide_eq_false hk
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk'
      exact ⟨circlePlacement n τ ⟨j,x⟩,(horizontalTailCircleClasses_place h i ⟨j,x⟩).trans ha⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨⟨j,x⟩,rfl⟩ := circlePlacement_surjective n τ u
      exact ⟨horizontalCopyCircleEquiv ts flip ⟨i,⟨j.succ,x⟩⟩,
        (horizontalTailCircleClasses_place h i ⟨j,x⟩).symm,by rw [horizontalCopyCircle_group]; simp⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

omit h in
private theorem tail_circle_count (i : Fin c) :
    (chain (List.ofFn (horizontalTailShapes ts flip i))).toShape.circles =
      2*(∑ j, (recoveredTail ts flip i j).cost)+1 := by
  let τ := horizontalTailShapes ts flip i
  have hbal := chain_balanced (ts:=List.ofFn τ) (by
    intro he
    have := congrArg List.length he
    simp only [List.length_ofFn,List.length_nil] at this
    omega) (by intro q hq; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; exact Cactus.encode_balanced _)
  change (chain (List.ofFn τ)).interior+1=2*(chain (List.ofFn τ)).squares at hbal
  rw [chain_squares,List.map_ofFn,List.sum_ofFn] at hbal
  have hs (j : Fin (n+1)) : (τ j).squares = (recoveredTail ts flip i j).cost := Cactus.encode_squares _
  change (chain (List.ofFn τ)).interior+2 = _
  simp only [Function.comp_apply,hs] at hbal
  omega

omit h in
private theorem copy_cost_sum :
    (∑ i : Fin c, ((recoveredSource ts flip i).cost + ∑ j, (recoveredTail ts flip i j).cost)) =
      ∑ a, (ts a).cost := by
  let v := fun i j => (unflattenOriented flip ts i j).cost
  have hv (i : Fin c) : (recoveredSource ts flip i).cost + ∑ j, (recoveredTail ts flip i j).cost =
      ∑ j, v i j := (Fin.sum_univ_succ (v i)).symm
  refine (Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hv i)).trans ?_
  have hf (i : Fin c) : (∑ j, v i j) = ∑ j : Fin (n+2), (ts (finProdFinEquiv (i,j))).cost := by
    dsimp only [v,unflattenOriented]
    cases flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  refine (Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hf i)).trans ?_
  rw [← Fintype.sum_prod_type (fun v : Fin c × Fin (n+2) => (ts (finProdFinEquiv v)).cost)]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)

/-- Exact number of group/column incidences in any recovered sector. -/
theorem recoveredPatternSector_circle_group_incidence :
    (∑ z, (vertexGroups (Quotient.mk p.circle) (fun x => horizontalChainGroup flip x.1) z).card) =
      2*(∑ i, (ts i).cost)+2*c := by
  let N (g : Fin c × Bool) := (Finset.univ.filter (fun z => g ∈ vertexGroups (Quotient.mk p.circle)
        (fun x => horizontalChainGroup flip x.1) z)).card
  let cost (i : Fin c) := (recoveredSource ts flip i).cost + ∑ j, (recoveredTail ts flip i j).cost
  have hstep (i : Fin c) : (∑ b : Bool, N (i,b)) =
      2*((recoveredSource ts flip i).cost + ∑ j, (recoveredTail ts flip i j).cost)+2 := by
    dsimp only [N]
    rw [Fintype.sum_bool,source_circle_group_card h,tail_circle_group_card h,tail_circle_count]
    change (Cactus.encode (recoveredSource ts flip i)).toShape.circles +
      (2*(∑ j, (recoveredTail ts flip i j).cost)+1) = _
    rw [Cactus.encode_circles]
    omega
  have hN : (∑ g, N g) = ∑ i : Fin c, (∑ b : Bool, N (i,b)) := Fintype.sum_prod_type N
  have hcost : (∑ i, cost i) = ∑ j, (ts j).cost := copy_cost_sum (flip:=flip)
  calc
    _ = ∑ g, N g := sum_vertexGroups_card (Quotient.mk p.circle) (fun x : CircleOccurrence (Shapes ts) => horizontalChainGroup flip x.1)
    _ = ∑ i : Fin c, (∑ b : Bool, N (i,b)) := hN
    _ = ∑ i : Fin c, (2*cost i+2) := Finset.sum_congr rfl (fun i _ => hstep i)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hcost]
      simp [Nat.mul_comm]

/-- Weighted surplus above two appearances per quotient vertex, with squares
weighted twice because sample indices have scale proportional to dimension squared. -/
theorem recoveredPatternSector_weighted_group_surplus :
    2*(((∑ z, (vertexGroups (Quotient.mk p.square) (fun x => horizontalChainGroup flip x.1) z).card) : ℕ) : ℤ)
      + (((∑ z, (vertexGroups (Quotient.mk p.circle) (fun x => horizontalChainGroup flip x.1) z).card) : ℕ) : ℤ)
      - 4*(Nat.card (Quotient p.square) : ℤ) - 2*(Nat.card (Quotient p.circle) : ℤ) =
        2*dimensionDeficit ts p+2*(c:ℤ)-2 := by
  rw [recoveredPatternSector_row_group_incidence h,recoveredPatternSector_circle_group_incidence h]
  unfold dimensionDeficit
  push_cast
  ring

end
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_split` -/

section

/-! # Actual partner arrays of the eight labeled native horizontal groups -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical
variable {n m d : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

abbrev HorizontalGroup := Fin 4 × Bool

private theorem labeled_on (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (s : Quotient p.square) (t : Quotient p.circle) :
    labeledChainTable flip u rs cs (rs s,cs t) = chainTableDegree flip (s,t) u := by
  let e := fun q : OverlapCoordinate p => (rs q.1,cs q.2)
  have hi : Function.Injective e := fun _ _ h =>
    Prod.ext (rs.injective (Prod.ext_iff.mp h).1) (cs.injective (Prod.ext_iff.mp h).2)
  change (∑ q, if e q=e (s,t) then _ else 0)=_
  simp [hi.eq_iff]

private theorem labeled_off (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) {r c} (ho : r∉Set.range rs ∨ c∉Set.range cs) :
    labeledChainTable flip u rs cs (r,c) = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  apply ite_eq_right
  intro h
  exact ho.elim (fun hn => hn ⟨q.1,(Prod.ext_iff.mp h).1⟩) (fun hn => hn ⟨q.2,(Prod.ext_iff.mp h).2⟩)

/-- The frequency on the original physical grid, including zero off the label ranges. -/
noncomputable def physicalTable (h : recoveredPatternSector ts centered flip p) (u : HorizontalGroup)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) : FourierIndex d m :=
  fun r c => ⟨labeledChainTable flip u rs cs (r,c),by
    by_cases hr : r∈Set.range rs
    · by_cases hc : c∈Set.range cs
      · obtain ⟨s,rfl⟩ := hr
        obtain ⟨t,rfl⟩ := hc
        rw [labeled_on]
        exact Nat.lt_succ_of_le (chainTableDegree_le_two h _ _)
      · rw [labeled_off _ _ _ (Or.inr hc)]; decide
    · rw [labeled_off _ _ _ (Or.inl hr)]; decide⟩

theorem physicalTable_on (h : recoveredPatternSector ts centered flip p) (u : HorizontalGroup)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (s t) :
    (physicalTable h u rs cs (rs s) (cs t)).val = chainTableDegree flip (s,t) u := labeled_on ..

theorem physicalTable_off (h : recoveredPatternSector ts centered flip p) (u : HorizontalGroup)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) {r c}
    (ho : r∉Set.range rs ∨ c∉Set.range cs) : physicalTable h u rs cs r c = 0 :=
  Fin.ext (labeled_off _ _ _ ho)

/-- Group incidences of a physical row or column, empty at unused labels. -/
noncomputable def physicalRowGroups (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) :
    Fin m → Finset HorizontalGroup :=
  Function.extend rs (fun s => chainVertexGroups flip (.inl s : ChainVertex p)) (fun _ => ∅)

noncomputable def physicalColGroups (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) :
    Fin d → Finset HorizontalGroup :=
  Function.extend cs (fun t => chainVertexGroups flip (.inr t : ChainVertex p)) (fun _ => ∅)

@[simp] theorem physicalRowGroups_on (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) (s) :
    physicalRowGroups flip rs (rs s) = chainVertexGroups flip (.inl s : ChainVertex p) := rs.injective.extend_apply ..
@[simp] theorem physicalColGroups_on (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) (t) :
    physicalColGroups flip cs (cs t) = chainVertexGroups flip (.inr t : ChainVertex p) := cs.injective.extend_apply ..

noncomputable def nativeRowPins (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) (u : HorizontalGroup) :=
  Finset.univ.filter (fun r => u∈physicalRowGroups flip rs r ∧ 3≤(physicalRowGroups flip rs r).card)
noncomputable def nativeColPins (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) (u : HorizontalGroup) :=
  Finset.univ.filter (fun c => u∈physicalColGroups flip cs c ∧ 3≤(physicalColGroups flip cs c).card)

private theorem slot_exists {u : HorizontalGroup} {s : Quotient p.square} {t : Quotient p.circle}
    (h : chainTableDegree flip (s,t) u ≠ 0) : Nonempty (ChainCoordinateSlots flip u s t) := by
  have he := Nat.card_congr (chainTableSlotEquiv flip (s,t) u)
  change chainTableDegree flip (s,t) u = Nat.card (ChainCoordinateSlots flip u s t) at he
  exact (Nat.card_pos_iff.mp (by rw [← he]; omega)).1

theorem physicalTable_active (h : recoveredPatternSector ts centered flip p) (u : HorizontalGroup)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) {r c}
    (hp : physicalTable h u rs cs r c ≠ 0) :
    u ∈ physicalRowGroups flip rs r ∧ u ∈ physicalColGroups flip cs c := by
  have hr : r∈Set.range rs := by by_contra hn; exact hp (physicalTable_off h u _ _ (Or.inl hn))
  have hc : c∈Set.range cs := by by_contra hn; exact hp (physicalTable_off h u _ _ (Or.inr hn))
  obtain ⟨s,rfl⟩ := hr
  obtain ⟨t,rfl⟩ := hc
  obtain ⟨a,hu,hs,ht⟩ := slot_exists (fun hz => hp (Fin.ext ((physicalTable_on h u rs cs s t).trans hz)))
  rw [physicalRowGroups_on,physicalColGroups_on]
  exact ⟨(mem_vertexGroups ..).mpr ⟨⟨a.1.1,a.1.2.1⟩,hs,hu⟩,
    (mem_vertexGroups ..).mpr ⟨⟨a.1.1,a.1.2.2⟩,ht,hu⟩⟩

private theorem coord_pair (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    {s : Quotient p.square} {t : Quotient p.circle} (u : HorizontalGroup)
    (hn : chainTableDegree flip (s,t) u ≠ 0) (V : ChainVertex p)
    (hV : V=.inl s ∨ V=.inr t) (hr : (chainVertexGroups flip V).card ≤ 2) :
    ∃ v, v≠u ∧ chainTableDegree flip (s,t) v=chainTableDegree flip (s,t) u ∧
      ∀ j, chainTableDegree flip (s,t) j ≠ 0 → j=u ∨ j=v := by
  obtain ⟨a⟩ := slot_exists hn
  let v := chainSlotGroup flip (W.mate a.val)
  have hn' : v≠u := a.property.1 ▸ recoveredPatternSector_mate_group_ne h W a.val
  have hpair := chainSlot_regular_groups h W a.val V (by simpa only [a.property.2.1,a.property.2.2] using hV) hr
  rw [a.property.1] at hpair
  change chainVertexGroups flip V = {u,v} at hpair
  have members (i : HorizontalGroup) (x : ChainCoordinateSlots flip i s t) : i=u ∨ i=v := by
    have hm : i∈chainVertexGroups flip V := by
      rcases hV with rfl | rfl
      · exact (mem_vertexGroups ..).mpr ⟨⟨x.val.1.1,x.val.1.2.1⟩,x.property.2.1,x.property.1⟩
      · exact (mem_vertexGroups ..).mpr ⟨⟨x.val.1.1,x.val.1.2.2⟩,x.property.2.2,x.property.1⟩
    simpa only [hpair,Finset.mem_insert,Finset.mem_singleton] using hm
  let wk {i : HorizontalGroup} (x : ChainCoordinateSlots flip i s t) :
      ChainCoordinateSlots flip (chainSlotGroup flip (W.mate x.val)) s t :=
    ⟨W.mate x.val,rfl,(W.mate_square_class x.val).trans x.property.2.1,(W.mate_circle_class x.val).trans x.property.2.2⟩
  have other {i : HorizontalGroup} (x : ChainCoordinateSlots flip i s t) :
      chainSlotGroup flip (W.mate x.val) ≠ i := fun he =>
    recoveredPatternSector_mate_group_ne h W x.val (he.trans x.property.1.symm)
  let e : ChainCoordinateSlots flip u s t ≃ ChainCoordinateSlots flip v s t :=
    { toFun := fun x => ⟨W.mate x.val, (members _ (wk x)).resolve_left (other x), (wk x).property.2⟩
      invFun := fun x => ⟨W.mate x.val, (members _ (wk x)).resolve_right (other x), (wk x).property.2⟩
      left_inv := fun x => Subtype.ext (W.mate_involutive x.val)
      right_inv := fun x => Subtype.ext (W.mate_involutive x.val) }
  have hu := Nat.card_congr (chainTableSlotEquiv flip (s,t) u)
  have hv := Nat.card_congr (chainTableSlotEquiv flip (s,t) v)
  exact ⟨v,hn',hv.trans ((Nat.card_congr e).symm.trans hu.symm),fun j hj => members j (slot_exists hj).some⟩


private def doublePin (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (r : Fin m) (c : Fin d) : Prop :=
  3≤(physicalRowGroups flip rs r).card ∧ 3≤(physicalColGroups flip cs c).card

noncomputable def nativePairTable (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (u v : HorizontalGroup) : FourierIndex d m :=
  fun r c => if u≠v ∧ ¬doublePin flip rs cs r c then
    min (physicalTable h u rs cs r c) (physicalTable h v rs cs r c) else 0

noncomputable def nativeExceptionalTable (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (u : HorizontalGroup) : FourierIndex d m :=
  fun r c => if doublePin flip rs cs r c then physicalTable h u rs cs r c else 0

theorem nativePairTable_comm (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (u v : HorizontalGroup) :
    nativePairTable h rs cs u v = nativePairTable h rs cs v u := by
  funext r c
  simp only [nativePairTable,(ne_comm (a:=u) (b:=v)),min_comm (physicalTable h u rs cs r c)]

@[simp] theorem nativePairTable_self (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (u : HorizontalGroup) :
    nativePairTable h rs cs u u = 0 := by
  funext r c
  simp [nativePairTable]

private theorem pair_active (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) {u v : HorizontalGroup} {r c}
    (hh : nativePairTable h rs cs u v r c ≠ 0) :
    physicalTable h u rs cs r c ≠ 0 ∧ physicalTable h v rs cs r c ≠ 0 := by
  unfold nativePairTable at hh
  split at hh
  · constructor
    · intro hz
      exact hh (by rw [hz,min_eq_left (Fin.zero_le _)])
    · intro hz
      exact hh (by rw [hz,min_eq_right (Fin.zero_le _)])
  · exact False.elim (hh rfl)

private theorem physical_cell_pair (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    {u : HorizontalGroup} {r c} (hn : physicalTable h u rs cs r c ≠ 0)
    (hd : ¬doublePin flip rs cs r c) :
    ∃ v, v≠u ∧ physicalTable h v rs cs r c=physicalTable h u rs cs r c ∧
      ∀ j, physicalTable h j rs cs r c≠0 → j=u ∨ j=v := by
  have hr : r∈Set.range rs := by by_contra hh; exact hn (physicalTable_off h u _ _ (Or.inl hh))
  have hc : c∈Set.range cs := by by_contra hh; exact hn (physicalTable_off h u _ _ (Or.inr hh))
  obtain ⟨s,rfl⟩ := hr
  obtain ⟨t,rfl⟩ := hc
  have deg (i : HorizontalGroup) (hi : physicalTable h i rs cs (rs s) (cs t)≠0) :
      chainTableDegree flip (s,t) i ≠ 0 := fun hz => hi (Fin.ext ((physicalTable_on h i rs cs s t).trans hz))
  simp only [doublePin,physicalRowGroups_on,physicalColGroups_on] at hd
  have small : ∃ V : ChainVertex p, (V=.inl s ∨ V=.inr t) ∧ (chainVertexGroups flip V).card≤2 := by
    by_cases hrow : 3 ≤ (chainVertexGroups flip (.inl s : ChainVertex p)).card
    · exact ⟨.inr t,Or.inr rfl,by have := fun hc => hd ⟨hrow,hc⟩; omega⟩
    · exact ⟨.inl s,Or.inl rfl,by omega⟩
  obtain ⟨V,hV,hsmall⟩ := small
  obtain ⟨v,hv,he,hu⟩ := coord_pair h W u (deg u hn) V hV hsmall
  exact ⟨v,hv,Fin.ext (by simpa only [physicalTable_on] using he),fun j hj => hu j (deg j hj)⟩

private theorem unique_other {s : Finset HorizontalGroup} {u : HorizontalGroup}
    (v w : {i : HorizontalGroup // i≠u}) (hc : s.card≤2) (hu : u∈s) (hv : v.val∈s) (hw : w.val∈s) :
    v=w := by
  have hs : {u,v.val}=s := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    (by simpa only [Finset.card_pair v.property.symm] using hc)
  rw [← hs,Finset.mem_insert,Finset.mem_singleton] at hw
  exact Subtype.ext ((hw.resolve_left w.property).symm)

/-- On ordinary cells the true Wick involution assigns every Fourier occurrence
to the same other group. Both endpoints see the very same pair array. -/
theorem native_isSplit (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (u : HorizontalGroup) :
    HorizontalFourierSplit.IsSplit (nativeRowPins flip rs u) (nativeColPins flip cs u)
      (nativeExceptionalTable h rs cs u) (physicalTable h u rs cs)
      (fun v : {j : HorizontalGroup // j≠u} => nativePairTable h rs cs u v.val) := by
  constructor
  · intro r c hcut
    unfold nativeExceptionalTable
    split
    next he =>
      by_contra hn
      obtain ⟨hr,hc⟩ := physicalTable_active h u rs cs hn
      exact hcut.elim (fun hh => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,he.1⟩))
        (fun hh => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,he.2⟩))
    next => rfl
  · intro v r c hr hc
    have hd : doublePin flip rs cs r c := ⟨(Finset.mem_filter.mp hr).2.2,(Finset.mem_filter.mp hc).2.2⟩
    simp [nativePairTable,hd]
  · intro r c
    by_cases hd : doublePin flip rs cs r c
    · simp [nativeExceptionalTable,nativePairTable,hd]
    simp only [nativeExceptionalTable,ite_eq_right (fun he => (hd he).elim),Fin.val_zero,zero_add]
    by_cases hzero : physicalTable h u rs cs r c=0
    · simp [nativePairTable,hzero]
    obtain ⟨v,hv,he,hu⟩ := physical_cell_pair h W rs cs hzero hd
    let q : {j : HorizontalGroup // j≠u} := ⟨v,hv⟩
    rw [Finset.sum_eq_single q]
    · simp [nativePairTable,q,hv.symm,hd,he]
    · intro w _ hw
      have hz : nativePairTable h rs cs u w.val r c=0 := by
        by_contra hn
        exact hw (Subtype.ext ((hu w.val (pair_active h rs cs hn).2).resolve_left w.property))
      simp [hz]
    · simp
  · intro r hpin v w c f hh hk
    obtain ⟨hu,hv⟩ := pair_active h rs cs hh
    have hru := (physicalTable_active h u rs cs hu).1
    have hc : (physicalRowGroups flip rs r).card ≤ 2 := by
      by_contra! hbig
      exact hpin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hru,hbig⟩)
    exact unique_other v w hc hru (physicalTable_active h v rs cs hv).1
      (physicalTable_active h w rs cs (pair_active h rs cs hk).2).1
  · intro c hpin v w r s hh hk
    obtain ⟨hu,hv⟩ := pair_active h rs cs hh
    have hcu := (physicalTable_active h u rs cs hu).2
    have hc : (physicalColGroups flip cs c).card ≤ 2 := by
      by_contra! hbig
      exact hpin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcu,hbig⟩)
    exact unique_other v w hc hcu (physicalTable_active h v rs cs hv).2
      (physicalTable_active h w rs cs (pair_active h rs cs hk).2).2


/-- The eight-group array convention adds a zero diagonal to the seven colors. -/
theorem native_isSplit_full (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (u : HorizontalGroup) :
    HorizontalFourierSplit.IsSplit (nativeRowPins flip rs u) (nativeColPins flip cs u)
      (nativeExceptionalTable h rs cs u) (physicalTable h u rs cs) (nativePairTable h rs cs u) := by
  let H := native_isSplit h W rs cs u
  have hne {v r c} (hv : nativePairTable h rs cs u v r c≠0) : v≠u := by
    intro he
    subst v
    exact hv (congrFun (congrFun (nativePairTable_self h rs cs u) r) c)
  refine ⟨H.exceptional,?_,?_,?_,?_⟩
  · intro v r c hr hc
    by_contra hn
    exact hn (H.outside ⟨v,hne hn⟩ r c hr hc)
  · intro r c
    rw [← H.total r c]
    congr 1
    change ∑ v : HorizontalGroup, _ = ∑ v : {j : HorizontalGroup // j≠u}, _
    rw [← Fintype.sum_subtype_add_sum_subtype (p:=fun j : HorizontalGroup => j≠u)]
    simp only [add_eq_left]
    apply Finset.sum_eq_zero
    intro v _
    have he : v.val=u := by simpa using v.property
    rw [he,nativePairTable_self]
    rfl
  · intro r hr v w c f hv hw
    exact congrArg Subtype.val (H.row (p:=⟨v,hne hv⟩) (q:=⟨w,hne hw⟩) hr hv hw)
  · intro c hc v w r s hv hw
    exact congrArg Subtype.val (H.col (p:=⟨v,hne hv⟩) (q:=⟨w,hne hw⟩) hc hv hw)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_norm` -/

section

/-! # Hermite normalization of the native fourth-moment tables -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical
variable {d m n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

theorem physicalTable_total_degree (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    (∑ u, ∑ r, ∑ c, (physicalTable h u rs cs r c).val) = 4*∑ i, (ts i).cost := by
  have hgroup (u : HorizontalGroup) :
      (∑ r, ∑ c, (physicalTable h u rs cs r c).val) = ∑ q : OverlapCoordinate p, chainTableDegree flip q u := by
    rw [←Fintype.sum_prod_type (fun x : Fin m × Fin d => (physicalTable h u rs cs x.1 x.2).val)]
    change (∑ x, ∑ q : OverlapCoordinate p, if (rs q.1,cs q.2)=x then chainTableDegree flip q u else 0) = _
    rw [Finset.sum_comm]
    simp
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  simp_rw [←sum_chainTableDegree_eq_total (flip:=flip) (p:=p)]
  convert sum_overlapCoordinateTotal_encoded ts p using 1

/-- The eight physical Fourier arrays divide the entire Gaussian scaling
among their half-norms, once per original Hermite slot. -/
theorem physicalTable_half_norm (h : recoveredPatternSector ts centered flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    (d:ℝ)⁻¹^(2*∑ i, (ts i).cost) *
      (∏ u, Real.sqrt (∏ x : Fin m × Fin d, ((labeledChainTable flip u rs cs x).factorial:ℝ))) =
      ∏ u, Real.sqrt (fourierWeight (physicalTable h u rs cs)) := by
  let T := fun u => physicalTable h u rs cs
  let A := fun u => ∏ r, ∏ c, (((T u r c).val).factorial:ℝ)
  have he : (∏ u, fourierWeight (T u)) =
      (∏ u, A u) * (d:ℝ)⁻¹^(4*∑ i, (ts i).cost) := by
    simp only [fourierWeight,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,one_div,A]
    rw [physicalTable_total_degree h rs cs]
  have ha (u : HorizontalGroup) :
      (∏ x : Fin m × Fin d, ((labeledChainTable flip u rs cs x).factorial:ℝ)) = A u :=
    Fintype.prod_prod_type _
  simp_rw [ha]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,←Finset.prod_pow,←Finset.prod_pow]
  have hh (u) : (Real.sqrt (A u))^2 = A u := Real.sq_sqrt (by dsimp only [A]; positivity)
  simp only [hh,Real.sq_sqrt (fourierWeight_nonneg _)]
  change _ = ∏ u, fourierWeight (T u)
  rw [he,←pow_mul,show (2*∑ i,(ts i).cost)*2 = 4*∑ i,(ts i).cost by omega,mul_comm]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_support` -/

section

/-! # Occupied pins and components of the physical Gaussian-frequency table -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalFourierSplit
variable {n m d : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

theorem physicalRowGroups_off (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) {r}
    (hr : r ∉ Set.range rs) : physicalRowGroups flip rs r=∅ :=
  Function.extend_apply' _ _ _ hr

theorem physicalColGroups_off (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) {c}
    (hc : c ∉ Set.range cs) : physicalColGroups flip cs c=∅ :=
  Function.extend_apply' _ _ _ hc

theorem physicalTable_slot_iff (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (s : Quotient p.square) (t : Quotient p.circle) :
    physicalTable h u rs cs (rs s) (cs t)≠0 ↔ Nonempty (ChainCoordinateSlots flip u s t) := by
  have he := Nat.card_congr (chainTableSlotEquiv flip (s,t) u)
  change chainTableDegree flip (s,t) u = Nat.card (ChainCoordinateSlots flip u s t) at he
  have hh := (physicalTable_on h u rs cs s t).trans he
  constructor
  · intro hn
    apply (Nat.card_pos_iff.mp ?_).1
    by_contra! hz
    exact hn (Fin.ext (hh.trans (by omega)))
  · rintro ⟨x⟩ hz
    have hp := Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
    rw [← hh,hz] at hp
    exact (Nat.lt_irrefl 0) hp

private theorem classRow_occupied (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (s : Quotient p.square) (hu : u∈chainVertexGroups flip (.inl s : ChainVertex p)) :
    ∃ c, physicalTable h u rs cs (rs s) c ≠ 0 := by
  obtain ⟨⟨i,r⟩,hs,hg⟩ := (mem_vertexGroups ..).mp hu
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (ts i) r
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨i,r,c⟩,⟨0,Nat.pos_of_ne_zero hc⟩⟩
  exact ⟨cs (chainColumn (p:=p) a),(physicalTable_slot_iff h u rs cs _ _).mpr ⟨a,hg,hs,rfl⟩⟩

private theorem classCol_occupied (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (t : Quotient p.circle) (hu : u∈chainVertexGroups flip (.inr t : ChainVertex p)) :
    ∃ r, physicalTable h u rs cs r (cs t) ≠ 0 := by
  obtain ⟨⟨i,c⟩,ht,hg⟩ := (mem_vertexGroups ..).mp hu
  obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated (ts i) c
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨i,r,c⟩,⟨0,Nat.pos_of_ne_zero hr⟩⟩
  exact ⟨rs (chainRow (p:=p) a),(physicalTable_slot_iff h u rs cs _ _).mpr ⟨a,hg,rfl,ht⟩⟩

theorem physicalRowGroups_iff_active (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (r : Fin m) :
    u∈physicalRowGroups flip rs r ↔ ∃ c, physicalTable h u rs cs r c≠0 := by
  constructor
  · intro hr
    have hp : r∈Set.range rs := by
      by_contra hh
      rw [physicalRowGroups_off _ _ hh] at hr
      exact Finset.notMem_empty _ hr
    obtain ⟨s,rfl⟩ := hp
    rw [physicalRowGroups_on] at hr
    exact classRow_occupied h u rs cs s hr
  · rintro ⟨c,hc⟩
    exact (physicalTable_active h u rs cs hc).1

theorem physicalColGroups_iff_active (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (c : Fin d) :
    u∈physicalColGroups flip cs c ↔ ∃ r, physicalTable h u rs cs r c≠0 := by
  constructor
  · intro hc
    have hp : c∈Set.range cs := by
      by_contra hh
      rw [physicalColGroups_off _ _ hh] at hc
      exact Finset.notMem_empty _ hc
    obtain ⟨t,rfl⟩ := hp
    rw [physicalColGroups_on] at hc
    exact classCol_occupied h u rs cs t hc
  · rintro ⟨r,hr⟩
    exact (physicalTable_active h u rs cs hr).2

/-- Every pin chosen from the actual group's occupied triple labels is paid by
its pinned Fourier energy, independently of the choice of enumeration. -/
theorem physicalTable_usesPins (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    {a b : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (hR : ∀ i, P i∈nativeRowPins flip rs u) (hC : ∀ j, Q j∈nativeColPins flip cs u) :
    HorizontalPins.UsesPins P Q (physicalTable h u rs cs) :=
  ⟨fun i => (physicalRowGroups_iff_active h u rs cs _).mp (Finset.mem_filter.mp (hR i)).2.1,
   fun j => (physicalColGroups_iff_active h u rs cs _).mp (Finset.mem_filter.mp (hC j)).2.1⟩


private def labelVertex (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    ChainGroupVertex (p:=p) flip u → Vertex (physicalTable h u rs cs)
  | ⟨.inl s,hs⟩ => .inl ⟨rs s,classRow_occupied h u rs cs s hs⟩
  | ⟨.inr t,ht⟩ => .inr ⟨cs t,classCol_occupied h u rs cs t ht⟩

private theorem labelVertex_surj (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    Function.Surjective (labelVertex h u rs cs) := by
  rintro (⟨r,c,hh⟩|⟨c,r,hh⟩)
  · have hr : r∈Set.range rs := by by_contra hn; exact hh (physicalTable_off h u rs cs (Or.inl hn))
    obtain ⟨s,rfl⟩ := hr
    exact ⟨⟨.inl s,by simpa using (physicalTable_active h u rs cs hh).1⟩,rfl⟩
  · have hc : c∈Set.range cs := by by_contra hn; exact hh (physicalTable_off h u rs cs (Or.inr hn))
    obtain ⟨t,rfl⟩ := hc
    exact ⟨⟨.inr t,by simpa using (physicalTable_active h u rs cs hh).2⟩,rfl⟩

private theorem labelVertex_step (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    {x y : ChainGroupVertex (p:=p) flip u} (hh : ChainGroupAdjacent flip u x y) :
    Adj _ (labelVertex h u rs cs x) (labelVertex h u rs cs y) := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨a,ha,⟨hx',hy'⟩|⟨hy',hx'⟩⟩ := hh
  · change x=_ at hx'; change y=_ at hy'; subst x; subst y
    exact (physicalTable_slot_iff h u rs cs _ _).mpr ⟨a,ha,rfl,rfl⟩
  · change x=_ at hx'; change y=_ at hy'; subst x; subst y
    exact (physicalTable_slot_iff h u rs cs _ _).mpr ⟨a,ha,rfl,rfl⟩

theorem physicalTable_connected (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    ∃ root : Vertex (physicalTable h u rs cs), ∀ x, Relation.ReflTransGen (Adj _) root x := by
  obtain ⟨root,hr⟩ := chainGroup_connected (p:=p) flip u
  refine ⟨labelVertex h u rs cs root,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := labelVertex_surj h u rs cs x
  have hy := hr y
  induction hy with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (labelVertex_step h u rs cs hs)

private theorem nativeRowDegree (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (s : Quotient p.square) :
    Nat.card {c : Fin d // physicalTable h u rs cs (rs s) c ≠ 0} ≤ 4 := by
  let A := {a : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip a=u ∧ chainRow (p:=p) a=s}
  have hex (c : {c : Fin d // physicalTable h u rs cs (rs s) c≠0}) :
      ∃ a : A, cs (chainColumn (p:=p) a.val)=c.val := by
    obtain ⟨c,hc⟩ := c
    have hr : c∈Set.range cs := by by_contra hn; exact hc (physicalTable_off h u rs cs (Or.inr hn))
    obtain ⟨t,rfl⟩ := hr
    obtain ⟨a,hg,hs,ht⟩ := (physicalTable_slot_iff h u rs cs _ _).mp hc
    exact ⟨⟨a,hg,hs⟩,congrArg cs ht⟩
  choose f hf using hex
  apply (Nat.card_le_card_of_injective f (fun x y he => Subtype.ext ((hf x).symm.trans
    ((congrArg (fun a : A => cs (chainColumn (p:=p) a.val)) he).trans (hf y))))).trans
  exact recoveredPatternSector_group_row_slots_le_four h u s

private theorem nativeColDegree (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (t : Quotient p.circle) :
    Nat.card {r : Fin m // physicalTable h u rs cs r (cs t) ≠ 0} ≤ 2 := by
  let A := {a : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=t}
  have hex (r : {r : Fin m // physicalTable h u rs cs r (cs t)≠0}) :
      ∃ a : A, rs (chainRow (p:=p) a.val)=r.val := by
    obtain ⟨r,hr⟩ := r
    have hc : r∈Set.range rs := by by_contra hn; exact hr (physicalTable_off h u rs cs (Or.inl hn))
    obtain ⟨s,rfl⟩ := hc
    obtain ⟨a,hg,hs,ht⟩ := (physicalTable_slot_iff h u rs cs _ _).mp hr
    exact ⟨⟨a,hg,ht⟩,congrArg rs hs⟩
  choose f hf using hex
  apply (Nat.card_le_card_of_injective f (fun x y he => Subtype.ext ((hf x).symm.trans
    ((congrArg (fun a : A => rs (chainRow (p:=p) a.val)) he).trans (hf y))))).trans
  exact recoveredPatternSector_group_column_slots_le_two h u t

/-- The physical group table meets the component cutoff required in the
eight-group tensor estimate, with a cost depending only on occupied pins. -/
theorem native_component_bound (h : recoveredPatternSector ts centered flip p)
    (u : HorizontalGroup) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    Nat.card (Components (nativeRowPins flip rs u) (nativeColPins flip cs u) (physicalTable h u rs cs)) ≤
      1+4*(nativeRowPins flip rs u).card+2*(nativeColPins flip cs u).card := by
  obtain ⟨root,hroot⟩ := physicalTable_connected h u rs cs
  refine components_card_le _ _ _ root hroot ?_ ?_
  · intro r hr
    have ⟨c,hc⟩ := (physicalRowGroups_iff_active h u rs cs _).mp (Finset.mem_filter.mp hr).2.1
    have hh : r∈Set.range rs := by by_contra hn; exact hc (physicalTable_off h u rs cs (Or.inl hn))
    obtain ⟨s,rfl⟩ := hh
    exact nativeRowDegree h u rs cs s
  · intro c hc
    have ⟨r,hr⟩ := (physicalColGroups_iff_active h u rs cs _).mp (Finset.mem_filter.mp hc).2.1
    have hh : c∈Set.range cs := by by_contra hn; exact hr (physicalTable_off h u rs cs (Or.inr hn))
    obtain ⟨t,rfl⟩ := hh
    exact nativeColDegree h u rs cs t

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
