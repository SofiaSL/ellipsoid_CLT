import graph.polynomial.vertical.initial_inventory
import graph.polynomial.horizontal.chain_factorials
import graph.vertical.initial.source.row_pruning
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.horizontal.group_degrees

/-!
# Initial

This module collects the following parts, each in its own section:

- `initial_factorials`: Fourier factorial weights in the initial collision Wick sum
- `initial_exceptional`: Cost of the exceptional initial coordinates
- `initial_tables`: The actual placed Fourier table of each horizontal source
- `initial_split`: Splitting the four placed source tables into shared partner arrays
- `initial_support`: Connected support and cut size of the actual source Fourier tables
- `initial_kernel`: Four-source pinned Fourier contraction for the initial vertical wrap
-/

/-! ## `initial_factorials` -/

section

/-! # Fourier factorial weights in the initial collision Wick sum

At any coordinate outside the pinned rectangle the root contributes no slots.
Two original source graphs can meet at this coordinate. Its Wick multiplicity
squared is exactly the product of the source Fourier factorials.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)

abbrev Coord := Quotient p.square × Quotient p.circle
abbrev Cell (q : Coord p) := Wick.PartitionFiber
  (fun x : GlobalSlots (copyDegree τ k) => coordinateClass p x.1) q
abbrev cellColor {q : Coord p} (a : Cell p k q) := a.val.1

abbrev CellPairing (q : Coord p) := Wick.Pairing (cellColor p k (q := q))
def Regular (q : Coord p) : Prop := q.1 ∉ rowPins p ∨ q.2 ∉ colPins p

def isSource (F : CopyFactor τ) : Prop := F.2.isLeft

noncomputable def sourceFrequency (q : Coord p) (u : Fin K) : ℕ :=
  Nat.card {a : Cell p k q // a.val.1.1 = u ∧ isSource a.val.1}

theorem pairing_card_product : Nat.card (Pairing p k) = ∏ q, Nat.card (CellPairing p k q) :=
  Wick.card_partitionPairing _ _

def cellWitness (W : Pairing p k) (q : Coord p) : CellPairing p k q :=
  Wick.restrictPartition _ W.val W.property q

private theorem root_irregular (b : Fin K) (i : Fin 4) :
    ¬ Regular p (coordinateClass p (⟨b,Sum.inr i⟩ : CopyFactor τ)) := by
  intro h
  apply h.elim
  · intro hr
    exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
  · intro hc
    exact hc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b,i),Finset.mem_univ _,rfl⟩))

private theorem regular_source {q : Coord p} (h : Regular p q) (a : Cell p k q) :
    isSource a.val.1 := by
  obtain ⟨⟨⟨b,e⟩,s⟩,hcoord⟩ := a
  cases e with
  | inl y => trivial
  | inr i => exact False.elim (root_irregular p b i (by rw [show coordinateClass p ⟨b,Sum.inr i⟩ = q from hcoord]; exact h))

private theorem regular_membership {q : Coord p} (h : Regular p q) (a : Cell p k q) :
    a.val.1.1 ∈ rowGroups p q.1 ∧ a.val.1.1 ∈ colGroups p q.2 := by
  have hs := regular_source p k h a
  obtain ⟨⟨⟨b,e⟩,s⟩,hcoord⟩ := a
  cases e with
  | inr i => cases hs
  | inl y => exact ⟨(rowGroups_mem p).mpr ⟨y.1,congrArg Prod.fst hcoord⟩,
      (colGroups_mem p).mpr ⟨y.2,congrArg Prod.snd hcoord⟩⟩

private theorem regular_color_iff {q : Coord p} (h : Regular p q) (a b : Cell p k q) :
    cellColor p k a = cellColor p k b ↔ a.val.1.1=b.val.1.1 := by
  refine ⟨congrArg Sigma.fst,?_⟩
  have ha := regular_source p k h a
  have hb := regular_source p k h b
  obtain ⟨⟨⟨u,e⟩,s⟩,hc⟩ := a
  obtain ⟨⟨⟨v,f⟩,t⟩,hd⟩ := b
  intro huv
  change u=v at huv
  subst v
  cases e with
  | inr i => cases ha
  | inl x =>
    cases f with
    | inr i => cases hb
    | inl y =>
      have hxy := hc.trans hd.symm
      have hr := sourceRow_injective p u (show sourceRow p u x.1 = sourceRow p u y.1 from congrArg Prod.fst hxy)
      have ht := sourceCol_injective p u (show sourceCol p u x.2 = sourceCol p u y.2 from congrArg Prod.snd hxy)
      exact congrArg (fun z => (⟨u,Sum.inl z⟩ : CopyFactor τ)) (Prod.ext hr ht)

private theorem regular_two_cover (hK : 2 ≤ K) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k)
    {q : Coord p} (h : Regular p q) :
    ∃ u v : Fin K, u≠v ∧ ∀ a : Cell p k q, a.val.1.1 = u ∨ a.val.1.1 = v := by
  cases isEmpty_or_nonempty (Cell p k q) with
  | inl he => exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,fun a => (he.false a).elim⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    let b := (cellWitness p k W q).val a
    let u := a.val.1.1
    let v := b.val.1.1
    have huv : u ≠ v := fun he => (cellWitness p k W q).property.2 a
      ((regular_color_iff p k h a b).mpr he).symm
    refine ⟨u,v,huv,fun z => ?_⟩
    have aux (S : Finset (Fin K)) (hu : u∈S) (hv : v∈S) (hz : z.val.1.1 ∈ S)
        (hs : S.card = 2) : z.val.1.1 = u ∨ z.val.1.1 = v := by
      have hS : ({u,v} : Finset (Fin K)) = S :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
          (by simp only [Finset.card_pair huv,hs,le_refl])
      simpa only [←hS,Finset.mem_insert,Finset.mem_singleton] using hz
    rcases h with hr | hc
    · exact aux _ (regular_membership p k (Or.inl hr) a).1
        (regular_membership p k (Or.inl hr) b).1 (regular_membership p k (Or.inl hr) z).1
        (ordinary_row_two p k W hshape hm q.1 hr)
    · exact aux _ (regular_membership p k (Or.inr hc) a).2
        (regular_membership p k (Or.inr hc) b).2 (regular_membership p k (Or.inr hc) z).2
        (ordinary_col_two p k W hshape q.2 hc)

private theorem regular_sourceFrequency {q : Coord p} (h : Regular p q) (u : Fin K) :
    sourceFrequency p k q u = Nat.card {a : Cell p k q // a.val.1.1 = u} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun a => and_iff_left (regular_source p k h a)))

theorem regular_coordinate_factorial (hK : 2 ≤ K) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k)
    {q : Coord p} (h : Regular p q) :
    (Nat.card (CellPairing p k q))^2 = ∏ u, (sourceFrequency p k q u).factorial := by
  let color := fun a : Cell p k q => a.val.1.1
  let A := fun u : Fin K => {a : Cell p k q // color a = u}
  obtain ⟨u,v,huv,hcover⟩ := regular_two_cover p k hK W hshape hm h
  let e := (Wick.recolorEquiv (cellColor p k (q := q)) color
    (regular_color_iff p k h)).trans (Wick.twoFiberPairingEquiv color u v huv hcover)
  let w : A u ≃ A v := e (cellWitness p k W q)
  have he : Nat.card (CellPairing p k q) = (sourceFrequency p k q u).factorial := by
    rw [regular_sourceFrequency p k h]
    exact (Nat.card_congr (e.trans (Equiv.equivCongr (Equiv.refl (A u)) w.symm))).trans Nat.card_perm
  have hv : sourceFrequency p k q v = sourceFrequency p k q u := by
    simp only [regular_sourceFrequency p k h]
    exact Nat.card_congr w.symm
  have hsupport (z : Fin K) (hz : z ∉ ({u,v} : Finset _)) : sourceFrequency p k q z = 0 := by
    have : IsEmpty (A z) := ⟨fun a => hz (by rw [← a.property]; simpa using hcover a.val)⟩
    rw [regular_sourceFrequency p k h]
    exact @Nat.card_of_isEmpty (A z) _
  have hprod := Finset.prod_subset (f:=fun z => (sourceFrequency p k q z).factorial)
    (Finset.subset_univ ({u,v} : Finset _)) (fun z _ hz => by rw [hsupport z hz]; rfl)
  rw [←hprod,Finset.prod_pair huv,hv,he,pow_two]

/-- Each nonzero frequency outside the pinned rectangle has exactly one
partner copy with the same local frequency. -/
theorem regular_partner (hK : 2 ≤ K) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k)
    {q : Coord p} (h : Regular p q) (u : Fin K) (hu : sourceFrequency p k q u ≠ 0) :
    ∃ v, v≠u ∧ sourceFrequency p k q v=sourceFrequency p k q u ∧
      ∀ j, sourceFrequency p k q j ≠ 0 → j=u ∨ j=v := by
  let color := fun a : Cell p k q => a.val.1.1
  obtain ⟨i,j,hij,hcover⟩ := regular_two_cover p k hK W hshape hm h
  let e := (Wick.recolorEquiv (cellColor p k (q := q)) color
    (regular_color_iff p k h)).trans (Wick.twoFiberPairingEquiv color i j hij hcover)
  have he : sourceFrequency p k q i=sourceFrequency p k q j := by
    simp only [regular_sourceFrequency p k h]
    exact Nat.card_congr (e (cellWitness p k W q))
  have supp (v : Fin K) (hv : sourceFrequency p k q v ≠ 0) : v=i ∨ v=j := by
    rw [regular_sourceFrequency p k h] at hv
    obtain ⟨a,ha⟩ := (Nat.card_ne_zero.mp hv).1
    simpa only [ha] using hcover a
  rcases supp u hu with rfl | rfl
  · exact ⟨j,hij.symm,he.symm,supp⟩
  · exact ⟨i,hij,he,fun z hz => (supp z hz).symm⟩

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_exceptional` -/

section

/-! # Cost of the exceptional initial coordinates

The old slots at pinned coordinates are paid for by the four slots incident
to their original source row. The new root contributes at most four slots
per copy, even when its ports coincide.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)

private noncomputable def rowOf (r : Quotient p.square) (b : rowGroups p r) :
    Fin (τ b.val).squares :=
  ((rowGroups_mem p).mp b.property).choose

private theorem rowOf_eq (r : Quotient p.square) (b : rowGroups p r) (x : Fin (τ b.val).squares)
    (he : sourceRow p b.val x = r) : rowOf p r b = x :=
  sourceRow_injective p b.val (((rowGroups_mem p).mp b.property).choose_spec.trans he.symm)

private abbrev RowChart (R : Finset (Quotient p.square)) :=
  (Σ r : R, Σ b : rowGroups p r.val, VerticalRootPairGramWick.SourceRowSlots (τ b.val) (rowOf p r.val b)) ⊕
    (Σ b : Fin K, Σ i : Fin 4, Fin (extraDegree (k b) i))

private noncomputable def decodeRow (R : Finset (Quotient p.square)) : RowChart p k R → GlobalSlots (copyDegree τ k)
  | .inl ⟨r,b,x⟩ => sourceRowSlot τ k b.val (rowOf p r.val b) x
  | .inr ⟨b,i,s⟩ => rootSlot τ k b i s

private theorem root_card (t : Fin 5) : (∑ i : Fin 4, extraDegree t i) ≤ 4 := by
  fin_cases t <;> decide

private theorem rowChart_card (R : Finset (Quotient p.square))
    (hshape : ∀ b, ProfileShape (τ b)) :
    Nat.card (RowChart p k R) ≤ 4*(∑ r ∈ R,(rowGroups p r).card) + 4*K := by
  classical
  rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_sigma,Fintype.card_fin,ProfileShape.row_card _ (hshape _),
    Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  simp only [Nat.cast_id]
  rw [←Finset.sum_mul,Finset.sum_coe_sort R (fun r => (rowGroups p r).card), Nat.mul_comm 4]
  apply Nat.add_le_add_left
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun b _ => root_card (k b))).trans_eq (by simp [Nat.mul_comm])

private theorem restricted_slots_card (R : Finset (Quotient p.square))
    (T : GlobalSlots (copyDegree τ k) → Prop) (hshape : ∀ b, ProfileShape (τ b))
    (hR : ∀ (x : GlobalSlots (copyDegree τ k)), T x → isSource x.1 → (coordinateClass p x.1).1 ∈ R) :
    Nat.card {x // T x} ≤ 4*(∑ r ∈ R,(rowGroups p r).card) + 4*K := by
  have hc (x : {x // T x}) : ∃ t : RowChart p k R, decodeRow p k R t = x.val := by
    obtain ⟨⟨⟨b,e⟩,s⟩,hx⟩ := x
    cases e with
    | inr i => exact ⟨.inr ⟨b,i,s⟩,rfl⟩
    | inl y =>
      rcases y with ⟨a,c⟩
      let r := sourceRow p b a
      let hmem : r ∈ R := hR ⟨⟨b,Sum.inl (a,c)⟩,s⟩ hx (by rfl)
      let u : rowGroups p r := ⟨b,(rowGroups_mem p).mpr ⟨a,rfl⟩⟩
      have hr : rowOf p r u = a := rowOf_eq p r u a rfl
      obtain ⟨z,hz⟩ : ∃ z : VerticalRootPairGramWick.SourceRowSlots (τ b) (rowOf p r u),
          sourceRowSlot τ k b (rowOf p r u) z = ⟨⟨b,Sum.inl (a,c)⟩,s⟩ := by
        rw [hr]
        exact ⟨⟨c,s⟩,rfl⟩
      exact ⟨.inl ⟨⟨r,hmem⟩,u,z⟩,hz⟩
  apply (Nat.card_le_card_of_injective (fun x => (hc x).choose) ?_).trans (rowChart_card p k R hshape)
  intro a b he
  exact Subtype.ext ((hc a).choose_spec.symm.trans ((congrArg (decodeRow p k R) he).trans (hc b).choose_spec))

theorem cell_slots_le (hshape : ∀ b, ProfileShape (τ b)) (q : Coord p) :
    Nat.card (Cell p k q) ≤ 8*K := by
  have hh := restricted_slots_card p k {q.1} (fun x => coordinateClass p x.1=q) hshape
    (fun _ hx _ => Finset.mem_singleton.mpr (congrArg Prod.fst hx))
  have hcard : (rowGroups p q.1).card ≤ K := by simpa using Finset.card_le_univ (rowGroups p q.1)
  simp only [Finset.sum_singleton] at hh
  change Nat.card {x : GlobalSlots (copyDegree τ k) // coordinateClass p x.1=q} ≤ 8*K
  omega

theorem exceptional_slots_le (hshape : ∀ b, ProfileShape (τ b)) :
    (∑ q ∈ Finset.univ.filter (fun q : Coord p => ¬Regular p q), Nat.card (Cell p k q)) ≤
      4*pinnedRows p+4*K := by
  classical
  let E := Finset.univ.filter (fun q : Coord p => ¬Regular p q)
  let T := fun x : GlobalSlots (copyDegree τ k) => coordinateClass p x.1 ∈ E
  have H := restricted_slots_card p k (rowPins p) T hshape (by
    intro x hx _
    have hh := (Finset.mem_filter.mp hx).2
    exact by_contra (fun hr => hh (Or.inl hr)))
  let e : (Σ q : E,Cell p k q.val) ≃ {x // T x} := {
    toFun := fun ⟨q,x⟩ => ⟨x.val,by change coordinateClass p x.val.1 ∈ E; rw [show coordinateClass p x.val.1 = q.val from x.property]; exact q.property⟩
    invFun := fun x => ⟨⟨_,x.property⟩,x.val,rfl⟩
    left_inv := by rintro ⟨⟨q,hq⟩,⟨x,hx⟩⟩; cases hx; rfl
    right_inv := fun _ => rfl }
  rw [←Nat.card_congr e,Nat.card_sigma,Finset.sum_coe_sort E (fun q => Nat.card (Cell p k q))] at H
  exact H

/-- The multiplicative Wick cost left over from the source Fourier norms
depends only on pinned row incidences and the fixed number of copies. -/
theorem pairing_fourier_bound (hK : 2 ≤ K) (W : Pairing p k)
    (hshape : ∀ b,ProfileShape (τ b)) (hm : AllSectorMarked p k) :
    (Nat.card (Pairing p k))^2 ≤
      (8*K)^(2*(4*pinnedRows p+4*K)) * ∏ q, ∏ b, (sourceFrequency p k q b).factorial := by
  classical
  let L (q : Coord p) := if ¬Regular p q then Nat.card (Cell p k q) else 0
  have hL : ∑ q, L q ≤ 4*pinnedRows p+4*K := by
    simpa only [L,←Finset.sum_filter] using exceptional_slots_le p k hshape
  have hc (q : Coord p) : (Nat.card (CellPairing p k q))^2 ≤
      ((8*K)^2)^(L q) * ∏ b, (sourceFrequency p k q b).factorial := by
    by_cases h : Regular p q
    · simp only [L,h,not_true_eq_false,ite_false,pow_zero,one_mul,regular_coordinate_factorial p k hK W hshape hm h,le_refl]
    · have hp := Wick.pairing_card_le_pow (cellColor p k (q:=q))
      rw [←Nat.card_eq_fintype_card] at hp
      have hv := hp.trans (Nat.pow_le_pow_left (cell_slots_le p k hshape q) _)
      have ha := Nat.pow_le_pow_left hv 2
      have hpos : 0 < ∏ b, (sourceFrequency p k q b).factorial :=
        Finset.prod_pos (fun _ _ => Nat.factorial_pos _) 
      simp only [L,h,not_false_eq_true,ite_true]
      rw [←pow_mul,Nat.mul_comm 2 (Nat.card (Cell p k q)),pow_mul]
      exact ha.trans (Nat.le_mul_of_pos_right _ hpos)
  calc
    _ = ∏ q, (Nat.card (CellPairing p k q))^2 := by rw [pairing_card_product,Finset.prod_pow]
    _ ≤ _ := Finset.prod_le_prod (fun q _ => hc q)
    _ = ((8*K)^2)^(∑ q,L q) * ∏ q, ∏ b, (sourceFrequency p k q b).factorial := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hL)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_tables` -/

section

/-! # The actual placed Fourier table of each horizontal source

A source embedding is injective on its own old rows and columns. Its
quotient-coordinate frequencies therefore recover exactly the physical
Fourier index in the existing horizontal kernel.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape
variable {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)

theorem sourceFrequency_placed (b : Fin K) (a : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) :
    sourceFrequency p k (sourceRow p b a,sourceCol p b c) b = (τ b).edge a c := by
  let S := {x : Cell p k (sourceRow p b a,sourceCol p b c) // x.val.1.1=b ∧ isSource x.val.1}
  let e : Fin ((τ b).edge a c) → S := fun s => ⟨⟨⟨⟨b,.inl (a,c)⟩,s⟩,rfl⟩,rfl,by rfl⟩
  have hi : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun z : S => z.val.val.2.val) he)
  have hs : Function.Surjective e := by
    rintro ⟨⟨⟨⟨v,f⟩,s⟩,hv⟩,hb,hf⟩
    change v=b at hb
    subst v
    cases f with
    | inr i => cases hf
    | inl y =>
      obtain ⟨x,y⟩ := y
      have hx : x=a := sourceRow_injective p b (show sourceRow p b x = sourceRow p b a from congrArg Prod.fst hv)
      have hy : y=c := sourceCol_injective p b (show sourceCol p b y = sourceCol p b c from congrArg Prod.snd hv)
      subst x y
      exact ⟨s,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)).symm.trans (Nat.card_fin _)

theorem sourceFrequency_active (q : Coord p) (b : Fin K) (h : sourceFrequency p k q b ≠ 0) :
    b ∈ rowGroups p q.1 ∧ b ∈ colGroups p q.2 := by
  obtain ⟨⟨⟨⟨⟨v,f⟩,s⟩,hv⟩,hb,hf⟩⟩ := (Nat.card_ne_zero.mp h).1
  change v=b at hb
  subst v
  cases f with
  | inr i => cases hf
  | inl y => exact ⟨(rowGroups_mem p).mpr ⟨y.1,congrArg Prod.fst hv⟩,
      (colGroups_mem p).mpr ⟨y.2,congrArg Prod.snd hv⟩⟩

theorem source_low_index {σ : FramedShape} (hσ : ProfileShape σ) :
    ∀ a c, σ.toShape.index a c ≤ 2 := by
  change ∀ (a : Fin σ.squares) (c : Fin (σ.interior+2)), σ.edge a c ≤ 2
  intro a c
  let e : Fin (σ.edge a c) → SourceCircleSlots σ c := fun s => ⟨a,s⟩
  have hi : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun z : SourceCircleSlots σ c => z.2.val) he)
  have hc := Nat.card_le_card_of_injective e hi
  rw [Nat.card_fin,Nat.card_eq_fintype_card,sourceCircleSlots_card_column,
    ProfileShape.cols hσ c,ite_eq_left c.isLt] at hc
  change σ.edge a c ≤ 2
  split at hc <;> omega

def rowPlacement (rs : Quotient p.square ↪ Fin m) (b : Fin K) : Fin (τ b).squares ↪ Fin m :=
  (⟨sourceRow p b,sourceRow_injective p b⟩ : Fin (τ b).squares ↪ Quotient p.square).trans rs

def colPlacement (cs : Quotient p.circle ↪ Fin d) (b : Fin K) : Fin ((τ b).interior+2) ↪ Fin d :=
  (⟨sourceCol p b,sourceCol_injective p b⟩ : Fin ((τ b).interior+2) ↪ Quotient p.circle).trans cs

noncomputable def sourceTable (hshape : ∀ b,ProfileShape (τ b)) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (b : Fin K) : FourierIndex d m :=
  (τ b).toShape.placedIndex (source_low_index (hshape b)) (rowPlacement p rs b) (colPlacement p cs b)

theorem sourceTable_on (hshape : ∀ b,ProfileShape (τ b)) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (b : Fin K) (q : Coord p) :
    (sourceTable p hshape rs cs b (rs q.1) (cs q.2)).val = sourceFrequency p k q b := by
  by_cases hr : b∈rowGroups p q.1
  · by_cases hc : b∈colGroups p q.2
    · obtain ⟨a,ha⟩ := (rowGroups_mem p).mp hr
      obtain ⟨c,hc⟩ := (colGroups_mem p).mp hc
      obtain rfl : q = (sourceRow p b a,sourceCol p b c) := Prod.ext ha.symm hc.symm
      change (((τ b).toShape.placedIndex _ _ _ ((rowPlacement p rs b) a) ((colPlacement p cs b) c))).val=_
      exact (congrArg Fin.val (placedIndex_apply (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b) a c)).trans
        (sourceFrequency_placed p k b a c).symm
    · have hz : sourceFrequency p k q b = 0 := by_contra (fun h => hc (sourceFrequency_active p k q b h).2)
      have hx : cs q.2 ∉ Set.range (colPlacement p cs b) :=
        fun ⟨c,he⟩ => hc ((colGroups_mem p).mpr ⟨c,cs.injective he⟩)
      rw [hz]
      exact congrArg Fin.val (placedIndex_eq_zero_of_not_mem_circleRange (τ b).toShape _
        (rowPlacement p rs b) (colPlacement p cs b) (rs q.1) hx)
  · have hz : sourceFrequency p k q b = 0 := by_contra (fun h => hr (sourceFrequency_active p k q b h).1)
    have hx : rs q.1 ∉ Set.range (rowPlacement p rs b) :=
      fun ⟨a,he⟩ => hr ((rowGroups_mem p).mpr ⟨a,rs.injective he⟩)
    rw [hz]
    exact congrArg Fin.val (placedIndex_eq_zero_of_not_mem_squareRange (τ b).toShape _
      (rowPlacement p rs b) (colPlacement p cs b) hx (cs q.2))

theorem sourceTable_off (hshape : ∀ b,ProfileShape (τ b)) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (b : Fin K) {r c} (h : r∉Set.range rs ∨ c∉Set.range cs) :
    sourceTable p hshape rs cs b r c = 0 := by
  cases h with
  | inl hr =>
    exact placedIndex_eq_zero_of_not_mem_squareRange (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b)
        (fun ⟨a,he⟩ => hr ⟨sourceRow p b a,he⟩) c
  | inr hc =>
    exact placedIndex_eq_zero_of_not_mem_circleRange (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b) r
        (fun ⟨a,he⟩ => hc ⟨sourceCol p b a,he⟩)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_split` -/

section

/-! # Splitting the four placed source tables into shared partner arrays -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
variable {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
variable (hshape : ∀ b,ProfileShape (τ b))
variable (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)

noncomputable def rowsAt : Fin m → Finset (Fin K) :=
  Function.extend rs (rowGroups p) (fun _ => ∅)
noncomputable def colsAt : Fin d → Finset (Fin K) :=
  Function.extend cs (colGroups p) (fun _ => ∅)

@[simp] theorem rowsAt_on (r : Quotient p.square) : rowsAt p rs (rs r) = rowGroups p r :=
  rs.injective.extend_apply ..
@[simp] theorem colsAt_on (c : Quotient p.circle) : colsAt p cs (cs c) = colGroups p c :=
  cs.injective.extend_apply ..

noncomputable def localRows (u : Fin K) := ((rowPins p).map rs).filter (fun r => u∈rowsAt p rs r)
noncomputable def localCols (u : Fin K) := ((colPins p).map cs).filter (fun c => u∈colsAt p cs c)

private def doublePin (r : Fin m) (c : Fin d) : Prop := r∈(rowPins p).map rs ∧ c∈(colPins p).map cs

noncomputable def pairTable (u v : Fin K) : FourierIndex d m := fun r c =>
  if u≠v ∧ ¬doublePin p rs cs r c then min (sourceTable p hshape rs cs u r c)
    (sourceTable p hshape rs cs v r c) else 0

noncomputable def exceptionalTable (u : Fin K) : FourierIndex d m := fun r c =>
  if doublePin p rs cs r c then sourceTable p hshape rs cs u r c else 0

theorem exceptionalTable_on (u : Fin K) (r : Fin m) (c : Fin d)
    (h : r∈(rowPins p).map rs ∧ c∈(colPins p).map cs) :
    exceptionalTable p hshape rs cs u r c = sourceTable p hshape rs cs u r c := if_pos h

theorem exceptionalTable_off (u : Fin K) (r : Fin m) (c : Fin d)
    (h : ¬(r∈(rowPins p).map rs ∧ c∈(colPins p).map cs)) :
    exceptionalTable p hshape rs cs u r c = 0 := if_neg h

theorem pairTable_comm (u v : Fin K) :
    pairTable p hshape rs cs u v = pairTable p hshape rs cs v u := by
  funext r c
  simp only [pairTable,(ne_comm (a:=u) (b:=v)),min_comm (sourceTable p hshape rs cs u r c)]

@[simp] theorem pairTable_self (u : Fin K) : pairTable p hshape rs cs u u = 0 := by
  funext r c
  simp [pairTable]

include k in
private theorem active (u : Fin K) {r c} (h : sourceTable p hshape rs cs u r c ≠ 0) :
    u∈rowsAt p rs r ∧ u∈colsAt p cs c := by
  obtain ⟨s,rfl⟩ : r∈Set.range rs := by_contra (fun hr => h (sourceTable_off p hshape _ _ u (Or.inl hr)))
  obtain ⟨t,rfl⟩ : c∈Set.range cs := by_contra (fun hc => h (sourceTable_off p hshape _ _ u (Or.inr hc)))
  simp only [rowsAt_on,colsAt_on]
  exact sourceFrequency_active p k (s,t) u (fun hn => h (Fin.ext ((sourceTable_on p k hshape rs cs u (s,t)).trans hn)))

private theorem pair_active {u v : Fin K} {r c} (h : pairTable p hshape rs cs u v r c ≠ 0) :
    u≠v ∧ sourceTable p hshape rs cs u r c ≠ 0 ∧ sourceTable p hshape rs cs v r c ≠ 0 := by
  unfold pairTable at h
  split at h
  next hh =>
    exact ⟨hh.1,fun hz => h (by rw [hz,min_eq_left (Fin.zero_le _)]),
      fun hz => h (by rw [hz,min_eq_right (Fin.zero_le _)])⟩
  next => exact (h rfl).elim

private theorem partners (hK : 2 ≤ K) (W : Pairing p k) (hm : AllSectorMarked p k)
    (u : Fin K) {r c} (h : sourceTable p hshape rs cs u r c ≠ 0) (hd : ¬doublePin p rs cs r c) :
    ∃ v, v≠u ∧ sourceTable p hshape rs cs v r c=sourceTable p hshape rs cs u r c ∧
      ∀ j, sourceTable p hshape rs cs j r c ≠ 0 → j=u ∨ j=v := by
  obtain ⟨s,rfl⟩ : r∈Set.range rs := by_contra (fun hr => h (sourceTable_off p hshape _ _ u (Or.inl hr)))
  obtain ⟨t,rfl⟩ : c∈Set.range cs := by_contra (fun hc => h (sourceTable_off p hshape _ _ u (Or.inr hc)))
  have reg : Regular p (s,t) := by
    by_cases hr : s∈rowPins p
    · exact Or.inr (fun hc => hd ⟨Finset.mem_map_of_mem _ hr,Finset.mem_map_of_mem _ hc⟩)
    · exact Or.inl hr
  have deg (v : Fin K) (hv : sourceTable p hshape rs cs v (rs s) (cs t) ≠ 0) :
      sourceFrequency p k (s,t) v ≠ 0 := fun hz => hv (Fin.ext ((sourceTable_on p k hshape rs cs v (s,t)).trans hz))
  obtain ⟨v,hv,he,hu⟩ := regular_partner p k hK W hshape hm reg u (deg u h)
  refine ⟨v,hv,Fin.ext ?_,fun j hj => hu j (deg j hj)⟩
  exact (sourceTable_on p k hshape rs cs v (s,t)).trans (he.trans (sourceTable_on p k hshape rs cs u (s,t)).symm)

private theorem row_small (hshape : ∀ b,ProfileShape (τ b)) (W : Pairing p k) (hm : AllSectorMarked p k)
    {r : Fin m} (hr : r∉(rowPins p).map rs) : (rowsAt p rs r).card ≤ 2 := by
  by_cases h : r∈Set.range rs
  · obtain ⟨s,rfl⟩ := h
    rw [rowsAt_on,ordinary_row_two p k W hshape hm s (fun hn => hr (Finset.mem_map_of_mem _ hn))]
  · rw [rowsAt,Function.extend_apply' _ _ _ h]; simp

private theorem col_small (hshape : ∀ b,ProfileShape (τ b)) (W : Pairing p k)
    {c : Fin d} (hc : c∉(colPins p).map cs) : (colsAt p cs c).card ≤ 2 := by
  by_cases h : c∈Set.range cs
  · obtain ⟨s,rfl⟩ := h
    rw [colsAt_on,ordinary_col_two p k W hshape s (fun hn => hc (Finset.mem_map_of_mem _ hn))]
  · rw [colsAt,Function.extend_apply' _ _ _ h]; simp

private theorem unique_other {s : Finset (Fin K)} {u v w : Fin K}
    (hv : u≠v) (hw : u≠w) (hc : s.card≤2) (hu : u∈s) (hi : v∈s) (hj : w∈s) : v=w := by
  have hs : {u,v}=s := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hi))
    (by simpa only [Finset.card_pair hv] using hc)
  rw [← hs,Finset.mem_insert,Finset.mem_singleton] at hj
  exact ((hj.resolve_left hw.symm)).symm

/-- The symmetric array on all ordered pairs has a zero diagonal and gives
a single physical partner for each ordinary occupied source row and column. -/
theorem actual_isSplit (hK : 2 ≤ K) (W : Pairing p k) (hm : AllSectorMarked p k) (u : Fin K) :
    HorizontalFourierSplit.IsSplit (localRows p rs u) (localCols p cs u)
      (exceptionalTable p hshape rs cs u) (sourceTable p hshape rs cs u) (pairTable p hshape rs cs u) := by
  constructor
  · intro r c hcut
    unfold exceptionalTable
    split
    next he =>
      by_contra hn
      obtain ⟨hr,hc⟩ := active p k hshape rs cs u hn
      exact hcut.elim (fun hh => hh (Finset.mem_filter.mpr ⟨he.1,hr⟩)) (fun hh => hh (Finset.mem_filter.mpr ⟨he.2,hc⟩))
    next => rfl
  · intro v r c hr hc
    have hd : doublePin p rs cs r c := ⟨(Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hc).1⟩
    simp [pairTable,hd]
  · intro r c
    by_cases hd : doublePin p rs cs r c
    · simp [exceptionalTable,pairTable,hd]
    simp only [exceptionalTable,ite_eq_right (fun he => (hd he).elim),Fin.val_zero,zero_add]
    by_cases hz : sourceTable p hshape rs cs u r c=0
    · simp [pairTable,hz]
    obtain ⟨v,hv,he,hu⟩ := partners p k hshape rs cs hK W hm u hz hd
    rw [Finset.sum_eq_single v]
    · simp [pairTable,hv.symm,hd,he]
    · intro j _ hj
      have hj' : pairTable p hshape rs cs u j r c=0 := by
        by_contra hn
        obtain ⟨hju,_,ha⟩ := pair_active p hshape rs cs hn
        exact hj ((hu j ha).resolve_left hju.symm)
      simp [hj']
    · simp
  · intro r hpin v w c f hh hk
    obtain ⟨huv,hu,hv⟩ := pair_active p hshape rs cs hh
    obtain ⟨huw,_,hw⟩ := pair_active p hshape rs cs hk
    have hru := (active p k hshape rs cs u hu).1
    exact unique_other huv huw (row_small p k rs hshape W hm (fun h => hpin (Finset.mem_filter.mpr ⟨h,hru⟩)))
      hru (active p k hshape rs cs v hv).1 (active p k hshape rs cs w hw).1
  · intro c hpin v w r s hh hk
    obtain ⟨huv,hu,hv⟩ := pair_active p hshape rs cs hh
    obtain ⟨huw,_,hw⟩ := pair_active p hshape rs cs hk
    have hcu := (active p k hshape rs cs u hu).2
    exact unique_other huv huw (col_small p k cs hshape W (fun h => hpin (Finset.mem_filter.mpr ⟨h,hcu⟩)))
      hcu (active p k hshape rs cs v hv).2 (active p k hshape rs cs w hw).2

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_support` -/

section

/-! # Connected support and cut size of the actual source Fourier tables -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape HorizontalFourierSplit
variable {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
variable (hshape : ∀ b,ProfileShape (τ b))
variable (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (b : Fin K)

private theorem physical_edge (a : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) :
    (sourceTable p hshape rs cs b (rowPlacement p rs b a) (colPlacement p cs b c)).val = (τ b).edge a c :=
  congrArg Fin.val (placedIndex_apply (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b) a c)

private theorem row_occupied (x : Fin (τ b).squares) :
    ∃ c,sourceTable p hshape rs cs b (rowPlacement p rs b x) c ≠ 0 := by
  have hc := ProfileShape.row_card _ (hshape b) x
  obtain ⟨y,s⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) x))
  exact ⟨colPlacement p cs b y,fun he => (Nat.not_lt_zero _)
    (show s.val < 0 by simpa only [←physical_edge p hshape rs cs b x y,he,Fin.val_zero] using s.isLt)⟩

include hshape in
private theorem col_slots (c : Fin ((τ b).interior+2)) :
    0< Fintype.card (SourceCircleSlots (τ b) c) ∧ Fintype.card (SourceCircleSlots (τ b) c)≤2 := by
  rw [sourceCircleSlots_card_column,ProfileShape.cols (hshape b) c,ite_eq_left c.isLt]
  split <;> decide

private theorem col_occupied (y : Fin ((τ b).interior+2)) :
    ∃ r,sourceTable p hshape rs cs b r (colPlacement p cs b y) ≠ 0 := by
  obtain ⟨x,s⟩ := Fintype.card_pos_iff.mp (col_slots hshape b y).1
  exact ⟨rowPlacement p rs b x,fun he => (Nat.not_lt_zero _)
    (show s.val < 0 by simpa only [←physical_edge p hshape rs cs b x y,he,Fin.val_zero] using s.isLt)⟩

private theorem active_range {r c} (he : sourceTable p hshape rs cs b r c ≠ 0) :
    r∈Set.range (rowPlacement p rs b) ∧ c∈Set.range (colPlacement p cs b) := by
  constructor
  · by_contra hn
    exact he (placedIndex_eq_zero_of_not_mem_squareRange (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b) hn c)
  · by_contra hn
    exact he (placedIndex_eq_zero_of_not_mem_circleRange (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b) r hn)

private def vertexMap : (τ b).toShape.Vertex → HorizontalFourierSplit.Vertex (sourceTable p hshape rs cs b)
  | .inl a => .inl ⟨rowPlacement p rs b a,row_occupied p hshape rs cs b a⟩
  | .inr c => .inr ⟨colPlacement p cs b c,col_occupied p hshape rs cs b c⟩

private theorem map_surj : Function.Surjective (vertexMap p hshape rs cs b) := by
  rintro (⟨r,c,h⟩|⟨c,r,h⟩)
  · obtain ⟨a,rfl⟩ := (active_range p hshape rs cs b h).1
    exact ⟨.inl a,rfl⟩
  · obtain ⟨a,rfl⟩ := (active_range p hshape rs cs b h).2
    exact ⟨.inr a,rfl⟩

private theorem map_step {x y : (τ b).toShape.Vertex} (he : (τ b).toShape.Adjacent x y) :
    Adj (sourceTable p hshape rs cs b) (vertexMap p hshape rs cs b x) (vertexMap p hshape rs cs b y) := by
  cases x with
  | inl a =>
    cases y with
    | inl z => exact he.elim
    | inr c => exact fun hz => he ((physical_edge p hshape rs cs b a c).symm.trans (congrArg Fin.val hz))
  | inr c =>
    cases y with
    | inr z => exact he.elim
    | inl a => exact fun hz => he ((physical_edge p hshape rs cs b a c).symm.trans (congrArg Fin.val hz))

private theorem row_degree (a : Fin (τ b).squares) :
    Nat.card {c : Fin d // sourceTable p hshape rs cs b (rowPlacement p rs b a) c≠0} ≤ 4 := by
  let A := {c : Fin d // sourceTable p hshape rs cs b (rowPlacement p rs b a) c≠0}
  have has (z : A) : ∃ x : VerticalRootPairGramWick.SourceRowSlots (τ b) a, colPlacement p cs b x.1=z.val := by
    obtain ⟨y,hy⟩ := (active_range p hshape rs cs b z.property).2
    have hp : (τ b).edge a y ≠ 0 := fun he => z.property (hy ▸ Fin.ext ((physical_edge p hshape rs cs b a y).trans he))
    exact ⟨⟨y,⟨0,Nat.pos_of_ne_zero hp⟩⟩,hy⟩
  have hi : Function.Injective (fun z : A => (has z).choose) := fun _ _ he => Subtype.ext
    ((has _).choose_spec.symm.trans ((congrArg (fun x : VerticalRootPairGramWick.SourceRowSlots (τ b) a => colPlacement p cs b x.1) he).trans (has _).choose_spec))
  exact (Nat.card_le_card_of_injective _ hi).trans_eq
    ((Nat.card_eq_fintype_card).trans (ProfileShape.row_card _ (hshape b) a))

private theorem col_degree (c : Fin ((τ b).interior+2)) :
    Nat.card {r : Fin m // sourceTable p hshape rs cs b r (colPlacement p cs b c)≠0} ≤ 2 := by
  let A := {r : Fin m // sourceTable p hshape rs cs b r (colPlacement p cs b c)≠0}
  have has (z : A) : ∃ x : SourceCircleSlots (τ b) c,rowPlacement p rs b x.1=z.val := by
    obtain ⟨a,ha⟩ := (active_range p hshape rs cs b z.property).1
    have hp : (τ b).edge a c ≠ 0 := fun he => z.property (ha ▸ Fin.ext ((physical_edge p hshape rs cs b a c).trans he))
    exact ⟨⟨a,⟨0,Nat.pos_of_ne_zero hp⟩⟩,ha⟩
  have hi : Function.Injective (fun z : A => (has z).choose) := fun _ _ he => Subtype.ext
    ((has _).choose_spec.symm.trans ((congrArg (fun x : SourceCircleSlots (τ b) c => rowPlacement p rs b x.1) he).trans (has _).choose_spec))
  exact (Nat.card_le_card_of_injective _ hi).trans (by simpa only [Nat.card_eq_fintype_card] using (col_slots hshape b c).2)

private theorem localRow_origin {r} (hr : r∈localRows p rs b) : r∈Set.range (rowPlacement p rs b) := by
  obtain ⟨hq,hb⟩ := Finset.mem_filter.mp hr
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hq
  rw [rowsAt_on] at hb
  obtain ⟨a,he⟩ := (rowGroups_mem p).mp hb
  exact ⟨a,congrArg rs he⟩

private theorem localCol_origin {c} (hc : c∈localCols p cs b) : c∈Set.range (colPlacement p cs b) := by
  obtain ⟨hq,hb⟩ := Finset.mem_filter.mp hc
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hq
  rw [colsAt_on] at hb
  obtain ⟨a,he⟩ := (colGroups_mem p).mp hb
  exact ⟨a,congrArg cs he⟩

theorem source_components :
    Nat.card (Components (localRows p rs b) (localCols p cs b) (sourceTable p hshape rs cs b)) ≤
      1+4*(localRows p rs b).card+2*(localCols p cs b).card := by
  let v := vertexMap p hshape rs cs b
  refine components_card_le _ _ _ (v (.inr (τ b).toShape.left)) ?_ ?_ ?_
  · intro z
    obtain ⟨x,rfl⟩ := map_surj p hshape rs cs b z
    have hx := ProfileShape.connected (hshape b) x
    induction hx with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (map_step p hshape rs cs b h)
  · intro r hr
    obtain ⟨a,rfl⟩ := localRow_origin p rs b hr
    exact row_degree p hshape rs cs b a
  · intro c hc
    obtain ⟨y,rfl⟩ := localCol_origin p cs b hc
    exact col_degree p hshape rs cs b y

theorem uses_source_pins {a c : ℕ} (P : Fin a ↪ Fin m) (Q : Fin c ↪ Fin d)
    (hr : ∀ i,P i∈localRows p rs b) (hc : ∀ j,Q j∈localCols p cs b) :
    HorizontalPins.UsesPins P Q (sourceTable p hshape rs cs b) := by
  constructor
  · intro i
    obtain ⟨x,hx⟩ := localRow_origin p rs b (hr i)
    rw [←hx]
    exact row_occupied p hshape rs cs b x
  · intro j
    obtain ⟨y,hy⟩ := localCol_origin p cs b (hc j)
    rw [←hy]
    exact col_occupied p hshape rs cs b y

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_kernel` -/

section

/-! # Four-source pinned Fourier contraction for the initial vertical wrap

Every actual marked witness supplies the same symmetric array on either
endpoint of a partner edge. At fixed pins and exceptional Fourier tables
the network mass contracts against the pinned horizontal word energies.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins Quantitative OriginalEstimatesProof

theorem actual_network_fits {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hshape : ∀ b,ProfileShape (τ b)) (rs : Quotient p.square ↪ Fin m)
    (cs : Quotient p.circle ↪ Fin d) (hK : 2 ≤ K) (W : Pairing p k) (hm : AllSectorMarked p k)
    {A C : Fin K → ℕ} (pr : ∀ b, Fin (A b) ↪ Fin m) (pc : ∀ b, Fin (C b) ↪ Fin d)
    (hr : ∀ b, Finset.univ.map (pr b) = localRows p rs b)
    (hc : ∀ b, Finset.univ.map (pc b) = localCols p cs b) :
    ∃ X : HorizontalNetwork.Edge (Fin K) → FourierIndex d m,
      ∀ u, Fits pr pc (exceptionalTable p hshape rs cs) (fun b => 1+4*A b+2*C b) u
        (sourceTable p hshape rs cs u) (HorizontalNetwork.row (Fin K) X u) := by
  let Z := pairTable p hshape rs cs
  let X := fun e : HorizontalNetwork.Edge (Fin K) => Z e.val.1 e.val.2
  refine ⟨X,fun u => ?_⟩
  have hu : HorizontalNetwork.row (Fin K) X u = Z u := funext fun v =>
    HorizontalNetwork.row_restrict _ Z (pairTable_comm p hshape rs cs) (pairTable_self p hshape rs cs) u v
  have hR := congrArg Finset.card (hr u)
  have hC := congrArg Finset.card (hc u)
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hR hC
  unfold Fits
  rw [hr u,hc u,hu]
  refine ⟨uses_source_pins p hshape rs cs u _ _ ?_ ?_,?_,actual_isSplit p k hshape rs cs hK W hm u⟩
  · intro i
    rw [←hr u]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · intro j
    rw [←hc u]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · change _ ≤ 1+4*A u+2*C u
    rw [hR,hC]
    exact source_components p hshape rs cs u

theorem word_kernel_nonneg {j d m : ℕ} (hj : 0< j) (f : DerivationTree →₀ ℝ) (F : FourierIndex d m) :
    0 ≤ horizontalWordKernel f hj F := by
  rw [horizontalWordKernel,←labeledWord_kernel hj F]
  exact Finset.sum_nonneg fun z _ => by
    split <;> first | exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _) | exact le_rfl

noncomputable def sourceSquare (K d m N a b : ℕ) : ℝ :=
  (K:ℝ)^(1+4*a+2*b)*(N:ℝ)^(a+b+2)*(2*d) / ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

theorem fixed_profile_kernel {K d m N S : ℕ} [Nonempty (Fin K)] (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (j : Fin K → ℕ) (hj : ∀u,0< j u)
    (hN : ∀u,2*(j u*S)+1 ≤ N)
    {A C : Fin K → ℕ} (pr : ∀ b, Fin (A b) ↪ Fin m) (pc : ∀ b, Fin (C b) ↪ Fin d)
    (E : Fin K → FourierIndex d m) :
    profileMass pr pc E (fun u => 1+4*A u+2*C u) (fun u => horizontalWordKernel f (hj u)) ≤
      Real.sqrt (∏ u, sourceSquare K d m N (A u) (C u)) := by
  apply (profileMass_le_sqrt _ _ _ _ _ (fun u => word_kernel_nonneg (hj u) f)).trans (Real.sqrt_le_sqrt _)
  apply Finset.prod_le_prod₀ (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro u _
  have hru := Fintype.card_le_of_embedding (pr u)
  have hcu := Fintype.card_le_of_embedding (pc u)
  simp only [Fintype.card_fin] at hru hcu
  have hp : 0 < (m.descFactorial (A u):ℝ)*(d.descFactorial (C u):ℝ) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hru) (by exact_mod_cast Nat.descFactorial_pos.mpr hcu)
  have hJ := hN u
  have hJ' : ((j u*S:ℕ):ℝ) ≤ N := by exact_mod_cast (show j u*S≤ N by omega)
  have hJ'' : ((2*(j u*S)+1:ℕ):ℝ) ≤ N := by exact_mod_cast hJ
  have h := pinned_word_kernel hd hγ hcal (hj u) f hf hs hv (pr u) (pc u)
  have hl : (m.descFactorial (A u):ℝ)*(d.descFactorial (C u):ℝ) *
      (∑ F ∈ Finset.univ.filter (UsesPins (pr u) (pc u)), (horizontalWordKernel f (hj u) F)^2)
      ≤ (N:ℝ)^(A u+C u+2)*(2*d) := by
    rw [show A u+C u+2=A u+(C u+2) by omega,pow_add]
    rw [Nat.cast_mul] at hJ'
    apply (le_trans (by simpa only [Nat.cast_mul] using h) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hJ' _)
      (pow_le_pow_left₀ (by positivity) hJ'' _) (by positivity) (by positivity)) (by positivity)
  unfold sourceSquare
  apply (le_div_iff₀ hp).mpr
  rw [Fintype.card_fin,mul_assoc, mul_comm _ ((m.descFactorial (A u):ℝ)*(d.descFactorial (C u):ℝ)),mul_assoc]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ)≤(K:ℝ)^(1+4*A u+2*C u)))

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
