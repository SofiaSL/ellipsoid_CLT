import roadmap.critical_nonback_geometry_asymmetric_count
import graph.orbit_count
import graph.polynomial.horizontal.direct_replacement

/-!
# Critical nonback geometry

This module collects the following parts, each in its own section:

- `critical_nonback_geometry_fiber`: Fourier multiplicity for pairs on disjoint sample rows
- `critical_nonback_geometry_contacts`: Recovering shared circle labels from a separated pair's Hermite array
- `critical_nonback_geometry_energy`: Operator energy of the signed row-separated collision
- `critical_nonback_geometry_ownership`: Propagation of row ownership from the attached circles
- `critical_nonback_geometry_threshold`: A logarithmic threshold for paying an exponential fiber count
-/

/-! ## `critical_nonback_geometry_fiber` -/

section

/-! # Fourier multiplicity for pairs on disjoint sample rows

Given the union of the two Hermite arrays, a choice of left-owned rows
recovers both individual arrays. The shared matrix index and each tree's
labeled realizations account for the rest of the multiplicity. -/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative

private abbrev T (t : DerivationTree) := (Cactus.encode t).toShape
private abbrev D (t : DerivationTree) := Cactus.encode_index_le_two t

abbrev PairRecord (f : DerivationTree →₀ ℝ) (d m : ℕ) :=
  Σ t : f.support, Σ u : f.support, PairLabeling (Cactus.encode t.val) (Cactus.encode u.val) d m

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

private abbrev oneFiber (f : DerivationTree →₀ ℝ) (i j : Fin d) (F : FourierIndex d m) :=
  Σ t : f.support, ↥((T t.val).matchingLabelings (D t.val) i j F)

private theorem oneFiber_bound (hf : ∀ t ∈ f.support, Cactus.Proper t) {i j : Fin d} (F : FourierIndex d m)
    {S : ℕ} (hS : ∀ t ∈ f.support, t.cost ≤ S) : Fintype.card (oneFiber f i j F) ≤ 2^S := by
  classical
  by_cases h : Nonempty (oneFiber f i j F)
  · obtain ⟨t,L⟩ := h.some
    obtain ⟨hi,hj,hF⟩ := (Finset.mem_filter.mp L.property).2
    have hc (u : f.support) : ((T u.val).matchingLabelings (D u.val) i j F).card =
        Fintype.card (Iso (T t.val) (T u.val)) := by
      have h := (T t.val).matrixFourier_coeff_of_labeling (T u.val) (D _) (D _)
        (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
        (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _) L.val.1 L.val.2
      rw [hi,hj,hF,matrixFourier_coeff] at h
      exact_mod_cast h
    have hbound := Cactus.proper_family_iso_count t.val (fun u : f.support => u.val)
      Subtype.val_injective (fun u => hf _ u.property)
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,hc,Iso.card_comm (T t.val)]
    apply le_trans _ (hbound.trans (Nat.pow_le_pow_right (by decide : 0<2) (hS _ t.property)))
    apply Nat.le_mul_of_pos_right _ (by positivity)
  · have : IsEmpty (oneFiber f i j F) := not_nonempty_iff.mp h
    simp

abbrev PairRecord.source (z : PairRecord f d m) := z.2.2.leftCircle (T z.1.val).left
abbrev PairRecord.glue (z : PairRecord f d m) := z.2.2.leftCircle (T z.1.val).right
abbrev PairRecord.target (z : PairRecord f d m) := z.2.2.rightCircle (T z.2.1.val).right

def PairRecord.Separate (z : PairRecord f d m) : Prop := ∀ a b,z.2.2.leftSquare a ≠ z.2.2.rightSquare b

noncomputable abbrev owner (z : PairRecord f d m) := Finset.univ.image z.2.2.leftSquare
noncomputable abbrev leftF (z : PairRecord f d m) :=
  (T z.1.val).placedIndex (D _) z.2.2.leftSquare z.2.2.leftCircle
noncomputable abbrev rightF (z : PairRecord f d m) :=
  (T z.2.1.val).placedIndex (D _) z.2.2.rightSquare z.2.2.rightCircle

/-- The array read from the left tree on its rows and from the right tree on
all other rows. It represents the product exactly when rows are disjoint. -/
noncomputable def PairRecord.rowIndex (z : PairRecord f d m) : FourierIndex d m :=
  fun r c => if r ∈ owner z then leftF z r c else rightF z r c

private noncomputable abbrev rows (F : FourierIndex d m) := Finset.univ.filter (fun r => ∃ c,F r c ≠ 0)

private theorem owner_subset (z : PairRecord f d m) : owner z ⊆ rows z.rowIndex := by
  rintro r hr
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated z.1.val a
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  refine ⟨z.2.2.leftCircle c,?_⟩
  simp only [PairRecord.rowIndex,hr,ite_true,leftF,placedIndex_apply]
  exact fun h => hc (congrArg Fin.val h)

private theorem small_rows (z : PairRecord f d m) :
    (rows z.rowIndex).card ≤ z.1.val.cost+z.2.1.val.cost := by
  apply (Finset.card_le_card (show rows z.rowIndex ⊆ z.2.2.sampleLabels by
    intro r hr
    obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hr).2
    by_contra h
    have ha : r ∉ owner z := fun ha => h (Finset.mem_union_left _ ha)
    have hb : r ∉ Set.range z.2.2.rightSquare := by rintro ⟨a,rfl⟩; exact h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact hc (by rw [PairRecord.rowIndex,ite_eq_right ha]; exact (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hb _))).trans
  simpa only [FramedShape.toShape_squares,FramedShape.join,Cactus.encode_squares] using z.2.2.sampleLabels_card_le

private noncomputable abbrev restrictF (X : Finset (Fin m)) (F : FourierIndex d m) : FourierIndex d m :=
  fun r c => if r∈X then F r c else 0

private theorem read_left (z : PairRecord f d m) : restrictF (owner z) z.rowIndex = leftF z := by
  funext r c
  by_cases hr : r∈owner z
  · simp [restrictF,PairRecord.rowIndex,hr]
  · simp only [restrictF,hr,ite_false]
    apply Eq.symm ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ _ c)
    simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hr

private theorem read_right (z : PairRecord f d m) (hs : z.Separate) :
    restrictF (owner z)ᶜ z.rowIndex = rightF z := by
  funext r c
  by_cases hr : r∈owner z
  · have hn : r ∉ Set.range z.2.2.rightSquare := by
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      rintro ⟨b,hb⟩
      exact hs a b hb.symm
    simp only [restrictF,Finset.mem_compl,hr,not_true_eq_false,ite_false]
    exact ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn c).symm
  · simp [restrictF,PairRecord.rowIndex,hr]

theorem PairRecord.weight_eq_rowIndex (z : PairRecord f d m) (hs : z.Separate) (v : Fin m → Fin d → ℝ) :
    z.2.2.weight v = coordinateHermite z.rowIndex v := by
  change (T _).labelingWeight v _ _ * (T _).labelingWeight v _ _ = _
  rw [labelingWeight_eq_coordinateHermite _ (D _),labelingWeight_eq_coordinateHermite _ (D _)]
  change coordinateHermite (leftF z) v * coordinateHermite (rightF z) v = _
  rw [←read_left z,←read_right z hs]
  simp only [coordinateHermite,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  apply Finset.prod_congr rfl
  intro c _
  by_cases h : r∈owner z <;> simp [restrictF,h]

/-- A fiber of separated pair labels with a prescribed Fourier index and
ordered output indices. -/
def SeparatedFiber (f : DerivationTree →₀ ℝ) (i j : Fin d) (F : FourierIndex d m) :=
  {z : PairRecord f d m // z.Separate ∧ z.source=i ∧ z.target=j ∧ z.rowIndex=F}

noncomputable instance (i j : Fin d) (F : FourierIndex d m) : Fintype (SeparatedFiber f i j F) := by
  unfold SeparatedFiber
  infer_instance

/-- A row assignment determines the two individual Fourier arrays. The
glue coordinate and the single-tree orbit bounds pay for all labeled
realizations, including realizations coming from different proper trees. -/
theorem separatedFiber_card_le (hf : ∀ t ∈ f.support, Cactus.Proper t) {S : ℕ}
    (hS : ∀ t ∈ f.support, t.cost ≤ S) (i j : Fin d) (F : FourierIndex d m) :
    Fintype.card (SeparatedFiber f i j F) ≤ d*2^((4:ℕ)*S) := by
  classical
  by_cases hn : Nonempty (SeparatedFiber f i j F)
  · let z := hn.some
    have hsize : (rows F).card ≤ 2*S := by
      rw [←z.property.2.2.2]
      exact (small_rows z.val).trans (by have := hS _ z.val.1.property; have := hS _ z.val.2.1.property; omega)
    let X := ↥((rows F).powerset)
    let Y (s : X) (k : Fin d) :=
      oneFiber f i k (restrictF s.val F) × oneFiber f k j (restrictF s.valᶜ F)
    let e (w : SeparatedFiber f i j F) : Σ s : X, Σ k : Fin d,Y s k := by
      let s : X := ⟨owner w.val, Finset.mem_powerset.mpr ((owner_subset w.val).trans (le_of_eq (congrArg rows w.property.2.2.2)))⟩
      refine ⟨s,w.val.glue,⟨w.val.1,⟨(w.val.2.2.leftSquare,w.val.2.2.leftCircle),?_⟩⟩,
        ⟨w.val.2.1,⟨(w.val.2.2.rightSquare,w.val.2.2.rightCircle),?_⟩⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property.2.1,rfl,?_⟩
        change leftF w.val = restrictF (owner w.val) F
        exact (read_left w.val).symm.trans (congrArg (restrictF (owner w.val)) w.property.2.2.2)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.val.2.2.glue.symm,w.property.2.2.1,?_⟩
        change rightF w.val = restrictF (owner w.val)ᶜ F
        exact (read_right w.val w.property.1).symm.trans (congrArg (restrictF (owner w.val)ᶜ) w.property.2.2.2)
    let decode (v : Σ s : X, Σ k : Fin d,Y s k) :
        Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m :=
      ⟨v.2.2.1.1,v.2.2.2.1,v.2.2.1.2.val,v.2.2.2.2.val⟩
    have hinj : Function.Injective e := by
      rintro ⟨⟨t,u,L⟩,hL⟩ ⟨⟨v,w,R⟩,hR⟩ he
      have hh := congrArg decode he
      change (⟨t,u,(L.leftSquare,L.leftCircle),(L.rightSquare,L.rightCircle)⟩ :
        Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m) =
        ⟨v,w,(R.leftSquare,R.leftCircle),(R.rightSquare,R.rightCircle)⟩ at hh
      obtain rfl : t=v := (Sigma.mk.inj hh).1
      have hh' := eq_of_heq (Sigma.mk.inj hh).2
      obtain rfl : u=w := (Sigma.mk.inj hh').1
      have hh'' := eq_of_heq (Sigma.mk.inj hh').2
      have hl : L=R := PairLabeling.ext (congrArg (fun p => p.1.1) hh'')
        (congrArg (fun p => p.2.1) hh'') (congrArg (fun p => p.1.2) hh'') (congrArg (fun p => p.2.2) hh'')
      subst R
      rfl
    apply (Fintype.card_le_of_injective _ hinj).trans
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _s : X,∑ _k : Fin d,2^S*2^S := by
        apply Finset.sum_le_sum
        intro s _
        rw [Fintype.card_sigma]
        exact Finset.sum_le_sum fun k _ => (Fintype.card_prod ..).le.trans
          (Nat.mul_le_mul (oneFiber_bound hf _ hS) (oneFiber_bound hf _ hS))
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,X,Fintype.card_coe,Finset.card_powerset]
        have he : d*2^(4*S) = 2^(2*S)*(d*(2^S*2^S)) := by
          rw [show 4*S=2*S+(S+S) by omega,pow_add,pow_add (2:ℕ) S S]
          ring
        rw [he]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hsize)
  · have : IsEmpty (SeparatedFiber f i j F) := not_nonempty_iff.mp hn
    simp

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_contacts` -/

section

/-! # Recovering shared circle labels from a separated pair's Hermite array

Away from the three prescribed matrix coordinates, each original circle
has Hermite degree two. A degree of four in the combined array therefore
detects an additional physical circle identification without knowing the
two trees. Only the boundary coordinates need to be marked separately. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin FramedShape Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (T D leftF rightF owner)
open private colMap from roadmap.critical_nonback_geometry_asymmetric_count
open private coordinate_card_balance from graph.horizontal.full_backtrack

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

def colDegree (F : FourierIndex d m) (c : Fin d) := ∑ r,(F r c).val

private theorem single_column (t : DerivationTree) (s : Fin (T t).squares ↪ Fin m)
    (c : Fin (T t).circles ↪ Fin d) (x : Fin d) :
    colDegree ((T t).placedIndex (D t) s c) x =
      if x∈Set.range c then if x=c (T t).left ∨ x=c (T t).right then 1 else 2 else 0 := by
  by_cases h : x∈Set.range c
  · obtain ⟨j,rfl⟩ := h
    rw [ite_eq_left (Set.mem_range_self j)]
    have hreg := Cactus.encode_regularColumns t j.val
    have hj : j.val < (Cactus.encode t).interior+2 := j.isLt
    rw [ite_eq_left hj] at hreg
    have hlt : j.val<2 ↔ j=(T t).left ∨ j=(T t).right := by
      constructor
      · intro h
        rcases (show j.val=0 ∨ j.val=1 by omega) with hl|hr
        · exact Or.inl (Fin.ext hl)
        · exact Or.inr (Fin.ext hr)
      · rintro (rfl|rfl)
        · exact (by decide : 0<2)
        · exact (by decide : 1<2)
    have htest : (c j=c (T t).left ∨ c j=c (T t).right) ↔ j.val<2 := by
      simpa only [EmbeddingLike.apply_eq_iff_eq] using hlt.symm
    have hh : (if c j=c (T t).left ∨ c j=c (T t).right then 1 else 2:ℕ) =
        if j.val<2 then 1 else 2 := by
      by_cases hy : j.val<2
      · rw [ite_eq_left (htest.mpr hy),ite_eq_left hy]
      · rw [ite_eq_right (fun h => hy (htest.mp h)),ite_eq_right hy]
    rw [hh,←hreg]
    symm
    apply Fintype.sum_of_injective s s.injective
    · intro r hr
      rw [(T t).placedIndex_eq_zero_of_not_mem_squareRange _ s c hr]
      rfl
    · intro a
      have ha : a.val < (Cactus.encode t).squares := a.isLt
      change (Cactus.encode t).value a.val j.val = _
      rw [FramedShape.value,ite_eq_left ⟨ha,hj⟩]
      exact (congrArg Fin.val ((T t).placedIndex_apply (D t) s c a j)).symm
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => by rw [(T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h]; rfl

theorem PairRecord.colDegree_eq (z : PairRecord f d m) (hs : z.Separate) (x : Fin d) :
    colDegree z.rowIndex x =
      (if x∈Set.range z.2.2.leftCircle then if x=z.source ∨ x=z.glue then 1 else 2 else 0)+
      (if x∈Set.range z.2.2.rightCircle then if x=z.glue ∨ x=z.target then 1 else 2 else 0) := by
  have hadd : colDegree z.rowIndex x = colDegree (leftF z) x + colDegree (rightF z) x := by
    unfold colDegree
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r∈owner z
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hr
      have hno : r∉Set.range z.2.2.rightSquare := by
        rintro ⟨b,hb⟩
        exact hs a b (ha.trans hb.symm)
      simp [PairRecord.rowIndex,hr,rightF,(T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hno]
    · have hno : r∉Set.range z.2.2.leftSquare := by simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hr
      simp [PairRecord.rowIndex,hr,leftF,(T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hno]
  rw [hadd,single_column,single_column]
  simp only [PairRecord.glue,PairRecord.source,PairRecord.target,z.2.2.glue]

/-- Mark all three matrix coordinates and all physical columns of degree at
least three. This finite set is read from the Fourier index and its boundaries. -/
noncomputable def contactColumns (F : FourierIndex d m) (i k j : Fin d) : Finset (Fin d) :=
  {i,k,j} ∪ Finset.univ.filter (fun x => 3≤ colDegree F x)

noncomputable def sharedCols (z : PairRecord f d m) :=
  (Finset.univ.image z.2.2.leftCircle) ∩ (Finset.univ.image z.2.2.rightCircle)

theorem mem_shared (z : PairRecord f d m) (x : Fin d) :
    x ∈ sharedCols z ↔ x∈Set.range z.2.2.leftCircle ∧ x∈Set.range z.2.2.rightCircle := by
  simp only [sharedCols,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_inter,Set.mem_range]

theorem contacts_eq (z : PairRecord f d m) (hs : z.Separate) :
    contactColumns z.rowIndex z.source z.glue z.target = {z.source,z.target} ∪ sharedCols z := by
  ext x
  have h := z.colDegree_eq hs x
  have hL : z.glue∈Set.range z.2.2.leftCircle := Set.mem_range_self _
  have hR : z.glue∈Set.range z.2.2.rightCircle := ⟨_,z.2.2.glue.symm⟩
  simp only [contactColumns,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter,
    Finset.mem_univ,true_and,mem_shared]
  by_cases hi : x=z.source <;> by_cases hj : x=z.target <;> simp only [hi,hj,true_or,or_true,false_or,or_false]
  by_cases hk : x=z.glue
  · subst x; simp only [true_or,hL,hR,and_self]
  · simp only [hi,hk,hj,false_or,ite_false] at h ⊢
    by_cases hl : x∈Set.range z.2.2.leftCircle <;> by_cases hr : x∈Set.range z.2.2.rightCircle <;>
      simp only [h,hl,hr,ite_true,ite_false,true_and,and_false,false_and] <;> decide

private theorem shared_card (z : PairRecord f d m) : (sharedCols z).card = circleRepeats z.2.2+1 := by
  have he : Finset.univ.image (colMap z.2.2) = z.2.2.coordinateLabels := by
    ext x
    simp only [PairLabeling.coordinateLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      rcases join_circle_cover _ _ j with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact Or.inl ⟨a,(joinCircleMap_left ..).symm⟩
      · exact Or.inr ⟨a,(joinCircleMap_right _ _ _ _ z.2.2.glue a).symm⟩
    · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
      · exact ⟨_,joinCircleMap_left _ _ _ _ a⟩
      · exact ⟨_,joinCircleMap_right _ _ _ _ z.2.2.glue a⟩
  have hh := coordinate_card_balance z.2.2
  have hgl : z.glue∈sharedCols z := (mem_shared z _).mpr ⟨Set.mem_range_self _,⟨_,z.2.2.glue.symm⟩⟩
  have hpos := Finset.card_pos.mpr (show (sharedCols z).Nonempty from ⟨_,hgl⟩)
  change _+(sharedCols z).card= (Cactus.encode z.1.val).interior+2+((Cactus.encode z.2.1.val).interior+2) at hh
  unfold circleRepeats RepeatCount.mapHits
  rw [he]
  change _= (Cactus.encode z.1.val).interior+(Cactus.encode z.2.1.val).interior+1+2-_+1
  omega

/-- Rows incident to at least one of the marked physical columns. -/
noncomputable def contactRows (F : FourierIndex d m) (i k j : Fin d) :=
  (contactColumns F i k j).biUnion (fun x => Finset.univ.filter (fun r => F r x ≠ 0))

theorem contactRows_card (z : PairRecord f d m) (hs : z.Separate) :
    (contactRows z.rowIndex z.source z.glue z.target).card ≤ 4*(circleRepeats z.2.2+3) := by
  let K := contactColumns z.rowIndex z.source z.glue z.target
  have hcard : K.card ≤ circleRepeats z.2.2+3 := by
    dsimp only [K]
    rw [contacts_eq z hs]
    have htwo : ({z.source,z.target}:Finset (Fin d)).card ≤ 2 := Finset.card_insert_le .. |>.trans (by simp)
    have hu := Finset.card_union_le (s:={z.source,z.target}) (t:=sharedCols z)
    rw [shared_card] at hu
    omega
  apply Finset.card_biUnion_le.trans
  have hentry (x : Fin d) : (Finset.univ.filter (fun r => z.rowIndex r x ≠ 0)).card ≤ 4 := by
    rw [Finset.card_filter]
    apply le_trans _ (show colDegree z.rowIndex x ≤ 4 by rw [z.colDegree_eq hs]; split_ifs <;> decide)
    exact Finset.sum_le_sum fun r _ => by
      split_ifs with h
      · exact Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
      · exact Nat.zero_le _
  apply (Finset.sum_le_sum (s:=K) (fun x _ => hentry x)).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 4]
  exact Nat.mul_le_mul_left 4 hcard

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_energy` -/

section

/-! # Operator energy of the signed row-separated collision

Collect equal Hermite arrays with their signs. The number of possible
records in each fiber controls the square of its coefficient. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private integral_weighted_coordinateHermite_mul from graph.exact_covariance

private theorem bound_fourier_sum {I : Type*} [Fintype I] {d m B : ℕ}
    (E : Finset I) (F : I → FourierIndex d m) (a : I → ℝ)
    (hcard : ∀ Z, (E.filter (fun w => F w = Z)).card ≤ B) :
    (∫ v, (∑ w ∈ E,a w*coordinateHermite (F w) v)^2 ∂gaussianSample d m) ≤
      (B:ℝ)*∑ w ∈ E,(a w)^2*fourierWeight (F w) := by
  let c (Z : FourierIndex d m) := ∑ w ∈ E.filter (fun w => F w=Z),a w
  have he (v) : (∑ w ∈ E,a w*coordinateHermite (F w) v) = ∑ Z,c Z*coordinateHermite Z v := by
    rw [←Finset.sum_fiberwise E F]
    apply Finset.sum_congr rfl
    intro Z _
    dsimp only [c]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  have hnorm : (∫ v, (∑ Z,c Z*coordinateHermite Z v)^2 ∂gaussianSample d m) =
      ∑ Z,(c Z)^2*fourierWeight Z := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro Z _
      rw [integral_finsetSum]
      · simp [integral_weighted_coordinateHermite_mul]
      · intro Y _
        exact (((coordinateHermite_isPolyFn Y).smul _).mul ((coordinateHermite_isPolyFn Z).smul _)).integrable
    · intro Z _
      apply integrable_finsetSum
      intro Y _
      exact (((coordinateHermite_isPolyFn Y).smul _).mul ((coordinateHermite_isPolyFn Z).smul _)).integrable
  simp_rw [he]
  rw [hnorm,←Finset.sum_fiberwise E F,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Z _
  have hz := fourierWeight_nonneg Z
  have hb : (c Z)^2 ≤ (B:ℝ)*(∑ w ∈ E.filter (fun w => F w=Z),(a w)^2) :=
    (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard Z) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply (mul_le_mul_of_nonneg_right hb hz).trans_eq
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]

/-- Actual signed contribution of a deterministic subset of original terminal
labels. The weight and both external coordinates come from the original pair. -/
noncomputable def pairSector {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
    a z.1 z.2.1 * z.2.2.weight v else 0

private theorem pairSector_poly {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (i j : Fin d) :
    IsPolyFn (fun v => pairSector f a P v i j) := by
  unfold pairSector
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · exact (((Cactus.encode _).toShape.labelingWeight_isPolyFn _ _).mul
      ((Cactus.encode _).toShape.labelingWeight_isPolyFn _ _)).smul _
  · exact IsPolyFn.const _

private theorem sector_entry_energy {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (Z : PairRecord f d m → FourierIndex d m)
    (B : ℕ) (hrep : ∀ z,P z → ∀ v,z.2.2.weight v=coordinateHermite (Z z) v)
    (hcard : ∀ i j F, (Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F)).card ≤ B) (i j : Fin d) :
    (∫ v, pairSector f a P v i j ^2 ∂gaussianSample d m) ≤
      (B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
        (a z.1 z.2.1)^2*(∫ v, z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j)
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  have hE z : z ∈ E ↔ P z ∧ z.source=i ∧ z.target=j := by simp [E]
  have hc (F : FourierIndex d m) : (E.filter (fun z => Z z=F)).card ≤ B := by
    simpa only [E,Finset.filter_filter] using hcard i j F
  have he (v) : pairSector f a P v i j = ∑ z ∈ E,A z*coordinateHermite (Z z) v := by
    unfold pairSector
    rw [←Finset.sum_filter]
    exact Finset.sum_congr rfl fun z hz => by rw [hrep z ((hE _).mp hz).1]
  simp_rw [he]
  have h := bound_fourier_sum E Z A hc
  apply h.trans_eq
  rw [← Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  simp_rw [hrep z ((hE _).mp hz).1,integral_coordinateHermite_sq]
  rfl

/-- The Frobenius squared norm of the complete signed sector, including
cross terms between different words and different labelings. -/
theorem pairSector_frobenius_le_arrays {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (Z : PairRecord f d m → FourierIndex d m)
    (B : ℕ) (hrep : ∀ z,P z → ∀ v,z.2.2.weight v=coordinateHermite (Z z) v)
    (hcard : ∀ i j F, (Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F)).card ≤ B) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (B:ℝ)*(∑ t,∑ u,(a t u)^2 *
        ∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let A := pairSector f a P
  let W := fun z : PairRecord f d m => (a z.1 z.2.1)^2*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hE : (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((pairSector_poly f a P i j).pow 2).integrable))
    · intro i _
      exact integrable_finsetSum _ (fun j _ => ((pairSector_poly f a P i j).pow 2).integrable)
  apply hE.le.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => sector_entry_energy f a P Z B hrep hcard i j))).trans_eq ?_)
  change (∑ i,∑ j,(B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then W z else 0) = _
  simp_rw [←Finset.mul_sum]
  congr 1
  let K := fun (i j : Fin d) (z : PairRecord f d m) => if P z ∧ z.source=i ∧ z.target=j then W z else 0
  change (∑ i, ∑ j, ∑ z,K i j z)=_
  have hswap : (∑ i, ∑ j,∑ z,K i j z) = ∑ z,∑ i,∑ j,K i j z := by
    calc _ = ∑ i, ∑ z,∑ j,K i j z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [hswap]
  have h (z : PairRecord f d m) :
      (∑ i,∑ j,K i j z) = if P z then W z else 0 := by
    dsimp only [K]
    by_cases hp : P z
    · simp only [hp,true_and,ite_and]
      simp
    · simp [hp]
  simp_rw [h]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp only [W]
  split_ifs <;> simp

/-- Row-separated records have a dimension and cost dependent fiber bound. -/
theorem pairSector_frobenius_le {d m S : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hS : ∀ t ∈ f.support, t.cost ≤ S)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (hs : ∀ z, P z → z.Separate) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (d:ℝ)*2^(4*S)*(∑ t,∑ u,(a t u)^2 *
        ∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) := by
  have hc (i j : Fin d) (F : FourierIndex d m) :
      (Finset.univ.filter (fun z : PairRecord f d m =>
        (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F)).card ≤ d*2^(4*S) := by
    let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F)
    let g (z : ↥E) : SeparatedFiber f i j F :=
      ⟨z.val,hs _ (Finset.mem_filter.mp z.property).2.1.1,(Finset.mem_filter.mp z.property).2.1.2.1,
        (Finset.mem_filter.mp z.property).2.1.2.2,(Finset.mem_filter.mp z.property).2.2⟩
    have h := Fintype.card_le_of_injective g (fun _ _ h => Subtype.ext
      (congrArg (fun x : SeparatedFiber f i j F => x.val) h))
    simpa only [E,Fintype.card_coe] using h.trans (separatedFiber_card_le hf hS i j F)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using pairSector_frobenius_le_arrays f a P
    PairRecord.rowIndex _ (fun z hp v => z.weight_eq_rowIndex (hs z hp) v) hc

/-- Operator tail of a signed deterministic label sector from its total
Gaussian Frobenius energy. -/
theorem pairSector_tail_of_energy {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) {E r : ℝ} (hr : 0< r)
    (hE : (∫ v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤ E) :
    gaussianSample d m {v | r < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (E/r^2) := by
  let A := pairSector f a P
  have hμ : Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((pairSector_poly f a P i j).pow 2).integrable)
  have h := (hμ.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r < ‖A v‖}) (fun v hv => by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    simpa only [one_mul] using (pow_le_pow_left₀ hr.le hv.le 2).trans (HorizontalJoin.ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg r)))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_ownership` -/

section

/-! # Propagation of row ownership from the attached circles

Away from marked circles, two incident rows come from the same tree. A
path in the original first cactus propagates a row ownership choice from
each marked circle's neighborhood throughout the connected cactus. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (T D leftF rightF owner)
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols mem_shared)

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem left_edge (z : PairRecord f d m) (a : Fin (T z.1.val).squares)
    (b : Fin (T z.1.val).circles) (h : (T z.1.val).index a b ≠ 0) :
    z.rowIndex (z.2.2.leftSquare a) (z.2.2.leftCircle b) ≠ 0 := by
  have ha : z.2.2.leftSquare a ∈ owner z := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [PairRecord.rowIndex,ha,ite_true,leftF,placedIndex_apply]
  exact fun hh => h (congrArg Fin.val hh)

private theorem same_owner (z : PairRecord f d m) (hs : z.Separate)
    {r s : Fin m} {c : Fin d} (hc : c∉contactColumns z.rowIndex z.source z.glue z.target)
    (hr : r∈owner z) (hrc : z.rowIndex r c ≠ 0) (hsc : z.rowIndex s c ≠ 0) : s∈owner z := by
  have hl : c∈Set.range z.2.2.leftCircle := by
    by_contra hl
    exact hrc (by rw [PairRecord.rowIndex,ite_eq_left hr]; exact (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hl)
  have hR : c∉Set.range z.2.2.rightCircle := fun h => hc ((contacts_eq z hs).symm ▸
    Finset.mem_union_right _ ((mem_shared z c).mpr ⟨hl,h⟩))
  by_contra hn
  exact hsc (by rw [PairRecord.rowIndex,ite_eq_right hn]; exact (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hR)

private theorem propagate (z y : PairRecord f d m) (hy : y.Separate)
    (hF : z.rowIndex=y.rowIndex) (hi : z.source=y.source)
    (seed : ∀ r, r∈contactRows y.rowIndex y.source y.glue y.target → r∈owner z → r∈owner y) :
    owner z ⊆ owner y := by
  let K := contactColumns y.rowIndex y.source y.glue y.target
  have hpath {v : (T z.1.val).Vertex}
      (h : Relation.ReflTransGen (T z.1.val).Adjacent (.inr (T z.1.val).left) v) :
      match v with
      | .inl a => z.2.2.leftSquare a ∈ owner y
      | .inr c => z.2.2.leftCircle c ∈ K ∨ ∀ r,y.rowIndex r (z.2.2.leftCircle c) ≠ 0 → r∈owner y := by
    induction h with
    | refl =>
      apply Or.inl
      change z.source ∈ K
      rw [hi]
      exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
    | @tail v w hp hstep ih =>
      cases v with
      | inl a =>
        cases w with
        | inl b => exact False.elim hstep
        | inr c =>
          by_cases hc : z.2.2.leftCircle c ∈ K
          · exact Or.inl hc
          · exact Or.inr fun r hr => same_owner y hy hc ih
              (hF ▸ left_edge z a c hstep) hr
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep
        | inl a =>
          have hE : y.rowIndex (z.2.2.leftSquare a) (z.2.2.leftCircle c) ≠ 0 := hF ▸ left_edge z a c hstep
          rcases ih with hmark|hseen
          · exact seed _ (Finset.mem_biUnion.mpr ⟨_,hmark,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩⟩)
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact hseen _ hE
  intro r hr
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
  exact hpath (CactusSeparatorProof.encode_connected z.1.val (.inl a))

/-- Given a Fourier fiber and its glue, agreement on the owners of the
marked neighbors forces agreement on every physical row, regardless of
the total number of rows. -/
theorem ownership_from_contacts (z y : PairRecord f d m) (hz : z.Separate) (hy : y.Separate)
    (hF : z.rowIndex=y.rowIndex) (hi : z.source=y.source) (hk : z.glue=y.glue) (hj : z.target=y.target)
    (hseed : owner z ∩ contactRows z.rowIndex z.source z.glue z.target =
      owner y ∩ contactRows y.rowIndex y.source y.glue y.target) : owner z=owner y := by
  have he : contactRows z.rowIndex z.source z.glue z.target =
      contactRows y.rowIndex y.source y.glue y.target := by rw [hF,hi,hk,hj]
  apply Finset.Subset.antisymm
  · apply propagate z y hy hF hi
    intro r hr hL
    exact (Finset.mem_inter.mp (hseed ▸ Finset.mem_inter.mpr ⟨hL,he.symm ▸ hr⟩)).1
  · apply propagate y z hz hF.symm hi.symm
    intro r hr hR
    exact (Finset.mem_inter.mp (hseed.symm ▸ Finset.mem_inter.mpr ⟨hR,he ▸ hr⟩)).1

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_threshold` -/

section

/-! # A logarithmic threshold for paying an exponential fiber count

If each extra circle identification contributes at most the inverse square
root of the dimension, a fiber with at most `2^n` possibilities costs only
order `n / log d` identifications. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative

/-- Number of additional occupied-label coincidences used to pay for `n`
binary choices and leave an inverse-polynomial exceptional budget. -/
noncomputable def repeatThreshold (d n : ℕ) : ℕ :=
  ⌈2*(n:ℝ)*Real.log 2/Real.log d⌉₊+36

/-- Uniform through the largest retained trees on either schedule. -/
theorem witness_pair_columns {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, (4*((witness hε hu).size d : ℝ)+1)^2 ≤ (d:ℝ)^(1/2:ℝ) := by
  let A := witnessCutoff+1
  have hA : 0≤ A := by dsimp [A]; linarith only [witnessCutoff_pos]
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (8*A+1),eventually_ge_atTop (1:ℕ)] with d hh hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hsize := (witness_size_le hε hu d).trans (mul_le_mul_of_nonneg_left
    ((degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (show exponent ε≤1/6 by unfold exponent; linarith)) (by norm_num))) hA)
  have h1 : (1:ℝ)≤(d:ℝ)^(1/6:ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have h2 : (8*A+1)*(d:ℝ)^(1/6:ℝ) ≤ (d:ℝ)^(1/4:ℝ) := by
    rw [show (1/4:ℝ)=1/12+1/6 by norm_num,Real.rpow_add hd0]
    exact mul_le_mul_of_nonneg_right (show 8*A+1 ≤ (d:ℝ)^(1/12:ℝ) from hh)
      (Real.rpow_nonneg hd0.le _)
  have h3 : 4*((witness hε hu).size d:ℝ)+1 ≤ (d:ℝ)^(1/4:ℝ) := by
    nlinarith only [hsize,h1,h2]
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by rw [←Real.rpow_mul_natCast hd0.le]; norm_num)

/-- At the explicit threshold the column price absorbs the full fiber
multiplicity and leaves Frobenius squared energy at most `d^(-15)`. -/
theorem pay_repeats {d n : ℕ} (hd : 9≤ d) {K : ℝ} (h0 : 0≤ K) (hK : K ≤ (d:ℝ)^(1/2:ℝ)) :
    (d:ℝ)*2^n*((d:ℝ)*(Real.exp 1)^2*(K/d)^repeatThreshold d n) ≤ 1/(d:ℝ)^15 := by
  have hd9 : (9:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := by linarith
  have hl := Real.log_pos (show (1:ℝ)< d by linarith)
  let J := ⌈2*(n:ℝ)*Real.log 2/Real.log d⌉₊
  let x := (d:ℝ)^(1/2:ℝ)
  have hx : 0< x := Real.rpow_pos_of_pos hd0 _
  have hx2 : x^2=(d:ℝ) := by dsimp only [x]; rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hJ : 2*(n:ℝ)*Real.log 2 ≤ (J:ℝ)*Real.log d := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have he : (2:ℝ)^n ≤ x^J := by
    dsimp only [x]
    rw [←Real.rpow_natCast (2:ℝ),←Real.rpow_mul_natCast hd0.le,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hd0]
    exact Real.exp_le_exp.mpr (by nlinarith only [hJ])
  have hk : K/(d:ℝ) ≤ 1/x := (div_le_div_iff₀ hd0 hx).mpr (by
    have := mul_le_mul_of_nonneg_right hK hx.le
    change K*x ≤ x*x at this
    nlinarith only [this,hx2])
  have htilt := pow_le_pow_left₀ (div_nonneg h0 hd0.le) hk (repeatThreshold d n)
  have he2 : (Real.exp 1)^2 ≤ (d:ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans (by linarith only [hd9])
  apply (mul_le_mul (mul_le_mul_of_nonneg_left he hd0.le)
    (mul_le_mul_of_nonneg_left htilt (by positivity)) (by positivity) (by positivity)).trans
  change (d:ℝ)*x^J*((d:ℝ)*(Real.exp 1)^2*(1/x)^(J+36)) ≤ _
  rw [pow_add,one_div_pow,one_div_pow]
  have hs : x^36=(d:ℝ)^18 := by rw [←hx2,←pow_mul]
  rw [hs]
  calc _ = ((Real.exp 1)^2/(d:ℝ)^16) := by field_simp
       _ ≤ _ := (div_le_div_of_nonneg_right he2 (by positivity)).trans_eq (by field_simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
