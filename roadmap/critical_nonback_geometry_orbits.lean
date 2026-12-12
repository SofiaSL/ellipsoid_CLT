import roadmap.critical_nonback_geometry_asymmetric_count
import roadmap.critical_nonback_geometry
import roadmap.critical_remainder_word_mass
import roadmap.critical_nonback_cell_lift
import roadmap.critical_nonback

/-!
# Critical nonback geometry orbits

This module collects the following parts, each in its own section:

- `critical_nonback_geometry_asymmetric`: Asymmetric row and circle prices for exact contacts
- `critical_nonback_geometry_grade`: Circle-repeat counts are orthogonal Gaussian grades
- `critical_nonback_glue_cells`: The only possible shared Hermite cell when the glue is the only shared column
- `critical_nonback_pinned_fiber`: Fourier multiplicity for pairs with disjoint occupied Hermite cells
- `critical_nonback_pinned_glue`: The glue column belongs to a bounded physical neighborhood
- `critical_nonback_geometry_orbits`: Orbit-weighted fibers at a fixed number of circle coincidences
-/

/-! ## `critical_nonback_geometry_asymmetric` -/

section

/-! # Asymmetric row and circle prices for exact contacts

A coincidence requires one choice in each tree. The prescribed common
circle needs no choice. This gives a product of the individual tree sizes
for every contact and keeps both costs visible in the squared Hermite mass. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape FramedShape HorizontalJoin Quantitative
open private rowRepeats_eq integral_pair_weight_sq_le from roadmap.critical_nonback_geometry_asymmetric_count
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols mem_shared)

private abbrev RightCols (u : DerivationTree) :=
  {x : Fin (Cactus.encode u).toShape.circles // x≠(Cactus.encode u).toShape.left}

private theorem rightCols_card (u : DerivationTree) : Fintype.card (RightCols u)=2*u.cost := by
  rw [Fintype.card_subtype_compl]
  have h : Fintype.card {x : Fin (Cactus.encode u).toShape.circles // x=(Cactus.encode u).toShape.left}=1 :=
    Fintype.card_unique
  rw [Fintype.card_fin,h,Cactus.encode_circles]
  omega

private theorem circleHits {d m : ℕ} {t u : DerivationTree} (L : CactusPair t u d m) :
    (ContactCode.hits L.leftCircle (fun b : RightCols u => L.rightCircle b.val)).card=circleRepeats L := by
  let f := Finsupp.single t (1:ℝ)+Finsupp.single u 1
  have ht : t∈f.support := by simp only [f,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_apply]; split_ifs <;> norm_num
  have hu : u∈f.support := by simp only [f,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_apply]; split_ifs <;> norm_num
  let z : PairRecord f d m := ⟨⟨t,ht⟩,⟨u,hu⟩,L⟩
  let W := ContactCode.hits L.leftCircle (fun b : RightCols u => L.rightCircle b.val)
  have hinj : Function.Injective (fun b : RightCols u => L.rightCircle b.val) := L.rightCircle.injective.comp Subtype.val_injective
  have he : W.image (fun b : RightCols u => L.rightCircle b.val)=(sharedCols z).erase z.glue := by
    ext c
    rw [Finset.mem_image,Finset.mem_erase,mem_shared]
    constructor
    · rintro ⟨b,hb,rfl⟩
      refine ⟨fun hh => b.property (L.rightCircle.injective (hh.trans L.glue)),(ContactCode.mem_hits (l:=L.leftCircle) (r:=fun x : RightCols u => L.rightCircle x.val)).mp hb,_,rfl⟩
    · rintro ⟨hne,hl,b,rfl⟩
      have hb : b≠(Cactus.encode u).toShape.left := fun h => hne (h ▸ L.glue.symm)
      exact ⟨⟨b,hb⟩,ContactCode.mem_hits.mpr hl,rfl⟩
  have hg : z.glue∈sharedCols z := (mem_shared z _).mpr ⟨Set.mem_range_self _,⟨_,L.glue.symm⟩⟩
  have h := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem hg,shared_card] at h
  exact h.trans (by simp [z])

private theorem rowHits {d m : ℕ} {t u : DerivationTree} (L : CactusPair t u d m) :
    (ContactCode.hits L.leftSquare L.rightSquare).card=rowRepeats L := by
  rw [rowRepeats_eq]
  congr 1
  ext a
  rw [ContactCode.mem_hits,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]

private abbrev RowCode (t u : DerivationTree) (m h : ℕ) :=
  ContactCode.Code (Fin (Cactus.encode t).squares) (Fin (Cactus.encode u).squares) (Fin m) h

private abbrev ColCode (t u : DerivationTree) (d k : ℕ) :=
  ContactCode.Code (Fin (Cactus.encode t).toShape.circles) (RightCols u) (Fin d) k

private theorem label_card_le_codes {d m h k : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (hP : ∀ L,P L → rowRepeats L=h ∧ circleRepeats L=k) :
    Fintype.card {L : CactusPair t u d m // P L} ≤ Nat.card (RowCode t u m h)*Nat.card (ColCode t u d k) := by
  let A := Cactus.encode t
  let B := Cactus.encode u
  let R := RowCode t u m h
  let C := ColCode t u d k
  let code (z : {L : CactusPair t u d m // P L}) : R × C :=
    (ContactCode.encode z.val.leftSquare z.val.rightSquare ((rowHits z.val).trans (hP _ z.property).1),
     ContactCode.encode z.val.leftCircle (fun x : RightCols u => z.val.rightCircle x.val)
       ((circleHits z.val).trans (hP _ z.property).2))
  have inj : Function.Injective code := by
    intro z y he
    have leftS := congrArg (fun l : R × C => l.1.1) he
    have leftC := congrArg (fun l : R × C => l.2.1) he
    apply Subtype.ext
    apply PairLabeling.ext <;> apply Function.Embedding.ext <;> intro x
    · exact congrFun leftS x
    · exact (ContactCode.recover_encode z.val.leftSquare z.val.rightSquare ((rowHits z.val).trans (hP _ z.property).1) x).symm.trans
        ((congrArg (fun l : R × C => ContactCode.recoverRight l.1 x) he).trans
          (ContactCode.recover_encode y.val.leftSquare y.val.rightSquare ((rowHits y.val).trans (hP _ y.property).1) x))
    · exact congrFun leftC x
    · by_cases hb : x=B.toShape.left
      · subst x
        exact z.val.glue.symm.trans ((congrFun leftC A.toShape.right).trans y.val.glue)
      · let b : RightCols u := ⟨x,hb⟩
        exact (ContactCode.recover_encode z.val.leftCircle (fun w : RightCols u => z.val.rightCircle w.val) ((circleHits z.val).trans (hP _ z.property).2) b).symm.trans
          ((congrArg (fun l : R × C => ContactCode.recoverRight l.2 b) he).trans
            (ContactCode.recover_encode y.val.leftCircle (fun w : RightCols u => y.val.rightCircle w.val) ((circleHits y.val).trans (hP _ y.property).2) b))
  have hz := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod] at hz
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact hz

private theorem combine_prices {a b d m h k n R C : ℕ} (ha : 0< a) (hn : n≤ R*C)
    (hr : R*m^h ≤ m^(a+b)*(a*b)^h) (hc : C*d^k ≤ d^(2*a+1+2*b)*((2*a+1)*(2*b))^k) :
    n*m^h*d^k ≤ (m^(a+b)*d^(2*a+2*b+1))*((a*b)^h*(9*a*b)^k) := by
  have hbound : (2*a+1)*(2*b)≤9*a*b := by nlinarith only [Nat.mul_le_mul_right b ha]
  apply (Nat.mul_le_mul_right (d^k) (Nat.mul_le_mul_right (m^h) hn)).trans
  calc _ = (R*m^h)*(C*d^k) := by ring
       _ ≤ (m^(a+b)*(a*b)^h)*(d^(2*a+1+2*b)*((2*a+1)*(2*b))^k) := Nat.mul_le_mul hr hc
       _ ≤ (m^(a+b)*(a*b)^h)*(d^(2*a+1+2*b)*(9*a*b)^k) := by gcongr
       _ = _ := by rw [show 2*a+1+2*b=2*a+2*b+1 by omega]; ring

private theorem label_card {d m h k : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (hP : ∀ L,P L → rowRepeats L=h ∧ circleRepeats L=k) :
    Fintype.card {L : CactusPair t u d m // P L} * m^h*d^k ≤
      (m^(t.cost+u.cost)*d^(2*t.cost+2*u.cost+1))*((t.cost*u.cost)^h*(9*t.cost*u.cost)^k) := by
  have hr (v : DerivationTree) : Fintype.card (Fin (Cactus.encode v).squares)=v.cost := by
    rw [Fintype.card_fin,Cactus.encode_squares]
  have hc : Fintype.card (Fin (Cactus.encode t).toShape.circles)=2*t.cost+1 := by
    rw [Fintype.card_fin,Cactus.encode_circles]
  apply combine_prices (a:=t.cost) (b:=u.cost) (R:=Nat.card (RowCode t u m h))
    (C:=Nat.card (ColCode t u d k)) t.cost_pos (label_card_le_codes t u P hP)
  · exact ContactCode.card_mul_slots (Fin (Cactus.encode t).squares) (Fin (Cactus.encode u).squares) (Fin m) (hr t) (hr u) (Fintype.card_fin m) h
  · exact ContactCode.card_mul_slots (Fin (Cactus.encode t).toShape.circles) (RightCols u) (Fin d) hc (rightCols_card u) (Fintype.card_fin d) k

/-- The exact-contact self-energy uses one tree cost from each side per
identification. This separates the two retained second cost moments. -/
theorem asymmetric_pair_energy {d m h k : ℕ} (hd : 0< d) (hm : 0 < m) (t u : DerivationTree)
    (P : CactusPair t u d m → Prop) (hP : ∀ L,P L → rowRepeats L=h ∧ circleRepeats L=k) :
    let Z := fun w : DerivationTree => (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
    (∑ L,if P L then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤
      (d:ℝ)*(Z t*Z u)*(625*(t.cost:ℝ)*u.cost/m)^h*(9*(t.cost:ℝ)*u.cost/d)^k := by
  intro Z
  let W := (Cactus.encode t).toShape.hermiteNorm d*(Cactus.encode u).toShape.hermiteNorm d
  let N := Fintype.card {L : CactusPair t u d m // P L}
  have hW : 0≤ W := by dsimp [W,hermiteNorm]; positivity
  have hN : (N:ℝ)*(m:ℝ)^h*(d:ℝ)^k ≤
      ((m:ℝ)^(t.cost+u.cost)*(d:ℝ)^(2*t.cost+2*u.cost+1))*(((t.cost:ℝ)*u.cost)^h*(9*t.cost*(u.cost:ℝ))^k) := by
    exact_mod_cast label_card t u P hP
  have hZ : W*((m:ℝ)^(t.cost+u.cost)*(d:ℝ)^(2*t.cost+2*u.cost+1))=(d:ℝ)*(Z t*Z u) := by
    dsimp only [W,Z,backtrackPowerFactor]
    simp only [Cactus.encode_circles,Nat.add_sub_cancel,FramedShape.toShape_squares,Cactus.encode_squares,pow_add,pow_one]
    ring
  have hsum : (∑ L,if P L then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤ (N:ℝ)*(W*625^h) := by
    rw [←Finset.sum_filter]
    calc _ ≤ ∑ _L ∈ Finset.univ.filter P,W*625^h := Finset.sum_le_sum (fun L hL =>
                (integral_pair_weight_sq_le t u L).trans_eq (by rw [(hP _ (Finset.mem_filter.mp hL).2).1]))
         _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; simp only [N,Fintype.card_subtype]
  apply hsum.trans
  rw [←hZ,div_pow,div_pow]
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [mul_div_assoc',mul_div_assoc']
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hn := mul_le_mul_of_nonneg_left hN (mul_nonneg hW (by positivity : (0:ℝ)≤625^h))
  convert hn using 1 <;> (try simp only [mul_pow]) <;> ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_grade` -/

section

/-! # Circle-repeat counts are orthogonal Gaussian grades

For pairs with disjoint occupied Hermite cells, the physical Hermite array
reads off the number of extra circle identifications. Every shared column
has degree at least three except the prescribed glue and, when the two
matrix endpoints coincide, that common endpoint. -/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private single_column shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols mem_shared)
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

private theorem cell_column (z : PairRecord f d m) (hs : cellsDisjoint z.2.2) (x : Fin d) :
    colDegree (pairIndex z.2.2) x =
      (if x∈Set.range z.2.2.leftCircle then if x=z.source ∨ x=z.glue then 1 else 2 else 0)+
      (if x∈Set.range z.2.2.rightCircle then if x=z.glue ∨ x=z.target then 1 else 2 else 0) := by
  have hadd : colDegree (pairIndex z.2.2) x = colDegree (leftIndex z.2.2) x + colDegree (rightIndex z.2.2) x := by
    unfold colDegree
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hL : leftIndex z.2.2 r x=0
    · simp [pairIndex,hL]
    · simp [pairIndex,hL,(hs r x).resolve_left hL]
  rw [hadd]
  unfold leftIndex rightIndex
  rw [single_column z.1.val,single_column z.2.1.val]
  simp only [PairRecord.glue,PairRecord.source,PairRecord.target,z.2.2.glue]

private theorem two_boundary_count (a b l r : Prop) [Decidable a] [Decidable b] [Decidable l] [Decidable r]
    (hs : ¬(l∧r)) : (a∧b) ↔ 3 ≤ (if a then if l then 1 else 2 else 0) + (if b then if r then 1 else 2 else 0 : ℕ) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hl : l <;> by_cases hr : r <;>
    simp only [ha,hb,hl,hr,ite_true,ite_false,true_and,false_and,and_false] at * <;> first | contradiction | decide

/-- Circle-repeat count obtained only from the two matrix endpoints and
the combined physical Hermite array. -/
noncomputable def circleGrade (i j : Fin d) (F : FourierIndex d m) : ℕ :=
  (Finset.univ.filter (fun x => 3≤ colDegree F x)).card + if i=j then 1 else 0

theorem circleGrade_pair (z : PairRecord f d m) (hs : cellsDisjoint z.2.2) :
    circleGrade z.source z.target (pairIndex z.2.2) = circleRepeats z.2.2 := by
  let H := Finset.univ.filter (fun x => 3≤ colDegree (pairIndex z.2.2) x)
  have hL : z.glue∈Set.range z.2.2.leftCircle := Set.mem_range_self _
  have hR : z.glue∈Set.range z.2.2.rightCircle := ⟨_,z.2.2.glue.symm⟩
  have hI : z.source∈Set.range z.2.2.leftCircle := Set.mem_range_self _
  have hJ : z.target∈Set.range z.2.2.rightCircle := Set.mem_range_self _
  have hne : z.source≠z.glue := fun h => by
    have he := congrArg Fin.val (z.2.2.leftCircle.injective h)
    exact (by decide : (0:ℕ)≠1) he
  have hK : z.glue ∉ H := by
    intro h
    have he := (Finset.mem_filter.mp h).2
    rw [cell_column z hs,ite_eq_left hL,ite_eq_left hR,
      ite_eq_left (Or.inr rfl),ite_eq_left (Or.inl rfl)] at he
    omega
  have hIH (hdiag : z.source=z.target) : z.source∉H := by
    intro h
    have hR' : z.source∈Set.range z.2.2.rightCircle := hdiag.symm ▸ hJ
    have he := (Finset.mem_filter.mp h).2
    rw [cell_column z hs,ite_eq_left hI,ite_eq_left hR',ite_eq_left (Or.inl rfl),ite_eq_left (Or.inr hdiag)] at he
    omega
  have hset : sharedCols z = insert z.glue (if z.source=z.target then insert z.source H else H) := by
    ext x
    rw [mem_shared,Finset.mem_insert]
    by_cases hk : x=z.glue
    · subst x; simp only [hL,hR,and_self,true_or]
    · simp only [hk,false_or]
      have hc := cell_column z hs x
      by_cases hd : z.source=z.target
      · rw [ite_eq_left hd,Finset.mem_insert]
        by_cases hi : x=z.source
        · subst x
          have hR' : z.source∈Set.range z.2.2.rightCircle := hd.symm ▸ hJ
          simp only [hI,hR',and_self,true_or]
        · have hj : x≠z.target := hd ▸ hi
          simp only [hi,hk,hj,false_or,ite_false] at hc
          simp only [hi,false_or,H,Finset.mem_filter,Finset.mem_univ,true_and,hc]
          by_cases hl : x∈Set.range z.2.2.leftCircle <;> by_cases hr : x∈Set.range z.2.2.rightCircle <;>
            simp only [hl,hr,ite_true,ite_false,true_and,and_false,false_and] <;> decide
      · rw [ite_eq_right hd]
        simp only [H,Finset.mem_filter,Finset.mem_univ,true_and,hc]
        have hx : ¬(x=z.source ∧ x=z.target) := fun he => hd (he.1.symm.trans he.2)
        simp only [hk,or_false,false_or]
        exact two_boundary_count _ _ _ _ hx
  have hcard := shared_card z
  rw [hset] at hcard
  change H.card+(if z.source=z.target then 1 else 0)=_
  by_cases hdiag : z.source=z.target
  · have hki : z.glue∉insert z.source H := by simp only [Finset.mem_insert,Ne.symm hne,hK,or_self,not_false_eq_true]
    rw [ite_eq_left hdiag,Finset.card_insert_of_notMem hki,Finset.card_insert_of_notMem (hIH hdiag)] at hcard
    rw [ite_eq_left hdiag]
    omega
  · rw [ite_eq_right hdiag,Finset.card_insert_of_notMem hK] at hcard
    rw [ite_eq_right hdiag]
    omega

/-- Distinct repeat counts give zero Gaussian inner product even if the
total tree costs coincide. Both pairs use the same outer coordinates. -/
theorem disjoint_weights_orthogonal_repeats (z y : PairRecord f d m) (hz : cellsDisjoint z.2.2)
    (hy : cellsDisjoint y.2.2) (hi : z.source=y.source) (hj : z.target=y.target)
    (hk : circleRepeats z.2.2 ≠ circleRepeats y.2.2) :
    (∫ v,z.2.2.weight v * y.2.2.weight v ∂gaussianSample d m) = 0 := by
  have hf : pairIndex z.2.2 ≠ pairIndex y.2.2 := by
    intro h
    apply hk
    rw [←circleGrade_pair z hz,←circleGrade_pair y hy,hi,hj,h]
  simp_rw [weight_eq_pairHermite z.2.2 hz,weight_eq_pairHermite y.2.2 hy]
  exact coordinateHermite_orthogonal hf

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_glue_cells` -/

section

/-! # The only possible shared Hermite cell when the glue is the only shared column

Each tree has total Hermite degree one on its boundary column. If the
constituents overlap in a Gaussian cell, both boundary incidences must occur
on the same sample row and both indices there are one. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private shared_card single_column from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (mem_shared sharedCols)
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

private theorem only_glue (z : PairRecord f d m) (hk : circleRepeats z.2.2=0) {c : Fin d}
    (hl : c∈Set.range z.2.2.leftCircle) (hr : c∈Set.range z.2.2.rightCircle) : c=z.glue := by
  have hc := shared_card z
  rw [hk,zero_add] at hc
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have hm := (mem_shared z c).mpr ⟨hl,hr⟩
  have hg := (mem_shared z z.glue).mpr ⟨Set.mem_range_self _,⟨_,z.2.2.glue.symm⟩⟩
  rw [ha,Finset.mem_singleton] at hm hg
  exact hm.trans hg.symm

/-- With no row identifications and no extra circle identifications the
prescribed join is fresh. Such a pair never occurs in the signed remainder. -/
theorem fresh_of_no_repeats (z : PairRecord f d m) (hr : rowRepeats z.2.2=0)
    (hk : circleRepeats z.2.2=0) : z.2.2.Fresh := by
  have he := rowRepeats_eq z.2.2
  rw [hr,eq_comm,Finset.card_eq_zero] at he
  constructor
  · intro a b h
    have hm : b∈Finset.univ.filter (fun x => z.2.2.rightSquare x ∈ Set.range z.2.2.leftSquare) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h⟩
    simp only [he,Finset.notMem_empty] at hm
  · intro a b h
    have hc := only_glue z hk (Set.mem_range_self a) ⟨b,h.symm⟩
    exact ⟨z.2.2.leftCircle.injective hc,z.2.2.rightCircle.injective (h.symm.trans (hc.trans z.2.2.glue))⟩

private theorem unique_unit {I : Type*} [Fintype I] [DecidableEq I] (a : I → Fin 3)
    (hs : ∑ x,(a x).val=1) {r : I} (hr : a r≠0) :
    a r=1 ∧ ∀ s, s≠r → a s=0 := by
  have hx := Finset.sum_erase_add (s:=Finset.univ) (fun x => (a x).val) (Finset.mem_univ r)
  have hp : (a r).val≠0 := fun h => hr (Fin.ext h)
  have hone : (a r).val=1 := by omega
  refine ⟨Fin.ext hone,?_⟩
  intro s hne
  have h := Finset.single_le_sum (f:=fun x => (a x).val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ s⟩)
  apply Fin.ext
  change (a s).val=0
  omega

/-- A genuine overlap with zero extra shared columns consists of exactly
one physical cell at the prescribed glue, of index one on both trees. -/
theorem single_glue_overlap (z : PairRecord f d m) (hk : circleRepeats z.2.2=0)
    (hov : ¬cellsDisjoint z.2.2) : ∃ r : Fin m,
      leftIndex z.2.2 r z.glue=1 ∧ rightIndex z.2.2 r z.glue=1 ∧
      ∀ s c, (s,c)≠(r,z.glue) → leftIndex z.2.2 s c=0 ∨ rightIndex z.2.2 s c=0 := by
  have where_col (s : Fin m) (c : Fin d) (hl : leftIndex z.2.2 s c≠0) (hr : rightIndex z.2.2 s c≠0) :
      c=z.glue := by
    apply only_glue z hk
    · by_contra hn
      exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ s hn)
    · by_contra hn
      exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ s hn)
  unfold cellsDisjoint at hov
  push Not at hov
  obtain ⟨r,c,hl,hr⟩ := hov
  obtain rfl : c=z.glue := where_col r c hl hr
  have hL : (∑ s,(leftIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold leftIndex
    rw [single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle,
      ite_eq_left (Set.mem_range_self _),ite_eq_left (Or.inr rfl)]
  have hR : (∑ s,(rightIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold rightIndex
    rw [single_column z.2.1.val z.2.2.rightSquare z.2.2.rightCircle,
      ite_eq_left (show z.glue∈Set.range z.2.2.rightCircle from ⟨_,z.2.2.glue.symm⟩),
      ite_eq_left (Or.inl z.2.2.glue)]
  have ha := unique_unit (fun s => leftIndex z.2.2 s z.glue) hL hl
  refine ⟨r,ha.1,(unique_unit _ hR hr).1,?_⟩
  intro s c h
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  have he := where_col s c hl hr
  rw [he] at hl
  exact hl (ha.2 s (fun hh => h (Prod.ext hh he)))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_fiber` -/

section

/-! # Fourier multiplicity for pairs with disjoint occupied Hermite cells

A subset of the occupied physical cells specifies which factor owns each
nonzero Hermite index. The number of cells is at most the total Fourier
degree, including when both factors use the same sample rows. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private oneFiber oneFiber_bound from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def cells (F : FourierIndex d m) := Finset.univ.filter (fun z : Fin m × Fin d => F z.1 z.2≠0)

private theorem cells_card_le (F : FourierIndex d m) :
    (cells F).card ≤ ∑ r, ∑ c,(F r c).val := by
  rw [cells,Finset.card_filter,←Fintype.sum_prod_type (f:=fun z : Fin m × Fin d => (F z.1 z.2).val)]
  apply Finset.sum_le_sum
  intro z _
  split_ifs with h
  · have := Fin.val_ne_of_ne h
    change 1 ≤ (F z.1 z.2).val
    omega
  · exact Nat.zero_le _

private noncomputable def restrictCells (X : Finset (Fin m × Fin d)) (F : FourierIndex d m) : FourierIndex d m :=
  fun r c => if (r,c)∈X then F r c else 0

private theorem owner_sub (z : PairRecord f d m) : cells (leftIndex z.2.2) ⊆ cells (pairIndex z.2.2) := by
  intro p hp
  have h : leftIndex z.2.2 p.1 p.2≠0 := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simpa only [pairIndex,ite_eq_right h] using h

private theorem read_cell_arrays (z : PairRecord f d m) (hz : cellsDisjoint z.2.2) :
    let X := cells (leftIndex z.2.2)
    restrictCells X (pairIndex z.2.2)=leftIndex z.2.2 ∧
      restrictCells Xᶜ (pairIndex z.2.2)=rightIndex z.2.2 := by
  intro X
  constructor <;> funext r c
  · by_cases h : leftIndex z.2.2 r c=0 <;> simp [restrictCells,X,cells,pairIndex,h]
  · by_cases h : leftIndex z.2.2 r c=0
    · simp [restrictCells,X,cells,pairIndex,h]
    · have hr := (hz r c).resolve_left h
      simp [restrictCells,X,cells,h,hr]

/-- The class is defined on the actual retained labeled pairs, with both
external coordinates fixed. -/
def CellDisjointFiber (f : DerivationTree →₀ ℝ) (i j : Fin d) (F : FourierIndex d m) :=
  {z : PairRecord f d m // cellsDisjoint z.2.2 ∧ z.source=i ∧ z.target=j ∧ pairIndex z.2.2=F}

noncomputable instance (i j : Fin d) (F : FourierIndex d m) : Fintype (CellDisjointFiber f i j F) := by
  unfold CellDisjointFiber
  infer_instance

theorem cellDisjointFiber_card_le (hf : ∀ t ∈ f.support,Cactus.Proper t) {S : ℕ}
    (hS : ∀ t ∈ f.support,t.cost≤ S) (i j : Fin d) (F : FourierIndex d m) :
    Fintype.card (CellDisjointFiber f i j F) ≤ d*2^(10*S) := by
  classical
  by_cases hn : Nonempty (CellDisjointFiber f i j F)
  · let z := hn.some
    have hsize : (cells F).card ≤ 8*S := by
      apply (cells_card_le F).trans
      rw [←z.property.2.2.2,pairIndex_degree z.val.2.2 z.property.1]
      have ht := hS _ z.val.1.property
      have hu := hS _ z.val.2.1.property
      omega
    let X := ↥((cells F).powerset)
    let Y (s : X) (k : Fin d) := oneFiber f i k (restrictCells s.val F) × oneFiber f k j (restrictCells s.valᶜ F)
    let e (w : CellDisjointFiber f i j F) : Σ s : X, Σ k : Fin d,Y s k := by
      let s : X := ⟨cells (leftIndex w.val.2.2),Finset.mem_powerset.mpr
        ((owner_sub w.val).trans (le_of_eq (congrArg cells w.property.2.2.2)))⟩
      refine ⟨s,w.val.glue,⟨w.val.1,⟨(w.val.2.2.leftSquare,w.val.2.2.leftCircle),?_⟩⟩,
        ⟨w.val.2.1,⟨(w.val.2.2.rightSquare,w.val.2.2.rightCircle),?_⟩⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property.2.1,rfl,?_⟩
        exact (read_cell_arrays w.val w.property.1).1.symm.trans
          (congrArg (restrictCells _) w.property.2.2.2)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.val.2.2.glue.symm,w.property.2.2.1,?_⟩
        exact (read_cell_arrays w.val w.property.1).2.symm.trans
          (congrArg (restrictCells _) w.property.2.2.2)
    let T (t : DerivationTree) := (Cactus.encode t).toShape
    let decode (v : Σ s : X, Σ k : Fin d,Y s k) :
        Σ t : f.support, Σ u : f.support,(T t.val).Labeling d m × (T u.val).Labeling d m :=
      ⟨v.2.2.1.1,v.2.2.2.1,v.2.2.1.2.val,v.2.2.2.2.val⟩
    have hinj : Function.Injective e := by
      rintro ⟨⟨t,u,L⟩,hL⟩ ⟨⟨v,w,R⟩,hR⟩ he
      have hh := congrArg decode he
      change (⟨t,u,(L.leftSquare,L.leftCircle),(L.rightSquare,L.rightCircle)⟩ :
        Σ t : f.support, Σ u : f.support,(T t.val).Labeling d m × (T u.val).Labeling d m) =
        ⟨v,w,(R.leftSquare,R.leftCircle),(R.rightSquare,R.rightCircle)⟩ at hh
      obtain rfl : t=v := (Sigma.mk.inj hh).1
      have hh' := eq_of_heq (Sigma.mk.inj hh).2
      obtain rfl : u=w := (Sigma.mk.inj hh').1
      have hh'' := eq_of_heq (Sigma.mk.inj hh').2
      obtain rfl : L=R := PairLabeling.ext (congrArg (fun p => p.1.1) hh'')
        (congrArg (fun p => p.2.1) hh'') (congrArg (fun p => p.1.2) hh'') (congrArg (fun p => p.2.2) hh'')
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
        have he : d*2^(10*S) = 2^(8*S)*(d*(2^S*2^S)) := by
          rw [show 10*S=8*S+(S+S) by omega,pow_add,pow_add (2:ℕ) S S]
          ring
        rw [he]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hsize)
  · have : IsEmpty (CellDisjointFiber f i j F) := not_nonempty_iff.mp hn
    simp

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_glue` -/

section

/-! # The glue column belongs to a bounded physical neighborhood

Both boundary columns of a cactus have the same incident root square.
The external column therefore locates the glue in at most two incidence
steps in the combined Fourier array. Column and row degree bounds make
this list independent of the dimension or tree sizes. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open EllipsoidFitting.Roadmap.FirstFluctuation (owner leftF rightF)

/-- Physical columns reachable in two incidence steps from the output. -/
noncomputable def glueCandidates {d m : ℕ} (i : Fin d) (F : FourierIndex d m) : Finset (Fin d) :=
  (Finset.univ.filter (fun r => F r i≠0)).biUnion (fun r => Finset.univ.filter (fun c => F r c≠0))

private theorem support_count {I : Type*} [Fintype I] (x : I → Fin 3) :
    (Finset.univ.filter (fun a => x a≠0)).card ≤ ∑ a,(x a).val := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with hh
  · have := Fin.val_ne_of_ne hh
    change 1≤(x a).val
    omega
  · exact Nat.zero_le _

private theorem physical_column_le_two {d m : ℕ} (t : DerivationTree)
    (s : Fin (Cactus.encode t).toShape.squares ↪ Fin m) (c : Fin (Cactus.encode t).toShape.circles ↪ Fin d)
    (i : Fin d) : (∑ r,((Cactus.encode t).toShape.placedIndex (Cactus.encode_index_le_two t) s c r i).val) ≤ 2 := by
  let T := Cactus.encode t
  by_cases h : i ∈ Set.range c
  · obtain ⟨b,rfl⟩ := h
    have he : (∑ r,(T.toShape.placedIndex (Cactus.encode_index_le_two t) s c r (c b)).val) =
        ∑ a,T.toShape.index a b := by
      symm
      apply Fintype.sum_of_injective s s.injective
      · intro r hr
        rw [T.toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hr]; rfl
      · exact fun a => (congrArg Fin.val (T.toShape.placedIndex_apply _ _ _ a b)).symm
    apply he.le.trans
    have hcol := Cactus.encode_regularColumns t b.val
    have hb : b.val < (Cactus.encode t).interior+2 := b.isLt
    simp only [FramedShape.column,FramedShape.value,Fin.isLt,hb,and_self,ite_true] at hcol
    change (∑ a : Fin T.squares,T.edge a.val b.val) ≤ 2
    change (∑ a : Fin T.squares,T.edge a.val b.val) = _ at hcol
    rw [hcol]
    split_ifs <;> decide
  · have he (r) := (Cactus.encode t).toShape.placedIndex_eq_zero_of_not_mem_circleRange
      (Cactus.encode_index_le_two t) s c r h
    simp only [he,Fin.val_zero,Finset.sum_const_zero,Nat.zero_le]

theorem glue_mem_candidates {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) :
    z.glue ∈ glueCandidates z.source (pairIndex z.2.2) := by
  let T := (Cactus.encode z.1.val).toShape
  let L := z.2.2
  obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated z.1.val T.left
  have hgl : T.index r T.right ≠ 0 := by
    have h : T.index r T.left=T.index r T.right := Cactus.encode_boundarySymmetric z.1.val r.val
    rwa [←h]
  have hpos (c : Fin T.circles) (hd : T.index r c≠0) : pairIndex L (L.leftSquare r) (L.leftCircle c)≠0 := by
    have hL : leftIndex L (L.leftSquare r) (L.leftCircle c)≠0 := by
      intro hh
      apply hd
      simpa only [leftIndex,placedIndex_apply,Fin.val_zero] using congrArg Fin.val hh
    simpa only [pairIndex,ite_eq_right hL] using hL
  refine Finset.mem_biUnion.mpr ⟨L.leftSquare r,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos _ hr⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos _ hgl⟩

theorem glueCandidates_card_le {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m)
    (hz : cellsDisjoint z.2.2) (i : Fin d) :
    (glueCandidates i (pairIndex z.2.2)).card ≤ 32 := by
  let L := z.2.2
  let F := pairIndex L
  have hrow (r : Fin m) : (Finset.univ.filter (fun c => F r c≠0)).card ≤ 8 := by
    apply (support_count (F r)).trans
    rw [show (∑ c,(F r c).val)=_ from pairIndex_row_degree L hz r]
    split_ifs <;> decide
  have hc : (Finset.univ.filter (fun r => F r i≠0)).card ≤ 4 := by
    apply (support_count (fun r => F r i)).trans
    have he (r) : (F r i).val=(leftIndex L r i).val+(rightIndex L r i).val := by
      by_cases h : leftIndex L r i=0
      · simp [F,pairIndex,h]
      · have hr : rightIndex L r i=0 := (hz r i).resolve_left h
        simp [F,pairIndex,h,hr]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (physical_column_le_two z.1.val _ _ _) (physical_column_le_two z.2.1.val _ _ _)
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (s:=Finset.univ.filter fun r => F r i≠0) (fun r _ => hrow r)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right 8 hc

theorem rowIndex_eq_pairIndex {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (hs : z.Separate) :
    z.rowIndex=pairIndex z.2.2 := by
  funext r c
  by_cases h : r ∈ owner z
  · have hR : r ∉ Set.range z.2.2.rightSquare := by
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      rintro ⟨b,hb⟩
      exact hs a b hb.symm
    have hr : rightIndex z.2.2 r c=0 := (Cactus.encode _).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hR _
    simp only [PairRecord.rowIndex,h,ite_true,pairIndex,hr]
    change leftIndex z.2.2 r c = if leftIndex z.2.2 r c=0 then 0 else leftIndex z.2.2 r c
    split_ifs <;> simp_all
  · have hL : r ∉ Set.range z.2.2.leftSquare := by simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using h
    have hl : leftIndex z.2.2 r c=0 := (Cactus.encode _).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hL _
    simp only [PairRecord.rowIndex,h,ite_false,pairIndex,hl,ite_true]
    rfl

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_orbits` -/

section

/-! # Orbit-weighted fibers at a fixed number of circle coincidences

The signed coefficient inequality gives each labeled realization its
reciprocal orbit multiplicity. At each glue and fixed ownership of rows
incident to marked columns, the remaining total orbit weight is at most
one, even when the individual trees have arbitrary cost. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative OriginalEstimatesProof
open private oneFiber restrictF read_left read_right from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF owner)
open private T D from roadmap.critical_nonback_geometry
open private sum_le_sum_of_injective from graph.peak.weight_sum

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

private noncomputable abbrev wt (z : PairRecord f d m) := orbitPrice z.1.val * orbitPrice z.2.1.val

private theorem fixed_owner_weight (hf : ∀ t∈f.support,Cactus.Proper t) (E : Finset (PairRecord f d m))
    (w : PairRecord f d m) (hw : w.Separate)
    (hE : ∀ z∈E,z.Separate ∧ z.source=w.source ∧ z.glue=w.glue ∧ z.target=w.target ∧
      z.rowIndex=w.rowIndex ∧ owner z=owner w) : (∑ z∈E,wt z) ≤ 1 := by
  let X := oneFiber f w.source w.glue (leftF w) × oneFiber f w.glue w.target (rightF w)
  let g (v : ↥E) : X := by
    let z := v.val
    have h := hE z v.property
    refine ⟨⟨z.1,⟨(z.2.2.leftSquare,z.2.2.leftCircle),?_⟩⟩,
      ⟨z.2.1,⟨(z.2.2.rightSquare,z.2.2.rightCircle),?_⟩⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1,h.2.2.1,?_⟩
      change leftF z=leftF w
      rw [←read_left z,←read_left w,h.2.2.2.2.2,h.2.2.2.2.1]
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2.2.glue.symm.trans h.2.2.1,h.2.2.2.1,?_⟩
      change rightF z=rightF w
      rw [←read_right z h.1,←read_right w hw,h.2.2.2.2.2,h.2.2.2.2.1]
  let raw (v : X) : Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m :=
    ⟨v.1.1,v.2.1,v.1.2.val,v.2.2.val⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨t,u,L⟩,hL⟩ ⟨⟨v,w',R⟩,hR⟩ he
    have hh := congrArg raw he
    change (⟨t,u,(L.leftSquare,L.leftCircle),(L.rightSquare,L.rightCircle)⟩ :
      Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m) =
      ⟨v,w',(R.leftSquare,R.leftCircle),(R.rightSquare,R.rightCircle)⟩ at hh
    obtain rfl : t=v := (Sigma.mk.inj hh).1
    have hh' := eq_of_heq (Sigma.mk.inj hh).2
    obtain rfl : u=w' := (Sigma.mk.inj hh').1
    have hh'' := eq_of_heq (Sigma.mk.inj hh').2
    have hl : L=R := PairLabeling.ext (congrArg (fun p => p.1.1) hh'') (congrArg (fun p => p.2.1) hh'')
      (congrArg (fun p => p.1.2) hh'') (congrArg (fun p => p.2.2) hh'')
    subst R
    rfl
  rw [←Finset.sum_coe_sort E]
  exact (sum_le_sum_of_injective g hinj (fun z => wt z.val)
    (fun v => orbitPrice v.1.1.val*orbitPrice v.2.1.val) (fun _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
    (fun _ => le_rfl)).trans (twoFiber_orbitPrice_sum_le hf ..)

/-- At fixed repeat count the only remaining exponential factor in a
Fourier fiber depends on the repeat count itself. It is independent of
the cutoff in the tree family. -/
private theorem row_contacts_orbit_sum_min {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → z.Separate ∧ circleRepeats z.2.2=k) (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ ((min d 32:ℕ):ℝ)*2^(4*(k+3)) := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F)
  have heg {z} (hz : z∈E) : (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F := (Finset.mem_filter.mp hz).2
  have glu (p : Fin d) : ∑ z∈E.filter (fun z => z.glue=p),wt z ≤ (2:ℝ)^(4*(k+3)) := by
    let X := E.filter (fun z => z.glue=p)
    let U := contactRows F i p j
    let tag := fun z : PairRecord f d m => owner z ∩ U
    by_cases hn : X.Nonempty
    · obtain ⟨w,hw⟩ := hn
      have hx {z} (hz : z∈X) : ((P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F) ∧ z.glue=p :=
        ⟨heg (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
      have hU {z} (hz : z∈X) : contactRows z.rowIndex z.source z.glue z.target = U := by
        rw [(hx hz).1.2,(hx hz).1.1.2.1,(hx hz).1.1.2.2,(hx hz).2]
      have hcard : U.card ≤ 4*(k+3) := by
        rw [←hU hw]
        simpa only [(hp w (hx hw).1.1.1).2] using contactRows_card w (hp w (hx hw).1.1.1).1
      have htag (s : Finset (Fin m)) : ∑ z∈X.filter (fun z => tag z=s),wt z ≤ 1 := by
        by_cases has : (X.filter (fun z => tag z=s)).Nonempty
        · obtain ⟨z,hz⟩ := has
          have hzX := (Finset.mem_filter.mp hz).1
          have hz' := hx hzX
          have hzS := (hp z hz'.1.1.1).1
          apply fixed_owner_weight hf _ z hzS
          intro y hy
          have hyX := (Finset.mem_filter.mp hy).1
          have hy' := hx hyX
          have hyS := (hp y hy'.1.1.1).1
          have hI := hy'.1.1.2.1.trans hz'.1.1.2.1.symm
          have hK := hy'.2.trans hz'.2.symm
          have hJ := hy'.1.1.2.2.trans hz'.1.1.2.2.symm
          have hF := hy'.1.2.trans hz'.1.2.symm
          refine ⟨hyS,hI,hK,hJ,hF,ownership_from_contacts y z hyS hzS hF hI hK hJ ?_⟩
          rw [hU hyX,hU hzX]
          exact (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm
        · simp [Finset.not_nonempty_iff_eq_empty.mp has]
      change (∑ z∈X,wt z) ≤ _
      rw [←Finset.sum_fiberwise_of_maps_to (s:=X) (t:=U.powerset) (g:=tag)
        (fun z _ => Finset.mem_powerset.mpr (Finset.inter_subset_right (s₁:=owner z) (s₂:=U))) (fun z => wt z)]
      apply (Finset.sum_le_sum (fun s _ => htag s)).trans
      simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hcard
    · change (∑ z∈X,wt z) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity
  change (∑ z∈E,wt z) ≤ _
  let G := E.image PairRecord.glue
  have hG : G.card ≤ min d 32 := by
    apply le_min (by simpa using Finset.card_le_univ G)
    by_cases hn : E.Nonempty
    · obtain ⟨w,hw⟩ := hn
      have hsub : G ⊆ glueCandidates i F := by
        intro a ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
        have h := heg hv
        have h' := glue_mem_candidates v
        rwa [←rowIndex_eq_pairIndex v (hp v h.1.1).1,h.1.2.1,h.2] at h'
      have hh := heg hw
      have hf' := glueCandidates_card_le w (cellsDisjoint_of_rows _ (hp w hh.1.1).1) i
      rw [←rowIndex_eq_pairIndex w (hp w hh.1.1).1,hh.2] at hf'
      exact (Finset.card_le_card hsub).trans hf'
    · simp [G,Finset.not_nonempty_iff_eq_empty.mp hn]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=G) (g:=PairRecord.glue)
    (fun z hz => Finset.mem_image_of_mem _ hz) (fun z => wt z)]
  apply (Finset.sum_le_sum (s:=G) (fun p _ => glu p)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG) (by positivity)

theorem row_contacts_orbit_sum_le {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → z.Separate ∧ circleRepeats z.2.2=k) (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (d:ℝ)*2^(4*(k+3)) :=
  (row_contacts_orbit_sum_min f hf P hp i j F).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left d 32)) (by positivity))

theorem row_contacts_orbit_sum_le_32 {d m k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → z.Separate ∧ circleRepeats z.2.2=k) (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (32:ℝ)*2^(4*(k+3)) := by
  apply (row_contacts_orbit_sum_min f hf P hp i j F).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right d 32) (by positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
