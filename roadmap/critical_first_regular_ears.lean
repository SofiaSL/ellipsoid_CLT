import roadmap.critical_first_minimum_structure

/-! # Branching circles incident to a single first-collision copy

Fix a copy of the eight-copy trace. In clockwise order the seven other copies
determine six gaps. Each gap has exactly one branching circle through the
fixed copy. The gaps belonging to one circle are the interval between its
first and last other copies. Descending through the resulting intervals yields
two distinct copies incident to a single branching circle each. At each of
these two copies, either its two trees share a row, or the entire copy sends
every Wick slot to one other copy.
-/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private abbrev Copy := Fin 8

/-- The other seven copies in clockwise order, starting immediately after `i`. -/
def otherCopy (i : Fin 8) (j : Fin 7) : Fin 8 :=
  (⟨j.val+1,by omega⟩ : Fin 8) + i

private theorem otherCopy_injective (i : Copy) : Function.Injective (otherCopy i) := by
  intro a b h
  have he := add_right_cancel h
  exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)

private theorem otherCopy_ne (i : Copy) (a : Fin 7) : otherCopy i a ≠ i := by
  intro h
  change (⟨a.val+1,_⟩ : Fin 8) + i = i at h
  have he := add_right_cancel (h.trans (zero_add i).symm)
  have hh := congrArg Fin.val he
  simp at hh

/-- A gap is crossed when an incident circle occurs on each side of it. -/
def crossesCopyGap (S : Finset (Fin 8)) (i : Fin 8) (g : Fin 6) : Prop :=
  i ∈ S ∧ (∃ a : Fin 7, a.val ≤ g.val ∧ otherCopy i a ∈ S) ∧
    ∃ b : Fin 7, g.val < b.val ∧ otherCopy i b ∈ S

private theorem otherCopy_image (i : Copy) : (Finset.univ.image (otherCopy i)) = Finset.univ.erase i := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨otherCopy_ne i a,Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ (otherCopy_injective _)]
    decide

private theorem otherCopy_arc (i : Copy) (g : Fin 6) :
    arcCopies (q:=4) (1+i) (g.val+1) =
      (Finset.univ.filter fun a : Fin 7 => a.val ≤ g.val).image (otherCopy i) := by
  ext k
  simp only [arcCopies,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.val,by omega⟩,by dsimp; omega,?_⟩
    rw [←add_assoc]
    exact congrArg (· + i) (Fin.ext (by simp [Fin.val_add]; omega))
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.val,by omega⟩,by dsimp; omega,?_⟩
    rw [←add_assoc]
    exact congrArg (· + i) (Fin.ext (by simp [Fin.val_add]; omega))

private theorem one_arc (i : Copy) : arcCopies (q:=4) i 1 = {i} := by
  ext k
  simp only [arcCopies,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [show a = 0 by exact Fin.ext (by change a.val = 0; omega), zero_add]
  · rintro rfl
    exact ⟨0,by decide,zero_add _⟩

private theorem otherCopy_complement (i : Copy) (g : Fin 6) :
    ({i} ∪ arcCopies (q:=4) (1+i) (g.val+1))ᶜ =
      (Finset.univ.filter fun a : Fin 7 => g.val < a.val).image (otherCopy i) := by
  rw [otherCopy_arc]
  ext k
  simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨fun he => h (.inl he),Finset.mem_univ _⟩
    rw [←otherCopy_image] at hk
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨a,lt_of_not_ge (fun ha => h (.inr ⟨a,ha,rfl⟩)),rfl⟩
  · rintro ⟨a,ha,rfl⟩ (he | ⟨b,hb,hba⟩)
    · exact otherCopy_ne i a he
    · have := otherCopy_injective i hba
      omega

private theorem copyTouches_iff {α : Type*} (r : Setoid α) (copy : α → Copy) (x : Quotient r)
    (A : Finset Copy) :
    classTouches r copy x A ↔ ∃ j ∈ A, j ∈ classCopies (q:=4) r copy x := by
  simp only [classTouches,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨a,ha,h⟩ => ⟨copy a,h,a,ha,rfl⟩, fun ⟨j,h,a,ha,he⟩ => ⟨a,ha,he ▸ h⟩⟩

private theorem crosses_of_three {α : Type*} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Copy)
    (i : Copy) (g : Fin 6) (x : Quotient r) :
    x ∈ threeArcClasses r copy (arcCopies (q:=4) i 1) (arcCopies (q:=4) (1+i) (g.val+1)) ↔
      crossesCopyGap (classCopies (q:=4) r copy x) i g := by
  simp only [threeArcClasses,Finset.mem_filter,Finset.mem_univ,true_and,one_arc,copyTouches_iff]
  rw [otherCopy_complement,otherCopy_arc]
  simp only [crossesCopyGap,Finset.mem_singleton,exists_eq_left,
    Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hi,⟨_,⟨a,ha,rfl⟩,hA⟩,_,⟨b,hb,rfl⟩,hB⟩
    exact ⟨hi,⟨a,ha,hA⟩,b,hb,hB⟩
  · rintro ⟨hi,⟨a,ha,hA⟩,b,hb,hB⟩
    exact ⟨hi,⟨_,⟨a,ha,rfl⟩,hA⟩,_,⟨b,hb,rfl⟩,hB⟩

variable {f : DerivationTree →₀ ℝ} (w : Fin (2*4*(0+2)) → f.support)
  (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
  (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)

include hp

/-- At every copy and every gap, exactly one incident circle reaches both sides. -/
theorem first_minimum_unique_gap_circle (i : Fin 8) (g : Fin 6) :
    ∃! x : Quotient p.circle, crossesCopyGap (classCopies p.circle (fun a => copyOf a.1) x) i g := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (native_minimum_three_arcs w p hp i 1 (g.val+1)
    (by decide) (by omega) (by omega)).2
  have hmem (y : Quotient p.circle) :
      crossesCopyGap (classCopies p.circle (fun a => copyOf a.1) y) i g ↔ y = x := by
    rw [←crosses_of_three]
    change y ∈ threeArcClasses _ _ _ (arcCopies (q:=4) ((⟨1,by decide⟩ : Fin 8)+i) _) ↔ _
    rw [hx,Finset.mem_singleton]
  exact ⟨x,(hmem _).2 rfl,fun y hy => (hmem y).1 hy⟩


omit hp in
private theorem crosses_some_gap (S : Finset Copy) (i : Copy) (hi : i ∈ S) (hS : 2 < S.card) :
    ∃ g, crossesCopyGap S i g := by
  have hn : 1 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hn
  have pick (z : Copy) (hz : z ∈ S.erase i) : ∃ a, otherCopy i a = z := by
    have hm : z ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,Finset.mem_univ _⟩
    rw [←otherCopy_image] at hm
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact ⟨a,ha⟩
  obtain ⟨a,rfl⟩ := pick u hu
  obtain ⟨b,rfl⟩ := pick v hv
  have hab : a.val ≠ b.val := fun he => huv (congrArg (otherCopy i) (Fin.ext he))
  have cv {a b : Fin 7} (hlt : a.val < b.val) (ha : otherCopy i a ∈ S.erase i)
      (hb : otherCopy i b ∈ S.erase i) : ∃ g, crossesCopyGap S i g :=
    ⟨⟨a.val,by omega⟩,hi,⟨a,le_rfl,(Finset.mem_erase.mp ha).2⟩,b,hlt,(Finset.mem_erase.mp hb).2⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact cv h hu hv
  · exact cv h hv hu

/-- If a circle contains a copy and both its neighbors, every branching
circle at that copy equals it. -/
theorem first_minimum_only_branch_at_neighbors (i : Fin 8) (x : Quotient p.circle)
    (hi : i ∈ classCopies p.circle (fun a => copyOf a.1) x)
    (hl : otherCopy i 0 ∈ classCopies p.circle (fun a => copyOf a.1) x)
    (hr : otherCopy i 6 ∈ classCopies p.circle (fun a => copyOf a.1) x) :
    ∀ y : Quotient p.circle, i ∈ classCopies p.circle (fun a => copyOf a.1) y →
      2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x := by
  intro y hy hsize
  obtain ⟨g,hg⟩ := crosses_some_gap _ _ hy hsize
  have hx : crossesCopyGap (classCopies p.circle (fun a => copyOf a.1) x) i g :=
    ⟨hi,⟨0,by change 0 ≤ _; omega,hl⟩,6,by change g.val < 6; omega,hr⟩
  exact (first_minimum_unique_gap_circle w p hp i g).unique hg hx


omit hp
section Polygon
variable {α : Type*} (S : α → Finset Copy)
  (hgap : ∀ i g, ∃! x, crossesCopyGap (S x) i g)

/-- Clockwise displacement in the octagon. -/
private def shift (i : Copy) (n : ℕ) : Copy := Fin.ofNat 8 n + i

private theorem shift_add (i : Copy) (a b : ℕ) : shift (shift i a) b = shift i (a+b) := by
  apply Fin.ext
  simp [shift,Fin.val_add,Fin.ofNat]
  omega

private theorem shift_wrap (i : Copy) (a : ℕ) (ha : a ≤ 8) : shift (shift i a) (8-a) = i := by
  rw [shift_add,Nat.add_sub_of_le ha]
  change (0 : Fin 8) + i = i
  exact zero_add _

private theorem gap_iff (x : α) (i : Copy) (g : Fin 6) :
    crossesCopyGap (S x) i g ↔ i ∈ S x ∧
      (∃ a, 0 < a ∧ a ≤ g.val+1 ∧ shift i a ∈ S x) ∧
      ∃ b, g.val+1 < b ∧ b ≤ 7 ∧ shift i b ∈ S x := by
  change (i ∈ S x ∧ _ ∧ _) ↔ _
  have he (a : Fin 7) : otherCopy i a = shift i (a.val+1) := by
    apply add_right_cancel_iff.mpr
    exact Fin.ext (by simp [Fin.ofNat]; omega)
  constructor
  · rintro ⟨hi,⟨a,ha,hA⟩,b,hb,hB⟩
    exact ⟨hi,⟨a.val+1,by omega,by omega,he a ▸ hA⟩,b.val+1,by omega,by omega,he b ▸ hB⟩
  · rintro ⟨hi,⟨a,ha,ha',hA⟩,b,hb,hb',hB⟩
    let u : Fin 7 := ⟨a-1,by omega⟩
    let v : Fin 7 := ⟨b-1,by omega⟩
    refine ⟨hi,⟨u,by dsimp [u]; omega,?_⟩,v,by dsimp [v]; omega,?_⟩
    · rwa [he,show u.val+1 = a by dsimp [u]; omega]
    · rwa [he,show v.val+1 = b by dsimp [v]; omega]

include hgap

/-- A chord bounding an empty gap of one face has a face on its other side. -/
private theorem inside_face (x : α) (i : Copy) (n : ℕ) (hn : 2 ≤ n) (hn' : n < 7)
    (hi : i ∈ S x) (hend : shift i n ∈ S x)
    (hopen : ∀ m, 0 < m → m < n → shift i m ∉ S x)
    (hout : ∃ t, n < t ∧ t ≤ 7 ∧ shift i t ∈ S x) :
    ∃ y, i ∈ S y ∧ shift i n ∈ S y ∧ ∃ z, 0 < z ∧ z < n ∧ shift i z ∈ S y := by
  let g : Fin 6 := ⟨n-2,by omega⟩
  let g' : Fin 6 := ⟨n-1,by omega⟩
  have h1 : g.val+1 = n-1 := by dsimp [g]; omega
  have h2 : g'.val+1 = n := by dsimp [g']; omega
  obtain ⟨y,hy,_⟩ := hgap i g
  rw [gap_iff,h1] at hy
  obtain ⟨hy,⟨a,ha,ha',hA⟩,b,hb,hb',hB⟩ := hy
  have hne : y ≠ x := by rintro rfl; exact hopen a ha (by omega) hA
  have eqb : b = n := by
    by_contra ne
    apply hne
    apply (hgap i g').unique
    · rw [gap_iff,h2]
      exact ⟨hy,⟨a,ha,by omega,hA⟩,b,by omega,hb',hB⟩
    · rw [gap_iff,h2]
      exact ⟨hi,⟨n,by omega,le_rfl,hend⟩,hout⟩
  exact ⟨y,hy,eqb ▸ hB,a,ha,by omega,hA⟩

private def Ear (i : Copy) : Prop := ∃ x, i ∈ S x ∧ shift i 1 ∈ S x ∧ shift i 7 ∈ S x


omit hgap in
private theorem consecutive_gap {P : ℕ → Prop} {n t : ℕ} (h0 : P 0) (hn : P n) (ht : t ≤ n) (hmiss : ¬P t) :
    ∃ a b, a < t ∧ t < b ∧ b ≤ n ∧ P a ∧ P b ∧ ∀ m, a < m → m < b → ¬P m := by
  classical
  let L := (Finset.range (t+1)).filter P
  let R := (Finset.Icc t n).filter P
  have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h0⟩⟩
  have hR : R.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,le_rfl⟩,hn⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  obtain ⟨ham,hpa⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨hbm,hpb⟩ := Finset.mem_filter.mp (R.min'_mem hR)
  change P a at hpa
  change P b at hpb
  have hal : a < t+1 := Finset.mem_range.mp ham
  obtain ⟨hbl,hbn⟩ : t ≤ b ∧ b ≤ n := Finset.mem_Icc.mp hbm
  have ha : a ≠ t := fun h => hmiss (h ▸ hpa)
  have hb : b ≠ t := fun h => hmiss (h ▸ hpb)
  refine ⟨a,b,by omega,by omega,hbn,hpa,hpb,?_⟩
  intro m hm hm' hpm
  by_cases hmt : m ≤ t
  · have : m ≤ a := Finset.le_max' L _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpm⟩)
    omega
  · have : b ≤ m := Finset.min'_le R _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpm⟩)
    omega

/-- A face having both ends and an interior point of an arc forces an ear
strictly inside that arc. Descend into any missing gap of the face. -/
private theorem ear_in_span (n : ℕ) (hn : n ≤ 7) (i : Copy) (x : α)
    (hi : i ∈ S x) (hend : shift i n ∈ S x)
    (hin : ∃ z, 0 < z ∧ z < n ∧ shift i z ∈ S x) :
    ∃ j, 0 < j ∧ j < n ∧ Ear S (shift i j) := by
  induction n using Nat.strong_induction_on generalizing i x with
  | ind n IH =>
    obtain ⟨z,hz,hz',hZ⟩ := hin
    by_cases hfull : ∀ t, t ≤ n → shift i t ∈ S x
    · refine ⟨1,by decide,by omega,x,hfull _ (by omega),?_,?_⟩
      · rw [shift_add]
        exact hfull _ (by omega)
      · exact (shift_wrap i 1 (by decide)).symm ▸ hi
    push Not at hfull
    obtain ⟨t,ht,ht'⟩ := hfull
    obtain ⟨a,b,hat,htb,hbn,hA,hB,hmiss⟩ := consecutive_gap
      (P := fun m => shift i m ∈ S x) (by simpa [shift,Fin.ofNat] using hi) hend ht ht'
    have hab : a < b := by omega
    have hlen : b-a < n := by
      by_contra! h
      have ha : a = 0 := by omega
      have hb : b = n := by omega
      exact hmiss z (by omega) (by omega) hZ
    have hnext : shift (shift i a) (b-a) ∈ S x := by rwa [shift_add,Nat.add_sub_of_le hab.le]
    have hgap0 (m : ℕ) (hm : 0 < m) (hm' : m < b-a) : shift (shift i a) m ∉ S x := by
      rw [shift_add]
      exact hmiss _ (by omega) (by omega)
    have hout : ∃ t, b-a < t ∧ t ≤ 7 ∧ shift (shift i a) t ∈ S x := by
      by_cases ha : a = 0
      · refine ⟨n-a,by omega,by omega,?_⟩
        rwa [shift_add,Nat.add_sub_of_le (by omega : a ≤ n)]
      · exact ⟨8-a,by omega,by omega,(shift_wrap i a (by omega)).symm ▸ hi⟩
    obtain ⟨y,hy,hy',hz0⟩ := inside_face S hgap x (shift i a) (b-a)
      (by omega) (by omega) hA hnext hgap0 hout
    obtain ⟨j,hj,hj',he⟩ := IH (b-a) hlen (by omega) (shift i a) y hy hy' hz0
    exact ⟨a+j,by omega,by omega,shift_add i a j ▸ he⟩


private theorem two_ears : ∃ i j, i ≠ j ∧ Ear S i ∧ Ear S j := by
  obtain ⟨x,hx,_⟩ := hgap 0 5
  obtain ⟨h0,⟨a,ha,ha',hA⟩,b,hb,hb',hB⟩ := (gap_iff S _ _ _).mp hx
  change a ≤ 6 at ha'
  change 6 < b at hb
  have heqb : b = 7 := by omega
  obtain ⟨k,_,_,he⟩ := ear_in_span S hgap 7 (by decide) 0 x h0 (heqb ▸ hB)
    ⟨a,ha,by omega,hA⟩
  let i := shift 0 k
  change Ear S i at he
  obtain ⟨u,hui,hu1,hu7⟩ := he
  let v := shift i 1
  have hend : shift v 6 ∈ S u := by
    change shift (shift i 1) 6 ∈ _
    rw [shift_add]
    exact hu7
  have hreturn : shift v 7 = i := shift_wrap i 1 (by decide)
  have hspan : ∃ y, v ∈ S y ∧ shift v 6 ∈ S y ∧ ∃ z, 0 < z ∧ z < 6 ∧ shift v z ∈ S y := by
    by_cases hin : ∃ z, 0 < z ∧ z < 6 ∧ shift v z ∈ S u
    · exact ⟨u,hu1,hend,hin⟩
    · refine inside_face S hgap u v 6 (by decide) (by decide) hu1 hend
        (fun m hm hm' hmS => hin ⟨m,hm,hm',hmS⟩) ⟨7,by decide,le_rfl,?_⟩
      rwa [hreturn]
  obtain ⟨y,hy,hy',hZ⟩ := hspan
  obtain ⟨j,hj,hj',hE⟩ := ear_in_span S hgap 6 (by decide) v y hy hy' hZ
  refine ⟨i,shift v j,?_,⟨u,hui,hu1,hu7⟩,hE⟩
  change i ≠ shift (shift i 1) j
  rw [shift_add]
  intro h
  have eq0 : (0 : Fin 8) + i = Fin.ofNat 8 (1+j) + i := (zero_add i).trans h
  have hz := congrArg Fin.val (add_right_cancel eq0)
  change 0 = (1+j)%8 at hz
  omega

end Polygon

/-- Every minimum pattern has two distinct copies with a unique branching circle.
In each such copy that circle occurs in both adjacent copies as well. -/
theorem first_minimum_two_single_branch_copies (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ k ∈ ({i,j} : Finset (Fin 8)),
      ∃ x : Quotient p.circle,
        k ∈ classCopies p.circle (fun a => copyOf a.1) x ∧
        otherCopy k 0 ∈ classCopies p.circle (fun a => copyOf a.1) x ∧
        otherCopy k 6 ∈ classCopies p.circle (fun a => copyOf a.1) x ∧
        ∀ y : Quotient p.circle, k ∈ classCopies p.circle (fun a => copyOf a.1) y →
          2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x := by
  let S := classCopies p.circle (fun a => copyOf a.1)
  obtain ⟨i,j,hne,hi,hj⟩ := two_ears S (first_minimum_unique_gap_circle w p hp)
  refine ⟨i,j,hne,?_⟩
  intro k hk
  have he : Ear S k := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  obtain ⟨x,hx,h0,h6⟩ := he
  exact ⟨x,hx,h0,h6,first_minimum_only_branch_at_neighbors w p hp _ _ hx h0 h6⟩


section Propagation
private abbrev pos := Fin (2*4*(0+2))
private abbrev slot := FourierSlotOccurrence (Shapes (fun i => (w i).val))
private noncomputable abbrev copySupport {α : Type*} (r : Setoid α) (I : α → pos) (x : Quotient r) :=
  classCopies r (fun a => copyOf (I a)) x

private theorem mem_copySupport {α : Type*} (r : Setoid α) (I : α → pos) (a : α) :
    copyOf (I a) ∈ copySupport r I (Quotient.mk r a) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,rfl,rfl⟩

private theorem only_other {S : Finset Copy} {i j k : Copy} (hc : S.card ≤ 2)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : j ≠ i) (hik : k ≠ i) : j = k := by
  by_contra hne
  exact (Nat.not_lt_of_ge hc) (Finset.two_lt_card_iff.mpr ⟨i,j,k,hi,hj,hk,hij.symm,hik.symm,hne⟩)

private abbrev slotRow (a : slot w) : Quotient p.square := Quotient.mk _ ⟨a.1.1,a.1.2.1⟩
private abbrev slotCircle (a : slot w) : Quotient p.circle := Quotient.mk _ ⟨a.1.1,a.1.2.2⟩

/-- Two occurrences in one copy share a row, or they share a column appearing
in at most two copies. This adjacency allows the two trees in a copy to meet. -/
def firstRegularSlotStep (a b : FourierSlotOccurrence (Shapes (fun i => (w i).val))) : Prop :=
  copyOf a.1.1 = copyOf b.1.1 ∧ (slotRow w p a = slotRow w p b ∨
    slotCircle w p a = slotCircle w p b ∧ (copySupport p.circle Sigma.fst (slotCircle w p a)).card ≤ 2)

include hp in
/-- Across each regular step, slots paired outside their copy have the same destination copy. -/
theorem first_external_mate_step (W : OverlapWickWitness p) {a b : slot w}
    (h : firstRegularSlotStep w p a b)
    (ha : copyOf (W.mate a).1.1 ≠ copyOf a.1.1) (hb : copyOf (W.mate b).1.1 ≠ copyOf b.1.1) :
    copyOf (W.mate a).1.1 = copyOf (W.mate b).1.1 := by
  obtain ⟨hc,he | ⟨he,hr⟩⟩ := h
  · have hA := mem_copySupport p.square Sigma.fst (⟨(W.mate a).1.1,(W.mate a).1.2.1⟩ : SquareOccurrence _)
    have hB := mem_copySupport p.square Sigma.fst (⟨(W.mate b).1.1,(W.mate b).1.2.1⟩ : SquareOccurrence _)
    rw [W.mate_square_class] at hA hB
    change _ ∈ copySupport _ _ (slotRow w p b) at hB
    rw [←he] at hB
    exact only_other ((first_minimum_copy_budget w p hp).1 _) (mem_copySupport p.square Sigma.fst _) hA hB ha (hc ▸ hb)
  · have hA := mem_copySupport p.circle Sigma.fst (⟨(W.mate a).1.1,(W.mate a).1.2.2⟩ : CircleOccurrence _)
    have hB := mem_copySupport p.circle Sigma.fst (⟨(W.mate b).1.1,(W.mate b).1.2.2⟩ : CircleOccurrence _)
    rw [W.mate_circle_class] at hA hB
    change _ ∈ copySupport _ _ (slotCircle w p b) at hB
    rw [←he] at hB
    exact only_other hr (mem_copySupport p.circle Sigma.fst _) hA hB ha (hc ▸ hb)

include hp in
/-- Each connected component of externally paired slots, joined through rows
and through columns of at most two copies, has a single destination copy. -/
theorem first_external_mate_path (W : OverlapWickWitness p) {a b : slot w}
    (path : Relation.ReflTransGen (fun u v : slot w => firstRegularSlotStep w p u v ∧
      copyOf (W.mate u).1.1 ≠ copyOf u.1.1 ∧ copyOf (W.mate v).1.1 ≠ copyOf v.1.1) a b) :
    copyOf (W.mate a).1.1 = copyOf (W.mate b).1.1 := by
  induction path with
  | refl => rfl
  | tail _ edge IH => exact IH.trans (first_external_mate_step w p hp W edge.1 edge.2.1 edge.2.2)


open CactusSeparatorProof

private abbrev TreeShape (k : pos) := Shapes (fun i => (w i).val) k
private abbrev treeSlot (k : pos) (s : Fin (TreeShape w k).squares) (c : Fin (TreeShape w k).circles)
    (l : Fin ((TreeShape w k).index s c)) : slot w := ⟨⟨k,s,c⟩,l⟩

include hp in
/-- In a tree of a single-branch copy, if every Wick mate leaves the copy then
all its slots go to the same other copy. The cactus separator excludes a
change of partner through just one column. -/
theorem first_single_branch_tree_destination (W : OverlapWickWitness p) (k : pos)
    (x : Quotient p.circle)
    (hbranch : ∀ y : Quotient p.circle, copyOf k ∈ copySupport p.circle Sigma.fst y →
      2 < (copySupport p.circle Sigma.fst y).card → y = x)
    (hout : ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 ≠ copyOf k) :
    ∃ j : Fin 8, j ≠ copyOf k ∧ ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = j := by
  let T := TreeShape w k
  let dest := fun s c l => copyOf (W.mate (treeSlot w k s c l)).1.1
  have seed (s : Fin T.squares) := Cactus.encode_square_not_isolated ((w k).val) s
  let atRow (s : Fin T.squares) := dest s (seed s).choose ⟨0,Nat.pos_of_ne_zero (seed s).choose_spec⟩
  have rowEq (s : Fin T.squares) (c : Fin T.circles) (l : Fin (T.index s c)) : dest s c l = atRow s := by
    refine first_external_mate_step w p hp W (a := treeSlot w k s c l)
      (b := treeSlot w k s (seed s).choose ⟨0,Nat.pos_of_ne_zero (seed s).choose_spec⟩) ?_ (hout _ _ _) (hout _ _ _)
    exact ⟨rfl,Or.inl rfl⟩
  let r := encodedRootRow (fun i => (w i).val) k
  let col := fun (s : Fin T.squares) (_ : Fin T.circles) => decide (atRow s = atRow r)
  refine ⟨atRow r,hout _ _ _,?_⟩
  intro s c l
  change dest s c l = atRow r
  rw [rowEq]
  by_contra hne
  have hsep := CactusSeparatorProof.cactus_two_color_separator ((w k).val) col ⟨r,(seed r).choose,s,c,
    Nat.pos_of_ne_zero (seed r).choose_spec,(Nat.zero_le l.val).trans_lt l.isLt,by simp [col,hne]⟩
  have hr (u : Fin T.squares) : ¬SquareMixed T col u := fun ⟨_,_,_,_,h⟩ => h rfl
  have hr0 : (Finset.univ.filter (SquareMixed T col)).card = 0 := by simp [hr]
  have hpin (v : Fin T.circles) (hv : CircleMixed T col v) : Quotient.mk p.circle ⟨k,v⟩ = x := by
    apply hbranch _ (mem_copySupport p.circle Sigma.fst ⟨k,v⟩)
    by_contra! hsmall
    obtain ⟨s,u,hs,hu,hh⟩ := hv
    have he := first_external_mate_step w p hp W
      (a := treeSlot w k s v ⟨0,hs⟩) (b := treeSlot w k u v ⟨0,hu⟩)
      ⟨rfl,Or.inr ⟨rfl,hsmall⟩⟩ (hout _ _ _) (hout _ _ _)
    change dest s v ⟨0,hs⟩ = dest u v ⟨0,hu⟩ at he
    rw [rowEq,rowEq] at he
    exact hh (by simp only [col,he])
  have hc1 : (Finset.univ.filter (CircleMixed T col)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply p.circle_injective k a b
    exact Quotient.exact ((hpin a (Finset.mem_filter.mp ha).2).trans (hpin b (Finset.mem_filter.mp hb).2).symm)
  change 2 * (Finset.univ.filter (SquareMixed T col)).card + (Finset.univ.filter (CircleMixed T col)).card ≥ 2 at hsep
  omega

include hp in
/-- At least two copies have the following dichotomy in each of their two
trees. Either the Wick matching contains a within-copy contraction or the
entire tree is paired into one external copy. -/
theorem first_minimum_two_confined_copies (W : OverlapWickWitness p) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ k : pos, copyOf k ∈ ({i,j} : Finset (Fin 8)) →
      (∃ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = copyOf k) ∨
      ∃ v : Fin 8, v ≠ copyOf k ∧ ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = v := by
  obtain ⟨i,j,hne,hij⟩ := first_minimum_two_single_branch_copies w p hp
  refine ⟨i,j,hne,?_⟩
  intro k hk
  by_cases h : ∃ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = copyOf k
  · exact Or.inl h
  obtain ⟨x,_,_,_,hx⟩ := hij _ hk
  exact Or.inr (first_single_branch_tree_destination w p hp W k x hx (fun s c l he => h ⟨s,c,l,he⟩))


include hp in
/-- When the two trees of every copy have disjoint rows, at least four trees
(two whole copies) each send all Wick slots to a single external copy. -/
theorem first_row_disjoint_two_confined_copies (W : OverlapWickWitness p)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ k : pos, copyOf k ∈ ({i,j} : Finset (Fin 8)) →
      ∃ v : Fin 8, v ≠ copyOf k ∧ ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = v := by
  obtain ⟨i,j,hne,hij⟩ := first_minimum_two_confined_copies w p hp W
  refine ⟨i,j,hne,?_⟩
  intro k hk
  rcases hij k hk with ⟨s,c,l,he⟩ | h
  · let a := treeSlot w k s c l
    exact ((W.mate_block_ne a) (hrow _ _ (Quotient.exact (W.mate_square_class a)) he)).elim
  · exact h

section Shared
open HorizontalChainMoments
open private localRow mapRow mapRow_block circleMap_block from graph.polynomial.horizontal.chain
open private circle_same_block from roadmap.critical_first_copy_orientation

/-- If the rows of the two trees in a copy are disjoint, its nonbacktracking
collision supplies a second shared column in addition to the trace seam.
At least one is distinct from any prescribed exceptional circle. -/
private theorem row_disjoint_common_circle (i : Fin 8) (z : Quotient p.circle)
    (hr : ∀ a b, p.square.r a b → copyOf a.1 = i → copyOf b.1 = i → a.1 = b.1)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    ∃ a b : CircleOccurrence (Shapes (fun i => (w i).val)), copyOf a.1 = i ∧ copyOf b.1 = i ∧
      a.1 ≠ b.1 ∧ p.circle.r a b ∧ Quotient.mk p.circle a ≠ z := by
  let ts := fun k => (w k).val
  let flip := alternatingFlip 4
  let A : pos := finProdFinEquiv (i,if flip i then (0 : Fin 2).rev else 0)
  let B : pos := finProdFinEquiv (i,if flip i then (1 : Fin 2).rev else 1)
  have hA : copyOf A = i := by simp [A,copyOf]
  have hB : copyOf B = i := by simp [B,copyOf]
  have hAB : A ≠ B := by
    intro h
    have he := congrArg Prod.snd (finProdFinEquiv.injective h)
    cases hflip : flip i <;> simp [hflip] at he
  have hsec := (Finset.mem_filter.mp hp).2.2.2.1 i
  have hnon := hsec.2
  simp only [Bool.false_eq_true,ite_false] at hnon
  rcases hnon.1 with ⟨j,a,b,hab⟩ | ⟨j,a,b,hab,hne⟩
  · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    let u := mapRow ts flip i ⟨0,a⟩
    let v := mapRow ts flip i ⟨(0 : Fin (0+1)).succ,b⟩
    have hu : u.1 = A := mapRow_block ..
    have hv : v.1 = B := mapRow_block ..
    exact (hAB (hu.symm.trans ((hr u v hab (hu ▸ hA) (hv ▸ hB)).trans hv))).elim
  · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    simp only [ne_eq, not_true_eq_false, false_or] at hne
    let E := horizontalCopyCircleEquiv ts flip
    let u := E ⟨i,⟨0,a⟩⟩
    let v := E ⟨i,⟨(0 : Fin (0+1)).succ,b⟩⟩
    let u0 := E ⟨i,⟨0,(horizontalSourceShape ts flip i).toShape.right⟩⟩
    let v0 := E ⟨i,⟨(0 : Fin (0+1)).succ,(horizontalTailShapes ts flip i 0).toShape.left⟩⟩
    have hu : u.1 = A := circleMap_block ts flip i _
    have hv : v.1 = B := circleMap_block ts flip i _
    have hu0 : u0.1 = A := circleMap_block ts flip i _
    have hv0 : v0.1 = B := circleMap_block ts flip i _
    have hcross : p.circle.r u v := hab
    have hcross0 : p.circle.r u0 v0 := hsec.1.2
    by_cases h : Quotient.mk p.circle u = z
    · refine ⟨u0,v0,hu0 ▸ hA,hv0 ▸ hB,fun he => hAB (hu0.symm.trans (he.trans hv0)),hcross0,?_⟩
      intro hz
      have huu := circle_same_block p u u0 (hu.trans hu0.symm) (Quotient.exact (h.trans hz.symm))
      have hvv := circle_same_block p v v0 (hv.trans hv0.symm) (p.circle.trans (p.circle.symm (huu ▸ hcross)) hcross0)
      have hinj {l r : HorizontalCopyCircle ts flip i} (he : E ⟨i,l⟩ = E ⟨i,r⟩) : l = r :=
        eq_of_heq (Sigma.mk.inj (E.injective he)).2
      rcases hne with h | h
      · exact h (eq_of_heq (Sigma.mk.inj (hinj huu)).2)
      · exact h (eq_of_heq (Sigma.mk.inj (hinj hvv)).2)
    · exact ⟨u,v,hu ▸ hA,hv ▸ hB,fun he => hAB (hu.symm.trans (he.trans hv)),hcross,h⟩


private theorem two_blocks_exhaust {u v k : pos} (huv : copyOf u = copyOf v)
    (huk : copyOf u = copyOf k) (hne : u ≠ v) : k = u ∨ k = v := by
  let t (j : pos) : Fin 2 := (finProdFinEquiv.symm j).2
  have he {a b : pos} (hc : copyOf a = copyOf b) (ht : (t a).val = (t b).val) : a = b :=
    finProdFinEquiv.symm.injective (Prod.ext hc (Fin.ext ht))
  have hab : (t u).val ≠ (t v).val := fun h => hne (he huv h)
  by_cases hk : (t k).val = (t u).val
  · exact Or.inl (he huk.symm hk)
  · exact Or.inr (he (huk.symm.trans huv) (by
      have := (t u).isLt; have := (t v).isLt; have := (t k).isLt; omega))

/-- At least two copies are either internally row-colliding, or paired whole
into one external copy. The same destination works for both trees of the copy. -/
theorem first_minimum_two_marked_copy_partners (W : OverlapWickWitness p)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)),
      ∃ x : Quotient p.circle,
        (∀ y, e ∈ classCopies p.circle (fun a => copyOf a.1) y →
          2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x) ∧
      ((∃ a b : SquareOccurrence (Shapes (fun i => (w i).val)), p.square.r a b ∧ copyOf a.1 = e ∧
        copyOf b.1 = e ∧ a.1 ≠ b.1) ∨
      ∃ v : Fin 8, v ≠ e ∧ ∀ k : pos, copyOf k = e → ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = v) := by
  obtain ⟨i,j,hne,hij⟩ := first_minimum_two_single_branch_copies w p hp
  refine ⟨i,j,hne,?_⟩
  intro e he
  obtain ⟨x,_,_,_,hx⟩ := hij e he
  refine ⟨x,hx,?_⟩
  by_cases h : ∃ a b : SquareOccurrence (Shapes (fun i => (w i).val)),
    p.square.r a b ∧ copyOf a.1 = e ∧ copyOf b.1 = e ∧ a.1 ≠ b.1
  · exact Or.inl h
  right
  have hr (a b : SquareOccurrence (Shapes (fun i => (w i).val))) (hab : p.square.r a b)
      (ha : copyOf a.1 = e) (hb : copyOf b.1 = e) : a.1 = b.1 := by
    by_contra hn
    exact h ⟨a,b,hab,ha,hb,hn⟩
  have hout (k : pos) (hk : copyOf k = e) (s c l) :
      copyOf (W.mate (treeSlot w k s c l)).1.1 ≠ copyOf k := by
    intro heq
    let a := treeSlot w k s c l
    exact (W.mate_block_ne a) (hr _ _ (Quotient.exact (W.mate_square_class a)) (heq.trans hk) hk)
  obtain ⟨⟨k,c⟩,⟨k',c'⟩,hk,hk',hkk,hrel,haway⟩ := row_disjoint_common_circle w p e x hr hp
  change copyOf k = e at hk
  change copyOf k' = e at hk'
  change k ≠ k' at hkk
  have hreg : (copySupport p.circle Sigma.fst (Quotient.mk p.circle ⟨k,c⟩)).card ≤ 2 := by
    by_contra! hbig
    exact haway (hx _ (hk ▸ mem_copySupport p.circle Sigma.fst ⟨k,c⟩) hbig)
  obtain ⟨v,hv,hd⟩ := first_single_branch_tree_destination w p hp W k x (hk ▸ hx) (hout k hk)
  obtain ⟨v',_,hd'⟩ := first_single_branch_tree_destination w p hp W k' x (hk' ▸ hx) (hout k' hk')
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w k).val c
  obtain ⟨t,ht⟩ := Cactus.encode_circle_not_isolated (w k').val c'
  let l : Fin ((TreeShape w k).index s c) := ⟨0,Nat.pos_of_ne_zero hs⟩
  let l' : Fin ((TreeShape w k').index t c') := ⟨0,Nat.pos_of_ne_zero ht⟩
  have hvv : v = v' := (hd s c l).symm.trans ((first_external_mate_step w p hp W
    (a := treeSlot w k s c l) (b := treeSlot w k' t c' l')
    ⟨hk.trans hk'.symm,Or.inr ⟨Quotient.sound hrel,hreg⟩⟩ (hout k hk _ _ _) (hout k' hk' _ _ _)).trans (hd' t c' l'))
  refine ⟨v,hk ▸ hv,?_⟩
  intro m hm
  rcases two_blocks_exhaust (hk.trans hk'.symm) (hk.trans hm.symm) hkk with rfl | rfl
  · exact hd
  · exact hvv ▸ hd'

/-- At least two copies are either internally row-colliding, or paired whole
into one external copy. The same destination works for both trees of the copy. -/
theorem first_minimum_two_copy_partners (W : OverlapWickWitness p)
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)),
      (∃ a b : SquareOccurrence (Shapes (fun i => (w i).val)), p.square.r a b ∧ copyOf a.1 = e ∧
        copyOf b.1 = e ∧ a.1 ≠ b.1) ∨
      ∃ v : Fin 8, v ≠ e ∧ ∀ k : pos, copyOf k = e → ∀ s c l, copyOf (W.mate (treeSlot w k s c l)).1.1 = v := by
  obtain ⟨i,j,hne,h⟩ := first_minimum_two_marked_copy_partners w p W hp
  refine ⟨i,j,hne,fun e he => ?_⟩
  obtain ⟨_,_,hcase⟩ := h e he
  exact hcase

/-- The total tree cost in one of the eight copies. -/
def firstCopyCost (ts : Fin (2*4*(0+2)) → DerivationTree) (e : Fin 8) : ℕ :=
  ∑ k, if copyOf k = e then (ts k).cost else 0

private noncomputable def copySlots (e : Fin 8) : Finset (slot w) :=
  Finset.univ.filter fun a => copyOf a.1.1 = e

private theorem copySlots_card (e : Fin 8) :
    (copySlots w e).card = 4 * firstCopyCost (fun i => (w i).val) e := by
  simp only [copySlots,Finset.card_filter,Fintype.sum_sigma,Fintype.sum_prod_type,firstCopyCost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : copyOf k = e
  · simp only [he,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
    change (∑ s : Fin (Cactus.encode (w k).val).toShape.squares, ∑ c : Fin (Cactus.encode (w k).val).toShape.circles,
      (Cactus.encode (w k).val).toShape.index s c) = 4 * (w k).val.cost
    simp only [FramedShape.toShape_squares,Cactus.encode_row_sum,Finset.sum_const,smul_eq_mul]
    rw [Nat.mul_comm 4]
    congr 1
    calc _ = (Cactus.encode (w k).val).toShape.squares := by
            convert Finset.card_fin (Cactus.encode (w k).val).toShape.squares using 1
            congr 2
          _ = _ := Cactus.encode_squares _
  · simp [he]

/-- Slots of the destination available to all copies other than the source. -/
noncomputable def firstCopyRemainder (W : OverlapWickWitness p) (e v : Fin 8) : Finset (slot w) :=
  (copySlots w v).filter (fun a => copyOf (W.mate a).1.1 ≠ e)

private theorem remainder_eq_sdiff (W : OverlapWickWitness p) (e v : Fin 8) :
    firstCopyRemainder w p W e v = copySlots w v \ (copySlots w e).image W.mate := by
  ext a
  simp only [firstCopyRemainder,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · intro hm
    exact ⟨W.mate a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,W.mate_involutive a⟩
  · rintro ⟨s,hs,rfl⟩
    rw [W.mate_involutive s]
    exact (Finset.mem_filter.mp hs).2

private theorem mate_image_subset (W : OverlapWickWitness p) (e v : Fin 8)
    (h : ∀ a : slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    (copySlots w e).image W.mate ⊆ copySlots w v := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a (Finset.mem_filter.mp ha).2⟩

/-- Exactly four times the excess target cost is left to pair outside the
source. This counts original labeled Fourier slots. -/
theorem first_copy_remainder_card (W : OverlapWickWitness p) (e v : Fin 8)
    (h : ∀ a : slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    (firstCopyRemainder w p W e v).card =
      4*(firstCopyCost (fun i => (w i).val) v - firstCopyCost (fun i => (w i).val) e) := by
  rw [remainder_eq_sdiff,Finset.card_sdiff_of_subset (mate_image_subset w p W e v h),
    Finset.card_image_of_injective _ W.mate.injective,copySlots_card,copySlots_card,Nat.mul_sub]

/-- A whole-copy destination has at least the source cost. At equal cost the
Wick involution pairs the two copies onto each other. -/
theorem first_copy_destination_cost (W : OverlapWickWitness p) (e v : Fin 8)
    (h : ∀ a : slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    firstCopyCost (fun i => (w i).val) e ≤ firstCopyCost (fun i => (w i).val) v ∧
    (firstCopyCost (fun i => (w i).val) e = firstCopyCost (fun i => (w i).val) v →
      ∀ b : slot w, copyOf b.1.1 = v → copyOf (W.mate b).1.1 = e) := by
  have hc := Finset.card_le_card (mate_image_subset w p W e v h)
  rw [Finset.card_image_of_injective _ W.mate.injective,copySlots_card,copySlots_card] at hc
  refine ⟨by omega,?_⟩
  intro he b hb
  have hr := first_copy_remainder_card w p W e v h
  rw [he,Nat.sub_self,mul_zero,Finset.card_eq_zero] at hr
  by_contra hn
  have hmem : b ∈ firstCopyRemainder w p W e v :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hn⟩
  simp [hr] at hmem

/-- Across all overlap patterns and witnesses on a fixed word, the set of
unmatched target slots has at most this many possible values. -/
theorem first_copy_remainder_choices (e v : Fin 8) :
    (Finset.univ.filter fun D : Finset (slot w) =>
      ∃ (q : TraceOverlapPattern (Shapes (fun i => (w i).val))) (W : OverlapWickWitness q),
        (∀ a : slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) ∧
        D = firstCopyRemainder w q W e v).card ≤
      (4*firstCopyCost (fun i => (w i).val) v).choose
        (4*(firstCopyCost (fun i => (w i).val) v - firstCopyCost (fun i => (w i).val) e)) := by
  rw [←copySlots_card w v,←Finset.card_powersetCard]
  apply Finset.card_le_card
  intro D hD
  obtain ⟨q,W,hs,rfl⟩ := (Finset.mem_filter.mp hD).2
  exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,first_copy_remainder_card w q W e v hs⟩

/-- The unmatched slots account exactly for the difference of the two copy
multiplicities at every physical row-column class. -/
theorem first_copy_coordinate_balance (W : OverlapWickWitness p) (e v : Fin 8)
    (h : ∀ a : slot w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) (z : OverlapCoordinate p) :
    ((copySlots w e).filter (fun a => overlapCoordinateOf p a.1 = z)).card +
      ((firstCopyRemainder w p W e v).filter (fun a => overlapCoordinateOf p a.1 = z)).card =
      ((copySlots w v).filter (fun a => overlapCoordinateOf p a.1 = z)).card := by
  let A := copySlots w e
  let B := copySlots w v
  let F := fun a : slot w => overlapCoordinateOf p a.1 = z
  have heq : (A.filter F).image W.mate = (A.image W.mate).filter F := by
    ext b
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨ha,hz⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,(W.mate_coordinate a).trans hz⟩
    · rintro ⟨⟨a,ha,rfl⟩,hz⟩
      exact ⟨a,⟨ha,(W.mate_coordinate a).symm.trans hz⟩,rfl⟩
  rw [remainder_eq_sdiff]
  change (A.filter F).card + ((B \ A.image W.mate).filter F).card = (B.filter F).card
  have hfilter : (B \ A.image W.mate).filter F = B.filter F \ (A.image W.mate).filter F := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [←Finset.card_image_of_injective (A.filter F) W.mate.injective,heq,hfilter,
    Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (mate_image_subset w p W e v h))]
  have := Finset.card_le_card (Finset.filter_subset_filter F (mate_image_subset w p W e v h))
  dsimp only [A,B] at *
  omega

end Shared

end Propagation
end EllipsoidFitting.Roadmap.ShortCollision
