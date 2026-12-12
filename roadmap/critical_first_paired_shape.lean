import roadmap.critical_first_paired_trees
import roadmap.critical_first_minimum_orbits

/-! # Recovering a reciprocal partner's tree shape from a masked copy

Within its two source trees, name a column by the set of its original column
occurrences. Retain the rows sent to one destination tree and the names
incident to those rows. Their weighted incidence matrix is the destination
tree's actual encoded bipartite shape up to row and column permutations.

The induced-shape section constructs the two permutations. The source-code
section counts pairs of reconstructed shapes, and the orbit-mass section
sums all proper target trees realizing the codes. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private rowMateTree from roadmap.critical_first_paired_trees

private abbrev Pos := Fin (2*4*(0+2))
private abbrev pairBlock (e : Fin 8) (i : Fin 2) : Pos := finProdFinEquiv (e,i)
private abbrev LocalRows (ts : Fin 2 → DerivationTree) := SquareOccurrence (Shapes ts)
private abbrev LocalCols (ts : Fin 2 → DerivationTree) := CircleOccurrence (Shapes ts)

/-- Use only the equivalence relation on columns within the two source trees
to assign names to their columns. -/
noncomputable def firstLocalColumnName (ts : Fin 2 → DerivationTree) (R : LocalCols ts → LocalCols ts → Prop)
    (a : LocalCols ts) : Finset (LocalCols ts) :=
  Finset.univ.filter fun z => R z a

/-- Column names present in the submatrix on the retained source rows. -/
noncomputable def firstInducedColumnNames (ts : Fin 2 → DerivationTree) (R : LocalCols ts → LocalCols ts → Prop)
    (A : Finset (LocalRows ts)) : Finset (Finset (LocalCols ts)) :=
  A.biUnion fun a => (Finset.univ.filter (fun c => 0 < (Shapes ts a.1).index a.2 c)).image
    (fun c => firstLocalColumnName ts R ⟨a.1,c⟩)

/-- Matrix entry between an original source row and a named column. -/
noncomputable def firstInducedIndex (ts : Fin 2 → DerivationTree) (R : LocalCols ts → LocalCols ts → Prop)
    (a : LocalRows ts) (x : Finset (LocalCols ts)) : ℕ :=
  ∑ c, if firstLocalColumnName ts R ⟨a.1,c⟩ = x then (Shapes ts a.1).index a.2 c else 0

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev trees := fun i => (w i).val
private abbrev T := Shapes (trees w)
private abbrev slots := FourierSlotOccurrence (T w)
private abbrev atSlot (k : Pos) (s : Fin (T w k).squares) (c : Fin (T w k).circles)
    (l : Fin ((T w k).index s c)) : slots w := ⟨⟨k,s,c⟩,l⟩

/-- The two trees visible to a source copy without the rest of the word. -/
abbrev firstSourceTrees (e : Fin 8) := fun i : Fin 2 => (w (pairBlock e i)).val

private abbrev liftRow (e : Fin 8) (a : LocalRows (firstSourceTrees w e)) : SquareOccurrence (T w) :=
  ⟨pairBlock e a.1,a.2⟩
private abbrev liftCol (e : Fin 8) (a : LocalCols (firstSourceTrees w e)) : CircleOccurrence (T w) :=
  ⟨pairBlock e a.1,a.2⟩

private theorem liftRow_inj (e : Fin 8) : Function.Injective (liftRow w e) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ h
  obtain rfl : u = v := congrArg Prod.snd (finProdFinEquiv.injective (congrArg Sigma.fst h))
  exact congrArg (Sigma.mk u) (eq_of_heq (Sigma.mk.inj h).2)

private theorem liftRow_surj (e : Fin 8) (a : SquareOccurrence (T w)) (ha : copyOf a.1 = e) :
    ∃ x, liftRow w e x = a := by
  rcases a with ⟨k,s⟩
  obtain ⟨⟨u,i⟩,rfl⟩ := finProdFinEquiv.surjective k
  change copyOf (finProdFinEquiv (u,i) : Pos) = e at ha
  simp only [copyOf,Equiv.symm_apply_apply] at ha
  subst e
  exact ⟨⟨i,s⟩,rfl⟩

variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)

section InducedShape
/-! ## Incidence matrix of the masked source -/

/-- Column relation seen within just the designated source copy. -/
def firstLocalColumnRel (e : Fin 8) (a b : LocalCols (firstSourceTrees w e)) : Prop :=
  p.circle.r (liftCol w e a) (liftCol w e b)

private noncomputable def projectedName (e : Fin 8) (a : CircleOccurrence (T w)) :=
  Finset.univ.filter (fun z : LocalCols (firstSourceTrees w e) => p.circle.r (liftCol w e z) a)

private theorem name_eq (e : Fin 8) (a : LocalCols (firstSourceTrees w e)) (b : CircleOccurrence (T w)) :
    firstLocalColumnName _ (firstLocalColumnRel w p e) a = projectedName w p e b ↔
      p.circle.r (liftCol w e a) b := by
  constructor
  · intro h
    have hm : a ∈ firstLocalColumnName _ (firstLocalColumnRel w p e) a := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,p.circle.refl _⟩
    exact (Finset.mem_filter.mp (h ▸ hm : a ∈ projectedName w p e b)).2
  · intro h
    ext c
    exact ⟨fun hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.circle.trans (Finset.mem_filter.mp hc).2 h⟩,
      fun hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.circle.trans (Finset.mem_filter.mp hc).2 (p.circle.symm h)⟩⟩

private noncomputable def mateRow (a : SquareOccurrence (T w)) : SquareOccurrence (T w) :=
  let h := Cactus.encode_square_not_isolated (w a.1).val a.2
  let b := W.mate (atSlot w a.1 a.2 h.choose ⟨0,Nat.pos_of_ne_zero h.choose_spec⟩)
  ⟨b.1.1,b.1.2.1⟩

private theorem mateRow_props (a : SquareOccurrence (T w)) :
    mateRow w p W a ≠ a ∧ p.square.r a (mateRow w p W a) := by
  let h := Cactus.encode_square_not_isolated (w a.1).val a.2
  let b := atSlot w a.1 a.2 h.choose ⟨0,Nat.pos_of_ne_zero h.choose_spec⟩
  exact ⟨fun he => W.mate_block_ne b (congrArg (fun z : SquareOccurrence (T w) => z.1) he),
    Quotient.exact (W.mate_square_class b).symm⟩

private theorem mateRow_at {e v : Fin 8} (send : ∀ a : slots w, copyOf a.1.1=e → copyOf (W.mate a).1.1=v)
    (a : SquareOccurrence (T w)) (ha : copyOf a.1=e) : copyOf (mateRow w p W a).1=v :=
  send _ ha

private theorem disjoint_rows_eq {e : Fin 8} (de : FirstCopyDisjointRows p e) (a b : SquareOccurrence (T w))
    (h : p.square.r a b) (ha : copyOf a.1=e) (hb : copyOf b.1=e) : a=b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  obtain rfl : i=j := de _ _ h ha hb
  exact congrArg (Sigma.mk i) (p.square_injective i _ _ h)

private theorem mateRow_inv_on {e v : Fin 8} (de : FirstCopyDisjointRows p e)
    (send : ∀ a : slots w, copyOf a.1.1=e → copyOf (W.mate a).1.1=v)
    (back : ∀ a : slots w, copyOf a.1.1=v → copyOf (W.mate a).1.1=e)
    (a : SquareOccurrence (T w)) (ha : copyOf a.1=e) : mateRow w p W (mateRow w p W a)=a :=
  disjoint_rows_eq w p de _ a (p.square.symm (p.square.trans (mateRow_props w p W a).2
    (mateRow_props w p W _).2)) (mateRow_at w p W back _ (mateRow_at w p W send a ha)) ha

/-- Local rows selected by the linear mask for one of the destination's two trees. -/
noncomputable def firstPairedSourceRows (e v : Fin 8) (b : Bool) : Finset (LocalRows (firstSourceTrees w e)) :=
  Finset.univ.filter fun a => firstPairedTreeMask w p W v (liftRow w e a).1 (liftRow w e a).2 = b

private abbrev dest (v : Fin 8) (b : Bool) := if b then copyFirstTree v else copySecondTree v

private theorem dest_ne {v : Fin 8} {a b : Bool} (h : dest v a = dest v b) : a = b := by
  have hne : copyFirstTree v ≠ copySecondTree v := by
    intro he
    exact (by decide : (0:Fin 2) ≠ 1) (congrArg Prod.snd (finProdFinEquiv.injective he))
  cases a <;> cases b <;> simp_all [dest,eq_comm]

private theorem mateRow_tree (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (a : LocalRows (firstSourceTrees w e)) :
    (mateRow w p W (liftRow w e a)).1 =
      dest v (firstPairedTreeMask w p W v (liftRow w e a).1 (liftRow w e a).2) := by
  have h := Cactus.encode_square_not_isolated (w (pairBlock e a.1)).val a.2
  exact (first_paired_tree_masks_cover_on w p W hp e v de dv send).2 _ (by simp [copyOf]) a.2 h.choose _

private theorem row_correspondence (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) (b : Bool) :
    ∃ E : (firstPairedSourceRows w p W e v b : Type) ≃ Fin (T w (dest v b)).squares,
      ∀ x, p.square.r (liftRow w e x.val) ⟨dest v b,E x⟩ := by
  let A := firstPairedSourceRows w p W e v b
  let j := dest v b
  let mate := mateRow w p W
  have block (x : A) : (mate (liftRow w e x.val)).1 = j :=
    (mateRow_tree w p W hp e v de dv send x.val).trans (congrArg (fun h => dest v h) (Finset.mem_filter.mp x.property).2)
  have hmap (x : A) : ∃ s : Fin (T w j).squares, (⟨j,s⟩ : SquareOccurrence (T w)) = mate (liftRow w e x.val) := by
    rcases h : mate (liftRow w e x.val) with ⟨k,s⟩
    have he := block x
    rw [h] at he
    change k = j at he
    exact ⟨he ▸ s,by subst k; rfl⟩
  let F (x : A) := (hmap x).choose
  have hF (x : A) : (⟨j,F x⟩ : SquareOccurrence (T w)) = mate (liftRow w e x.val) := (hmap x).choose_spec
  have inj : Function.Injective F := by
    intro x y he
    have eq := (hF x).symm.trans ((congrArg (Sigma.mk j) he).trans (hF y))
    have hx := mateRow_inv_on w p W de send back (liftRow w e x.val) (by simp [pairBlock,copyOf])
    have hy := mateRow_inv_on w p W de send back (liftRow w e y.val) (by simp [pairBlock,copyOf])
    exact Subtype.ext (liftRow_inj w e (hx.symm.trans ((congrArg mate eq).trans hy)))
  have onto : Function.Surjective F := by
    intro s
    let y : SquareOccurrence (T w) := ⟨j,s⟩
    have hy : copyOf j = v := by cases b <;> simp [j,dest,copyFirstTree,copySecondTree,copyOf]
    let h := Cactus.encode_square_not_isolated (w j).val s
    have hsrc : copyOf (mate y).1 = e := back (atSlot w j s h.choose ⟨0,Nat.pos_of_ne_zero h.choose_spec⟩) hy
    obtain ⟨x,hx⟩ := liftRow_surj w e (mate y) hsrc
    have hh : mate (liftRow w e x) = y := (congrArg mate hx).trans (mateRow_inv_on w p W dv back send y hy)
    have mem : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dest_ne ((mateRow_tree w p W hp e v de dv send x).symm.trans
      (congrArg (fun z : SquareOccurrence (T w) => z.1) hh))⟩
    refine ⟨⟨x,mem⟩,?_⟩
    exact eq_of_heq (Sigma.mk.inj ((hF ⟨x,mem⟩).trans hh)).2
  exact ⟨Equiv.ofBijective F ⟨inj,onto⟩,fun x => (hF x).symm ▸ (mateRow_props w p W (liftRow w e x.val)).2⟩


/-- The actual source row classes and column names reconstruct
the entire encoded weighted incidence matrix of the destination tree. The
two boundary columns are precisely the induced columns of total degree one,
so their order is the only boundary information still to choose. -/
theorem first_mutual_induced_shape_aligned_on (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (hev : e ≠ v)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) (b : Bool) :
    let A := firstPairedSourceRows w p W e v b
    let ts := firstSourceTrees w e
    let R := firstLocalColumnRel w p e
    let j := dest v b
    ∃ (rows : A ≃ Fin (T w j).squares) (cols : Fin (T w j).circles ≃ firstInducedColumnNames ts R A),
      (∀ x : A, p.square.r (liftRow w e x.val) ⟨j,rows x⟩) ∧
      (∀ c, (cols c).val = projectedName w p e ⟨j,c⟩) ∧
      (∀ (x : A) c, firstInducedIndex ts R x.val (cols c).val = (T w j).index (rows x) c) ∧
      ∀ c, (∑ x : A, firstInducedIndex ts R x.val (cols c).val) = 1 ↔ c = (T w j).left ∨ c = (T w j).right := by
  let A := firstPairedSourceRows w p W e v b
  let ts := firstSourceTrees w e
  let R := firstLocalColumnRel w p e
  let j := dest v b
  let U := firstInducedColumnNames ts R A
  let name := fun c : Fin (T w j).circles => projectedName w p e ⟨j,c⟩
  obtain ⟨E,hE⟩ := row_correspondence w p W hp e v de dv send back b
  have jne (a : LocalRows ts) : pairBlock e a.1 ≠ j := by
    intro h
    apply hev
    have hr : copyOf j = v := by cases b <;> simp [j,dest,copyOf,copyFirstTree,copySecondTree]
    exact (by simpa [copyOf] using (congrArg copyOf h).trans hr : e=v)
  have localE (x : A) : FirstCopyDisjointRows p (copyOf (pairBlock e x.val.1)) := by simpa [pairBlock,copyOf] using de
  have localV : FirstCopyDisjointRows p (copyOf j) := by cases b <;> simpa [j,dest,copyOf,copyFirstTree,copySecondTree] using dv
  have fwd (x : A) (c : Fin (Shapes ts x.val.1).circles) (hc : 0 < (Shapes ts x.val.1).index x.val.2 c) :
      ∃ d : Fin (T w j).circles, firstLocalColumnName ts R ⟨x.val.1,c⟩ = name d ∧
        (Shapes ts x.val.1).index x.val.2 c = (T w j).index (E x) d := by
    obtain ⟨d,hd,he⟩ := first_minimum_row_transport_on w p hp (localE x) localV (jne x.val) x.val.2 (E x) (hE x) c hc
    exact ⟨d,(name_eq w p e _ _).mpr hd,he⟩
  have rev (x : A) (d : Fin (T w j).circles) (hd : 0 < (T w j).index (E x) d) :
      ∃ c : Fin (Shapes ts x.val.1).circles, firstLocalColumnName ts R ⟨x.val.1,c⟩ = name d ∧
        (Shapes ts x.val.1).index x.val.2 c = (T w j).index (E x) d := by
    obtain ⟨c,hc,he⟩ := first_minimum_row_transport_on w p hp localV (localE x) (jne x.val).symm (E x) x.val.2 (p.square.symm (hE x)) d hd
    exact ⟨c,(name_eq w p e _ _).mpr (p.circle.symm hc),he.symm⟩
  have inhabitedName (d : Fin (T w j).circles) : ∃ (x : A) (c : Fin (Shapes ts x.val.1).circles),
      0 < (Shapes ts x.val.1).index x.val.2 c ∧ firstLocalColumnName ts R ⟨x.val.1,c⟩ = name d := by
    obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w j).val d
    obtain ⟨x,rfl⟩ := E.surjective s
    obtain ⟨c,hc,he⟩ := rev x d (Nat.pos_of_ne_zero hs)
    exact ⟨x,c,he ▸ Nat.pos_of_ne_zero hs,hc⟩
  have inj : Function.Injective name := by
    intro c d he
    obtain ⟨x,z,_,hz⟩ := inhabitedName c
    exact p.circle_injective j c d (p.circle.trans (p.circle.symm ((name_eq w p e _ _).mp hz))
      ((name_eq w p e _ _).mp (hz.trans he)))
  have mem (d : Fin (T w j).circles) : name d ∈ U := by
    obtain ⟨x,c,hc,he⟩ := inhabitedName d
    exact Finset.mem_biUnion.mpr ⟨x.val,x.property,Finset.mem_image.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,he⟩⟩
  let code (d : Fin (T w j).circles) : U := ⟨name d,mem d⟩
  have surj : Function.Surjective code := by
    rintro ⟨z,hz⟩
    obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨d,he,_⟩ := fwd ⟨a,ha⟩ c (Finset.mem_filter.mp hc).2
    exact ⟨d,Subtype.ext he.symm⟩
  let D := Equiv.ofBijective code ⟨fun _ _ h => inj (congrArg Subtype.val h),surj⟩
  have edge (x : A) (d : Fin (T w j).circles) : firstInducedIndex ts R x.val (name d) = (T w j).index (E x) d := by
    by_cases hx : 0 < (T w j).index (E x) d
    · obtain ⟨c,hc,hi⟩ := rev x d hx
      unfold firstInducedIndex
      rw [Finset.sum_eq_single c]
      · simpa only [hc,ite_true] using hi
      · intro a _ hne
        apply ite_eq_right_iff.mpr
        intro ha
        exact (hne (p.circle_injective _ a c (p.circle.trans ((name_eq w p e _ _).mp ha)
          (p.circle.symm ((name_eq w p e _ _).mp hc))))).elim
      · exact fun h => (h (Finset.mem_univ c)).elim
    · rw [show (T w j).index (E x) d = 0 by omega]
      apply Finset.sum_eq_zero
      intro c _
      apply ite_eq_right_iff.mpr
      intro hc
      by_contra hn
      obtain ⟨d',he,hi⟩ := fwd x c (Nat.pos_of_ne_zero hn)
      have hdd : d' = d := inj (he.symm.trans hc)
      exact hx (hdd ▸ hi ▸ Nat.pos_of_ne_zero hn)
  refine ⟨E,D,hE,fun _ => rfl,edge,fun d => ?_⟩
  change (∑ x : A, firstInducedIndex ts R x.val (name d)) = 1 ↔ _
  simp_rw [edge]
  rw [Equiv.sum_comp E (fun s => (T w j).index s d),encoded_circle_column_sum (trees w) j d]
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun he => (by decide : (2:ℕ) ≠ 1) he |>.elim,fun hb => (h hb).elim⟩



theorem first_mutual_induced_shape_aligned (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (hev : e ≠ v)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) (b : Bool) :
    let A := firstPairedSourceRows w p W e v b
    let ts := firstSourceTrees w e
    let R := firstLocalColumnRel w p e
    let j := dest v b
    ∃ (rows : A ≃ Fin (T w j).squares) (cols : Fin (T w j).circles ≃ firstInducedColumnNames ts R A),
      (∀ x : A, p.square.r (liftRow w e x.val) ⟨j,rows x⟩) ∧
      (∀ c, (cols c).val = projectedName w p e ⟨j,c⟩) ∧
      (∀ (x : A) c, firstInducedIndex ts R x.val (cols c).val = (T w j).index (rows x) c) ∧
      ∀ c, (∑ x : A, firstInducedIndex ts R x.val (cols c).val) = 1 ↔ c = (T w j).left ∨ c = (T w j).right :=
  first_mutual_induced_shape_aligned_on w p W hp e v (firstCopyDisjointRows_of_all hrow e) (firstCopyDisjointRows_of_all hrow v) hev send back b

/-- The local row mask and the internal source column relation reconstruct
the entire encoded weighted incidence matrix of the destination tree. The
two boundary columns are precisely the induced columns of total degree one,
so their order is the only boundary information still to choose. -/
theorem first_mutual_induced_shape (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (hev : e ≠ v)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) (b : Bool) :
    let A := firstPairedSourceRows w p W e v b
    let ts := firstSourceTrees w e
    let R := firstLocalColumnRel w p e
    let j := dest v b
    ∃ (rows : A ≃ Fin (T w j).squares) (cols : Fin (T w j).circles ≃ firstInducedColumnNames ts R A),
      (∀ (x : A) c, firstInducedIndex ts R x.val (cols c).val = (T w j).index (rows x) c) ∧
      ∀ c, (∑ x : A, firstInducedIndex ts R x.val (cols c).val) = 1 ↔ c = (T w j).left ∨ c = (T w j).right := by
  obtain ⟨rows,cols,_,_,he,hb⟩ := first_mutual_induced_shape_aligned w p W hp hrow e v hev send back b
  exact ⟨rows,cols,he,hb⟩

end InducedShape

section ShapeCodes
/-! ## Reconstructing both targets from one source code -/

private abbrev Addr (ts : Fin 2 → DerivationTree) :=
  Fin (Shapes ts 0).circles × Fin (Shapes ts 1).circles
private abbrev Masks (ts : Fin 2 → DerivationTree) :=
  (Fin (Shapes ts 0).squares → Bool) × (Fin (Shapes ts 1).squares → Bool)

private def seam (ts : Fin 2 → DerivationTree) : Addr ts :=
  ((Shapes ts 0).right,(Shapes ts 1).left)

/-- Within-copy column equivalence reconstructed from the trace seam and
one further pair of source column addresses. -/
def firstAddressColumnRel (ts : Fin 2 → DerivationTree) (z : Addr ts) (x y : LocalCols ts) : Prop :=
  x = y ∨ ∃ a ∈ ({seam ts,z} : Finset (Addr ts)),
    (x = ⟨0,a.1⟩ ∧ y = ⟨1,a.2⟩) ∨ (y = ⟨0,a.1⟩ ∧ x = ⟨1,a.2⟩)

private theorem address_complete (e : Fin 8) (z : Addr (firstSourceTrees w e))
    (hz : firstCopyColumnPairs p e = {firstCopySeam (trees w) e,z}) :
    firstLocalColumnRel w p e = firstAddressColumnRel (firstSourceTrees w e) z := by
  let ts := firstSourceTrees w e
  have cross (c : Fin (Shapes ts 0).circles) (d : Fin (Shapes ts 1).circles) :
      firstLocalColumnRel w p e ⟨0,c⟩ ⟨1,d⟩ ↔ (c,d) ∈ ({seam ts,z} : Finset (Addr ts)) := by
    change _ ↔ (c,d) ∈ ({firstCopySeam (trees w) e,z} : Finset (Addr ts))
    have he := congrArg (fun V => (c,d) ∈ V) hz
    exact ⟨fun h => he ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩ : (c,d) ∈ firstCopyColumnPairs p e),
      fun h => (Finset.mem_filter.mp (he.symm ▸ h : (c,d) ∈ firstCopyColumnPairs p e)).2⟩
  funext x y
  apply propext
  constructor
  · rintro h
    obtain ⟨i,c⟩ := x
    obtain ⟨j,d⟩ := y
    fin_cases i <;> fin_cases j
    · exact .inl (congrArg (Sigma.mk 0) (p.circle_injective _ _ _ h))
    · exact .inr ⟨(c,d),(cross c d).mp h,.inl ⟨rfl,rfl⟩⟩
    · exact .inr ⟨(d,c),(cross d c).mp (p.circle.symm h),.inr ⟨rfl,rfl⟩⟩
    · exact .inl (congrArg (Sigma.mk 1) (p.circle_injective _ _ _ h))
  · rintro (rfl | ⟨⟨c,d⟩,hm,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact p.circle.refl _
    · exact (cross c d).mpr hm
    · exact p.circle.symm ((cross c d).mpr hm)

private def maskAt (ts : Fin 2 → DerivationTree) (B : Masks ts) (i : Fin 2) :
    Fin (Shapes ts i).squares → Bool :=
  Fin.cases (motive := fun h => Fin (Shapes ts h).squares → Bool) B.1
    (fun j => Fin.cases (motive := fun l : Fin 1 => Fin (Shapes ts l.succ).squares → Bool)
      B.2 (fun k => k.elim0) j) i

/-- A pair of source row masks and a choice of side define the retained
rows for one destination tree. -/
noncomputable def firstLocalMaskRows (ts : Fin 2 → DerivationTree) (B : Masks ts) (b : Bool) :
    Finset (LocalRows ts) := Finset.univ.filter (fun a => maskAt ts B a.1 a.2 = b)

private theorem masks_rows (e v : Fin 8) (b : Bool) :
    firstPairedSourceRows w p W e v b = firstLocalMaskRows (firstSourceTrees w e)
      (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e)) b := by
  ext a
  rcases a with ⟨i,s⟩
  simp only [firstPairedSourceRows,firstLocalMaskRows,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases i <;> rfl

/-- Every input to reconstruction is a column address in each tree and a
member of the linear family of row masks. This list uses only the source. -/
noncomputable def firstMutualShapeCodes (e : Fin 8) :
    Finset (Addr (firstSourceTrees w e) × Masks (firstSourceTrees w e)) :=
  Finset.univ ×ˢ firstMutualTreeMasks w e

/-- Cubic bound in total source cost, or a linear bound after the internal
column address has been fixed, for the pair of reconstructed tree shapes. -/
theorem first_mutual_shape_codes_card (e : Fin 8) :
    (firstMutualShapeCodes w e).card ≤
      (2*(w (copyFirstTree e)).val.cost+1)*(2*(w (copySecondTree e)).val.cost+1)*
        (4+24*((w (copyFirstTree e)).val.cost+(w (copySecondTree e)).val.cost)) := by
  have hprod : (firstMutualShapeCodes w e).card = (Finset.univ : Finset (Addr (firstSourceTrees w e))).card *
      (firstMutualTreeMasks w e).card := Finset.card_product _ _
  rw [hprod,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.le_of_eq (congrArg₂ (·*·) (Cactus.encode_circles _) (Cactus.encode_circles _)))
    (first_mutual_tree_masks_card w e)

/-- The masked source graph and its degree-one boundary set agree with the
entire encoded destination tree, up to permutations of rows and columns. -/
def firstShapeCodeRealizes (ts : Fin 2 → DerivationTree) (code : Addr ts × Masks ts) (b : Bool) (t : DerivationTree) : Prop :=
  let A := firstLocalMaskRows ts code.2 b
  let R := firstAddressColumnRel ts code.1
  let S := (Cactus.encode t).toShape
  ∃ (rows : A ≃ Fin S.squares) (cols : Fin S.circles ≃ firstInducedColumnNames ts R A),
    (∀ (x : A) c, firstInducedIndex ts R x.val (cols c).val = S.index (rows x) c) ∧
    ∀ c, (∑ x : A, firstInducedIndex ts R x.val (cols c).val) = 1 ↔ c = S.left ∨ c = S.right

/-- One source-only code reconstructs the two target trees of a row-disjoint
reciprocal pair at every arity, height and cost. -/
theorem first_mutual_shape_codes_cover (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (hev : e ≠ v)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) :
    ∃ code ∈ firstMutualShapeCodes w e,
      ∀ b, firstShapeCodeRealizes (firstSourceTrees w e) code b (w (dest v b)).val := by
  obtain ⟨z,_,hz⟩ := first_minimum_disjoint_copy_columns w p hp e fun a b hab ha hb => hrow a b hab (ha.trans hb.symm)
  let B : Masks (firstSourceTrees w e) :=
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e))
  refine ⟨(z,B),Finset.mem_product.mpr ⟨Finset.mem_univ _,first_mutual_tree_masks_cover w p W hp hrow e v send back⟩,fun b => ?_⟩
  have h := first_mutual_induced_shape w p W hp hrow e v hev send back b
  dsimp only at h
  rw [masks_rows w p W e v b,address_complete w p e z hz] at h
  exact h

/-- Two distinct ears of every row-disjoint eighth-order minimum admit the
source-only polynomial list of partner shapes. -/
theorem first_minimum_two_shape_codes (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)), ∃ v : Fin 8, v ≠ e ∧
      ∃ code ∈ firstMutualShapeCodes w e, ∀ b, firstShapeCodeRealizes (firstSourceTrees w e) code b (w (dest v b)).val := by
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨i,j,hij,part⟩ := first_minimum_two_mutual_partners w p W hp hrow
  refine ⟨i,j,hij,fun e he => ?_⟩
  obtain ⟨v,hv,send,back,_⟩ := part e he
  exact ⟨v,hv,first_mutual_shape_codes_cover w p W hp hrow e v (Ne.symm hv) send back⟩



/-- All encoded trees realized by one side of a shape code are genuinely
boundary-preserving isomorphic. The boundary swap is an intrinsic symmetry
of every encoded tree. -/
theorem first_shape_code_iso {ts : Fin 2 → DerivationTree} {code : Addr ts × Masks ts} {b : Bool}
    {s t : DerivationTree} (hs : firstShapeCodeRealizes ts code b s) (ht : firstShapeCodeRealizes ts code b t) :
    Nonempty (BipartiteShape.Iso (Cactus.encode s).toShape (Cactus.encode t).toShape) := by
  let S := (Cactus.encode s).toShape
  let T := (Cactus.encode t).toShape
  obtain ⟨sr,sc,se,sb⟩ := hs
  obtain ⟨tr,tc,te,tb⟩ := ht
  let row := sr.symm.trans tr
  let col := sc.trans tc.symm
  have hcol (c : Fin S.circles) : tc (col c) = sc c := tc.apply_symm_apply (sc c)
  have hrow (r : Fin S.squares) : sr (sr.symm r) = r := sr.apply_symm_apply r
  have edge (r : Fin S.squares) (c : Fin S.circles) : T.index (row r) (col c) = S.index r c := by
    calc T.index (row r) (col c) = _ := (te (sr.symm r) (col c)).symm
         _ = S.index r c := by rw [hcol,se,hrow]
  have boundary (c : Fin S.circles) (hc : c = S.left ∨ c = S.right) : col c = T.left ∨ col c = T.right :=
    (tb (col c)).mp (by rw [hcol]; exact (sb c).mpr hc)
  have hne : S.left ≠ S.right := fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  have hdistinct : col S.left ≠ col S.right := fun h => hne (col.injective h)
  rcases boundary S.left (.inl rfl) with hl | hl
  · have hr := (boundary S.right (.inr rfl)).resolve_left (fun h => hdistinct (hl.trans h.symm))
    exact ⟨⟨row,col,hl,hr,edge⟩⟩
  · have hr := (boundary S.right (.inr rfl)).resolve_right (fun h => hdistinct (hl.trans h.symm))
    let E : BipartiteShape.Iso S T.transpose := ⟨row,col,hl,hr,edge⟩
    exact ⟨E.trans ((Cactus.encode t).transposeIso (Cactus.encode_boundarySymmetric t)).symm⟩



end ShapeCodes

section OrbitMass
/-! ## Normalized orbit mass of the target pairs -/

open private treeIso treeIsoWeight treeIsoWeight_row iso_stats from roadmap.critical_first_minimum_orbits

/-- The diagonal tree weight from the proper-family isomorphism estimate. -/
noncomputable def firstPairedOrbitWeight (t : DerivationTree) : ℝ :=
  (Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) *
    2^t.leafCount / 2^t.cost

private theorem orbitWeight_of_iso {s t : DerivationTree} (I : treeIso s t) :
    firstPairedOrbitWeight t = treeIsoWeight s t := by
  have isoCount : Fintype.card (treeIso t t) = Fintype.card (treeIso s t) := by
    apply Fintype.card_congr
    refine ⟨fun a => I.trans a,fun a => I.symm.trans a,?_,?_⟩
    · intro a
      apply BipartiteShape.Iso.ext <;> apply Equiv.ext <;> intro i <;>
        simp only [BipartiteShape.Iso.trans,BipartiteShape.Iso.symm,Equiv.trans_apply,Equiv.apply_symm_apply]
    · intro a
      apply BipartiteShape.Iso.ext <;> apply Equiv.ext <;> intro i <;>
        simp only [BipartiteShape.Iso.trans,BipartiteShape.Iso.symm,Equiv.trans_apply,Equiv.symm_apply_apply]
  obtain ⟨hc,hl⟩ := iso_stats I
  change (Fintype.card (treeIso t t):ℝ)*2^t.leafCount/2^t.cost = (Fintype.card (treeIso s t):ℝ)*2^s.leafCount/2^s.cost
  rw [isoCount,hc,hl]

/-- Each side of a fixed code has total normalized automorphism weight at
most one over the full proper support, including all derivation trees that
encode the same shape. -/
theorem first_code_orbit_mass {g : DerivationTree →₀ ℝ} (hg : ∀ t ∈ g.support, Cactus.Proper t)
    (ts : Fin 2 → DerivationTree) (code : Addr ts × Masks ts) (b : Bool) :
    ∑ t ∈ g.support.filter (firstShapeCodeRealizes ts code b), firstPairedOrbitWeight t ≤ 1 := by
  let A := g.support.filter (firstShapeCodeRealizes ts code b)
  rcases A.eq_empty_or_nonempty with hn | hn
  · change ∑ t ∈ A, _ ≤ _
    simp [hn]
  obtain ⟨s,hs⟩ := hn
  have H := treeIsoWeight_row hg s
  rw [Finset.sum_coe_sort] at H
  calc ∑ t ∈ A, firstPairedOrbitWeight t = ∑ t ∈ A, treeIsoWeight s t := Finset.sum_congr rfl (fun t ht =>
         orbitWeight_of_iso (first_shape_code_iso (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2).some)
       _ ≤ ∑ t ∈ g.support, treeIsoWeight s t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
         (fun _ _ _ => by unfold treeIsoWeight; positivity)
       _ ≤ 1 := H

/-- Normalized orbit mass of every candidate target tree pair for one
row-disjoint reciprocal copy, even counting targets once for each eligible
code. The bound uses only the costs of the source trees. -/
theorem first_mutual_shape_orbit_mass {g : DerivationTree →₀ ℝ} (hg : ∀ t ∈ g.support, Cactus.Proper t)
    (e : Fin 8) :
    ∑ code ∈ firstMutualShapeCodes w e,
      (∑ t ∈ g.support.filter (firstShapeCodeRealizes (firstSourceTrees w e) code true), firstPairedOrbitWeight t) *
      (∑ t ∈ g.support.filter (firstShapeCodeRealizes (firstSourceTrees w e) code false), firstPairedOrbitWeight t)
    ≤ ((2*(w (copyFirstTree e)).val.cost+1)*(2*(w (copySecondTree e)).val.cost+1)*
        (4+24*((w (copyFirstTree e)).val.cost+(w (copySecondTree e)).val.cost)) : ℕ) := by
  have H (code) (b : Bool) := first_code_orbit_mass hg (firstSourceTrees w e) code b
  calc _ ≤ ∑ _code ∈ firstMutualShapeCodes w e, (1 : ℝ) := Finset.sum_le_sum (fun code _ =>
         (mul_le_mul (H code true) (H code false) (Finset.sum_nonneg (fun _ _ => by unfold firstPairedOrbitWeight; positivity)) zero_le_one).trans_eq (mul_one _))
       _ = ((firstMutualShapeCodes w e).card : ℝ) := by simp
       _ ≤ _ := by exact_mod_cast first_mutual_shape_codes_card w e


end OrbitMass
end EllipsoidFitting.Roadmap.ShortCollision

