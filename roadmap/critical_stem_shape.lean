import graph.embedded_chain
import roadmap.critical_stem_comb

/-! # The physical incidence matrix of a word of equal bare stems

The square and circle coordinates of the four-copy count reindex the
actual framed shape obtained by concatenating copies of a wrapped leaf.
-/

open scoped Classical
namespace EllipsoidFitting.Roadmap.StemComb.Native

open EllipsoidFitting.Graph
open FramedShape

def bare (k : ℕ) := stem k leaf

def word : ℕ → ℕ → FramedShape
  | 0,k => bare k
  | j+1,k => join (bare k) (word j k)

theorem word_eq_chain (j k : ℕ) : word j k=chain (List.replicate (j+1) (bare k)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [word,ih]
    cases j <;> rfl

/-- Exact `List.ofFn` form of the maximal-cost tail in
`backtrackNormCorrection_firstTail`. Each decoration is a bare
`DerivationTree.node k []` of cost `k+1`. -/
theorem word_eq_encoded_tail (j k : ℕ) :
    word j k=chain (List.ofFn (fun _ : Fin (j+1) => Cactus.encode (.node k []))) := by
  rw [List.ofFn_const]
  simpa only [Cactus.encode,List.map_nil,FramedShape.terminal,bare] using word_eq_chain j k

@[simp] theorem bare_squares (k : ℕ) : (bare k).squares=k+1 := by
  simp [bare,stem_squares,leaf]

@[simp] theorem bare_interior (k : ℕ) : (bare k).interior=2*k+1 := by
  have h := stem_balanced k leaf_balanced
  change (bare k).interior+1=2*(bare k).squares at h
  rw [bare_squares] at h
  omega

@[simp] theorem word_squares (j k : ℕ) : (word j k).squares=(j+1)*(k+1) := by
  induction j with
  | zero => simp [word]
  | succ j ih =>
    change (bare k).squares+(word j k).squares=_
    rw [bare_squares,ih]
    ring

@[simp] theorem word_circles (j k : ℕ) : (word j k).toShape.circles=2*((j+1)*(k+1))+1 := by
  have h (t : ℕ) : (word t k).Balanced := by
    induction t with
    | zero => exact stem_balanced k leaf_balanced
    | succ t ih => exact join_balanced (stem_balanced k leaf_balanced) ih
  have he := h j
  change (word j k).interior+1=2*(word j k).squares at he
  rw [word_squares] at he
  change (word j k).interior+2=_
  omega

/-- Before horizontal gluing, the ordinary columns of row `h` have
indices `2h,2h+1,2h+2,2h+3`. At the terminal row the final two
ordinary slots are replaced by the doubled column `2k+2`. -/
theorem bare_edge (k h c : ℕ) (hh : h≤ k) (hc : c≤2*k+2) :
    (bare k).edge h c =
    if 2*h≤ c ∧ c<2*h+4 then (if h=k ∧ c=2*k+2 then 2 else 1) else 0 := by
  induction k generalizing h c with
  | zero =>
    have : h=0 := by omega
    subst h
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl | rfl | rfl <;> decide
  | succ k ih =>
    change (if h=0 then (if c<4 then 1 else 0) else
      if 2≤ c then (bare k).value (h-1) (c-2) else 0)=_
    by_cases he : h=0
    · subst h
      split_ifs <;> omega
    · by_cases ht : 2≤ c
      · have hs : h-1<(bare k).squares := by rw [bare_squares]; omega
        have hi : c-2<(bare k).interior+2 := by rw [bare_interior]; omega
        rw [ite_eq_right he,ite_eq_left ht,FramedShape.value,ite_eq_left (And.intro hs hi),
          ih (h-1) (c-2) (by omega) (by omega)]
        split_ifs <;> omega
      · split_ifs <;> omega

private structure FullRows (τ σ : BipartiteShape) extends BipartiteShape.Embedding τ σ where
  complete : toEmbedding.RowSurjective

private def FullRows.id (τ : BipartiteShape) : FullRows τ τ :=
  ⟨⟨Function.Embedding.refl _,Function.Embedding.refl _,fun _ _ => rfl⟩,fun _ c _ => ⟨c,rfl⟩⟩

private def FullRows.comp {τ σ υ : BipartiteShape} (e : FullRows τ σ) (f : FullRows σ υ) : FullRows τ υ where
  square := e.square.trans f.square
  circle := e.circle.trans f.circle
  edge a b := (f.edge (e.square a) (e.circle b)).trans (e.edge a b)
  complete a c hc := by
    obtain ⟨u,rfl⟩ := f.complete (e.square a) c hc
    obtain ⟨b,hb⟩ := e.complete a u (fun h => hc ((f.edge _ _).trans h))
    exact ⟨b,congrArg f.circle hb⟩

private def first (k j : ℕ) : FullRows (bare k).toShape (word (j+1) k).toShape :=
  ⟨joinLeftEmbedding _ _,joinLeftEmbedding_rowSurjective _ _⟩

private def tail (k j : ℕ) : FullRows (word j k).toShape (word (j+1) k).toShape :=
  ⟨joinRightEmbedding _ _,joinRightEmbedding_rowSurjective _ _⟩

private def block (k : ℕ) : (j : ℕ) → Fin (j+1) → FullRows (bare k).toShape (word j k).toShape
  | 0,_ => FullRows.id _
  | j+1,i => Fin.cases (first k j) (fun e => (block k j e).comp (tail k j)) i

private theorem block_first (j k : ℕ) :
    (block k j 0).circle (bare k).toShape.left=(word j k).toShape.left := by cases j <;> rfl

private theorem block_last (j k : ℕ) :
    (block k j (Fin.last j)).circle (bare k).toShape.right=(word j k).toShape.right := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (tail k j).circle ((block k j (Fin.last j)).circle (bare k).toShape.right)=_
    rw [ih]
    rfl

private theorem block_glue (j k : ℕ) (e : Fin j) :
    (block k j e.castSucc).circle (bare k).toShape.right=(block k j e.succ).circle (bare k).toShape.left := by
  induction j with
  | zero => exact Fin.elim0 e
  | succ j ih =>
    induction e using Fin.cases with
    | zero =>
      change (first k j).circle (bare k).toShape.right=(tail k j).circle ((block k j 0).circle (bare k).toShape.left)
      rw [block_first]
      rfl
    | succ e => exact congrArg (tail k j).circle (ih e)

private theorem block_square_cover (j k : ℕ) (s : Fin (word j k).toShape.squares) :
    ∃ i, ∃ h, (block k j i).square h=s := by
  induction j with
  | zero => exact ⟨0,s,rfl⟩
  | succ j ih =>
    rcases join_square_cover (bare k) (word j k) s with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨0,a,rfl⟩
    · obtain ⟨i,h,rfl⟩ := ih a
      exact ⟨i.succ,h,rfl⟩

private theorem block_circle_cover (j k : ℕ) (v : Fin (word j k).toShape.circles) :
    ∃ i, ∃ u, (block k j i).circle u=v := by
  induction j with
  | zero => exact ⟨0,v,rfl⟩
  | succ j ih =>
    rcases join_circle_cover (bare k) (word j k) v with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨0,a,rfl⟩
    · obtain ⟨i,u,rfl⟩ := ih a
      exact ⟨i.succ,u,rfl⟩

private abbrev Local (k : ℕ) := Bool ⊕ ((Fin k×Bool) ⊕ Unit)

private def localNum {k : ℕ} : Local k → ℕ
  | .inl o => if o then 1 else 0
  | .inr (.inl (e,o)) => 2*e.val+2+(if o then 1 else 0)
  | .inr (.inr _) => 2*k+2

private def localFin (k : ℕ) (x : Local k) : Fin (bare k).toShape.circles := ⟨localNum x,by
  change localNum x<(bare k).interior+2
  rw [bare_interior]
  rcases x with o | ⟨e,o⟩ | u
  · cases o <;> simp [localNum]
  · cases o <;> simp [localNum]
  · change 2*k+2<2*k+1+2
    omega⟩

private theorem local_injective (k : ℕ) : Function.Injective (localFin k) := by
  rintro (b | ⟨s,o⟩ | x) (c | ⟨t,z⟩ | y) h
  all_goals have he := congrArg Fin.val h
  all_goals try cases b
  all_goals try cases c
  all_goals try cases o
  all_goals try cases z
  all_goals try cases x
  all_goals try cases y
  all_goals simp [localFin,localNum,Fin.ext_iff] at he ⊢ <;> omega

private noncomputable def localEquiv (k : ℕ) : Local k ≃ Fin (bare k).toShape.circles :=
  Equiv.ofBijective (localFin k) ((Fintype.bijective_iff_injective_and_card _).2 ⟨local_injective k,by
    simp [Local,Fintype.card_sum,Fintype.card_prod,bare_interior,FramedShape.toShape]
    omega⟩)

private def atStem {j k : ℕ} (i : Fin (j+1)) : Local k → Column j k
  | .inl o => .inl (if o then i.succ else i.castSucc)
  | .inr (.inl (e,o)) => .inr (.inl (i,e,o))
  | .inr (.inr _) => .inr (.inr i)

private def horizontalCircle (j k : ℕ) : Fin (j+2) → Fin (word j k).toShape.circles :=
  Fin.lastCases (word j k).toShape.right (fun i => (block k j i).circle (bare k).toShape.left)

private theorem horizontal_left {j k : ℕ} (i : Fin (j+1)) :
    horizontalCircle j k i.castSucc=(block k j i).circle (bare k).toShape.left :=
  Fin.lastCases_castSucc _

private theorem horizontal_right {j k : ℕ} (i : Fin (j+1)) :
    horizontalCircle j k i.succ=(block k j i).circle (bare k).toShape.right := by
  induction i using Fin.lastCases with
  | last =>
    change horizontalCircle j k (Fin.last (j+1))=_
    rw [horizontalCircle,Fin.lastCases_last,block_last]
  | cast e =>
    change horizontalCircle j k e.succ.castSucc=_
    rw [horizontal_left,block_glue]

private def circleMap (j k : ℕ) : Column j k → Fin (word j k).toShape.circles
  | .inl v => horizontalCircle j k v
  | .inr (.inl (i,e,o)) => (block k j i).circle (localFin k (.inr (.inl (e,o))))
  | .inr (.inr i) => (block k j i).circle (localFin k (.inr (.inr ())))

private theorem circleMap_stem {j k : ℕ} (i : Fin (j+1)) (x : Local k) :
    circleMap j k (atStem i x)=(block k j i).circle (localEquiv k x) := by
  rcases x with o | ⟨e,o⟩ | ⟨⟩
  · cases o
    exacts [horizontal_left (k:=k) i,horizontal_right (k:=k) i]
  · rfl
  · rfl

/-- The circle equivalence respects both boundary labels and all
interior links of the `FramedShape.chain` word. -/
noncomputable def circleEquiv (j k : ℕ) : Column j k ≃ Fin (word j k).toShape.circles :=
  Equiv.ofBijective (circleMap j k) ((Fintype.bijective_iff_surjective_and_card _).2 ⟨by
    intro c
    obtain ⟨i,u,rfl⟩ := block_circle_cover j k c
    obtain ⟨v,rfl⟩ := (localEquiv k).surjective u
    exact ⟨atStem i v,circleMap_stem i v⟩,by
    simp only [Column,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,word_circles]
    ring⟩)

@[simp] theorem circle_left (j k : ℕ) : circleEquiv j k (.inl 0)=(word j k).toShape.left :=
  (horizontal_left (k:=k) (0 : Fin (j+1))).trans (block_first _ _)

@[simp] theorem circle_right (j k : ℕ) : circleEquiv j k (.inl (Fin.last (j+1)))=(word j k).toShape.right :=
  show horizontalCircle j k (Fin.last (j+1))=(word j k).toShape.right from by
    unfold horizontalCircle
    exact Fin.lastCases_last

private def stemRow (k : ℕ) : Fin (k+1) ≃ Fin (bare k).toShape.squares :=
  finCongr (bare_squares k).symm

def squareMap (j k : ℕ) (a : Square j k) : Fin (word j k).toShape.squares :=
  (block k j a.1).square (stemRow k a.2)

noncomputable def squareEquiv (j k : ℕ) : Square j k ≃ Fin (word j k).toShape.squares :=
  Equiv.ofBijective (squareMap j k) ((Fintype.bijective_iff_surjective_and_card _).2 ⟨by
    intro c
    obtain ⟨i,u,hu⟩ := block_square_cover j k c
    obtain ⟨v,rfl⟩ := (stemRow k).surjective u
    exact ⟨(i,v),hu⟩,by simp [Square,Fintype.card_prod,word_squares]⟩)

private theorem local_eval {j k : ℕ} (i : Fin (j+1)) (h : Fin (k+1)) (x : Local k) :
    (bare k).toShape.index (stemRow k h) (localEquiv k x)=
      if Incident (i,h) (atStem i x) then (if tagged (atStem i x) then 2 else 1) else 0 := by
  have hs : h.val≤ k := Nat.le_of_lt_succ h.isLt
  have hb := (localFin k x).isLt
  change localNum x<(bare k).interior+2 at hb
  rw [bare_interior] at hb
  change (bare k).edge h.val (localNum x)=_
  rw [bare_edge k h.val (localNum x) hs (by omega)]
  let F := fun t : ℕ => if 2*h.val≤ t ∧ t<2*h.val+4 then
    (if h.val=k ∧ t=2*k+2 then 2 else 1) else 0
  have outer (t : ℕ) (ht : t<2) : F t=(if h.val=0 then 1 else 0) := by
    dsimp only [F]
    split_ifs <;> omega
  have link (e q : ℕ) (he : e< k) (hq : q≤1) :
      F (2*e+2+q)=(if h.val=e ∨ h.val=e+1 then 1 else 0) := by
    dsimp only [F]
    split_ifs <;> omega
  have last : F (2*k+2)=(if h.val=k then 2 else 0) := by
    dsimp only [F]
    split_ifs <;> omega
  change F (localNum x)=_
  rcases x with o | ⟨e,o⟩ | ⟨⟩
  · cases o
    · have hp : Incident (i,h) (.inl i.castSucc) ↔ h.val=0 := (WickPairing.horizontal_slot _ _).trans
        ⟨fun z => congrArg Fin.val z.1,fun z => ⟨Fin.ext z,Or.inl rfl⟩⟩
      change F 0=(if Incident (i,h) (.inl i.castSucc) then 1 else 0)
      rw [outer 0 (by decide),hp]
      by_cases h0 : h.val=0 <;> simp [h0]
    · have hp : Incident (i,h) (.inl i.succ) ↔ h.val=0 := (WickPairing.horizontal_slot _ _).trans
        ⟨fun z => congrArg Fin.val z.1,fun z => ⟨Fin.ext z,Or.inr rfl⟩⟩
      change F 1=(if Incident (i,h) (.inl i.succ) then 1 else 0)
      rw [outer 1 (by decide),hp]
      by_cases h0 : h.val=0 <;> simp [h0]
  · cases o
    · exact (link e.val 0 e.isLt (by decide)).trans (by simp [atStem,tagged,WickPairing.vertical_slot])
    · exact (link e.val 1 e.isLt (by decide)).trans (by simp [atStem,tagged,WickPairing.vertical_slot])
  · exact last.trans (by simp [atStem,tagged,WickPairing.terminal_slot,Fin.ext_iff])

private theorem index_stem {j k : ℕ} (i : Fin (j+1)) (h : Fin (k+1)) (x : Local k) :
    (word j k).toShape.index (squareEquiv j k (i,h)) (circleEquiv j k (atStem i x))=
      if Incident (i,h) (atStem i x) then (if tagged (atStem i x) then 2 else 1) else 0 := by
  change (word j k).toShape.index ((block k j i).square (stemRow k h)) (circleMap j k (atStem i x))=_
  rw [circleMap_stem,(block k j i).edge,local_eval]

private theorem incident_from_stem {j k : ℕ} {a : Square j k} {v : Column j k}
    (h : Incident a v) : ∃ x : Local k, atStem a.1 x=v := by
  cases h with
  | left i => exact ⟨.inl false,rfl⟩
  | right i => exact ⟨.inl true,rfl⟩
  | upper i e o => exact ⟨.inr (.inl (e,o)),rfl⟩
  | lower i e o => exact ⟨.inr (.inl (e,o)),rfl⟩
  | terminal i => exact ⟨.inr (.inr ()),rfl⟩

/-- Exact Hermite degree at every native square and circle. The
doubled terminal slots have degree two, ordinary incident slots have
degree one, and every remaining native coordinate has degree zero. -/
theorem index_reindex (j k : ℕ) (a : Square j k) (v : Column j k) :
    (word j k).toShape.index (squareEquiv j k a) (circleEquiv j k v)=
      if Incident a v then (if tagged v then 2 else 1) else 0 := by
  rcases a with ⟨i,h⟩
  by_cases hx : ∃ x : Local k, atStem i x=v
  · obtain ⟨x,rfl⟩ := hx
    exact index_stem i h x
  · rw [ite_eq_right (fun hi => hx (incident_from_stem hi))]
    by_contra hn
    obtain ⟨u,hu⟩ := (block k j i).complete (stemRow k h) (circleEquiv j k v) hn
    obtain ⟨x,rfl⟩ := (localEquiv k).surjective u
    exact hx ⟨x,(circleEquiv j k).injective ((circleMap_stem i x).trans hu)⟩

/-- Reindexing for the existing native `FramedShape.chain` and
`FramedShape.stem` constructors, including the ordered trace ends. -/
theorem chain_reindex (j k : ℕ) :
    let G := (chain (List.replicate (j+1) (stem k leaf))).toShape
    ∃ s : Square j k ≃ Fin G.squares, ∃ c : Column j k ≃ Fin G.circles,
      c (.inl 0)=G.left ∧ c (.inl (Fin.last (j+1)))=G.right ∧
      ∀ a v, G.index (s a) (c v)=if Incident a v then (if tagged v then 2 else 1) else 0 := by
  let P (T : FramedShape) := ∃ s : Square j k ≃ Fin T.toShape.squares, ∃ c : Column j k ≃ Fin T.toShape.circles,
    c (.inl 0)=T.toShape.left ∧ c (.inl (Fin.last (j+1)))=T.toShape.right ∧
    ∀ a v, T.toShape.index (s a) (c v)=if Incident a v then (if tagged v then 2 else 1) else 0
  exact (congrArg P (word_eq_chain j k)).mp
    ⟨squareEquiv j k,circleEquiv j k,circle_left j k,circle_right j k,index_reindex j k⟩

/-- One native Gaussian row factor with its physical column assignment. -/
noncomputable def rowFactor {j k d : ℕ} (a : Square j k) (c : Column j k ↪ Fin d) (v : Fin d → ℝ) : ℝ :=
  ∏ x : Column j k,
    (sampleHermite d (if Incident a x then (if tagged x then 2 else 1) else 0)).eval (v (c x))

/-- The complete nonzero part of a native row product is indexed by its
physical Gaussian tensor type. The flag `true` contributes Hermite degree
two, while `false` contributes degree one. -/
theorem rowFactor_eq_type {j k d : ℕ} (a : Square j k) (c : Column j k ↪ Fin d) (v : Fin d → ℝ) :
    rowFactor a c v =
      ∏ q∈TwoCopy.tensorType c a, (sampleHermite d (if q.2 then 2 else 1)).eval (v q.1) := by
  classical
  let S := Finset.univ.filter (Incident a)
  let g := fun x : Column j k =>
    (sampleHermite d (if Incident a x then (if tagged x then 2 else 1) else 0)).eval (v (c x))
  let h := fun x : Column j k => (sampleHermite d (if tagged x then 2 else 1)).eval (v (c x))
  change (∏ x, g x)=_
  calc _ = ∏ x∈S, g x := (Finset.prod_subset (Finset.subset_univ S) (by
           intro x _ hx
           have hn : ¬Incident a x := fun hi => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
           simp [g,hn])).symm
       _ = ∏ x∈S, h x := Finset.prod_congr rfl fun x hx => by
           simp [g,h,(Finset.mem_filter.mp hx).2]
       _ = ∏ x : Slot (0,a), h x.val := Finset.prod_subtype S (fun x => by simp [S]) h
       _ = _ := by
           unfold TwoCopy.tensorType
           rw [Finset.prod_image]
           intro x _ y _ he
           exact Subtype.ext (c.injective (congrArg Prod.fst he))

/-- The same row polynomial indexed by all physical coordinates, in the
form used by the orthonormal Gaussian row family. -/
theorem rowFactor_eq_coordinate_product {j k d : ℕ} (a : Square j k) (c : Column j k ↪ Fin d)
    (v : Fin d → ℝ) :
    rowFactor a c v = ∏ i : Fin d, (sampleHermite d
      (if (i,true)∈TwoCopy.tensorType c a then 2 else if (i,false)∈TwoCopy.tensorType c a then 1 else 0)).eval (v i) := by
  classical
  rw [rowFactor_eq_type]
  let S := TwoCopy.tensorType c a
  let F := fun i => (sampleHermite d (if (i,true)∈S then 2 else if (i,false)∈S then 1 else 0)).eval (v i)
  change _=∏ i, F i
  calc _ = ∏ q∈S, F q.1 := by
           apply Finset.prod_congr rfl
           rintro ⟨i,b⟩ hi
           cases b
           · change (i,false)∈S at hi
             have hn : (i,true)∉S := fun ht => Bool.false_ne_true (TwoCopy.tensorType_column_unique c a hi ht)
             simp [F,hn,hi]
           · change (i,true)∈S at hi
             simp [F,hi]
       _ = ∏ x∈S.image Prod.fst, F x := by
           rw [Finset.prod_image]
           rintro ⟨i,b⟩ hb ⟨l,o⟩ ho he
           change i=l at he
           subst l
           exact Prod.ext rfl (TwoCopy.tensorType_column_unique c a hb ho)
       _ = ∏ x, F x := Finset.prod_subset (Finset.subset_univ _) (by
           intro i _ hi
           have hn (o : Bool) : (i,o)∉S := fun h => hi (Finset.mem_image.mpr ⟨(i,o),h,rfl⟩)
           simp [F,hn])

private def relabel {α β γ : Type*} (e : α ≃ β) : (α ↪ γ) ≃ (β ↪ γ) where
  toFun f := e.symm.toEmbedding.trans f
  invFun f := e.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

private theorem relabel_on {α β γ : Type*} (e : α ≃ β) (f : α ↪ γ) (a : α) :
    (relabel e f) (e a)=f a := congrArg f (e.symm_apply_apply a)

/-- The native graph matrix entry as a sum over the comb's finite column
and row injections. This is the direct input for the row-partition moment
limit; it preserves both endpoint indicators and every Hermite degree. -/
theorem chain_matrix_entry (j k : ℕ) {d m : ℕ} (v : Fin m → Fin d → ℝ) (l r : Fin d) :
    (chain (List.replicate (j+1) (stem k leaf))).toShape.matrix v l r =
      ∑ f : Square j k ↪ Fin m, ∑ c : Column j k ↪ Fin d,
        if c (.inl 0)=l ∧ c (.inl (Fin.last (j+1)))=r then
          ∏ a : Square j k, rowFactor a c (v (f a)) else 0 := by
  classical
  change (chain (List.replicate (j+1) (bare k))).toShape.matrix v l r=_
  rw [←word_eq_chain]
  symm
  unfold BipartiteShape.matrix
  apply Fintype.sum_equiv (relabel (squareEquiv j k))
  intro f
  apply Fintype.sum_equiv (relabel (circleEquiv j k))
  intro c
  have hl : (relabel (circleEquiv j k) c) (word j k).toShape.left=c (.inl 0) := by
    rw [←circle_left j k,relabel_on]
  have hr : (relabel (circleEquiv j k) c) (word j k).toShape.right=c (.inl (Fin.last (j+1))) := by
    rw [←circle_right j k,relabel_on]
  rw [hl,hr]
  split_ifs
  · unfold BipartiteShape.labelingWeight
    apply Fintype.prod_equiv (squareEquiv j k)
    intro a
    unfold rowFactor
    apply Fintype.prod_equiv (circleEquiv j k)
    intro x
    simp only [relabel_on,index_reindex]
  · rfl

end EllipsoidFitting.Roadmap.StemComb.Native
