import roadmap.critical_first_minimum_structure

/-! # Recovering row partners from the column classes

In a row-disjoint minimum pattern each square class consists of two original
rows. Their weighted column neighborhoods agree. In a fixed encoded tree a
row is uniquely determined even by the support of its neighborhood.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private circlePort_three_terms_le_sum circlePort_two_terms_le_sum
  from graph.critical.repeated_circle_completion

private abbrev Positions := Fin (2*4*(0+2))

/-- The two trees in the indicated copy share no row. -/
def FirstCopyDisjointRows {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (e : Fin 8) : Prop :=
  ∀ a b, p.square.r a b → copyOf a.1 = e → copyOf b.1 = e → a.1=b.1

theorem firstCopyDisjointRows_of_all {ts : Positions → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    (h : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1=b.1) (e : Fin 8) : FirstCopyDisjointRows p e :=
  fun a b hab ha hb => h a b hab (ha.trans hb.symm)

/-- Distinct rows in one encoded cactus have distinct positive column supports.
A pair with the same support would be closed under adjacency by the column
degree bound, and disjoint from the degree-one left boundary. -/
theorem encoded_row_support_injective (t : DerivationTree) (a b : Fin (Cactus.encode t).toShape.squares)
    (h : ∀ c, (Cactus.encode t).toShape.index a c ≠ 0 ↔ (Cactus.encode t).toShape.index b c ≠ 0) : a = b := by
  let τ := (Cactus.encode t).toShape
  by_contra hab
  have hleft : τ.index a τ.left = 0 := by
    by_contra ha
    have hb := (h τ.left).mp ha
    have hsum := encoded_circle_column_sum (fun _ : Fin 1 => t) 0 τ.left
    change (∑ z, τ.index z τ.left) = if τ.left = τ.left ∨ τ.left = τ.right then 1 else 2 at hsum
    simp only [true_or,ite_true] at hsum
    have hlow := circlePort_two_terms_le_sum (fun z => τ.index z τ.left) a b hab
    change τ.index b τ.left ≠ 0 at hb
    omega
  let out : τ.Vertex → Prop := fun v => match v with
    | .inl z => z ≠ a ∧ z ≠ b
    | .inr c => τ.index a c = 0
  have step (v w : τ.Vertex) (hv : out v) (hw : τ.Adjacent v w) : out w := by
    cases v with
    | inl z =>
      cases w with
      | inl u => exact False.elim hw
      | inr c =>
        change z ≠ a ∧ z ≠ b at hv
        change τ.index z c ≠ 0 at hw
        change τ.index a c = 0
        by_contra ha
        have hb : τ.index b c ≠ 0 := (h c).mp ha
        have hsum : (∑ u, τ.index u c) ≤ 2 := encoded_column_sum_le_two t c
        have hlow := circlePort_three_terms_le_sum (fun u => τ.index u c) z a b hv.1 hv.2 hab
        omega
    | inr c =>
      cases w with
      | inr e => exact False.elim hw
      | inl z =>
        change τ.index a c = 0 at hv
        change τ.index z c ≠ 0 at hw
        exact ⟨fun he => (he ▸ hw) hv,fun he => (h c).mpr (he ▸ hw) hv⟩
  have reach (v : τ.Vertex) : out v := by
    induction CactusSeparatorProof.encode_connected t v with
    | refl => exact hleft
    | tail _ he ih => exact step _ _ ih he
  exact (reach (.inl a)).1 rfl

/-- The set of global circle classes on the positive edges of an original row. -/
noncomputable def firstRowFootprint {k : ℕ} {τ : Fin k → BipartiteShape}
    (r : Setoid (CircleOccurrence τ)) (a : SquareOccurrence τ) : Finset (Quotient r) :=
  (Finset.univ.filter fun e => (τ a.1).index a.2 e ≠ 0).image fun e => Quotient.mk r ⟨a.1,e⟩

private theorem footprint_mem {k : ℕ} {τ : Fin k → BipartiteShape}
    (r : Setoid (CircleOccurrence τ)) (a : SquareOccurrence τ) (x : Quotient r) :
    x ∈ firstRowFootprint r a ↔ ∃ e, (τ a.1).index a.2 e ≠ 0 ∧ Quotient.mk r ⟨a.1,e⟩ = x := by
  simp only [firstRowFootprint,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

/-- With the column relation fixed, at most one row in a specified tree has a
given footprint. -/
theorem firstRowFootprint_injective {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :
    Function.Injective (fun a : Fin (Shapes ts i).squares => firstRowFootprint p.circle ⟨i,a⟩) := by
  intro a b he
  apply encoded_row_support_injective
  intro c
  have mem (u : Fin (Shapes ts i).squares) :
      Quotient.mk p.circle ⟨i,c⟩ ∈ firstRowFootprint p.circle ⟨i,u⟩ ↔ (Shapes ts i).index u c ≠ 0 := by
    rw [footprint_mem]
    constructor
    · rintro ⟨e,hpos,hc⟩
      exact p.circle_injective i e c (Quotient.exact hc) ▸ hpos
    · intro hc
      exact ⟨c,hc,rfl⟩
  change firstRowFootprint p.circle ⟨i,a⟩ = firstRowFootprint p.circle ⟨i,b⟩ at he
  exact (mem a).symm.trans (by rw [he]; exact mem b)

private theorem pair_exhausts {α : Type*} [DecidableEq α] {V : Finset α} {a b : α}
    (hc : V.card ≤ 2) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    ∀ x ∈ V, x = a ∨ x = b := by
  have hs : ({a,b} : Finset α) ⊆ V := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have he : ({a,b} : Finset α) = V := Finset.eq_of_subset_of_card_le hs (by simpa [hab] using hc)
  intro x hx
  simpa only [←he,Finset.mem_insert,Finset.mem_singleton] using hx

/-- Square classes meeting two different trees in a row-disjoint word are
genuine pairs. Every coordinate on the first row therefore repeats on the
second row with exactly its original Fourier index. -/
theorem first_minimum_row_transport_on {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {i j : Positions} (di : FirstCopyDisjointRows p (copyOf i)) (dj : FirstCopyDisjointRows p (copyOf j)) (hij : i ≠ j) (a : Fin (Shapes (fun i => (w i).val) i).squares)
    (b : Fin (Shapes (fun i => (w i).val) j).squares) (hab : p.square.r ⟨i,a⟩ ⟨j,b⟩) :
    ∀ c, 0 < (Shapes (fun i => (w i).val) i).index a c → ∃ e,
      p.circle.r ⟨i,c⟩ ⟨j,e⟩ ∧ (Shapes (fun i => (w i).val) i).index a c =
        (Shapes (fun i => (w i).val) j).index b e := by
  let ts := fun i => (w i).val
  let s := Quotient.mk p.square ⟨i,a⟩
  let V := classCopies p.square (fun x => copyOf x.1) s
  have hj : Quotient.mk p.square ⟨j,b⟩ = s := (Quotient.sound hab).symm
  have hmem (v : SquareOccurrence (Shapes ts)) (hv : Quotient.mk p.square v = s) : copyOf v.1 ∈ V := by
    simp only [V,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨v,hv,rfl⟩
  have ht (v : SquareOccurrence (Shapes ts)) (hv : Quotient.mk p.square v = s) : v.1 = i ∨ v.1 = j := by
    have hcopies := pair_exhausts ((first_minimum_copy_budget w p hp).1 s)
      (hmem ⟨i,a⟩ rfl) (hmem ⟨j,b⟩ hj) (fun hh => hij (di _ _ hab rfl hh.symm)) _ (hmem v hv)
    exact hcopies.imp (fun h => di _ _ (Quotient.exact hv) h rfl) (fun h => dj _ _ (Quotient.exact (hv.trans hj.symm)) h rfl)
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hw := overlapMoment_ne_zero_of_witness ts (d:=1) (by decide) p W
  have hidx := fun i => Cactus.encode_index_le_two (ts i)
  intro c hc
  obtain ⟨l,hli,u,e,hue,hus,hec⟩ := active_coordinate_repeats 1 p hidx hw i a c hc
  have hlj : l = j := (ht ⟨l,u⟩ hus).resolve_left hli
  subst l
  have hub := p.square_injective j u b (Quotient.exact (hus.trans hj.symm))
  subst u
  exact ⟨e,Quotient.exact hec.symm,twoBlock_positive_coordinate_index_eq 1 p hidx hw i j hij a c b e
    hj hec (fun t r _ _ hr _ => ht ⟨t,r⟩ hr)⟩

theorem first_minimum_row_transport {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hdj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    {i j : Positions} (hij : i ≠ j) (a : Fin (Shapes (fun i => (w i).val) i).squares)
    (b : Fin (Shapes (fun i => (w i).val) j).squares) (hab : p.square.r ⟨i,a⟩ ⟨j,b⟩) :
    ∀ c, 0 < (Shapes (fun i => (w i).val) i).index a c → ∃ e,
      p.circle.r ⟨i,c⟩ ⟨j,e⟩ ∧ (Shapes (fun i => (w i).val) i).index a c =
        (Shapes (fun i => (w i).val) j).index b e :=
  first_minimum_row_transport_on w p hp (firstCopyDisjointRows_of_all hdj _) (firstCopyDisjointRows_of_all hdj _) hij a b hab

/-- All rows in a square class have exactly the same footprint. -/
theorem first_minimum_row_footprint {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hdj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (x y : SquareOccurrence (Shapes (fun i => (w i).val))) (hxy : p.square.r x y) :
    firstRowFootprint p.circle x = firstRowFootprint p.circle y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  by_cases hij : i = j
  · subst j
    rw [p.square_injective i a b hxy]
  have sub {u v : Positions} (huv : u ≠ v) (a : Fin (Shapes (fun i => (w i).val) u).squares)
      (b : Fin (Shapes (fun i => (w i).val) v).squares) (hab : p.square.r ⟨u,a⟩ ⟨v,b⟩) :
      firstRowFootprint p.circle ⟨u,a⟩ ⊆ firstRowFootprint p.circle ⟨v,b⟩ := by
    intro c hc
    obtain ⟨e,hpos,rfl⟩ := (footprint_mem ..).mp hc
    obtain ⟨l,hel,heq⟩ := first_minimum_row_transport w p hp hdj huv a b hab e (Nat.pos_of_ne_zero hpos)
    exact (footprint_mem ..).mpr ⟨l,heq ▸ hpos,(Quotient.sound hel).symm⟩
  exact Finset.Subset.antisymm (sub hij a b hxy) (sub (Ne.symm hij) b a (p.square.symm hxy))

private theorem row_eq_of_block_footprint {ts : Positions → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (a b : SquareOccurrence (Shapes ts)) (hi : a.1 = b.1)
    (he : firstRowFootprint p.circle a = firstRowFootprint p.circle b) : a = b := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (firstRowFootprint_injective ts p i he)

/-- For a footprint containing a particular column, its rows fit into the two tree
slots of each copy visited by that column. For a nonbranch column the total is
at most four, independently of all tree costs. -/
theorem firstRowFootprint_card_le_column_copies (ts : Positions → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (Z : Finset (Quotient p.circle)) {c : Quotient p.circle}
    (hc : c ∈ Z) :
    (Finset.univ.filter fun x : SquareOccurrence (Shapes ts) => firstRowFootprint p.circle x = Z).card ≤
      (classCopies p.circle (fun a => copyOf a.1) c).card*2 := by
  let U := Finset.univ.filter fun x : SquareOccurrence (Shapes ts) => firstRowFootprint p.circle x = Z
  let V := classCopies p.circle (fun a => copyOf a.1) c
  have hZ (x : U) : firstRowFootprint p.circle x.val = Z := (Finset.mem_filter.mp x.property).2
  have hV (x : U) : copyOf x.val.1 ∈ V := by
    obtain ⟨e,_,he⟩ := (footprint_mem p.circle x.val c).mp ((hZ x).symm ▸ hc)
    simp only [V,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨x.val.1,e⟩,he,rfl⟩
  let enc (x : U) : V × Fin 2 := (⟨copyOf x.val.1,hV x⟩,(finProdFinEquiv.symm x.val.1).2)
  have hinj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    apply row_eq_of_block_footprint p _ _ _ ((hZ x).trans (hZ y).symm)
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg (fun z : V × Fin 2 => z.1.val) hxy) (congrArg (fun z : V × Fin 2 => z.2) hxy)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective enc hinj

/-- Every row has exactly one partner among all other occurrences. -/
theorem first_minimum_row_partner {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hdj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (x : SquareOccurrence (Shapes (fun i => (w i).val))) :
    ∃! y, y ≠ x ∧ p.square.r x y := by
  obtain ⟨i,a⟩ := x
  let ts := fun i => (w i).val
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hw := overlapMoment_ne_zero_of_witness ts (d:=1) (by decide) p W
  obtain ⟨j,hji,b,hab⟩ := square_occurrence_repeats 1 p
    (fun i => Cactus.encode_index_le_two (ts i)) (fun i => Cactus.encode_square_not_isolated (ts i)) hw i a
  let x : SquareOccurrence (Shapes ts) := ⟨i,a⟩
  let y : SquareOccurrence (Shapes ts) := ⟨j,b⟩
  have hxy : p.square.r x y := hab
  have same (s t : SquareOccurrence (Shapes ts)) (hst : p.square.r s t)
      (hc : copyOf s.1 = copyOf t.1) : s = t := by
    obtain ⟨k,u⟩ := s
    obtain ⟨l,v⟩ := t
    have he : k = l := hdj _ _ hst hc
    subst l
    exact congrArg (Sigma.mk k) (p.square_injective k u v hst)
  have hmem (v : SquareOccurrence (Shapes ts)) (hv : p.square.r x v) :
      copyOf v.1 ∈ classCopies p.square (fun a => copyOf a.1) (Quotient.mk p.square x) := by
    simp only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨v,(Quotient.sound hv).symm,rfl⟩
  have hne : y ≠ x := fun e => hji (congrArg Sigma.fst e)
  refine ⟨y,⟨hne,hxy⟩,?_⟩
  rintro z ⟨hz,hxz⟩
  have hc := pair_exhausts ((first_minimum_copy_budget w p hp).1 (Quotient.mk p.square x))
    (hmem x (p.square.refl _)) (hmem y hxy) (fun h => hne (same x y hxy h).symm) _ (hmem z hxz)
  exact (hc.resolve_left (fun he => hz (same z x (p.square.symm hxz) he))) |>
    same z y (p.square.trans (p.square.symm hxz) hxy)

/-- Rows with footprint Z in one of the eight copies. -/
noncomputable def firstCopyRows {ts : Positions → DerivationTree}
    (r : Setoid (CircleOccurrence (Shapes ts))) (Z : Finset (Quotient r)) (i : Fin 8) :=
  Finset.univ.filter fun x : SquareOccurrence (Shapes ts) => firstRowFootprint r x = Z ∧ copyOf x.1 = i

private theorem mem_copyRows {ts : Positions → DerivationTree} (r : Setoid (CircleOccurrence (Shapes ts)))
    (Z : Finset (Quotient r)) (i : Fin 8) (x : SquareOccurrence (Shapes ts)) :
    x ∈ firstCopyRows r Z i ↔ firstRowFootprint r x = Z ∧ copyOf x.1 = i := by
  simp only [firstCopyRows,Finset.mem_filter,Finset.mem_univ,true_and]

theorem firstCopyRows_card_le_two (ts : Positions → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (Z : Finset (Quotient p.circle)) (i : Fin 8) : (firstCopyRows p.circle Z i).card ≤ 2 := by
  let enc (x : firstCopyRows p.circle Z i) : Fin 2 := (finProdFinEquiv.symm x.val.1).2
  have hinj : Function.Injective enc := by
    intro x y h
    have hx := (mem_copyRows ..).mp x.property
    have hy := (mem_copyRows ..).mp y.property
    exact Subtype.ext (row_eq_of_block_footprint p _ _ (finProdFinEquiv.symm.injective
      (Prod.ext (hx.2.trans hy.2.symm) h)) (hx.1.trans hy.1.symm))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective enc hinj

/-- When a footprint includes a column seen in just the two given copies,
all square partners on this footprint constitute a single bijection between
the two copy row sets. There are at most two such bijections. -/
theorem first_minimum_nonbranch_row_matchings {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hdj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (Z : Finset (Quotient p.circle)) {c : Quotient p.circle} (hc : c ∈ Z)
    {i j : Fin 8} (hij : i ≠ j) (hcopies : classCopies p.circle (fun a => copyOf a.1) c ⊆ {i,j}) :
    (∃ e : (firstCopyRows p.circle Z i : Type) ≃ firstCopyRows p.circle Z j,
      ∀ x y, p.square.r x.val y.val ↔ e x = y) ∧
      Fintype.card ((firstCopyRows p.circle Z i : Type) ≃ firstCopyRows p.circle Z j) ≤ 2 := by
  let ts := fun i => (w i).val
  let Rows := SquareOccurrence (Shapes ts)
  have hm (x : Rows) := first_minimum_row_partner w p hp hdj x
  let mate (x : Rows) := (hm x).exists.choose
  have partner (x : Rows) : mate x ≠ x ∧ p.square.r x (mate x) := (hm x).exists.choose_spec
  have inv (x : Rows) : mate (mate x) = x :=
    (hm (mate x)).unique (partner _) ⟨Ne.symm (partner x).1,p.square.symm (partner x).2⟩
  have next {k l : Fin 8} (hk : k ≠ l)
      (hcover : classCopies p.circle (fun a => copyOf a.1) c ⊆ {k,l})
      (x : firstCopyRows p.circle Z k) : mate x.val ∈ firstCopyRows p.circle Z l := by
    have hx := (mem_copyRows ..).mp x.property
    have hy := (first_minimum_row_footprint w p hp hdj x.val (mate x.val) (partner x.val).2).symm.trans hx.1
    have hc' : c ∈ firstRowFootprint p.circle (mate x.val) := hy.symm ▸ hc
    obtain ⟨e,_,he⟩ := (footprint_mem ..).mp hc'
    have hc'' : copyOf (mate x.val).1 ∈ classCopies p.circle (fun a => copyOf a.1) c := by
      simp only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨⟨(mate x.val).1,e⟩,he,rfl⟩
    have ht := hcover hc''
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    apply (mem_copyRows ..).mpr ⟨hy,ht.resolve_left ?_⟩
    intro hz
    exact (partner x.val).1 (row_eq_of_block_footprint p _ _
      ((hdj _ _ (partner x.val).2 (hx.2.trans hz.symm)).symm) (hy.trans hx.1.symm))
  have hr : classCopies p.circle (fun a => copyOf a.1) c ⊆ {j,i} := by rwa [Finset.pair_comm]
  let e : (firstCopyRows p.circle Z i : Type) ≃ firstCopyRows p.circle Z j :=
    { toFun := fun x => ⟨mate x.val,next hij hcopies x⟩
      invFun := fun x => ⟨mate x.val,next (Ne.symm hij) hr x⟩
      left_inv := fun x => Subtype.ext (inv x.val)
      right_inv := fun x => Subtype.ext (inv x.val) }
  refine ⟨⟨e,?_⟩,?_⟩
  · intro x y
    constructor
    · intro hs
      have hne : y.val ≠ x.val := fun he => hij (((mem_copyRows ..).mp x.property).2.symm.trans
        ((congrArg (fun z : Rows => copyOf z.1) he).symm.trans ((mem_copyRows ..).mp y.property).2))
      exact Subtype.ext ((hm x.val).unique (partner _) ⟨hne,hs⟩)
    · rintro rfl
      exact (partner x.val).2
  · rw [Fintype.card_equiv e,Fintype.card_coe]
    exact (Nat.factorial_le (firstCopyRows_card_le_two ts p Z i)).trans_eq (by decide)

/-- Global columns seen in at least three of the eight copies. -/
noncomputable def firstBranchCircles {ts : Positions → DerivationTree}
    (r : Setoid (CircleOccurrence (Shapes ts))) : Finset (Quotient r) :=
  Finset.univ.filter fun c => 2 < (classCopies r (fun x => copyOf x.1) c).card

private theorem branch_column_occurrences {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    (Finset.univ.filter fun c : CircleOccurrence (Shapes (fun i => (w i).val)) =>
      Quotient.mk p.circle c ∈ firstBranchCircles p.circle).card ≤ 36 := by
  let ts := fun i => (w i).val
  let B := firstBranchCircles p.circle
  let V := classCopies p.circle (fun x => copyOf x.1)
  let U := Finset.univ.filter fun c : CircleOccurrence (Shapes ts) => Quotient.mk p.circle c ∈ B
  have hB (x : U) : Quotient.mk p.circle x.val ∈ B := (Finset.mem_filter.mp x.property).2
  have hV (x : U) : copyOf x.val.1 ∈ V (Quotient.mk p.circle x.val) := by
    simp only [V,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨x.val,rfl,rfl⟩
  let Code := Σ c : B, ↥(V c.val) × Fin 2
  let enc (x : U) : Code := ⟨⟨Quotient.mk p.circle x.val,hB x⟩,⟨copyOf x.val.1,hV x⟩,
    (finProdFinEquiv.symm x.val.1).2⟩
  have hinj : Function.Injective enc := by
    intro x y h
    have hc : Quotient.mk p.circle x.val = Quotient.mk p.circle y.val := congrArg (fun z : Code => z.1.val) h
    have he : x.val.1 = y.val.1 := finProdFinEquiv.symm.injective (Prod.ext
      (congrArg (fun z : Code => z.2.1.val) h) (congrArg (fun z : Code => z.2.2) h))
    apply Subtype.ext
    obtain ⟨⟨i,a⟩,hx⟩ := x
    obtain ⟨⟨j,b⟩,hy⟩ := y
    change i = j at he
    subst j
    exact congrArg (Sigma.mk i) (p.circle_injective i a b (Quotient.exact hc))
  obtain ⟨_,hs,hcard⟩ := first_minimum_copy_budget w p hp
  have hsum : (∑ c ∈ B, ((V c).card-2)) ≤ 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans_eq hs
  have hsum' : (∑ c ∈ B, (V c).card) ≤ 18 := by
    have he : (∑ c ∈ B, (V c).card) = ∑ c ∈ B, ((V c).card-2+2) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hpos : 2 < (V c).card := (Finset.mem_filter.mp hc).2
      omega
    rw [he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    change (∑ c ∈ B, ((V c).card-2)) + B.card*2 ≤ 18
    change B.card ≤ 6 at hcard
    omega
  have hcode : Fintype.card Code = (∑ c ∈ B, (V c).card)*2 := by
    simp only [Code,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
      ←Finset.sum_mul,Finset.sum_coe_sort B (fun c => (V c).card)]
  have hh := Fintype.card_le_of_injective enc hinj
  rw [hcode,Fintype.card_coe] at hh
  exact hh.trans (Nat.mul_le_mul_right 2 hsum')

private theorem rows_on_columns {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (B : Finset (Quotient p.circle)) :
    4*(Finset.univ.filter fun x : SquareOccurrence (Shapes ts) => firstRowFootprint p.circle x ⊆ B).card ≤
      2*(Finset.univ.filter fun x : CircleOccurrence (Shapes ts) => Quotient.mk p.circle x ∈ B).card := by
  let row (x : SquareOccurrence (Shapes ts)) := firstRowFootprint p.circle x ⊆ B
  let col (c : CircleOccurrence (Shapes ts)) := Quotient.mk p.circle c ∈ B
  have hrow (i : Positions) (a : Fin (Shapes ts i).squares) :
      4*(if row ⟨i,a⟩ then 1 else 0) ≤
        ∑ e : Fin (Shapes ts i).circles, if col ⟨i,e⟩ then (Shapes ts i).index a e else 0 := by
    by_cases ha : row ⟨i,a⟩
    · rw [ite_eq_left ha,mul_one]
      apply (Cactus.encode_row_sum (ts i) a).symm.le.trans
      apply Finset.sum_le_sum
      intro e _
      split_ifs with he
      · exact le_rfl
      · exact Nat.le_zero.mpr (by
          by_contra hpos
          exact he (ha ((footprint_mem ..).mpr ⟨e,hpos,rfl⟩)))
    · rw [ite_eq_right ha,mul_zero]
      exact Nat.zero_le _
  have hcol (i : Positions) (e : Fin (Shapes ts i).circles) :
      (∑ a : Fin (Shapes ts i).squares, if col ⟨i,e⟩ then (Shapes ts i).index a e else 0) ≤
        2*(if col ⟨i,e⟩ then 1 else 0) := by
    by_cases he : col ⟨i,e⟩
    · simp only [he,ite_true,mul_one]
      exact encoded_column_sum_le_two (ts i) e
    · simp only [he,ite_false,Finset.sum_const_zero,mul_zero,le_refl]
  have hi (i : Positions) :
      4*(∑ a : Fin (Shapes ts i).squares, if row ⟨i,a⟩ then 1 else 0) ≤
        2*(∑ c : Fin (Shapes ts i).circles, if col ⟨i,c⟩ then 1 else 0) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => hrow i a).trans ((Finset.sum_comm ..).le.trans (Finset.sum_le_sum fun c _ => hcol i c))
  have hr := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [←Finset.mul_sum,←Finset.mul_sum] at hr
  simpa only [Finset.card_filter,Fintype.sum_sigma] using hr

/-- At most eighteen rows have all their positive edges on columns that visit
three or more copies. -/
theorem first_minimum_branch_only_rows_card {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    (Finset.univ.filter fun x : SquareOccurrence (Shapes (fun i => (w i).val)) =>
      firstRowFootprint p.circle x ⊆ firstBranchCircles p.circle).card ≤ 18 := by
  have hr := rows_on_columns p (firstBranchCircles p.circle)
  have hn := branch_column_occurrences w p hp
  omega

/-- At most thirty-three rows have all four slots on columns that appear in
at least three original trees. Applies even in the presence of shared rows. -/
theorem first_minimum_tree_branch_only_rows_card {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    (Finset.univ.filter fun x : SquareOccurrence (Shapes (fun i => (w i).val)) =>
      firstRowFootprint p.circle x ⊆ exceptionalCircles p).card ≤ 33 := by
  obtain ⟨hz,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hw := overlapMoment_ne_zero_of_witness (fun i => (w i).val) (d:=1) (by decide) p W
  have he := weightedMiddleTotal_eq_deficit (fun i => (w i).val) 1 p hw
  rw [hz] at he
  change (weightedMiddleTotal p : ℤ) = 22 at he
  have hs : weightedMiddleTotal p = 22 := by omega
  have hc := exceptionalCircleOccurrences_card_le_three_middle p
  have hr := rows_on_columns p (exceptionalCircles p)
  change 4*_ ≤ 2*(exceptionalCircleOccurrences p).card at hr
  unfold weightedMiddleTotal at hs
  simp only [Finset.sum_add_distrib] at hs
  omega

private theorem row_only_two {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    {i j : Fin k} (a : Fin (τ i).squares) (b : Fin (τ j).squares) (hij : i ≠ j)
    (hj : Quotient.mk p.square ⟨j,b⟩ = Quotient.mk p.square ⟨i,a⟩)
    (hcard : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i,a⟩)).card ≤ 2)
    (t : Fin k) (u : Fin (τ t).squares)
    (hu : Quotient.mk p.square ⟨t,u⟩ = Quotient.mk p.square ⟨i,a⟩) : t = i ∨ t = j := by
  exact pair_exhausts hcard ((mem_appearanceBlocks_iff ..).mpr ⟨⟨i,a⟩,rfl,rfl⟩)
    ((mem_appearanceBlocks_iff ..).mpr ⟨⟨j,b⟩,rfl,hj⟩) hij t ((mem_appearanceBlocks_iff ..).mpr ⟨⟨t,u⟩,rfl,hu⟩)

/-- A square living in at most two tree blocks has one other representative.
No separation of rows within a two-tree copy is required. -/
theorem first_row_partner_of_two_blocks {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (x : SquareOccurrence (Shapes ts))
    (hcard : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square x)).card ≤ 2) :
    ∃! y, y ≠ x ∧ p.square.r x y := by
  obtain ⟨i,a⟩ := x
  have hw := overlapMoment_ne_zero_of_witness ts (d:=1) (by decide) p W
  obtain ⟨j,hji,b,hb⟩ := square_occurrence_repeats 1 p (fun t => Cactus.encode_index_le_two (ts t))
    (fun t => Cactus.encode_square_not_isolated (ts t)) hw i a
  refine ⟨⟨j,b⟩,⟨fun e => hji (congrArg Sigma.fst e),hb⟩,?_⟩
  rintro ⟨l,u⟩ ⟨hne,hs⟩
  rcases row_only_two p a b (Ne.symm hji) (Quotient.sound hb).symm hcard l u (Quotient.sound hs).symm with he|he
  · subst l
    exact False.elim (hne (congrArg (Sigma.mk i) ((p.square_injective i a u hs).symm)))
  · subst l
    exact congrArg (Sigma.mk j) (p.square_injective j u b (p.square.trans (p.square.symm hs) hb))

/-- A square class living in at most two trees transports its full column
footprint, including pairs of rows within the same copy. -/
theorem first_row_footprint_of_two_blocks {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (x y : SquareOccurrence (Shapes ts))
    (hs : p.square.r x y)
    (hcard : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square x)).card ≤ 2) :
    firstRowFootprint p.circle x = firstRowFootprint p.circle y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  by_cases hi : i = j
  · subst j
    rw [p.square_injective i a b hs]
  let E := W.regularRowTransport i j hi a b (Quotient.sound hs).symm
    (row_only_two p a b hi (Quotient.sound hs).symm hcard)
  ext z
  rw [footprint_mem,footprint_mem]
  constructor
  · rintro ⟨c,hc,rfl⟩
    let s : (Shapes ts i).RowSlot a := ⟨c,⟨0,Nat.pos_of_ne_zero hc⟩⟩
    exact ⟨(E.val s).1,Nat.ne_of_gt (Nat.zero_lt_of_lt (E.val s).2.isLt),E.property s⟩
  · rintro ⟨c,hc,rfl⟩
    let s : (Shapes ts j).RowSlot b := ⟨c,⟨0,Nat.pos_of_ne_zero hc⟩⟩
    have he := E.property (E.val.symm s)
    rw [E.val.apply_symm_apply] at he
    exact ⟨(E.val.symm s).1,Nat.ne_of_gt (Nat.zero_lt_of_lt (E.val.symm s).2.isLt),he.symm⟩

/-- Every square in a minimum word without square separators appears in at most
two original tree positions. -/
theorem first_minimum_rows_two_of_no_separator {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (hsep : squareSeparatorBlocks p = ∅)
    (s : Quotient p.square) : (appearanceBlocks p.square Sigma.fst s).card ≤ 2 := by
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  let ts := fun i => (w i).val
  have hw := overlapMoment_ne_zero_of_witness ts (d:=1) (by decide) p W
  have he := exceptionalClasses_card_le_middleOccurrences p.square Sigma.fst
  rw [middle_rows_eq_separator_roots ts p hw (by rw [hm,hz]; norm_num),rootRowSupport_card,hsep,Finset.card_empty] at he
  by_contra! h
  have hmem : s ∈ exceptionalClasses p.square Sigma.fst :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  exact Finset.notMem_empty s ((Finset.card_eq_zero.mp (Nat.le_zero.mp he)) ▸ hmem)

end EllipsoidFitting.Roadmap.ShortCollision
