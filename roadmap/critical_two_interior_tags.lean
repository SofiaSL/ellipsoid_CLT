import roadmap.critical_occupied_separator

/-! # Counting the two surviving cut coordinates in a contracted cactus pair -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private mkCount mkMode from roadmap.critical_diagonal_two_columns
open private mixed_row_shared invisible_degrees_eq from roadmap.critical_visible_interface
open private two_endpoint_mixed_column from roadmap.critical_matrix_interface
open private live_glue_of_uncrossed from roadmap.critical_occupied_separator
open private boundary_unit from roadmap.critical_single_column
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- Two occupied output rows can be joined through a single surviving
coordinate outside the forbidden set. -/
private def visibleStep (F : Fin m → Fin d → Fin 5) (ban : Finset (Fin d)) (r s : Fin m) : Prop :=
  ∃ c,c∉ban ∧ F r c≠0 ∧ F s c≠0

private abbrev visibleReach (F : Fin m → Fin d → Fin 5) (ban : Finset (Fin d)) :=
  Relation.ReflTransGen (visibleStep F ban)

private theorem active_rows_monochrome (z : PairRecord f d m) {K} (valid : ValidCellContractions z K)
    (rows : visibleSharedRows z K=∅) (H : FourierIndex d m) (side : H=leftF z ∨ H=rightF z)
    {r : Fin m} (live : ∃j,remainingOccupiedIndex z K r j≠0 ∧ H r j≠0) {c : Fin d} (hi : H r c≠0) :
    remainingOccupiedIndex z K r c≠0 := by
  intro erased
  have gl : leftF z r c≠0 := by
    rcases side with h|h
    · rwa [←h]
    · rw [invisible_degrees_eq z valid erased,←h];exact hi
  have shared := mixed_row_shared z valid ⟨_,erased,gl⟩ (side.elim
    (fun e => Or.inl (e ▸ live)) (fun e => Or.inr (e ▸ live)))
  simpa only [rows,Finset.notMem_empty] using shared

/-- From the observed root of either constituent one can reach the other
cut column while avoiding the prescribed one. This uses the true cactus
two-column cut inequality on its reachable surviving rows. -/
private theorem other_cut_accessible (z : PairRecord f d m) {K} (valid : ValidCellContractions z K)
    (rows : visibleSharedRows z K=∅) {q u : Fin d} (diff : q≠u)
    (pins : pinnedInterfaceColumns z K={q,u}) (t : DerivationTree)
    (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨
        (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (glue : z.glue=cs (T t).left ∨ z.glue=cs (T t).right)
    (hidden : ∃r c,remainingOccupiedIndex z K (rs r) (cs c)=0 ∧ 0<(T t).index r c)
    (root : Fin (T t).squares) (live : ∃c,remainingOccupiedIndex z K (rs root) (cs c)≠0 ∧ 0<(T t).index root c) :
    ∃s,visibleReach (remainingOccupiedIndex z K) {z.glue,q} (rs root) s ∧ remainingOccupiedIndex z K s u≠0 := by
  classical
  let F := remainingOccupiedIndex z K
  let G := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let Live (s : Fin (T t).squares) := ∃ c,F (rs s) (cs c)≠0 ∧ 0<(T t).index s c
  let Reach := visibleReach F {z.glue,q} (rs root)
  let S := Finset.univ.filter (fun s => Live s ∧ Reach (rs s))
  have positive {r c} (hi : 0<(T t).index r c) : G (rs r) (cs c)≠0 :=
    fun eq => hi.ne' ((congrArg Fin.val ((T t).placedIndex_apply (Cactus.encode_index_le_two t) rs cs r c)).symm.trans (congrArg Fin.val eq))
  have all {r c} (hl : Live r) (hi : 0<(T t).index r c) : F (rs r) (cs c)≠0 := by
    obtain ⟨a,fa,ga⟩ := hl
    exact active_rows_monochrome z valid rows G side ⟨cs a,fa,positive ga⟩ (positive hi)
  have ne : S.Nonempty := ⟨root,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,.refl⟩⟩
  obtain ⟨a,b,er,pa⟩ := hidden
  have proper : ∃s,s∉S := ⟨a, fun ha => all (Finset.mem_filter.mp ha).2.1 pa er⟩
  have lower := two_le_rowCutColumns t S ne proper
  have cut {c} (hc : c∈rowCutColumns t S) : cs c=q ∨ (cs c=u ∧ ∃s,Reach s ∧ F s u≠0) := by
    obtain ⟨r,hr,s,hs,pr,ps⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨lr,rr⟩ := (Finset.mem_filter.mp hr).2
    have unequal : r≠s := fun e => hs (e ▸ hr)
    have nonroot : cs c≠z.glue := by
      rintro eq
      have idx : ∀ x,(T t).index x c=if (x:ℕ)=0 then 1 else 0 := by
        intro x
        rcases glue with h|h
        · rw [cs.injective (eq.trans h)]
          exact (Cactus.encode_rootedBoundary t x).1
        · rw [cs.injective (eq.trans h)]
          exact (Cactus.encode_rootedBoundary t x).2
      have rz : (r:ℕ)=0 := by by_contra h;rw [idx,if_neg h] at pr;exact Nat.lt_irrefl _ pr
      have sz : (s:ℕ)=0 := by by_contra h;rw [idx,if_neg h] at ps;exact Nat.lt_irrefl _ ps
      exact unequal (Fin.ext (rz.trans sz.symm))
    by_cases cross : cs c=q
    · exact Or.inl cross
    have active := all lr pr
    have outside : cs c∉({z.glue,q} : Finset _) := fun h => (Finset.mem_insert.mp h).elim nonroot (fun hq => cross (Finset.mem_singleton.mp hq))
    have e : F (rs s) (cs c)=0 := by
      by_contra nx
      have link : visibleStep F {z.glue,q} (rs r) (rs s) := ⟨cs c,outside,active,nx⟩
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,nx,ps⟩,rr.tail link⟩)
    have ls : leftF z (rs s) (cs c)≠0 := by
      rcases side with h|h
      · rw [←h];exact positive ps
      · rw [invisible_degrees_eq z valid e,←h];exact positive ps
    have col := two_endpoint_mixed_column z valid ⟨rs s,e,ls⟩
      (side.elim (fun h => Or.inl ⟨rs r,active,h ▸ positive pr⟩) (fun h => Or.inr ⟨rs r,active,h ▸ positive pr⟩))
    rw [pins] at col
    have target : cs c=u := (Finset.mem_insert.mp col).elim (fun h => (cross h).elim) (fun h => Finset.mem_singleton.mp h)
    exact Or.inr ⟨target,rs r,rr,target ▸ active⟩
  by_contra! impossible
  have small : (rowCutColumns t S).image cs ⊆ ({q} : Finset _) := by
    intro j hj
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hj
    rcases cut hc with equal|⟨_,s,reach,active⟩
    · exact Finset.mem_singleton.mpr equal
    · exact (active (impossible s reach)).elim
  have H := Finset.card_le_card small
  rw [Finset.card_image_of_injective _ cs.injective,Finset.card_singleton] at H
  omega

private theorem reverse_visible {F : Fin m → Fin d → Fin 5} {ban : Finset (Fin d)} {r s : Fin m}
    (path : visibleReach F ban r s) : visibleReach F ban s r := by
  induction path with
  | refl => exact .refl
  | tail _ step rev =>
    obtain ⟨c,hc,live₁,live₂⟩ := step
    exact rev.head ⟨c,hc,live₂,live₁⟩

/-- Removing either of the two interior cut coordinates leaves the two
physical roots connected through the other cut in the observed Wick mode. -/
private theorem two_cut_root_reach (z : PairRecord f d m) (overlap : ¬cellsDisjoint z.2.2)
    {K} (valid : ValidCellContractions z K) (rows : visibleSharedRows z K=∅)
    (separate : z.source∉sharedCols z ∧ z.target∉sharedCols z)
    {q u : Fin d} (diff : q≠u) (pins : interiorInterfaceColumns z K={q,u}) :
    visibleReach (remainingOccupiedIndex z K) {z.glue,q}
      (z.2.2.leftSquare (glueRoot z.1.val)) (z.2.2.rightSquare (glueRoot z.2.1.val)) := by
  classical
  let F := remainingOccupiedIndex z K
  have full : pinnedInterfaceColumns z K={q,u} := by
    change interiorInterfaceColumns z K ∪ ({z.source,z.target}∩sharedCols z)=_
    have emp : ({z.source,z.target}∩sharedCols z)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨mem,both⟩ := Finset.mem_inter.mp hc
      rcases Finset.mem_insert.mp mem with eq|h
      · exact separate.1 (eq ▸ both)
      · exact separate.2 (Finset.mem_singleton.mp h ▸ both)
    rw [emp,Finset.union_empty,pins]
  have mem : u∈interiorInterfaceColumns z K := by rw [pins];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ug : u≠z.glue := (Finset.mem_filter.mp (Finset.mem_erase.mp mem).2).2.2.1
  have allowed : u∉({z.glue,q} : Finset _) := fun h => (Finset.mem_insert.mp h).elim ug (fun hp => diff (Finset.mem_singleton.mp hp).symm)
  have common : ∃s c,leftF z s c≠0 ∧ rightF z s c≠0 := by
    by_contra! none
    exact overlap (fun s c => (em (leftF z s c=0)).elim Or.inl (fun h => Or.inr (none s c h)))
  obtain ⟨s,c,hl,hr⟩ := common
  have hidden : F s c=0 := by
    by_contra live
    have mem : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,live,hl⟩,c,live,hr⟩
    simpa only [rows,Finset.notMem_empty] using mem
  have lost (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
      (ha : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0) :
      ∃a b,F (rs a) (cs b)=0 ∧ 0<(T t).index a b := by
    have sr : s∈Set.range rs := by by_contra h;exact ha ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _)
    have cr : c∈Set.range cs := by by_contra h;exact ha ((T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
    obtain ⟨a,ea⟩ := sr
    obtain ⟨b,eb⟩ := cr
    refine ⟨a,b,by rw [ea,eb];exact hidden,Nat.pos_of_ne_zero (fun hn => ha (Fin.ext ?_))⟩
    rw [←ea,←eb,(T t).placedIndex_apply]
    exact hn
  obtain ⟨⟨x,fx,lx⟩,y,fy,ry⟩ := live_glue_of_uncrossed z valid rows (Or.inl separate.1)
  let t := z.1.val
  let v := z.2.1.val
  have leftrow : x=z.2.2.leftSquare (glueRoot t) := by
    have lk := boundary_unit t z.2.2.leftSquare z.2.2.leftCircle (T t).right (Or.inr rfl) x
    change leftF z x z.glue=_ at lk
    by_contra ne
    exact lx (lk.trans (if_neg ne))
  have rightrow : y=z.2.2.rightSquare (glueRoot v) := by
    have rk := boundary_unit v z.2.2.rightSquare z.2.2.rightCircle (T v).left (Or.inl rfl) y
    rw [←z.2.2.glue] at rk
    change rightF z y z.glue=_ at rk
    by_contra ne
    exact ry (rk.trans (if_neg ne))
  have L := other_cut_accessible z valid rows diff full t z.2.2.leftSquare z.2.2.leftCircle
    (Or.inl rfl) (Or.inr rfl) (lost t _ _ hl) (glueRoot t)
    ⟨(T t).right,leftrow ▸ fx,(Nat.zero_lt_one.trans_eq
      (((Cactus.encode_rootedBoundary t (glueRoot t)).2.trans (if_pos rfl)).symm))⟩
  have R := other_cut_accessible z valid rows diff full v z.2.2.rightSquare z.2.2.rightCircle
    (Or.inr rfl) (Or.inl z.2.2.glue) (lost v _ _ hr) (glueRoot v)
    ⟨(T v).left,by rw [←z.2.2.glue,←rightrow];exact fy,
      Nat.zero_lt_one.trans_eq (((Cactus.encode_rootedBoundary v (glueRoot v)).1.trans (if_pos rfl)).symm)⟩
  obtain ⟨a,pathA,fa⟩ := L
  obtain ⟨b,pathB,fb⟩ := R
  exact (pathA.tail ⟨u,allowed,fa,fb⟩).trans (reverse_visible pathB)

/-- The F-visible rows of each input form one side of the observed cut.
The two interior names exhaust the possible crossing labels when the
two exterior columns are not shared. -/
private theorem native_two_cut_sides (z : PairRecord f d m) {K} (valid : ValidCellContractions z K)
    (rows : visibleSharedRows z K=∅) (sep : z.source∉sharedCols z ∧ z.target∉sharedCols z) :
    let F := remainingOccupiedIndex z K
    let l := z.2.2.leftSquare (glueRoot z.1.val)
    let r := z.2.2.rightSquare (glueRoot z.2.1.val)
    let side (n : ℕ) (a b : Fin m) := ∃P : Finset (Fin m),a∈P ∧ b∉P ∧ P.card≤ n ∧
      ∀x∈P,∀y∉P,∀c,c≠z.glue → F x c≠0 → F y c≠0 → c∈interiorInterfaceColumns z K
    side z.1.val.cost l r ∧ side z.2.1.val.cost r l := by
  classical
  intro F l r side
  let L := Finset.univ.filter (fun s => ∃c,F s c≠0 ∧ leftF z s c≠0)
  let R := Finset.univ.filter (fun s => ∃c,F s c≠0 ∧ rightF z s c≠0)
  have disjoint {s} (ls : s∈L) (rs : s∈R) : False := by
    have mem : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ls).2,(Finset.mem_filter.mp rs).2⟩
    simpa only [rows,Finset.notMem_empty] using mem
  have input {s c} (live : F s c≠0) : leftF z s c≠0 ∨ rightF z s c≠0 := by
    by_cases hl : leftF z s c=0
    · exact Or.inr (fun hr => live (Fin.ext (by simp [F,remainingOccupiedIndex,occupiedLeadingIndex,hl,hr])))
    · exact Or.inl hl
  have inL {s c} (live : F s c≠0) (hl : leftF z s c≠0) : s∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,live,hl⟩
  have inR {s c} (live : F s c≠0) (hr : rightF z s c≠0) : s∈R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,live,hr⟩
  have cross {x y c} (lx : x∈L) (ry : y∈R) (cg : c≠z.glue) (fx : F x c≠0) (fy : F y c≠0) : c∈interiorInterfaceColumns z K := by
    have hl : leftF z x c≠0 := (input fx).resolve_right (fun h => disjoint lx (inR fx h))
    have hr : rightF z y c≠0 := (input fy).resolve_left (fun h => disjoint (inL fy h) ry)
    have shared : c∈sharedCols z := (mem_shared z c).mpr ⟨by by_contra e;exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ e),
      by by_contra e;exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ e)⟩
    exact Finset.mem_erase.mpr ⟨fun e => sep.2 (e ▸ shared),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e => sep.1 (e ▸ shared),cg,⟨x,fx,hl⟩,y,fy,hr⟩⟩
  obtain ⟨⟨a,fa,la⟩,b,fb,rb⟩ := live_glue_of_uncrossed z valid rows (Or.inl sep.1)
  have aeq : a=l := by
    by_contra ne
    exact la ((boundary_unit _ _ _ _ (Or.inr rfl) a).trans (if_neg ne))
  have beq : b=r := by
    by_contra ne
    apply rb
    rw [show z.glue=z.2.2.rightCircle (T _).left from z.2.2.glue]
    exact (boundary_unit _ _ _ _ (Or.inl rfl) b).trans (if_neg ne)
  have ls : l∈L := aeq ▸ inL fa la
  have rs : r∈R := beq ▸ inR fb rb
  have range_bound (t : DerivationTree) (p : Fin (T t).squares ↪ Fin m) (S : Finset (Fin m))
      (sub : ∀s∈S,s∈Set.range p) : S.card≤ t.cost := by
    have inc : S⊆Finset.univ.image p := by
      intro s hs
      obtain ⟨v,hv⟩ := sub s hs
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩
    have bound : S.card≤(T t).squares := by
      simpa only [Finset.card_image_of_injective _ p.injective,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card inc
    exact bound.trans_eq (Cactus.encode_squares t)
  refine ⟨⟨L,ls,fun h => disjoint h rs,?_,?_⟩,⟨R,rs,disjoint ls,?_,?_⟩⟩
  · apply range_bound z.1.val z.2.2.leftSquare
    intro s hs
    obtain ⟨c,_,hc⟩ := (Finset.mem_filter.mp hs).2
    by_contra outside
    exact hc ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ outside _)
  · intro x hx y hy c cg fx fy
    exact cross hx (inR fy ((input fy).resolve_left (fun hl => hy (inL fy hl)))) cg fx fy
  · apply range_bound z.2.1.val z.2.2.rightSquare
    intro s hs
    obtain ⟨c,_,hc⟩ := (Finset.mem_filter.mp hs).2
    by_contra outside
    exact hc ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ outside _)
  · intro x hx y hy c cg fx fy
    exact cross (inL fy ((input fy).resolve_right (fun hr => hy (inR fy hr)))) hx cg fy fx

private theorem uncrossed_exterior_mode (z : PairRecord f d m) {K} (valid : ValidCellContractions z K)
    (sep : z.source∉sharedCols z ∧ z.target∉sharedCols z) (s : Fin m) :
    (remainingOccupiedIndex z K s z.source≠0 ↔ s=z.2.2.leftSquare (glueRoot z.1.val)) ∧
    (remainingOccupiedIndex z K s z.target≠0 ↔ s=z.2.2.rightSquare (glueRoot z.2.1.val)) := by
  have nr : z.source∉Set.range z.2.2.rightCircle := fun e => sep.1 ((mem_shared z _).mpr ⟨⟨_,rfl⟩,e⟩)
  have nl : z.target∉Set.range z.2.2.leftCircle := fun e => sep.2 ((mem_shared z _).mpr ⟨e,⟨_,rfl⟩⟩)
  have rl : rightF z s z.source=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ nr
  have lr : leftF z s z.target=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ nl
  have left := boundary_unit z.1.val z.2.2.leftSquare z.2.2.leftCircle (T _).left (Or.inl rfl) s
  have right := boundary_unit z.2.1.val z.2.2.rightSquare z.2.2.rightCircle (T _).right (Or.inr rfl) s
  change leftF z s z.source=_ at left
  change rightF z s z.target=_ at right
  have ki := (valid s z.source).2
  have kj := (valid s z.target).1
  rw [rl] at ki
  rw [lr] at kj
  have iz : K s z.source=0 := Nat.le_zero.mp ki
  have jz : K s z.target=0 := Nat.le_zero.mp kj
  constructor
  · simp only [remainingOccupiedIndex,occupiedLeadingIndex,rl,iz,Nat.mul_zero,Nat.sub_zero,Fin.val_zero,Nat.add_zero,
      left,ne_eq,Fin.ext_iff,Fin.val_ofNat];split_ifs <;> simp_all
  · simp only [remainingOccupiedIndex,occupiedLeadingIndex,lr,jz,Nat.mul_zero,Nat.sub_zero,Fin.val_zero,Nat.zero_add,
      right,ne_eq,Fin.ext_iff,Fin.val_ofNat];split_ifs <;> simp_all

/-- In a connected observed support, one list of at most n column names
hits every cut whose source side contains at most n rows. Grow a connected
set one row at a time and retain the name witnessing each newly added row. -/
private theorem short_crossing_names (F : Fin m → Fin d → Fin 5) (ban : Finset (Fin d))
    {r s : Fin m} (connected : visibleReach F ban r s) (n : ℕ) :
    ∃ Q : Finset (Fin d), Q.card≤ n ∧ ∀ P : Finset (Fin m), r∈P → s∉P → P.card≤ n →
      ∃a∈P,∃b∉P,∃c∈Q,c∉ban ∧ F a c≠0 ∧ F b c≠0 := by
  classical
  have grow (U : Finset (Fin m)) (hr : r∈U) (hs : s∉U) :
      ∃a∈U,∃b∉U,visibleStep F ban a b := by
    by_contra! closed
    have preserve {x} (h : visibleReach F ban r x) : x∈U := by
      induction h with
      | refl => exact hr
      | tail _ step prev =>
        by_contra outside
        exact closed _ prev _ outside step
    exact hs (preserve connected)
  have aux (k : ℕ) (U : Finset (Fin m)) (hr : r∈U) :
      ∃ Q : Finset (Fin d), Q.card≤ k ∧ ∀ P : Finset (Fin m), U⊆P → s∉P → P.card< U.card+k →
        ∃a∈P,∃b∉P,∃c∈Q,c∉ban ∧ F a c≠0 ∧ F b c≠0 := by
    induction k generalizing U with
    | zero =>
      refine ⟨∅,by simp,?_⟩
      intro P inc hs small
      exact (Nat.not_lt_of_ge (Finset.card_le_card inc) (by simpa using small)).elim
    | succ k ih =>
      by_cases hs : s∈U
      · exact ⟨∅,by simp,fun P inc hout _ => (hout (inc hs)).elim⟩
      obtain ⟨a,ha,b,hb,c,allowed,fa,fb⟩ := grow U hr hs
      obtain ⟨Q,cost,hit⟩ := ih (insert b U) (Finset.mem_insert_of_mem hr)
      refine ⟨insert c Q,(Finset.card_insert_le ..).trans (by omega),?_⟩
      intro P inc miss small
      by_cases inside : b∈P
      · have less : P.card<(insert b U).card+k := by rw [Finset.card_insert_of_notMem hb];omega
        obtain ⟨x,hx,y,hy,u,hu,ok,fx,fy⟩ := hit P (Finset.insert_subset inside inc) miss less
        exact ⟨x,hx,y,hy,u,Finset.mem_insert_of_mem hu,ok,fx,fy⟩
      · exact ⟨a,inc ha,b,inside,c,Finset.mem_insert_self ..,allowed,fa,fb⟩
  obtain ⟨Q,size,hit⟩ := aux n {r} (Finset.mem_singleton_self _)
  refine ⟨Q,size,?_⟩
  intro P hr hs small
  apply hit P (Finset.singleton_subset_iff.mpr hr) hs
  rw [Finset.card_singleton]
  omega

/-- A set of two exceptional coordinates separating the observed roots is
determined by two successive choices from lists of size at most n, provided
the roots still communicate after forbidding either exceptional column. -/
private theorem two_cut_name_count (F : Fin m → Fin d → Fin 5) (g : Fin d) (r s : Fin m) (n : ℕ)
    (E : Finset (Finset (Fin d))) (valid : ∀ Q∈E,
      Q.card=2 ∧ visibleReach F {g} r s ∧
      (∀q∈Q,visibleReach F {g,q} r s) ∧
      ∃P : Finset (Fin m),r∈P ∧ s∉P ∧ P.card≤ n ∧
        ∀a∈P,∀b∉P,∀c,c≠g → F a c≠0 → F b c≠0 → c∈Q) :
    E.card≤ n^2 := by
  classical
  by_cases empty : E=∅
  · simp [empty]
  obtain ⟨Q₀,hQ₀⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨C,hC,hCcross⟩ := short_crossing_names F {g} (valid Q₀ hQ₀).2.1 n
  have first (Q) (hQ : Q∈E) : ∃q∈C,q∈Q := by
    obtain ⟨P,hr,hs,cap,cut⟩ := (valid Q hQ).2.2.2
    obtain ⟨a,ha,b,hb,c,hc,ok,fa,fb⟩ := hCcross P hr hs cap
    exact ⟨c,hc,cut a ha b hb c (fun e => ok (Finset.mem_singleton.mpr e)) fa fb⟩
  have second (q) : ∃ D : Finset (Fin d), D.card≤ n ∧ ∀Q∈E,q∈Q → ∃u∈D,Q={q,u} := by
    by_cases used : ∃Q∈E,q∈Q
    · obtain ⟨Q,hQ,hq⟩ := used
      obtain ⟨D,size,cross⟩ := short_crossing_names F {g,q} ((valid Q hQ).2.2.1 q hq) n
      refine ⟨D,size,?_⟩
      intro B hB hqB
      obtain ⟨P,hr,hs,cap,cut⟩ := (valid B hB).2.2.2
      obtain ⟨a,ha,b,hb,u,hu,ok,fa,fb⟩ := cross P hr hs cap
      have ng : u≠g := fun e => ok (Finset.mem_insert.mpr (Or.inl e))
      have nq : q≠u := fun e => ok (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e.symm)))
      have inc : ({q,u} : Finset _)⊆B := Finset.insert_subset hqB (Finset.singleton_subset_iff.mpr (cut a ha b hb u ng fa fb))
      have same := Finset.eq_of_subset_of_card_le inc (by rw [(valid B hB).1,Finset.card_pair nq])
      exact ⟨u,hu,same.symm⟩
    · exact ⟨∅,by simp,fun Q hQ hq => (used ⟨Q,hQ,hq⟩).elim⟩
  choose D size cover using second
  have inc : E⊆C.biUnion (fun q => (D q).image (fun u => ({q,u} : Finset _))) := by
    intro Q hQ
    obtain ⟨q,hq,mem⟩ := first Q hQ
    obtain ⟨u,hu,eq⟩ := cover q Q hQ mem
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨u,hu,eq.symm⟩⟩
  calc
    E.card ≤ _ := Finset.card_le_card inc
    _ ≤ C.card*n := Finset.card_biUnion_le_card_mul _ _ _ (fun q _ => Finset.card_image_le.trans (size q))
    _ ≤ n^2 := by rw [pow_two];exact Nat.mul_le_mul_right n hC

/-- For fixed exterior labels, fixed observed Hermite mode and fixed
joining name, the number of two-column interfaces is controlled by the
smaller constituent, even when the other tree has arbitrarily high cost. -/
theorem two_interior_interface_count (F : Fin m → Fin d → Fin 5) (i j g : Fin d)
    (n₁ n₂ : ℕ) (E : Finset (MarkedPair f d m))
    (good : ∀o∈E,
      o.1.source=i ∧ o.1.target=j ∧ o.1.glue=g ∧ mkMode o.1 o.2=F ∧
      ¬cellsDisjoint o.1.2.2 ∧ ValidCellContractions o.1 (mkCount o.2) ∧
      visibleSharedRows o.1 (mkCount o.2)=∅ ∧ o.1.source∉sharedCols o.1 ∧ o.1.target∉sharedCols o.1 ∧
      (interiorInterfaceColumns o.1 (mkCount o.2)).card=2 ∧
      o.1.1.val.cost≤ n₁ ∧ o.1.2.1.val.cost≤ n₂) :
    (E.image (fun o => interiorInterfaceColumns o.1 (mkCount o.2))).card ≤ (min n₁ n₂)^2 := by
  classical
  by_cases empty : E=∅
  · simp [empty]
  obtain ⟨o₀,mem₀⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let l := o₀.1.2.2.leftSquare (glueRoot o₀.1.1.val)
  let r := o₀.1.2.2.rightSquare (glueRoot o₀.1.2.1.val)
  let α := if n₁≤ n₂ then l else r
  let β := if n₁≤ n₂ then r else l
  obtain ⟨i₀,j₀,g₀,md₀,ov₀,v₀,rows₀,sep₁,sep₂,_⟩ := good o₀ mem₀
  have li : F l i≠0 := by
    rw [←i₀,←md₀];exact (uncrossed_exterior_mode o₀.1 v₀ ⟨sep₁,sep₂⟩ l).1.mpr rfl
  have rj : F r j≠0 := by
    rw [←j₀,←md₀];exact (uncrossed_exterior_mode o₀.1 v₀ ⟨sep₁,sep₂⟩ r).2.mpr rfl
  apply two_cut_name_count F g α β
  intro Q hQ
  obtain ⟨o,he,rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨hi,hj,hg,md,overlap,valid,rows,s₁,s₂,size,cap₁,cap₂⟩ := good o he
  let Q := interiorInterfaceColumns o.1 (mkCount o.2)
  have leq : l=o.1.2.2.leftSquare (glueRoot o.1.1.val) := (uncrossed_exterior_mode o.1 valid ⟨s₁,s₂⟩ l).1.mp (by
    change mkMode o.1 o.2 l o.1.source≠0;rw [md,hi];exact li)
  have req : r=o.1.2.2.rightSquare (glueRoot o.1.2.1.val) := (uncrossed_exterior_mode o.1 valid ⟨s₁,s₂⟩ r).2.mp (by
    change mkMode o.1 o.2 r o.1.target≠0;rw [md,hj];exact rj)
  have cut (q) (hq : q∈Q) : visibleReach F {g,q} l r := by
    obtain ⟨u,nu,eq⟩ : ∃u,q≠u ∧ Q={q,u} := by
      have one : (Q.erase q).card=1 := by rw [Finset.card_erase_of_mem hq];change (interiorInterfaceColumns o.1 (mkCount o.2)).card-1=1;omega
      obtain ⟨u,eq⟩ := Finset.card_eq_one.mp one
      have H := Finset.insert_erase hq
      rw [eq] at H
      refine ⟨u,?_,H.symm⟩
      have nu := Finset.notMem_erase q Q
      rw [eq] at nu
      exact fun e => nu (Finset.mem_singleton.mpr e)
    change visibleReach F {g,q} l r
    rw [←hg,←md,leq,req]
    exact two_cut_root_reach o.1 overlap valid rows ⟨s₁,s₂⟩ nu eq
  have path : visibleReach F {g} l r := by
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0< Q.card by change 0<(interiorInterfaceColumns o.1 (mkCount o.2)).card;omega)
    have widen : visibleStep F {g,q} ≤ visibleStep F {g} := by
      intro a b step
      obtain ⟨c,ok,fa,fb⟩ := step
      exact ⟨c,fun hc => ok (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hc))),fa,fb⟩
    exact Relation.ReflTransGen.mono widen l r (cut q hq)
  have sides := native_two_cut_sides o.1 valid rows ⟨s₁,s₂⟩
  change (∃P : Finset (Fin m),o.1.2.2.leftSquare (glueRoot o.1.1.val)∈P ∧ o.1.2.2.rightSquare (glueRoot o.1.2.1.val)∉P ∧
    P.card≤ o.1.1.val.cost ∧ ∀a∈P,∀b∉P,∀c,c≠o.1.glue → mkMode o.1 o.2 a c≠0 → mkMode o.1 o.2 b c≠0 → c∈Q) ∧
    (∃P : Finset (Fin m),o.1.2.2.rightSquare (glueRoot o.1.2.1.val)∈P ∧ o.1.2.2.leftSquare (glueRoot o.1.1.val)∉P ∧
    P.card≤ o.1.2.1.val.cost ∧ ∀a∈P,∀b∉P,∀c,c≠o.1.glue → mkMode o.1 o.2 a c≠0 → mkMode o.1 o.2 b c≠0 → c∈Q) at sides
  rw [←leq,←req,md,hg] at sides
  by_cases orient : n₁≤ n₂
  · simp only [α,β,if_pos orient,min_eq_left orient]
    obtain ⟨P,hl,hr,bound,property⟩ := sides.1
    exact ⟨size,path,cut,P,hl,hr,bound.trans cap₁,property⟩
  · simp only [α,β,if_neg orient,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge orient))]
    obtain ⟨P,hr,hl,bound,property⟩ := sides.2
    exact ⟨size,reverse_visible path,fun q h => reverse_visible (cut q h),P,hr,hl,bound.trans cap₂,property⟩

end EllipsoidFitting.Roadmap.FirstFluctuation
