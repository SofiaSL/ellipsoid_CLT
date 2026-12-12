import roadmap.critical_interface_bin

/-! # Two exterior indices of a physical Hermite contraction

For distinct matrix-entry indices, this file identifies the input labels
needed to recover both visible cactus trees from their Hermite output.
The resulting number of visible input pairs is bounded in terms of the
prescribed shared sample and coordinate labels. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T single_column from roadmap.critical_nonback_geometry
open private boundary_unit from roadmap.critical_single_column
open private mkCount mkMode from roadmap.critical_diagonal_two_columns
open private target_ne_glue from roadmap.critical_glue_block_projection
open private invisible_degrees_eq mixed_row_shared positive_both_sides two_colors_witness both_visible_ownership enlarge_color_columns reconstruct_visible_on_tree singleSide singleSideArray singleSide_alternative from roadmap.critical_visible_interface
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- Internal column labels distinct from both exterior coordinates and from
the coordinate joining the two input trees. -/
noncomputable def interiorInterfaceColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) :=
  (visibleSharedInternalColumns z K).erase z.target

private theorem boundary_glue_equalities (z : PairRecord f d m) (s : Fin m) :
    leftF z s z.source=leftF z s z.glue ∧ rightF z s z.target=rightF z s z.glue := by
  constructor
  · exact (boundary_unit _ _ _ _ (Or.inl rfl) _).trans (boundary_unit _ _ _ _ (Or.inr rfl) _).symm
  · change rightF z s z.target=rightF z s (z.2.2.leftCircle _)
    rw [z.2.2.glue]
    exact (boundary_unit _ _ _ _ (Or.inr rfl) _).trans (boundary_unit _ _ _ _ (Or.inl rfl) _).symm

/-- A visible incidence at the common boundary has the same input root row
as one of the two exterior boundaries. If that exterior incidence cancels,
the row is visibly shared. -/
theorem two_endpoint_glue_anchor (z : PairRecord f d m) {K} (hK : ValidCellContractions z K)
    (s : Fin m) (hg : remainingOccupiedIndex z K s z.glue≠0) :
    remainingOccupiedIndex z K s z.source≠0 ∨ remainingOccupiedIndex z K s z.target≠0 ∨ s∈visibleSharedRows z K := by
  by_cases hi : remainingOccupiedIndex z K s z.source=0
  · by_cases hj : remainingOccupiedIndex z K s z.target=0
    · right;right
      have raw : leftF z s z.glue≠0 ∨ rightF z s z.glue≠0 := by
        by_contra! hh
        exact hg (Fin.ext (by simp [remainingOccupiedIndex,occupiedLeadingIndex,hh.1,hh.2]))
      have eq := boundary_glue_equalities z s
      rcases raw with l|r
      · exact mixed_row_shared z hK ⟨z.source,hi,fun h => l (eq.1.symm.trans h)⟩ (Or.inl ⟨z.glue,hg,l⟩)
      · have nz : leftF z s z.target≠0 := fun h => r (eq.2.symm.trans ((invisible_degrees_eq z hK hj).symm.trans h))
        exact mixed_row_shared z hK ⟨z.target,hj,nz⟩ (Or.inr ⟨z.glue,hg,r⟩)
    · exact Or.inr (Or.inl hj)
  · exact Or.inl hi

noncomputable def endpointRows (i j : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) :=
  (P∪sourceRows i F)∪sourceRows j F

noncomputable def endpointColumns (i j : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) :=
  insert i (insert j (Q∪neighborColumns F (endpointRows i j F P)))

private theorem sourceRows_card_four (z : PairRecord f d m) {K} (hK : ValidCellContractions z K) (i : Fin d) :
    (sourceRows i (remainingOccupiedIndex z K)).card≤4 := by
  let F := remainingOccupiedIndex z K
  have sub : sourceRows i F⊆(visibleStar F ∅ {i}).image Prod.fst := by
    intro s hs
    exact Finset.mem_image.mpr ⟨(s,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2,Or.inr (Finset.mem_singleton_self _)⟩,rfl⟩
  have bound := (Finset.card_le_card sub).trans ((Finset.card_image_le).trans (visibleStar_card_le z hK ∅ {i}))
  simpa using bound

private theorem neighborColumns_card_eight (z : PairRecord f d m) {K} (hK : ValidCellContractions z K) (R : Finset (Fin m)) :
    (neighborColumns (remainingOccupiedIndex z K) R).card≤8*R.card := by
  let F := remainingOccupiedIndex z K
  have sub : neighborColumns F R⊆(visibleStar F R ∅).image Prod.snd := by
    intro c hc
    obtain ⟨s,hs,hf⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_image.mpr ⟨(s,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,Or.inl hs⟩,rfl⟩
  have bound := (Finset.card_le_card sub).trans ((Finset.card_image_le).trans (visibleStar_card_le z hK R ∅))
  simpa using bound

theorem two_endpoint_visible_glue (z : PairRecord f d m) {K} (hK : ValidCellContractions z K)
    {s} (hs : remainingOccupiedIndex z K s z.glue≠0) :
    let F := remainingOccupiedIndex z K
    z.glue∈neighborColumns F (endpointRows z.source z.target F (visibleSharedRows z K)) := by
  intro F
  have root : s∈endpointRows z.source z.target F (visibleSharedRows z K) := by
    rcases two_endpoint_glue_anchor z hK s hs with hi|hj|hr
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,root,hs⟩

theorem two_endpoint_star_card (z : PairRecord f d m) {K} (hK : ValidCellContractions z K) (P : Finset (Fin m)) (Q : Finset (Fin d)) :
    let F := remainingOccupiedIndex z K
    (visibleStar F P (endpointColumns z.source z.target F P Q)).card≤264+40*P.card+4*Q.card := by
  intro F
  let R := endpointRows z.source z.target F P
  let B := neighborColumns F R
  have h₁ := sourceRows_card_four z hK z.source
  have h₂ := sourceRows_card_four z hK z.target
  have hr : R.card≤ P.card+8 := by
    have a := Finset.card_union_le P (sourceRows z.source F)
    have b := Finset.card_union_le (P∪sourceRows z.source F) (sourceRows z.target F)
    change ((P∪sourceRows z.source F)∪sourceRows z.target F).card≤_
    change (sourceRows z.source F).card≤4 at h₁
    change (sourceRows z.target F).card≤4 at h₂
    omega
  have hb : B.card≤8*R.card := neighborColumns_card_eight z hK R
  have a := Finset.card_union_le Q B
  have b := Finset.card_insert_le z.target (Q∪B)
  have c := Finset.card_insert_le z.source (insert z.target (Q∪B))
  have star := visibleStar_card_le z hK P (endpointColumns z.source z.target F P Q)
  change (visibleStar F P _).card≤8*P.card+4*(insert z.source (insert z.target (Q∪B))).card at star
  omega

/-- The exceptional exterior names that occur on both input trees are
retained as color-transition pins. They have at most four possible subsets
for fixed exterior endpoints. Only the ordinary interior names are charged. -/
noncomputable def pinnedInterfaceColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) :=
  interiorInterfaceColumns z K ∪ ({z.source,z.target}∩sharedCols z)

private theorem two_endpoint_mixed_column (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {c : Fin d} (invisible : ∃s,remainingOccupiedIndex z K s c=0 ∧ leftF z s c≠0)
    (visible : (∃s,remainingOccupiedIndex z K s c≠0 ∧ leftF z s c≠0) ∨
      (∃s,remainingOccupiedIndex z K s c≠0 ∧ rightF z s c≠0)) : c∈pinnedInterfaceColumns z K := by
  classical
  obtain ⟨s,hs,hl⟩ := invisible
  have hr : rightF z s c≠0 := (invisible_degrees_eq z hK hs) ▸ hl
  have ls : c∈Set.range z.2.2.leftCircle := by by_contra h;exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
  have rs : c∈Set.range z.2.2.rightCircle := by by_contra h;exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
  have common : c∈sharedCols z := (mem_shared z c).mpr ⟨ls,rs⟩
  by_cases hsource : c=z.source
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by simp [hsource],common⟩)
  by_cases htarget : c=z.target
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by simp [htarget],common⟩)
  let I := Finset.univ.filter (fun r => remainingOccupiedIndex z K r c=0)
  have ldeg : (∑s,(leftF z s c).val)=(if c=z.source ∨ c=z.glue then 1 else 2) := (single_column _ _ _ _).trans (ite_eq_left ls)
  have rdeg : (∑s,(rightF z s c).val)=(if c=z.source ∨ c=z.glue then 1 else 2) := by
    change colDegree (rightF z) c=_
    rw [single_column,ite_eq_left rs]
    have nz : c≠z.2.2.rightCircle (T z.2.1.val).right := htarget
    have eq : z.2.2.rightCircle (T z.2.1.val).left=z.glue := z.2.2.glue.symm
    simp only [hsource,nz,eq,or_false,false_or]
  have tot := ldeg.trans rdeg.symm
  have same (r) (hr : r∈I) := congrArg Fin.val (invisible_degrees_eq z hK (Finset.mem_filter.mp hr).2)
  have equiv (G : Fin m → Fin 3) :
      (∃r,remainingOccupiedIndex z K r c≠0 ∧ G r≠0) ↔ (∃r,r∉I ∧ (G r).val≠0) := by
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_ne_zero_iff]
  have both : (∃r,remainingOccupiedIndex z K r c≠0 ∧ leftF z r c≠0) ∧ (∃r,remainingOccupiedIndex z K r c≠0 ∧ rightF z r c≠0) := by
    rcases visible with l|r
    · exact ⟨l,(equiv _).mpr (positive_both_sides _ _ I tot same ((equiv _).mp l))⟩
    · exact ⟨(equiv _).mpr (positive_both_sides _ _ I tot.symm (fun _ h => (same _ h).symm) ((equiv _).mp r)),r⟩
  have endpoint : ¬(c=z.source ∨ c=z.glue) := by
    intro hend
    obtain ⟨u,hu,hp⟩ := (equiv _).mp both.1
    have hsI : s∈I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    have ha := Finset.single_le_sum (f:=fun r => (leftF z r c).val) (fun _ _ => Nat.zero_le _) hsI
    have hb := Finset.single_le_sum (f:=fun r => (leftF z r c).val) (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr hu)
    have hbal := Finset.sum_add_sum_compl I (fun r => (leftF z r c).val)
    have hpos : (leftF z s c).val≠0 := fun h => hl (Fin.ext h)
    rw [ite_eq_left hend] at ldeg
    omega
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨htarget,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(not_or.mp endpoint).1,(not_or.mp endpoint).2,both⟩⟩)

private theorem two_endpoint_mixed_inclusions (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    : let color := fun s c => decide (remainingOccupiedIndex z K (rs s) (cs c)=0)
      (Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) color)).image rs⊆visibleSharedRows z K ∧
      (Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) color)).image cs⊆pinnedInterfaceColumns z K := by
  classical
  intro color
  let G := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  have val {s c} (h : 0<(T t).index s c) : G (rs s) (cs c)≠0 := by
    intro eq
    have hh := congrArg Fin.val eq
    dsimp only [G] at hh
    rw [(T t).placedIndex_apply] at hh
    exact (Nat.ne_of_gt h) hh
  have invisibleLeft {s c} (h : remainingOccupiedIndex z K s c=0) (g : G s c≠0) : leftF z s c≠0 := by
    rcases side with ha|hb
    · simpa only [G,ha] using g
    · rw [invisible_degrees_eq z hK h]
      simpa only [G,hb] using g
  let R := Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) color)
  let C := Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) color)
  have setR : R.image rs⊆visibleSharedRows z K := by
    rintro _ hh
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨a,b,ha,hb,hd⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨⟨x,hx,hgx⟩,y,hy,hgy⟩ := two_colors_witness (fun j => remainingOccupiedIndex z K (rs p) (cs j)=0)
      (fun j => G (rs p) (cs j)≠0) (val ha) (val hb) hd
    apply mixed_row_shared z hK ⟨cs x,hx,invisibleLeft hx hgx⟩
    rcases side with l|r
    · left;exact ⟨cs y,hy,by simpa only [G,l] using hgy⟩
    · right;exact ⟨cs y,hy,by simpa only [G,r] using hgy⟩
  have setC : C.image cs⊆pinnedInterfaceColumns z K := by
    rintro _ hh
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨a,b,ha,hb,hd⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨⟨x,hx,hgx⟩,y,hy,hgy⟩ := two_colors_witness (fun j => remainingOccupiedIndex z K (rs j) (cs p)=0)
      (fun j => G (rs j) (cs p)≠0) (val ha) (val hb) hd
    apply two_endpoint_mixed_column z hK ⟨rs x,hx,invisibleLeft hx hgx⟩
    rcases side with l|r
    · left;exact ⟨rs y,hy,by simpa only [G,l] using hgy⟩
    · right;exact ⟨rs y,hy,by simpa only [G,r] using hgy⟩
  exact ⟨setR,setC⟩


theorem two_endpoint_invisible_coloring (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z) :
    let C := (activeCactusCells t).filter (fun p => remainingOccupiedIndex z K (rs p.1) (cs p.2)=0)
    ColoredAtPins t (pulledBackRows rs (visibleSharedRows z K)) (pulledBackRows cs (pinnedInterfaceColumns z K)) C := by
  classical
  intro C
  have H := two_endpoint_mixed_inclusions z hK t rs cs side
  have eq (s c) (hp : 0<(T t).index s c) : ((s,c)∈C ↔ remainingOccupiedIndex z K (rs s) (cs c)=0) :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,h⟩⟩
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · intro s ⟨a,b,ha,hb,diff⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,ha,hb,?_⟩))⟩
    exact (fun he => diff ((decide_eq_decide.mpr (eq s a ha)).trans (he.trans (decide_eq_decide.mpr (eq s b hb)).symm)))
  · intro c ⟨a,b,ha,hb,diff⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,ha,hb,?_⟩))⟩
    exact (fun he => diff ((decide_eq_decide.mpr (eq a c ha)).trans (he.trans (decide_eq_decide.mpr (eq b c hb)).symm)))

private theorem two_endpoint_exclusive (z : PairRecord f d m)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let Q := endpointColumns z.source z.target F P (pinnedInterfaceColumns z K)
    (∀s,s∉P → OwnsAllOrNone (F s) (leftF z s) ∧ OwnsAllOrNone (F s) (rightF z s)) ∧
    (∀j,j∉Q → OwnsAllOrNone (fun s => F s j) (fun s => leftF z s j) ∧ OwnsAllOrNone (fun s => F s j) (fun s => rightF z s j)) := by
  classical
  intro F P Q
  constructor
  · intro s hs
    apply both_visible_ownership _ _ _ (K s) (hK s) (occupied_cell_balance z hK s)
    exact fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · intro j hj
    apply both_visible_ownership _ _ _ (fun s => K s j) (fun s => hK s j) (fun s => occupied_cell_balance z hK s j)
    intro hab
    by_cases hglue : j=z.glue
    · obtain ⟨s,hs,_⟩ := hab.1
      subst j
      exact hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (two_endpoint_visible_glue z hK hs))))
    have hroot : j≠z.source := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have htar : j≠z.target := fun h => hj (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have inner : j∈interiorInterfaceColumns z K := Finset.mem_erase.mpr ⟨htar,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hroot,hglue,hab⟩⟩
    exact hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ inner))))


private theorem two_endpoint_reconstruct (z : PairRecord f d m)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (H : FourierIndex d m) (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨
      (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (anchor : ∃e∈Set.range cs,e=z.source ∨ e=z.target) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let Q := endpointColumns z.source z.target F P (pinnedInterfaceColumns z K)
    let A := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
    (∀s,s∉P → OwnsAllOrNone (F s) (H s)) → (∀j,j∉Q → OwnsAllOrNone (fun s => F s j) (fun s => H s j)) →
    (∀s j,F s j≠0 → s∈P ∨ j∈Q → H s j=A s j) →
    ∀s j,F s j≠0 → A s j≠0 → H s j=A s j := by
  classical
  intro F P Q A hrows hcols hagree
  have qsub : pulledBackRows cs (pinnedInterfaceColumns z K)⊆pulledBackRows cs Q := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp hj).2))⟩
  have color := enlarge_color_columns t _ qsub (two_endpoint_invisible_coloring z hK t rs cs side)
  have lift {s j} (ha : A s j≠0) : ∃r c,rs r=s ∧ cs c=j ∧ 0<(T t).index r c := by
    have h₁ : s∈Set.range rs := by by_contra hh;exact ha ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hh _)
    have h₂ : j∈Set.range cs := by by_contra hh;exact ha ((T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hh)
    obtain ⟨r,rfl⟩ := h₁
    obtain ⟨c,rfl⟩ := h₂
    refine ⟨r,c,rfl,rfl,Nat.pos_of_ne_zero (fun h => ha (Fin.ext ?_))⟩
    dsimp only [A];rw [(T t).placedIndex_apply];exact h
  obtain ⟨e,⟨c₀,hj₀⟩,he⟩ := anchor
  have pin : cs c₀∈Q := by
    rw [hj₀]
    rcases he with rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨r₀,hr₀⟩ := Cactus.encode_circle_not_isolated t c₀
  have base : F (rs r₀) (cs c₀)=0 ∨ H (rs r₀) (cs c₀)=A (rs r₀) (cs c₀) := by
    by_cases h : F (rs r₀) (cs c₀)=0
    · exact Or.inl h
    · exact Or.inr (hagree _ _ h (Or.inr pin))
  have exclusive := two_endpoint_exclusive z hK
  have own (s) (hs : s∉P) : OwnsAllOrNone (F s) (A s) := by
    rcases side with e|e
    · simpa only [A,e] using (exclusive.1 s hs).1
    · simpa only [A,e] using (exclusive.1 s hs).2
  have own' (j) (hj : j∉Q) : OwnsAllOrNone (fun s => F s j) (fun s => A s j) := by
    rcases side with e|e
    · simpa only [A,e] using (exclusive.2 j hj).1
    · simpa only [A,e] using (exclusive.2 j hj).2
  have recon := reconstruct_visible_on_tree t rs cs F H P Q color ⟨r₀,c₀,Nat.pos_of_ne_zero hr₀,base⟩
    (fun r c => hagree _ _) (fun s hs => ⟨own s hs,hrows s hs⟩) (fun j hj => ⟨own' j hj,hcols j hj⟩)
  intro s j hf ha
  obtain ⟨r,c,rfl,rfl,hact⟩ := lift ha
  exact recon r c hact hf

structure EndpointInterface (o : MarkedPair f d m) (i l : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) : Prop where
  source : o.1.source=i
  target : o.1.target=l
  valid : ValidCellContractions o.1 (mkCount o.2)
  mode : mkMode o.1 o.2=F
  rows : visibleSharedRows o.1 (mkCount o.2)=P
  cols : pinnedInterfaceColumns o.1 (mkCount o.2)=Q

private theorem one_endpoint_interface (o w : MarkedPair f d m) (i l : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (ho : EndpointInterface o i l F P Q) (hw : EndpointInterface w i l F P Q)
    (b : Bool) (codes : ∀s c,F s c≠0 → s∈P ∨ c∈endpointColumns i l F P Q → singleSideArray w.1 b s c=singleSideArray o.1 b s c) :
    ∀s c,F s c≠0 → singleSideArray o.1 b s c≠0 → singleSideArray w.1 b s c=singleSideArray o.1 b s c := by
  have hoF : remainingOccupiedIndex o.1 (mkCount o.2)=F := ho.mode
  have hwF : remainingOccupiedIndex w.1 (mkCount w.2)=F := hw.mode
  have own := two_endpoint_exclusive w.1 hw.valid
  simp only [hw.source,hw.target,hwF,hw.rows,hw.cols] at own
  have source : ∃e∈Set.range (singleSide o.1 b).2.2,e=o.1.source ∨ e=o.1.target := by
    cases b
    · exact ⟨o.1.source,⟨(T o.1.1.val).left,rfl⟩,Or.inl rfl⟩
    · exact ⟨o.1.target,⟨(T o.1.2.1.val).right,rfl⟩,Or.inr rfl⟩
  have step := two_endpoint_reconstruct o.1 ho.valid (singleSide o.1 b).1.val (singleSide o.1 b).2.1 (singleSide o.1 b).2.2
    (singleSideArray w.1 b) (singleSide_alternative o.1 b) source
  simp only [hoF,ho.source,ho.target,ho.rows,ho.cols] at step
  apply step _ _ codes
  · intro r h
    rcases singleSide_alternative w.1 b with l|e
    · rw [l];exact (own.1 r h).1
    · rw [e];exact (own.1 r h).2
  · intro c h
    rcases singleSide_alternative w.1 b with l|e
    · rw [l];exact (own.2 c h).1
    · rw [e];exact (own.2 c h).2

private theorem recover_endpoint_pair (o w : MarkedPair f d m) (i l : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (ho : EndpointInterface o i l F P Q) (hw : EndpointInterface w i l F P Q)
    (codes : ∀b s c,F s c≠0 → s∈P ∨ c∈endpointColumns i l F P Q → singleSideArray w.1 b s c=singleSideArray o.1 b s c) :
    ∀b,outsideInput F (singleSideArray o.1 b)=outsideInput F (singleSideArray w.1 b) := by
  intro b
  funext s c
  by_cases h : F s c=0
  · simp [outsideInput,h]
  simp only [outsideInput,h,ite_false]
  by_cases ha : singleSideArray o.1 b s c≠0
  · exact (one_endpoint_interface o w i l F P Q ho hw b (codes b) s c h ha).symm
  by_cases hb : singleSideArray w.1 b s c≠0
  · exact one_endpoint_interface w o i l F P Q hw ho b (fun r c hr hc => (codes b r c hr hc).symm) s c h hb
  exact (not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm

/-- For a specified output, source, and exact shared row and column sets,
the possible pairs of visible inputs number at most 9^(264(1+h+k)).
The bound includes every possible glued coordinate at once. -/
theorem endpoint_pairs_card_le (E : Finset (MarkedPair f d m)) (i l : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (good : ∀o∈E,EndpointInterface o i l F P Q) :
    (E.image (fun o => (outsideInput F (leftF o.1),outsideInput F (rightF o.1)))).card≤9^(264*(1+P.card+Q.card)) := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨o₀,ho₀⟩ := he
    let A := visibleStar F P (endpointColumns i l F P Q)
    let S := E.image (fun o => (outsideInput F (leftF o.1),outsideInput F (rightF o.1)))
    let code (p : S) : A → Fin 3 × Fin 3 := fun a => (p.val.1 a.val.1 a.val.2,p.val.2 a.val.1 a.val.2)
    have inj : Function.Injective code := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
      obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      apply Subtype.ext
      have tag (b s c) (hf : F s c≠0) (hh : s∈P ∨ c∈endpointColumns i l F P Q) :
          singleSideArray w.1 b s c=singleSideArray o.1 b s c := by
        let v : A := ⟨(s,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hh⟩⟩
        have et := congrFun eq v
        cases b
        · change leftF w.1 s c=leftF o.1 s c
          have h : outsideInput F (leftF w.1) s c=outsideInput F (leftF o.1) s c := (congrArg Prod.fst et).symm
          simpa only [outsideInput,hf,ite_false] using h
        · change rightF w.1 s c=rightF o.1 s c
          have h : outsideInput F (rightF w.1) s c=outsideInput F (rightF o.1) s c := (congrArg Prod.snd et).symm
          simpa only [outsideInput,hf,ite_false] using h
      have both := recover_endpoint_pair o w i l F P Q (good _ ho) (good _ hw) tag
      exact Prod.ext (both false) (both true)
    have ct := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at ct
    have hh := good o₀ ho₀
    have card := two_endpoint_star_card o₀.1 hh.valid P Q
    have hm : remainingOccupiedIndex o₀.1 (mkCount o₀.2)=F := hh.mode
    simp only [hm,hh.source,hh.target] at card
    exact ct.trans (Nat.pow_le_pow_right (by decide) (card.trans (by omega)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

end EllipsoidFitting.Roadmap.FirstFluctuation
