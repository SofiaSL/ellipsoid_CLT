import roadmap.critical_common_interior

/-! # Visible vertices of a contraction with an invisible interior

A nonzero Wick cell erased in a nonbacktracking diagonal pair forces
visible shared labels of total weight at least two. A shared sample row
has weight two and an ordinary shared coordinate has weight one. The
source and the glued coordinate lie outside the counted ordinary columns.
Only the coordinates adjacent to the source rows or to a visibly shared
row can supply a visible glue. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T single_column shared_card from roadmap.critical_nonback_geometry
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private diagonal_boundary_values from roadmap.critical_occupied_diagonal
open private cactusColSum_le_two from roadmap.critical_erased_row_boundary
open private Marks mkCount mkMode contractionCoeff from roadmap.critical_diagonal_two_columns
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def visibleSharedRows (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) :=
  Finset.univ.filter (fun s => (∃c,remainingOccupiedIndex z K s c≠0 ∧ leftF z s c≠0) ∧
    (∃c,remainingOccupiedIndex z K s c≠0 ∧ rightF z s c≠0))

noncomputable def visibleSharedInternalColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) :=
  Finset.univ.filter (fun c => c≠z.source ∧ c≠z.glue ∧ (∃s,remainingOccupiedIndex z K s c≠0 ∧ leftF z s c≠0) ∧
    (∃s,remainingOccupiedIndex z K s c≠0 ∧ rightF z s c≠0))

private theorem invisible_degrees_eq (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {s : Fin m} {c : Fin d} (h : remainingOccupiedIndex z K s c=0) : leftF z s c=rightF z s c := by
  have bal := occupied_cell_balance z hK s c
  rw [h] at bal
  change 0+2*K s c=(leftF z s c).val+(rightF z s c).val at bal
  have ⟨h₁,h₂⟩ := hK s c
  exact Fin.ext (by omega)

private theorem positive_both_sides {ι : Type*} [Fintype ι] (a b : ι → ℕ) (I : Finset ι)
    (total : (∑u,a u)=∑u,b u) (agree : ∀u∈I,a u=b u) (positive : ∃u,u∉I ∧ a u≠0) : ∃u,u∉I ∧ b u≠0 := by
  classical
  have ai := Finset.sum_add_sum_compl I a
  have bi := Finset.sum_add_sum_compl I b
  have eq : I.sum a=I.sum b := Finset.sum_congr rfl agree
  have combined : I.sum a+(∑u∈Iᶜ,a u)=I.sum a+(∑u∈Iᶜ,b u) := ai.trans (total.trans (bi.symm.trans (by rw [eq])))
  have rest := Nat.add_left_cancel combined
  obtain ⟨x,hx,hp⟩ := positive
  have lo := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr hx)
  have pos : (∑u∈Iᶜ,b u)≠0 := by rw [←rest];exact (Nat.pos_of_ne_zero hp |>.trans_le lo).ne'
  obtain ⟨u,hu,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos
  exact ⟨u,Finset.mem_compl.mp hu,hb⟩

private theorem mixed_row_shared (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {s : Fin m} (invisible : ∃c,remainingOccupiedIndex z K s c=0 ∧ leftF z s c≠0)
    (visible : (∃c,remainingOccupiedIndex z K s c≠0 ∧ leftF z s c≠0) ∨
      (∃c,remainingOccupiedIndex z K s c≠0 ∧ rightF z s c≠0)) : s∈visibleSharedRows z K := by
  classical
  obtain ⟨c,hc,hl⟩ := invisible
  have hr : rightF z s c≠0 := (invisible_degrees_eq z hK hc) ▸ hl
  have ls : s∈Set.range z.2.2.leftSquare := by by_contra h;exact hl ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _)
  have rs : s∈Set.range z.2.2.rightSquare := by by_contra h;exact hr ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _)
  let I := Finset.univ.filter (fun b => remainingOccupiedIndex z K s b=0)
  have tot : (∑c,(leftF z s c).val)=∑c,(rightF z s c).val := by
    change (∑c,((T _).placedIndex _ _ _ s c).val)=∑c,((T _).placedIndex _ _ _ s c).val
    rw [placed_row_degree,placed_row_degree,ite_eq_left ls,ite_eq_left rs]
  have same (c) (hc : c∈I) := congrArg Fin.val (invisible_degrees_eq z hK (Finset.mem_filter.mp hc).2)
  have equiv (G : Fin d → Fin 3) :
      (∃c,remainingOccupiedIndex z K s c≠0 ∧ G c≠0) ↔ (∃c,c∉I ∧ (G c).val≠0) := by
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_ne_zero_iff]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases visible with l|r
  · exact ⟨l,(equiv _).mpr (positive_both_sides _ _ I tot same ((equiv _).mp l))⟩
  · exact ⟨(equiv _).mpr (positive_both_sides _ _ I tot.symm (fun _ h => (same _ h).symm) ((equiv _).mp r)),r⟩

private theorem mixed_column_shared (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {c : Fin d} (invisible : ∃s,remainingOccupiedIndex z K s c=0 ∧ leftF z s c≠0)
    (visible : (∃s,remainingOccupiedIndex z K s c≠0 ∧ leftF z s c≠0) ∨
      (∃s,remainingOccupiedIndex z K s c≠0 ∧ rightF z s c≠0)) : c∈visibleSharedInternalColumns z K := by
  classical
  obtain ⟨s,hs,hl⟩ := invisible
  have hr : rightF z s c≠0 := (invisible_degrees_eq z hK hs) ▸ hl
  have ls : c∈Set.range z.2.2.leftCircle := by by_contra h;exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
  have rs : c∈Set.range z.2.2.rightCircle := by by_contra h;exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
  let I := Finset.univ.filter (fun r => remainingOccupiedIndex z K r c=0)
  have ldeg : (∑s,(leftF z s c).val)=(if c=z.source ∨ c=z.glue then 1 else 2) := (single_column _ _ _ _).trans (ite_eq_left ls)
  have rdeg : (∑s,(rightF z s c).val)=(if c=z.source ∨ c=z.glue then 1 else 2) := by
    change colDegree (rightF z) c=_
    rw [single_column,ite_eq_left rs]
    simp only [hz,PairRecord.target,PairRecord.glue,z.2.2.glue,or_comm]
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
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(not_or.mp endpoint).1,(not_or.mp endpoint).2,both⟩
private theorem two_colors_witness {ι : Type*} (P A : ι → Prop) [DecidablePred P] {u v : ι} (hu : A u) (hv : A v)
    (hn : decide (P u)≠decide (P v)) : (∃w,P w ∧ A w) ∧ ∃w,¬P w ∧ A w := by
  by_cases p : P u <;> by_cases q : P v
  · exact (hn (by simp [p,q])).elim
  · exact ⟨⟨u,p,hu⟩,v,q,hv⟩
  · exact ⟨⟨v,q,hv⟩,u,p,hu⟩
  · exact (hn (by simp [p,q])).elim

private theorem side_mixed_inclusions (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    : let color := fun s c => decide (remainingOccupiedIndex z K (rs s) (cs c)=0)
      (Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) color)).image rs⊆visibleSharedRows z K ∧
      (Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) color)).image cs⊆visibleSharedInternalColumns z K := by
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
  have setC : C.image cs⊆visibleSharedInternalColumns z K := by
    rintro _ hh
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨a,b,ha,hb,hd⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨⟨x,hx,hgx⟩,y,hy,hgy⟩ := two_colors_witness (fun j => remainingOccupiedIndex z K (rs j) (cs p)=0)
      (fun j => G (rs j) (cs p)≠0) (val ha) (val hb) hd
    apply mixed_column_shared z hz hK ⟨rs x,hx,invisibleLeft hx hgx⟩
    rcases side with l|r
    · left;exact ⟨rs y,hy,by simpa only [G,l] using hgy⟩
    · right;exact ⟨rs y,hy,by simpa only [G,r] using hgy⟩
  exact ⟨setR,setC⟩

private theorem side_mixed_separator (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0)
    (hv : ∃s c,remainingOccupiedIndex z K s c≠0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0) :
    2≤2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card := by
  classical
  let G := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let color := fun s c => decide (remainingOccupiedIndex z K (rs s) (cs c)=0)
  have get (P : Fin m → Fin d → Prop) (h : ∃s c,P s c ∧ G s c≠0) :
      ∃s c,P (rs s) (cs c) ∧ 0<(T t).index s c := by
    obtain ⟨u,v,hp,hn⟩ := h
    have hr : u∈Set.range rs := by by_contra hh;exact hn ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hh _)
    have hc : v∈Set.range cs := by by_contra hh;exact hn ((T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hh)
    obtain ⟨s,rfl⟩ := hr
    obtain ⟨c,rfl⟩ := hc
    refine ⟨s,c,hp,Nat.pos_of_ne_zero (fun hh => hn (Fin.ext ?_))⟩
    dsimp only [G];rw [(T t).placedIndex_apply];exact hh
  obtain ⟨r,c,hr,hrc⟩ := get (fun s c => remainingOccupiedIndex z K s c=0) hi
  obtain ⟨s,u,hs,hsu⟩ := get (fun s c => remainingOccupiedIndex z K s c≠0) hv
  have first : color r c = true := decide_eq_true hr
  have second : color s u = false := decide_eq_false hs
  have H := CactusSeparatorProof.cactus_two_color_separator t color
    ⟨r,c,s,u,hrc,hsu,fun h => Bool.noConfusion (first.symm.trans (h.trans second))⟩
  let R := Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) color)
  let C := Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) color)
  obtain ⟨setR,setC⟩ := side_mixed_inclusions z hz hK t rs cs side
  have a := Finset.card_le_card setR
  have b := Finset.card_le_card setC
  rw [Finset.card_image_of_injective _ rs.injective] at a
  rw [Finset.card_image_of_injective _ cs.injective] at b
  change 2≤2*R.card+C.card at H
  change R.card≤_ at a
  change C.card≤_ at b
  omega

/-- For a nonbacktracking diagonal pair with any nonzero invisible Wick cell,
the remaining Hermite array explicitly exhibits two units of separator:
a shared visible row counts twice and a shared internal visible column once.
The source and glue are excluded from the latter count. -/
theorem nonconstant_invisible_cell_separator (z : PairRecord f d m) (hz : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (nonconstant : ∃r b,remainingOccupiedIndex z K r b≠0) (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ 0< K s c) :
    2≤2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card := by
  obtain ⟨s,c,hs,hp⟩ := hi
  obtain ⟨r,b,hr⟩ := nonconstant
  have left : leftF z s c≠0 := fun hh => by have h := hp.trans_le (hK s c).1;rw [hh] at h;exact (Nat.lt_irrefl 0) h
  have right : rightF z s c≠0 := (invisible_degrees_eq z hK hs) ▸ left
  by_cases hl : leftF z r b=0
  · have hR : rightF z r b≠0 := by
      intro hh
      apply hr
      exact Fin.ext (by simp [remainingOccupiedIndex,occupiedLeadingIndex,hl,hh])
    exact side_mixed_separator z hz hK _ z.2.2.rightSquare z.2.2.rightCircle (Or.inr rfl) ⟨s,c,hs,right⟩ ⟨r,b,hr,hR⟩
  · exact side_mixed_separator z hz hK _ z.2.2.leftSquare z.2.2.leftCircle (Or.inl rfl) ⟨s,c,hs,left⟩ ⟨r,b,hr,hl⟩

theorem invisible_cell_separator (z : PairRecord f d m) (hz : z.source=z.target) (hnb : ¬z.2.2.Backtracks)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ 0< K s c) :
    2≤2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card :=
  nonconstant_invisible_cell_separator z hz hK (diagonal_nonback_remaining_ne_zero z hz hnb hK) hi
/-- The visible overlap costs at most eight coefficient units per occupied
cell, with at most four occupied cells on a shared visible row. -/
theorem visible_shared_coefficient_bound (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    let P := Finset.univ.filter (fun p : Fin m × Fin d => remainingOccupiedIndex z K p.1 p.2≠0 ∧ leftF z p.1 p.2≠0 ∧ rightF z p.1 p.2≠0)
    P.card≤4*(visibleSharedRows z K).card := by
  classical
  intro P
  let R := visibleSharedRows z K
  have rows {p : Fin m × Fin d} (hp : p∈P) : p.1∈R := by
    obtain ⟨hf,hl,hr⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨p.2,hf,hl⟩,p.2,hf,hr⟩
  have row (s : Fin m) : (P.filter (fun p => p.1=s)).card≤4 := by
    let W := P.filter (fun p => p.1=s)
    have inj : Set.InjOn Prod.snd (↑W : Set (Fin m × Fin d)) := by
      intro x hx y hy h
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
    have point (c : Fin d) (hc : c∈W.image Prod.snd) : 1≤(leftF z s c).val := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hp
      rw [←hp]
      exact Nat.pos_of_ne_zero (fun h => (Finset.mem_filter.mp hz).2.2.1 (Fin.ext h))
    have hf : (∑c,(leftF z s c).val)≤4 := by
      rw [show (∑c,(leftF z s c).val)=_ from placed_row_degree z.1.val z.2.2.leftSquare z.2.2.leftCircle s]
      split_ifs <;> decide
    calc
      _=(W.image Prod.snd).card := (Finset.card_image_of_injOn inj).symm
      _=∑_∈W.image Prod.snd,1 := by simp
      _≤∑c∈W.image Prod.snd,(leftF z s c).val := Finset.sum_le_sum point
      _≤_ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hf
  have count := Finset.sum_card_fiberwise_eq_card_filter P R Prod.fst
  have all : P.filter (fun p => p.1∈R)=P := Finset.filter_true_of_mem (fun _ hp => rows hp)
  rw [all] at count
  calc
    _=∑s∈R,(P.filter (fun p => p.1=s)).card := count.symm
    _≤∑_∈R,4 := Finset.sum_le_sum (fun s _ => row s)
    _=_ := by simp [R,mul_comm]
/-- At a visible vertex exclusive to one tree, its input owns the entire
output frequency. The other input is zero on every visible incident cell. -/
private theorem exclusive_visible_ownership {ι : Type*} (A B : ι → Fin 3) (F : ι → Fin 5) (K : ι → ℕ)
    (valid : ∀x,K x≤(A x).val ∧ K x≤(B x).val)
    (balance : ∀x,(F x).val+2*K x=(A x).val+(B x).val)
    (exclusive : ¬((∃x,F x≠0 ∧ A x≠0) ∧ ∃x,F x≠0 ∧ B x≠0)) :
    (∀x,F x≠0 → (A x).val=(F x).val) ∨ (∀x,F x≠0 → A x=0) := by
  by_cases h : ∃x,F x≠0 ∧ A x≠0
  · left
    intro x hx
    have none : B x=0 := by by_contra hr;exact exclusive ⟨h,x,hx,hr⟩
    have hb := balance x
    have hh := (valid x).2
    rw [none] at hb hh
    change (F x).val+2*K x=(A x).val+0 at hb
    change K x≤0 at hh
    omega
  · exact Or.inr fun x hx => by by_contra ha;exact h ⟨x,hx,ha⟩

/-- Candidate glue names are visible at the exterior source or at a visible
shared row. This avoids a cutoff-sized multiplicity at the minimal
two-column boundary. -/
theorem glue_row_visible_anchor (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {s : Fin m} (hglue : remainingOccupiedIndex z K s z.glue≠0) :
    remainingOccupiedIndex z K s z.source≠0 ∨ s∈visibleSharedRows z K := by
  by_cases hs : remainingOccupiedIndex z K s z.source=0
  · right
    have raw : leftF z s z.glue≠0 ∨ rightF z s z.glue≠0 := by
      by_contra! hh
      exact hglue (Fin.ext (by simp [remainingOccupiedIndex,occupiedLeadingIndex,hh.1,hh.2]))
    have atGlue := diagonal_boundary_values z hz (Or.inr rfl) s
    have atSource := diagonal_boundary_values z hz (Or.inl rfl) s
    have equal := invisible_degrees_eq z hK hs
    have same : leftF z s z.glue=rightF z s z.glue := atGlue.1.trans (atSource.1.symm.trans (equal.trans (atSource.2.trans atGlue.2.symm)))
    have left : leftF z s z.glue≠0 := by rcases raw with l|r;exact l;exact fun h => r (same.symm.trans h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨z.glue,hglue,left⟩,z.glue,hglue,same ▸ left⟩
  · exact Or.inl hs

noncomputable def neighborColumns (F : Fin m → Fin d → Fin 5) (R : Finset (Fin m)) :=
  Finset.univ.filter (fun c => ∃s∈R,F s c≠0)

noncomputable def sourceRows (i : Fin d) (F : Fin m → Fin d → Fin 5) :=
  Finset.univ.filter (fun s => F s i≠0)

/-- The entire data-dependent exception set of possible visible glues has
at most 8(h+2) columns when h visible sample rows are shared. -/
theorem visible_glue_alphabet (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let C := neighborColumns F (P∪sourceRows z.source F)
    ((∃s,F s z.glue≠0) → z.glue∈C) ∧ C.card≤8*(P.card+2) := by
  classical
  intro F P C
  constructor
  · rintro ⟨s,hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,s,?_,hs⟩
    rcases glue_row_visible_anchor z hz hK hs with h|h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_left _ h
  · have root : sourceRows z.source F⊆{z.2.2.leftSquare (glueRoot z.1.val),z.2.2.rightSquare (glueRoot z.2.1.val)} := by
      intro s hs
      by_contra h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      have H := diagonal_boundary_values z hz (Or.inl rfl) s
      simp only [h.1,h.2,ite_false] at H
      exact (Finset.mem_filter.mp hs).2 (Fin.ext (by simp [F,remainingOccupiedIndex,occupiedLeadingIndex,H.1,H.2]))
    have rootcard : (sourceRows z.source F).card≤2 := (Finset.card_le_card root).trans (Finset.card_le_two)
    let I := P∪sourceRows z.source F
    let U (s : Fin m) := Finset.univ.filter (fun c => F s c≠0)
    have sub : C⊆I.biUnion U := by
      intro c hc
      obtain ⟨s,hs,hf⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
    have rows (s) : (U s).card≤8 := by
      let a := fun c => (leftF z s c).val+(rightF z s c).val
      have pos (c) (hc : c∈U s) : 1≤ a c := by
        have hf := (Finset.mem_filter.mp hc).2
        have hh := occupied_cell_balance z hK s c
        change (F s c).val+2*K s c=a c at hh
        have h' : (F s c).val≠0 := fun he => hf (Fin.ext he)
        omega
      have hl := placed_row_degree z.1.val z.2.2.leftSquare z.2.2.leftCircle s
      have hr := placed_row_degree z.2.1.val z.2.2.rightSquare z.2.2.rightCircle s
      have total : (∑c,a c)≤8 := by simp only [a,Finset.sum_add_distrib,leftF,rightF,hl,hr];split_ifs <;> decide
      calc _=∑_∈U s,1 := by simp
           _≤∑c∈U s,a c := Finset.sum_le_sum pos
           _≤_ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans total
    have bound := (Finset.card_le_card sub).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun s (_ : s∈I) => rows s)))
    have cap := (Finset.card_union_le P (sourceRows z.source F)).trans (Nat.add_le_add_left rootcard _)
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using bound.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 8 cap)
noncomputable def activeCactusCells (t : DerivationTree) :=
  Finset.univ.filter (fun p : Fin (T t).squares × Fin (T t).circles => 0<(T t).index p.1 p.2)

/-- Every change between the two colors of active incidences takes place
at one of the prescribed rows or columns. -/
def ColoredAtPins (t : DerivationTree) (R : Finset (Fin (T t).squares)) (Q : Finset (Fin (T t).circles))
    (C : Finset (Fin (T t).squares × Fin (T t).circles)) : Prop :=
  C⊆activeCactusCells t ∧
  (∀s,CactusSeparatorProof.SquareMixed (T t) (fun r c => decide ((r,c)∈C)) s → s∈R) ∧
  (∀c,CactusSeparatorProof.CircleMixed (T t) (fun r c => decide ((r,c)∈C)) c → c∈Q)

private theorem color_at_pins_injective (t : DerivationTree) (R : Finset (Fin (T t).squares)) (Q : Finset (Fin (T t).circles))
    {A B : Finset (Fin (T t).squares × Fin (T t).circles)} (ha : ColoredAtPins t R Q A) (hb : ColoredAtPins t R Q B)
    {r c} (hbase : 0<(T t).index r c) (he : (r,c)∈A ↔ (r,c)∈B)
    (agree : ∀i j,0<(T t).index i j → i∈R ∨ j∈Q → ((i,j)∈A ↔ (i,j)∈B)) : A=B := by
  classical
  ext ⟨u,v⟩
  by_contra neq
  let color := fun i j => decide ((i,j)∈A ↔ (i,j)∈B)
  have pos : 0<(T t).index u v := by
    by_contra! hf
    have hact : (u,v)∉activeCactusCells t := fun h => (Nat.not_lt_of_ge hf) (Finset.mem_filter.mp h).2
    exact neq (iff_of_false (fun h => hact (ha.1 h)) (fun h => hact (hb.1 h)))
  have H := CactusSeparatorProof.encode_exists_mixed t color
    ⟨r,c,u,v,hbase,pos,fun h => neq ((decide_eq_decide.mp h).mp he)⟩
  rcases H with ⟨s,a,b,pa,pb,diff⟩|⟨j,a,b,pa,pb,diff⟩
  · by_cases hs : s∈R
    · exact diff (decide_eq_decide.mpr (iff_of_true (agree s a pa (Or.inl hs)) (agree s b pb (Or.inl hs))))
    have constA : decide ((s,a)∈A)=decide ((s,b)∈A) := by by_contra h;exact hs (ha.2.1 s ⟨a,b,pa,pb,h⟩)
    have constB : decide ((s,a)∈B)=decide ((s,b)∈B) := by by_contra h;exact hs (hb.2.1 s ⟨a,b,pa,pb,h⟩)
    apply diff
    exact decide_eq_decide.mpr (iff_congr (decide_eq_decide.mp constA) (decide_eq_decide.mp constB))
  · by_cases hj : j∈Q
    · exact diff (decide_eq_decide.mpr (iff_of_true (agree a j pa (Or.inr hj)) (agree b j pb (Or.inr hj))))
    have constA : decide ((a,j)∈A)=decide ((b,j)∈A) := by by_contra h;exact hj (ha.2.2 j ⟨a,b,pa,pb,h⟩)
    have constB : decide ((a,j)∈B)=decide ((b,j)∈B) := by by_contra h;exact hj (hb.2.2 j ⟨a,b,pa,pb,h⟩)
    apply diff
    exact decide_eq_decide.mpr (iff_congr (decide_eq_decide.mp constA) (decide_eq_decide.mp constB))

/-- A fixed full cactus labeling admits at most 2^(1+4h+2k) possible
visible/invisible incidence colorings with transitions confined to h rows
and k columns, independently of the total tree cost. -/
theorem card_coloredAtPins_le (t : DerivationTree) (R : Finset (Fin (T t).squares)) (Q : Finset (Fin (T t).circles)) :
    (Finset.univ.filter (ColoredAtPins t R Q)).card≤2^(1+4*R.card+2*Q.card) := by
  classical
  let D := (activeCactusCells t).filter (fun p => p.1∈R ∨ p.2∈Q)
  let E := Finset.univ.filter (ColoredAtPins t R Q)
  obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated t (T t).left
  let code (A : E) : Bool × (D → Bool) := ⟨decide ((r,(T t).left)∈A.val),fun p => decide (p.val∈A.val)⟩
  have inj : Function.Injective code := by
    intro A B he
    apply Subtype.ext
    apply color_at_pins_injective t R Q (Finset.mem_filter.mp A.property).2 (Finset.mem_filter.mp B.property).2 (Nat.pos_of_ne_zero hr)
    · exact decide_eq_decide.mp (congrArg Prod.fst he)
    · intro i j hpos hpin
      let p : D := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩,hpin⟩⟩
      exact decide_eq_decide.mp (congrFun (congrArg Prod.snd he) p)
  have card := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun] at card
  let q := fun (p : Fin (T t).squares × Fin (T t).circles) =>
    (if p.1∈R then (T t).index p.1 p.2 else 0)+(if p.2∈Q then (T t).index p.1 p.2 else 0)
  have covered (p) (hp : p∈D) : 1≤ q p := by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    have hpos := (Finset.mem_filter.mp ha).2
    by_cases hr : p.1∈R <;> by_cases hc : p.2∈Q <;> simp_all [q] <;> omega
  have total : (∑p,q p)≤4*R.card+2*Q.card := by
    simp only [q,Finset.sum_add_distrib,Fintype.sum_prod_type]
    have indicator {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) (n : ℕ) :
        (∑ x,if x∈D then n else 0)=n*D.card := by
      have hf : Finset.univ.filter (fun x => x∈D)=D := by
        ext x
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      calc (∑ x,if x∈D then n else 0) = ∑ _∈Finset.univ.filter (fun x => x∈D),n := (Finset.sum_filter ..).symm
           _ = n*D.card := by rw [hf,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    have rows : (∑r : Fin (T t).squares,∑c : Fin (T t).circles,if r∈R then (T t).index r c else 0)=4*R.card := by
      have each (r : Fin (T t).squares) : (∑ c : Fin (T t).circles, if r∈R then (T t).index r c else 0)=if r∈R then 4 else 0 := by
        by_cases hr : r∈R
        · simp only [if_pos hr]
          exact Cactus.encode_row_sum t r
        · simp only [if_neg hr,Finset.sum_const_zero]
      simp_rw [each]
      exact indicator R 4
    rw [rows,Finset.sum_comm]
    apply Nat.add_le_add_left
    have each (c : Fin (T t).circles) : (∑ r : Fin (T t).squares, if c∈Q then (T t).index r c else 0)≤ if c∈Q then 2 else 0 := by
      by_cases hc : c∈Q
      · simp only [if_pos hc]
        exact cactusColSum_le_two t c
      · simp only [if_neg hc,Finset.sum_const_zero,le_refl]
    exact (Finset.sum_le_sum (fun c _ => each c)).trans_eq (indicator Q 2)
  have bound : D.card≤4*R.card+2*Q.card := by
    calc _=∑_∈D,1 := by rw [Finset.sum_const,smul_eq_mul,mul_one]
         _≤∑p∈D,q p := Finset.sum_le_sum covered
         _≤_ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans total
  calc
    _≤2*2^D.card := card
    _=2^(1+D.card) := by rw [pow_add,pow_one]
    _≤_ := Nat.pow_le_pow_right (by decide) (by omega)
private theorem mem_filtered_active {t : DerivationTree}
    (P : Fin (T t).squares × Fin (T t).circles → Prop) [DecidablePred P]
    {s c} (hp : 0<(T t).index s c) : (s,c)∈(activeCactusCells t).filter P ↔ P (s,c) :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,h⟩⟩

/-- For each full labeled input tree, the set of cells invisible in the
output has all of its color changes at the visible shared labels. Thus
the finite cut-coloring bound applies after summing common completions. -/
theorem actual_invisible_coloring (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z) :
    let C := (activeCactusCells t).filter (fun p => remainingOccupiedIndex z K (rs p.1) (cs p.2)=0)
    ColoredAtPins t (pulledBackRows rs (visibleSharedRows z K)) (pulledBackRows cs (visibleSharedInternalColumns z K)) C := by
  classical
  intro C
  have H := side_mixed_inclusions z hz hK t rs cs side
  have eq (s c) (hp : 0<(T t).index s c) : ((s,c)∈C ↔ remainingOccupiedIndex z K (rs s) (cs c)=0) :=
    mem_filtered_active (fun p => remainingOccupiedIndex z K (rs p.1) (cs p.2)=0) hp
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · intro s ⟨a,b,ha,hb,diff⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,ha,hb,?_⟩))⟩
    exact (fun he => diff ((decide_eq_decide.mpr (eq s a ha)).trans (he.trans (decide_eq_decide.mpr (eq s b hb)).symm)))
  · intro c ⟨a,b,ha,hb,diff⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,ha,hb,?_⟩))⟩
    exact (fun he => diff ((decide_eq_decide.mpr (eq a c ha)).trans (he.trans (decide_eq_decide.mpr (eq b c hb)).symm)))
/-- An exclusive vertex belongs completely to one of the two input trees
on the visible output. -/
def OwnsAllOrNone {ι : Type*} (F : ι → Fin 5) (G : ι → Fin 3) : Prop :=
  (∀x,F x≠0 → (G x).val=(F x).val) ∨ (∀x,F x≠0 → G x=0)

private theorem same_owned_cells {ι : Type*} {F : ι → Fin 5} {G H : ι → Fin 3}
    (g : OwnsAllOrNone F G) (h : OwnsAllOrNone F H) {a b : ι} (ca : G a≠0) (cb : G b≠0)
    (zero_iff : F a=0 ↔ F b=0) :
    (F a=0 ∨ H a=G a) ↔ (F b=0 ∨ H b=G b) := by
  by_cases fa : F a=0
  · simp [fa,zero_iff.mp fa]
  have fb := mt zero_iff.mpr fa
  rcases g with gt|gz
  · rcases h with ht|hz
    · simp [fa,fb,Fin.ext ((ht a fa).trans (gt a fa).symm),Fin.ext ((ht b fb).trans (gt b fb).symm)]
    · simp [fa,fb,hz a fa,hz b fb,Ne.symm ca,Ne.symm cb]
  · exact (ca (gz a fa)).elim

/-- For a connected cactus with agreement at one active incidence, the visible
left-input degrees on its whole support are reconstructed from their values
at the rows and columns carrying ambiguity. -/
private theorem reconstruct_visible_on_tree (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (F : Fin m → Fin d → Fin 5) (H : FourierIndex d m) (R : Finset (Fin m)) (Q : Finset (Fin d))
    (colorOK : ColoredAtPins t (pulledBackRows rs R) (pulledBackRows cs Q)
      ((activeCactusCells t).filter (fun p => F (rs p.1) (cs p.2)=0)))
    (base : ∃r c,0<(T t).index r c ∧ (F (rs r) (cs c)=0 ∨ H (rs r) (cs c)=(T t).placedIndex (Cactus.encode_index_le_two t) rs cs (rs r) (cs c)))
    (agree : ∀r c,F (rs r) (cs c)≠0 → rs r∈R ∨ cs c∈Q →
      H (rs r) (cs c)=(T t).placedIndex (Cactus.encode_index_le_two t) rs cs (rs r) (cs c))
    (rows : ∀r,r∉R → OwnsAllOrNone (F r) ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs r) ∧ OwnsAllOrNone (F r) (H r))
    (cols : ∀c,c∉Q → OwnsAllOrNone (fun r => F r c) (fun r => (T t).placedIndex (Cactus.encode_index_le_two t) rs cs r c) ∧
       OwnsAllOrNone (fun r => F r c) (fun r => H r c)) :
    ∀r c,0<(T t).index r c → F (rs r) (cs c)≠0 → H (rs r) (cs c)=(T t).placedIndex (Cactus.encode_index_le_two t) rs cs (rs r) (cs c) := by
  classical
  let G := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let I := (activeCactusCells t).filter (fun p => F (rs p.1) (cs p.2)=0)
  let A := fun r c => decide (F (rs r) (cs c)=0 ∨ H (rs r) (cs c)=G (rs r) (cs c))
  have mem {r c} (hp : 0<(T t).index r c) : (r,c)∈I ↔ F (rs r) (cs c)=0 :=
    mem_filtered_active (fun p => F (rs p.1) (cs p.2)=0) hp
  have pos {r c} (hp : 0<(T t).index r c) : G (rs r) (cs c)≠0 := by
    intro h
    have hh := congrArg Fin.val h
    dsimp only [G] at hh
    rw [(T t).placedIndex_apply] at hh
    exact (Nat.ne_of_gt hp) hh
  intro r c hrc hF
  by_contra neq
  obtain ⟨r₀,c₀,hbase,hzero⟩ := base
  have trueColor : A r₀ c₀=true := decide_eq_true hzero
  have falseColor : A r c=false := decide_eq_false (not_or.mpr ⟨hF,neq⟩)
  have mix := CactusSeparatorProof.encode_exists_mixed t A ⟨r₀,c₀,r,c,hbase,hrc,by rw [trueColor,falseColor];decide⟩
  have yes (r c) (hp : rs r∈R ∨ cs c∈Q) : A r c=true := by
    by_cases h : F (rs r) (cs c)=0
    · exact decide_eq_true (Or.inl h)
    · exact decide_eq_true (Or.inr (agree r c h hp))
  rcases mix with ⟨s,a,b,pa,pb,diff⟩|⟨j,a,b,pa,pb,diff⟩
  · by_cases pin : rs s∈R
    · exact diff ((yes s a (Or.inl pin)).trans (yes s b (Or.inl pin)).symm)
    have hrow : ¬CactusSeparatorProof.SquareMixed (T t) (fun i j => decide ((i,j)∈I)) s := fun h =>
      pin (Finset.mem_filter.mp (colorOK.2.1 s h)).2
    have raw : (decide ((s,a)∈I))=(decide ((s,b)∈I)) := by by_contra h;exact hrow ⟨a,b,pa,pb,h⟩
    have split := (mem pa).symm.trans ((decide_eq_decide.mp raw).trans (mem pb))
    have own := rows _ pin
    exact diff (decide_eq_decide.mpr (same_owned_cells own.1 own.2 (pos pa) (pos pb) split))
  · by_cases pin : cs j∈Q
    · exact diff ((yes a j (Or.inr pin)).trans (yes b j (Or.inr pin)).symm)
    have hcol : ¬CactusSeparatorProof.CircleMixed (T t) (fun i j => decide ((i,j)∈I)) j := fun h =>
      pin (Finset.mem_filter.mp (colorOK.2.2 j h)).2
    have raw : (decide ((a,j)∈I))=(decide ((b,j)∈I)) := by by_contra h;exact hcol ⟨a,b,pa,pb,h⟩
    have split := (mem pa).symm.trans ((decide_eq_decide.mp raw).trans (mem pb))
    have own := cols _ pin
    exact diff (decide_eq_decide.mpr (same_owned_cells own.1 own.2 (pos pa) (pos pb) split))
/-- The two possible input arrays at a site follow the same ownership
rule irrespective of which tree is taken first. -/
private theorem both_visible_ownership {ι : Type*} (A B : ι → Fin 3) (F : ι → Fin 5) (K : ι → ℕ)
    (valid : ∀x,K x≤(A x).val ∧ K x≤(B x).val)
    (balance : ∀x,(F x).val+2*K x=(A x).val+(B x).val)
    (exclusive : ¬((∃x,F x≠0 ∧ A x≠0) ∧ ∃x,F x≠0 ∧ B x≠0)) :
    OwnsAllOrNone F A ∧ OwnsAllOrNone F B :=
  ⟨exclusive_visible_ownership _ _ _ _ valid balance exclusive,
    exclusive_visible_ownership _ _ _ _ (fun x => (valid x).symm)
      (fun x => (balance x).trans (Nat.add_comm _ _)) (fun h => exclusive h.symm)⟩

/-- Candidate ambiguous coordinate names determined by the visible array,
the source, and the prescribed shared rows and ordinary shared columns. -/
noncomputable def ambiguousColumns (i : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) :=
  insert i (Q∪neighborColumns F (P∪sourceRows i F))

private theorem actual_exclusive_vertices (z : PairRecord f d m) (hz : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let Q := ambiguousColumns z.source F P (visibleSharedInternalColumns z K)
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
      exact hj (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((visible_glue_alphabet z hz hK).1 ⟨s,hs⟩)))
    have hroot : j≠z.source := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    exact hj (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hroot,hglue,hab⟩)))

private theorem enlarge_color_columns (t : DerivationTree) (R : Finset (Fin (T t).squares))
    {Q Q' : Finset (Fin (T t).circles)} (hq : Q⊆Q') {a} (h : ColoredAtPins t R Q a) :
    ColoredAtPins t R Q' a := ⟨h.1,h.2.1,fun j hj => hq (h.2.2 j hj)⟩

/-- The visible input is reconstructed uniquely from its star values,
using the always-present exterior source as a pinned incidence. The competing input can come
from any second labeled cactus on the same physical array. -/
private theorem reconstruct_actual_input (z : PairRecord f d m) (hz : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (H : FourierIndex d m) (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨
      (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (source : z.source∈Set.range cs) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let Q := ambiguousColumns z.source F P (visibleSharedInternalColumns z K)
    let A := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
    (∀s,s∉P → OwnsAllOrNone (F s) (H s)) → (∀j,j∉Q → OwnsAllOrNone (fun s => F s j) (fun s => H s j)) →
    (∀s j,F s j≠0 → s∈P ∨ j∈Q → H s j=A s j) →
    ∀s j,F s j≠0 → A s j≠0 → H s j=A s j := by
  classical
  intro F P Q A hrows hcols hagree
  have qsub : pulledBackRows cs (visibleSharedInternalColumns z K)⊆pulledBackRows cs Q := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp hj).2)⟩
  have color := enlarge_color_columns t _ qsub (actual_invisible_coloring z hz hK t rs cs side)
  have lift {s j} (ha : A s j≠0) : ∃r c,rs r=s ∧ cs c=j ∧ 0<(T t).index r c := by
    have h₁ : s∈Set.range rs := by by_contra hh;exact ha ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hh _)
    have h₂ : j∈Set.range cs := by by_contra hh;exact ha ((T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hh)
    obtain ⟨r,rfl⟩ := h₁
    obtain ⟨c,rfl⟩ := h₂
    refine ⟨r,c,rfl,rfl,Nat.pos_of_ne_zero (fun h => ha (Fin.ext ?_))⟩
    dsimp only [A];rw [(T t).placedIndex_apply];exact h
  obtain ⟨c₀,hj₀⟩ := source
  obtain ⟨r₀,hr₀⟩ := Cactus.encode_circle_not_isolated t c₀
  have base : F (rs r₀) (cs c₀)=0 ∨ H (rs r₀) (cs c₀)=A (rs r₀) (cs c₀) := by
    by_cases h : F (rs r₀) (cs c₀)=0
    · exact Or.inl h
    · exact Or.inr (hagree _ _ h (Or.inr (hj₀ ▸ Finset.mem_insert_self _ _)))
  have exclusive := actual_exclusive_vertices z hz hK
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
/-- The star of a set of shared physical labels in the visible Hermite array. -/
noncomputable def visibleStar (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) :=
  Finset.univ.filter (fun p : Fin m × Fin d => F p.1 p.2≠0 ∧ (p.1∈P ∨ p.2∈Q))

/-- Each shared sample name contributes at most eight positive cells, and
each possibly ambiguous coordinate name contributes at most four. -/
theorem visibleStar_card_le (z : PairRecord f d m) {K} (hK : ValidCellContractions z K)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) :
    (visibleStar (remainingOccupiedIndex z K) P Q).card≤8*P.card+4*Q.card := by
  classical
  let F := remainingOccupiedIndex z K
  let mu := fun s c => (leftF z s c).val+(rightF z s c).val
  let p := fun x : Fin m × Fin d => (if x.1∈P then mu x.1 x.2 else 0)+(if x.2∈Q then mu x.1 x.2 else 0)
  have pos (x) (hx : x∈visibleStar F P Q) : 1≤ p x := by
    obtain ⟨hf,h⟩ := (Finset.mem_filter.mp hx).2
    have hh := occupied_cell_balance z hK x.1 x.2
    change (F x.1 x.2).val+2*K x.1 x.2=mu x.1 x.2 at hh
    have hn : (F x.1 x.2).val≠0 := fun h => hf (Fin.ext h)
    by_cases hr : x.1∈P <;> by_cases hc : x.2∈Q <;> simp_all [p] <;> omega
  have rows (s : Fin m) : (∑c,if s∈P then mu s c else 0)≤ if s∈P then 8 else 0 := by
    by_cases hs : s∈P
    · simp only [hs,if_true,mu,Finset.sum_add_distrib]
      change (∑c,((T _).placedIndex _ _ _ s c).val)+(∑c,((T _).placedIndex _ _ _ s c).val)≤8
      rw [placed_row_degree,placed_row_degree]
      split_ifs <;> decide
    · simp [hs]
  have cols (c : Fin d) : (∑s,if c∈Q then mu s c else 0)≤ if c∈Q then 4 else 0 := by
    by_cases hc : c∈Q
    · simp only [hc,if_true,mu,Finset.sum_add_distrib]
      change colDegree (leftF z) c+colDegree (rightF z) c≤4
      rw [show colDegree (leftF z) c=_ from single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle c,
        show colDegree (rightF z) c=_ from single_column z.2.1.val z.2.2.rightSquare z.2.2.rightCircle c]
      split_ifs <;> decide
    · simp [hc]
  have total : (∑x,p x)≤8*P.card+4*Q.card := by
    simp only [p,Finset.sum_add_distrib,Fintype.sum_prod_type]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s c => if c∈Q then mu s c else 0)]
    apply Nat.add_le_add
    · exact (Finset.sum_le_sum (fun s _ => rows s)).trans_eq (by simp [mul_comm])
    · exact (Finset.sum_le_sum (fun c _ => cols c)).trans_eq (by simp [mul_comm])
  calc
    _=∑_∈visibleStar F P Q,1 := by simp [F]
    _≤∑u∈visibleStar F P Q,p u := Finset.sum_le_sum pos
    _≤_ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans total

theorem actual_ambiguous_star_card_le (z : PairRecord f d m) (hz : z.source=z.target) {K} (hK : ValidCellContractions z K) :
    let F := remainingOccupiedIndex z K
    let P := visibleSharedRows z K
    let Q := visibleSharedInternalColumns z K
    (visibleStar F P (ambiguousColumns z.source F P Q)).card≤68*(1+P.card+Q.card) := by
  classical
  intro F P Q
  have b := (visible_glue_alphabet z hz hK).2
  change (neighborColumns F (P∪sourceRows z.source F)).card≤8*(P.card+2) at b
  have u := Finset.card_union_le Q (neighborColumns F (P∪sourceRows z.source F))
  have v := Finset.card_insert_le z.source (Q∪neighborColumns F (P∪sourceRows z.source F))
  have w := visibleStar_card_le z hK P (ambiguousColumns z.source F P Q)
  change (visibleStar F P (ambiguousColumns z.source F P Q)).card≤8*P.card+4*(insert z.source (Q∪neighborColumns F (P∪sourceRows z.source F))).card at w
  omega
abbrev MarkedPair (f : DerivationTree →₀ ℝ) (d m : ℕ) := PairRecord f d m × (Fin m × Fin d → Fin 3)

private noncomputable def singleSide (z : PairRecord f d m) (b : Bool) : Σ t : f.support,(T t.val).Labeling d m :=
  if b then ⟨z.2.1,z.2.2.rightSquare,z.2.2.rightCircle⟩ else ⟨z.1,z.2.2.leftSquare,z.2.2.leftCircle⟩

private noncomputable def singleSideArray (z : PairRecord f d m) (b : Bool) : FourierIndex d m :=
  (T (singleSide z b).1.val).placedIndex (Cactus.encode_index_le_two _) (singleSide z b).2.1 (singleSide z b).2.2

private theorem singleSide_alternative (z : PairRecord f d m) (b : Bool) : singleSideArray z b=leftF z ∨ singleSideArray z b=rightF z := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A fixed output and the shared physical vertices of an actual valid
contraction. -/
structure RealizesVisibleInterface (o : MarkedPair f d m) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) : Prop where
  source : o.1.source=i
  diagonal : o.1.source=o.1.target
  valid : ValidCellContractions o.1 (mkCount o.2)
  mode : mkMode o.1 o.2=F
  rows : visibleSharedRows o.1 (mkCount o.2)=P
  cols : visibleSharedInternalColumns o.1 (mkCount o.2)=Q

noncomputable def outsideInput (F : Fin m → Fin d → Fin 5) (A : FourierIndex d m) : FourierIndex d m :=
  fun r c => if F r c=0 then 0 else A r c

private theorem one_visible_interface (o w : MarkedPair f d m) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (ho : RealizesVisibleInterface o i F P Q) (hw : RealizesVisibleInterface w i F P Q)
    (b : Bool) (codes : ∀s c,F s c≠0 → s∈P ∨ c∈ambiguousColumns i F P Q → singleSideArray w.1 b s c=singleSideArray o.1 b s c) :
    ∀s c,F s c≠0 → singleSideArray o.1 b s c≠0 → singleSideArray w.1 b s c=singleSideArray o.1 b s c := by
  have hoF : remainingOccupiedIndex o.1 (mkCount o.2)=F := ho.mode
  have hwF : remainingOccupiedIndex w.1 (mkCount w.2)=F := hw.mode
  have own := actual_exclusive_vertices w.1 hw.diagonal hw.valid
  simp only [hw.source,hwF,hw.rows,hw.cols] at own
  have source : o.1.source∈Set.range (singleSide o.1 b).2.2 := by
    cases b
    · exact ⟨(T o.1.1.val).left,rfl⟩
    · exact ⟨(T o.1.2.1.val).right,ho.diagonal.symm⟩
  have step := reconstruct_actual_input o.1 ho.diagonal ho.valid (singleSide o.1 b).1.val (singleSide o.1 b).2.1 (singleSide o.1 b).2.2
    (singleSideArray w.1 b) (singleSide_alternative o.1 b) source
  simp only [hoF,ho.source,ho.rows,ho.cols] at step
  apply step _ _ codes
  · intro r h
    rcases singleSide_alternative w.1 b with l|e
    · rw [l];exact (own.1 r h).1
    · rw [e];exact (own.1 r h).2
  · intro c h
    rcases singleSide_alternative w.1 b with l|e
    · rw [l];exact (own.2 c h).1
    · rw [e];exact (own.2 c h).2

private theorem recover_exterior_pair (o w : MarkedPair f d m) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (ho : RealizesVisibleInterface o i F P Q) (hw : RealizesVisibleInterface w i F P Q)
    (codes : ∀b s c,F s c≠0 → s∈P ∨ c∈ambiguousColumns i F P Q → singleSideArray w.1 b s c=singleSideArray o.1 b s c) :
    ∀b,outsideInput F (singleSideArray o.1 b)=outsideInput F (singleSideArray w.1 b) := by
  intro b
  funext s c
  by_cases h : F s c=0
  · simp [outsideInput,h]
  simp only [outsideInput,h,ite_false]
  by_cases ha : singleSideArray o.1 b s c≠0
  · exact (one_visible_interface o w i F P Q ho hw b (codes b) s c h ha).symm
  by_cases hb : singleSideArray w.1 b s c≠0
  · exact one_visible_interface w o i F P Q hw ho b (fun r c hr hc => (codes b r c hr hc).symm) s c h hb
  exact (not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm

/-- For a specified output, source, and exact shared row and column sets,
the possible pairs of visible inputs number at most 9^(68(1+h+k)).
The bound includes every possible glued coordinate at once. -/
theorem exterior_pairs_card_le (E : Finset (MarkedPair f d m)) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (good : ∀o∈E,RealizesVisibleInterface o i F P Q) :
    (E.image (fun o => (outsideInput F (leftF o.1),outsideInput F (rightF o.1)))).card≤9^(68*(1+P.card+Q.card)) := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨o₀,ho₀⟩ := he
    let A := visibleStar F P (ambiguousColumns i F P Q)
    let S := E.image (fun o => (outsideInput F (leftF o.1),outsideInput F (rightF o.1)))
    let code (p : S) : A → Fin 3 × Fin 3 := fun a => (p.val.1 a.val.1 a.val.2,p.val.2 a.val.1 a.val.2)
    have inj : Function.Injective code := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
      obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      apply Subtype.ext
      have tag (b s c) (hf : F s c≠0) (hh : s∈P ∨ c∈ambiguousColumns i F P Q) :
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
      have both := recover_exterior_pair o w i F P Q (good _ ho) (good _ hw) tag
      exact Prod.ext (both false) (both true)
    have ct := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at ct
    have hh := good o₀ ho₀
    have card := actual_ambiguous_star_card_le o₀.1 hh.diagonal hh.valid
    have hm : remainingOccupiedIndex o₀.1 (mkCount o₀.2)=F := hh.mode
    simp only [hm,hh.source,hh.rows,hh.cols] at card
    exact ct.trans (Nat.pow_le_pow_right (by decide) card)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]
private theorem preimage_card_le_pins {u v : ℕ} (e : Fin u ↪ Fin v) (R : Finset (Fin v)) :
    (pulledBackRows e R).card≤ R.card := by
  calc _=((pulledBackRows e R).image e).card := (Finset.card_image_of_injective _ e.injective).symm
       _≤_ := Finset.card_le_card (by rintro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi;exact (Finset.mem_filter.mp hj).2)

private theorem cells_at_rows_card_le (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (P : Finset (Fin m)) :
    (Finset.univ.filter (fun p : Fin m × Fin d => p.1∈P ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs p.1 p.2≠0)).card≤4*P.card := by
  classical
  let A := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let D := Finset.univ.filter (fun p : Fin m × Fin d => p.1∈P ∧ A p.1 p.2≠0)
  let price := fun p : Fin m × Fin d => if p.1∈P then (A p.1 p.2).val else 0
  have le (p) (hp : p∈D) : 1≤ price p := by
    obtain ⟨hr,ha⟩ := (Finset.mem_filter.mp hp).2
    have hz : ((A p.1 p.2).val)≠0 := fun h => ha (Fin.ext h)
    simp only [price,hr,if_true]
    omega
  have row (s : Fin m) : (∑c : Fin d, price (s,c))≤ if s∈P then 4 else 0 := by
    by_cases hs : s∈P
    · simp only [price,hs,ite_true,A]
      rw [placed_row_degree]
      split_ifs <;> decide
    · simp [price,hs]
  calc
    _=∑_∈D,1 := by simp [D,A]
    _≤∑p∈D,price p := Finset.sum_le_sum le
    _≤∑p,price p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _≤_ := by rw [Fintype.sum_prod_type]; exact (Finset.sum_le_sum (fun s _ => row s)).trans_eq (by simp [mul_comm])

/-- The invisible cells seen by a concrete labeled cactus. -/
noncomputable def invisibleCactusCells (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (F : Fin m → Fin d → Fin 5) :=
  (activeCactusCells t).filter (fun p => F (rs p.1) (cs p.2)=0)

private theorem same_zero_of_color_eq (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    {F H : Fin m → Fin d → Fin 5} (col : invisibleCactusCells t rs cs F=invisibleCactusCells t rs cs H)
    {s : Fin m} {c : Fin d} (ha : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c ≠ 0) :
    F s c=0 ↔ H s c=0 := by
  have hs : s∈Set.range rs := by by_contra h;exact ha ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _)
  have hc : c∈Set.range cs := by by_contra h;exact ha ((T t).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)
  obtain ⟨r,rfl⟩ := hs
  obtain ⟨j,rfl⟩ := hc
  have act : 0<(T t).index r j := by
    apply Nat.pos_of_ne_zero
    intro h
    exact ha (Fin.ext (by rw [(T t).placedIndex_apply];exact h))
  have eq := Finset.ext_iff.mp col (r,j)
  exact (mem_filtered_active (fun p => F (rs p.1) (cs p.2)=0) act).symm.trans
    (eq.trans (mem_filtered_active (fun p => H (rs p.1) (cs p.2)=0) act))

/-- Once the common interior has been summed independently in the two
one-tree norms, each pair of completed trees gives at most exponentially
many possible visible output modes in the number of shared labels.
The bound is uniform in the sizes and shapes of those completions. -/
theorem independent_completion_outputs_le (t u : DerivationTree)
    (r : Fin (T t).squares ↪ Fin m) (c : Fin (T t).circles ↪ Fin d)
    (r' : Fin (T u).squares ↪ Fin m) (c' : Fin (T u).circles ↪ Fin d)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (Fin m → Fin d → Fin 5))
    (colors : ∀F∈E, ColoredAtPins t (pulledBackRows r P) (pulledBackRows c Q) (invisibleCactusCells t r c F) ∧
      ColoredAtPins u (pulledBackRows r' P) (pulledBackRows c' Q) (invisibleCactusCells u r' c' F))
    (external : let A := (T t).placedIndex (Cactus.encode_index_le_two t) r c
                let B := (T u).placedIndex (Cactus.encode_index_le_two u) r' c'
                ∀F∈E, ∀s j, F s j≠0 → (A s j≠0 ∨ B s j≠0) ∧
                  ((s∉P ∨ A s j=0) → (F s j).val=(A s j).val+(B s j).val)) :
    E.card≤(2^(1+4*P.card+2*Q.card))^2*5^(4*P.card) := by
  classical
  let A := (T t).placedIndex (Cactus.encode_index_le_two t) r c
  let B := (T u).placedIndex (Cactus.encode_index_le_two u) r' c'
  let W := Finset.univ.filter (fun p : Fin m × Fin d => p.1∈P ∧ A p.1 p.2≠0)
  let X := Finset.univ.filter (ColoredAtPins t (pulledBackRows r P) (pulledBackRows c Q))
  let Y := Finset.univ.filter (ColoredAtPins u (pulledBackRows r' P) (pulledBackRows c' Q))
  let code (F : E) : (X × Y) × (W → Fin 5) :=
    ((⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(colors _ F.property).1⟩⟩,
      ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(colors _ F.property).2⟩⟩),fun p => F.val p.val.1 p.val.2)
  have inj : Function.Injective code := by
    intro F H he
    apply Subtype.ext
    funext s j
    by_cases hw : (s,j)∈W
    · exact congrFun (congrArg Prod.snd he) ⟨(s,j),hw⟩
    have hw' : s∉P ∨ A s j=0 := by
      by_cases hp : s∈P
      · exact Or.inr (by by_contra hn; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hn⟩))
      · exact Or.inl hp
    have eqA := congrArg (fun p : (X × Y) × (W → Fin 5) => p.1.1.val) he
    have eqB := congrArg (fun p : (X × Y) × (W → Fin 5) => p.1.2.val) he
    have zeros : F.val s j=0 ↔ H.val s j=0 := by
      by_cases a : A s j≠0
      · exact same_zero_of_color_eq t r c eqA a
      by_cases b : B s j≠0
      · exact same_zero_of_color_eq u r' c' eqB b
      have empty (G : E) : G.val s j=0 := by
        by_contra h
        exact ((external _ G.property _ _ h).1.elim a b)
      simp [empty]
    by_cases h : F.val s j=0
    · exact h.trans (zeros.mp h).symm
    · exact Fin.ext (((external _ F.property _ _ h).2 hw').trans ((external _ H.property _ _ (mt zeros.mpr h)).2 hw').symm)
  have cx : X.card≤2^(1+4*P.card+2*Q.card) :=
    (card_coloredAtPins_le t _ _).trans (Nat.pow_le_pow_right (by decide) (by
      have hr := preimage_card_le_pins r P
      have hc := preimage_card_le_pins c Q
      omega))
  have cy : Y.card≤2^(1+4*P.card+2*Q.card) :=
    (card_coloredAtPins_le u _ _).trans (Nat.pow_le_pow_right (by decide) (by
      have hr := preimage_card_le_pins r' P
      have hc := preimage_card_le_pins c' Q
      omega))
  have cw : W.card≤4*P.card := cells_at_rows_card_le t r c P
  have bound := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound.trans (by rw [pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul cx cy) (Nat.pow_le_pow_right (by decide) cw))
private theorem used_row_has_cell (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d) (r : Fin (T t).squares) :
    ∃c,(T t).placedIndex (Cactus.encode_index_le_two t) rs cs (rs r) c≠0 := by
  obtain ⟨j,h⟩ := Cactus.encode_square_not_isolated t r
  refine ⟨cs j,fun hh => h ?_⟩
  have hi := congrArg Fin.val hh
  rwa [(T t).placedIndex_apply] at hi

private theorem used_col_has_cell (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d) (j : Fin (T t).circles) :
    ∃r,(T t).placedIndex (Cactus.encode_index_le_two t) rs cs r (cs j)≠0 := by
  obtain ⟨r,h⟩ := Cactus.encode_circle_not_isolated t j
  refine ⟨rs r,fun hh => h ?_⟩
  have hi := congrArg Fin.val hh
  rwa [(T t).placedIndex_apply] at hi

private theorem zero_mark_visible {z : PairRecord f d m} {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (zero : ∀s c,K s c=0) {s c} (h : leftF z s c≠0 ∨ rightF z s c≠0) : remainingOccupiedIndex z K s c≠0 := by
  intro hf
  have bal := occupied_cell_balance z hK s c
  change (remainingOccupiedIndex z K s c).val+2*K s c=(leftF z s c).val+(rightF z s c).val at bal
  rw [hf,zero] at bal
  change 0+2*0=(leftF z s c).val+(rightF z s c).val at bal
  exact h.elim (fun l => l (Fin.ext (by omega))) (fun r => r (Fin.ext (by omega)))

private theorem visibleCols_of_zero_marks (z : PairRecord f d m) {K} (hK : ValidCellContractions z K) (zero : ∀s c,K s c=0) :
    visibleSharedInternalColumns z K=((sharedCols z).erase z.source).erase z.glue := by
  ext j
  simp only [visibleSharedInternalColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,mem_shared]
  constructor
  · rintro ⟨hs,hg,⟨u,_,hl⟩,v,_,hr⟩
    refine ⟨hg,hs,?_,?_⟩
    · by_contra hn
      exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
    · by_contra hn
      exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
  · rintro ⟨hg,hs,⟨a,ha⟩,b,hb⟩
    obtain ⟨r,hr⟩ := used_col_has_cell z.1.val z.2.2.leftSquare z.2.2.leftCircle a
    obtain ⟨s,hs'⟩ := used_col_has_cell z.2.1.val z.2.2.rightSquare z.2.2.rightCircle b
    rw [ha] at hr
    rw [hb] at hs'
    exact ⟨hs,hg,⟨r,zero_mark_visible hK zero (Or.inl hr),hr⟩,s,zero_mark_visible hK zero (Or.inr hs'),hs'⟩

private theorem source_glue_card (z : PairRecord f d m) (diag : z.source=z.target) :
    (((sharedCols z).erase z.source).erase z.glue).card+1=circleRepeats z.2.2 := by
  have sr : z.source∈sharedCols z := (mem_shared z _).mpr ⟨⟨_,rfl⟩,⟨_,diag.symm⟩⟩
  have gl : z.glue∈sharedCols z := (mem_shared z _).mpr ⟨⟨_,rfl⟩,⟨_,z.2.2.glue.symm⟩⟩
  have ne : z.glue≠z.source := fun h => (Cactus.encode z.1.val).boundary_distinct (z.2.2.leftCircle.injective h.symm)
  have a := Finset.card_erase_add_one sr
  have b := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne,gl⟩ : z.glue∈(sharedCols z).erase z.source)
  have c := shared_card z
  omega

/-- The only nonconstant Hermite modes failing the two-weight interface
threshold occur on completely row-disjoint pairs with zero Wick marks.
Their additional physical column count is one more than the visible
internal column count. This conclusion includes backtracking pairs. -/
theorem low_nonconstant_pair (z : PairRecord f d m) (diag : z.source=z.target) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (nonconstant : ∃r b,remainingOccupiedIndex z K r b≠0)
    (low : 2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card<2) :
    (∀s c,K s c=0) ∧ cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ (visibleSharedInternalColumns z K).card+1=circleRepeats z.2.2 := by
  classical
  have empty : visibleSharedRows z K=∅ := Finset.card_eq_zero.mp (by omega)
  have zero (s c) : K s c=0 := by
    by_contra hn
    have pos := Nat.pos_of_ne_zero hn
    by_cases invisible : remainingOccupiedIndex z K s c=0
    · exact (Nat.not_lt_of_ge (nonconstant_invisible_cell_separator z diag hK nonconstant ⟨s,c,invisible,pos⟩)) low
    have h₁ := pos.trans_le (hK s c).1
    have h₂ := pos.trans_le (hK s c).2
    have l : leftF z s c≠0 := fun h => by rw [h] at h₁;exact h₁.false
    have r : rightF z s c≠0 := fun h => by rw [h] at h₂;exact h₂.false
    have bad : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,invisible,l⟩,c,invisible,r⟩
    simpa [empty] using bad
  have disjoint (a b) : z.2.2.leftSquare a≠z.2.2.rightSquare b := by
    intro e
    obtain ⟨c,hc⟩ := used_row_has_cell z.1.val z.2.2.leftSquare z.2.2.leftCircle a
    obtain ⟨j,hj⟩ := used_row_has_cell z.2.1.val z.2.2.rightSquare z.2.2.rightCircle b
    rw [←e] at hj
    have bad : z.2.2.leftSquare a∈visibleSharedRows z K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,zero_mark_visible hK zero (Or.inl hc),hc⟩,j,zero_mark_visible hK zero (Or.inr hj),hj⟩
    simpa [empty] using bad
  have rows : rowRepeats z.2.2=0 := by
    rw [rowRepeats_eq,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    rintro b h
    obtain ⟨a,e⟩ := (Finset.mem_filter.mp h).2
    exact disjoint a b e
  exact ⟨zero,cellsDisjoint_of_rows z.2.2 disjoint,rows,by rw [visibleCols_of_zero_marks z hK zero];exact source_glue_card z diag⟩

end EllipsoidFitting.Roadmap.FirstFluctuation
