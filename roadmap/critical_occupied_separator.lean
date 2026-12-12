import roadmap.critical_quadratic_occupied

/-! # The least visible interface of an occupied matrix summand -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T single_column from roadmap.critical_nonback_geometry
open private target_ne_glue from roadmap.critical_glue_block_projection
open private boundary_unit from roadmap.critical_single_column
open private mixed_row_shared invisible_degrees_eq from roadmap.critical_visible_interface
open private boundary_glue_equalities two_endpoint_mixed_inclusions from roadmap.critical_matrix_interface
open private occupiedMask from roadmap.critical_occupied
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

theorem off_diagonal_remaining_nonzero (z : PairRecord f d m) (neq : z.source≠z.target) {K} (hK : ValidCellContractions z K) :
    ∃s c,remainingOccupiedIndex z K s c≠0 := by
  by_contra! h
  have eq : leftF z=rightF z := by funext s c;exact invisible_degrees_eq z hK (h s c)
  have right : colDegree (rightF z) z.target=1 := (single_column _ _ _ _).trans
    ((if_pos (show z.target∈Set.range z.2.2.rightCircle from ⟨_,rfl⟩)).trans (if_pos (Or.inr rfl)))
  have left := single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle z.target
  change colDegree (leftF z) z.target=(if z.target∈Set.range z.2.2.leftCircle then if z.target=z.source ∨ z.target=z.glue then 1 else 2 else 0) at left
  rw [eq,right] at left
  simp only [neq.symm,target_ne_glue z,false_or,ite_false] at left
  split_ifs at left <;> omega

private theorem boundary_excluded_separator (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (root : Fin (T t).circles) (boundary : root=(T t).left ∨ root=(T t).right)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0)
    (hv : ∃s c,remainingOccupiedIndex z K s c≠0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0) :
    2≤2*(visibleSharedRows z K).card+((pinnedInterfaceColumns z K).erase (cs root)).card := by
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
  have H := CactusSeparatorProof.cactus_two_color_separator t color
    ⟨r,c,s,u,hrc,hsu,fun he => hs ((decide_eq_decide.mp he).mp hr)⟩
  let R := Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) color)
  let C := Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) color)
  obtain ⟨setR,setC⟩ := two_endpoint_mixed_inclusions z hK t rs cs side
  have a := Finset.card_le_card setR
  have degree (s : Fin (T t).squares) : (T t).index s root=if (s:ℕ)=0 then 1 else 0 := by
    rcases boundary with he|he
    · rw [he];exact (Cactus.encode_rootedBoundary t s).1
    · rw [he];exact (Cactus.encode_rootedBoundary t s).2
  have excl : root∉C := by
    intro mem
    obtain ⟨s,u,hs,hu,hn⟩ := (Finset.mem_filter.mp mem).2
    have sr : (s:ℕ)=0 := by by_contra hh;simp [degree,hh] at hs
    have ur : (u:ℕ)=0 := by by_contra hh;simp [degree,hh] at hu
    exact hn (congrArg (fun v => color v root) (Fin.ext (sr.trans ur.symm)))
  have smaller : C.image cs ⊆ (pinnedInterfaceColumns z K).erase (cs root) := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,setC hj⟩
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hj
    exact fun e => excl (cs.injective e ▸ hc)
  have b := Finset.card_le_card smaller
  rw [Finset.card_image_of_injective _ rs.injective] at a
  rw [Finset.card_image_of_injective _ cs.injective] at b
  change 2≤2*R.card+C.card at H
  change R.card≤_ at a
  change C.card≤_ at b
  omega

private theorem endpoint_mixed_separator (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (side : (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=leftF z ∨ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs=rightF z)
    (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0)
    (hv : ∃s c,remainingOccupiedIndex z K s c≠0 ∧ (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0) :
    2≤2*(visibleSharedRows z K).card+(pinnedInterfaceColumns z K).card := by
  have h := boundary_excluded_separator z hK t rs cs (T t).left (Or.inl rfl) side hi hv
  exact h.trans (Nat.add_le_add_left (Finset.card_le_card (Finset.erase_subset _ _)) _)

theorem nonconstant_two_endpoint_separator (z : PairRecord f d m)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (nonconstant : ∃r b,remainingOccupiedIndex z K r b≠0) (hi : ∃s c,remainingOccupiedIndex z K s c=0 ∧ 0< K s c) :
    2≤2*(visibleSharedRows z K).card+(pinnedInterfaceColumns z K).card := by
  obtain ⟨s,c,hs,hp⟩ := hi
  obtain ⟨r,b,hr⟩ := nonconstant
  have left : leftF z s c≠0 := fun hh => by have h := hp.trans_le (hK s c).1;rw [hh] at h;exact (Nat.lt_irrefl 0) h
  have right : rightF z s c≠0 := (invisible_degrees_eq z hK hs) ▸ left
  by_cases hl : leftF z r b=0
  · have hR : rightF z r b≠0 := by
      intro hh
      apply hr
      exact Fin.ext (by simp [remainingOccupiedIndex,occupiedLeadingIndex,hl,hh])
    exact endpoint_mixed_separator z hK _ z.2.2.rightSquare z.2.2.rightCircle (Or.inr rfl) ⟨s,c,hs,right⟩ ⟨r,b,hr,hR⟩
  · exact endpoint_mixed_separator z hK _ z.2.2.leftSquare z.2.2.leftCircle (Or.inl rfl) ⟨s,c,hs,left⟩ ⟨r,b,hr,hl⟩

/-- Every physically overlapping pair that fails to backtrack has two units
of visible interface. A visibly shared row contributes two units and a
shared coordinate retained in the two-boundary interface contributes one. -/
theorem occupied_pair_interface_lower (z : PairRecord f d m) (overlap : ¬cellsDisjoint z.2.2)
    (nb : ¬z.2.2.Backtracks) {K} (valid : ValidCellContractions z K) :
    2 ≤ 2*(visibleSharedRows z K).card+(pinnedInterfaceColumns z K).card := by
  classical
  have common : ∃s c, leftF z s c≠0 ∧ rightF z s c≠0 := by
    by_contra! separated
    exact overlap (fun s c => (em (leftF z s c=0)).elim Or.inl (fun h => Or.inr (separated s c h)))
  obtain ⟨s,c,hl,hr⟩ := common
  by_cases h : remainingOccupiedIndex z K s c=0
  · have pos : 0 < K s c := by
      have b := occupied_cell_balance z valid s c
      rw [h] at b
      have hp : (leftF z s c).val≠0 := fun e => hl (Fin.ext e)
      change 0+2*K s c=(leftF z s c).val+(rightF z s c).val at b
      omega
    have live : ∃u v,remainingOccupiedIndex z K u v≠0 := by
      by_cases diag : z.source=z.target
      · exact diagonal_nonback_remaining_ne_zero z diag nb valid
      · exact off_diagonal_remaining_nonzero z diag valid
    exact nonconstant_two_endpoint_separator z valid live ⟨s,c,h,pos⟩
  · have mem : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,h,hl⟩,c,h,hr⟩
    have := Finset.card_pos.mpr ⟨s,mem⟩
    omega

/-- The original occupied matrix can be restricted to its genuinely
nonempty interface bins before taking operator norms. -/
theorem occupied_matrix_two_interfaces (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (v : Fin m → Fin d → ℝ) :
    matrixContractionSector f a occupiedMask keep v =
      matrixContractionSector f a occupiedMask (fun z K => keep z K ∧
        2 ≤ 2*(visibleSharedRows z K).card+(pinnedInterfaceColumns z K).card) v := by
  classical
  ext i j
  unfold matrixContractionSector
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext o
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨⟨occ,si,tj⟩,valid⟩,h⟩
    exact ⟨⟨⟨occ,si,tj⟩,valid⟩,h,occupied_pair_interface_lower o.1 occ.2.1 occ.1.2 valid⟩
  · rintro ⟨ok,h,_⟩
    exact ⟨ok,h⟩

private theorem erased_endpoint_count {i j : Fin d} (Q E : Finset (Fin d)) :
    ((Q ∪ ({i,j} ∩ E)).erase i).card ≤ Q.card+1 := by
  have inc : (Q ∪ ({i,j} ∩ E)).erase i ⊆ insert j Q := by
    intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp mem with h|h
    · exact Finset.mem_insert_of_mem h
    · have xj : x=j := by
        have q := (Finset.mem_inter.mp h).1
        simpa only [Finset.mem_insert,Finset.mem_singleton,ne,false_or] using q
      exact xj ▸ Finset.mem_insert_self _ _
  exact (Finset.card_le_card inc).trans (Finset.card_insert_le ..)

/-- Even when both exterior coordinates lie on both input trees, a fully
invisible row of an occupied nonbacktracking pair forces a genuinely
interior surviving column whenever no shared sample row is visible. -/
theorem occupied_pair_interior_nonempty (z : PairRecord f d m) (overlap : ¬cellsDisjoint z.2.2)
    (nb : ¬z.2.2.Backtracks) {K} (valid : ValidCellContractions z K) (rows : visibleSharedRows z K=∅) :
    (interiorInterfaceColumns z K).Nonempty := by
  classical
  have common : ∃s c, leftF z s c≠0 ∧ rightF z s c≠0 := by
    by_contra! separated
    exact overlap (fun s c => (em (leftF z s c=0)).elim Or.inl (fun h => Or.inr (separated s c h)))
  obtain ⟨s,c,hl,hr⟩ := common
  have invisible : remainingOccupiedIndex z K s c=0 := by
    by_contra h
    have mem : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,h,hl⟩,c,h,hr⟩
    simpa only [rows,Finset.notMem_empty] using mem
  have live : ∃u v,remainingOccupiedIndex z K u v≠0 := by
    by_cases diag : z.source=z.target
    · exact diagonal_nonback_remaining_ne_zero z diag nb valid
    · exact off_diagonal_remaining_nonzero z diag valid
  obtain ⟨u,v,uv⟩ := live
  apply Finset.card_pos.mp
  by_cases al : leftF z u v=0
  · have ar : rightF z u v≠0 := fun eq => uv (Fin.ext (by simp [remainingOccupiedIndex,occupiedLeadingIndex,al,eq]))
    have sep := boundary_excluded_separator z valid _ z.2.2.rightSquare z.2.2.rightCircle
      (T z.2.1.val).right (Or.inr rfl) (Or.inr rfl) ⟨s,c,invisible,hr⟩ ⟨u,v,uv,ar⟩
    have cap := erased_endpoint_count (i:=z.target) (j:=z.source) (interiorInterfaceColumns z K) (sharedCols z)
    rw [Finset.pair_comm z.target z.source] at cap
    change ((pinnedInterfaceColumns z K).erase z.target).card ≤ _ at cap
    change 2 ≤ 2*(visibleSharedRows z K).card+((pinnedInterfaceColumns z K).erase z.target).card at sep
    rw [rows,Finset.card_empty] at sep
    omega
  · have sep := boundary_excluded_separator z valid _ z.2.2.leftSquare z.2.2.leftCircle
      (T z.1.val).left (Or.inl rfl) (Or.inl rfl) ⟨s,c,invisible,hl⟩ ⟨u,v,uv,al⟩
    have cap := erased_endpoint_count (i:=z.source) (j:=z.target) (interiorInterfaceColumns z K) (sharedCols z)
    change ((pinnedInterfaceColumns z K).erase z.source).card ≤ _ at cap
    change 2 ≤ 2*(visibleSharedRows z K).card+((pinnedInterfaceColumns z K).erase z.source).card at sep
    rw [rows,Finset.card_empty] at sep
    omega

private theorem live_glue_of_uncrossed (z : PairRecord f d m) {K} (valid : ValidCellContractions z K)
    (rows : visibleSharedRows z K=∅) (uncrossed : z.source∉sharedCols z ∨ z.target∉sharedCols z) :
    (∃s,remainingOccupiedIndex z K s z.glue≠0 ∧ leftF z s z.glue≠0) ∧
    (∃s,remainingOccupiedIndex z K s z.glue≠0 ∧ rightF z s z.glue≠0) := by
  let l := z.2.2.leftSquare (glueRoot z.1.val)
  let r := z.2.2.rightSquare (glueRoot z.2.1.val)
  have lg (s) : leftF z s z.glue=if s=l then 1 else 0 := boundary_unit _ _ _ _ (Or.inr rfl) _
  have rg (s) : rightF z s z.glue=if s=r then 1 else 0 := by
    rw [show z.glue=z.2.2.rightCircle (T z.2.1.val).left from z.2.2.glue]
    exact boundary_unit _ _ _ _ (Or.inl rfl) _
  have lgl : leftF z l z.glue≠0 := by rw [lg,if_pos rfl];decide
  have rgr : rightF z r z.glue≠0 := by rw [rg,if_pos rfl];decide
  have neq : l≠r := by
    intro eq
    have rgl : rightF z l z.glue≠0 := by rw [eq];exact rgr
    have erase : remainingOccupiedIndex z K l z.glue=0 := by
      by_contra live
      have hit : l∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,live,lgl⟩,_,live,rgl⟩
      simpa only [rows,Finset.notMem_empty] using hit
    have hit : l∈visibleSharedRows z K := by
      apply mixed_row_shared z valid ⟨_,erase,lgl⟩
      rcases uncrossed with i|j
      · have rr : z.source∉Set.range z.2.2.rightCircle := fun h => i ((mem_shared z _).mpr ⟨⟨_,rfl⟩,h⟩)
        have right : rightF z l z.source=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ rr
        have left : leftF z l z.source≠0 := by rw [(boundary_glue_equalities z l).1];exact lgl
        exact Or.inl ⟨_,fun e => left ((invisible_degrees_eq z valid e).trans right),left⟩
      · have ll : z.target∉Set.range z.2.2.leftCircle := fun h => j ((mem_shared z _).mpr ⟨h,⟨_,rfl⟩⟩)
        have left : leftF z l z.target=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ ll
        have right : rightF z l z.target≠0 := by rw [(boundary_glue_equalities z l).2];exact rgl
        exact Or.inr ⟨_,fun e => right ((invisible_degrees_eq z valid e).symm.trans left),right⟩
    simpa only [rows,Finset.notMem_empty] using hit
  refine ⟨⟨l,?_,lgl⟩,r,?_,rgr⟩
  · exact fun e => lgl ((invisible_degrees_eq z valid e).trans (by simp [rg,neq]))
  · exact fun e => rgr ((invisible_degrees_eq z valid e).symm.trans (by simp [lg,neq.symm]))

/-- With no surviving common row, a single surviving common interior
column forces both exterior names onto both input trees. -/
theorem one_interior_forces_both_exteriors (z : PairRecord f d m) (overlap : ¬cellsDisjoint z.2.2)
    {K} (valid : ValidCellContractions z K) (rows : visibleSharedRows z K=∅)
    (one : (interiorInterfaceColumns z K).card≤1) : z.source∈sharedCols z ∧ z.target∈sharedCols z := by
  classical
  by_contra! miss
  have nope : z.source∉sharedCols z ∨ z.target∉sharedCols z := by
    by_cases h : z.source∈sharedCols z
    · exact Or.inr (miss h)
    · exact Or.inl h
  obtain ⟨⟨u,ul,lgl⟩,v,vr,rgr⟩ := live_glue_of_uncrossed z valid rows nope
  have common : ∃s c, leftF z s c≠0 ∧ rightF z s c≠0 := by
    by_contra! separated
    exact overlap (fun s c => (em (leftF z s c=0)).elim Or.inl (fun e => Or.inr (separated s c e)))
  obtain ⟨s,c,hl,hr⟩ := common
  have invisible : remainingOccupiedIndex z K s c=0 := by
    by_contra h
    have mem : s∈visibleSharedRows z K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,h,hl⟩,c,h,hr⟩
    simpa only [rows,Finset.notMem_empty] using mem
  have cap (i j : Fin d) (h : i∉sharedCols z) :
      ((interiorInterfaceColumns z K ∪ ({i,j}∩sharedCols z)).erase j).card≤(interiorInterfaceColumns z K).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    rcases Finset.mem_union.mp mem with hin|hout
    · exact hin
    · obtain ⟨ends,both⟩ := Finset.mem_inter.mp hout
      have qi : q=i := by simpa only [Finset.mem_insert,Finset.mem_singleton,ne,or_false] using ends
      exact (h (qi ▸ both)).elim
  rcases nope with i|j
  · have sep := boundary_excluded_separator z valid _ z.2.2.rightSquare z.2.2.rightCircle (T z.2.1.val).right (Or.inr rfl)
        (Or.inr rfl) ⟨s,c,invisible,hr⟩ ⟨v,z.glue,vr,rgr⟩
    have h := cap z.source z.target i
    change ((pinnedInterfaceColumns z K).erase z.target).card≤_ at h
    change 2 ≤ 2*(visibleSharedRows z K).card+((pinnedInterfaceColumns z K).erase z.target).card at sep
    rw [rows,Finset.card_empty] at sep
    omega
  · have sep := boundary_excluded_separator z valid _ z.2.2.leftSquare z.2.2.leftCircle (T z.1.val).left (Or.inl rfl)
        (Or.inl rfl) ⟨s,c,invisible,hl⟩ ⟨u,z.glue,ul,lgl⟩
    have h := cap z.target z.source j
    rw [Finset.pair_comm z.target z.source] at h
    change ((pinnedInterfaceColumns z K).erase z.source).card≤_ at h
    change 2 ≤ 2*(visibleSharedRows z K).card+((pinnedInterfaceColumns z K).erase z.source).card at sep
    rw [rows,Finset.card_empty] at sep
    omega

end EllipsoidFitting.Roadmap.FirstFluctuation
