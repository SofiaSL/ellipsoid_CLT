import roadmap.critical_single_column
import graph.cactus_separator

/-! # Wick contractions on the diagonal of the first collision

Coincident exterior columns already account for one column in addition to
the glue. With exactly those two shared columns, both are boundary columns
on each tree. Their boundary rows determine the entire contraction. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private T shared_card from roadmap.critical_nonback_geometry
open private boundary_unit from roadmap.critical_single_column
open private target_ne_glue from roadmap.critical_glue_block_projection
open private upperAt doubleCell from roadmap.critical_single_column_diagonal_sum
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem diagonal_shared_pair (z : PairRecord f d m) (he : z.source=z.target) :
    {z.source,z.glue} ⊆ sharedCols z := by
  have hs : z.source∈sharedCols z := (mem_shared z _).mpr
    ⟨Set.mem_range_self _,he ▸ Set.mem_range_self _⟩
  have hg : z.glue∈sharedCols z := (mem_shared z _).mpr
    ⟨Set.mem_range_self _,⟨_,z.2.2.glue.symm⟩⟩
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hs hg

/-- Equal exterior labels force a second shared column. -/
theorem diagonal_circleRepeats_pos (z : PairRecord f d m) (he : z.source=z.target) :
    0 < circleRepeats z.2.2 := by
  have hn : z.source≠z.glue := he ▸ target_ne_glue z
  have h := Finset.card_le_card (diagonal_shared_pair z he)
  simp [hn,shared_card] at h
  omega

/-- Every pair field supported on a single common glue column has zero diagonal,
regardless of its row intersections, amplitudes or Gaussian sample. -/
theorem pairSector_diagonal_zero_of_circleRepeats_zero (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z, P z → circleRepeats z.2.2=0)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : pairSector f a P v i i=0 := by
  apply Finset.sum_eq_zero
  intro z _
  apply ite_eq_right
  rintro ⟨hp,hi,hj⟩
  have hh := diagonal_circleRepeats_pos z (hi.trans hj.symm)
  rw [hP z hp] at hh
  exact hh.false

@[simp] theorem firstSingleColumnOffdiag_apply_self (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : firstSingleColumnOffdiag ε f v i i=0 := by
  apply Finset.sum_eq_zero
  intro z _
  apply ite_eq_right
  exact fun h => h.1.2 (h.2.1.trans h.2.2.symm)

private theorem diagonal_boundary_values (z : PairRecord f d m) (he : z.source=z.target)
    {c : Fin d} (hc : c=z.source ∨ c=z.glue) (s : Fin m) :
    leftF z s c=(if s=z.2.2.leftSquare (glueRoot z.1.val) then 1 else 0) ∧
    rightF z s c=(if s=z.2.2.rightSquare (glueRoot z.2.1.val) then 1 else 0) := by
  rcases hc with rfl|rfl
  · constructor
    · exact boundary_unit _ _ _ _ (Or.inl rfl) _
    · rw [he]
      exact boundary_unit _ _ _ _ (Or.inr rfl) _
  · constructor
    · exact boundary_unit _ _ _ _ (Or.inr rfl) _
    · change rightF z s (z.2.2.leftCircle _) = _
      rw [z.2.2.glue]
      exact boundary_unit _ _ _ _ (Or.inl rfl) _

/-- A diagonal nonbacktracking pair always leaves at least one nonconstant
Hermite coordinate. Erasing all cells would identify both labeled trees
with reversed exterior columns. -/
theorem diagonal_nonback_remaining_ne_zero (z : PairRecord f d m) (he : z.source=z.target)
    (hn : ¬z.2.2.Backtracks) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    ∃ s c,remainingOccupiedIndex z K s c≠0 := by
  by_contra! hz
  have hsame : leftF z=rightF z := by
    funext s c
    apply Fin.ext
    have hbal := occupied_cell_balance z hK s c
    rw [hz s c] at hbal
    change 0+2*K s c=(leftF z s c).val+(rightF z s c).val at hbal
    obtain ⟨hl,hr⟩ := hK s c
    omega
  let τ := (T z.1.val).transpose
  let σ := T z.2.1.val
  let e := τ.isoOfPlacedIndexEq σ (Cactus.encode_index_le_two _) (Cactus.encode_index_le_two _)
    (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
    (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
    z.2.2.leftSquare z.2.2.leftCircle z.2.2.rightSquare z.2.2.rightCircle hsame z.2.2.glue he
  apply hn
  refine ⟨e,fun s => ?_,fun c => ?_⟩
  · exact (τ.isoOfPlacedIndexEq_square_label σ _ _ _ _ _ _ _ _ _ _ _ _ _ s).symm
  · exact (τ.isoOfPlacedIndexEq_circle_label σ _ _ _ _ _ _ _ _ _ _ _ _ _ c).symm

/-- There are precisely two possible paired cells on this diagonal. Both
exist exactly when the root rows of the two trees coincide. -/
theorem diagonal_one_extra_hasPairAt (z : PairRecord f d m) (he : z.source=z.target)
    (hk : circleRepeats z.2.2=1) (s : Fin m) (c : Fin d) :
    hasPairAt z (s,c) ↔ (c=z.source ∨ c=z.glue) ∧
      s=z.2.2.leftSquare (glueRoot z.1.val) ∧ s=z.2.2.rightSquare (glueRoot z.2.1.val) := by
  have hn : z.source≠z.glue := he ▸ target_ne_glue z
  have hcset : ({z.source,z.glue} : Finset (Fin d))=sharedCols z :=
    Finset.eq_of_subset_of_card_le (diagonal_shared_pair z he) (by simp [shared_card,hk,hn])
  constructor
  · rintro ⟨hl,hr⟩
    have hshared : c∈sharedCols z := (mem_shared z _).mpr ⟨by
      by_contra h
      exact hl ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h),by
      by_contra h
      exact hr ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h)⟩
    rw [←hcset] at hshared
    have hc : c=z.source ∨ c=z.glue := by simpa using hshared
    obtain ⟨hL,hR⟩ := diagonal_boundary_values z he hc s
    exact ⟨hc,by by_contra h; exact hl (hL.trans (ite_eq_right h)),
      by by_contra h; exact hr (hR.trans (ite_eq_right h))⟩
  · rintro ⟨hc,hs,ht⟩
    obtain ⟨hL,hR⟩ := diagonal_boundary_values z he hc s
    rw [ite_eq_left hs] at hL
    rw [ite_eq_left ht] at hR
    exact ⟨fun h => (by decide : (1 : Fin 3)≠0) (hL.symm.trans h),
      fun h => (by decide : (1 : Fin 3)≠0) (hR.symm.trans h)⟩

/-- The boundary cells of the left root row at its two external columns. -/
noncomputable def diagonalRootCells (z : PairRecord f d m) : Finset (Fin m × Fin d) :=
  {(z.2.2.leftSquare (glueRoot z.1.val),z.source),
   (z.2.2.leftSquare (glueRoot z.1.val),z.glue)}

private theorem diagonal_root_cells_card (z : PairRecord f d m) (he : z.source=z.target) :
    (diagonalRootCells z).card=2 := by
  have hn : z.source≠z.glue := he ▸ target_ne_glue z
  simp [diagonalRootCells,hn]

open private single_column from roadmap.critical_nonback_geometry

private noncomputable def diagonalColumnCapacity (z : PairRecord f d m) (c : Fin d) : ℕ :=
  if c∈sharedCols z then if c=z.source ∨ c=z.glue then 1 else 2 else 0

private theorem diagonal_shared_column_degrees (z : PairRecord f d m) (he : z.source=z.target)
    {c : Fin d} (hc : c∈sharedCols z) :
    (∑s,(leftF z s c).val)=diagonalColumnCapacity z c ∧
    (∑s,(rightF z s c).val)=diagonalColumnCapacity z c := by
  obtain ⟨hl,hr⟩ := (mem_shared z c).mp hc
  constructor
  · simpa only [colDegree,diagonalColumnCapacity,ite_eq_left hc,ite_eq_left hl] using
      single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle c
  · have h := single_column z.2.1.val z.2.2.rightSquare z.2.2.rightCircle c
    change (∑s,(rightF z s c).val)=(if c∈Set.range z.2.2.rightCircle then
      if c=z.2.2.rightCircle (T z.2.1.val).left ∨ c=z.target then 1 else 2 else 0) at h
    rw [ite_eq_left hr,←z.2.2.glue,←he] at h
    simp only [or_comm (a:=c=z.glue)] at h
    simpa only [diagonalColumnCapacity,ite_eq_left hc] using h

private theorem diagonal_pairs_le_capacity (z : PairRecord f d m) (he : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) (c : Fin d) :
    (∑s,K s c)≤ diagonalColumnCapacity z c := by
  by_cases hc : c∈sharedCols z
  · exact (Finset.sum_le_sum (fun s _ => (hK s c).1)).trans_eq (diagonal_shared_column_degrees z he hc).1
  · rw [diagonalColumnCapacity,ite_eq_right hc,Nat.le_zero]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hL : c∈Set.range z.2.2.leftCircle
    · have hr : c∉Set.range z.2.2.rightCircle := fun h => hc ((mem_shared z c).mpr ⟨hL,h⟩)
      have hz : rightF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hr
      simpa only [hz,Fin.val_zero,Nat.le_zero] using (hK s c).2
    · have hz : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hL
      simpa only [hz,Fin.val_zero,Nat.le_zero] using (hK s c).1

private theorem diagonal_total_capacity (z : PairRecord f d m) (he : z.source=z.target) :
    (∑c,diagonalColumnCapacity z c)=2*circleRepeats z.2.2 := by
  let D : Finset (Fin d) := {z.source,z.glue}
  let H := sharedCols z
  have hD : D⊆H := diagonal_shared_pair z he
  have hDC : D.card=2 := by simp [D,show z.source≠z.glue from he ▸ target_ne_glue z]
  have hsum := Finset.sum_subset (f:=diagonalColumnCapacity z) (Finset.subset_univ H) (fun c _ hc => (ite_eq_right hc : diagonalColumnCapacity z c=0))
  rw [←hsum,←Finset.sum_sdiff hD]
  have h₁ (c) (hc : c∈D) : diagonalColumnCapacity z c=1 := by
    have hb : c=z.source ∨ c=z.glue := by simpa only [D,Finset.mem_insert,Finset.mem_singleton] using hc
    simp only [diagonalColumnCapacity,ite_eq_left (show c∈sharedCols z from hD hc),ite_eq_left hb]
  have h₂ (c) (hc : c∈H\D) : diagonalColumnCapacity z c=2 := by
    have hb : ¬(c=z.source ∨ c=z.glue) := by
      simpa only [D,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_sdiff.mp hc).2
    simp only [diagonalColumnCapacity,ite_eq_left (show c∈sharedCols z from (Finset.mem_sdiff.mp hc).1),ite_eq_right hb]
  rw [Finset.sum_congr rfl h₁,Finset.sum_congr rfl h₂]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset hD,hDC,
    show H.card=circleRepeats z.2.2+1 from shared_card z]
  have hp := diagonal_circleRepeats_pos z he
  change (circleRepeats z.2.2+1-2)*2+2=2*circleRepeats z.2.2
  omega

/-- Each shared boundary column can contract once, and every other shared
column can contract at most twice. -/
theorem diagonal_wickPairCount_le (z : PairRecord f d m) (he : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    wickPairCount K≤2*circleRepeats z.2.2 := by
  exact Finset.sum_comm.le.trans ((Finset.sum_le_sum (fun c _ => diagonal_pairs_le_capacity z he hK c)).trans_eq
    (diagonal_total_capacity z he))

/-- In particular two additional shared columns allow only four occupied
cells, independently of the number of shared sample rows. -/
theorem diagonal_paired_cell_count (z : PairRecord f d m) (he : z.source=z.target) :
    (Finset.univ.filter (hasPairAt z)).card≤2*circleRepeats z.2.2 := by
  let K := fun s c => if hasPairAt z (s,c) then 1 else 0
  have hK : ValidCellContractions z K := by
    intro s c
    by_cases hh : hasPairAt z (s,c)
    · have hL : (leftF z s c).val≠0 := fun h => hh.1 (Fin.ext h)
      have hR : (rightF z s c).val≠0 := fun h => hh.2 (Fin.ext h)
      simp only [K,ite_eq_left hh]
      omega
    · simp [K,hh]
  have h := diagonal_wickPairCount_le z he hK
  change (∑s,∑c,K s c)≤_ at h
  rw [←Fintype.sum_prod_type (f:=fun p : Fin m × Fin d => K p.1 p.2)] at h
  simpa [K,←Finset.sum_filter] using h

private theorem equal_summands {ι : Type*} [Fintype ι] {a b : ι → ℕ} (hle : ∀ i,a i≤ b i)
    (he : (∑i,a i)=∑i,b i) (i : ι) : a i=b i := by
  by_contra h
  exact he.not_lt (Finset.sum_lt_sum (fun t _ => hle t) ⟨i,Finset.mem_univ _,(hle i).lt_of_ne h⟩)

/-- At maximum contraction order the two arrays coincide, entry by entry,
with the contractions on every shared column. Only exclusive columns can
then carry the surviving Fourier mode. -/
theorem diagonal_maximum_contractions (z : PairRecord f d m) (he : z.source=z.target)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (hmax : wickPairCount K=2*circleRepeats z.2.2) {c : Fin d} (hc : c∈sharedCols z) (s : Fin m) :
    K s c=(leftF z s c).val ∧ K s c=(rightF z s c).val := by
  have hall : (∑c,∑s,K s c)=∑c,diagonalColumnCapacity z c :=
    Finset.sum_comm.trans (hmax.trans (diagonal_total_capacity z he).symm)
  have hC := equal_summands (diagonal_pairs_le_capacity z he hK) hall c
  obtain ⟨hl,hr⟩ := diagonal_shared_column_degrees z he hc
  exact ⟨equal_summands (fun r => (hK r c).1) (hC.trans hl.symm) s,
    equal_summands (fun r => (hK r c).2) (hC.trans hr.symm) s⟩

open CactusSeparatorProof
open private placed_row_degree from roadmap.critical_nonback_cell_lift

/-- If no column of one row meets another row, connectedness forces the whole tree to have that single row. -/
private theorem isolated_row_exhausts (t : Quantitative.DerivationTree) (r : Fin (Cactus.encode t).toShape.squares)
    (hi : ∀ c s,0<(Cactus.encode t).toShape.index r c → 0<(Cactus.encode t).toShape.index s c → s=r)
    (s : Fin (Cactus.encode t).toShape.squares) : s=r := by
  classical
  by_contra hn
  let color := fun (a : Fin (Cactus.encode t).toShape.squares) (_ : Fin (Cactus.encode t).toShape.circles) => decide (a=r)
  have onRow c : color r c = true := decide_eq_true (rfl : r=r)
  have offRow {a} (h : a≠r) c : color a c = false := decide_eq_false h
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated t r
  obtain ⟨b,hb⟩ := Cactus.encode_square_not_isolated t s
  have colors_ne : color r c ≠ color s b := fun h =>
    Bool.noConfusion ((onRow c).symm.trans (h.trans (offRow hn b)))
  have hmix := encode_exists_mixed t color ⟨r,c,s,b,Nat.pos_of_ne_zero hc,Nat.pos_of_ne_zero hb,colors_ne⟩
  rcases hmix with ⟨a,u,v,_,_,hne⟩|⟨c,a,b,ha,hb,hne⟩
  · exact hne rfl
  · by_cases ea : a=r
    · subst a
      exact hne (by rw [hi c b ha hb])
    · by_cases eb : b=r
      · subst b
        exact ea (hi c a hb ha)
      · exact hne ((offRow ea c).trans (offRow eb c).symm)

private theorem placed_isolated_row (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m)
    (cs : Fin (T t).circles ↪ Fin d) (r : Fin m) (hr : r∈Set.range rs)
    (hi : ∀ c s,(T t).placedIndex (Cactus.encode_index_le_two t) rs cs r c≠0 →
      (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c≠0 → s=r) {s : Fin m} (hs : s≠r) (c : Fin d) :
    (T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c=0 := by
  obtain ⟨u,rfl⟩ := hr
  apply (T t).placedIndex_eq_zero_of_not_mem_squareRange
  rintro ⟨w,rfl⟩
  apply hs
  exact congrArg rs (isolated_row_exhausts t u (fun b w hb hw => rs.injective (hi (cs b) (rs w)
    (by rw [placedIndex_apply]; exact fun h => hb.ne' (congrArg Fin.val h))
    (by rw [placedIndex_apply]; exact fun h => hw.ne' (congrArg Fin.val h)))) w)

/-- With two extra shared columns, no nonbacktracking diagonal contraction
can erase an entire common row. Four pairs would saturate every shared
column. The four incidences of that row would then be disconnected from every
other row on either tree, forcing a full backtrack. -/
theorem diagonal_two_extra_row_order (z : PairRecord f d m) (he : z.source=z.target) (hn : ¬z.2.2.Backtracks)
    (hk : circleRepeats z.2.2=2) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) (r : Fin m) :
    (∑c,K r c)≤3 := by
  classical
  by_contra! hlarge
  let row := fun s : Fin m => ∑c,K s c
  have htotal := diagonal_wickPairCount_le z he hK
  rw [hk] at htotal
  have hrall : row r ≤ wickPairCount K := Finset.single_le_sum (f:=row) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  change 3< row r at hlarge
  have hfour : row r=4 := by omega
  have hmax : wickPairCount K=2*circleRepeats z.2.2 := by rw [hk];omega
  have hzero {s : Fin m} (hs : s≠r) (c : Fin d) : K s c=0 := by
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f:=row) (Finset.subset_univ ({s,r} : Finset (Fin m)))
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hs),Finset.sum_singleton] at hpair
    change row s+row r≤ wickPairCount K at hpair
    have hsc : K s c≤ row s := Finset.single_le_sum (f:=K s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hdegL := placed_row_degree z.1.val z.2.2.leftSquare z.2.2.leftCircle r
  have hdegR := placed_row_degree z.2.1.val z.2.2.rightSquare z.2.2.rightCircle r
  change (∑c,(leftF z r c).val)=_ at hdegL
  change (∑c,(rightF z r c).val)=_ at hdegR
  have hLle : row r≤∑c,(leftF z r c).val := Finset.sum_le_sum (fun c _ => (hK r c).1)
  have hRle : row r≤∑c,(rightF z r c).val := Finset.sum_le_sum (fun c _ => (hK r c).2)
  have hL : r∈Set.range z.2.2.leftSquare := by by_contra h;rw [hdegL,ite_eq_right h] at hLle;omega
  have hR : r∈Set.range z.2.2.rightSquare := by by_contra h;rw [hdegR,ite_eq_right h] at hRle;omega
  rw [ite_eq_left hL] at hdegL
  rw [ite_eq_left hR] at hdegR
  have l (c) : K r c=(leftF z r c).val := equal_summands (fun b => (hK r b).1) (hfour.trans hdegL.symm) c
  have t (c) : K r c=(rightF z r c).val := equal_summands (fun b => (hK r b).2) (hfour.trans hdegR.symm) c
  have shared {c} (hc : K r c≠0) : c∈sharedCols z := (mem_shared z c).mpr ⟨by
    by_contra h
    have hz : leftF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h
    exact hc ((l c).trans (congrArg Fin.val hz)),by
    by_contra h
    have hz : rightF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h
    exact hc ((t c).trans (congrArg Fin.val hz))⟩
  have leftOnly {s} (hs : s≠r) (c) : leftF z s c=0 := by
    apply placed_isolated_row z.1.val _ _ r hL _ hs c
    intro b a hb ha
    by_contra hn'
    have hsh := shared (c:=b) (fun hh => hb (Fin.ext ((l b).symm.trans hh)))
    exact ha (Fin.ext ((diagonal_maximum_contractions z he hK hmax hsh a).1.symm.trans (hzero hn' b)))
  have rightOnly {s} (hs : s≠r) (c) : rightF z s c=0 := by
    apply placed_isolated_row z.2.1.val _ _ r hR _ hs c
    intro b a hb ha
    by_contra hn'
    have hsh := shared (c:=b) (fun hh => hb (Fin.ext ((t b).symm.trans hh)))
    exact ha (Fin.ext ((diagonal_maximum_contractions z he hK hmax hsh a).2.symm.trans (hzero hn' b)))
  obtain ⟨s,c,hrest⟩ := diagonal_nonback_remaining_ne_zero z he hn hK
  apply hrest
  apply Fin.ext
  have hb := occupied_cell_balance z hK s c
  change (remainingOccupiedIndex z K s c).val+2*K s c=(leftF z s c).val+(rightF z s c).val at hb
  by_cases hs : s=r
  · subst s
    rw [←l c,←t c] at hb
    change (remainingOccupiedIndex z K r c).val=0
    omega
  · rw [leftOnly hs c,rightOnly hs c,hzero hs c] at hb
    change (remainingOccupiedIndex z K s c).val+2*0=0+0 at hb
    change (remainingOccupiedIndex z K s c).val=0
    omega

/-- Every row that contributes a contraction remains visible in its Fourier
mode on the two-extra-column diagonal. -/
theorem diagonal_two_extra_marked_visible (z : PairRecord f d m) (he : z.source=z.target)
    (hn : ¬z.2.2.Backtracks) (hk : circleRepeats z.2.2=2) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {r : Fin m} {c : Fin d} (hc : 0< K r c) :
    ∃ b, remainingOccupiedIndex z K r b≠0 := by
  by_contra! hz
  have hl : r∈Set.range z.2.2.leftSquare := by
    by_contra h
    have hh : leftF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _
    have hb := (hK r c).1
    rw [hh] at hb
    exact (Nat.not_succ_le_zero _) (hc.trans_le hb)
  have hr : r∈Set.range z.2.2.rightSquare := by
    by_contra h
    have hh : rightF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _
    have hb := (hK r c).2
    rw [hh] at hb
    exact (Nat.not_succ_le_zero _) (hc.trans_le hb)
  have row := Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin d))) rfl
    (fun b _ => occupied_cell_balance z hK r b)
  simp only [hz,Fin.val_zero,zero_add,←Finset.mul_sum,occupiedLeadingIndex,Finset.sum_add_distrib] at row
  have hl₄ : (∑b,(leftF z r b).val)=4 := (placed_row_degree ..).trans (ite_eq_left hl)
  have hr₄ : (∑b,(rightF z r b).val)=4 := (placed_row_degree ..).trans (ite_eq_left hr)
  rw [hl₄,hr₄] at row
  have h := diagonal_two_extra_row_order z he hn hk hK r
  omega

private theorem mem_root_cells (z : PairRecord f d m) (p : Fin m × Fin d) :
    p∈diagonalRootCells z ↔ p.1=z.2.2.leftSquare (glueRoot z.1.val) ∧
      (p.2=z.source ∨ p.2=z.glue) := by
  rcases p with ⟨s,c⟩
  simp [diagonalRootCells,←and_or_left]

/-- On the diagonal with one extra shared column the signed higher term
is exactly the two boundary contractions. Each contraction contributes
`1/d`; the surviving Hermite coordinates keep their original values. -/
theorem diagonal_one_extra_higher_weight (z : PairRecord f d m) (he : z.source=z.target)
    (hk : circleRepeats z.2.2=1) (v : Fin m → Fin d → ℝ) :
    higherOccupiedWeight z v =
      if z.2.2.leftSquare (glueRoot z.1.val)=z.2.2.rightSquare (glueRoot z.2.1.val) then
        (1/(d:ℝ))^2 * ∏ p∈(diagonalRootCells z)ᶜ,
          (sampleHermite d (occupiedLeadingIndex z p.1 p.2).val).eval (v p.1 p.2)
      else 0 := by
  classical
  let D := diagonalRootCells z
  have hcard : D.card=2 := diagonal_root_cells_card z he
  let C := fun p : Fin m × Fin d =>
    contractedCell d (leftF z p.1 p.2) (rightF z p.1 p.2) (v p.1 p.2)
  have unpaired (p : Fin m × Fin d) (hp : ¬hasPairAt z p) :
      C p=0 ∧ doubleCell d (leftF z p.1 p.2) (rightF z p.1 p.2)=0 := by
    have hor : leftF z p.1 p.2=0 ∨ rightF z p.1 p.2=0 := by
      by_contra! h
      exact hp h
    rcases hor with h|h <;> simp [C,contractedCell,doubleCell,h]
  have pair (p : Fin m × Fin d) (hp : hasPairAt z p) :
      C p=1/d ∧ doubleCell d (leftF z p.1 p.2) (rightF z p.1 p.2)=0 := by
    obtain ⟨hc,hs,ht⟩ := (diagonal_one_extra_hasPairAt z he hk p.1 p.2).mp hp
    obtain ⟨hl,hr⟩ := diagonal_boundary_values z he hc p.1
    rw [ite_eq_left hs] at hl
    rw [ite_eq_left ht] at hr
    simp [C,contractedCell,doubleCell,hl,hr]
  have outside {p : Fin m × Fin d} (hp : p∉D) : C p=0 := by
    apply (unpaired p ?_).1
    intro hh
    obtain ⟨hc,hs,_⟩ := (diagonal_one_extra_hasPairAt z he hk p.1 p.2).mp hh
    exact hp ((mem_root_cells z p).mpr ⟨hs,hc⟩)
  have hdbl (p : Fin m × Fin d) : doubleCell d (leftF z p.1 p.2) (rightF z p.1 p.2)=0 := by
    by_cases h : hasPairAt z p
    · exact (pair p h).2
    · exact (unpaired p h).2
  unfold higherOccupiedWeight
  simp only [hdbl,zero_mul,Finset.sum_const_zero,add_zero]
  change (∑ J∈Finset.univ.filter (fun J : Finset (Fin m × Fin d) => 2≤ J.card),
    (∏ p∈J,C p)*∏ p∈Jᶜ,upperAt z v p)=_
  rw [Finset.sum_eq_single D]
  · by_cases hr : z.2.2.leftSquare (glueRoot z.1.val)=z.2.2.rightSquare (glueRoot z.2.1.val)
    · rw [ite_eq_left hr]
      have hC (p) (hp : p∈D) : C p=1/d := by
        obtain ⟨hs,hc⟩ := (mem_root_cells z p).mp hp
        exact (pair p ((diagonal_one_extra_hasPairAt z he hk _ _).mpr ⟨hc,hs,hs.trans hr⟩)).1
      rw [Finset.prod_congr rfl hC,Finset.prod_const,hcard]
      rfl
    · rw [ite_eq_right hr]
      let p := (z.2.2.leftSquare (glueRoot z.1.val),z.source)
      have hp : p∈D := (mem_root_cells z p).mpr ⟨rfl,Or.inl rfl⟩
      have hz := (unpaired p (fun h => hr ((diagonal_one_extra_hasPairAt z he hk _ _).mp h).2.2)).1
      rw [Finset.prod_eq_zero hp hz,zero_mul]
  · intro J hJ hne
    have hn : ¬ J⊆D := fun h => hne (Finset.eq_of_subset_of_card_le h
      (hcard ▸ (Finset.mem_filter.mp hJ).2))
    obtain ⟨p,hp,hout⟩ := Finset.not_subset.mp hn
    rw [Finset.prod_eq_zero hp (outside hout),zero_mul]
  · simp [hcard]

/-- The Fourier index after contracting the two diagonal boundary cells. -/
noncomputable def diagonalRemainingIndex (z : PairRecord f d m) (s : Fin m) (c : Fin d) : Fin 5 :=
  if (s,c)∈diagonalRootCells z then 0 else occupiedLeadingIndex z s c

private abbrev rootRow (z : PairRecord f d m) := z.2.2.leftSquare (glueRoot z.1.val)

private theorem diagonal_root_visible (z : PairRecord f d m) (he : z.source=z.target) :
    ∃ c, diagonalRemainingIndex z (rootRow z) c≠0 := by
  classical
  by_contra! hz
  let r := rootRow z
  have hrow : (∑c,(leftF z r c).val)=4 := (placed_row_degree _ _ _ _).trans
    (ite_eq_left (Set.mem_range_self _))
  have hout (c : Fin d) (hc : c∉({z.source,z.glue} : Finset (Fin d))) : (leftF z r c).val=0 := by
    have hnp : (r,c)∉diagonalRootCells z := fun h => hc (by simpa using ((mem_root_cells z _).mp h).2)
    have h := congrArg Fin.val (hz c)
    change (diagonalRemainingIndex z r c).val=0 at h
    simp only [diagonalRemainingIndex,ite_eq_right hnp,occupiedLeadingIndex,Fin.val_zero] at h
    omega
  have hn : z.source≠z.glue := he ▸ target_ne_glue z
  have hs := (diagonal_boundary_values z he (Or.inl rfl) r).1
  have hg := (diagonal_boundary_values z he (Or.inr rfl) r).1
  rw [ite_eq_left rfl] at hs hg
  have hh := Finset.sum_subset (s₁:={z.source,z.glue}) (Finset.subset_univ _)
    (fun c _ hc => hout c hc)
  rw [←hh] at hrow
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,hs,hg] at hrow
  exact (by decide : ¬((1 : Fin 3).val+(1 : Fin 3).val=4)) hrow

private theorem remaining_row_mem (z : PairRecord f d m) {s : Fin m}
    (h : ∃ c,diagonalRemainingIndex z s c≠0) : s∈z.2.2.sampleLabels := by
  obtain ⟨c,hc⟩ := h
  by_contra hs
  have hL : s∉Set.range z.2.2.leftSquare := by
    rintro ⟨t,rfl⟩
    exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hR : s∉Set.range z.2.2.rightSquare := by
    rintro ⟨t,rfl⟩
    exact hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hl : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hL _
  have hr : rightF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hR _
  apply hc
  apply Fin.ext
  simp [diagonalRemainingIndex,occupiedLeadingIndex,hl,hr]

/-- Summing orbit weights after erasing the two cells costs at most `2Sd`.
The row stays visible and the glued column has at most `d` possible labels. -/
theorem diagonal_one_extra_orbit_fiber (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀ t∈f.support,t.cost≤ S) (P : PairRecord f d m → Prop) (h : ℕ)
    (hp : ∀ z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=1 ∧
      z.2.2.leftSquare (glueRoot z.1.val)=z.2.2.rightSquare (glueRoot z.2.1.val))
    (i : Fin d) (F : Fin m → Fin d → Fin 5) :
    (∑ z∈Finset.univ.filter (fun z => (P z ∧ z.source=i ∧ z.target=i) ∧ diagonalRemainingIndex z=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤
      (2*(S:ℝ)*d)*((3:ℝ)^(8*h)*32*2^16) := by
  classical
  let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=i) ∧ diagonalRemainingIndex z=F)
  let w := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let B := (3:ℝ)^(8*h)*32*2^16
  let tag := fun z : PairRecord f d m => (rootRow z,z.glue)
  have e {z} (hz : z∈E) := (Finset.mem_filter.mp hz).2
  have ext {z} (hz : z∈E) : z.source=z.target := (e hz).1.2.1.trans (e hz).1.2.2.symm
  by_cases hne : E.Nonempty
  · obtain ⟨z₀,h₀⟩ := hne
    let tags := z₀.2.2.sampleLabels ×ˢ (Finset.univ : Finset (Fin d))
    have maps (z) (hz : z∈E) : tag z∈tags := by
      refine Finset.mem_product.mpr ⟨remaining_row_mem z₀ ?_,Finset.mem_univ _⟩
      rw [(e h₀).2,←(e hz).2]
      exact diagonal_root_visible z (ext hz)
    have slice (u : Fin m × Fin d) :
        (∑z∈E.filter (fun z => tag z=u),w z)≤ B := by
      let D := E.filter (fun z => tag z=u)
      let G := fun s c => if s=u.1 ∧ (c=i ∨ c=u.2) then (2 : Fin 5) else F s c
      have sub : D ⊆ Finset.univ.filter (fun z => (P z ∧ z.source=i ∧ z.target=i) ∧ occupiedLeadingIndex z=G) := by
        intro z hz
        obtain ⟨hzE,htu⟩ := Finset.mem_filter.mp hz
        have hr : rootRow z=u.1 := congrArg Prod.fst htu
        have hg : z.glue=u.2 := congrArg Prod.snd htu
        have hi := (e hzE).1.2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e hzE).1,?_⟩
        funext s c
        have cells : (s,c)∈diagonalRootCells z ↔ s=u.1 ∧ (c=i ∨ c=u.2) := by
          simpa only [←hr,←hg,←hi,rootRow] using mem_root_cells z (s,c)
        by_cases hx : (s,c)∈diagonalRootCells z
        · have hh := (mem_root_cells z _).mp hx
          obtain ⟨hl,hR⟩ := diagonal_boundary_values z (ext hzE) hh.2 s
          rw [ite_eq_left hh.1] at hl
          rw [ite_eq_left (hh.1.trans (hp z (e hzE).1.1).2.2)] at hR
          apply Fin.ext
          rw [show G s c=(2 : Fin 5) from ite_eq_left (cells.mp hx)]
          change (leftF z s c).val+(rightF z s c).val=2
          rw [hl,hR]
          decide
        · have hzF := congrFun (congrFun (e hzE).2 s) c
          simpa [G,not_congr cells |>.mp hx,diagonalRemainingIndex,hx] using hzF
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
        mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)).trans
        (occupied_leading_orbit_fiber f hf P h 1 (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1⟩) i i G)
    have hr : z₀.2.2.sampleLabels.card≤2*S := by
      have hlen : z₀.2.2.sampleLabels.card≤ z₀.1.val.cost+z₀.2.1.val.cost := by
        simpa only [FramedShape.toShape_squares,FramedShape.join,Cactus.encode_squares] using z₀.2.2.sampleLabels_card_le
      have := hS _ z₀.1.property
      have := hS _ z₀.2.1.property
      omega
    have ht : (tags.card:ℝ)≤2*(S:ℝ)*d := by
      simp only [tags,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
      gcongr
      exact_mod_cast hr
    change (∑z∈E,w z)≤(2*(S:ℝ)*d)*B
    rw [←Finset.sum_fiberwise_of_maps_to maps w]
    exact (Finset.sum_le_sum (fun u _ => slice u)).trans
      (by simpa only [Finset.sum_const,nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_right ht (by dsimp [B]; positivity)))
  · change (∑z∈E,w z)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity

open DerivativeFourier
open private naturals weighted_fourier_sum mass_le_weight_sq from roadmap.critical_occupied_leading_energy

private theorem remaining_prod {M : Type*} [CommMonoid M] (z : PairRecord f d m)
    (G : Fin m × Fin d → Fin 5 → M) (hzero : ∀ p,G p 0=1) :
    (∏ s,∏ c,G (s,c) (diagonalRemainingIndex z s c))=
      ∏p∈(diagonalRootCells z)ᶜ,G p (occupiedLeadingIndex z p.1 p.2) := by
  let H := fun p : Fin m × Fin d => G p (diagonalRemainingIndex z p.1 p.2)
  change (∏s,∏c,H (s,c))=_
  rw [←Fintype.prod_prod_type,←Finset.prod_mul_prod_compl (diagonalRootCells z) H]
  have h₁ : (∏ p∈diagonalRootCells z,H p)=1 := Finset.prod_eq_one
    (fun p hp => by simp only [H,diagonalRemainingIndex,Prod.mk.eta,ite_eq_left hp,hzero])
  rw [h₁,one_mul]
  exact Finset.prod_congr rfl (fun p hp => by
    simp only [H,diagonalRemainingIndex,Prod.mk.eta,ite_eq_right (Finset.mem_compl.mp hp)])

private theorem diagonal_higher_basis (z : PairRecord f d m) (he : z.source=z.target)
    (hk : circleRepeats z.2.2=1) (hr : rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val))
    (v : Fin m → Fin d → ℝ) :
    higherOccupiedWeight z v=(1/(d:ℝ))^2*basis (naturals (diagonalRemainingIndex z)) v := by
  rw [diagonal_one_extra_higher_weight z he hk,ite_eq_left hr]
  apply congrArg (_ * ·)
  exact (remaining_prod z (fun p n => (sampleHermite d n.val).eval (v p.1 p.2)) (fun p => by simp)).symm

private theorem diagonal_higher_mass (z : PairRecord f d m) (he : z.source=z.target)
    (hr : rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val)) :
    ((1/(d:ℝ))^2)^2*mass (naturals (diagonalRemainingIndex z)) ≤ ∫v,z.2.2.weight v^2 ∂gaussianSample d m := by
  apply le_trans _ (mass_le_weight_sq z)
  let V := fun p : Fin m × Fin d => weight d (occupiedLeadingIndex z p.1 p.2).val
  have hlocal (p : Fin m × Fin d) (hp : p∈diagonalRootCells z) : V p=2*((d:ℝ)⁻¹)^2 := by
    obtain ⟨hs,hc⟩ := (mem_root_cells z p).mp hp
    obtain ⟨hl,hR⟩ := diagonal_boundary_values z he hc p.1
    rw [ite_eq_left hs] at hl
    rw [ite_eq_left (hs.trans hr)] at hR
    norm_num [V,occupiedLeadingIndex,hl,hR,weight,Nat.factorial]
  have hlow := remaining_prod z (fun _ n => weight d n.val) (fun _ => by norm_num [weight])
  change _*(∏s,∏c,weight d (diagonalRemainingIndex z s c).val)≤∏s,∏c,V (s,c)
  rw [hlow,←Fintype.prod_prod_type (f:=V),←Finset.prod_mul_prod_compl (diagonalRootCells z) V]
  rw [Finset.prod_congr rfl hlocal,Finset.prod_const,diagonal_root_cells_card z he]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => by dsimp [V,weight]; positivity))
  rw [one_div]
  nlinarith only [sq_nonneg ((d:ℝ)⁻¹^2)]

/-- Diagonal contribution of an arbitrary deterministic family of records,
using the signed amplitude and the actual higher-contraction polynomial. -/
noncomputable def diagonalHigherSector (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then a z.1 z.2.1*higherOccupiedWeight z v else 0

private theorem diagonal_one_extra_entry (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀ t∈f.support,t.cost≤ S) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h : ℕ)
    (hp : ∀ z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=1) (i : Fin d) :
    (∫ v,(diagonalHigherSector f a P v i)^2 ∂gaussianSample d m) ≤
      ((2*(S:ℝ)*d)*((3:ℝ)^(8*h)*32*2^16))*
       ∑ z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then
         (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*
           (∫ v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let Q := fun z : PairRecord f d m => P z ∧ rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val)
  letI (z : PairRecord f d m) : Decidable (Q z) := Classical.propDecidable _
  let I := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=i
  let E := Finset.univ.filter (fun z => Q z ∧ z.source=i ∧ z.target=i)
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  let ρ := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let B := (2*(S:ℝ)*d)*((3:ℝ)^(8*h)*32*2^16)
  have hρ (z) : 0<ρ z := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hc F : (∑z∈E.filter (fun z=>diagonalRemainingIndex z=F),ρ z)≤ B := by
    have h := diagonal_one_extra_orbit_fiber f hf hS Q h
      (fun z hz => ⟨(hp z hz.1).1,(hp z hz.1).2,hz.2⟩) i F
    apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=ρ) _ (fun _ _ _ => (hρ _).le)).trans h
    intro z hz
    simpa only [E,Finset.mem_filter,Finset.mem_univ,true_and] using hz
  have hw := weighted_fourier_sum E diagonalRemainingIndex (fun z => A z*(1/d)^2) ρ hρ hc
  have hpoly (v) : diagonalHigherSector f a P v i =
      ∑z∈E,(A z*(1/d)^2)*basis (naturals (diagonalRemainingIndex z)) v := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hi : I z
    · obtain ⟨hz,h₁,h₂⟩ := hi
      rw [ite_eq_left ⟨hz,h₁,h₂⟩]
      by_cases hr : rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val)
      · rw [ite_eq_left ⟨⟨hz,hr⟩,h₁,h₂⟩,diagonal_higher_basis z (h₁.trans h₂.symm) (hp z hz).2 hr]
        exact (mul_assoc ..).symm
      · rw [ite_eq_right (fun h => hr h.1.2),diagonal_one_extra_higher_weight z (h₁.trans h₂.symm) (hp z hz).2,
          ite_eq_right hr,mul_zero]
    · rw [ite_eq_right hi,ite_eq_right (fun h => hi ⟨h.1.1,h.2⟩)]
  simp_rw [hpoly]
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z _
  by_cases hi : P z ∧ z.source=i ∧ z.target=i
  · obtain ⟨hz,h₁,h₂⟩ := hi
    by_cases hr : rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val)
    · simp only [ite_eq_left (show Q z ∧ z.source=i ∧ z.target=i from ⟨⟨hz,hr⟩,h₁,h₂⟩),
        ite_eq_left (show P z ∧ z.source=i ∧ z.target=i from ⟨hz,h₁,h₂⟩)]
      calc _ = ((A z)^2/ρ z)*(((1/(d:ℝ))^2)^2*mass (naturals (diagonalRemainingIndex z))) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_higher_mass z (h₁.trans h₂.symm) hr)
             (div_nonneg (sq_nonneg _) (hρ z).le)
    · have hq : ¬(Q z ∧ z.source=i ∧ z.target=i) := fun hh => hr hh.1.2
      simp only [ite_eq_right hq,ite_eq_left (show P z ∧ z.source=i ∧ z.target=i from ⟨hz,h₁,h₂⟩)]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (hρ z).le) (integral_nonneg (fun _ => sq_nonneg _))
  · have hq : ¬(Q z ∧ z.source=i ∧ z.target=i) := fun hh => hi ⟨hh.1.1,hh.2⟩
    simp only [ite_eq_right hi,ite_eq_right hq,le_refl]

open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem diagonal_one_extra_bin (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀ t∈f.support,t.cost≤ S) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h : ℕ)
    (hp : ∀ z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=1) :
    (∑i,∫v,(diagonalHigherSector f a P v i)^2 ∂gaussianSample d m) ≤
      ((2*(S:ℝ)*d)*((3:ℝ)^(8*h)*32*2^16))*
        (∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
          ∑ L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let B := (2*(S:ℝ)*d)*((3:ℝ)^(8*h)*32*2^16)
  let W := fun z : PairRecord f d m => (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*
    (∫v,z.2.2.weight v^2 ∂gaussianSample d m)
  apply (Finset.sum_le_sum (fun i _ => diagonal_one_extra_entry f hf hS a P h hp i)).trans
  change (∑i,B*∑z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then W z else 0)≤ B*_
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  have hh (z : PairRecord f d m) : (∑i,if P z ∧ z.source=i ∧ z.target=i then W z else 0)≤
      if P z then W z else 0 := by
    by_cases hz : P z
    · rw [ite_eq_left hz,Finset.sum_eq_single_of_mem z.source (Finset.mem_univ _)]
      · split
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos (orbitPrice_pos _) (orbitPrice_pos _)).le)
            (integral_nonneg (fun _ => sq_nonneg _))
      · intro i _ hi
        exact ite_eq_right (fun h => hi h.2.1.symm)
    · simp [hz]
  apply (Finset.sum_le_sum (fun z _ => hh z)).trans_eq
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

/-- The actual higher-contraction diagonal at one extra shared column has
squared norm at most `C S/d · 16⁻ʰ` in the bin with `h+1` repeated rows.
The bound is uniform over signed amplitudes and deterministic masks. -/
theorem calibrated_diagonal_one_extra_bin {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=1) →
      (∑i,∫v,(diagonalHigherSector f a P v i)^2 ∂gaussianSample d (m d))≤
        C*(S:ℝ)/d*(1/16:ℝ)^h := by
  obtain ⟨C,hC,H⟩ := calibrated_occupied_weighted_bin_budget hε hu hs fam
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d hd ⟨hd₁,_,hc,_⟩ S f h a P ha hp
  have hd0 : (d:ℝ)≠0 := (Nat.cast_pos.mpr hd₁).ne'
  have hbound := diagonal_one_extra_bin f (retained_support_proper _ _ _ _ hc)
    (S:=S) (retained_support_cost _ _ _ _) a P (h+1) hp
  apply hbound.trans
  rw [mul_assoc (2*(S:ℝ)*d)]
  have hb := hd h 0 a P ha hp
  simp only [Nat.zero_add,Nat.add_zero] at hb
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*(S:ℝ)*d)).trans_eq
  field_simp <;> ring

private theorem diagonal_one_extra_poly (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀ z,P z → circleRepeats z.2.2=1) (i : Fin d) :
    IsPolyFn (fun v => diagonalHigherSector f a P v i) := by
  apply IsPolyFn.sum
  intro z _
  by_cases h : P z ∧ z.source=i ∧ z.target=i
  · simp only [ite_eq_left h]
    by_cases hr : rootRow z=z.2.2.rightSquare (glueRoot z.2.1.val)
    · simp_rw [diagonal_higher_basis z (h.2.1.trans h.2.2.symm) (hp z h.1) hr]
      exact ((basis_poly _).smul _).smul _
    · simp_rw [diagonal_one_extra_higher_weight z (h.2.1.trans h.2.2.symm) (hp z h.1),ite_eq_right hr,mul_zero]
      exact IsPolyFn.const _
  · simpa only [ite_eq_right h] using (IsPolyFn.const (d:=d) (m:=m) 0)

private theorem geometric_real_sum (T : ℕ) (x : ℕ → ℝ) :
    (∑ j∈Finset.range T,x j)^2≤2*∑ j∈Finset.range T,((1/2:ℝ)^j)⁻¹*(x j)^2 := by
  let W := fun j : ℕ => (1/2:ℝ)^j
  have hW j : 0< W j := by dsimp [W]; positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun j => Real.sqrt (W j)) (fun j => x j/Real.sqrt (W j))
  simp_rw [show ∀j,Real.sqrt (W j)*(x j/Real.sqrt (W j))=x j by intro j; field_simp [(Real.sqrt_pos.mpr (hW j)).ne'],
    div_pow,Real.sq_sqrt (hW _).le,div_eq_inv_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le T)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (inv_nonneg.mpr (hW j).le) (sq_nonneg _))))

private theorem trace_second_of_row_bins {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d N : ℕ} (D : ℝ) (hD : 0≤ D)
    (Y : Ω → Fin d → ℝ) (X : ℕ → Ω → Fin d → ℝ) (hI : ∀j i,Integrable (fun v => (X j v i)^2) μ)
    (hsum : ∀v i,Y v i=∑j∈Finset.range N,X j v i)
    (hbin : ∀j,(∑i,∫v,(X j v i)^2 ∂μ)≤ D*(1/16:ℝ)^j) :
    (∫v,(∑i,Y v i)^2 ∂μ)≤4*(d:ℝ)*D := by
  let T := Finset.range N
  let W := fun j : ℕ => (1/2:ℝ)^j
  have hW j : 0< W j := by dsimp [W]; positivity
  have hpt (v) : (∑i,Y v i)^2 ≤
      (2*(d:ℝ))*(∑j∈T, (W j)⁻¹*∑i,(X j v i)^2) := by
    have hF : (∑i,Y v i)^2 ≤ (d:ℝ)*∑i,(Y v i)^2 :=
      by simpa only [Finset.card_univ,Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => Y v i))
    apply hF.trans
    simp_rw [hsum]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => geometric_real_sum N (fun j => X j v i))) (Nat.cast_nonneg d)).trans_eq
    rw [←Finset.mul_sum,Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    ring
  have integ := (integrable_finsetSum T (fun j _ =>
    (integrable_finsetSum Finset.univ (fun i _ => hI j i)).const_mul ((W j)⁻¹))).const_mul (2*(d:ℝ))
  apply (integral_mono_of_nonneg (ae_of_all μ (fun _ => sq_nonneg _)) integ (ae_of_all μ hpt)).trans
  rw [integral_const_mul,integral_finsetSum T (fun j _ =>
    (integrable_finsetSum Finset.univ (fun i _ => hI j i)).const_mul ((W j)⁻¹))]
  simp_rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hI _ i)]
  have hterm (j) : (W j)⁻¹*(∑i,∫v,(X j v i)^2 ∂μ) ≤ D*W j := by
    have hb := hbin j
    apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hW j).le)).trans
    have hpow : (1/16:ℝ)^j ≤ (W j)^2 := by
      rw [show W j^2=((1/2:ℝ)^2)^j by dsimp [W]; rw [←pow_mul,←pow_mul,Nat.mul_comm]]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc _ ≤ (W j)⁻¹*(D*(W j)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (inv_nonneg.mpr (hW j).le)
         _ = _ := by field_simp [(hW j).ne']
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hterm j)) (by positivity : 0≤2*(d:ℝ))).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
    (by positivity : 0 ≤ D)) (by positivity : 0≤2*(d:ℝ))).trans_eq
  ring

/-- Across the full tree-cost cutoff and every number of overlapping rows,
the squared trace of the one-extra-column higher-contraction field is at
most a constant times the tree cutoff. -/
theorem calibrated_diagonal_one_extra_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ circleRepeats z.2.2=1) →
      (∫v,(∑i,diagonalHigherSector f a P v i)^2 ∂gaussianSample d (m d))≤ C*(S:ℝ) := by
  obtain ⟨C,hC,hbin⟩ := calibrated_diagonal_one_extra_bin hε hu hs fam
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hbin,eventually_ge_atTop 1] with d hd hd₁ S f a P ha hp
  let μ := gaussianSample d (m d)
  let T := Finset.range (m d+1)
  let Q := fun j (z : PairRecord f d (m d)) => P z ∧ rowRepeats z.2.2=j+1
  let X := fun j (v : Fin (m d) → Fin d → ℝ) i => diagonalHigherSector f a (Q j) v i
  have hI j i : Integrable (fun v => (X j v i)^2) μ :=
    ((diagonal_one_extra_poly a (Q j) (fun z hz => (hp z hz.1).2) i).pow 2).integrable
  have hsum v i : diagonalHigherSector f a P v i=∑ j∈T,X j v i := by
    classical
    dsimp only [X,diagonalHigherSector]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : P z ∧ z.source=i ∧ z.target=i
    · have hpos := (hp z hz.1).1
      have hle := rowRepeats_le_samples z
      let j := rowRepeats z.2.2-1
      have hj : j∈T := Finset.mem_range.mpr (by dsimp [j]; omega)
      have he : rowRepeats z.2.2=j+1 := by dsimp [j]; omega
      rw [ite_eq_left hz,Finset.sum_eq_single_of_mem j hj,ite_eq_left ⟨⟨hz.1,he⟩,hz.2⟩]
      intro k _ hk
      exact ite_eq_right (fun h => hk (by have := h.1.2; omega))
    · rw [ite_eq_right hz]
      symm
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_right (fun h => hz ⟨h.1.1,h.2⟩)
  have H := trace_second_of_row_bins μ (C*(S:ℝ)/d) (by positivity) (diagonalHigherSector f a P) X hI hsum
    (fun j => hd j a (Q j) ha (fun z hz => ⟨hz.2,(hp z hz.1).2⟩))
  apply H.trans_eq
  have hd0 : (d:ℝ)≠0 := (Nat.cast_pos.mpr hd₁).ne'
  field_simp <;> ring

end EllipsoidFitting.Roadmap.FirstFluctuation
