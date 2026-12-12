import roadmap.critical_visible_contractions
import graph.polynomial.horizontal.pinned_labels

/-! # Fully erased common rows of a diagonal cactus pair

On an erased row the left and right Hermite degrees agree cell by cell.
Every such marked row contributes four contracted pairs and at most one
double incidence. The physical row and column naming factors leave a
geometric gain per erased row at both calibrated sample sizes. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T single_column from roadmap.critical_nonback_geometry
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private placed_isolated_row from roadmap.critical_occupied_diagonal
open private Marks mkCount mkMode contractionCoeff slot_representation from roadmap.critical_diagonal_two_columns
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem exclusive_double {ι : Type*} [Fintype ι] (a : ι → ℕ) (ht : (∑s,a s)≤2)
    {r s : ι} (hr : a r=2) (hs : a s≠0) : s=r := by
  classical
  by_contra hn
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=a) (Finset.subset_univ ({s,r} : Finset ι)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,hr] at h
  omega

/-- One physical square of a placed cactus has at most one double incidence.
Two double incidences would exhaust the row and both incident columns. The
resulting isolated square could not reach an external degree-one column. -/
theorem placed_double_column_unique (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m)
    (cs : Fin (T t).circles ↪ Fin d) (r : Fin m) {b c : Fin d}
    (hb : ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs r b).val=2)
    (hc : ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs r c).val=2) : b=c := by
  classical
  let I := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let a := fun s j => (I s j).val
  change a r b=2 at hb
  change a r c=2 at hc
  by_contra hbc
  have hr : r∈Set.range rs := by
    by_contra h
    have hz := (T t).placedIndex_eq_zero_of_not_mem_squareRange (Cactus.encode_index_le_two t) rs cs h b
    have he : a r b=0 := congrArg Fin.val hz
    omega
  have hrow : (∑j,a r j)=4 := (placed_row_degree t rs cs r).trans (ite_eq_left hr)
  have col (j) : (∑s,a s j)≤2 := by
    change colDegree I j≤2
    rw [show colDegree I j=_ from single_column t rs cs j]
    split_ifs <;> decide
  have used (j) (hj : a r j≠0) : j=b ∨ j=c := by
    by_contra! H
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=a r) (Finset.subset_univ ({j,b,c} : Finset (Fin d))) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simp [H.1,H.2]),Finset.sum_insert (by simpa using hbc),Finset.sum_singleton,hb,hc,hrow] at sub
    omega
  have iso (j s) (hj : I r j≠0) (hs : I s j≠0) : s=r := by
    have h := used j (fun h => hj (Fin.ext h))
    exact exclusive_double (a · j) (col j) (h.elim (fun e => by simpa only [e] using hb) (fun e => by simpa only [e] using hc)) (fun h => hs (Fin.ext h))
  let u := cs (T t).left
  have ext : (∑s,a s u)=1 := by
    change colDegree I u=1
    rw [show colDegree I u=_ from single_column t rs cs u,ite_eq_left (Set.mem_range_self _),ite_eq_left (Or.inl rfl)]
  have hroot : a r u≤1 := (Finset.single_le_sum (f:=fun s=>a s u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans_eq ext
  have zero (s) : a s u=0 := by
    by_cases hs : s=r
    · subst s
      by_contra hr'
      obtain h|h := used u hr'
      · rw [h,hb] at hroot;omega
      · rw [h,hc] at hroot;omega
    · exact congrArg Fin.val (placed_isolated_row t rs cs r hr iso hs u)
  simp only [zero,Finset.sum_const_zero] at ext
  omega

/-- A fully erased marked row has exact coefficient at most 2/d^4.
The multiplier 2 occurs only if the row contains a repeated incidence. -/
theorem erased_row_coefficient_le (z : PairRecord f d m) (k : Marks m d) {r : Fin m}
    (hd : 0< d) (hK : ValidCellContractions z (mkCount k)) (hr : ∃c,0< mkCount k r c)
    (he : ∀c,remainingOccupiedIndex z (mkCount k) r c=0) :
    (∏c,contractionCoeff d (leftF z r c) (rightF z r c) (k (r,c)))≤2*(1/(d:ℝ))^4 := by
  classical
  let D := Finset.univ.filter (fun c => (k (r,c)).val=2)
  have hcard : D.card≤1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    have eqb := (erased_row_incidence_eq z hK he b).1
    have eqc := (erased_row_incidence_eq z hK he c).1
    exact placed_double_column_unique z.1.val z.2.2.leftSquare z.2.2.leftCircle r
      (eqb.symm.trans (Finset.mem_filter.mp hb).2) (eqc.symm.trans (Finset.mem_filter.mp hc).2)
  have local_eq (c) : contractionCoeff d (leftF z r c) (rightF z r c) (k (r,c)) =
      (if c∈D then 2 else 1)*(1/(d:ℝ))^(mkCount k r c) := by
    have hh := erased_row_incidence_eq z hK he c
    have L : leftF z r c=k (r,c) := Fin.ext hh.1.symm
    have R : rightF z r c=k (r,c) := Fin.ext hh.2.symm
    rw [L,R]
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,mkCount]
    generalize k (r,c)=y
    fin_cases y <;> norm_num [contractionCoeff]
  simp_rw [local_eq]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,erased_marked_row_order z hK hr he,Finset.prod_ite_mem_eq,Finset.prod_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hcard).trans_eq (pow_one _)

/-- Unpinned hidden columns whose contracted pairs all come from a prescribed
set of erased rows. Columns also receiving a pair from outside the set are
charged to the remaining diagram. -/
noncomputable def erasedInteriorColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) (R : Finset (Fin m)) :=
  (hiddenUnpinnedColumns z K).filter (fun c => ∀s,s∉R → K s c=0)

theorem erasedInteriorColumns_card_le (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (R : Finset (Fin m)) (hr : ∀s∈R,∃c,0< K s c) (he : ∀s∈R,∀c,remainingOccupiedIndex z K s c=0) :
    (erasedInteriorColumns z K R).card≤2*R.card := by
  classical
  let T := fun s c => if s∈R then K s c else 0
  have hT : ValidCellContractions z T := by intro s c;by_cases hs : s∈R <;> simp [T,hs,hK s c]
  have hsub : erasedInteriorColumns z K R ⊆ hiddenUnpinnedColumns z T := by
    intro c hc
    obtain ⟨hc,hC⟩ := Finset.mem_filter.mp hc
    obtain ⟨hl,h₁,h₂,hf⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hl,h₁,h₂,fun s => ?_⟩
    have hsc : T s c=K s c := by by_cases hs : s∈R <;> simp [T,hs,hC s]
    simpa only [remainingOccupiedIndex,hsc] using hf s
  have total : wickPairCount T=4*R.card := by
    have row s : (∑c,T s c)=if s∈R then 4 else 0 := by
      by_cases hs : s∈R
      · simpa only [T,hs,ite_true] using erased_marked_row_order z hK (hr s hs) (he s hs)
      · simp [T,hs]
    simp only [wickPairCount,row,Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have hh := occupied_hidden_unpinned_column_count_le_pairs_add_one z hT
  rw [total] at hh
  have := Finset.card_le_card hsub
  omega


/-- Incidences from the erased rows at columns which cannot be freely named
inside them, including any incidence at the prescribed exterior coordinate. -/
noncomputable def erasedBoundaryPairs (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) (R : Finset (Fin m)) :=
  ∑ c∈(erasedInteriorColumns z K R)ᶜ,∑ s∈R,K s c

/-- Exact boundary correction in the physical label count. The glue is the
only unpinned column which can disappear after a single contracted pair. -/
theorem erased_boundary_identity (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (R : Finset (Fin m)) (hr : ∀s∈R,∃c,0< K s c) (he : ∀s∈R,∀c,remainingOccupiedIndex z K s c=0) :
    let U := erasedInteriorColumns z K R
    2*U.card+erasedBoundaryPairs z K R=4*R.card+(if z.glue∈U then 1 else 0) := by
  classical
  intro U
  let col := fun c => ∑s∈R,K s c
  have full : (∑c,col c)=4*R.card := by
    dsimp only [col]
    rw [Finset.sum_comm]
    calc _ = ∑s∈R,4 := Finset.sum_congr rfl fun s hs => erased_marked_row_order z hK (hr s hs) (he s hs)
         _ = _ := by simp [mul_comm]
  have inner c (hc : c∈U) : col c=(if c=z.glue then 1 else 2) := by
    obtain ⟨hcol,hu⟩ := Finset.mem_filter.mp hc
    have hx : col c=∑s,K s c := Finset.sum_subset (Finset.subset_univ _) (fun s _ hs => hu s hs)
    exact hx.trans (occupied_hidden_column_pair_count z hK hcol)
  have charge (c) (hc : c∈U) : col c+(if c=z.glue then 1 else 0)=2 := by rw [inner c hc];split_ifs <;> decide
  have sum := Finset.sum_congr (s₁:=U) rfl charge
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  have bal := Finset.sum_add_sum_compl U col
  rw [full] at bal
  change 2*U.card+(∑c∈Uᶜ,col c)=4*R.card+(if z.glue∈U then 1 else 0)
  omega

/-- Fixed-pattern, unsquared cost of summing the hidden sample and coordinate
labels at fully erased rows. The separate count of the possible common
subgraphs is the remaining combinatorial cost. -/
theorem erased_label_factor_le (z : PairRecord f d m) (k : Fin m × Fin d → Fin 3) (hd : 0< d)
    (hK : ValidCellContractions z (mkCount k)) (R : Finset (Fin m))
    (hr : ∀s∈R,∃c,0< mkCount k s c) (he : ∀s∈R,∀c,mkMode z k s c=0) :
    (d:ℝ)^(erasedBoundaryPairs z (mkCount k) R/2)*((m:ℝ)^R.card*(d:ℝ)^(erasedInteriorColumns z (mkCount k) R).card)*
      (∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c))) ≤
        (2*(m:ℝ)/(d:ℝ)^2)^R.card := by
  classical
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast hd
  have hp := Finset.prod_le_prod₀ (s:=R) (fun s _ => Finset.prod_nonneg (fun c _ => by
    dsimp only [contractionCoeff];split_ifs <;> positivity)) (fun s hs => erased_row_coefficient_le z k hd hK (hr s hs) (he s hs))
  rw [Finset.prod_const] at hp
  have hbalance := erased_boundary_identity z hK R hr he
  have hname : erasedBoundaryPairs z (mkCount k) R/2+(erasedInteriorColumns z (mkCount k) R).card=2*R.card := by
    dsimp only at hbalance
    split_ifs at hbalance <;> omega
  have hpow : (d:ℝ)^(erasedBoundaryPairs z (mkCount k) R/2)*((m:ℝ)^R.card*(d:ℝ)^(erasedInteriorColumns z (mkCount k) R).card)=(m:ℝ)^R.card*(d:ℝ)^(2*R.card) := by
    rw [mul_left_comm,←pow_add,hname]
  have h' : 0≤∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c)) :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by dsimp only [contractionCoeff];split_ifs <;> positivity))
  calc
    _ ≤ (m:ℝ)^R.card*(d:ℝ)^(2*R.card)*(2*(1/(d:ℝ))^4)^R.card :=
      mul_le_mul hpow.le hp h' (by positivity)
    _ = _ := by
      rw [pow_mul,←mul_pow,←mul_pow]
      congr 1
      have h₀ : (d:ℝ)≠0 := (Nat.cast_pos.mpr hd).ne'
      field_simp [h₀]

/-- After summing the physical names erased in a fixed pattern, the calibrated
weight decreases by at least a factor 3/4 per fully erased row. -/
theorem calibrated_erased_label_factor {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop,∀ {f : DerivationTree →₀ ℝ} (z : PairRecord f d (m d)) (k : Fin (m d) × Fin d → Fin 3)
      (hK : ValidCellContractions z (mkCount k)) (R : Finset (Fin (m d))),
      (∀s∈R,∃c,0< mkCount k s c) → (∀s∈R,∀c,mkMode z k s c=0) →
      (d:ℝ)^(erasedBoundaryPairs z (mkCount k) R/2)*((m d:ℝ)^R.card*(d:ℝ)^(erasedInteriorColumns z (mkCount k) R).card)*
        (∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c))) ≤ (3/4:ℝ)^R.card := by
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [hadm.aspect_range,eventually_ge_atTop 1] with d ha hd f z k hK R hr he
  exact (erased_label_factor_le z k hd hK R hr he).trans (pow_le_pow_left₀ (by dsimp [aspect];positivity : 0≤ aspect d (m d)) ha.2 _)

/-- The unplaced columns joining a row in S to a row outside S. -/
noncomputable def rowCutColumns (t : DerivationTree) (S : Finset (Fin (T t).squares)) :=
  Finset.univ.filter (fun c : Fin (T t).circles => ∃r∈S,∃s∉S,0<(T t).index r c ∧ 0<(T t).index s c)

private theorem cactusColSum_le_two (t : DerivationTree) (c : Fin (T t).circles) : (∑s,(T t).index s c)≤2 := by
  let rs := Function.Embedding.refl (Fin (T t).squares)
  let cs := Function.Embedding.refl (Fin (T t).circles)
  have eq (s) : (((T t).placedIndex (Cactus.encode_index_le_two t) rs cs) (rs s) (cs c)).val=(T t).index s c := by
    rw [(T t).placedIndex_apply]
  have H := single_column t rs cs (cs c)
  have sub : (∑s,((T t).placedIndex (Cactus.encode_index_le_two t) rs cs (rs s) (cs c)).val)≤2 := by
    change colDegree ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs) (cs c)≤2
    rw [H];split_ifs <;> decide
  simpa only [eq] using sub

private theorem cut_iff_xor (t : DerivationTree) (S : Finset (Fin (T t).squares)) (c : Fin (T t).circles)
    {r s : Fin (T t).squares} (hne : r≠s) (hr : 0<(T t).index r c) (hs : 0<(T t).index s c) :
    c∈rowCutColumns t S ↔ (r∈S ∧ s∉S) ∨ (s∈S ∧ r∉S) := by
  have onlyRow (w : Fin (T t).squares) (hw : 0<(T t).index w c) : w=r ∨ w=s := by
    by_contra! H
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a => (T t).index a c)
      (Finset.subset_univ ({w,r,s} : Finset (Fin (T t).squares))) (fun _ _ _ => Nat.zero_le _)
    have wnot : w∉({r,s} : Finset _) := fun hw => (Finset.mem_insert.mp hw).elim H.1 (fun hs => H.2 (Finset.mem_singleton.mp hs))
    have rnot : r∉({s} : Finset _) := fun hs => hne (Finset.mem_singleton.mp hs)
    rw [Finset.sum_insert wnot,Finset.sum_insert rnot,Finset.sum_singleton] at h
    have sum := cactusColSum_le_two t c
    omega
  constructor
  · intro hc
    obtain ⟨u,hu,v,hv,hu',hv'⟩ := (Finset.mem_filter.mp hc).2
    rcases onlyRow u hu' with rfl|rfl <;> rcases onlyRow v hv' with rfl|rfl <;> tauto
  · rintro (⟨h,H⟩|⟨h,H⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,h,s,H,hr,hs⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,h,r,H,hs,hr⟩

/-- The cut set and the membership of a single root determine a row subset
of a connected cactus. Boundary columns therefore count the choices of the
erased rows inside each fixed tree. -/
theorem rowSet_eq_of_cut (t : DerivationTree) {S U : Finset (Fin (T t).squares)} (r₀ : Fin (T t).squares)
    (hroot : r₀∈S ↔ r₀∈U) (hcut : rowCutColumns t S=rowCutColumns t U) : S=U := by
  classical
  ext r
  by_contra hdiff
  let col := fun (s : Fin (T t).squares) (_ : Fin (T t).circles) => decide (s∈S ↔ s∈U)
  obtain ⟨b,hb⟩ := Cactus.encode_square_not_isolated t r₀
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated t r
  have mix := CactusSeparatorProof.encode_exists_mixed t col ⟨r₀,b,r,c,Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc,fun eq => hdiff ((decide_eq_decide.mp eq).mp hroot)⟩
  rcases mix with ⟨_,_,_,_,_,hn⟩|⟨j,p,q,hp,hq,hn⟩
  · exact hn rfl
  · have hpq : p≠q := fun hh => hn (hh ▸ rfl)
    have equiv := (cut_iff_xor t S j hpq hp hq).symm.trans ((Finset.ext_iff.mp hcut j).trans (cut_iff_xor t U j hpq hp hq))
    apply hn
    by_cases ps : p∈S <;> by_cases pu : p∈U <;> by_cases qs : q∈S <;> by_cases qu : q∈U <;>
      simp_all [col]

/-- For fixed t, at most twice (2 cost(t)+2)^b erased subsets have at most b
cut columns. The count depends exponentially on the boundary and is uniform
in the number of rows strictly inside the erased subgraph. -/
theorem card_rowSets_of_cut_le (t : DerivationTree) (b : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin (T t).squares) => (rowCutColumns t S).card≤ b)).card≤
      2*(2*t.cost+2)^b := by
  classical
  let E := Finset.univ.filter (fun S : Finset (Fin (T t).squares) => (rowCutColumns t S).card≤ b)
  obtain ⟨r₀,_⟩ := Cactus.encode_circle_not_isolated t (T t).left
  have code (S : E) : ∃ w : Fin b → Option (Fin (T t).circles),∀c,
      (if c∈rowCutColumns t S.val then 1 else 0 : ℕ)=(Finset.univ.filter (fun j => w j=some c)).card := by
    let cuts := rowCutColumns t S.val
    let v := fun c => if c∈cuts then (1:ℕ) else 0
    have hv : (∑c,v c)≤ b := by
      have hf : Finset.univ.filter (fun c => c∈cuts)=cuts := by ext c;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      calc (∑c,v c) = ∑ c∈Finset.univ.filter (fun c => c∈cuts),(1:ℕ) := (Finset.sum_filter ..).symm
           _ = cuts.card := by rw [hf];simp only [Finset.sum_const,smul_eq_mul,mul_one]
           _ ≤ b := (Finset.mem_filter.mp S.property).2
    obtain ⟨w,hw⟩ := slot_representation v hv
    refine ⟨w,fun c => (hw c).trans ?_⟩
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  let tag (S : E) := (decide (r₀∈S.val),Classical.choose (code S))
  have inj : Function.Injective tag := by
    intro S U h
    apply Subtype.ext
    apply rowSet_eq_of_cut t r₀
    · have hx : decide (r₀∈S.val)=decide (r₀∈U.val) := congrArg Prod.fst h
      by_cases hs : r₀∈S.val <;> by_cases hu : r₀∈U.val <;> simp_all
    · ext c
      have hs := Classical.choose_spec (code S) c
      have hu := Classical.choose_spec (code U) c
      have heq : Classical.choose (code S)=Classical.choose (code U) := congrArg Prod.snd h
      rw [heq] at hs
      have same := hs.trans hu.symm
      by_cases a : c∈rowCutColumns t S.val <;> by_cases a' : c∈rowCutColumns t U.val <;> simp_all <;> omega
  have card := Fintype.card_le_of_injective tag inj
  simpa only [tag,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,T,Cactus.encode_circles,show ∀n : ℕ,2*n+1+1=2*n+2 by omega] using card

noncomputable def pulledBackRows {n : ℕ} (rs : Fin n ↪ Fin m) (R : Finset (Fin m)) :=
  Finset.univ.filter (fun j => rs j∈R)

private theorem cut_card_le_boundary {t : DerivationTree} (rs : Fin (T t).squares ↪ Fin m)
    (cs : Fin (T t).circles ↪ Fin d) (K : Fin m → Fin d → ℕ) (R : Finset (Fin m)) (U : Finset (Fin d))
    (equal : ∀s∈R,∀c,K s c=((T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c).val)
    (outside : ∀c∈U,∀s∉R,(T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c=0) :
    (rowCutColumns t (pulledBackRows rs R)).card≤∑c∈Uᶜ,∑s∈R,K s c := by
  let C := rowCutColumns t (pulledBackRows rs R)
  let names := C.image cs
  have point {j} (hj : j∈C) : cs j∉U ∧ 0<∑s∈R,K s (cs j) := by
    obtain ⟨r,hr,s,hs,hr',hs'⟩ := (Finset.mem_filter.mp hj).2
    have hrR := (Finset.mem_filter.mp hr).2
    have hsR : rs s∉R := fun hh => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have eq (w) : (((T t).placedIndex (Cactus.encode_index_le_two t) rs cs) (rs w) (cs j)).val=(T t).index w j := by
      rw [(T t).placedIndex_apply]
    refine ⟨fun h => ?_,?_⟩
    · have he := eq s
      rw [outside _ h _ hsR] at he
      exact (Nat.ne_of_gt hs') he.symm
    · have pos : 0< K (rs r) (cs j) := by rw [equal _ hrR _,eq r];exact hr'
      exact pos.trans_le (Finset.single_le_sum (f:=fun a => K a (cs j)) (fun _ _ => Nat.zero_le _) hrR)
  have sub : names⊆Uᶜ := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_compl.mpr (point hj).1
  calc
    _ = names.card := (Finset.card_image_of_injective _ cs.injective).symm
    _ = ∑c∈names,1 := by simp
    _ ≤ ∑c∈names,∑s∈R,K s c := Finset.sum_le_sum (fun c hc => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      exact (point hj).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- Each crossing column of either unplaced constituent is charged to an
actual contracted incidence on the boundary of the erased physical label set. -/
theorem erased_cut_columns_le (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (R : Finset (Fin m)) (he : ∀s∈R,∀c,remainingOccupiedIndex z K s c=0) :
    (rowCutColumns z.1.val (pulledBackRows z.2.2.leftSquare R)).card≤ erasedBoundaryPairs z K R ∧
    (rowCutColumns z.2.1.val (pulledBackRows z.2.2.rightSquare R)).card≤ erasedBoundaryPairs z K R := by
  have zero (c) (hc : c∈erasedInteriorColumns z K R) (s) (hs : s∉R) : leftF z s c=0 ∧ rightF z s c=0 := by
    obtain ⟨hidden,hall⟩ := Finset.mem_filter.mp hc
    have hz := ((Finset.mem_filter.mp hidden).2.2.2 s)
    have h := occupied_cell_balance z hK s c
    change (remainingOccupiedIndex z K s c).val+2*K s c=(leftF z s c).val+(rightF z s c).val at h
    rw [hz,hall s hs] at h
    exact ⟨Fin.ext (by change _=0;omega),Fin.ext (by change _=0;omega)⟩
  exact ⟨cut_card_le_boundary z.2.2.leftSquare z.2.2.leftCircle K R _ (fun _ hs c => (erased_row_incidence_eq z hK (he _ hs) c).1)
      (fun c hc s hs => (zero c hc s hs).1),
    cut_card_le_boundary z.2.2.rightSquare z.2.2.rightCircle K R _ (fun _ hs c => (erased_row_incidence_eq z hK (he _ hs) c).2)
      (fun c hc s hs => (zero c hc s hs).2)⟩

/-- In the encoded two-root cactus, every nonempty proper row subset is
incident to at least two crossing columns. -/
theorem two_le_rowCutColumns (t : DerivationTree) (S : Finset (Fin (T t).squares))
    (hn : S.Nonempty) (hp : ∃r,r∉S) : 2≤(rowCutColumns t S).card := by
  classical
  let col := fun (r : Fin (T t).squares) (_ : Fin (T t).circles) => decide (r∈S)
  obtain ⟨r,hr⟩ := hn
  obtain ⟨s,hs⟩ := hp
  obtain ⟨u,hu⟩ := Cactus.encode_square_not_isolated t r
  obtain ⟨v,hv⟩ := Cactus.encode_square_not_isolated t s
  have H := CactusSeparatorProof.cactus_two_color_separator t col
    ⟨r,u,s,v,Nat.pos_of_ne_zero hu,Nat.pos_of_ne_zero hv,fun eq => hs ((decide_eq_decide.mp eq).mp hr)⟩
  have hsquares : (Finset.univ.filter (CactusSeparatorProof.SquareMixed (T t) col))=∅ := by
    apply Finset.filter_false_of_mem
    intro i _ ⟨a,b,_,_,hd⟩
    exact hd rfl
  have hcircles : (Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) col))⊆rowCutColumns t S := by
    intro c hc
    obtain ⟨i,j,hi,hj,hd⟩ := (Finset.mem_filter.mp hc).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases h : i∈S
    · exact ⟨i,h,j,(fun h' => hd (decide_eq_decide.mpr ⟨fun _ => h',fun _ => h⟩)),hi,hj⟩
    · have h' : j∈S := by by_contra hh;exact hd (decide_eq_decide.mpr ⟨fun x => (h x).elim,fun x => (hh x).elim⟩)
      exact ⟨j,h',i,h,hj,hi⟩
  rw [hsquares] at H
  exact (show 2≤(Finset.univ.filter (CactusSeparatorProof.CircleMixed (T t) col)).card by simpa only [Finset.card_empty,Nat.mul_zero,Nat.zero_add] using H).trans (Finset.card_le_card hcircles)

/-- Every nonempty set of fully erased marked rows in a diagonal
nonbacktracking pair has at least two charged boundary incidences. -/
theorem two_le_erasedBoundaryPairs (z : PairRecord f d m) (hz : z.source=z.target) (hnb : ¬z.2.2.Backtracks)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) (R : Finset (Fin m)) (hn : R.Nonempty)
    (hr : ∀s∈R,∃c,0< K s c) (he : ∀s∈R,∀c,remainingOccupiedIndex z K s c=0) :
    2≤ erasedBoundaryPairs z K R := by
  classical
  obtain ⟨s,hs⟩ := hn
  obtain ⟨c,hc⟩ := hr s hs
  have ranges (t : DerivationTree) (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
      (hp : 0<((T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c).val) : (pulledBackRows rs R).Nonempty := by
    have mem : s∈Set.range rs := by
      by_contra h
      rw [(T t).placedIndex_eq_zero_of_not_mem_squareRange _ rs cs h c] at hp
      exact (Nat.lt_irrefl 0) hp
    obtain ⟨a,ha⟩ := mem
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha ▸ hs⟩⟩
  have lb := erased_cut_columns_le z hK R he
  have lne := ranges _ z.2.2.leftSquare z.2.2.leftCircle (hc.trans_le (hK s c).1)
  have rne := ranges _ z.2.2.rightSquare z.2.2.rightCircle (hc.trans_le (hK s c).2)
  by_cases hleft : ∃r,r∉pulledBackRows z.2.2.leftSquare R
  · exact (two_le_rowCutColumns _ _ lne hleft).trans lb.1
  by_cases hright : ∃r,r∉pulledBackRows z.2.2.rightSquare R
  · exact (two_le_rowCutColumns _ _ rne hright).trans lb.2
  obtain ⟨j,q,hrem⟩ := diagonal_nonback_remaining_ne_zero z hz hnb hK
  exfalso
  apply hrem
  by_cases hj : j∈R
  · exact he j hj q
  have outside {n : ℕ} (rs : Fin n ↪ Fin m) (hall : ¬∃s,s∉pulledBackRows rs R) : j∉Set.range rs := by
    rintro ⟨s,rfl⟩
    exact hall ⟨s,fun h => hj (Finset.mem_filter.mp h).2⟩
  have hl : leftF z j q=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ (outside _ hleft) _
  have hr' : rightF z j q=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ (outside _ hright) _
  apply Fin.ext
  simp [remainingOccupiedIndex,occupiedLeadingIndex,hl,hr']

/-- An internal coordinate where exactly one contracted incidence lies in
the erased row set. Such a coordinate crosses the cut in each constituent. -/
noncomputable def erasedCrossingColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) (R : Finset (Fin m)) :=
  Finset.univ.filter (fun c => c≠z.source ∧ c≠z.glue ∧ (∑s∈R,K s c)=1)

private theorem placed_cut_membership {t : DerivationTree} (rs : Fin (T t).squares ↪ Fin m) (cs : Fin (T t).circles ↪ Fin d)
    (R : Finset (Fin m)) (c : Fin d) :
    c∈(rowCutColumns t (pulledBackRows rs R)).image cs ↔
      c≠cs (T t).left ∧ c≠cs (T t).right ∧
        (∑s∈R,((T t).placedIndex (Cactus.encode_index_le_two t) rs cs s c).val)=1 := by
  classical
  let F := (T t).placedIndex (Cactus.encode_index_le_two t) rs cs
  let g := fun s => (F s c).val
  have deg := single_column t rs cs c
  change (∑s,g s)=_ at deg
  have bal := Finset.sum_add_sum_compl R g
  have low {s : Fin m} (hs : s∈R) (hp : 0< g s) : 0<∑s∈R,g s :=
    hp.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)
  have high {s : Fin m} (hs : s∉R) (hp : 0< g s) : 0<∑s∈Rᶜ,g s :=
    hp.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr hs))
  constructor
  · intro h
    obtain ⟨q,hq,hname⟩ := Finset.mem_image.mp h
    obtain ⟨r,hr,s,hs,hr',hs'⟩ := (Finset.mem_filter.mp hq).2
    have eq' (s) : g (rs s)=(T t).index s q := by
      change ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs _ c).val=_
      rw [←hname]
      exact congrArg Fin.val ((T t).placedIndex_apply (Cactus.encode_index_le_two t) rs cs _ q)
    have hl := low (Finset.mem_filter.mp hr).2 ((eq' r).symm ▸ hr')
    have hh := high (fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) ((eq' s).symm ▸ hs')
    have total : 2≤∑s,g s := by omega
    have endpoints : c≠cs (T t).left ∧ c≠cs (T t).right := by split_ifs at deg <;> aesop
    refine ⟨endpoints.1,endpoints.2,?_⟩
    change (∑s∈R,g s)=1
    split_ifs at deg <;> omega
  · rintro ⟨hleft,hright,one⟩
    change (∑s∈R,g s)=1 at one
    have used : c∈Set.range cs := by by_contra h;rw [ite_eq_right h] at deg;omega
    rw [ite_eq_left used,ite_eq_right (not_or.mpr ⟨hleft,hright⟩)] at deg
    have two : (∑s∈Rᶜ,g s)=1 := by omega
    obtain ⟨r,hr,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑s∈R,g s)≠0)
    obtain ⟨s,hs,hg'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑s∈Rᶜ,g s)≠0)
    have rows {v} (hv : g v≠0) : v∈Set.range rs := by
      by_contra h
      exact hv (congrArg Fin.val ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ rs cs h c))
    obtain ⟨q,hname⟩ := used
    obtain ⟨r₀,req⟩ := rows hg
    obtain ⟨s₀,seq⟩ := rows hg'
    have eq' (v) : g (rs v)=(T t).index v q := by
      change ((T t).placedIndex (Cactus.encode_index_le_two t) rs cs _ c).val=_
      rw [←hname]
      exact congrArg Fin.val ((T t).placedIndex_apply (Cactus.encode_index_le_two t) rs cs _ q)
    have rpos := Nat.pos_of_ne_zero hg
    have spos := Nat.pos_of_ne_zero hg'
    rw [←req,eq'] at rpos
    rw [←seq,eq'] at spos
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r₀,?_,s₀,?_,rpos,spos⟩,hname⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,req ▸ hr⟩
    · intro hh
      exact (Finset.mem_compl.mp hs) (seq ▸ (Finset.mem_filter.mp hh).2)

/-- Both cut sets are the same physical internal coordinates. The common
column labels connect an erased row to a surviving row in each tree. -/
theorem physical_cut_columns_eq (z : PairRecord f d m) (hz : z.source=z.target) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (R : Finset (Fin m)) (he : ∀s∈R,∀c,remainingOccupiedIndex z K s c=0) :
    (rowCutColumns z.1.val (pulledBackRows z.2.2.leftSquare R)).image z.2.2.leftCircle=erasedCrossingColumns z K R ∧
    (rowCutColumns z.2.1.val (pulledBackRows z.2.2.rightSquare R)).image z.2.2.rightCircle=erasedCrossingColumns z K R := by
  constructor
  · ext c
    rw [placed_cut_membership]
    have hl : (∑s∈R,K s c)=∑s∈R,(leftF z s c).val := Finset.sum_congr rfl (fun s hs => (erased_row_incidence_eq z hK (he s hs) c).1)
    simp only [erasedCrossingColumns,Finset.mem_filter,Finset.mem_univ,true_and,hl,PairRecord.source,PairRecord.glue,leftF]
  · ext c
    rw [placed_cut_membership]
    have hr : (∑s∈R,K s c)=∑s∈R,(rightF z s c).val := Finset.sum_congr rfl (fun s hs => (erased_row_incidence_eq z hK (he s hs) c).2)
    simp only [erasedCrossingColumns,Finset.mem_filter,Finset.mem_univ,true_and,hr,hz,PairRecord.target,PairRecord.glue,z.2.2.glue,rightF]
    tauto

open private geometric_surplus from roadmap.critical_visible_contractions

/-- Total fixed-pattern multiplicity for the free erased names and their
Wick coefficients. Each name chooses one physical row or column. -/
noncomputable def erasedLabelWeight (z : PairRecord f d m) (k : Fin m × Fin d → Fin 3) (R : Finset (Fin m)) : ℝ :=
  ((m:ℝ)^R.card*(d:ℝ)^(erasedInteriorColumns z (mkCount k) R).card)*
    ∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c))

/-- Number of positions for an erased row set inside a fixed unplaced tree
when at most b columns meet both sides of the cut. -/
noncomputable def rowCutChoices (t : DerivationTree) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin (T t).squares) => (rowCutColumns t S).card≤ b)).card

/-- The calibrated hidden-label gain pays for the possible placements of the
erased subset inside both fixed trees. The estimate is uniform over their
cost and over the numbers of boundary incidences and erased rows. -/
theorem calibrated_erased_position_factor {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (z : PairRecord f d (m d)) (k : Fin (m d) × Fin d → Fin 3) (R : Finset (Fin (m d))),
      z.source=z.target → ¬z.2.2.Backtracks → ValidCellContractions z (mkCount k) → R.Nonempty →
      (∀s∈R,∃c,0< mkCount k s c) → (∀s∈R,∀c,mkMode z k s c=0) →
      let n := erasedBoundaryPairs z (mkCount k) R
      (rowCutChoices z.1.val n:ℝ)*(rowCutChoices z.2.1.val n:ℝ)*erasedLabelWeight z k R ≤
        C*(1/16:ℝ)^n*(3/4:ℝ)^R.card := by
  obtain ⟨A,hA,H⟩ := witness_pair_prices hε hu fam
  let B := 4*A
  have hB : 1≤ B := by dsimp [B];linarith
  have hB₀ : 0≤ B := by linarith
  let J := (16*B)^100
  refine ⟨4*J,by dsimp [J];positivity,?_⟩
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16*B)
  filter_upwards [calibrated_erased_label_factor hε hu fam,H,ht,eventually_ge_atTop 1] with d hlabel hc hx hd f z k R hz hnb hK hn hr he n
  let S := (witness hε hu).size d
  let D := (d:ℝ)
  let x := D^(1/12:ℝ)
  have hd0 : 0< D := by change (0:ℝ)< d;exact_mod_cast hd
  have x0 : 0< x := Real.rpow_pos_of_pos hd0 _
  have xd : x^12=D := by dsimp only [x];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  have x4 : D^(-(2/3:ℝ))*D=x^4 := by
    dsimp only [x]
    rw [←Real.rpow_mul_natCast hd0.le,show D^(-(2/3:ℝ))*D=D^(-(2/3:ℝ))*D^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_add hd0]
    congr 1;norm_num
  have hsize : (2*(S:ℝ)+2)^2≤ B*x^4 := by
    have H' := (div_le_iff₀ hd0).mp hc.2
    change (4*(S:ℝ)+1)^2≤ A*D^(-(2/3:ℝ))*D at H'
    rw [mul_assoc,x4] at H'
    have hpos := (Nat.cast_nonneg S : (0:ℝ)≤ S)
    dsimp only [B]
    nlinarith only [H',hpos,sq_nonneg (S:ℝ)]
  have ht (t : f.support) : (rowCutChoices t.val n:ℝ)≤2*(2*(S:ℝ)+2)^n := by
    have hcost : t.val.cost≤ S := retained_support_cost _ _ _ _ _ t.property
    exact_mod_cast (card_rowSets_of_cut_le t.val n).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : 2*t.val.cost+2≤2*S+2) n))
  have charts : (rowCutChoices z.1.val n:ℝ)*(rowCutChoices z.2.1.val n:ℝ)≤4*(B^n*x^(4*n)) := by
    calc _ ≤ (2*(2*(S:ℝ)+2)^n)*(2*(2*(S:ℝ)+2)^n) := mul_le_mul (ht _) (ht _) (by positivity) (by positivity)
         _ = 4*((2*(S:ℝ)+2)^n*(2*(S:ℝ)+2)^n) := by ring
         _ = 4*((2*(S:ℝ)+2)^2)^n := by rw [←mul_pow,pow_two]
         _ ≤ 4*(B*x^4)^n := by gcongr
         _ = _ := by rw [mul_pow,pow_mul]
  have hl : D^(n/2)*erasedLabelWeight z k R≤(3/4:ℝ)^R.card := by
    simpa only [erasedLabelWeight,←mul_assoc] using hlabel z k hK R hr he
  have hR := (le_div_iff₀ (pow_pos hd0 (n/2))).mpr ((mul_comm _ _).le.trans hl)
  have hp : 0≤ erasedLabelWeight z k R := by
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by dsimp only [contractionCoeff];split_ifs <;> positivity))
  have n2 : 2≤ n := two_le_erasedBoundaryPairs z hz hnb hK R hn hr he
  change 16*B≤ x at hx
  have gain := geometric_surplus hB hx (show 4*n≤12*(n/2) by omega) (show 100≤ n → 4*n+n≤12*(n/2) by omega)
  have power : x^(12*(n/2))=D^(n/2) := by rw [pow_mul,xd]
  rw [power] at gain
  calc
    _ ≤ 4*(B^n*x^(4*n))*((3/4:ℝ)^R.card/D^(n/2)) := mul_le_mul charts hR hp (by positivity)
    _ = 4*(B^n*x^(4*n)/D^(n/2))*(3/4:ℝ)^R.card := by ring
    _ ≤ 4*(J*(1/16:ℝ)^n)*(3/4:ℝ)^R.card := by gcongr
    _ = _ := by ac_rfl

/-- A coefficient on a single labeled tree. Its dependence on the
labeling permits a cut-position restriction on the erased subgraph. -/
abbrev SingleTreeAmplitude (f : DerivationTree →₀ ℝ) (d m : ℕ) :=
  (t : f.support) → (T t.val).Labeling d m → ℝ


/-- For a fixed complete labeled tree and a prescribed set of physical
crossing columns there are at most two choices for the erased sample rows. -/
theorem physical_cut_fiber_card_le_two (t : DerivationTree) (L : (T t).Labeling d m) (Q : Finset (Fin d)) :
    (Finset.univ.filter (fun R : Finset (Fin m) => (∀s∈R,s∈Set.range L.1) ∧
      (rowCutColumns t (pulledBackRows L.1 R)).image L.2=Q)).card≤2 := by
  classical
  let V := Finset.univ.filter (fun R : Finset (Fin m) => (∀s∈R,s∈Set.range L.1) ∧ (rowCutColumns t (pulledBackRows L.1 R)).image L.2=Q)
  obtain ⟨r₀,_⟩ := Cactus.encode_circle_not_isolated t (T t).left
  let tag (R : V) := decide (L.1 r₀∈R.val)
  have hinj : Function.Injective tag := by
    intro A B h
    have hcut : rowCutColumns t (pulledBackRows L.1 A.val)=rowCutColumns t (pulledBackRows L.1 B.val) := by
      apply Finset.image_injective L.2.injective
      exact (Finset.mem_filter.mp A.property).2.2.trans (Finset.mem_filter.mp B.property).2.2.symm
    have same := rowSet_eq_of_cut t r₀ (S:=pulledBackRows L.1 A.val) (U:=pulledBackRows L.1 B.val) (by
      change (r₀∈Finset.univ.filter _ ↔ r₀∈Finset.univ.filter _)
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change decide (L.1 r₀∈A.val)=decide (L.1 r₀∈B.val) at h
      by_cases p : L.1 r₀∈A.val <;> by_cases q : L.1 r₀∈B.val <;> simp_all) hcut
    apply Subtype.ext
    ext s
    constructor
    · intro hs
      obtain ⟨r,hr⟩ := (Finset.mem_filter.mp A.property).2.1 s hs
      have h : r∈pulledBackRows L.1 A.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr ▸ hs⟩
      rw [same] at h
      exact hr ▸ (Finset.mem_filter.mp h).2
    · intro hs
      obtain ⟨r,hr⟩ := (Finset.mem_filter.mp B.property).2.1 s hs
      have h : r∈pulledBackRows L.1 B.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr ▸ hs⟩
      rw [←same] at h
      exact hr ▸ (Finset.mem_filter.mp h).2
  simpa only [Fintype.card_coe,Fintype.card_bool] using Fintype.card_le_of_injective tag hinj

/-- The exact boundary set in physical labels, enforced before summing the
single-tree masses. -/
noncomputable def prescribedCutAmplitude (f : DerivationTree →₀ ℝ) (R : Finset (Fin m)) (Q : Finset (Fin d)) :
    SingleTreeAmplitude f d m :=
  fun t L => if (∀s∈R,s∈Set.range L.1) ∧ (rowCutColumns t.val (pulledBackRows L.1 R)).image L.2=Q then f t.val else 0

/-- Summing all choices of erased physical rows for the prescribed cut
costs at most two and forces all its column labels into the single tree. -/
theorem sum_prescribedCutAmplitude_sq (f : DerivationTree →₀ ℝ) (Q : Finset (Fin d)) (t : f.support) (L : (T t.val).Labeling d m) :
    (∑R : Finset (Fin m),(prescribedCutAmplitude f R Q t L)^2)≤
      if ∀c∈Q,c∈Set.range L.2 then 2*(f t.val)^2 else 0 := by
  classical
  let V := Finset.univ.filter (fun R : Finset (Fin m) => (∀s∈R,s∈Set.range L.1) ∧
    (rowCutColumns t.val (pulledBackRows L.1 R)).image L.2=Q)
  have heq (R : Finset (Fin m)) : (prescribedCutAmplitude f R Q t L)^2=(if R∈V then (f t.val)^2 else 0) := by
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,prescribedCutAmplitude]
    split_ifs <;> simp
  simp only [heq,Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]
  by_cases h : ∀c∈Q,c∈Set.range L.2
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast physical_cut_fiber_card_le_two t L Q) (sq_nonneg _)
  · rw [ite_eq_right h]
    have empty : V=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨R,hR⟩
      apply h
      intro c hc
      rw [←(Finset.mem_filter.mp hR).2.2] at hc
      obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hc
      exact ⟨s,hs⟩
    simp [empty]
/-- The exact finite-label price of a prescribed q-column erased cut.
After summing every erased row set in every single-tree embedding, the
fraction of squared coefficient mass pays the falling-factorial ratio
(number of tree columns)_(q)/(ambient dimension)_(q), with factor two. -/
theorem prescribed_cut_pinned_count (f : DerivationTree →₀ ℝ) (t : f.support) {q : ℕ} (pins : Fin q ↪ Fin d) :
    (d.descFactorial q:ℝ)*(∑L : (T t.val).Labeling d m,∑R : Finset (Fin m),(prescribedCutAmplitude f R (Finset.univ.image pins) t L)^2) ≤
      2*(f t.val)^2*((T t.val).circles.descFactorial q:ℝ)*Fintype.card ((T t.val).Labeling d m) := by
  classical
  let Q := Finset.univ.image pins
  let V := Finset.univ.filter (fun L : (T t.val).Labeling d m => ∀c∈Q,c∈Set.range L.2)
  let noRows : Fin 0 ↪ Fin m := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have eq : V=HorizontalPins.pinnedLabelings (T t.val) noRows pins := by
    ext L
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,HorizontalPins.pinnedLabelings,Finset.mem_product]
    change (∀c∈Q,c∈Set.range L.2) ↔ (∀i,noRows i∈Set.range L.1) ∧ ∀j,pins j∈Set.range L.2
    constructor
    · intro h
      exact ⟨fun i => Fin.elim0 i,fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    · rintro ⟨_,h⟩ c hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact h j
  have count : d.descFactorial q*V.card=(T t.val).circles.descFactorial q*Fintype.card ((T t.val).Labeling d m) := by
    rw [eq]
    simpa using HorizontalPins.pinned_labeling_count (T t.val) noRows pins
  have C : (d.descFactorial q:ℝ)*(V.card:ℝ)=((T t.val).circles.descFactorial q:ℝ)*(Fintype.card ((T t.val).Labeling d m):ℝ) := by exact_mod_cast count
  have row (L : (T t.val).Labeling d m) : (∑R : Finset (Fin m),(prescribedCutAmplitude f R Q t L)^2)≤
      if L∈V then 2*(f t.val)^2 else 0 := by
    simpa only [V,Finset.mem_filter,Finset.mem_univ,true_and] using sum_prescribedCutAmplitude_sq f Q t L
  have summ := Finset.sum_le_sum (s:=Finset.univ) fun L _ => row L
  simp only [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul] at summ
  apply (mul_le_mul_of_nonneg_left summ (Nat.cast_nonneg (d.descFactorial q))).trans_eq
  calc _=2*(f t.val)^2*((d.descFactorial q:ℝ)*(V.card:ℝ)) := by ring
       _=_ := by rw [C];ring

/-- A prescribed exterior port still pays one full dimension after fixing
q distinct additional internal labels. The loss d−q accounts for drawing
labels without replacement. -/
theorem cut_columns_with_root_count {v q d : ℕ} (r : Fin v) (i : Fin d) (pins : Fin q ↪ Fin d) (hi : i∉Set.range pins) :
    (d-q)*d.descFactorial q*(Finset.univ.filter (fun L : Fin v ↪ Fin d => (∀k,pins k∈Set.range L) ∧ L r=i)).card ≤
      v.descFactorial q*d.descFactorial v := by
  classical
  let Q := Finset.univ.image pins
  let C := Finset.univ.filter (fun L : Fin v ↪ Fin d => ∀k,pins k∈Set.range L)
  let count (j : Fin d) := (C.filter (fun L => L r=j)).card
  have same (j : Fin d) (hj : j∈Qᶜ) : count i=count j := by
    let e := Equiv.swap i j
    let perm := Equiv.embeddingCongr (Equiv.refl (Fin v)) e
    have ef (k) : e (pins k)=pins k := Equiv.swap_apply_of_ne_of_ne (fun h => hi ⟨k,h⟩)
      (fun h => (Finset.mem_compl.mp hj) (h ▸ (Finset.mem_image_of_mem pins (Finset.mem_univ k))))
    apply Finset.card_equiv perm
    intro L
    have spread (k) : pins k∈Set.range L ↔ pins k∈Set.range (perm L) := by
      constructor
      · rintro ⟨w,hw⟩
        exact ⟨w,(congrArg e hw).trans (ef k)⟩
      · rintro ⟨w,hw⟩
        exact ⟨w,e.injective (hw.trans (ef k).symm)⟩
    have port : L r=i ↔ perm L r=j := by
      constructor
      · intro h
        exact (congrArg e h).trans (Equiv.swap_apply_left i j)
      · intro h
        exact e.injective (h.trans (Equiv.swap_apply_left i j).symm)
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr (forall_congr' spread) port
  have sum := Finset.sum_card_fiberwise_eq_card_filter C Qᶜ (fun L => L r)
  change (∑j∈Qᶜ,count j)=_ at sum
  have qcard : Q.card=q := by simp [Q,Finset.card_image_of_injective _ pins.injective]
  have hc : (d-q)*count i≤ C.card := by
    calc _=∑j∈Qᶜ,count i := by simp [Finset.card_compl,qcard]
         _=∑j∈Qᶜ,count j := Finset.sum_congr rfl same
         _≤ C.card := sum.le.trans (Finset.card_filter_le _ _)
  have hp : d.descFactorial q*C.card=v.descFactorial q*d.descFactorial v := HorizontalPins.pinned_embedding_count pins v
  have fl : Finset.univ.filter (fun L : Fin v ↪ Fin d => (∀k,pins k∈Set.range L) ∧ L r=i)=C.filter (fun L=>L r=i) := by ext; simp [C,and_assoc]
  rw [fl]
  change (d-q)*d.descFactorial q*count i≤_
  calc _ = d.descFactorial q*((d-q)*count i) := by ac_rfl
       _ ≤ _ := (Nat.mul_le_mul_left _ hc).trans_eq hp

end EllipsoidFitting.Roadmap.FirstFluctuation
