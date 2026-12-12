import roadmap.critical_diagonal_two_columns

/-! # Diagonal contractions with a visible remainder on each marked row

The trace fixes a common exterior column. For a given surviving Hermite
array, code the physical pair multiplicities by the unpinned columns that
disappear from this array and a list of sites. Every marked row in the
sector below is already visible, so the code requires no free sample labels.
For `h` shared rows and `k` extra shared columns, the order is at most
`Q = min (3h) (2k)`. At most `(Q+1)/2` unpinned columns disappear. The
cost cutoff gives `O(d^(1/6))` choices per visible index. Charging these
to the calibrated row and column coincidence probabilities gives a bin
second moment `O(16^(-(h+k)))` for the sum of the squared diagonal entries. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private bins from roadmap.critical_occupied
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private naturals weighted_fourier_sum from roadmap.critical_occupied_leading_energy
open private Marks mkCount mkCoeff mkMode visibleRows visible_card slot_representation sum_diagonal_mask
  labeled_wick_expansion labeled_wick_parseval diagonal_higher_from_pair trace_sq_le_dim_frob frob_poly_int
  from roadmap.critical_diagonal_two_columns
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}


/-- A row touched by a contraction is visible if at least one Hermite degree remains on it. -/
def MarkedRowsVisible (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) : Prop :=
  ∀ s c, 0< K s c → ∃ b, remainingOccupiedIndex z K s b≠0

/-- A visible marked row can contain at most three pairs. Every marked row is shared. -/
theorem visible_wickPairCount_le (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (hv : MarkedRowsVisible z K) :
    wickPairCount K≤3*rowRepeats z.2.2 := by
  classical
  let U := Finset.univ.filter (fun a => z.2.2.rightSquare a∈Set.range z.2.2.leftSquare)
  let V := U.image z.2.2.rightSquare
  have hb (s : Fin m) : (∑c,K s c)≤ (if s∈V then 3 else 0) := by
    by_cases hh : ∃c,0< K s c
    · obtain ⟨c,hc⟩ := hh
      have hL := placed_row_degree z.1.val z.2.2.leftSquare z.2.2.leftCircle s
      have hR := placed_row_degree z.2.1.val z.2.2.rightSquare z.2.2.rightCircle s
      change (∑b,(leftF z s b).val)=_ at hL
      change (∑b,(rightF z s b).val)=_ at hR
      have pos : 0<∑b,K s b := hc.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have hl : s∈Set.range z.2.2.leftSquare := by
        by_contra hn
        have H := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => (hK s b).1)
        rw [hL,ite_eq_right hn] at H;omega
      have hr : s∈Set.range z.2.2.rightSquare := by
        by_contra hn
        have H := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => (hK s b).2)
        rw [hR,ite_eq_right hn] at H;omega
      have hmem : s∈V := by
        obtain ⟨j,hj⟩ := hr
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj ▸ hl⟩,hj⟩
      rw [ite_eq_left hmem]
      have hb := Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin d))) rfl (fun b _ => occupied_cell_balance z hK s b)
      simp only [occupiedLeadingIndex,Finset.sum_add_distrib,←Finset.mul_sum,hL,hR,hl,hr,ite_true] at hb
      obtain ⟨b,hb'⟩ := hv s c hc
      have hp : 0<(remainingOccupiedIndex z K s b).val := Nat.pos_of_ne_zero (fun he => hb' (Fin.ext he))
      have hw : 0<∑b,(remainingOccupiedIndex z K s b).val :=
        hp.trans_le (Finset.single_le_sum (f:=fun b => (remainingOccupiedIndex z K s b).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
      omega
    · have hz (c) : K s c=0 := Nat.eq_zero_of_not_pos (fun h => hh ⟨c,h⟩)
      simp [hz]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hb s)).trans_eq
  rw [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injective _ z.2.2.rightSquare.injective,rowRepeats_eq]
  simp only [U,Nat.cast_id,mul_comm]

private noncomputable def pinnedModeCols (i : Fin d) (F : Fin m → Fin d → Fin 5) :=
  insert i (Finset.univ.filter (fun c => ∃r,F r c≠0))

private theorem pinnedModeCols_card (z : PairRecord f d m) (k : Marks m d) (i : Fin d) :
    (pinnedModeCols i (mkMode z k)).card≤2*(z.1.val.cost+z.2.1.val.cost)+3 := by
  let H := Finset.univ.filter (fun c => ∃r,mkMode z k r c≠0)
  have sub : H⊆z.2.2.coordinateLabels := by
    intro c hc
    obtain ⟨s,hm⟩ := (Finset.mem_filter.mp hc).2
    by_contra hz
    have hl : c∉Set.range z.2.2.leftCircle := fun h => hz ((labels_iff z c).mpr (Or.inl h))
    have hr : c∉Set.range z.2.2.rightCircle := fun h => hz ((labels_iff z c).mpr (Or.inr h))
    have l : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hl
    have r : rightF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hr
    exact hm (Fin.ext (by simp [mkMode,remainingOccupiedIndex,occupiedLeadingIndex,l,r]))
  have col : z.2.2.coordinateLabels.card≤(T z.1.val).circles+(T z.2.1.val).circles := by
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      ((Finset.card_image_le (f:=z.2.2.leftCircle) (s:=Finset.univ)).trans (card_finset_fin_le _))
      ((Finset.card_image_le (f:=z.2.2.rightCircle) (s:=Finset.univ)).trans (card_finset_fin_le _)))
  simp only [T,Cactus.encode_circles] at col
  have := (Finset.card_le_card sub).trans col
  change (insert i H).card≤_
  have := Finset.card_insert_le i H
  omega

private theorem hidden_name_table {H : Finset (Fin d)} {n : ℕ} (i : Fin d) (h : H.card≤ n) :
    ∃ names : Fin n → Fin d,∀c∈H,∃j,names j=c := by
  classical
  let emb := (Fintype.equivFin H).toEmbedding.trans (Fin.castLEEmb (show Fintype.card H≤ n by simpa using h))
  let names := fun j => if H' : j∈Set.range emb then (Classical.choose H').val else i
  refine ⟨names,fun c hc => ⟨emb ⟨c,hc⟩,?_⟩⟩
  have H' : emb ⟨c,hc⟩∈Set.range emb := Set.mem_range_self _
  simp only [names,dite_eq_left H',emb.injective (Classical.choose_spec H')]

private theorem slot_cover {ι ν : Type*} [Fintype ν] (Q : ℕ) (dec : ι → ν)
    (a : ν → ℕ) (h : (∑p,a p)≤ Q) (hs : ∀p,a p≠0 → p∈Set.range dec) :
    ∃ code : Fin Q → Option ι,∀p,a p=(Finset.univ.filter (fun j => (code j).map dec=some p)).card := by
  classical
  obtain ⟨raw,hr⟩ := slot_representation a h
  let code (j : Fin Q) := (raw j).bind fun p => if H : p∈Set.range dec then some (Classical.choose H) else none
  have back (j : Fin Q) : (code j).map dec=raw j := by
    cases hx : raw j with
    | none => simp [code,hx]
    | some p =>
      have ha : a p≠0 := by
        rw [hr p]
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
      have hh := hs p ha
      simp only [code,hx,Option.bind_some,dite_eq_left hh,Option.map_some,Classical.choose_spec hh]
  exact ⟨code,fun p => (hr p).trans (by simp only [back])⟩

private def decodedSite {F : Fin m → Fin d → Fin 5} {i : Fin d} {n : ℕ} (names : Fin n → Fin d)
    (p : visibleRows F × (pinnedModeCols i F ⊕ Fin n)) : Fin m × Fin d :=
  (p.1.val,p.2.elim Subtype.val names)

private theorem visible_site_codes (z : PairRecord f d m) (k : Marks m d) (i : Fin d) (hi : z.source=i)
    (he : z.source=z.target) (hK : ValidCellContractions z (mkCount k)) (hv : MarkedRowsVisible z (mkCount k))
    (F : Fin m → Fin d → Fin 5) (hF : mkMode z k=F) {Q : ℕ} (hq : wickPairCount (mkCount k)≤ Q) :
    let n := (Q+1)/2
    ∃ (names : Fin n → Fin d) (code : Fin Q → Option (visibleRows F × (pinnedModeCols i F ⊕ Fin n))),∀p,
      (k p).val=(Finset.univ.filter (fun j => (code j).map (decodedSite names)=some p)).card := by
  classical
  intro n
  obtain ⟨names,hname⟩ := hidden_name_table (n:=n) i (H:=hiddenUnpinnedColumns z (mkCount k)) (by
    have := occupied_hidden_unpinned_column_count_le_pairs_add_one z hK
    dsimp only [n];omega)
  refine ⟨names,?_⟩
  let dec := decodedSite (F:=F) (i:=i) names
  have covered : ∀ p : Fin m × Fin d,(k p).val≠0 → p∈Set.range dec := by
    rintro ⟨s,c⟩ hc
    obtain ⟨b,hb⟩ := hv s c (Nat.pos_of_ne_zero hc)
    have hr : s∈visibleRows F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,hF ▸ hb⟩⟩
    by_cases h : c∈pinnedModeCols i F
    · exact ⟨(⟨s,hr⟩,Sum.inl ⟨c,h⟩),rfl⟩
    · have hci : c≠i := fun heq => h (heq ▸ Finset.mem_insert_self ..)
      have hrest (r) : remainingOccupiedIndex z (mkCount k) r c=0 := by
        by_contra hh
        exact h (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,hF ▸ hh⟩⟩))
      have used : c∈Set.range z.2.2.leftCircle := by
        by_contra hb
        have hl : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hb
        have B := (hK s c).1
        rw [hl] at B
        exact hc (Nat.eq_zero_of_le_zero B)
      obtain ⟨j,hj⟩ := hname c (Finset.mem_filter.mpr ⟨(labels_iff z c).mpr (Or.inl used),(by simpa only [hi] using hci),(by simpa only [←he,hi] using hci),hrest⟩)
      exact ⟨(⟨s,hr⟩,Sum.inr j),Prod.ext rfl hj⟩
  obtain ⟨code,eqs⟩ := slot_cover Q dec (fun p => (k p).val) (by simpa only [wickPairCount,mkCount,Fintype.sum_prod_type] using hq) covered
  refine ⟨code,fun p => (eqs p).trans ?_⟩
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,dec]

/-- At a completely erased row, the two original physical incidence profiles
coincide pointwise, including all multiplicities. -/
theorem erased_row_incidence_eq (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {s : Fin m} (he : ∀c,remainingOccupiedIndex z K s c=0) (c : Fin d) :
    K s c=(leftF z s c).val ∧ K s c=(rightF z s c).val := by
  have hb := occupied_cell_balance z hK s c
  rw [he c] at hb
  change 0+2*K s c=(leftF z s c).val+(rightF z s c).val at hb
  obtain ⟨hL,hR⟩ := hK s c
  omega

/-- Erasing a marked row in full consumes four pairs on that single physical
sample, regardless of how many other rows or columns the two trees share. -/
theorem erased_marked_row_order (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {s : Fin m} (hs : ∃c,0< K s c)
    (he : ∀c,remainingOccupiedIndex z K s c=0) : (∑c,K s c)=4 := by
  obtain ⟨c,hc⟩ := hs
  have used : s∈Set.range z.2.2.leftSquare := by
    by_contra h
    have hz : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _
    have hl := (erased_row_incidence_eq z hK he c).1
    rw [hz] at hl
    exact (Nat.ne_of_gt hc) hl
  calc _ = ∑b,(leftF z s b).val := Finset.sum_congr rfl (fun b _ => (erased_row_incidence_eq z hK he b).1)
       _ = 4 := (placed_row_degree ..).trans (ite_eq_left used)

private theorem weighted_tagged_modes {Tag : Type*} [Fintype Tag] (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop) (h k : ℕ)
    (hP : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (E : Finset (PairRecord f d m × Marks m d)) (incl : ∀ w : E,
      ((P w.val.1 ∧ w.val.1.source=i ∧ w.val.1.target=i) ∧ ValidCellContractions w.val.1 (mkCount w.val.2)) ∧ mkMode w.val.1 w.val.2=F)
    (tag : E → Tag) (tag_eq : ∀ x y,tag x=tag y → x.val.2=y.val.2) :
    (∑w∈E,orbitPrice w.1.1.val*orbitPrice w.1.2.1.val)≤ Fintype.card Tag*((3:ℝ)^(8*h)*32*2^(4*(k+3))) := by
  classical
  let wt := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let B := (3:ℝ)^(8*h)*32*2^(4*(k+3))
  let W := fun w : E => wt w.val.1
  have slice (t : Tag) : (∑w∈Finset.univ.filter (fun w : E=>tag w=t),W w)≤ B := by
    let D := Finset.univ.filter (fun w : E=>tag w=t)
    by_cases hh : D.Nonempty
    · obtain ⟨y,hy⟩ := hh
      let record := fun w : E => w.val.1
      let G := occupiedLeadingIndex y.val.1
      let Y := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=i) ∧ occupiedLeadingIndex z=G)
      have same (x : E) (hx : x∈D) : x.val.2=y.val.2 :=
        tag_eq x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      have sub : D.image record⊆Y := by
        rintro _ h
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(incl w).1.1,?_⟩
        funext s c
        apply Fin.ext
        have h₁ := occupied_cell_balance w.val.1 (incl w).1.2 s c
        have h₂ := occupied_cell_balance y.val.1 (incl y).1.2 s c
        change (mkMode w.val.1 w.val.2 s c).val+2*mkCount w.val.2 s c=_ at h₁
        change (mkMode y.val.1 y.val.2 s c).val+2*mkCount y.val.2 s c=_ at h₂
        rw [(incl w).2,same w hw] at h₁
        rw [(incl y).2] at h₂
        exact h₁.symm.trans h₂
      have inj : Set.InjOn record D := fun x hx y' hy' e => Subtype.ext (Prod.ext e ((same x hx).trans (same y' hy').symm))
      change (∑w∈D,wt (record w))≤ B
      rw [←Finset.sum_image inj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)).trans
        (occupied_leading_orbit_fiber f hf P h k hP i i G)
    · change (∑w∈D,W w)≤ B
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]; dsimp [B]; positivity

  rw [←Finset.sum_coe_sort E]
  change (∑w : E,W w)≤_ * B
  rw [←Finset.sum_fiberwise Finset.univ tag]
  apply (Finset.sum_le_sum (fun t _ => slice t)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem visible_weighted_fiber (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀t∈f.support,t.cost≤ S) (P : PairRecord f d m → Prop) (h k : ℕ)
    (hP : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) (i : Fin d) (F : Fin m → Fin d → Fin 5) :
    let Q := min (3*h) (2*k)
    let E := Finset.univ.filter (fun w : PairRecord f d m × Marks m d =>
      (((P w.1 ∧ w.1.source=i ∧ w.1.target=i) ∧ ValidCellContractions w.1 (mkCount w.2)) ∧
        mkMode w.1 w.2=F) ∧ MarkedRowsVisible w.1 (mkCount w.2))
    (∑ w∈E,orbitPrice w.1.1.val*orbitPrice w.1.2.1.val) ≤
      ((d:ℝ)^((Q+1)/2)*(6*(S:ℝ)+4)^(2*Q))*((3:ℝ)^(8*h)*32*2^(4*(k+3))) := by
  classical
  intro Q E
  let U := (Q+1)/2
  let Tag := (Fin U → Fin d) × (Fin Q → Option (visibleRows F × (pinnedModeCols i F ⊕ Fin U)))
  have incl (w : E) := (Finset.mem_filter.mp w.property).2
  have codes (w : E) : ∃ t : Tag,∀p,(w.val.2 p).val=(Finset.univ.filter (fun j => (t.2 j).map (decodedSite t.1)=some p)).card := by
    obtain ⟨⟨⟨⟨hp,hi,hj⟩,hK⟩,hF⟩,hv⟩ := incl w
    have hr := visible_wickPairCount_le w.val.1 hK hv
    have hc := diagonal_wickPairCount_le w.val.1 (hi.trans hj.symm) hK
    rw [(hP _ hp).1] at hr
    rw [(hP _ hp).2] at hc
    obtain ⟨names,code,hh⟩ := visible_site_codes w.val.1 w.val.2 i hi (hi.trans hj.symm) hK hv F hF (le_min hr hc)
    exact ⟨(names,code),hh⟩
  let tag (w : E) := Classical.choose (codes w)
  have same (x y : E) (he : tag x=tag y) : x.val.2=y.val.2 := by
    funext p;apply Fin.ext
    have X := Classical.choose_spec (codes x) p
    have Y := Classical.choose_spec (codes y) p
    change _=(Finset.univ.filter (fun n => ((tag x).2 n).map (decodedSite (tag x).1)=some p)).card at X
    rw [he] at X
    exact X.trans Y.symm
  by_cases H : E.Nonempty
  · obtain ⟨x,hx⟩ := H
    have he := (incl ⟨x,hx⟩).1.2
    have hrow := visible_card x.1 x.2
    have hcol := pinnedModeCols_card x.1 x.2 i
    rw [he] at hrow hcol
    have ht := hS _ x.1.1.property
    have hs := hS _ x.1.2.1.property
    have hrep : h≤ S := by
      rw [←(hP _ (incl ⟨x,hx⟩).1.1.1.1).1,rowRepeats_eq]
      apply (card_finset_fin_le _).trans
      simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using hs
    have hu : U≤2*S+1 := by dsimp only [U,Q];omega
    have ht : Fintype.card Tag≤ d^U*(6*S+4)^(2*Q) := by
      simp only [Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,Fintype.card_sum]
      apply Nat.mul_le_mul_left
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      have ha : (visibleRows F).card≤2*S := by omega
      have hb : (pinnedModeCols i F).card+U≤6*S+4 := by omega
      have hh := Nat.mul_le_mul ha hb
      nlinarith only [hh,Nat.zero_le S]
    apply (weighted_tagged_modes f hf P h k hP i F E (fun w => (incl w).1) tag same).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast ht
  · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty];positivity

private theorem geometric_surplus {x B : ℝ} {n g p : ℕ} (hB : 1≤ B) (hx : 16*B≤ x)
    (hg : g≤ p) (ht : 100≤ n → g+n≤ p) :
    B^n*x^g/x^p≤(16*B)^100*(1/16:ℝ)^n := by
  have hx₁ : 1≤ x := by linarith
  have hp : 0< x^p := pow_pos (by linarith) _
  have h₁ : 1≤16*B := by linarith
  have b : (16*B)^n*x^g≤(16*B)^100*x^p := by
    by_cases hl : 100≤ n
    · have hle : (16*B)^n≤ x^n := pow_le_pow_left₀ (by linarith) hx _
      calc _ ≤ x^n*x^g := mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith) _)
           _ ≤ x^p := by rw [←pow_add];apply pow_le_pow_right₀ hx₁;simpa [add_comm] using ht hl
           _ ≤ _ := le_mul_of_one_le_left hp.le (one_le_pow₀ h₁)
    · exact mul_le_mul (pow_le_pow_right₀ h₁ (by omega)) (pow_le_pow_right₀ hx₁ hg) (by positivity) (by positivity)
  apply (div_le_iff₀ hp).mpr
  calc _ = (1/16:ℝ)^n*((16*B)^n*x^g) := by rw [←mul_assoc,←mul_pow,show (1/16:ℝ)*(16*B)=B by ring]
       _ ≤ (1/16:ℝ)^n*((16*B)^100*x^p) := mul_le_mul_of_nonneg_left b (by positivity)
       _ = _ := by ac_rfl

private theorem visible_price_bound {x A S : ℝ} (hA : 1≤ A) (hS : 0≤ S)
    (hsize : (6*S+4)^2≤16*A*x^24) {h k : ℕ} (hk : 2≤ k)
    (hx : 16*(16*A+3^8+1)^5≤ x) :
    let Q := min (3*(h+1)) (2*(k+1))
    let U := (Q+1)/2
    (x^72)^U*(6*S+4)^(2*Q) * ((3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3))) *
      ((A/x^120)^h*(A/x^48)^k/(x^72)^2) ≤
      (3^8*32*2^16)*(16*A+3^8+1)^3*(16*(16*A+3^8+1)^5)^100*(1/16:ℝ)^(h+k) := by
  intro Q U
  have hA0 : 0≤ A := by linarith
  let B := 16*A+3^8+1
  have hB : 1≤ B := by dsimp [B];linarith
  have hBP : 1≤ B^5 := one_le_pow₀ hB
  have hx' : 16*B^5≤ x := hx
  have hx₁ : 1≤ x := by linarith
  have hxp : 0< x := by linarith
  have AQ : Q≤3*(h+1) := min_le_left ..
  have CQ : Q≤2*(k+1) := min_le_right ..
  have uQ : 2*U≤ Q+1 := by dsimp only [U];omega
  have nG : 72*U+24*Q≤144+120*h+48*k := by omega
  have tG (H : 100≤ h+k) : 72*U+24*Q+(h+k)≤144+120*h+48*k := by omega
  have hsize' := pow_le_pow_left₀ (sq_nonneg (6*S+4)) hsize Q
  have hc₁ : (3:ℝ)^(8*(h+1))=3^8*(3^8)^h := by rw [pow_mul,pow_succ];ring
  have hc₂ : (2:ℝ)^(4*(k+1+3))=2^16*(16:ℝ)^k := by
    rw [show 4*(k+1+3)=4*k+16 by omega,pow_add,pow_mul];ring
  have hC : (16*A)^Q*(3^8)^h*16^k*(A^h*A^k)≤ B^3*(B^5)^(h+k) := by
    have hA₀ : 0≤ A := by linarith
    have l₀ : 16*A≤ B := by dsimp [B];linarith
    have l₁ : (3:ℝ)^8≤ B := by dsimp [B];linarith
    have l₂ : 16≤ B := by dsimp [B];linarith
    have l₃ : A≤ B := by dsimp [B];linarith
    calc _ ≤ B^Q*B^h*B^k*(B^h*B^k) := by gcongr
         _ = B^(Q+h+k+(h+k)) := by simp only [pow_add]
         _ ≤ B^(3+5*(h+k)) := pow_le_pow_right₀ hB (by omega)
         _ = _ := by rw [pow_add,pow_mul]
  let N := 72*U+24*Q
  let D := 144+120*h+48*k
  let L := (3:ℝ)^8*32*2^16
  have hs : (6*S+4)^(2*Q)≤(16*A*x^24)^Q := by rwa [pow_mul]
  have hG := geometric_surplus hBP hx' nG tG
  have hxN : 0≤ x^N/x^D := by positivity
  calc
    _ ≤ (x^72)^U*(16*A*x^24)^Q*(3^(8*(h+1))*32*2^(4*(k+1+3)))*((A/x^120)^h*(A/x^48)^k/(x^72)^2) := by
      gcongr
    _ = L*((16*A)^Q*(3^8)^h*16^k*(A^h*A^k))*(x^N/x^D) := by
      rw [hc₁,hc₂]
      dsimp only [L,N,D]
      simp only [div_pow,mul_pow,pow_add,pow_mul]
      have hh : x^144=(x^72)^2 := by ring
      rw [hh]
      field_simp [ne_of_gt hxp] <;> ring
    _ ≤ L*(B^3*(B^5)^(h+k))*(x^N/x^D) := by gcongr
    _ = L*B^3*((B^5)^(h+k)*x^N/x^D) := by ring
    _ ≤ L*B^3*((16*B^5)^100*(1/16:ℝ)^(h+k)) := mul_le_mul_of_nonneg_left hG (by dsimp [L];positivity)
    _ = _ := by simp only [L,B,mul_assoc]

private theorem calibrated_visible_price {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      2≤ k → (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=k+1) →
      let Q := min (3*(h+1)) (2*(k+1))
      ((d:ℝ)^((Q+1)/2)*(6*(S:ℝ)+4)^(2*Q))*((3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3)))*
        (∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
          ∑ L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d (m d) else 0) ≤ C*(1/16:ℝ)^(h+k) := by
  obtain ⟨A,hA,hprices⟩ := witness_pair_prices hε hu fam
  let B := 16*A+3^8+1
  let J := (3:ℝ)^8*32*2^16*B^3*(16*B^5)^100
  let L := (625*9*8:ℝ)*(300000000:ℝ)^2
  have hB : 1≤ B := by dsimp [B];linarith
  refine ⟨L*J,by dsimp [L,J];positivity,?_⟩
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/72)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16*B^5)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,hprices,ht] with d ⟨hd,hm,_,_,_,hM⟩ hsample hprice hx S f h k a P hk ha hp Q
  let x := (d:ℝ)^(1/72:ℝ)
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ)< m d := by exact_mod_cast hd.trans_le hm
  have hxp : 0< x := Real.rpow_pos_of_pos hd0 _
  have hg : 0≤γ := by dsimp [γ,aspect];positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have xd : x^72=d := by dsimp [x];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  have xR : A*(d:ℝ)^(-(5/3:ℝ))=A/x^120 := by
    dsimp only [x];rw [Real.rpow_neg hd0.le,←Real.rpow_mul_natCast hd0.le];norm_num [div_eq_mul_inv]
  have xC : A*(d:ℝ)^(-(2/3:ℝ))=A/x^48 := by
    dsimp only [x];rw [Real.rpow_neg hd0.le,←Real.rpow_mul_natCast hd0.le];norm_num [div_eq_mul_inv]
  have hsize : (6*(S:ℝ)+4)^2≤16*A*x^24 := by
    have he := (div_le_iff₀ hd0).mp hprice.2
    have hE : (d:ℝ)^(-(2/3:ℝ))*(d:ℝ)=x^24 := by
      dsimp only [x]
      rw [←Real.rpow_mul_natCast hd0.le,show ((d:ℝ)^(-(2/3:ℝ))*(d:ℝ))=(d:ℝ)^(-(2/3:ℝ))*(d:ℝ)^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_add hd0]
      congr 1;norm_num
    rw [mul_assoc,hE] at he
    have hp' := pow_le_pow_left₀ (by positivity : 0≤6*(S:ℝ)+4) (show 6*(S:ℝ)+4≤4*(4*(S:ℝ)+1) by linarith [(Nat.cast_nonneg S : (0:ℝ)≤ S)]) 2
    calc _ ≤ _ := hp'
         _ = 16*(4*(S:ℝ)+1)^2 := by ring
         _ ≤ _ := by linarith only [he]
  let V := (A/x^120)^h*(A/x^48)^k
  let U := 625*9/((m d:ℝ)*d)*V
  have hV : 0≤ V := by dsimp only [V];positivity
  have he := occupied_weighted_self_energy_of_price hd (hd.trans_le hm) hg (by dsimp [γ,aspect];ring) f a ha P hp (U:=U) (fun t w => by
    let W := (t.val.cost:ℝ)*w.val.cost
    have ht : (t.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ t.property
    have hw : (w.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ w.property
    have hW : W≤(S:ℝ)^2 := by simpa only [W,pow_two] using mul_le_mul ht hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hW0 : 0≤ W := by dsimp [W];positivity
    have hR : 625*W/(m d:ℝ)≤ A/x^120 := (show 625*W/(m d:ℝ)≤625*(2*(S:ℝ))^2/(m d:ℝ) by
      apply div_le_div_of_nonneg_right _ hm0.le;nlinarith only [hW,sq_nonneg (S:ℝ)]).trans (hprice.1.trans_eq xR)
    have hC : 9*W/(d:ℝ)≤ A/x^48 := (show 9*W/(d:ℝ)≤(4*(S:ℝ)+1)^2/(d:ℝ) by
      apply div_le_div_of_nonneg_right _ hd0.le;nlinarith only [hW,sq_nonneg (S:ℝ),(Nat.cast_nonneg S : (0:ℝ)≤ S)]).trans (hprice.2.trans_eq xC)
    have hb := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤625*W/(m d:ℝ)) hR h)
      (pow_le_pow_left₀ (by positivity : 0≤9*W/(d:ℝ)) hC k) (by positivity) (by positivity)
    calc _=(625*W/(m d:ℝ))^h*(9*W/(d:ℝ))^k*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := by dsimp only [W];rw [pow_succ,pow_succ];ring
         _≤ V*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := mul_le_mul_of_nonneg_right hb (by positivity)
         _=_ := by dsimp only [U,W];ring)
  have hinv : 1/(m d:ℝ)≤8/(d:ℝ)^2 := (div_le_div_iff₀ hm0 (sq_pos_of_pos hd0)).mpr (by linarith only [hsample])
  have hM' := pow_le_pow_left₀ hM0 hM 2
  have raw : (d:ℝ)*U*M^2≤ L*(V/(d:ℝ)^2) := by
    calc _=(625*9)*(1/(m d:ℝ))*M^2*V := by dsimp only [U];field_simp [hd0.ne',hm0.ne'] <;> ring
         _≤(625*9)*(8/(d:ℝ)^2)*(300000000:ℝ)^2*V := by gcongr
         _=_ := by dsimp [L];ring
  let weight := ((d:ℝ)^((Q+1)/2)*(6*(S:ℝ)+4)^(2*Q))*((3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3)))
  have w₀ : 0≤ weight := by dsimp [weight];positivity
  have hb : weight*(V/(d:ℝ)^2)≤ J*(1/16:ℝ)^(h+k) := by
    dsimp only [weight,V,J,B]
    rw [←xd]
    exact visible_price_bound hA (Nat.cast_nonneg _) hsize hk hx
  apply (mul_le_mul_of_nonneg_left (he.trans raw) w₀).trans
  calc _ = L*(weight*(V/(d:ℝ)^2)) := mul_left_comm ..
       _ ≤ _ := mul_le_mul_of_nonneg_left hb (by dsimp [L];positivity)
       _ = _ := (mul_assoc L J _).symm

/-- The signed diagonal Wick sum restricted to a condition on the actual
physical site multiplicities. -/
noncomputable def diagonalContractionSector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑w∈Finset.univ.filter (fun w : PairRecord f d m × Marks m d =>
    ((P w.1 ∧ w.1.source=i ∧ w.1.target=i) ∧ ValidCellContractions w.1 (mkCount w.2)) ∧ keep w.1 (mkCount w.2)),
    a w.1.1 w.1.2.1*mkCoeff w.1 w.2*basis (naturals (mkMode w.1 w.2)) v

theorem diagonalContractionSector_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (i : Fin d) :
    IsPolyFn (fun v => diagonalContractionSector f a P keep v i) :=
  IsPolyFn.sum _ (fun w _ => (basis_poly _).smul _)

/-- Complementary physical site conditions reconstruct the original diagonal entry. -/
theorem diagonalContractionSector_partition (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (v) (i : Fin d) :
    pairSector f a P v i i=diagonalContractionSector f a P keep v i+
      diagonalContractionSector f a P (fun z K => ¬keep z K) v i := by
  simp only [diagonalContractionSector,Finset.sum_filter,Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P z ∧ z.source=i ∧ z.target=i
  · rw [ite_eq_left h,labeled_wick_expansion,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ValidCellContractions z (mkCount k) <;> by_cases he : keep z (mkCount k) <;> simp [h,hk,he,mul_assoc]
  · simp [h]

private theorem visible_diagonal_entry (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀t∈f.support,t.cost≤ S) (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (h k : ℕ)
    (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) (i : Fin d) :
    let Q := min (3*h) (2*k)
    (∫v,(diagonalContractionSector f a P MarkedRowsVisible v i)^2 ∂gaussianSample d m)≤
      ((d:ℝ)^((Q+1)/2)*(6*(S:ℝ)+4)^(2*Q))*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*
      ∑z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then
        (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  intro Q
  let I := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=i
  let E := Finset.univ.filter (fun w : PairRecord f d m × Marks m d =>
    (I w.1 ∧ ValidCellContractions w.1 (mkCount w.2)) ∧ MarkedRowsVisible w.1 (mkCount w.2))
  let mode := fun w : PairRecord f d m × Marks m d => mkMode w.1 w.2
  let R := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  let B := ((d:ℝ)^((Q+1)/2)*(6*(S:ℝ)+4)^(2*Q))*((3:ℝ)^(8*h)*32*2^(4*(k+3)))
  have hR (z) : 0< R z := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hc (F) : (∑w∈E.filter (fun w=>mode w=F),R w.1)≤ B := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun w : PairRecord f d m × Marks m d=>R w.1) _ (fun _ _ _ => (hR _).le)).trans (visible_weighted_fiber f hf hS P h k hp i F)
    intro w hw
    obtain ⟨hy,hm⟩ := Finset.mem_filter.mp hw
    obtain ⟨hI,hv⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hI,hm⟩,hv⟩
  have hF := weighted_fourier_sum E mode (fun w=>A w.1*mkCoeff w.1 w.2) (fun w=>R w.1) (fun w=>hR _) hc
  apply hF.trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B];positivity)
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro z _
  by_cases hi : I z
  · rw [ite_eq_left hi,labeled_wick_parseval,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : ValidCellContractions z (mkCount l) <;> by_cases hv : MarkedRowsVisible z (mkCount l) <;> simp [hi,hl,hv,A,R,mode]
    · apply le_of_eq;ring
    · have hr : 0< orbitPrice z.1.val*orbitPrice z.2.1.val := hR z
      have hm := mass_nonneg (naturals (mkMode z l))
      positivity
  · have hn : ¬(P z ∧ z.source=i ∧ z.target=i) := hi
    simp [hi,hn]

private theorem calibrated_visible_bin {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      2≤ k → (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=k+1) →
      (∑i,∫v,(diagonalContractionSector f a P MarkedRowsVisible v i)^2 ∂gaussianSample d (m d))≤ C*(1/16:ℝ)^(h+k) := by
  obtain ⟨C,hC,H⟩ := calibrated_visible_price hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d hd ⟨_,_,hb,_⟩ f h k a P hk ha hp
  let S := (witness hε hu).size d
  have he := visible_diagonal_entry (S:=S) f (retained_support_proper _ _ _ _ hb) (retained_support_cost _ _ _ _) a P (h+1) (k+1) hp
  exact (sum_diagonal_mask a _ (by positivity) _ he).trans (hd h k a P hk ha hp)

private theorem trace_second_of_visible_bins {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d m : ℕ} (D : ℝ) (hD : 0≤ D)
    (Y : Ω → Fin d → ℝ) (X : ℕ × ℕ → Ω → Fin d → ℝ) (hI : ∀w i,Integrable (fun v => (X w v i)^2) μ)
    (hS : ∀v i,Y v i=∑w∈bins d m,X w v i)
    (hb : ∀w,(∑i,∫v,(X w v i)^2 ∂μ)≤ D*(1/16:ℝ)^(w.1+w.2)) :
    (∫v,(∑i,Y v i)^2 ∂μ)≤16*(d:ℝ)*D := by
  let T := bins d m
  have one (v i) : (∑w∈T,X w v i)^2≤4*∑w∈T,(geometric w)⁻¹*(X w v i)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun w=>Real.sqrt (geometric w)) (fun w=>X w v i/Real.sqrt (geometric w))
    simp_rw [show ∀w,Real.sqrt (geometric w)*(X w v i/Real.sqrt (geometric w))=X w v i by intro w;field_simp [(Real.sqrt_pos.mpr (geometric_pos w)).ne'],
      div_pow,Real.sq_sqrt (geometric_pos _).le,div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (geometric_sum d m) (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (geometric_pos _).le) (sq_nonneg _)))
  have pt v : (∑i,Y v i)^2≤ (4*(d:ℝ))*(∑w∈T,(geometric w)⁻¹*∑i,(X w v i)^2) := by
    have hF : (∑i,Y v i)^2≤(d:ℝ)*∑i,(Y v i)^2 := by simpa only [Finset.card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => Y v i))
    apply hF.trans
    simp_rw [hS]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => one v i)) (Nat.cast_nonneg d)).trans_eq
    rw [←Finset.mul_sum,Finset.sum_comm];simp_rw [←Finset.mul_sum];ring
  have int w := (integrable_finsetSum Finset.univ (fun i _ => hI w i)).const_mul ((geometric w)⁻¹)
  apply (integral_mono_of_nonneg (ae_of_all μ (fun _ => sq_nonneg _))
    ((integrable_finsetSum T (fun w _ => int w)).const_mul (4*(d:ℝ))) (ae_of_all μ pt)).trans
  rw [integral_const_mul,integral_finsetSum T (fun w _ => int w)]
  simp_rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hI _ i)]
  have term (w) : (geometric w)⁻¹*(∑i,∫v,(X w v i)^2 ∂μ)≤ D*geometric w := by
    have hp : (1/16:ℝ)^(w.1+w.2)≤ geometric w^2 := by
      rw [geometric,←pow_mul,mul_comm (w.1+w.2) 2,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    apply (mul_le_mul_of_nonneg_left (hb w) (inv_nonneg.mpr (geometric_pos w).le)).trans
    calc _ ≤ (geometric w)⁻¹*(D*(geometric w)^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hD) (inv_nonneg.mpr (geometric_pos w).le)
         _ = _ := by field_simp [(geometric_pos w).ne']
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => term w)) (by positivity : 0≤4*(d:ℝ))).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geometric_sum d m) hD) (by positivity : 0≤4*(d:ℝ))).trans_eq (by ring)

/-- Across all row-repeat counts and all column-repeat counts of at least three,
the signed contraction sum whose marked rows stay visible has trace second moment O(d). -/
theorem calibrated_visible_contraction_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ 3≤ circleRepeats z.2.2) →
      (∫v,(∑i,diagonalContractionSector f a P MarkedRowsVisible v i)^2 ∂gaussianSample d (m d))≤ C*(d:ℝ) := by
  obtain ⟨C,hC,H⟩ := calibrated_visible_bin hε hu hs fam
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [H] with d HD f a P ha hp
  let T := bins d (m d)
  let Q := fun (w : ℕ × ℕ) (z : PairRecord f d (m d)) => P z ∧ rowRepeats z.2.2=w.1+1 ∧ circleRepeats z.2.2=w.2+1
  let X := fun w => diagonalContractionSector f a (Q w) MarkedRowsVisible
  let Y := diagonalContractionSector f a P MarkedRowsVisible
  have hI w i := ((diagonalContractionSector_poly f a (Q w) MarkedRowsVisible i).pow 2).integrable
  have sum v i : Y v i=∑w∈T,X w v i := by
    simp only [Y,X,diagonalContractionSector,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : ((P p.1 ∧ p.1.source=i ∧ p.1.target=i) ∧ ValidCellContractions p.1 (mkCount p.2)) ∧ MarkedRowsVisible p.1 (mkCount p.2)
    · obtain ⟨hr,hk⟩ := hp _ hh.1.1.1
      let w := (rowRepeats p.1.2.2-1,circleRepeats p.1.2.2-1)
      have hw : w∈T := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := rowRepeats_le_samples p.1;dsimp [w];omega),
        Finset.mem_range.mpr (by have := circleRepeats_lt_dim p.1;dsimp [w];omega)⟩
      rw [ite_eq_left hh,Finset.sum_eq_single_of_mem w hw]
      · exact (ite_eq_left ⟨⟨⟨⟨hh.1.1.1,by dsimp [w];omega,by dsimp [w];omega⟩,hh.1.1.2⟩,hh.1.2⟩,hh.2⟩).symm
      · intro b _ hn
        apply ite_eq_right
        rintro ⟨⟨⟨⟨_,h₁,h₂⟩,_⟩,_⟩,_⟩
        exact hn (Prod.ext (by dsimp [w];omega) (by dsimp [w];omega))
    · rw [ite_eq_right hh]
      exact (Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hh ⟨⟨⟨h.1.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩)).symm
  have hbin w : (∑i,∫v,(X w v i)^2 ∂gaussianSample d (m d))≤ C*(1/16:ℝ)^(w.1+w.2) := by
    by_cases hk : 2≤ w.2
    · exact HD w.1 w.2 a (Q w) hk ha (fun _ h => h.2)
    · have empty : ∀z,¬Q w z := by intro z hz;have := (hp _ hz.1).2;have := hz.2.2;omega
      simp [X,diagonalContractionSector,empty];positivity
  exact (trace_second_of_visible_bins (gaussianSample d (m d)) C hC Y X hI sum hbin).trans_eq (by ring)

/-- The sole remaining higher trace at three or more additional columns is the signed sum of masks erasing an entire marked row. -/
theorem calibrated_higher_trace_sub_erased_rows {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ 3≤ circleRepeats z.2.2) →
      (∫v,((∑i,diagonalHigherSector f a P v i) - ∑i,diagonalContractionSector f a P (fun z K => ¬MarkedRowsVisible z K) v i)^2 ∂gaussianSample d (m d))≤ C*(d:ℝ) := by
  obtain ⟨C,hC,hpair⟩ := calibrated_visible_contraction_trace_second hε hu hs fam
  obtain ⟨L,hL,hlead⟩ := calibrated_occupied_leading_energy hε hu hs fam
  obtain ⟨M,hM,hone⟩ := calibrated_single_occupied_energy hε hu hs fam
  refine ⟨3*(C+L+M),by positivity,?_⟩
  filter_upwards [hpair,hlead,hone,eventually_ge_atTop 1] with d h₁ h₂ h₃ hd f a P ha hp
  let μ := gaussianSample d (m d)
  let A := fun v : Fin (m d) → Fin d → ℝ => ∑i,diagonalContractionSector f a P MarkedRowsVisible v i
  let erased := fun v : Fin (m d) → Fin d → ℝ => ∑i,diagonalContractionSector f a P (fun z K => ¬MarkedRowsVisible z K) v i
  let B := occupiedLeadingSector f a P
  let E := singleOccupiedSector f a P
  let Y := fun v : Fin (m d) → Fin d → ℝ => (∑i,diagonalHigherSector f a P v i)-erased v
  have split (v) : (pairSector f a P v).trace=A v+erased v := by
    change (∑i,pairSector f a P v i i)=_
    simp_rw [diagonalContractionSector_partition f a P MarkedRowsVisible v,Finset.sum_add_distrib]
    rfl
  have bound (v) : (Y v)^2≤3*((A v)^2+(d:ℝ)*frobInner (B v) (B v)+(d:ℝ)*frobInner (E v) (E v)) := by
    change ((∑i,diagonalHigherSector f a P v i)-erased v)^2≤_
    rw [diagonal_higher_from_pair,split]
    have h := trace_sq_le_dim_frob (B v)
    have g := trace_sq_le_dim_frob (E v)
    change (A v+erased v-(B v).trace-(E v).trace-erased v)^2≤_
    nlinarith only [h,g,sq_nonneg (A v+(B v).trace),sq_nonneg (A v+(E v).trace),sq_nonneg ((B v).trace-(E v).trace)]
  have ai : Integrable (fun v => A v^2) μ := ((IsPolyFn.sum Finset.univ
    (fun i _ => diagonalContractionSector_poly f a P MarkedRowsVisible i)).pow 2).integrable
  have bi := (frob_poly_int (leading_poly f a P)).const_mul (d:ℝ)
  have ei := (frob_poly_int (single_occupied_poly f a P)).const_mul (d:ℝ)
  have hr (z) (hz : P z) : 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2 :=
    ⟨(hp z hz).1,lt_of_lt_of_le (by decide : 0<3) (hp z hz).2⟩
  apply (integral_mono_of_nonneg (ae_of_all μ (fun v => sq_nonneg (Y v))) (((ai.add bi).add ei).const_mul 3) (ae_of_all μ bound)).trans
  rw [integral_const_mul]
  change 3*(∫v, (A v^2+(d:ℝ)*frobInner (B v) (B v))+(d:ℝ)*frobInner (E v) (E v) ∂μ)≤_
  rw [integral_add (f:=fun v => A v^2+(d:ℝ)*frobInner (B v) (B v)) (g:=fun v => (d:ℝ)*frobInner (E v) (E v)) (ai.add bi) ei]
  rw [integral_add (f:=fun v => A v^2) (g:=fun v => (d:ℝ)*frobInner (B v) (B v)) ai bi,integral_const_mul,integral_const_mul]
  have hB := h₂ a P ha hr
  have hE := h₃ a P ha hr
  have hA := h₁ a P ha hp
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have l : (∫v,frobInner (B v) (B v) ∂μ)≤ L := hB.trans (div_le_self hL (one_le_pow₀ hd1))
  have e : (∫v,frobInner (E v) (E v) ∂μ)≤ M := hE.trans (div_le_self hM hd1)
  change (∫v,A v^2 ∂μ)≤ C*d at hA
  nlinarith only [hA,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d),mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d)]

end EllipsoidFitting.Roadmap.FirstFluctuation
