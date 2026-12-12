import roadmap.critical_occupied_diagonal
import Mathlib.Data.Fintype.Sigma

/-! # Two extra shared columns on the collision diagonal -/
open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T shared_card from roadmap.critical_nonback_geometry
open private diagonal_shared_pair from roadmap.critical_occupied_diagonal
open private target_ne_glue from roadmap.critical_glue_block_projection
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private naturals weighted_inner weighted_fourier_sum from roadmap.critical_occupied_leading_energy
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def contractionCoeff (d : ℕ) (a b k : Fin 3) : ℝ :=
  if k=0 then 1 else if k=1 then (a.val:ℝ)*b.val/d else if a=2 ∧ b=2 then 2*(1/(d:ℝ))^2 else 0

private theorem cell_expansion (d : ℕ) (a b : Fin 3) (x : ℝ) :
    (sampleHermite d a.val).eval x*(sampleHermite d b.val).eval x =
      ∑ k : Fin 3,contractionCoeff d a b k*(sampleHermite d (a.val+b.val-2*k.val)).eval x := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> norm_num [contractionCoeff,sampleHermite] <;> ring

private theorem contraction_invalid (d : ℕ) (a b k : Fin 3) (hk : ¬(k.val≤ a.val ∧ k.val≤ b.val)) :
    contractionCoeff d a b k=0 := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> norm_num [contractionCoeff] at *

private abbrev Marks (m d : ℕ) := Fin m × Fin d → Fin 3
private def mkCount (k : Marks m d) (s : Fin m) (c : Fin d) := (k (s,c)).val
private noncomputable def mkCoeff (z : PairRecord f d m) (k : Marks m d) : ℝ :=
  ∏ p : Fin m × Fin d,contractionCoeff d (leftF z p.1 p.2) (rightF z p.1 p.2) (k p)
private noncomputable def mkMode (z : PairRecord f d m) (k : Marks m d) := remainingOccupiedIndex z (mkCount k)

private theorem labeled_wick_expansion (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) :
    z.2.2.weight v=∑ k∈Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k)),
      mkCoeff z k*basis (naturals (mkMode z k)) v := by
  let G := fun p : Fin m × Fin d => leftF z p.1 p.2
  let H := fun p : Fin m × Fin d => rightF z p.1 p.2
  let L := fun (p : Fin m × Fin d) (k : Fin 3) => contractionCoeff d (G p) (H p) k *
    (sampleHermite d ((G p).val+(H p).val-2*k.val)).eval (v p.1 p.2)
  have he : z.2.2.weight v=coordinateHermite (leftF z) v*coordinateHermite (rightF z) v := by
    unfold PairLabeling.weight
    rw [(Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _),
        (Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _)]
  have hex : z.2.2.weight v=∏p : Fin m × Fin d,∑ k : Fin 3,L p k := by
    rw [he,coordinateHermite,coordinateHermite,←Finset.prod_mul_distrib]
    simp_rw [←Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun c _ => cell_expansion ..
  rw [hex,Fintype.prod_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : ValidCellContractions z (mkCount k)
  · rw [ite_eq_left h]
    dsimp only [L]
    rw [Finset.prod_mul_distrib]
    apply congrArg (_ * ·)
    exact Fintype.prod_prod_type (f:=fun p : Fin m × Fin d =>
      (sampleHermite d (mkMode z k p.1 p.2).val).eval (v p.1 p.2))
  · rw [ite_eq_right h]
    unfold ValidCellContractions at h
    push Not at h
    obtain ⟨s,c,hc⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (s,c))
    have hbad : ¬((k (s,c)).val≤(G (s,c)).val ∧ (k (s,c)).val≤(H (s,c)).val) := by
      exact fun hh => (not_lt_of_ge hh.2) (hc hh.1)
    simp [L,contraction_invalid d _ _ _ hbad]

private theorem mkMode_inj (z : PairRecord f d m) {k l : Marks m d}
    (hk : ValidCellContractions z (mkCount k)) (hl : ValidCellContractions z (mkCount l))
    (he : mkMode z k=mkMode z l) : k=l := by
  funext p
  apply Fin.ext
  have h := congrArg Fin.val (congrFun (congrFun he p.1) p.2)
  have h₁ := occupied_cell_balance z hk p.1 p.2
  have h₂ := occupied_cell_balance z hl p.1 p.2
  change (remainingOccupiedIndex z (mkCount k) p.1 p.2).val=(remainingOccupiedIndex z (mkCount l) p.1 p.2).val at h
  change _+2*(k (p.1,p.2)).val=_ at h₁
  change _+2*(l (p.1,p.2)).val=_ at h₂
  rw [Prod.mk.eta] at h₁ h₂
  omega

private theorem labeled_wick_parseval (z : PairRecord f d m) :
    (∫v,z.2.2.weight v^2 ∂gaussianSample d m) =
      ∑ k∈Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k)),
        (mkCoeff z k)^2*mass (naturals (mkMode z k)) := by
  let E := Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k))
  simp_rw [labeled_wick_expansion z]
  change (∫v,(∑k∈E,mkCoeff z k*basis (naturals (mkMode z k)) v)^2 ∂gaussianSample d m)=_
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · simp_rw [weighted_inner]
      rw [Finset.sum_eq_single_of_mem k hk,ite_eq_left rfl]
      intro l hl hne
      exact ite_eq_right (fun h => hne (mkMode_inj z (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hk).2 h))
    · intro l _
      exact (((basis_poly _).smul _).mul ((basis_poly _).smul _)).integrable
  · intro k _
    exact integrable_finsetSum E fun l _ => (((basis_poly _).smul _).mul ((basis_poly _).smul _)).integrable

private theorem slot_representation {Q : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℕ) (h : (∑i,a i)≤ Q) :
    ∃ code : Fin Q → Option ι,∀i,a i=(Finset.univ.filter (fun j => code j=some i)).card := by
  classical
  let Slot := Σ i,Fin (a i)
  have hc : Fintype.card Slot≤ Q := by simpa only [Slot,Fintype.card_sigma,Fintype.card_fin] using h
  let e := (Fintype.equivFin Slot).toEmbedding.trans (Fin.castLEEmb hc)
  let code := fun j => if hj : j∈Set.range e then some (Classical.choose hj).1 else none
  have get (s : Slot) : code (e s)=some s.1 := by
    have hh : e s∈Set.range e := Set.mem_range_self _
    simp only [code,dite_eq_left hh,e.injective (Classical.choose_spec hh)]
  refine ⟨code,fun i => ?_⟩
  let f := fun u : Fin (a i) => e ⟨i,u⟩
  have hI : Function.Injective f := fun x y h => by
    have heq : (⟨i,x⟩ : Slot)=⟨i,y⟩ := e.injective h
    exact (sigma_mk_injective (β:=fun j : ι => Fin (a j)) (i:=i)) heq
  have hn : Finset.univ.filter (fun j => code j=some i)=Finset.univ.image f := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hj
      by_cases hx : j∈Set.range e
      · obtain ⟨s,rfl⟩ := hx
        rw [get] at hj
        obtain ⟨k,u⟩ := s
        have hi : k=i := Option.some.inj hj
        subst k
        exact ⟨u,rfl⟩
      · have hnone : code j=none := dite_eq_right hx
        rw [hnone] at hj
        cases hj
    · rintro ⟨u,rfl⟩
      exact get ⟨i,u⟩
  rw [hn,Finset.card_image_of_injective _ hI,Finset.card_univ,Fintype.card_fin]

private theorem serializable {ι ν : Type*} [Fintype ι] [Fintype ν]
    (e : ι ↪ ν) (a : ν → ℕ) (h : (∑ p,a p)≤4) (hs : ∀p,a p≠0 → p∈Set.range e) :
    ∃ code : Fin 4 → Option ι,∀p,a p=(Finset.univ.filter (fun t => (code t).map e=some p)).card := by
  classical
  have hl : (∑i,a (e i))≤∑p,a p := by
    rw [←Finset.sum_image (f:=a) (g:=e) (s:=Finset.univ) (fun _ _ _ _ h => e.injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨code,hcode⟩ := slot_representation (fun i => a (e i)) (hl.trans h)
  refine ⟨code,fun p => ?_⟩
  by_cases hp : p∈Set.range e
  · obtain ⟨i,rfl⟩ := hp
    rw [hcode i]
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : code t <;> simp [e.injective.eq_iff]
  · have hzero : a p=0 := by by_contra hn; exact hp (hs p hn)
    rw [hzero,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro t _
    cases h : code t with
    | none => simp
    | some i => exact fun he => hp ⟨i,Option.some.inj he⟩

private theorem diagonal_three_columns (z : PairRecord f d m) (he : z.source=z.target)
    (hk : circleRepeats z.2.2=2) : ∃ j : Fin d,j≠z.source ∧ j≠z.glue ∧
      ∀c,c∈sharedCols z ↔ c=z.source ∨ c=z.glue ∨ c=j := by
  let D : Finset (Fin d) := {z.source,z.glue}
  have hD : D⊆sharedCols z := diagonal_shared_pair z he
  have hn : z.source≠z.glue := he ▸ target_ne_glue z
  have hdiff : ((sharedCols z)\D).card=1 := by rw [Finset.card_sdiff_of_subset hD,shared_card,hk]; simp [D,hn]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hdiff
  have hin : j∈sharedCols z ∧ j∉D := Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self _)
  have hn' : j≠z.source ∧ j≠z.glue := by simpa only [D,Finset.mem_insert,Finset.mem_singleton,not_or] using hin.2
  refine ⟨j,hn'.1,hn'.2,fun c => ⟨fun hc => ?_,?_⟩⟩
  · by_cases hb : c∈D
    · rcases (show c=z.source ∨ c=z.glue by simpa only [D,Finset.mem_insert,Finset.mem_singleton] using hb) with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have H := Finset.mem_sdiff.mpr ⟨hc,hb⟩
      rw [hj,Finset.mem_singleton] at H
      exact Or.inr (Or.inr H)
  · rintro (rfl|rfl|rfl)
    · exact hD (Finset.mem_insert_self ..)
    · exact hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact hin.1

private noncomputable def visibleRows (F : Fin m → Fin d → Fin 5) :=
  Finset.univ.filter (fun r => ∃c,F r c≠0)

private def threeColumns (i g j : Fin d) : Fin 3 → Fin d := ![i,g,j]

private def siteLabel (V : Finset (Fin m)) (i g j : Fin d) (x : V × Fin 3) : Fin m × Fin d :=
  (x.1.val,threeColumns i g j x.2)

private theorem site_injective (V : Finset (Fin m)) (i g j : Fin d) (hig : i≠g) (hji : j≠i) (hjg : j≠g) :
    Function.Injective (siteLabel V i g j) := by
  have h3 : Function.Injective (threeColumns i g j) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [threeColumns]
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (h3 (congrArg Prod.snd h))

private theorem visible_card (z : PairRecord f d m) (k : Marks m d) :
    (visibleRows (mkMode z k)).card≤ z.1.val.cost+z.2.1.val.cost := by
  apply (Finset.card_le_card (show visibleRows (mkMode z k)⊆z.2.2.sampleLabels by
    intro r hr
    obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hr).2
    by_contra hs
    have hl : r∉Set.range z.2.2.leftSquare := by
      rintro ⟨a,rfl⟩;exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hR : r∉Set.range z.2.2.rightSquare := by
      rintro ⟨a,rfl⟩;exact hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    apply hc
    apply Fin.ext
    have hzL : leftF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hl _
    have hzR : rightF z r c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hR _
    simp [mkMode,remainingOccupiedIndex,occupiedLeadingIndex,hzL,hzR])).trans
  simpa only [FramedShape.toShape_squares,FramedShape.join,Cactus.encode_squares] using z.2.2.sampleLabels_card_le

private theorem two_extra_site_codes (z : PairRecord f d m) (k : Marks m d) (i : Fin d)
    (hi : z.source=i) (he : z.source=z.target) (hn : ¬z.2.2.Backtracks)
    (hk : circleRepeats z.2.2=2) (hK : ValidCellContractions z (mkCount k))
    (F : Fin m → Fin d → Fin 5) (hF : mkMode z k=F) :
    ∃ (g j : Fin d) (code : Fin 4 → Option (visibleRows F × Fin 3)),∀ p,
      (k p).val=(Finset.univ.filter (fun s => (code s).map (siteLabel (visibleRows F) i g j)=some p)).card := by
  subst i
  obtain ⟨j,hjs,hjg,cols⟩ := diagonal_three_columns z he hk
  let e : visibleRows F × Fin 3 ↪ Fin m × Fin d :=
    ⟨siteLabel _ z.source z.glue j,site_injective _ _ _ _ (he ▸ target_ne_glue z) hjs hjg⟩
  have htot := diagonal_wickPairCount_le z he hK
  rw [hk] at htot
  have hall : (∑p : Fin m × Fin d,(k p).val)≤4 := by
    simpa only [wickPairCount,mkCount,Fintype.sum_prod_type] using htot
  have hs (p : Fin m × Fin d) (hp : (k p).val≠0) : p∈Set.range e := by
    have hp' : 0< mkCount k p.1 p.2 := Nat.pos_of_ne_zero hp
    have hv := diagonal_two_extra_marked_visible z he hn hk hK hp'
    have hv' : p.1∈visibleRows F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←hF];exact hv⟩
    have hc : p.2∈sharedCols z := (mem_shared z _).mpr ⟨by
      by_contra h
      have hz : leftF z p.1 p.2=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h
      have H := (hK p.1 p.2).1; rw [hz] at H; exact (Nat.not_succ_le_zero _) (hp'.trans_le H),by
      by_contra h
      have hz : rightF z p.1 p.2=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ h
      have H := (hK p.1 p.2).2; rw [hz] at H; exact (Nat.not_succ_le_zero _) (hp'.trans_le H)⟩
    rcases (cols p.2).mp hc with h|h|h
    · exact ⟨(⟨p.1,hv'⟩,0),Prod.ext rfl h.symm⟩
    · exact ⟨(⟨p.1,hv'⟩,1),Prod.ext rfl h.symm⟩
    · exact ⟨(⟨p.1,hv'⟩,2),Prod.ext rfl h.symm⟩
  obtain ⟨code,hcode⟩ := serializable e (fun p => (k p).val) hall hs
  refine ⟨z.glue,j,code,fun p => (hcode p).trans ?_⟩
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

private theorem two_extra_weighted_fiber (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀ t∈f.support,t.cost≤ S) (P : PairRecord f d m → Prop) (h : ℕ)
    (hP : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=2 ∧ ¬z.2.2.Backtracks)
    (i : Fin d) (F : Fin m → Fin d → Fin 5) :
    let E := Finset.univ.filter (fun w : PairRecord f d m × Marks m d =>
      ((P w.1 ∧ w.1.source=i ∧ w.1.target=i) ∧ ValidCellContractions w.1 (mkCount w.2)) ∧ mkMode w.1 w.2=F)
    (∑w∈E,orbitPrice w.1.1.val*orbitPrice w.1.2.1.val) ≤
      ((d:ℝ)^2*(6*(S:ℝ)+1)^4)*((3:ℝ)^(8*h)*32*2^20) := by
  classical
  intro E
  let V := visibleRows F
  let Tag := (Fin d × Fin d) × (Fin 4 → Option (V × Fin 3))
  let wt := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let B := (3:ℝ)^(8*h)*32*2^20
  let W := fun w : E => wt w.val.1
  have incl (w : E) := (Finset.mem_filter.mp w.property).2
  have codes (w : E) : ∃ t : Tag,∀ p,(w.val.2 p).val=(Finset.univ.filter
      (fun n => (t.2 n).map (siteLabel V i t.1.1 t.1.2)=some p)).card := by
    obtain ⟨⟨⟨hp,hl,hr⟩,hK⟩,hF⟩ := incl w
    obtain ⟨g,j,c,hc⟩ := two_extra_site_codes w.val.1 _ i hl (hl.trans hr.symm) (hP _ hp).2.2 (hP _ hp).2.1 hK F hF
    exact ⟨((g,j),c),hc⟩
  let tag (w : E) := Classical.choose (codes w)
  have tag_eq (x y : E) (he : tag x=tag y) : x.val.2=y.val.2 := by
    funext p; apply Fin.ext
    have X : (x.val.2 p).val=_ := Classical.choose_spec (codes x) p
    have Y : (y.val.2 p).val=_ := Classical.choose_spec (codes y) p
    change _=(Finset.univ.filter (fun n => ((tag x).2 n).map (siteLabel V i (tag x).1.1 (tag x).1.2)=some p)).card at X
    rw [he] at X
    exact X.trans Y.symm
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
        (occupied_leading_orbit_fiber f hf P h 2 (fun z hz => ⟨(hP z hz).1,(hP z hz).2.1⟩) i i G)
    · change (∑w∈D,W w)≤ B
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]; dsimp [B]; positivity
  by_cases hE : E.Nonempty
  · obtain ⟨x,hx⟩ := hE
    have he := (incl ⟨x,hx⟩).2
    have hsV : V.card≤2*S := by
      have H := visible_card x.1 x.2
      rw [he] at H
      have h₁ := hS _ x.1.1.property
      have h₂ := hS _ x.1.2.1.property
      change (visibleRows F).card≤2*S
      omega
    have ht : Fintype.card Tag≤ d^2*(6*S+1)^4 := by
      simp only [Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_coe]
      rw [pow_two d]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega
    rw [←Finset.sum_coe_sort E]
    change (∑w : E,W w)≤_ * B
    rw [←Finset.sum_fiberwise Finset.univ tag]
    apply (Finset.sum_le_sum (fun t _ => slice t)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
    exact_mod_cast ht
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE,Finset.sum_empty]
    positivity

private theorem third_column_price {A d S : ℝ} (hd : 0< d) (hS : 0≤ S) (hA : 1≤ A)
    (h : (4*S+1)^2/d≤ A*d^(-(2/3):ℝ)) : (6*S+1)^4*((4*S+1)^2/d)≤16*A^3 := by
  have hX : (4*S+1)^2≤ A*d^(1/3:ℝ) := by
    have hh := (div_le_iff₀ hd).mp h
    rwa [mul_assoc,show d^(-(2/3):ℝ)*d=d^(1/3:ℝ) by
      calc _=d^(-(2/3):ℝ)*d^((1:ℝ)) := by rw [Real.rpow_one]
           _=d^(1/3:ℝ) := by rw [←Real.rpow_add hd]; congr 1; norm_num] at hh
  have h₁ := pow_le_pow_left₀ (by positivity : 0≤6*S+1) (show 6*S+1≤2*(4*S+1) by linarith) 4
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) hX 3
  have hz : (d^(1/3:ℝ))^3=d := by rw [←Real.rpow_mul_natCast hd.le];norm_num
  rw [mul_pow,hz] at h₂
  calc _= ((6*S+1)^4*(4*S+1)^2)/d := by ring
       _≤ ((2*(4*S+1))^4*(4*S+1)^2)/d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) hd.le
       _=16*((4*S+1)^2)^3/d := by ring
       _≤16*(A^3*d)/d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hd.le
       _=16*A^3 := by field_simp

private theorem calibrated_two_extra_price {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=2) →
      ((d:ℝ)^2*(6*(S:ℝ)+1)^4)*((3:ℝ)^(8*(h+1))*32*2^20)*
        (∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
          ∑ L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d (m d) else 0) ≤ C*(1/16:ℝ)^h := by
  obtain ⟨A,hA,hprices⟩ := witness_pair_prices hε hu fam
  have ht : Tendsto (fun d : ℕ => A*(d:ℝ)^(-(5/3):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=A)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨(3^8*32*2^20)*(625*9*8)*(16*A^3)*(300000000:ℝ)^2,by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,hprices,
    ht.eventually_le_const (by norm_num : (0:ℝ)<1/(16*3^8))] with d ⟨hd,hm,_,_,_,hM⟩ hsample hprice hAs S f h a P ha hp
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ)< m d := by exact_mod_cast hd.trans_le hm
  have hg : 0≤γ := by dsimp [γ,aspect];positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  let J := (6*(S:ℝ)+1)^4
  have hJ : 0< J := by dsimp [J];positivity
  let X := 16*A^3
  let T := (1/(16*3^8):ℝ)^h
  let U := 625*9/((m d:ℝ)*d)*(T*(X/J))
  have he := occupied_weighted_self_energy_of_price hd (hd.trans_le hm) (by dsimp [γ,aspect];positivity : 0≤γ)
    (by dsimp [γ,aspect];ring) f a ha P hp (U:=U) (fun t w => by
      let W := (t.val.cost:ℝ)*w.val.cost
      have ht : (t.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ t.property
      have hw : (w.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ w.property
      have hW : W≤(S:ℝ)^2 := by simpa only [W,pow_two] using mul_le_mul ht hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hW0 : 0≤ W := by dsimp [W];positivity
      have hR : 625*W/(m d:ℝ)≤1/(16*3^8) := (show 625*W/(m d:ℝ)≤625*(2*(S:ℝ))^2/(m d:ℝ) by
        apply div_le_div_of_nonneg_right _ hm0.le;nlinarith only [hW,sq_nonneg (S:ℝ)]).trans (hprice.1.trans hAs)
      have hC : 9*W/(d:ℝ)≤ X/J := by
        apply (le_div_iff₀ hJ).mpr
        rw [mul_comm]
        apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (show 9*W≤(4*(S:ℝ)+1)^2 by
          nlinarith only [hW,sq_nonneg (S:ℝ),(Nat.cast_nonneg S : (0:ℝ)≤ S)]) hd0.le) hJ.le).trans
        exact third_column_price hd0 (Nat.cast_nonneg _) hA hprice.2
      have hx := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤625*W/(m d:ℝ)) hR h) hC
        (by positivity : 0≤9*W/(d:ℝ)) (by positivity)
      calc _=(625*W/(m d:ℝ))^h*(9*W/(d:ℝ))*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := by dsimp only [W]; rw [pow_succ];ring
           _≤(T*(X/J))*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := mul_le_mul_of_nonneg_right hx (by positivity)
           _=_ := by dsimp only [U,W];ring)
  have hm' : 1/(m d:ℝ)≤8/(d:ℝ)^2 := (div_le_div_iff₀ hm0 (sq_pos_of_pos hd0)).mpr (by linarith only [hsample])
  have hM' : M^2≤(300000000:ℝ)^2 := pow_le_pow_left₀ hM0 hM 2
  have hpow : (3:ℝ)^(8*(h+1))*T=3^8*(1/16:ℝ)^h := by
    rw [show 8*(h+1)=8*h+8 by omega,pow_add,pow_mul]
    change _*((1/(16*3^8):ℝ)^h)=_
    calc _=3^8*(((3^8:ℝ)*(1/(16*3^8)))^h) := by rw [mul_pow];ring
         _=_ := by norm_num
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤((d:ℝ)^2*(6*(S:ℝ)+1)^4)*(3^(8*(h+1))*32*2^20))).trans
  calc _=(3^8*32*2^20)*(625*9)*X*((d:ℝ)^2*(1/(m d:ℝ)))*M^2*(1/16:ℝ)^h := by
         change ((d:ℝ)^2*J)*(3^(8*(h+1))*32*2^20)*((d:ℝ)*U*M^2)=_
         calc _=(3^(8*(h+1))*T)*(32*2^20)*(625*9)*X*((d:ℝ)^2*(1/(m d:ℝ)))*M^2 := by
                dsimp only [U];field_simp [hJ.ne',hd0.ne',hm0.ne'] <;> ring
              _=_ := by rw [hpow];ring
       _≤(3^8*32*2^20)*(625*9)*X*((d:ℝ)^2*(8/(d:ℝ)^2))*(300000000:ℝ)^2*(1/16:ℝ)^h := by gcongr
       _=((3:ℝ)^8*32*2^20)*(625*9*8)*(16*A^3)*(300000000:ℝ)^2*(1/16:ℝ)^h := by
         have hd8 : (d:ℝ)^2*(8/(d:ℝ)^2)=8 := by field_simp
         rw [hd8]
         change _*(16*A^3)*8*_^2*(1/16:ℝ)^h=_
         ring

private theorem diagonal_two_extra_entry (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    {S : ℕ} (hS : ∀t∈f.support,t.cost≤ S) (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (h : ℕ)
    (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=2 ∧ ¬z.2.2.Backtracks) (i : Fin d) :
    (∫v,(pairSector f a P v i i)^2 ∂gaussianSample d m) ≤ ((d:ℝ)^2*(6*(S:ℝ)+1)^4)*((3:ℝ)^(8*h)*32*2^20)*
      ∑z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then
        (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let I := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=i
  let E := Finset.univ.filter (fun w : PairRecord f d m × Marks m d => I w.1 ∧ ValidCellContractions w.1 (mkCount w.2))
  let mode := fun w : PairRecord f d m × Marks m d => mkMode w.1 w.2
  let R := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  let B := ((d:ℝ)^2*(6*(S:ℝ)+1)^4)*((3:ℝ)^(8*h)*32*2^20)
  have hR (z) : 0< R z := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hc (F) : (∑w∈E.filter (fun w=>mode w=F),R w.1)≤ B := by
    have H := two_extra_weighted_fiber f hf hS P h hp i F
    apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun w : PairRecord f d m × Marks m d => R w.1) _ (fun _ _ _ => (hR _).le)).trans H
    intro w hw
    simpa only [I,E,mode,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  have hF := weighted_fourier_sum E mode (fun w=>A w.1*mkCoeff w.1 w.2) (fun w=>R w.1) (fun w=>hR _) hc
  have hw (v) : pairSector f a P v i i=∑w∈E,(A w.1*mkCoeff w.1 w.2)*basis (naturals (mode w)) v := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hi : I z
    · rw [ite_eq_left hi,labeled_wick_expansion,Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : ValidCellContractions z (mkCount k) <;> simp [hi,hk,A,mode,mul_assoc]
    · have hn : ¬(P z ∧ z.source=i ∧ z.target=i) := hi
      simp [hi,hn]
  simp_rw [hw]
  apply hF.trans_eq
  apply congrArg (B*·)
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hi : I z
  · rw [ite_eq_left hi,labeled_wick_parseval,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ValidCellContractions z (mkCount k) <;> simp [hi,hk,A,R,mode] <;> ring
  · have hn : ¬(P z ∧ z.source=i ∧ z.target=i) := hi
    simp [hi,hn]

private theorem sum_diagonal_mask {P : PairRecord f d m → Prop} (a : f.support → f.support → ℝ) (B : ℝ) (hB : 0≤ B)
    (X : (Fin m → Fin d → ℝ) → Fin d → ℝ)
    (h : ∀i,(∫v,(X v i)^2 ∂gaussianSample d m)≤ B*∑z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then
      (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0) :
    (∑i,∫v,(X v i)^2 ∂gaussianSample d m)≤ B*(∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
      ∑L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let W := fun z : PairRecord f d m => (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*
    (∫v,z.2.2.weight v^2 ∂gaussianSample d m)
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  change (∑i,B*∑z : PairRecord f d m,if P z ∧ z.source=i ∧ z.target=i then W z else 0)≤ B*_
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hB
  have H (z : PairRecord f d m) : (∑i,if P z ∧ z.source=i ∧ z.target=i then W z else 0)≤
      if P z then W z else 0 := by
    by_cases hz : P z
    · rw [ite_eq_left hz,Finset.sum_eq_single_of_mem z.source (Finset.mem_univ _)]
      · split
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos (orbitPrice_pos _) (orbitPrice_pos _)).le)
            (integral_nonneg (fun _ => sq_nonneg _))
      · intro i _ hi
        exact ite_eq_right (fun hh => hi hh.2.1.symm)
    · simp [hz]
  apply (Finset.sum_le_sum (fun z _ => H z)).trans_eq
  rw [Fintype.sum_sigma];apply Finset.sum_congr rfl;intro t _
  rw [Fintype.sum_sigma];apply Finset.sum_congr rfl;intro u _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro L _
  dsimp only [W];split_ifs <;> simp

/-- With two additional shared columns and `h+1` shared rows, the actual signed
nonbacktracking diagonal has squared norm `O(16⁻ʰ)` across the full tree cutoff. -/
theorem calibrated_diagonal_two_extra_bin {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (h : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=2 ∧ ¬z.2.2.Backtracks) →
      (∑i,∫v,(pairSector f a P v i i)^2 ∂gaussianSample d (m d))≤ C*(1/16:ℝ)^h := by
  obtain ⟨C,hC,H⟩ := calibrated_two_extra_price hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d hd ⟨_,_,hb,_⟩ f h a P ha hp
  let S := (witness hε hu).size d
  have he := diagonal_two_extra_entry (S:=S) f (retained_support_proper _ _ _ _ hb) (retained_support_cost _ _ _ _) a P (h+1) hp
  exact (sum_diagonal_mask (P:=P) a _ (by positivity) (fun v i => pairSector f a P v i i) he).trans
    (hd h a P ha (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1⟩))

open private trace_second_of_row_bins from roadmap.critical_occupied_diagonal
open private pairSector_poly from roadmap.critical_nonback_geometry

/-- Across the full tree-cost cutoff and all positive row-repeat counts, the signed two-extra-column nonbacktracking trace has second moment at most a constant times the dimension. -/
theorem calibrated_diagonal_two_extra_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ circleRepeats z.2.2=2 ∧ ¬z.2.2.Backtracks) →
      (∫v,(∑i,pairSector f a P v i i)^2 ∂gaussianSample d (m d))≤ C*(d:ℝ) := by
  obtain ⟨C,hC,hbin⟩ := calibrated_diagonal_two_extra_bin hε hu hs fam
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hbin,eventually_ge_atTop 1] with d hd hd₁ f a P ha hp
  let μ := gaussianSample d (m d)
  let T := Finset.range (m d+1)
  let Q := fun j (z : PairRecord f d (m d)) => P z ∧ rowRepeats z.2.2=j+1
  let X := fun j (v : Fin (m d) → Fin d → ℝ) i => pairSector f a (Q j) v i i
  have hI j i : Integrable (fun v => (X j v i)^2) μ :=
    ((pairSector_poly f a (Q j) i i).pow 2).integrable
  have hsum v i : pairSector f a P v i i=∑ j∈T,X j v i := by
    dsimp only [X,pairSector]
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
  exact (trace_second_of_row_bins μ C hC (fun v i => pairSector f a P v i i) X hI hsum
    (fun j => hd j a (Q j) ha (fun z hz => ⟨hz.2,(hp z hz.1).2⟩))).trans_eq (by ring)

private theorem diagonal_higher_from_pair (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) :
    (∑i,diagonalHigherSector f a P v i)=(pairSector f a P v).trace-
      (occupiedLeadingSector f a P v).trace-(singleOccupiedSector f a P v).trace := by
  have hentry i : pairSector f a P v i i=diagonalHigherSector f a P v i+occupiedLeadingSector f a P v i i+
      singleOccupiedSector f a P v i i := by
    simp only [pairSector,diagonalHigherSector,occupiedLeadingSector,singleOccupiedSector,Fintype.sum_prod_type,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hi : P z ∧ z.source=i ∧ z.target=i
    · simp only [hi,ite_true,true_and,occupied_weight_split,occupied_higher_weight_split,mul_add,Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      have H : (∑s,∑c, a z.1 z.2.1*(if hasPairAt z (s,c) then singlePairCoeff z (s,c)*basis (naturals (singleOccupiedIndex z (s,c))) v else 0))=
          ∑s,∑c,if hasPairAt z (s,c) then (a z.1 z.2.1*singlePairCoeff z (s,c))*basis (naturals (singleOccupiedIndex z (s,c))) v else 0 := by
        apply Finset.sum_congr rfl;intro s _;apply Finset.sum_congr rfl;intro c _
        split <;> simp [mul_assoc]
      rw [H]
      rw [show (fun s c => (occupiedLeadingIndex z s c).val)=naturals (occupiedLeadingIndex z) by rfl]
      ring
    · simp [hi]
  change _=(∑i,pairSector f a P v i i)-(∑i,occupiedLeadingSector f a P v i i)-∑i,singleOccupiedSector f a P v i i
  simp_rw [hentry,Finset.sum_add_distrib]
  ring

private theorem trace_sq_le_dim_frob (M : Mat d) : M.trace^2≤(d:ℝ)*frobInner M M := by
  have h : (∑i,M i i)^2≤(d:ℝ)*∑i,(M i i)^2 := by simpa only [Finset.card_univ,Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => M i i))
  apply h.trans
  rw [frobInner_eq_sum];simp_rw [←sq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ i))) (Nat.cast_nonneg _)

private theorem frob_poly_int {M : (Fin m → Fin d → ℝ) → Mat d} (h : ∀i j,IsPolyFn (fun v => M v i j)) :
    Integrable (fun v => frobInner (M v) (M v)) (gaussianSample d m) := by
  simp only [frobInner_eq_sum,←sq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ((h i j).pow 2).integrable))

/-- The higher contractions themselves obey the same dimension-linear trace
second moment for every deterministic two-extra-column mask on nonbacktracking pairs. -/
theorem calibrated_two_extra_higher_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ circleRepeats z.2.2=2 ∧ ¬z.2.2.Backtracks) →
      (∫v,(∑i,diagonalHigherSector f a P v i)^2 ∂gaussianSample d (m d))≤ C*(d:ℝ) := by
  obtain ⟨C,hC,hpair⟩ := calibrated_diagonal_two_extra_trace_second hε hu hs fam
  obtain ⟨L,hL,hlead⟩ := calibrated_occupied_leading_energy hε hu hs fam
  obtain ⟨M,hM,hone⟩ := calibrated_single_occupied_energy hε hu hs fam
  refine ⟨3*(C+L+M),by positivity,?_⟩
  filter_upwards [hpair,hlead,hone,eventually_ge_atTop 1] with d h₁ h₂ h₃ hd f a P ha hp
  let μ := gaussianSample d (m d)
  let A := pairSector f a P
  let B := occupiedLeadingSector f a P
  let E := singleOccupiedSector f a P
  let Y := fun v : Fin (m d) → Fin d → ℝ => ∑i,diagonalHigherSector f a P v i
  have bound (v) : (Y v)^2≤3*(((A v).trace)^2+(d:ℝ)*frobInner (B v) (B v)+(d:ℝ)*frobInner (E v) (E v)) := by
    change (∑i,diagonalHigherSector f a P v i)^2≤_
    rw [diagonal_higher_from_pair]
    have h := trace_sq_le_dim_frob (B v)
    have g := trace_sq_le_dim_frob (E v)
    change ((A v).trace-(B v).trace-(E v).trace)^2≤_
    nlinarith only [h,g,sq_nonneg ((A v).trace+(B v).trace),sq_nonneg ((A v).trace+(E v).trace),sq_nonneg ((B v).trace-(E v).trace)]
  have ai : Integrable (fun v => (A v).trace^2) μ := ((IsPolyFn.sum Finset.univ
    (fun i _ => pairSector_poly f a P i i)).pow 2).integrable
  have bi := (frob_poly_int (leading_poly f a P)).const_mul (d:ℝ)
  have ei := (frob_poly_int (single_occupied_poly f a P)).const_mul (d:ℝ)
  have hr (z) (hz : P z) : 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2 :=
    ⟨(hp z hz).1,(hp z hz).2.1.symm ▸ (by decide : 0<2)⟩
  apply (integral_mono_of_nonneg (ae_of_all μ (fun v => sq_nonneg (Y v))) (((ai.add bi).add ei).const_mul 3) (ae_of_all μ bound)).trans
  rw [integral_const_mul]
  change 3*(∫v, ((A v).trace^2+(d:ℝ)*frobInner (B v) (B v))+(d:ℝ)*frobInner (E v) (E v) ∂μ)≤_
  rw [integral_add (f:=fun v => (A v).trace^2+(d:ℝ)*frobInner (B v) (B v)) (g:=fun v => (d:ℝ)*frobInner (E v) (E v)) (ai.add bi) ei]
  rw [integral_add (f:=fun v => (A v).trace^2) (g:=fun v => (d:ℝ)*frobInner (B v) (B v)) ai bi,integral_const_mul,integral_const_mul]
  have hB := h₂ a P ha hr
  have hE := h₃ a P ha hr
  have hA := h₁ a P ha hp
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have l : (∫v,frobInner (B v) (B v) ∂μ)≤ L := hB.trans (div_le_self hL (one_le_pow₀ hd1))
  have e : (∫v,frobInner (E v) (E v) ∂μ)≤ M := hE.trans (div_le_self hM hd1)
  change (∫v,(A v).trace^2 ∂μ)≤ C*d at hA
  nlinarith only [hA,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d),mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d)]

/-- The signed higher-contraction trace is a polynomial for every mask. -/
theorem diagonalHigherTrace_isPolyFn (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) : IsPolyFn (fun v => ∑i,diagonalHigherSector f a P v i) := by
  simp_rw [diagonal_higher_from_pair]
  have h := ((IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f a P i i)).add
    ((IsPolyFn.sum Finset.univ (fun i _ => leading_poly f a P i i)).smul (-1))).add
    ((IsPolyFn.sum Finset.univ (fun i _ => single_occupied_poly f a P i i)).smul (-1))
  simpa only [Matrix.trace,Matrix.diag,neg_one_mul,sub_eq_add_neg] using h

end EllipsoidFitting.Roadmap.FirstFluctuation
