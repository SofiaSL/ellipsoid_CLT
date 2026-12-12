import roadmap.critical_shared_profiles
import graph.polynomial.horizontal.native_moment

/-! # Counting the exceptional physical labels without their orderings

A native fourth-trace profile can enumerate its exceptional row labels and its
exceptional column labels in increasing physical order. It therefore pays one
binomial coefficient for each set of labels, while retaining the joint support
condition on its table. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins

/-- A set of physical labels of prescribed size. -/
abbrev PinSet (k l : ℕ) := ↥((Finset.univ : Finset (Fin l)).powersetCard k)

theorem pinSet_card (k l : ℕ) : Fintype.card (PinSet k l) = l.choose k := by
  simp [PinSet]

/-- Enumerate the selected labels in the physical coordinate order. -/
noncomputable def PinSet.placement {k l : ℕ} (A : PinSet k l) : Fin k ↪ Fin l :=
  (A.val.orderEmbOfFin (Finset.mem_powersetCard.mp A.property).2).toEmbedding

private theorem sorted_placement {k l : ℕ} (e : Fin k ↪ Fin l) :
    ∃ (A : PinSet k l) (σ : Equiv.Perm (Fin k)), ∀ i, A.placement i = e (σ i) := by
  let A : PinSet k l := ⟨Finset.univ.map e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  let f : Fin k → A.val := fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => e.injective (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
      exact ⟨i, Subtype.ext hi⟩
  let g := Equiv.ofBijective f hf
  let h := A.val.orderIsoOfFin (Finset.mem_powersetCard.mp A.property).2
  refine ⟨A, h.toEquiv.trans g.symm, fun i => ?_⟩
  exact (congrArg Subtype.val (g.apply_symm_apply (h i))).symm

private noncomputable def membershipMap {k l : ℕ} (G : Fin k → Finset ProfileGroup)
    (e : Fin k ↪ Fin l) (u : ProfileGroup) : Finset (Fin l) :=
  (Finset.univ : Finset {i // u ∈ G i}).map ((Function.Embedding.subtype _).trans e)

private theorem mem_membershipMap {k l : ℕ} (G : Fin k → Finset ProfileGroup)
    (e : Fin k ↪ Fin l) (u : ProfileGroup) (v : Fin l) :
    v ∈ membershipMap G e u ↔ ∃ i, u ∈ G i ∧ e i=v := by
  constructor
  · rintro hx
    obtain ⟨⟨i,hi⟩,_,he⟩ := Finset.mem_map.mp hx
    exact ⟨i,hi, he⟩
  · rintro ⟨i,hi,he⟩
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩

private theorem pin_map {k l : ℕ} (G : Fin k → Finset ProfileGroup) (e : Fin k ↪ Fin l) (u : ProfileGroup) :
    Finset.univ.map (((Fintype.equivFin {i // u∈G i}).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans e) =
      membershipMap G e u := by
  ext x
  rw [mem_membershipMap]
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
    let j := (Fintype.equivFin {i // u∈G i}).symm i
    exact ⟨j.val,j.property,he⟩
  · rintro ⟨i,hi,he⟩
    let j : {i // u∈G i} := ⟨i,hi⟩
    refine Finset.mem_map.mpr ⟨Fintype.equivFin _ j, Finset.mem_univ _, ?_⟩
    change e (((Fintype.equivFin _).symm (Fintype.equivFin _ j)).val)=x
    simpa only [Equiv.symm_apply_apply] using he

private theorem map_reindex {k l : ℕ} (G : Fin k → Finset ProfileGroup) (e e' : Fin k ↪ Fin l)
    (σ : Equiv.Perm (Fin k)) (he : ∀i, e' i=e (σ i)) (u : ProfileGroup) :
    membershipMap (G ∘ σ) e' u = membershipMap G e u := by
  ext x
  simp only [mem_membershipMap, Function.comp_apply, he]
  exact ⟨fun ⟨i,h⟩ => ⟨σ i,h⟩, fun ⟨j,h⟩ => ⟨σ.symm j,by simpa only [Equiv.apply_symm_apply] using h⟩⟩

private theorem usesPins_of_maps {a b a' b' m d : ℕ} (p : Fin a ↪ Fin m) (q : Fin b ↪ Fin d)
    (p' : Fin a' ↪ Fin m) (q' : Fin b' ↪ Fin d)
    (hr : Finset.univ.map p'=Finset.univ.map p) (hc : Finset.univ.map q'=Finset.univ.map q)
    {F : FourierIndex d m} (h : UsesPins p q F) : UsesPins p' q' F := by
  have sub {u v t : ℕ} (A : Fin u ↪ Fin t) (B : Fin v ↪ Fin t) (he : Finset.univ.map A=Finset.univ.map B)
      (i : Fin u) : ∃j,B j=A i := by
    have hx : A i∈Finset.univ.map A := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (he ▸ hx)
    exact ⟨j,hj⟩
  constructor
  · intro r
    obtain ⟨i,hi⟩ := sub _ _ hr r
    exact hi ▸ h.1 i
  · intro c
    obtain ⟨j,hj⟩ := sub _ _ hc c
    exact hj ▸ h.2 j

/-- Exceptional pins have an incidence in at least three source or tail groups. -/
def TriplePins {r c : ℕ} (M : PinMembership r c) : Prop :=
  (∀i, 3 ≤ (M.rows i).card) ∧ ∀j, 3 ≤ (M.cols j).card

/-- Profiles with a shared exceptional table and canonically ordered physical labels. -/
abbrev SortedSharedProfile (z m d : ℕ) :=
  Σ r : Fin (6*z+19), Σ c : Fin (6*z+19), Σ M : PinMembership r.val c.val,
    (PinSet r.val m × PinSet c.val d) × SharedExceptional M

noncomputable def SortedSharedProfile.toProfile {z m d : ℕ} (P : SortedSharedProfile z m d) : ProfileSpace z m d :=
  ⟨P.1,P.2.1,P.2.2.1,⟨P.2.2.2.1.1.placement,P.2.2.2.1.2.placement⟩,P.2.2.2.2.val⟩

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins
open private recovered_pin_counts from graph.polynomial.horizontal.native_moment
open private doublePin from graph.polynomial.horizontal.native_support

variable {n d m S N : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin 4 → Bool}

/-- Reindex the selected exceptional classes by the increasing order of their
physical labels. The original Wick witness still produces a jointly supported
exceptional table after this change. -/
theorem native_class_sorted_shared_cover_both_pins (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (z : ℕ) (hz : dimensionDeficit (fun a => (w a).val) p=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, (∀u, rowCount P.2.2.1 u = rowCount (nativePinMembership (p:=p) flip) u ∧
      colCount P.2.2.1 u = colCount (nativePinMembership (p:=p) flip) u) ∧
      (∀u, Finset.univ.map (P.2.2.1.rowPin P.2.2.2.1.1.placement u) = nativeRowPins flip rs u) ∧
      (∀u, Finset.univ.map (P.2.2.1.colPin P.2.2.2.1.2.placement u) = nativeColPins flip cs u) ∧
      TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (fun u => physicalTable h u rs cs) := by
  let RG := nativeRowGroups (p:=p) flip
  let CG := nativeColGroups (p:=p) flip
  let r := (tripleGroupClasses RG).card
  let c := (tripleGroupClasses CG).card
  let M := nativePinMembership (p:=p) flip
  let rows := nativeRowPlacement (p:=p) flip rs
  let cols := nativeColPlacement (p:=p) flip cs
  obtain ⟨A,σ,hA⟩ := sorted_placement rows
  obtain ⟨D,τ,hD⟩ := sorted_placement cols
  let M' : PinMembership r c := ⟨M.rows ∘ σ,M.cols ∘ τ⟩
  let rows' := σ.toEmbedding.trans (numberedClasses RG)
  let cols' := τ.toEmbedding.trans (numberedClasses CG)
  let T := nativeExceptionalTables h M' rows' cols'
  have hT := native_joint_digits h W rows' cols' M' (fun _ => rfl) (fun _ => rfl)
  obtain ⟨X,hX⟩ := native_inventory_fits h W rs cs
  have hR u : Finset.univ.map (M'.rowPin A.placement u)=Finset.univ.map (M.rowPin rows u) :=
    (pin_map M'.rows _ _).trans ((map_reindex M.rows rows A.placement σ hA u).trans (pin_map M.rows _ _).symm)
  have hC u : Finset.univ.map (M'.colPin D.placement u)=Finset.univ.map (M.colPin cols u) :=
    (pin_map M'.cols _ _).trans ((map_reindex M.cols cols D.placement τ hD u).trans (pin_map M.cols _ _).symm)
  have hRcount (u) : rowCount M' u=rowCount M u := by
    simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using congrArg Finset.card (hR u)
  have hCcount (u) : colCount M' u=colCount M u := by
    simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using congrArg Finset.card (hC u)
  have hphys : M'.placeTables A.placement D.placement T = nativeExceptionalTable h rs cs := by
    funext u x y
    by_cases hx : ∃ i : M'.Rows u, A.placement i.val=x
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : ∃ j : M'.Cols u, D.placement j.val=y
      · obtain ⟨j,rfl⟩ := hy
        rw [M'.placeTables_on]
        have hrg := (numberedClasses_range RG _).mp ⟨σ i.val,rfl⟩
        have hcg := (numberedClasses_range CG _).mp ⟨τ j.val,rfl⟩
        rw [hA,hD]
        change _ = nativeExceptionalTable h rs cs u (rs (rows' i.val)) (cs (cols' j.val))
        unfold nativeExceptionalTable
        rw [ite_eq_left (show doublePin flip rs cs (rs (rows' i.val)) (cs (cols' j.val)) by
          exact ⟨by rw [physicalRowGroups_on]; exact hrg,by rw [physicalColGroups_on]; exact hcg⟩)]
        exact Fin.ext (physicalTable_on h u rs cs _ _).symm
      · have hnot : y ∉nativeColPins flip cs u := by
          rw [←nativePinMembership_cols_map,←hC]
          intro hh
          obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hh
          exact hy ⟨(Fintype.equivFin _).symm j,hj⟩
        simp only [PinMembership.placeTables,dite_eq_right hy]
        rw [(native_isSplit_full h W rs cs u).exceptional _ _ (Or.inr hnot)]
        split <;> rfl
    · have hnot : x ∉nativeRowPins flip rs u := by
        rw [←nativePinMembership_rows_map,←hR]
        intro hh
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
        exact hx ⟨(Fintype.equivFin _).symm i,hi⟩
      simp only [PinMembership.placeTables,dite_eq_right hx,
        (native_isSplit_full h W rs cs u).exceptional _ _ (Or.inl hnot)]
  obtain ⟨hsur,hinc,hcount⟩ := native_inventory_bounds h W z hz
  change r+c ≤ _ at hcount
  let P : SortedSharedProfile z m d := ⟨⟨r,by omega⟩,⟨c,by omega⟩,M',⟨A,D⟩,⟨T,hT⟩⟩
  have hsmall (u) : rowCount M u≤ N ∧ colCount M u≤ N := by
    apply recovered_pin_counts (sectorFromClassLabels w h rs cs) u (M.rowPin rows u) (M.colPin cols u) hs hN
    rw [recoveredSectorTables_eq_physical]
    exact (hX u).1
  have hv : Valid M' N z := by
    constructor
    · exact fun u => (hRcount u).trans_le (hsmall u).1
    · exact fun u => (hCcount u).trans_le (hsmall u).2
    · simpa only [hRcount,hCcount] using (show 2*(∑u,rowCount M u)+(∑u,colCount M u)=_ from hsur)
    · simpa only [hRcount,hCcount] using (show 2*(∑u,rowCount M u)+(∑u,colCount M u)≤_ from hinc)
    · exact hcount
  have hTriple : TriplePins M' :=
    ⟨fun i => (numberedClasses_range RG _).mp ⟨σ i,rfl⟩,fun j => (numberedClasses_range CG _).mp ⟨τ j,rfl⟩⟩
  refine ⟨P,(fun u => ⟨hRcount u,hCcount u⟩),
    (fun u => (hR u).trans (nativePinMembership_rows_map flip rs u)),
    (fun u => (hC u).trans (nativePinMembership_cols_map flip cs u)),hTriple,hv,X,fun u => ?_⟩
  change Fits (M'.rowPin A.placement) (M'.colPin D.placement) (M'.placeTables A.placement D.placement T)
    (fun u => 1+4*rowCount M' u+2*colCount M' u) u (physicalTable h u rs cs) _
  rw [hphys]
  refine ⟨usesPins_of_maps _ _ _ _ (hR u) (hC u) (hX u).1,?_,?_⟩
  · simpa only [hR u,hC u,hRcount u,hCcount u] using (hX u).2.1
  · simpa only [hR u,hC u] using (hX u).2.2

/-- The sorted profile retains the physical column pins. -/
theorem native_class_sorted_shared_cover_pins (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (z : ℕ) (hz : dimensionDeficit (fun a => (w a).val) p=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, (∀u, rowCount P.2.2.1 u = rowCount (nativePinMembership (p:=p) flip) u ∧
      colCount P.2.2.1 u = colCount (nativePinMembership (p:=p) flip) u) ∧
      (∀u, Finset.univ.map (P.2.2.1.colPin P.2.2.2.1.2.placement u) = nativeColPins flip cs u) ∧
      TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (fun u => physicalTable h u rs cs) := by
  obtain ⟨P,hcnt,_,hC,ht,hfit⟩ := native_class_sorted_shared_cover_both_pins w h W rs cs z hz hs hN
  exact ⟨P,hcnt,hC,ht,hfit⟩

/-- Sorting preserves the individual head and tail counts. -/
theorem native_class_sorted_shared_cover_counts (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (z : ℕ) (hz : dimensionDeficit (fun a => (w a).val) p=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, (∀u, rowCount P.2.2.1 u = rowCount (nativePinMembership (p:=p) flip) u ∧
      colCount P.2.2.1 u = colCount (nativePinMembership (p:=p) flip) u) ∧
      TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (fun u => physicalTable h u rs cs) := by
  obtain ⟨P,hcounts,_,ht,hfit⟩ := native_class_sorted_shared_cover_pins w h W rs cs z hz hs hN
  exact ⟨P,hcounts,ht,hfit⟩

/-- The sorted profiles cover each physical table tuple using triple pins. -/
theorem native_class_sorted_shared_cover_triple (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (z : ℕ) (hz : dimensionDeficit (fun a => (w a).val) p=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (fun u => physicalTable h u rs cs) := by
  obtain ⟨P,_,ht,hfit⟩ := native_class_sorted_shared_cover_counts w h W rs cs z hz hs hN
  exact ⟨P,ht,hfit⟩

/-- Each supported labeled sector is covered by a profile whose two physical
pin sets are counted by binomial coefficients. -/
theorem native_sector_sorted_shared_cover_counts (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, (∀u, rowCount P.2.2.1 u = rowCount (nativePinMembership (p:=l.2.val.pattern) flip) u ∧
      colCount P.2.2.1 u = colCount (nativePinMembership (p:=l.2.val.pattern) flip) u) ∧
      TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (recoveredSectorTables l) := by
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ centered flip (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  change ∃ P : SortedSharedProfile z m d, (∀u,
    rowCount P.2.2.1 u = rowCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) flip) u ∧
    colCount P.2.2.1 u = colCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) flip) u) ∧
    TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (recoveredSectorTables _)
  rw [TraceOverlapPattern.ofClassLabels_pattern]
  have he := native_class_sorted_shared_cover_counts w h W rs cs z hz hs hN
  rwa [←recoveredSectorTables_eq_physical w h rs cs] at he

/-- Existence of a sorted shared profile for a supported sector. -/
theorem native_sector_sorted_shared_cover_triple (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : SortedSharedProfile z m d, TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (recoveredSectorTables l) := by
  obtain ⟨P,_,ht,hfit⟩ := native_sector_sorted_shared_cover_counts l W z hz hs hN
  exact ⟨P,ht,hfit⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalPins

/-- The two label factorials absorb one address power for each distinct row
or column, up to an exponential factor independent of the physical dimensions. -/
private theorem address_power_factorials (r c : ℕ) :
    (r+c+1)^(r+c) ≤ 6^(r+c+1)*r.factorial*c.factorial := by
  let k := r+c
  have h : ((k+1:ℕ):ℝ)^k ≤ 3^(k+1)*k.factorial := by
    have he : Real.exp ((k+1:ℕ):ℝ) ≤ (3:ℝ)^(k+1) := by
      simpa only [←Real.exp_nat_mul,mul_one] using
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le (k+1)
    apply (div_le_iff₀ (by positivity : (0:ℝ)< k.factorial)).mp
    exact (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg (k+1)) k).trans he
  have hn : (k+1)^k ≤ 3^(k+1)*k.factorial := by exact_mod_cast h
  have hf : k.factorial ≤ 2^k*r.factorial*c.factorial := by
    rw [←Nat.add_choose_mul_factorial_mul_factorial r c]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  apply hn.trans ((Nat.mul_le_mul_left _ hf).trans ?_)
  have h2 : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  rw [show 6^(r+c+1)=(3:ℕ)^(k+1)*2^(k+1) by rw [←mul_pow]; rfl]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))).trans_eq (by ring)

theorem sorted_table_address_count {r c : ℕ} (M : PinMembership r c) :
    let p := min (∑ j,(M.cols j).card) (2 * ∑ i,(M.rows i).card)
    Nat.card (SharedExceptional M) ≤
      r.factorial*c.factorial*(6^(r+c+1)*6561^p*(r+c+1)^(p-(r+c))) := by
  intro p
  let L := 1+(r+c)
  let B := 6561*L
  have hdom (i : ℕ) (hi : i ≤ r+c) : 1+i*6561 ≤ B := by
    calc
      _ ≤ 6561+(r+c)*6561 := Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ hi)
      _ = _ := by dsimp only [B,L]; ring
  have hr : 1+r*6561 ≤ B := hdom r (by omega)
  have hc : 1+c*6561 ≤ B := hdom c (by omega)
  have hin : Nat.card (SharedExceptional M) ≤ B^p := by
    have h := shared_exceptional_card M
    dsimp only [p]
    rcases le_total (∑j,(M.cols j).card) (2*∑i,(M.rows i).card) with hle|hle
    · rw [min_eq_left hle]
      exact (h.trans (min_le_left ..)).trans (Nat.pow_le_pow_left hr _)
    · rw [min_eq_right hle]
      exact (h.trans (min_le_right ..)).trans (Nat.pow_le_pow_left hc _)
  have hp : p ≤ (r+c) + (p-(r+c)) := by omega
  have hpow := Nat.pow_le_pow_right (by dsimp [L];omega : 0 < L) hp
  have hpay : L^(r+c) ≤ 6^(r+c+1)*r.factorial*c.factorial := by
    simpa only [L,Nat.add_comm 1] using address_power_factorials r c
  rw [pow_add] at hpow
  apply hin.trans
  rw [show B^p=6561^p*L^p from Nat.mul_pow ..]
  calc
    _ ≤ 6561^p*((6^(r+c+1)*r.factorial*c.factorial)*L^(p-(r+c))) :=
      Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_right _ hpay))
    _ = _ := by rw [show L=r+c+1 by dsimp [L];omega]; ring

/-- A factorial rather than a power of the allowed tree size pays for each
distinct exceptional label in the joint table inventory. -/
theorem sorted_shared_inventory_bound {r c m d : ℕ} (M : PinMembership r c) :
    let p := min (∑ j,(M.cols j).card) (2 * ∑ i,(M.rows i).card)
    Fintype.card (PinSet r m × PinSet c d) * Nat.card (SharedExceptional M) ≤
      m.descFactorial r*d.descFactorial c*(6^(r+c+1)*6561^p*(r+c+1)^(p-(r+c))) := by
  intro p
  rw [Fintype.card_prod,pinSet_card,pinSet_card]
  apply (Nat.mul_le_mul_left _ (sorted_table_address_count M)).trans_eq
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  dsimp only [p]
  ac_rfl

/-- After sorting placements, the two square-root word prices and the
remaining address inventory consume at most fifteen fourths of a volume
power per unit of shifted deficit. -/
theorem sorted_profile_address_power {t s r c z : ℕ}
    (hr : 3*r ≤ t) (hc : 3*c ≤ s) (h : 2*t+s=4*r+2*c+2*z+6) :
    2*(t+s)+4*(min s (2*t)-(r+c)) ≤ 15*(z+3) := by
  omega

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

/-- Contribution indexed by two sorted physical pin sets and one shared table. -/
noncomputable def sortedProfileMass {z m d : ℕ} (N : ℕ) (f : DerivationTree →₀ ℝ) (n : ℕ)
    (P : SortedSharedProfile z m d) : ℝ :=
  let M := P.2.2.1
  let rows := P.2.2.2.1.1.placement
  let cols := P.2.2.2.1.2.placement
  let T := P.2.2.2.2.val
  if Valid M N z ∧ TriplePins M then
    profileMass (M.rowPin rows) (M.colPin cols) (M.placeTables rows cols T)
      (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)
  else 0

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision HorizontalChainMoments HorizontalPins
  _root_.EllipsoidFitting.Graph.HorizontalJoin
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- The full native sector weight at one deficit is bounded by sorted shared
profiles. All exceptional vertices in the covering profiles have at least
three group incidences. -/
theorem native_sector_le_sorted_profiles {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if nativeSectorDeficit l=z ∧ NativeSectorLive l then sectorWeight l else 0) ≤
      ∑ P : SortedSharedProfile z m d, sortedProfileMass N f n P := by
  let Cover := fun (P : SortedSharedProfile z m d) (l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) =>
    TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile (recoveredSectorTables l)
  apply le_trans (le_of_eq ?_) ((sum_le_cover (fun l => nativeSectorDeficit l=z ∧ NativeSectorLive l) Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    obtain ⟨W,hw⟩ := hl.2.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hw
    change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    have hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z := by
      have h := hl.1
      change (dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern).toNat=z at h
      omega
    exact native_sector_sorted_shared_cover_triple l W z hz hs hN
  · apply Finset.sum_le_sum
    intro P _
    let M := P.2.2.1
    let good := fun F => TriplePins M ∧ ProfileFits N P.toProfile F
    apply (sector_mass_by_tables f C (alternatingFlip 2) good).trans
    by_cases hp : Valid M N z ∧ TriplePins M
    · unfold sortedProfileMass
      rw [ite_eq_left hp]
      unfold profileMass
      apply le_of_eq
      apply Finset.sum_congr (univ_eq _ _)
      intro F _
      dsimp only [good,ProfileFits,SortedSharedProfile.toProfile]
      simp only [hp.2, show Valid P.2.2.1 N z from hp.1, true_and]
      split <;> rfl
    · have no F : ¬good F := fun h => hp ⟨h.2.1,h.1⟩
      simp only [no,ite_false,Finset.sum_const_zero,sortedProfileMass]
      rw [ite_eq_right hp]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

namespace EllipsoidFitting.Graph.HorizontalPins
open private number_sum from graph.polynomial.horizontal.profile_asymptotics

/-- The volume exponent bound with exactly the hypotheses enforced in
the cover of the labeled fourth-trace terms. -/
theorem sorted_profile_power_of_valid {r c N z : ℕ} (M : PinMembership r c)
    (hV : Valid M N z) (hM : TriplePins M) :
    let t := ∑u,rowCount M u
    let s := ∑u,colCount M u
    2*(t+s)+4*(min s (2*t)-(r+c)) ≤ 15*(z+3) := by
  intro t s
  apply sorted_profile_address_power _ _ hV.surplus
  · have he := number_sum M.rows
    change 3*r ≤ t
    change t=∑i,(M.rows i).card at he
    rw [he]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm r 3] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hM.1 i)
  · have he := number_sum M.cols
    change 3*c ≤ s
    change s=∑i,(M.cols i).card at he
    rw [he]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm c 3] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hM.2 i)

end EllipsoidFitting.Graph.HorizontalPins
