import graph.polynomial.horizontal.profile
import graph.polynomial.horizontal.native_support
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.collision.critical_fourth
import graph.polynomial.random_collision_mean
import proof.endpoint

/-!
# Profile asymptotics

This module collects the following parts, each in its own section:

- `profile_budget`: Summing placements and sparse exceptional data at a fixed deficit
- `native_inventory`: The numbered exceptional classes of an actual horizontal overlap
- `profile_asymptotics`: Passing from the finite native profile bound to the horizontal field
-/

/-! ## `profile_budget` -/

section

/-! # Summing placements and sparse exceptional data at a fixed deficit -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

private theorem univ_eq {A : Type} (i j : Fintype A) : @Finset.univ A i = @Finset.univ A j :=
  congrArg (@Finset.univ A) (Subsingleton.elim i j)

private theorem sum_bound {I : Type} [Fintype I] (a U : ℝ) (ha : 0 ≤ a) (hU : 0 ≤ U) (v : I→ℝ)
    (h : ∀ i, a*(Fintype.card I:ℝ)*v i ≤ U) : a*(∑ i,v i) ≤ U := by
  cases isEmpty_or_nonempty I with
  | inl he => simp [hU]
  | inr hn =>
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hh := Finset.sum_le_card_nsmul Finset.univ v (v i) hi
    simpa only [Finset.card_univ,nsmul_eq_mul,mul_assoc] using
      (mul_le_mul_of_nonneg_left hh ha).trans (by simpa only [Finset.card_univ,nsmul_eq_mul,mul_assoc] using h i)

private noncomputable def profileBound {d m z : ℕ} (N : ℕ) (P : ProfileSpace z m d) : ℝ :=
  let M := P.2.2.1
  if Valid M N z then Real.sqrt (∏ u, pinnedGroupSquare d m N (rowCount M u) (colCount M u)) else 0

/-- The dimension gain for all profiles of one deficit, inclusive of the
sixteen centering sectors and the native Wick-fiber multiplier. -/
theorem sum_profile_bound {d m N z : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ N) (hz : 2 ≤ z)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hR : 2*N ≤ m) (hC : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hbig : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ)) :
    16*16^(12*z+36)*(∑ P : ProfileSpace z m d, profileBound N P)  ≤
      (d:ℝ)^(-(1/4):ℝ)*(1/2:ℝ)^(z-2) := by
  let g := (d:ℝ)^(-(1/4):ℝ)*(1/2:ℝ)^(z-2)
  have hg : 0 ≤ g := by dsimp [g]; positivity
  change _ ≤ g
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro r
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro c
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro M
  apply sum_bound _ _ (by positivity) hg
  intro pl
  dsimp only [profileBound]
  split
  next hv =>
    let R := rowCount M
    let C := colCount M
    have hp := nativeProfileScalar_bound R C hd hn hm hm'
      (fun u => (Nat.mul_le_mul_left 2 (hv.rows u)).trans hR)
      (fun u => (Nat.mul_le_mul_left 2 (hv.cols u)).trans hC)
      hv.rows hv.surplus hv.incidences hv.pins
    apply le_trans _ (absorb_profile_budget hz hvol hbig hp)
    have hpin : (Fintype.card ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)):ℝ) ≤ (m:ℝ)^r.val*d^c.val := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinPlacement_card r.val c.val m d)
    have htab : (Fintype.card (ExceptionalTables M):ℝ) ≤ ∏ u, (1+(R u:ℝ))^(2*C u) := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card,Nat.add_comm 1] using exceptionalTables_card M)
    have hmem : (Fintype.card (PinMembership r.val c.val):ℝ) = 256^(r.val+c.val) := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinMembership_card r.val c.val)
    simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,hmem]
    simp only [Fintype.card_prod,Nat.cast_mul] at hpin
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hpin htab (Nat.cast_nonneg _) (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) _
    dsimp only [nativeProfileScalar,R,C]
    apply le_of_eq
    ring
  next => simpa only [mul_zero] using hg

/-- Bound the entire unnormalized physical mass of a deficit stratum using
one exceptional profile for each live tuple. -/
theorem profile_stratum {d m n N S z : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ N) (hz : 2 ≤ z)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hR : 2*N ≤ m) (hC : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hbig : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ))
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (C flip : Fin 4 → Bool) (good : HorizontalLabeledSector (n:=n) f C flip d m → Prop)
    (hcover : ∀ l, good l → ∃ P : ProfileSpace z m d, ProfileFits N P (recoveredSectorTables l)) :
    16*16^(12*z+36)*(∑ l, if good l then sectorWeight l else 0)  ≤
      (d:ℝ)^(-(1/4):ℝ)*(1/2:ℝ)^(z-2) := by
  apply le_trans _ (sum_profile_bound hd hn hz hm hm' hR hC hvol hbig)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_cover good (fun p l => ProfileFits N p (recoveredSectorTables l)) sectorWeight sectorWeight_nonneg hcover).trans
  apply Finset.sum_le_sum
  rintro ⟨r,c,M,⟨rs,cs⟩,T⟩ _
  apply (sector_mass_by_tables f C flip _).trans
  by_cases hM : Valid M N z
  · unfold profileBound
    rw [ite_eq_left hM]
    have hh := fixed_profile_kernel_bound (d:=d) hd hγ hcal f hf hs hv hN M rs cs T
    apply le_trans _ hh
    unfold profileMass
    apply le_of_eq
    apply Finset.sum_congr (univ_eq _ _)
    intro F _
    unfold ProfileFits
    simp only [hM,true_and]
    split <;> rfl
  · simp [ProfileFits,hM,profileBound]

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `native_inventory` -/

section

/-! # The numbered exceptional classes of an actual horizontal overlap -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
variable {n m d : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {flip centered : Fin 4 → Bool}

noncomputable abbrev nativeRowGroups (flip : Fin 4 → Bool) (s : Quotient p.square) :=
  chainVertexGroups flip (.inl s : ChainVertex p)
noncomputable abbrev nativeColGroups (flip : Fin 4 → Bool) (t : Quotient p.circle) :=
  chainVertexGroups flip (.inr t : ChainVertex p)

variable {Q : Type} [Fintype Q]

/-- All triple-occupied classes, before assigning physical labels. -/
noncomputable def tripleGroupClasses (G : Q → Finset HorizontalGroup) : Finset Q :=
  Finset.univ.filter (fun q => 3 ≤ (G q).card)

private noncomputable def classEnumeration (G : Q → Finset HorizontalGroup) :
    (tripleGroupClasses G) ≃ Fin (tripleGroupClasses G).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

noncomputable def numberedClasses (G : Q → Finset HorizontalGroup) :
    Fin (tripleGroupClasses G).card ↪ Q :=
  (classEnumeration G).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem numberedClasses_mem (G : Q → Finset HorizontalGroup) (i) :
    numberedClasses G i ∈ tripleGroupClasses G :=
  ((classEnumeration G).symm i).property

theorem numberedClasses_range (G : Q → Finset HorizontalGroup) (x : Q) :
    (∃ i, numberedClasses G i=x) ↔ 3≤(G x).card := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_filter.mp (numberedClasses_mem G i)).2
  · intro hx
    let q : tripleGroupClasses G := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    exact ⟨(classEnumeration G q),congrArg Subtype.val ((classEnumeration G).symm_apply_apply q)⟩

omit [Fintype Q] in
private theorem number_sum {a : ℕ} (G : Fin a → Finset HorizontalGroup) :
    (∑ u, Fintype.card {i // u∈G i}) = ∑ i, (G i).card := by
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem numbered_sum (G : Q → Finset HorizontalGroup) (f : Q → ℕ) :
    (∑ i, f (numberedClasses G i)) = ∑ x ∈ tripleGroupClasses G, f x := by
  rw [← Finset.sum_coe_sort (tripleGroupClasses G) f]
  exact (classEnumeration G).symm.sum_comp (fun x => f x.val)

private theorem all_card (G : Q → Finset HorizontalGroup) (hg : ∀ q, 2≤(G q).card) :
    (∑ x, (G x).card) + 2*(tripleGroupClasses G).card =
      (∑ x ∈ tripleGroupClasses G, (G x).card) + 2*Fintype.card Q := by
  have point (x : Q) : (G x).card + (if 3≤(G x).card then 2 else 0) =
      (if 3≤(G x).card then (G x).card else 0) + 2 := by
    split_ifs <;> have := hg x <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simpa only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_univ,tripleGroupClasses,Nat.mul_comm 2] using hs

private theorem exceptional_total_ge (G : Q → Finset HorizontalGroup) :
    3*(tripleGroupClasses G).card ≤ ∑ x ∈ tripleGroupClasses G, (G x).card := by
  simpa [Nat.mul_comm 3] using Finset.sum_le_sum (s:=tripleGroupClasses G)
    (fun x hx => (Finset.mem_filter.mp hx).2 : ∀ x ∈ tripleGroupClasses G, 3 ≤ (G x).card)

/-- The membership code extracted from this overlap uses exactly its occupied
groups for each exceptional quotient label. -/
noncomputable def nativePinMembership (flip : Fin 4 → Bool) :
    PinMembership (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card
      (tripleGroupClasses (nativeColGroups (p:=p) flip)).card where
  rows i := nativeRowGroups flip (numberedClasses (nativeRowGroups (p:=p) flip) i)
  cols j := nativeColGroups flip (numberedClasses (nativeColGroups (p:=p) flip) j)

private theorem local_card_sum (G : Q → Finset HorizontalGroup) :
    (∑ u, Fintype.card {i // u ∈ G (numberedClasses G i)}) = ∑ x ∈ tripleGroupClasses G,(G x).card :=
  (number_sum (fun i => G (numberedClasses G i))).trans (numbered_sum G (fun x => (G x).card))

/-- All equalities and caps needed for the scalar bound, with surplus in
integer dimensions until the specified nonnegative deficit is substituted. -/
theorem native_inventory_bounds (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (z : ℕ) (hz : dimensionDeficit ts p=z) :
    let M := nativePinMembership (p:=p) flip
    let r := (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card
    let c := (tripleGroupClasses (nativeColGroups (p:=p) flip)).card
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    (2*(∑ u,R u)+(∑ u,C u)=4*r+2*c+2*z+6) ∧
    (2*(∑ u,R u)+(∑ u,C u) ≤ 6*z+18) ∧ r+c ≤ 6*z+18 := by
  intro M r c R C
  let RG := nativeRowGroups (p:=p) flip
  let CG := nativeColGroups (p:=p) flip
  have hne := overlapMoment_ne_zero_of_witness ts (by decide : 0<1) p W
  obtain ⟨hr,hc⟩ := two_group_appearances (horizontalChainGroup flip) p 1 hne
    (fun x y hg he => recoveredPatternSector_chain_row h x y hg (Quotient.sound he))
  have hRI := all_card RG hr
  have hCI := all_card CG hc
  have hRg := exceptional_total_ge RG
  have hCg := exceptional_total_ge CG
  have hR : (∑ u, R u)=∑ q ∈ tripleGroupClasses RG, (RG q).card := local_card_sum RG
  have hC : (∑ u, C u)=∑ q ∈ tripleGroupClasses CG, (CG q).card := local_card_sum CG
  have hs := recoveredPatternSector_weighted_group_surplus h
  have change_inst {A : Type} (I J : Fintype A) (f : A → ℕ) :
      (∑ x ∈ @Finset.univ A I, f x) = ∑ x ∈ @Finset.univ A J, f x := by rw [Subsingleton.elim I J]
  rw [change_inst (A:=Quotient p.square) _ inferInstance,change_inst (A:=Quotient p.circle) _ inferInstance] at hs
  change 2*((∑ q, (RG q).card : ℕ) : ℤ) + ((∑ q, (CG q).card : ℕ) : ℤ) -
      4*(Nat.card (Quotient p.square) : ℤ) -2*(Nat.card (Quotient p.circle) : ℤ) = _ at hs
  rw [hz,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hs
  change (∑ q, (RG q).card) + 2*r = _ at hRI
  change (∑ q, (CG q).card) + 2*c = _ at hCI
  change 3*r ≤ _ at hRg
  change 3*c ≤ _ at hCg
  omega


noncomputable abbrev nativeRowPlacement (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m) :=
  (numberedClasses (nativeRowGroups (p:=p) flip)).trans rs
noncomputable abbrev nativeColPlacement (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d) :=
  (numberedClasses (nativeColGroups (p:=p) flip)).trans cs

private theorem local_pin_map {l : ℕ} (G : Q → Finset HorizontalGroup) (u : HorizontalGroup)
    (e : Q ↪ Fin l) :
    let A := {i // u∈G (numberedClasses G i)}
    let f := ((Fintype.equivFin A).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans
      ((numberedClasses G).trans e)
    let H := Function.extend e G (fun _ => ∅)
    Finset.univ.map f = Finset.univ.filter (fun a => u∈H a ∧ 3 ≤ (H a).card) := by
  intro A f H
  ext x
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    let j : A := (Fintype.equivFin A).symm i
    change u ∈ H (e (numberedClasses G j.val)) ∧ 3≤(H (e (numberedClasses G j.val))).card
    dsimp only [H]
    rw [e.injective.extend_apply]
    exact ⟨j.property,(numberedClasses_range G _).mp ⟨j.val,rfl⟩⟩
  · rintro ⟨hg,hc⟩
    have hx : x∈Set.range e := by
      by_contra hh
      have he : H x=∅ := Function.extend_apply' _ _ _ hh
      rw [he] at hg
      exact Finset.notMem_empty _ hg
    obtain ⟨s,rfl⟩ := hx
    have he : H (e s)=G s := e.injective.extend_apply ..
    rw [he] at hg hc
    obtain ⟨i,rfl⟩ := (numberedClasses_range G _).mpr hc
    let j : A := ⟨i,hg⟩
    refine ⟨Fintype.equivFin A j,?_⟩
    exact congrArg (fun w : A => e (numberedClasses G w.val)) ((Fintype.equivFin A).symm_apply_apply j)

theorem nativePinMembership_rows_map (flip : Fin 4 → Bool) (rs : Quotient p.square ↪ Fin m)
    (u : HorizontalGroup) :
    Finset.univ.map ((nativePinMembership (p:=p) flip).rowPin (nativeRowPlacement flip rs) u) =
      nativeRowPins flip rs u :=
  local_pin_map (nativeRowGroups (p:=p) flip) u rs

theorem nativePinMembership_cols_map (flip : Fin 4 → Bool) (cs : Quotient p.circle ↪ Fin d)
    (u : HorizontalGroup) :
    Finset.univ.map ((nativePinMembership (p:=p) flip).colPin (nativeColPlacement flip cs) u) =
      nativeColPins flip cs u :=
  local_pin_map (nativeColGroups (p:=p) flip) u cs


/-- The eight physically labeled native arrays enter a single network term
with the global inventory and the canonical unordered pair data. -/
theorem native_inventory_fits (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    let M := nativePinMembership (p:=p) flip
    let rows := nativeRowPlacement flip rs
    let cols := nativeColPlacement flip cs
    let B := fun u => 1+4*Fintype.card (M.Rows u)+2*Fintype.card (M.Cols u)
    ∃ X : HorizontalNetwork.Edge HorizontalGroup → FourierIndex d m,
      ∀ u, Fits (M.rowPin rows) (M.colPin cols) (nativeExceptionalTable h rs cs) B u
        (physicalTable h u rs cs) (HorizontalNetwork.row HorizontalGroup X u) := by
  intro M rows cols B
  let Z := nativePairTable h rs cs
  let X := fun e : HorizontalNetwork.Edge HorizontalGroup => Z e.val.1 e.val.2
  refine ⟨X,fun u => ?_⟩
  have hu : HorizontalNetwork.row HorizontalGroup X u = Z u := funext fun v =>
    HorizontalNetwork.row_restrict _ Z (nativePairTable_comm h rs cs) (nativePairTable_self h rs cs) u v
  have hr : Finset.univ.map (M.rowPin rows u) = nativeRowPins flip rs u := nativePinMembership_rows_map flip rs u
  have hc : Finset.univ.map (M.colPin cols u) = nativeColPins flip cs u := nativePinMembership_cols_map flip cs u
  have hr' := congrArg Finset.card hr
  have hc' := congrArg Finset.card hc
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hr' hc'
  unfold Fits
  rw [hr,hc,hu]
  refine ⟨physicalTable_usesPins h u rs cs _ _ ?_ ?_,?_,native_isSplit_full h W rs cs u⟩
  · intro i
    rw [←hr]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro j
    rw [←hc]
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · change _ ≤ 1+4*Fintype.card (M.Rows u)+2*Fintype.card (M.Cols u)
    rw [hr',hc']
    exact native_component_bound h u rs cs

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `profile_asymptotics` -/

section

/-! # Passing from the finite native profile bound to the horizontal field -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion EllipsoidFitting.Graph.HorizontalJoin
  EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree
local notation "N" => horizontalProfileVolume

/-- Dimensions available for all exceptional row and column injections at
the two actual calibrated Gaussian sample sizes. -/
theorem horizontalProfile_sample_dimensions : ∀ᶠ d : ℕ in atTop,
    0< d ∧ 1≤ N d ∧ 2*N d ≤ d ∧
    (d^2 ≤ 8*polynomialWitness.sampleMinus d ∧ polynomialWitness.sampleMinus d ≤ d^2 ∧
      2*N d ≤ polynomialWitness.sampleMinus d) ∧
    (d^2 ≤ 8*polynomialWitness.samplePlus d ∧ polynomialWitness.samplePlus d ≤ d^2 ∧
      2*N d ≤ polynomialWitness.samplePlus d) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [horizontalProfileVolume_bound,hlarge.eventually_ge_atTop (2:ℝ),
    polynomialWitness.endpointPrimalAdmissible.aspect_range,polynomialWitness.endpointDualAdmissible.aspect_range,
    eventually_ge_atTop (8:ℕ)] with d hv hlarge hmin hplus hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hdpos : (0:ℝ)< d := by linarith
  have hvol : 2*N d ≤ d := by
    have hle : 2*(N d:ℝ) ≤ (d:ℝ)^(1/100:ℝ)*(d:ℝ)^(1/100:ℝ) :=
      mul_le_mul hlarge hv (Nat.cast_nonneg _) (Real.rpow_nonneg hdpos.le _)
    rw [←Real.rpow_add hdpos] at hle
    exact_mod_cast hle.trans ((Real.rpow_le_rpow_of_exponent_le hd1 (show (1/100:ℝ)+1/100 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have aux (m : ℕ) (h : 1/4 ≤ aspect d m ∧ aspect d m ≤ 3/4) :
      d^2 ≤ 8*m ∧ m ≤ d^2 ∧ 2*N d ≤ m := by
    have hl := (le_div_iff₀ (sq_pos_of_pos hdpos)).mp h.1
    have hu := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp h.2
    have hA : d^2 ≤ 8*m := by exact_mod_cast (show (d:ℝ)^2 ≤ 8*m by linarith only [hl])
    have hB : m ≤ d^2 := by exact_mod_cast (show (m:ℝ) ≤ (d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
    have hh := Nat.mul_le_mul_right d hd
    rw [←pow_two] at hh
    exact ⟨hA,hB,hvol.trans (by omega)⟩
  exact ⟨by omega,by unfold horizontalProfileVolume; omega,hvol,aux _ hmin,aux _ hplus⟩

/-- An absolute native four-copy bound at each actual detector level
gives the precise random-collision field of the polynomial threshold. -/
theorem horizontal_collision_of_native_profiles (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hfin : ∀ᶠ d : ℕ in atTop, ∀ n, n+1 ∈ Finset.Ico 1 (J d) →
      (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) C X|) ≤ 2*(d:ℝ)^(-(1/4):ℝ)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 < ‖randomCollisionPart (f d) s v‖}) atTop (𝓝 0) := by
  apply polynomial_random_collision_of_fourth
  have hnon (d : ℕ) : 0≤ randomCollisionFourthMoment d (m d) (J d) (f d) := by
    apply Finset.sum_nonneg
    intro s _
    apply integral_nonneg
    intro v
    exact (pow_nonneg (norm_nonneg _) (4*1)).trans (norm_four_mul_le_trace_mul_transpose _ (by decide : 0<1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds horizontalProfile_window_tendsto
    (.of_forall fun d => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hnon d))
  filter_upwards [hfin] with d hh
  rw [mul_assoc,mul_left_comm (J d:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _s ∈ Finset.Ico 1 (J d), 2*(d:ℝ)^(-(1/4):ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Ico.mp hs).1; omega : s≠0)
      rw [collision_fourth_eq_wick_sum]
      exact (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun X _ => le_abs_self _).trans (hh n hs)
    _ ≤ (J d:ℝ)*(2*(d:ℝ)^(-(1/4):ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

end EllipsoidFitting.Quantitative.polynomialWitness

end
