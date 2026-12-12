import roadmap.critical_saturated_leaf_pairs
import roadmap.critical_filtered_eighth_words

/-! # Summing the minimum contribution by half words

Split the sixteen tree positions into two words of length eight. The squared
coefficient vectors have mass at most one on each calibrated sample. This
bounds the signed contribution of any selected minimum patterns in terms of
the row and column sums of an explicit matrix of weighted pattern counts. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  VerticalTailVariance

abbrev FirstHalfWord (f : DerivationTree →₀ ℝ) := Fin 8 → f.support

/-- The sixteen ordered trees of the two half words. -/
def firstJoinedTrees {f : DerivationTree →₀ ℝ} (x y : FirstHalfWord f) :
    Fin (2*4*(0+2)) → DerivationTree :=
  fun i => (Fin.append x y i).val

abbrev FirstPatternSelector := ∀ ts : Fin (2*4*(0+2)) → DerivationTree,
  Finset (TraceOverlapPattern (Shapes ts))

private noncomputable def halfAmplitude {f : DerivationTree →₀ ℝ} (γ : ℝ) (x : FirstHalfWord f) :=
  ∏ i, (Real.sqrt γ)^(x i).val.cost * |f (x i).val|

private theorem halfAmplitude_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ a : FirstHalfWord f, (halfAmplitude γ a)^2) = (orderedMass γ f)^8 := by
  have poweq (n : ℕ) : ((Real.sqrt γ)^n)^2 = γ^n := by rw [pow_right_comm,Real.sq_sqrt hγ]
  simp only [halfAmplitude,←Finset.prod_pow,mul_pow,poweq,sq_abs]
  trans (∑ u : f.support, γ^u.val.cost * (f u.val)^2)^8
  · exact (Fintype.sum_pow (fun u : f.support => γ^u.val.cost * (f u.val)^2) 8).symm
  exact congrArg (fun z : ℝ => z^8) (Finset.sum_coe_sort f.support (fun u => γ^u.cost*(f u)^2))

/-- A signed sum over any chosen minimum patterns. -/
noncomputable def firstSelectedMinimum (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ)
    (P : FirstPatternSelector) : ℝ :=
  ∑ x : FirstHalfWord f, ∑ y : FirstHalfWord f,
    let ts := firstJoinedTrees x y
    if activationCopiesFit ε d (some T) ts then
      (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
        ∑ p ∈ P ts, minimumFiberLabel d m 4 ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
    else 0

theorem firstUnpaidMinimumPatterns_eq_half (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) :
    firstUnpaidMinimumPatterns ε d m T f = firstSelectedMinimum ε d m T f (firstUnpaidBarePatterns d) := by
  let value (w : Fin (2*4*(0+2)) → f.support) :=
    let ts := fun i => (w i).val
    if activationCopiesFit ε d (some T) ts then
      (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
        ∑ p ∈ firstUnpaidBarePatterns d ts, minimumFiberLabel d m 4
          ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
    else 0
  let e := Fin.appendEquiv (α:=f.support) 8 8
  change ∑ w, value w = ∑ x, ∑ y, value (e (x,y))
  rw [← Fintype.sum_prod_type (fun z => value (e z))]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- Weighted multiplicity of a pair of half words. Every additional unit of
cost beyond the total leaves contributes a factor 1/√2. -/
noncomputable def firstMinimumKernel {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (P : FirstPatternSelector) (x y : FirstHalfWord f) : ℝ :=
  let ts := firstJoinedTrees x y
  if activationCopiesFit ε d (some T) ts then
    (P ts).card * (2:ℝ)^((∑ i, (ts i).leafCount)/2) / (Real.sqrt 2)^(∑ i, (ts i).cost)
  else 0

private theorem halfword_scale {γ ρ D : ℝ} (hD : 0 < D) (hg : 1/4 ≤ γ)
    {a r : ℕ} (hr : r ≤ 8) (hργ : ρ*2 = γ) :
    ρ^a/D ≤ (4:ℝ)^8/D*(Real.sqrt γ)^(2*a+r)/(Real.sqrt 2)^(2*a+r) := by
  have hγ : 0 ≤ γ := by linarith
  have hp2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hsqrt := Real.sq_sqrt hγ
  have hcmp : Real.sqrt 2 ≤ 4*Real.sqrt γ := by
    have h₁ : (1/2:ℝ) ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by linarith)
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [h₁,h₂]
  have hrem : (Real.sqrt 2)^r ≤ (4:ℝ)^8*(Real.sqrt γ)^r := by
    apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hcmp r).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
  have hcost : ρ^a * (Real.sqrt 2)^(2*a) = (Real.sqrt γ)^(2*a) := by
    rw [pow_mul,hp2,pow_mul,hsqrt,←mul_pow]
    rw [hργ]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [pow_add,pow_add]
  calc
    _ = (ρ^a*(Real.sqrt 2)^(2*a))*(Real.sqrt 2)^r/D := by ring
    _ ≤ _ := by
      rw [hcost]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrem (by positivity)) hD.le).trans_eq
      ring

private theorem halfword_label {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ts : Fin (2*4*(0+2)) → DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) ts) :
    let R := ∑ i, (ts i).cost
    let label := minimumFiberLabel d m 4 (R,(squareSeparatorBlocks p).card)
    0 ≤ label ∧ label ≤ (4:ℝ)^8/(d:ℝ)^3 * (Real.sqrt (aspect d m))^R/(Real.sqrt 2)^R := by
  obtain ⟨hz,hmiddle,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hM := overlapMoment_ne_zero_of_witness ts hd p W
  have hg : (1/4:ℝ) ≤ aspect d m := by
    unfold aspect
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^2)).mpr
    have h : (d:ℝ)^2 ≤ 8*(m:ℝ) := by exact_mod_cast hm
    linarith
  have hg0 : 0 ≤ aspect d m := by linarith
  let r := (squareSeparatorBlocks p).card
  let a := Nat.card (Quotient p.square)
  let R := ∑ i, (ts i).cost
  have hr : r ≤ 8 := by
    apply (Finset.card_le_card (t:=Finset.univ.filter (MiddleBlockStep p)) ?_).trans hmiddle.le
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  have hbal : R = 2*a + r := by
    have hb := aspect_square_cost_balance ts d p hM
    rw [←exceptionalExcess_middle_occurrence_card,middle_rows_eq_separator_roots ts p hM (by rw [hz,hmiddle]; norm_num),
      rootRowSupport_card] at hb
    exact hb
  have hlabel : actualWickLabelFactor ts d m p = minimumFiberLabel d m 4 (R,r) := by
    obtain ⟨hs,hc⟩ := minimum_class_counts ts p hM hmiddle hz
    unfold actualWickLabelFactor minimumFiberLabel
    rw [hs,hc]
  dsimp only
  change 0 ≤ minimumFiberLabel d m 4 (R,r) ∧ _
  rw [←hlabel]
  refine ⟨actualWickLabelFactor_nonneg ..,?_⟩
  have h := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p W
  rw [hz] at h
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h' : actualWickLabelFactor ts d m p ≤ ((m:ℝ)/(d:ℝ)^2)^a/(d:ℝ)^3 := by
    apply h.trans_eq
    change (d:ℝ)*_*(d:ℝ)^(-((4:ℕ):ℝ)) = _
    rw [Real.rpow_neg hd'.le,Real.rpow_natCast]
    field_simp
    rfl
  apply h'.trans
  change _ ≤ (4:ℝ)^8/(d:ℝ)^3*(Real.sqrt (aspect d m))^R/(Real.sqrt 2)^R
  rw [hbal]
  apply halfword_scale (by positivity) hg hr
  unfold aspect
  ring

private theorem halfAmplitude_product {f : DerivationTree →₀ ℝ} (γ : ℝ) (x y : FirstHalfWord f) :
    let ts := firstJoinedTrees x y
    halfAmplitude γ x * halfAmplitude γ y =
      (Real.sqrt γ)^(∑ i, (ts i).cost) * |∏ i, f (ts i)| := by
  dsimp only [firstJoinedTrees,halfAmplitude]
  rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
  simp only [Fin.prod_univ_add (a:=8) (b:=8),Fin.append_left,Fin.append_right,Finset.prod_mul_distrib]
  ring

private theorem halfword_schur {α : Type*} [Fintype α] (u : α → ℝ) (K : α → α → ℝ)
    (H : ℝ) (hK : ∀ x y, 0 ≤ K x y) (row : ∀ x, ∑ y, K x y ≤ H)
    (col : ∀ y, ∑ x, K x y ≤ H) :
    ∑ x, ∑ y, u x*u y*K x y ≤ (∑ x, (u x)^2)*H := by
  have hentry (x y) : u x*u y*K x y ≤ (u x)^2*K x y/2+(u y)^2*K x y/2 := by
    nlinarith only [mul_nonneg (sq_nonneg (u x-u y)) (hK x y)]
  have bound (A : α → α → ℝ) (hA : ∀ x, ∑ y, A x y ≤ H) :
      ∑ x, ∑ y, (u x)^2*A x y/2 ≤ (∑ x, (u x)^2)*H/2 := by
    simp_rw [←Finset.sum_div,←Finset.mul_sum]
    rw [Finset.sum_mul]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hA x) (sq_nonneg _)) (by norm_num)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun x _ => Finset.sum_le_sum (s:=Finset.univ) fun y _ => hentry x y
  simp_rw [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f:=fun x y => (u y)^2*K x y/2)] at hh
  apply hh.trans
  exact (add_le_add (bound K row) (bound (fun y x => K x y) col)).trans_eq (by ring)

private theorem firstSelectedMinimum_le_half_kernel {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3 *
      ∑ x : FirstHalfWord f, ∑ y : FirstHalfWord f,
        halfAmplitude (aspect d m) x * halfAmplitude (aspect d m) y * firstMinimumKernel ε d T P x y := by
  let γ := aspect d m
  let h := (4:ℝ)^8/(d:ℝ)^3
  let A := @halfAmplitude f γ
  let K := @firstMinimumKernel f ε d T P
  rw [Finset.mul_sum]
  unfold firstSelectedMinimum
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  let ts := firstJoinedTrees x y
  let R := ∑ i, (ts i).cost
  let B := (2:ℝ)^((∑ i, (ts i).leafCount)/2)
  let label p := minimumFiberLabel d m 4 (R,(squareSeparatorBlocks (τ:=Shapes ts) p).card)
  change |if activationCopiesFit ε d (some T) ts then (∏ i, f (ts i))*B*∑ p ∈ P ts, label p else 0| ≤
    h*(A x*A y*K x y)
  by_cases hfit : activationCopiesFit ε d (some T) ts
  · rw [ite_eq_left hfit]
    have hpoint p (hp : p ∈ P ts) := halfword_label hd hm ts (hP ts hp)
    have hn : 0 ≤ ∑ p ∈ P ts, label p := Finset.sum_nonneg fun p hp => (hpoint p hp).1
    have hs : ∑ p ∈ P ts, label p ≤ (P ts).card*(h*(Real.sqrt γ)^R/(Real.sqrt 2)^R) :=
      (Finset.sum_le_sum (s:=P ts) fun p hp => (hpoint p hp).2).trans_eq (by simp only [Finset.sum_const,nsmul_eq_mul]; rfl)
    have hb : 0 ≤ B := by dsimp [B]; positivity
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg _) hb)).trans_eq
    have he := halfAmplitude_product γ x y
    change A x*A y = (Real.sqrt γ)^R * |∏ i, f (ts i)| at he
    rw [he]
    change _ = h*((Real.sqrt γ)^R*|∏ i, f (ts i)| *(if activationCopiesFit ε d (some T) ts then
      (P ts).card*B/(Real.sqrt 2)^R else 0))
    rw [ite_eq_left hfit]
    ring
  · have hzero : K x y = 0 := ite_eq_right hfit
    simp only [hfit,ite_false,abs_zero,hzero,mul_zero,le_refl]

/-- An unnormalized finite row and column estimate covers any selected
minimum family. The only coefficient budget is its ordered squared mass. -/
theorem firstSelectedMinimum_le_half_rows {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (H : ℝ)
    (row : ∀ x : FirstHalfWord f, ∑ y, firstMinimumKernel ε d T P x y ≤ H)
    (col : ∀ y : FirstHalfWord f, ∑ x, firstMinimumKernel ε d T P x y ≤ H) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3*(orderedMass (aspect d m) f)^8*H := by
  let γ := aspect d m
  let h := (4:ℝ)^8/(d:ℝ)^3
  let A := @halfAmplitude f γ
  let K := @firstMinimumKernel f ε d T P
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hk x y : 0 ≤ K x y := by
    dsimp [K,firstMinimumKernel]
    split <;> positivity
  have hsum := halfword_schur A K H hk row col
  rw [show (∑ x, (A x)^2) = (orderedMass γ f)^8 from halfAmplitude_mass (by unfold γ aspect; positivity)] at hsum
  exact (firstSelectedMinimum_le_half_kernel hd hm ε T f P hP).trans
    ((mul_le_mul_of_nonneg_left hsum hh).trans_eq (mul_assoc ..).symm)

private abbrev treeIso (u v : DerivationTree) :=
  BipartiteShape.Iso (Cactus.encode u).toShape (Cactus.encode v).toShape

private theorem iso_stats {u v : DerivationTree} (e : treeIso u v) :
    u.cost = v.cost ∧ u.leafCount = v.leafCount := by
  constructor
  · simpa only [Fintype.card_fin, FramedShape.toShape_squares, Cactus.encode_squares] using Fintype.card_congr e.square
  · rw [←Cactus.encode_indexTwoCount u,←Cactus.encode_indexTwoCount v]
    exact Fintype.sum_equiv e.square _ _ fun a =>
      Fintype.sum_equiv e.circle _ _ fun c => by rw [e.edge]

/-- Number of tuples of boundary-preserving isomorphisms matching tree
i to tree i+8 for the eight positions in a half word. -/
noncomputable def firstHalfIsoBudget (ts : Fin (2*4*(0+2)) → DerivationTree) : ℕ :=
  ∏ i : Fin 8, Fintype.card (treeIso (ts (Fin.castAdd 8 i)) (ts (Fin.natAdd 8 i)))

private noncomputable def treeIsoWeight (u v : DerivationTree) : ℝ :=
  (Fintype.card (treeIso u v):ℝ) * (2:ℝ)^u.leafCount / (2:ℝ)^u.cost

private theorem treeIsoWeight_symm (u v : DerivationTree) :
    treeIsoWeight u v = treeIsoWeight v u := by
  have hc := BipartiteShape.Iso.card_comm (Cactus.encode u).toShape (Cactus.encode v).toShape
  change Fintype.card (treeIso u v) = Fintype.card (treeIso v u) at hc
  by_cases h : Nonempty (treeIso u v)
  · obtain ⟨hR,hL⟩ := iso_stats h.some
    simp only [treeIsoWeight,hR,hL,hc]
  · have hz := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    simp only [treeIsoWeight,←hc,hz,Nat.cast_zero,zero_mul,zero_div]

private theorem treeIsoWeight_row {f : DerivationTree →₀ ℝ} (hf : ∀ t ∈ f.support, Cactus.Proper t) (u : DerivationTree) :
    ∑ v : f.support, treeIsoWeight u v.val ≤ 1 := by
  have hc := Cactus.proper_family_iso_count u (fun t : f.support => t.val)
    Subtype.val_injective (fun t => hf t.val t.property)
  simp only [treeIsoWeight,←Finset.sum_div,←Finset.sum_mul]
  apply (div_le_one (by positivity)).mpr
  simp_rw [BipartiteShape.Iso.card_comm (Cactus.encode u).toShape]
  exact_mod_cast hc

private theorem halfIsoBudget_weight {f : DerivationTree →₀ ℝ} (x y : FirstHalfWord f) :
    let ts := firstJoinedTrees x y
    (firstHalfIsoBudget ts:ℝ)*(2:ℝ)^((∑ i, (ts i).leafCount)/2)/(Real.sqrt 2)^(∑ i, (ts i).cost) =
      ∏ i, treeIsoWeight (x i).val (y i).val := by
  let ts := firstJoinedTrees x y
  let I := ∏ i, Fintype.card (treeIso (x i).val (y i).val)
  let X := ∏ i, treeIsoWeight (x i).val (y i).val
  have hI : firstHalfIsoBudget ts = I := by simp only [firstHalfIsoBudget,ts,firstJoinedTrees,I,Fin.append_left,Fin.append_right]
  dsimp only
  rw [hI]
  by_cases hi : I = 0
  · have hz : X = 0 := by
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hi
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [treeIsoWeight,hi,Nat.cast_zero,zero_mul,zero_div]
    change (I:ℝ)*_/_ = X
    simp only [hi,hz,Nat.cast_zero,zero_mul,zero_div]
  have hn (i) : Nonempty (treeIso (x i).val (y i).val) := by
    apply Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ?_)
    intro hz
    exact hi (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  let R := ∑ i, (x i).val.cost
  let L := ∑ i, (x i).val.leafCount
  have hR : ∑ i, (ts i).cost = 2*R := by
    rw [Fin.sum_univ_add (a:=8) (b:=8)]
    simp only [ts,firstJoinedTrees,Fin.append_left,Fin.append_right]
    simp_rw [←fun i => (iso_stats (hn i).some).1]
    exact (two_mul _).symm
  have hL : (∑ i, (ts i).leafCount)/2 = L := by
    rw [Fin.sum_univ_add (a:=8) (b:=8)]
    simp only [ts,firstJoinedTrees,Fin.append_left,Fin.append_right]
    simp_rw [←fun i => (iso_stats (hn i).some).2]
    omega
  have hr2 : (Real.sqrt 2)^(∑ i, (ts i).cost) = (2:ℝ)^R := by
    rw [hR,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hXe : X = (I:ℝ)*(2:ℝ)^L/(2:ℝ)^R := by
    simp only [X,I,treeIsoWeight,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,Nat.cast_prod,R,L]
  change (I:ℝ)*(2:ℝ)^((∑ i, (ts i).leafCount)/2)/(Real.sqrt 2)^(∑ i, (ts i).cost) = X
  rw [hL,hr2,hXe]

private theorem firstMinimumKernel_le_iso {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (P : FirstPatternSelector) (b : ℕ)
    (hbudget : ∀ ts, (P ts).card ≤ b*firstHalfIsoBudget ts) (x y : FirstHalfWord f) :
    firstMinimumKernel ε d T P x y ≤ (b:ℝ)*∏ i, treeIsoWeight (x i).val (y i).val := by
  let ts := firstJoinedTrees x y
  have hcard : ((P ts).card:ℝ) ≤ b*(firstHalfIsoBudget ts:ℝ) := by exact_mod_cast hbudget ts
  have hX : 0 ≤ ∏ i, treeIsoWeight (x i).val (y i).val := by dsimp [treeIsoWeight]; positivity
  unfold firstMinimumKernel
  dsimp only
  split_ifs
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)).trans_eq
    rw [← halfIsoBudget_weight x y]
    change (b*(firstHalfIsoBudget ts:ℝ))*_/_ = b*(_*_/_)
    ring
  · exact mul_nonneg (Nat.cast_nonneg b) hX

private theorem product_isoWeight_row {f : DerivationTree →₀ ℝ} (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (x : FirstHalfWord f) : (∑ y : FirstHalfWord f, ∏ i, treeIsoWeight (x i).val (y i).val) ≤ 1 := by
  have h := Fintype.prod_sum (fun i (v : f.support) => treeIsoWeight (x i).val v.val)
  rw [←h]
  simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => Finset.sum_nonneg (fun v _ => (by dsimp [treeIsoWeight]; positivity)))
    (fun i _ => treeIsoWeight_row hf (x i).val)

/-- The cost of retaining up to b copies of the isomorphism budget at
every half-word pair is linear in b. -/
theorem firstSelectedMinimum_le_iso_multiple {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (b : ℕ) (hbudget : ∀ ts, (P ts).card ≤ b*firstHalfIsoBudget ts) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3*(orderedMass (aspect d m) f)^8*b := by
  apply firstSelectedMinimum_le_half_rows hd hm ε T f P hP
  · intro x
    have h := Finset.sum_le_sum (s:=Finset.univ) fun y _ => firstMinimumKernel_le_iso ε d T P b hbudget x y
    rw [←Finset.mul_sum] at h
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg b) (product_isoWeight_row hf x))
  · intro y
    have h := Finset.sum_le_sum (s:=Finset.univ) fun x _ => firstMinimumKernel_le_iso ε d T P b hbudget x y
    simp_rw [fun (x : FirstHalfWord f) i => treeIsoWeight_symm (x i).val (y i).val] at h
    rw [←Finset.mul_sum] at h
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg b) (product_isoWeight_row hf y))

/-- Every subset with cardinality at most the available eight isomorphisms'
product, at each word, has a dimension-uniform bound. -/
theorem firstSelectedMinimum_le_iso_budget {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (hbudget : ∀ ts, (P ts).card ≤ firstHalfIsoBudget ts) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3*(orderedMass (aspect d m) f)^8 := by
  simpa only [Nat.cast_one,mul_one] using firstSelectedMinimum_le_iso_multiple hd hm ε T f hf P hP 1
    (fun ts => (hbudget ts).trans_eq (one_mul _).symm)

private theorem firstOrbitCapacity (d : ℕ) (b : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    ∃ V ⊆ firstUnpaidBarePatterns d ts, V.card = min (firstUnpaidBarePatterns d ts).card (b*firstHalfIsoBudget ts) :=
  Finset.exists_subset_card_eq (min_le_left _ _)

/-- Select as many bare patterns per pair of half words as the isomorphism
budget permits. Every choice of the indicated cardinality has the same bound. -/
noncomputable def firstIsoCoveredAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => (firstOrbitCapacity d b ts).choose

/-- Remaining bare patterns after the isomorphism budget. -/
noncomputable def firstIsoResidualAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => firstUnpaidBarePatterns d ts \ firstIsoCoveredAt d b ts

theorem firstIsoResidualAt_card (d b : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    (firstIsoResidualAt d b ts).card = (firstUnpaidBarePatterns d ts).card - b*firstHalfIsoBudget ts := by
  have h := (firstOrbitCapacity d b ts).choose_spec
  unfold firstIsoResidualAt firstIsoCoveredAt
  rw [Finset.card_sdiff_of_subset h.1,h.2]
  omega

noncomputable abbrev firstIsoResidualPatterns (d : ℕ) := firstIsoResidualAt d 1

theorem firstIsoResidualPatterns_card (d : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    (firstIsoResidualPatterns d ts).card = (firstUnpaidBarePatterns d ts).card - firstHalfIsoBudget ts := by
  simpa only [one_mul] using firstIsoResidualAt_card d 1 ts

private theorem firstMinimum_sdiff {U V : FirstPatternSelector} (hsub : ∀ ts, V ts ⊆ U ts)
    (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) :
    firstSelectedMinimum ε d m T f U - firstSelectedMinimum ε d m T f (fun ts => U ts \ V ts) =
    firstSelectedMinimum ε d m T f V := by
  unfold firstSelectedMinimum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  split_ifs with hfit
  · rw [←mul_sub]
    congr 1
    apply sub_eq_of_eq_add
    exact (Finset.sum_sdiff (hsub (firstJoinedTrees x y))).symm.trans (add_comm _ _)
  · simp

open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

/-- On every retained tree filter, allowing b copies of the isomorphism
reserve costs at most 4^8 b/d^3, uniformly over the long-tree cutoff. -/
theorem calibrated_first_minimum_sub_isoResidual_at {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T b : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f (firstIsoResidualAt d b)| ≤ (4:ℝ)^8/(d:ℝ)^3*b := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hc f₀ keep _ f T b
  have hprop (t) (ht : t ∈ f.support) := hc.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hm := (orderedMass_filter_le (aspect d (m d)) (by unfold aspect; positivity) f₀ keep).trans hc.2.2.2.2.2.1
  have hsub (ts) : firstIsoCoveredAt d b ts ⊆ firstUnpaidBarePatterns d ts := (firstOrbitCapacity d b ts).choose_spec.1
  rw [firstUnpaidMinimumPatterns_eq_half]
  change |firstSelectedMinimum ε d (m d) T f _ -
    firstSelectedMinimum ε d (m d) T f (fun ts => firstUnpaidBarePatterns d ts \ firstIsoCoveredAt d b ts)| ≤ _
  rw [firstMinimum_sdiff hsub]
  apply (firstSelectedMinimum_le_iso_multiple hc.1 hc.2.1 ε T f hprop _ (fun ts =>
    (hsub ts).trans (Finset.filter_subset _ _)) b (fun ts => (firstOrbitCapacity d b ts).choose_spec.2.le.trans (min_le_right _ _))).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg b)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))) hm)

theorem calibrated_first_minimum_sub_isoResidual {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f (firstIsoResidualPatterns d)| ≤ (4:ℝ)^8/(d:ℝ)^3 := by
  filter_upwards [calibrated_first_minimum_sub_isoResidual_at hε hu fam] with d h f₀ keep inst f T
  simpa only [Nat.cast_one,mul_one] using h keep T 1

/-- A target power p permits floor(d^(3-p)) copies of the isomorphism budget
at every word, at the requested signed eighth-moment rate. -/
theorem calibrated_first_minimum_sub_isoResidual_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f (firstIsoResidualAt d ⌊(d:ℝ)^(3-p)⌋₊)| ≤
          (4:ℝ)^8*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_first_minimum_sub_isoResidual_at hε hu fam,eventually_gt_atTop (0:ℕ)]
    with d h hd f₀ keep inst f T
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  apply (h keep T ⌊(d:ℝ)^(3-p)⌋₊).trans
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hd'.le (3-p))) (by positivity)).trans_eq
  rw [Real.rpow_sub hd',Real.rpow_ofNat,Real.rpow_neg hd'.le]
  field_simp [ne_of_gt hd',ne_of_gt (Real.rpow_pos_of_pos hd' p)]

end EllipsoidFitting.Roadmap.ProfileEscape
