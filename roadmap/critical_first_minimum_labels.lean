import roadmap.critical_saturated_leaf_pairs
import graph.finite.label.deficit

/-! # Signed minimum patterns at the critical aspect

At deficit four the finite row and column label factors act by positive
averages of restrictions on the numbers of distinct rows and columns. This
preserves a one-sided bound on signed sums over the restricted bare patterns.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof CorePhysical ShortCollision

private theorem prefix_kernel (v : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    v N + ∑ j ∈ Finset.range N, (if k ≤ j then v j - v (j+1) else 0) = v k := by
  induction N with
  | zero => simp [show k=0 by omega]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : k ≤ N
    · rw [ite_eq_left h]
      linarith only [ih h]
    · have he : k=N+1 := by omega
      have hz : (∑ j ∈ Finset.range N, if k ≤ j then v j-v (j+1) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
      rw [ite_eq_right h,hz,he]
      ring

/-- A nonnegative decreasing weight takes a positive combination of prefix
sums. Individual coefficients may have either sign. -/
private theorem prefix_weight_sum {ι : Type*} (I : Finset ι) (k : ι → ℕ) (c : ι → ℝ)
    (v : ℕ → ℝ) (N : ℕ) (B : ℝ) (hk : ∀ i ∈ I, k i ≤ N)
    (hv : Antitone v) (h0 : 0 ≤ v N)
    (H : ∀ j ≤ N, (∑ i ∈ I.filter (fun i => k i ≤ j), c i) ≤ B) :
    ∑ i ∈ I, v (k i)*c i ≤ v 0*B := by
  have hN : (∑ i ∈ I, c i) ≤ B := by
    simpa only [Finset.filter_true_of_mem hk] using H N le_rfl
  have he : (∑ i ∈ I, v (k i)*c i) = v N*(∑ i ∈ I, c i) +
      ∑ j ∈ Finset.range N, (v j-v (j+1))*(∑ i ∈ I.filter (fun i => k i ≤ j), c i) := by
    simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm (s:=Finset.range N) (t:=I), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← prefix_kernel v N (k i) (hk i hi), add_mul, Finset.sum_mul]
    simp only [ite_mul,zero_mul]
  rw [he, ← prefix_kernel v N 0 (Nat.zero_le N), add_mul, Finset.sum_mul]
  simp only [Nat.zero_le,ite_true]
  exact add_le_add (mul_le_mul_of_nonneg_left hN h0) (Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (H j (Finset.mem_range.mp hj).le) (sub_nonneg.mpr (hv (Nat.le_succ _))))

private theorem finiteLabelRatio_antitone {n : ℕ} (hn : 0 < n) : Antitone (finiteLabelRatio n) := by
  apply antitone_nat_of_succ_le
  intro k
  have hn' : (0:ℝ)< n := by exact_mod_cast hn
  unfold finiteLabelRatio
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ ((n:ℝ)*(n.descFactorial k:ℝ))*(n:ℝ)^k := by
            gcongr
            exact_mod_cast Nat.sub_le n k
       _ = _ := by ring

/-- The signed coefficient at limiting row density 1/4, after the Wick
multiplicity is evaluated and before injective row and column labels. -/
private noncomputable def criticalMinimumCoefficient (f : DerivationTree →₀ ℝ)
    (ts : Fin (2*4*(0+2)) → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) : ℝ :=
  (∏ i, f (ts i)) * 2^((∑ i, (ts i).leafCount)/2) * (1/4:ℝ)^Nat.card (Quotient p.square)

private abbrev BareInput (f : DerivationTree →₀ ℝ) :=
  (w : Fin (2*4*(0+2)) → f.support) × TraceOverlapPattern (Shapes (fun i => (w i).val))

private noncomputable def bareMinimumInputs (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) :
    Finset (BareInput f) :=
  Finset.univ.sigma (fun w => if activationCopiesFit ε d (some T) (fun i => (w i).val) then
    firstUnpaidBarePatterns d (fun i => (w i).val) else ∅)

private noncomputable def rowCount {f : DerivationTree →₀ ℝ} (X : BareInput f) := Nat.card (Quotient X.2.square)
private noncomputable def colCount {f : DerivationTree →₀ ℝ} (X : BareInput f) := Nat.card (Quotient X.2.circle)
private noncomputable def criticalTerm (f : DerivationTree →₀ ℝ) (X : BareInput f) :=
  criticalMinimumCoefficient f (fun i => (X.1 i).val) X.2

/-- Signed bare minimum sum, restricted only by a row-count interval and a
column-count upper bound. Its weights have no sample-size parameter. -/
noncomputable def firstMinimumCriticalSum (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ)
    (lo hi cols : ℕ) : ℝ :=
  ∑ X ∈ (bareMinimumInputs ε d T f).filter (fun X =>
    lo ≤ rowCount X ∧ rowCount X ≤ hi ∧ colCount X ≤ cols), criticalTerm f X

private theorem bare_mem {ε : ℝ} {d T : ℕ} {f : DerivationTree →₀ ℝ} (X : BareInput f)
    (hX : X ∈ bareMinimumInputs ε d T f) :
    X.2 ∈ minimumNativePatterns (fun i => (X.1 i).val) := by
  have h := (Finset.mem_sigma.mp hX).2
  split_ifs at h with ht
  · exact (Finset.mem_filter.mp h).1
  · simp at h

private theorem minimum_label_identity {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ts : Fin (2*4*(0+2)) → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (hp : p ∈ minimumNativePatterns ts) :
    let a := Nat.card (Quotient p.square)
    let b := Nat.card (Quotient p.circle)
    (d:ℝ)^3 * minimumFiberLabel d m 4 ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card) =
      (1/4:ℝ)^a * (4*((m:ℝ)/(d:ℝ)^2))^a * finiteLabelRatio m a * finiteLabelRatio d b := by
  obtain ⟨hz,hmid,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨ha,hb⟩ := minimum_class_counts ts p (overlapMoment_ne_zero_of_witness ts hd p W) hmid hz
  have he : 2*∑ i,(ts i).cost = 2*Nat.card (Quotient p.square)+Nat.card (Quotient p.circle)+3 := by
    unfold dimensionDeficit at hz
    omega
  unfold minimumFiberLabel finiteLabelRatio
  dsimp only
  rw [← ha, ← hb, he, ← mul_pow, show (1/4:ℝ)*(4*((m:ℝ)/(d:ℝ)^2))=(m:ℝ)/(d:ℝ)^2 by ring,
    pow_add,pow_add,pow_mul,div_pow,inv_pow,inv_pow,inv_pow]
  have hrd : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hrm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  field_simp

private theorem rectangle_depletion {ι : Type*} (I : Finset ι) (a b : ι → ℕ) (c : ι → ℝ)
    {d m N : ℕ} (hd : 0 < d) (hm : 0 < m) {u E B : ℝ} (hu : 0 ≤ u)
    (hE : 1 ≤ E) (huN : u^N ≤ E) (hB : 0 ≤ B)
    (ha : ∀ i ∈ I, a i ≤ N) (hb : ∀ i ∈ I, b i ≤ 2*N)
    (H : ∀ lo hi cols, (∑ i ∈ I.filter (fun i => lo ≤ a i ∧ a i ≤ hi ∧ b i ≤ cols), c i) ≤ B) :
    (∑ i ∈ I, finiteLabelRatio d (b i)*(finiteLabelRatio m (a i)*(u^(a i)*c i))) ≤ E*B := by
  have powers (hi cols : ℕ) :
      ∑ i ∈ I.filter (fun i => a i ≤ hi ∧ b i ≤ cols), u^(a i)*c i ≤ E*B := by
    let J := I.filter (fun i => a i ≤ hi ∧ b i ≤ cols)
    have hJ i (h : i ∈ J) := ha i (Finset.mem_filter.mp h).1
    rcases le_total u 1 with h | h
    · have hs := prefix_weight_sum J a c (fun j => u^j) N B hJ (fun _ _ hij =>
          pow_le_pow_of_le_one hu h hij) (pow_nonneg hu _) (by
        intro j _
        convert H 0 (min hi j) cols using 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext i
        simp [J,le_min_iff]
        tauto)
      simpa only [pow_zero,one_mul] using hs.trans (by simpa using mul_le_mul_of_nonneg_right hE hB)
    · have hs := prefix_weight_sum J (fun i => N-a i) c (fun j => u^(N-j)) N B
          (fun i _ => Nat.sub_le ..) (fun _ _ hij => pow_le_pow_right₀ h (Nat.sub_le_sub_left hij N))
          (pow_nonneg hu _) (by
        intro j hj
        convert H (N-j) hi cols using 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext i
        simp only [J,Finset.mem_filter,Nat.sub_le_iff_le_add,add_comm (a i) j]
        tauto)
      have he : (∑ i ∈ J, u^(a i)*c i) = ∑ i ∈ J, u^(N-(N-a i))*c i :=
        Finset.sum_congr rfl fun i hi => by rw [Nat.sub_sub_self (hJ i hi)]
      exact he.le.trans (hs.trans (by simpa using mul_le_mul_of_nonneg_right huN hB))
  have hr (cols : ℕ) :
      ∑ i ∈ I.filter (fun i => b i ≤ cols), finiteLabelRatio m (a i)*(u^(a i)*c i) ≤ E*B := by
    have hh := prefix_weight_sum (I.filter (fun i => b i ≤ cols)) a (fun i => u^(a i)*c i)
      (finiteLabelRatio m) N (E*B) (fun i hi => ha i (Finset.mem_filter.mp hi).1)
      (finiteLabelRatio_antitone hm) (finiteLabelRatio_nonneg ..) (by
        intro hi _
        simpa only [Finset.filter_filter,and_comm] using powers hi cols)
    simpa [finiteLabelRatio] using hh
  apply (prefix_weight_sum I b _ _ (2*N) (E*B) hb (finiteLabelRatio_antitone hd)
    (finiteLabelRatio_nonneg ..) (fun j _ => hr j)).trans_eq
  simp [finiteLabelRatio]

private theorem minimum_sum_as_weighted {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) :
    (d:ℝ)^3 * firstUnpaidMinimumPatterns ε d m T f =
      ∑ X ∈ bareMinimumInputs ε d T f, finiteLabelRatio d (colCount X) *
        (finiteLabelRatio m (rowCount X) * ((4*((m:ℝ)/(d:ℝ)^2))^(rowCount X) * criticalTerm f X)) := by
  unfold firstUnpaidMinimumPatterns bareMinimumInputs
  rw [Finset.mul_sum,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  let ts := fun i => (w i).val
  by_cases h : activationCopiesFit ε d (some T) ts
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hL := minimum_label_identity hd hm ts p (Finset.mem_filter.mp hp).1
    dsimp only at hL
    change (d:ℝ)^3*((∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2)*_) =
      finiteLabelRatio d (Nat.card (Quotient p.circle))*(finiteLabelRatio m (Nat.card (Quotient p.square))*
      ((4*((m:ℝ)/(d:ℝ)^2))^(Nat.card (Quotient p.square)) *
      ((∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2)*(1/4:ℝ)^(Nat.card (Quotient p.square)))))
    linear_combination ((∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2))*hL
  · rw [ite_eq_right h, ite_eq_right h, Finset.sum_empty, mul_zero]

private theorem class_bounds {ε : ℝ} {d T S : ℕ} {f : DerivationTree →₀ ℝ}
    (hcost : ∀ t ∈ f.support, t.cost ≤ S) (X : BareInput f) (h : X ∈ bareMinimumInputs ε d T f) :
    rowCount X ≤ 16*S ∧ colCount X ≤ 2*(16*S) := by
  let ts := fun i => (X.1 i).val
  have hz := (Finset.mem_filter.mp (bare_mem X h)).2.1
  have hC : (∑ i, (ts i).cost) ≤ 16*S :=
    (Finset.sum_le_sum (fun i _ => hcost (ts i) (X.1 i).property)).trans_eq (by simp)
  change dimensionDeficit ts X.2 = (4:ℤ) at hz
  unfold dimensionDeficit at hz
  dsimp only [rowCount,colCount]
  omega

/-- An upper bound B on the critical signed sums for row intervals and column
prefixes pays the entire deficit-four contribution at e*B/d³. This holds for
every supported restriction on either calibrated family and every cutoff. -/
theorem calibrated_first_minimum_of_signed_rectangles {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (B : ℝ), 0 ≤ B →
        (∀ lo hi cols, firstMinimumCriticalSum ε d T f lo hi cols ≤ B) →
        firstUnpaidMinimumPatterns ε d (m d) T f ≤ Real.exp 1 * B / (d:ℝ)^3 := by
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_first_aspect_power hε hu fam]
    with d hc hpow f₀ f hsub T B hB H
  let I := bareMinimumInputs ε d T f
  let N := 16*(witness hε hu).size d
  have hsz := class_bounds (ε:=ε) (d:=d) (T:=T) (fun t ht => hc.2.2.2.2.1 t (hsub ht))
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hc.1 : (0:ℝ)< d) 3)).mpr
  rw [mul_comm, minimum_sum_as_weighted hc.1 (hc.1.trans_le hc.2.2.1)]
  exact rectangle_depletion I rowCount colCount (criticalTerm f) hc.1 (hc.1.trans_le hc.2.2.1)
    (by positivity) (Real.one_le_exp (by norm_num)) (hpow N le_rfl) hB
    (fun X h => (hsz X h).1) (fun X h => (hsz X h).2) H

/-- The unlabelled signed sum at density 1/4, with all row counts included. -/
noncomputable def firstCriticalMinimumTotal (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X ∈ bareMinimumInputs ε d T f, criticalTerm f X

/-- Absolute mass with the same critical-density weights as the signed sum. -/
noncomputable def firstCriticalMinimumMass (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X ∈ bareMinimumInputs ε d T f, |criticalTerm f X|

private theorem calibrated_critical_aspect_difference {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, |4*((m d:ℝ)/(d:ℝ)^2)-1| ≤
      (witness hε hu).width * inverseDegreeCube (degree ε) d := by
  let P := witness hε hu
  let δ := inverseDegreeCube (degree ε)
  filter_upwards [P.parameters,eventually_gt_atTop (0:ℕ)] with d hp hd
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hlow : (1-P.width*δ d)*(d:ℝ)^2/4 ≤ P.sampleMinus d := hp.2.2.1
  have hmid : (P.sampleMinus d:ℝ) ≤ (d:ℝ)^2/4 := hp.2.2.2.1
  have hhigh : (P.samplePlus d:ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 := hp.2.2.2.2.1
  have hplus : (d:ℝ)^2/4 ≤ P.samplePlus d := by
    have h := hp.2.2.2.2.2.1.1
    change 1/2 < 2*(P.samplePlus d:ℝ)/(d:ℝ)^2 at h
    have := (lt_div_iff₀ (sq_pos_of_pos hd0)).mp h
    linarith
  have hpos : 0 ≤ P.width*δ d := mul_nonneg (zero_le_one.trans P.width_ge_one) (Real.rpow_nonneg (by positivity) _)
  have hmul := mul_nonneg hpos (sq_nonneg (d:ℝ))
  rw [abs_le, ←mul_div_assoc]
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [le_div_iff₀ (sq_pos_of_pos hd0)]
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> change _ ≤ 4*(_ : ℝ)
    · linarith only [hlow]
    · linarith only [hplus,hmul]
  · apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ (sq_pos_of_pos hd0)]
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · linarith only [hmid,hmul]
    · linarith only [hhigh]

private theorem label_factor_deficit {d m N : ℕ} (hd : 0 < d) (hm : d ≤ m) (a b : ℕ)
    (ha : a ≤ N) (hb : b ≤ 2*N) :
    1-finiteLabelFactor d m b a ≤ 5*(N:ℝ)^2/d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  apply (finiteLabelFactor_deficit_le hd (hd.trans_le hm) b a).2.trans
  have h1 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg b)
    (by exact_mod_cast hb : (b:ℝ) ≤ 2*(N:ℝ)) 2) hp.le
  have h2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg a)
    (by exact_mod_cast ha : (a:ℝ) ≤ N) 2) hp.le
  have h3 := div_le_div_of_nonneg_left (sq_nonneg (a:ℝ)) hp (by exact_mod_cast hm : (d:ℝ) ≤ m)
  exact (add_le_add h1 (h3.trans h2)).trans_eq (by ring)

private theorem label_weight_error {d m N : ℕ} (hd : 0 < d) (hm : d ≤ m) {u E : ℝ}
    (hu : 0 ≤ u) (hE : ∀ k ≤ N, u^k ≤ E) (a b : ℕ) (ha : a ≤ N) (hb : b ≤ 2*N) :
    |finiteLabelRatio d b * finiteLabelRatio m a * u^a - 1| ≤
      E*((N:ℝ)*|u-1| + 5*(N:ℝ)^2/d) := by
  let F := finiteLabelFactor d m b a
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ E := (pow_nonneg hu a).trans (hE a ha)
  have hF := finiteLabelFactor_deficit_le hd (hd.trans_le hm) b a
  have hF' := label_factor_deficit hd hm a b ha hb
  have hgeom : |u^a-1| ≤ ((N:ℝ)*E)*|u-1| := by
    rw [← geom_sum_mul,abs_mul,abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hu i)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc _ ≤ ∑ _i ∈ Finset.range a, E := Finset.sum_le_sum fun i hi => hE i ((Finset.mem_range.mp hi).le.trans ha)
         _ = (a:ℝ)*E := by simp
         _ ≤ (N:ℝ)*E := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h0
  change |F*u^a-1| ≤ _
  rw [show F*u^a-1 = (u^a-1) - u^a*(1-F) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hu _) hF.1)]
  exact (add_le_add hgeom (mul_le_mul (hE a ha) hF' hF.1 h0)).trans_eq (by ring)

private theorem degree_freezing_rates {ε : ℝ} (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {d : ℕ} (hd : 1 ≤ d) :
    1/(degree ε d:ℝ)^2 ≤ (d:ℝ)^(-(1/6:ℝ)) ∧
      (degree ε d:ℝ)^2/(d:ℝ) ≤ 4*(d:ℝ)^(2*exponent ε-1) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨hl,hh⟩ := degree_bounds hu hd
  have hlow := (Real.rpow_le_rpow_of_exponent_le hd1 (show 1/12 ≤ exponent ε by unfold exponent; linarith)).trans hl
  have he (x : ℝ) : ((d:ℝ)^x)^2 = (d:ℝ)^(2*x) := by rw [← Real.rpow_mul_natCast hd0.le]; congr 1; ring
  constructor
  · apply (one_div_le_one_div_of_le (pow_pos (Real.rpow_pos_of_pos hd0 _) 2)
      (pow_le_pow_left₀ (by positivity) hlow 2)).trans_eq
    rw [he, show 2*(1/12:ℝ) = 1/6 by norm_num, Real.rpow_neg hd0.le, one_div]
  · apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hd0.le).trans_eq
    rw [mul_pow,he, mul_div_assoc, ← Real.rpow_sub_one hd0.ne', show (2:ℝ)^2 = 4 by norm_num]

private theorem calibrated_class_scales {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop,
      let N := 16*(witness hε hu).size d
      let u := 4*((m d:ℝ)/(d:ℝ)^2)
      (N:ℝ)*|u-1| ≤ A*(d:ℝ)^(-(1/6:ℝ)) ∧ 5*(N:ℝ)^2/d ≤ B*(d:ℝ)^(2*exponent ε-1) := by
  let P := witness hε hu
  let A := 16*(witnessCutoff+1)
  have hA : 0 ≤ A := by dsimp [A]; linarith [witnessCutoff_pos]
  have hw : 0 ≤ P.width := zero_le_one.trans P.width_ge_one
  refine ⟨A*P.width,20*A^2,by positivity,by positivity,?_⟩
  filter_upwards [calibrated_critical_aspect_difference hε hu fam, (degree_tendsto hu).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hdiff hK hd N u
  let k : ℝ := degree ε d
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (show 0 < degree ε d by omega)
  have hn : (N:ℝ) ≤ A*k := by
    dsimp only [N,A,k]
    push_cast
    linarith only [witness_size_le hε hu d]
  have hf := degree_freezing_rates hu hs hd
  change 1/k^2 ≤ _ ∧ k^2/(d:ℝ) ≤ _ at hf
  change |u-1| ≤ P.width*k^(-(3:ℝ)) at hdiff
  rw [Real.rpow_neg hk.le,Real.rpow_ofNat] at hdiff
  constructor
  · apply (mul_le_mul hn hdiff (abs_nonneg _) (mul_nonneg hA hk.le)).trans
    calc A*k*(P.width*(k^3)⁻¹) = (A*P.width)*(1/k^2) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hf.1 (mul_nonneg hA hw)
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
      (by norm_num : (0:ℝ) ≤ 5)) (Nat.cast_nonneg d)).trans
    calc 5*(A*k)^2/d = (5*A^2)*(k^2/d) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hf.2 (by positivity : (0:ℝ) ≤ 5*A^2)).trans_eq (by ring)

private theorem minimum_product_comparison {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (g : ℕ → ℝ) (η : ℝ)
    (he : ∀ X ∈ bareMinimumInputs ε d T f,
      |finiteLabelRatio d (colCount X)*finiteLabelRatio m (rowCount X)*(4*((m:ℝ)/(d:ℝ)^2))^(rowCount X) -
        g (rowCount X)| ≤ η) :
    |(d:ℝ)^3*firstUnpaidMinimumPatterns ε d m T f -
      ∑ X ∈ bareMinimumInputs ε d T f, g (rowCount X)*criticalTerm f X| ≤ η*firstCriticalMinimumMass ε d T f := by
  rw [minimum_sum_as_weighted hd hm, ← Finset.sum_sub_distrib,firstCriticalMinimumMass,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro X hX
  rw [show finiteLabelRatio d (colCount X)*(finiteLabelRatio m (rowCount X)*
    ((4*((m:ℝ)/(d:ℝ)^2))^(rowCount X)*criticalTerm f X)) - g (rowCount X)*criticalTerm f X =
    (finiteLabelRatio d (colCount X)*finiteLabelRatio m (rowCount X)*(4*((m:ℝ)/(d:ℝ)^2))^(rowCount X)
      - g (rowCount X))*criticalTerm f X by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (he X hX) (abs_nonneg _)

/-- Uniform comparison with the single signed sum at density 1/4. The
physical label correction gains d^(-1/6) against the absolute critical mass. -/
theorem calibrated_first_minimum_freezing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
        |(d:ℝ)^3 * firstUnpaidMinimumPatterns ε d (m d) T f - firstCriticalMinimumTotal ε d T f| ≤
          C*(d:ℝ)^(-(1/6:ℝ))*firstCriticalMinimumMass ε d T f := by
  obtain ⟨A,B,hA,hB,hsizes⟩ := calibrated_class_scales hε hu hs fam
  refine ⟨Real.exp 1*(A+B),by positivity,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_first_aspect_power hε hu fam,hsizes]
    with d hc hpow hsz f₀ f hsub T
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hc.1
  have e := Real.rpow_le_rpow_of_exponent_le hd1 (show 2*exponent ε-1 ≤ -(1/6:ℝ) by unfold exponent; linarith)
  have cost := hsz.2.trans (mul_le_mul_of_nonneg_left e hB)
  have h := minimum_product_comparison hc.1 (hc.1.trans_le hc.2.2.1) ε T f (fun _ => 1)
    (Real.exp 1*(A+B)*(d:ℝ)^(-(1/6:ℝ))) (by
      intro X hX
      have bnd := class_bounds (fun t ht => hc.2.2.2.2.1 t (hsub ht)) X hX
      apply (label_weight_error hc.1 hc.2.2.1 (by positivity) hpow _ _ bnd.1 bnd.2).trans
      exact (mul_le_mul_of_nonneg_left (add_le_add hsz.1 cost) (Real.exp_pos 1).le).trans_eq (by ring))
  simpa only [firstCriticalMinimumTotal,one_mul] using h

end EllipsoidFitting.Roadmap.ProfileEscape
