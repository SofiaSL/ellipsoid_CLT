import roadmap.critical_escape_sparse_volume
import roadmap.critical_escape_window

/-! # Incidences in the remaining calibrated escape diagrams

At deficit `z` between two and six the localized absolute Wick mass of terms
with at most `12z−20` incidences is summable for every endpoint degree. This
removes a portion of each of the five signed strata in the window reduction.
At deficit six, a dense profile consists of eighteen column pins, each present
in exactly three groups, with no row pins. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalPins VerticalTailVariance HorizontalTasks
open private eventually_scaled_power escape_length_decay from roadmap.critical_escape_minimum_stratum
open private eventually_power_cap from roadmap.critical_profile_escape_rate
open private incidence_sum from roadmap.critical_profile_placement_mass

/-- The last deficit-six profiles have a single possible pin inventory. -/
theorem dense_six_inventory {r c N : ℕ} (M : PinMembership r c) (hv : Valid M N 6)
    (ht : TriplePins M) (hi : 52 < profileIncidences M) :
    r = 0 ∧ c = 18 ∧ profileIncidences M = 54 ∧ ∀i, (M.cols i).card = 3 := by
  let t := ∑u,rowCount M u
  let s := ∑u,colCount M u
  have hr : (∑i,(M.rows i).card) = t := by
    simpa only [t,rowCount,PinMembership.Rows,←Nat.card_eq_fintype_card] using incidence_sum M.rows
  have hc : (∑i,(M.cols i).card) = s := by
    simpa only [s,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have lower {n : ℕ} (A : Fin n → Finset ProfileGroup) (hA : ∀i, 3 ≤ (A i).card) :
      3*n ≤ ∑i,(A i).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hA i)
  have htr := (lower M.rows ht.1).trans_eq hr
  have hsc := (lower M.cols ht.2).trans_eq hc
  have hW : 2*t+s ≤ 54 := hv.incidences
  have hEq : 2*t+s = 4*r+2*c+18 := by simpa only [t,s,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using hv.surplus
  have hI : profileIncidences M = t+s := by rw [profileIncidences,Finset.sum_add_distrib]
  have hr0 : r=0 := by omega
  have ht0 : t=0 := by subst r; simpa using hr.symm
  refine ⟨hr0,by omega,by omega,?_⟩
  intro i
  have hsum : (∑j,((M.cols j).card-3)) = 0 := by
    have h₁ := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
      (fun j _ => Nat.sub_add_cancel (ht.2 j))
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin, Nat.nsmul_eq_mul,hc] at h₁
    omega
  have hi' := Finset.single_le_sum (f:=fun j : Fin c => (M.cols j).card-3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := ht.2 i
  omega

/-- Every surviving physical Wick term in the dense sixth stratum has eighteen
triple column pins and no row pin, before any reindexing of labels. -/
theorem dense_six_wick_inventory {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 6)
    (hi : 52 < profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2))) :
    (tripleGroupClasses (nativeRowGroups (p:=X.pattern) (alternatingFlip 2))).card = 0 ∧
    (tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card = 18 ∧
    profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) = 54 ∧
    ∀i, ((nativePinMembership (p:=X.pattern) (alternatingFlip 2)).cols i).card = 3 := by
  let flip := alternatingFlip 2
  let R := nativeRowGroups (p:=X.pattern) flip
  let G := nativeColGroups (p:=X.pattern) flip
  let M := nativePinMembership (p:=X.pattern) flip
  have hsect : recoveredPatternSector X.trees C flip X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,show ¬ recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern from h])
  obtain ⟨he,hb,hcnt⟩ := native_inventory_bounds hsect X.witness 6 hz
  let N := (tripleGroupClasses R).card + (tripleGroupClasses G).card
  have hV : Valid M N 6 := by
    refine ⟨fun u => ?_,fun u => ?_,he,hb,hcnt⟩
    · have hh := Fintype.card_subtype_le (fun i => u ∈ M.rows i)
      simp only [Fintype.card_fin] at hh
      change rowCount M u ≤ (tripleGroupClasses R).card at hh
      exact hh.trans (Nat.le_add_right ..)
    · have hh := Fintype.card_subtype_le (fun i => u ∈ M.cols i)
      simp only [Fintype.card_fin] at hh
      change colCount M u ≤ (tripleGroupClasses G).card at hh
      exact hh.trans (Nat.le_add_left ..)
  have hT : TriplePins M := ⟨fun i => (numberedClasses_range R _).mp ⟨i,rfl⟩,
    fun i => (numberedClasses_range G _).mp ⟨i,rfl⟩⟩
  exact dense_six_inventory M hV hT hi

/-- Absolute sparse mass in each of the five remaining localized deficits.
The cutoff uses the strict slack between the degree exponent and one sixth. -/
theorem calibrated_sparse_volume_fourth {z : ℕ} (h₂ : 2 ≤ z) (h₆ : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p) (hp : p < 1/6) :
    ∀ᶠ d : ℕ in atTop, ∀n : ℕ, sparseVolumeFourth z (12*z-20) d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by norm_num; linarith only [hp] : (1:ℝ)*p<1) hN
  have hsaving : p*((6*z-10:ℕ):ℝ)-((z-1:ℕ):ℝ) < -4*p := by
    interval_cases z <;> norm_num <;> linarith only [hp]
  have hrate := eventually_scaled_power (X:=N) sparseVolumeConstant (6*z-10) (z-1) hsaving hN
  filter_upwards [calibrated_profile_inputs hε hu fam,hdim,hrate] with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hdim hrate n
  have hNd : 16*N d ≤ d := by rw [pow_one] at hdim; exact_mod_cast hdim
  have hone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  have h := sparse_volume_fourth_bound (n:=n) (k:=12*z-20) hd hone hm (hNd.trans hdm) hNd
    (by unfold aspect; positivity) (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv h₂ h₆
  have he : (Real.sqrt (N d:ℝ))^(12*z-20) = (N d:ℝ)^(6*z-10) := by
    rw [show 12*z-20=2*(6*z-10) by omega, pow_mul, Real.sq_sqrt (Nat.cast_nonneg (N d))]
  rw [he] at h
  exact h.trans hrate

/-- Signed mass left at one suffix-restricted location after the sparse
families and the large deficits have been estimated absolutely. -/
noncomputable def denseSuffixFourth (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let z := (dimensionDeficit X.trees X.pattern).toNat
    let k := profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    if everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ z ∧ z < 7 ∧ 12*z-20 < k
    then collisionFourthTerm d m C X else 0

/-- The signed remaining diagrams in one prescribed deficit. -/
noncomputable def denseSuffixStratum (z : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    if (dimensionDeficit X.trees X.pattern).toNat=z ∧ everySuffixFits ε d (alternatingFlip 2) X.trees ∧
      12*z-20 < profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    then collisionFourthTerm d m C X else 0

/-- Exact partition into five signed sums over individual deficits. -/
theorem dense_suffix_eq_five (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) :
    denseSuffixFourth ε d m n f = ∑ z ∈ Finset.Icc 2 6,denseSuffixStratum z ε d m n f := by
  unfold denseSuffixFourth denseSuffixStratum
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  let D := (dimensionDeficit X.trees X.pattern).toNat
  let K := profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  let V := everySuffixFits ε d (alternatingFlip 2) X.trees
  change (∑ z ∈ Finset.Icc 2 6, if D=z ∧ V ∧ 12*z-20< K then collisionFourthTerm d m C X else 0) =
    if V ∧ 2 ≤ D ∧ D < 7 ∧ 12*D-20< K then collisionFourthTerm d m C X else 0
  simp only [ite_and,Finset.sum_ite_eq,Finset.mem_Icc]
  split_ifs <;> first | rfl | omega

private theorem suffix_below_le_dense_add_sparse {ε : ℝ} {d m n S : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d) :
    suffixBelowFourth 7 ε d m n f ≤ denseSuffixFourth ε d m n f +
      ∑z ∈ Finset.Icc 2 6, sparseVolumeFourth z (12*z-20) d m (n+1) (suffixVolumeCap ε d S) f := by
  let N := suffixVolumeCap ε d S
  let J := Finset.Icc 2 6
  let I := SupportedOriginalWickInput f (4*((n+1)+2))
  let D (X : I) := (dimensionDeficit X.trees X.pattern).toNat
  let K (X : I) := profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  let V (X : I) := everyGroupVolume N (alternatingFlip 2) X.trees
  let R (C : Fin 4 → Bool) (X : I) (z : ℕ) := if V X ∧ D X=z ∧ K X ≤ 12*z-20 then |collisionFourthTerm d m C X| else 0
  have hR C X z : 0 ≤ R C X z := by dsimp [R]; split_ifs <;> positivity
  have hsum : (∑z∈J,sparseVolumeFourth z (12*z-20) d m (n+1) N f) =
      ∑ C : Fin 4 → Bool,∑ X : I, ∑z∈J,R C X z := by
    unfold sparseVolumeFourth
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C _
    rw [Finset.sum_comm]
  rw [hsum]
  unfold suffixBelowFourth denseSuffixFourth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  change (if everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ D X ∧ D X < 7
    then collisionFourthTerm d m C X else 0) ≤
    (if everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ D X ∧ D X < 7 ∧ 12*D X-20 < K X
    then collisionFourthTerm d m C X else 0) + ∑ z∈J,R C X z
  have hr := Finset.sum_nonneg (s:=J) (fun z _ => hR C X z)
  by_cases h : everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ D X ∧ D X < 7
  · obtain ⟨hfit,hl,hu⟩ := h
    by_cases hlow : K X ≤ 12*D X-20
    · have hmem : D X ∈ J := Finset.mem_Icc.mpr ⟨hl,by omega⟩
      have hh := Finset.single_le_sum (s:=J) (f:=R C X) (fun z _ => hR C X z) hmem
      have hv : V X := everySuffixFits_volume hs hn (alternatingFlip 2) X.1 hfit
      have hbound := (le_abs_self (collisionFourthTerm d m C X)).trans
        (show |collisionFourthTerm d m C X| ≤ ∑z∈J,R C X z by simpa only [R,hv,hlow,true_and,and_self,ite_true] using hh)
      simpa only [hfit,hl,hu,not_lt_of_ge hlow,and_false,true_and,and_self,ite_true,ite_false,zero_add] using hbound
    · simpa [hfit,hl,hu,lt_of_not_ge hlow] using le_add_of_nonneg_right (a:=collisionFourthTerm d m C X) hr
  · have h' : ¬(everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ D X ∧ D X < 7 ∧ 12*D X-20 < K X) :=
      fun hh => h ⟨hh.1,hh.2.1,hh.2.2.1⟩
    simpa only [ite_eq_right h,ite_eq_right h',zero_add] using hr

/-- The sparse contribution to the five signed strata can be paid with a
summable uniform fourth-root budget at every calibrated endpoint. -/
theorem suffix_task_of_dense {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      denseSuffixFourth ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)) :
    SuffixDeficitTask ε m c (witness hε hu).size := by
  obtain ⟨p,hκ,hp⟩ := exists_between (show exponent ε < 1/6 by unfold exponent; linarith)
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let f := retainedWith ε c (witness hε hu).size
  have hsp (z : ℕ) (h₂ : 2 ≤ z) (h₆ : z ≤ 6) := calibrated_sparse_volume_fourth h₂ h₆ hε hu fam hκ hp
  have hall : ∀ᶠ d : ℕ in atTop, ∀z∈Finset.Icc 2 6, ∀n : ℕ,
      sparseVolumeFourth z (12*z-20) d (m d) n (N d) (f d) ≤ (d:ℝ)^(-4*p) := by
    exact (eventually_all_finset _).2 (fun z hz => hsp z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2)
  refine ⟨fun d s => b d s+2*(d:ℝ)^(-p),?_,?_⟩
  · filter_upwards [hb,hall,calibrated_profile_inputs hε hu fam] with d hb hall ⟨hd,_,_,_,hs,_,_⟩ s hloc
    obtain ⟨hb0,hb4⟩ := hb s hloc
    obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hsum := Finset.sum_le_sum (s:=Finset.Icc 2 6) (fun z hz => hall z hz (s-2+1))
    have hcard : (Finset.Icc 2 6).card = 5 := by decide
    rw [Finset.sum_const,hcard,nsmul_eq_mul] at hsum
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hx := Real.rpow_nonneg hd'.le (-p)
    refine ⟨add_nonneg hb0 (by positivity), (suffix_below_le_dense_add_sparse (f d) hs (by omega : s-2+2 < levels ε d)).trans ?_⟩
    apply (add_le_add hb4 hsum).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_nonneg (pow_nonneg hb0 3) hx, mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb0 (pow_nonneg hx 3),pow_nonneg hx 4]
  · simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    simpa only [mul_zero,add_zero] using hlim.add ((escape_length_decay hε hu hκ).const_mul 2)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProfileEscape
open Filter Topology

/-- The signed escape task on the dense part of each localized small deficit. -/
def DenseSuffixDeficitTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
    denseSuffixFourth ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d),b d s) atTop (𝓝 0)

/-- A separate signed fourth-root estimate for each of the five deficits
suffices. Each deficit may use its own location-dependent budget. -/
theorem dense_task_of_separate_strata (ε : ℝ) (m S : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (b : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀z∈Finset.Icc 2 6, ∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b z d s ∧
      denseSuffixStratum z ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b z d s)^4)
    (hlim : ∀z∈Finset.Icc 2 6, Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b z d s) atTop (𝓝 0)) :
    DenseSuffixDeficitTask ε m c S := by
  let Z := Finset.Icc 2 6
  let B := fun d s => ∑z∈Z,b z d s
  refine ⟨fun d s => 2*B d s,?_,?_⟩
  · filter_upwards [(eventually_all_finset _).2 hb] with d hd s hs
    have h0 : 0 ≤ B d s := Finset.sum_nonneg fun z hz => (hd z hz s hs).1
    refine ⟨by positivity,?_⟩
    rw [dense_suffix_eq_five]
    have hu (z) (hz : z∈Z) := (hd z hz s hs).2.trans (pow_le_pow_left₀ (hd z hz s hs).1
      (Finset.single_le_sum (s:=Z) (f:=fun j => b j d s) (fun j hj => (hd j hj s hs).1) hz) 4)
    apply (Finset.sum_le_sum (s:=Z) (fun z hz => hu z hz)).trans
    rw [Finset.sum_const,show Z.card=5 by decide,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat,mul_pow]
    linarith only [pow_nonneg h0 4]
  · have ht := tendsto_finsetSum Z (fun z hz => hlim z hz)
    simp only [Finset.sum_const_zero] at ht
    have he (d : ℕ) : (∑ s∈Finset.Ico 2 (levels ε d), 2*B d s) =
        2*∑z∈Z,∑s∈Finset.Ico 2 (levels ε d), b z d s := by
      dsimp only [B]
      rw [←Finset.mul_sum,Finset.sum_comm]
    simpa only [he,mul_zero] using ht.const_mul 2

/-- The small-deficit signed estimates at the stated incidence thresholds,
the simultaneous low-level estimate, and the two vertical estimates imply
both limits of the critical window for every positive external exponent. -/
theorem criticalWindow_of_dense_suffix_tasks
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (suffix : OnCalibratedFamilies DenseSuffixDeficitTask)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_suffix_deficit_tasks low _ base pairing
  intro τ hτ hu hs m c fam
  obtain ⟨b,hb,hlim⟩ := suffix hτ hu hs fam
  exact suffix_task_of_dense hτ hu fam b hb hlim

end EllipsoidFitting.Roadmap
