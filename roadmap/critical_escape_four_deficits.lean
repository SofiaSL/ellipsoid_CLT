import roadmap.critical_escape_paired_rows
import roadmap.critical_escape_head_budget

/-! # Removing deficit six from the signed escape estimate

Each of the four heads pays for at least one incidence in every surviving
Wick diagram. The resulting budget is summable at deficit six throughout
the calibrated endpoint range. This leaves four explicit signed sums and
gives a degree-dependent choice of the first deficit controlled absolutely. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- Signed suffix contribution at a single deficit, after the head moments
pay for three powers in each head and the effective count still exceeds `k`. -/
noncomputable def headDenseStratum (z k T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    if (dimensionDeficit X.trees X.pattern).toNat=z ∧ (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      k < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    then collisionFourthTerm d m C X else 0

/-- The signed remainder below the first completely paid deficit `q`. -/
noncomputable def headDenseFourth (q T : ℕ) (k : ℕ → ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ z ∈ Finset.Ico 2 q,headDenseStratum z (k z) T ε d m n f

private theorem headDenseFourth_eq_wick (q T : ℕ) (k : ℕ → ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) :
    headDenseFourth q T k ε d m n f =
      ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
        let D := (dimensionDeficit X.trees X.pattern).toNat
        let E := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
        if (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧ 2 ≤ D ∧ D < q ∧ k D < E
        then collisionFourthTerm d m C X else 0 := by
  unfold headDenseFourth headDenseStratum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  simp only [ite_and,Finset.sum_ite_eq,Finset.mem_Ico]
  split_ifs <;> rfl

/-- At deficits below `q` only the first `k z` effective incidences are
covered. At larger deficits the geometric bound on all live terms suffices. -/
def headIncidenceBudget (q : ℕ) (k : ℕ → ℕ) (z : ℕ) := if z < q then k z else 6*z+12

/-- Signed, four-marked part of the suffix fourth trace through deficit six. -/
noncomputable def smallMarkedSuffixFourth (T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let z := (dimensionDeficit X.trees X.pattern).toNat
    if (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      2 ≤ z ∧ z < 7 then collisionFourthTerm d m C X else 0

/-- Fourth-root budgets for the marked suffix part at a prescribed tree cutoff. -/
def SmallMarkedSuffixTask (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
    smallMarkedSuffixFourth (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
      Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d),b d s) atTop (𝓝 0)

private theorem suffix_le_head_dense_add_sparse {ε : ℝ} {d m n S q T : ℕ} (hq : q ≤ 7)
    (k : ℕ → ℕ) (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d) :
    smallMarkedSuffixFourth T ε d m n f ≤ headDenseFourth q T k ε d m n f +
      ∑z ∈ Finset.Icc 2 6, sparseVolumeFourthWithHeads 3 z (headIncidenceBudget q k z) d m (n+1)
        (suffixVolumeCap ε d S) f := by
  let N := suffixVolumeCap ε d S
  let J := Finset.Icc 2 6
  let I := SupportedOriginalWickInput f (4*((n+1)+2))
  let D (X : I) := (dimensionDeficit X.trees X.pattern).toNat
  let E (X : I) := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  let V (X : I) := everyGroupVolume N (alternatingFlip 2) X.trees
  let K := headIncidenceBudget q k
  let R (C : Fin 4 → Bool) (X : I) (z : ℕ) := if V X ∧ D X=z ∧ E X ≤ K z then |collisionFourthTerm d m C X| else 0
  have hR C X z : 0 ≤ R C X z := by dsimp [R]; split_ifs <;> positivity
  have hsum : (∑z∈J,sparseVolumeFourthWithHeads 3 z (K z) d m (n+1) N f) =
      ∑ C : Fin 4 → Bool,∑ X : I, ∑z∈J,R C X z := by
    unfold sparseVolumeFourthWithHeads
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro C _; rw [Finset.sum_comm]
  rw [hsum,headDenseFourth_eq_wick,smallMarkedSuffixFourth,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  let v := collisionFourthTerm d m C X
  let fits := everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees
  change (if fits ∧ 2 ≤ D X ∧ D X < 7 then v else 0) ≤
    (if fits ∧ 2 ≤ D X ∧ D X < q ∧ k (D X) < E X then v else 0) + ∑z∈J,R C X z
  have hr := Finset.sum_nonneg (s:=J) (fun z _ => hR C X z)
  by_cases h : fits ∧ 2 ≤ D X ∧ D X < 7
  · obtain ⟨hf,hl,hu⟩ := h
    by_cases hkeep : D X < q ∧ k (D X) < E X
    · simpa only [hf,hl,hu,hkeep,and_self,ite_true] using le_add_of_nonneg_right (a:=v) hr
    · simp only [hf,hl,hu,hkeep,and_false,and_self,ite_true,ite_false,zero_add]
      by_cases hz : v=0
      · simpa only [hz] using hr
      have hb : E X ≤ K (D X) := by
        dsimp only [K,headIncidenceBudget]
        split_ifs with hq'
        · exact le_of_not_gt (fun hh => hkeep ⟨hq',hh⟩)
        · have he : dimensionDeficit X.trees X.pattern=(D X : ℕ) := by
            dsimp only [D] at hl ⊢; omega
          exact live_paired_effective_incidences_le C X hz he
      have hv : V X := everySuffixFits_volume hs hn (alternatingFlip 2) X.1 hf.1
      have hmem : D X ∈ J := Finset.mem_Icc.mpr ⟨hl,by omega⟩
      have hh := Finset.single_le_sum (s:=J) (f:=R C X) (fun z _ => hR C X z) hmem
      exact (le_abs_self v).trans (by simpa only [R,hv,hb,true_and,and_self,ite_true] using hh)
  · have h' : ¬(fits ∧ 2 ≤ D X ∧ D X < q ∧ k (D X) < E X) := fun hh => h ⟨hh.1,hh.2.1,by omega⟩
    simpa only [ite_eq_right h,ite_eq_right h',zero_add] using hr

/-- A signed fourth-root budget for the effective dense strata below `q`
gives the suffix task whenever all omitted incidences satisfy the power bounds. -/
theorem suffix_task_of_head_budget {q : ℕ} (hq : q ≤ 7) (k : ℕ → ℕ)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p) (hp : p < 1)
    (hpow : ∀z∈Finset.Icc 2 6, (4+(headIncidenceBudget q k z:ℝ)/2)*p < (z:ℝ)-1)
    (T : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      headDenseFourth q (T d) k ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)) :
    SmallMarkedSuffixTask T ε m c (witness hε hu).size := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let f := retainedWith ε c (witness hε hu).size
  let K := headIncidenceBudget q k
  have hall : ∀ᶠ d : ℕ in atTop, ∀z∈Finset.Icc 2 6, ∀n : ℕ,
      sparseVolumeFourthWithHeads 3 z (K z) d (m d) n (N d) (f d) ≤ (d:ℝ)^(-4*p) := by
    exact (eventually_all_finset _).2 (fun z hz => calibrated_head_sparse_volume_fourth
      (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2 hε hu fam hκ hp (hpow z hz))
  refine ⟨fun d s => b d s+2*(d:ℝ)^(-p),?_,?_⟩
  · filter_upwards [hb,hall,calibrated_profile_inputs hε hu fam] with d hb hall ⟨hd,_,_,_,hs,_,_⟩ s hloc
    obtain ⟨hb0,hb4⟩ := hb s hloc
    obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hsum := Finset.sum_le_sum (s:=Finset.Icc 2 6) (fun z hz => hall z hz (s-2+1))
    rw [Finset.sum_const,show (Finset.Icc 2 6).card=5 by decide,nsmul_eq_mul] at hsum
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hx := Real.rpow_nonneg hd'.le (-p)
    refine ⟨add_nonneg hb0 (by positivity), (suffix_le_head_dense_add_sparse hq k (f d) hs (by omega : s-2+2 < levels ε d)).trans ?_⟩
    apply (add_le_add hb4 hsum).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_nonneg (pow_nonneg hb0 3) hx, mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb0 (pow_nonneg hx 3),pow_nonneg hx 4]
  · simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    simpa only [mul_zero,add_zero] using hlim.add ((escape_length_decay hε hu hκ).const_mul 2)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- The signed incidence-restricted task on deficits two through `q−1`. -/
def RemainingHeadDeficits (q : ℕ) (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
    headDenseFourth q (T d) (fun z => 12*z-20) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
      Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)

/-- The four deficits can be bounded separately, with a different fourth-root
budget at each location and deficit. -/
theorem remaining_head_deficits_of_separate {q : ℕ} (hq : q ≤ 6)
    (T : ℕ → ℕ) (ε : ℝ) (m S : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀z∈Finset.Ico 2 q, ∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b z d s ∧
      headDenseStratum z (12*z-20) (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b z d s)^4)
    (hlim : ∀z∈Finset.Ico 2 q, Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b z d s) atTop (𝓝 0)) :
    RemainingHeadDeficits q T ε m c S := by
  let Z := Finset.Ico 2 q
  let B := fun d s => ∑z∈Z,b z d s
  refine ⟨fun d s => 2*B d s,?_,?_⟩
  · filter_upwards [(eventually_all_finset _).2 hb] with d hd s hs
    have h0 : 0 ≤ B d s := Finset.sum_nonneg fun z hz => (hd z hz s hs).1
    refine ⟨by positivity,?_⟩
    have hterm (z) (hz : z∈Z) := (hd z hz s hs).2.trans (pow_le_pow_left₀ (hd z hz s hs).1
      (Finset.single_le_sum (s:=Z) (f:=fun j => b j d s) (fun j hj => (hd j hj s hs).1) hz) 4)
    apply (Finset.sum_le_sum (s:=Z) (fun z hz => hterm z hz)).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
    have hc : (Z.card:ℝ) ≤ 2^4 := by exact_mod_cast (show Z.card ≤ 2^4 by dsimp [Z]; rw [Nat.card_Ico]; omega)
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg h0 _)
  · have ht := tendsto_finsetSum Z (fun z hz => hlim z hz)
    simp only [Finset.sum_const_zero] at ht
    have he (d : ℕ) : (∑s∈Finset.Ico 2 (levels ε d), 2*B d s) = 2*∑z∈Z,∑s∈Finset.Ico 2 (levels ε d), b z d s := by
      dsimp only [B]; rw [←Finset.mul_sum,Finset.sum_comm]
    simpa only [he,mul_zero] using ht.const_mul 2

/-- A deficit threshold can be chosen at each degree exponent. Every
deficit at or above it has a summable absolute fourth-root budget. -/
theorem suffix_task_of_remaining_head_deficits {q : ℕ} (hq : 2 ≤ q) (hq6 : q ≤ 6)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : (3*(q:ℝ)+10)*exponent ε < (q:ℝ)-1)
    (T : ℕ → ℕ) (H : RemainingHeadDeficits q T ε m c (witness hε hu).size) :
    SmallMarkedSuffixTask T ε m c (witness hε hu).size := by
  have hden : 0 < 3*(q:ℝ)+10 := by positivity
  have hlimκ : exponent ε < min (1/6) (((q:ℝ)-1)/(3*q+10)) :=
    lt_min (by unfold exponent; linarith) ((lt_div_iff₀ hden).mpr ((mul_comm ..).trans_lt hκ))
  obtain ⟨p,hp,hlim⟩ := exists_between hlimκ
  obtain ⟨hp6,hpq⟩ := lt_min_iff.mp hlim
  obtain ⟨b,hb,hlim⟩ := H
  apply suffix_task_of_head_budget (by omega : q ≤ 7) _ hε hu fam hp (by linarith) _ T b hb hlim
  intro z hz
  obtain ⟨hz2,hz6⟩ := Finset.mem_Icc.mp hz
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz2
  by_cases hzq : z < q
  · simp only [headIncidenceBudget,ite_eq_left hzq,Nat.cast_sub (show 20 ≤ 12*z by omega),Nat.cast_mul,Nat.cast_ofNat]
    have h := mul_lt_mul_of_pos_left hp6 (by linarith : 0 < 6*(z:ℝ)-6)
    linarith only [h]
  · simp only [headIncidenceBudget,ite_eq_right hzq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have he := (lt_div_iff₀ hden).mp hpq
    have hzq' : (q:ℝ) ≤ z := by exact_mod_cast le_of_not_gt hzq
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hzq') (show 0 ≤ 1-3*p by linarith)]

end EllipsoidFitting.Roadmap
