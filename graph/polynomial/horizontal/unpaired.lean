import graph.polynomial.horizontal.profile_asymptotics
import graph.polynomial.horizontal.native_moment
import graph.polynomial.critical_mass
import graph.polynomial.horizontal.chain_pairs
import quantitative.polynomial
import graph.polynomial.collision.critical_fourth
import graph.supported_wick_deficit_partition

/-!
# Unpaired

This module collects the following parts, each in its own section:

- `full_fourth`: The full horizontal collision fourth moment at polynomial tree cost
- `unpaired`: The remaining native horizontal fourth moment
-/

/-! ## `full_fourth` -/

section

/-! # The full horizontal collision fourth moment at polynomial tree cost -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin

/-- A geometric bound on any selection of physical deficit strata controls the
absolute Wick mass of exactly those strata. -/
theorem native_fourth_filtered_of_strata {d m n : ℕ} (hd : 1 ≤ d) (f : DerivationTree →₀ ℝ)
    (P : ℕ → Prop) {A : ℝ} (hA : 0 ≤ A)
    (hstrata : ∀ (C : Fin 4 → Bool) (z : ℕ), 2 ≤ z → P z →
      16*16^(12*z+36)*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0) ≤ A*(1/2:ℝ)^(z-2)) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), if P (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
      2*A := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let D (X : I) := (dimensionDeficit X.trees X.pattern).toNat
  let Z := (Finset.univ.image D).filter fun z => 2 ≤ z ∧ P z
  have hper (C : Fin 4 → Bool) : 16*(∑ X : I, if P (D X) then |collisionFourthTerm d m C X| else 0) ≤ 2*A := by
    let wt (X : I) := |collisionFourthTerm d m C X|
    let part (z : ℕ) := ∑ X : I, if D X=z then wt X else 0
    have hsum : (∑ z ∈ Z, part z) = ∑ X : I, if P (D X) then wt X else 0 := by
      dsimp only [part]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : collisionFourthTerm d m C X=0
      · simp [wt,h]
      · by_cases hp : P (D X)
        · have hz := collisionFourthTerm_deficit hd C X h
          have hmem : D X ∈ Z := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨X,Finset.mem_univ X,rfl⟩,⟨by dsimp only [D]; omega,hp⟩⟩
          simp [hmem,hp]
        · have hmem : D X ∉ Z := fun h => hp (Finset.mem_filter.mp h).2.2
          simp [hmem,hp]
    change 16*(∑ X : I, if P (D X) then wt X else 0) ≤ _
    rw [←hsum,Finset.mul_sum]
    apply finite_low_excess_mass_le hA 2 Z (fun _ hz => (Finset.mem_filter.mp hz).2.1)
    intro z hz
    let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
    let good (l : L) := nativeSectorDeficit l=z ∧ NativeSectorLive l
    have hstr := hstrata C z (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2
    have he : (∑ l : L, if good l then nativeSectorMass l else 0) =
        16^(12*z+36)*∑ l : L, @ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : good l
      · simp only [hl,ite_true,nativeSectorMass,hl.1,sectorWeight]
      · simp [hl]
    have raw : part z ≤ ∑ l : L, if good l then nativeSectorMass l else 0 := by
      convert collisionFourthTerm_sum_abs_le_native_sector (f:=f) (n:=n) (m:=m) hd C (fun t => t=z) using 1
      · apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
        intro X _
        split <;> rfl
      · apply Finset.sum_congr rfl
        intro l _
        split <;> rfl
    rw [he] at raw
    exact (mul_le_mul_of_nonneg_left raw (by norm_num : (0:ℝ)≤16)).trans (by simpa only [mul_assoc] using hstr)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rw [hc] at h
  change _ ≤ 2*A
  norm_num only [Nat.cast_ofNat] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp h

/-- A bound for each physical deficit stratum controls the full Wick expansion at
one level. The scale `A` can depend on the degree, word length, and dimension. -/
theorem native_fourth_of_strata {d m n : ℕ} (hd : 1 ≤ d) (f : DerivationTree →₀ ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hstrata : ∀ (C : Fin 4 → Bool) (z : ℕ), 2 ≤ z →
      16*16^(12*z+36)*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0) ≤ A*(1/2:ℝ)^(z-2)) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
      2*A := by
  simpa only [ite_true] using native_fourth_filtered_of_strata hd f (fun _ => True) hA (fun C z hz _ => hstrata C z hz)

/-- At every supported level, sum over every original word, centering sector,
overlap pattern, and surviving Wick pairing, with absolute values. -/
theorem native_fourth_bound {d m n N S : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hR : 2*N ≤ m) (hC : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hbig : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ))
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
      2*(d:ℝ)^(-(1/4):ℝ) := by
  apply native_fourth_of_strata hd f (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro C z hz
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let good (l : L) := nativeSectorDeficit l=z ∧ NativeSectorLive l
  have hc (l : L) (hl : good l) : ∃ P : ProfileSpace z m d, ProfileFits N P (recoveredSectorTables l) := by
    obtain ⟨hlz,hLive⟩ := hl
    obtain ⟨W,hW⟩ := hLive.witness
    have hq := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hW
    change 2 ≤ dimensionDeficit (fun i => (l.1 i).val) l.2.val.pattern at hq
    exact native_sector_profile_cover l W z (by unfold nativeSectorDeficit at hlz; omega) hs hN
  exact profile_stratum hd hn hz hm hm' hR hC hvol hbig hγ hcal f hf hs hv hN C (alternatingFlip 2) good hc

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `unpaired` -/

section

/-! # The remaining native horizontal fourth moment

The logarithmic cutoff applies to the total cost of the unpaired blocks
per unit of deficit. The full retained witness is used for every clean
pair, including pairs of individual tree cost at the polynomial cutoff. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance

local notation "J" => polynomialEscapeLength polynomialDegree
local notation "K" => polynomialDegree
local notation "S" => polynomialWitness.size

private noncomputable abbrev localVertexCap (d : ℕ) := 3*S d+1

/-- Endpoint marks at the actual retained vertex cutoff in the four-copy expansion. -/
noncomputable def horizontalFourthMarks (n d : ℕ)
    (code : Fin 4 → LiteralIntervalMarkCode (n+1) (localVertexCap d)) :=
  rectangularEndpointMarkFamily (n:=n) (alternatingFlip 2) code

private noncomputable def unpairedCutoff (d z : ℕ) := min (28*S d*z) (horizontalLogCutoff d*z)

/-- A native Wick input whose marked quotient has short total unpaired cost.
The deficit and its lower bound are intrinsic to any marked survivor. -/
def ShortUnpairedInput {n : ℕ} {f : DerivationTree →₀ ℝ} (d : ℕ)
    (X : SupportedOriginalWickInput f (4*(n+2))) : Prop :=
  ∃ (hd : 0 < d) (z : ℕ) (hp : OrientedReferenceMarkedSurvivorProperty (q:=2) (n:=n)
      (flip:=alternatingFlip 2) (d:=d) (δ:=z) (horizontalFourthMarks n d) X),
    markedSurvivorUnpairedCost (f:=f) (q:=2) (n:=n) (δ:=z) (flip:=alternatingFlip 2) (marks:=horizontalFourthMarks n d) hd ⟨X,hp⟩ ≤ unpairedCutoff d z

/-- For every surviving marked diagram, the test is precisely the logarithmic
cutoff on unpaired cost per unit of dimension deficit. -/
theorem shortUnpairedInput_iff_of_survivor {n d z : ℕ} {f : DerivationTree →₀ ℝ}
    (hd : 0 < d) (hcost : ∀ t ∈ f.support, t.cost ≤ S d)
    (X : OrientedReferenceMarkedSurvivorInput f 2 n d z (flip:=alternatingFlip 2) (horizontalFourthMarks n d)) :
    ShortUnpairedInput d X.val ↔ markedSurvivorUnpairedCost hd X ≤ horizontalLogCutoff d*z := by
  constructor
  · rintro ⟨_,z',hp,hu⟩
    have he : z'=z := by exact_mod_cast hp.deficit.symm.trans X.property.deficit
    subst z'
    exact hu.trans (Nat.min_le_right _ _)
  · intro hu
    exact ⟨hd,z,X.property,Nat.le_min.mpr ⟨markedSurvivorUnpairedCost_le hd X hcost,hu⟩⟩

/-- Signed contribution outside both the paid-deficit region and the
short-unpaired-word region, with all sixteen fourth-moment sectors. -/
noncomputable def largeUnpairedFourthMoment (d m L : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 L, ∑ C : Fin 4 → Bool,
    ∑ X : SupportedOriginalWickInput f (4*(s-1+2)),
      if PaidCollisionDeficit d X ∨ ShortUnpairedInput d X then 0 else collisionFourthTerm d m C X

/-- Finite bound on the absolute error from removing the short unpaired
contribution from the native unpaid fourth moment. -/
theorem unpaid_sub_largeUnpaired_fourth {m : ℕ → ℕ} {γ : ℕ → ℝ} (f : ℕ → DerivationTree →₀ ℝ)
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2=γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hf : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t ∧ t.cost ≤ S d)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1) :
    ∀ᶠ d in atTop, |unpaidCollisionFourthMoment d (m d) (J d) (f d) -
      largeUnpairedFourthMoment d (m d) (J d) (f d)| ≤ 32*(J d:ℝ)*(d:ℝ)^(-(1/4):ℝ) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (8:ℕ),hcal,hf,hm,horizontalProfile_sample_dimensions,
    horizontalProfileVolume_bound,hlarge.eventually_ge_atTop ((2:ℝ)^440)] with d hd hc hF hM hdim hvol hbig
  have hdpos : 0 < (d:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr hdim.1)
  have hlo := (le_div_iff₀ hdpos).mp (show (1:ℝ)/8 ≤ (m d:ℝ)/(d:ℝ)^2 by linarith only [hc.1,hc.2.1])
  have hhi := (div_le_iff₀ hdpos).mp (show (m d:ℝ)/(d:ℝ)^2 ≤ 1 by linarith only [hc.1,hc.2.2])
  have hmlo : d^2 ≤ 8*m d := by exact_mod_cast (show (d:ℝ)^2 ≤ 8*(m d:ℝ) by linarith only [hlo])
  have hmhi : m d ≤ d^2 := by exact_mod_cast (show (m d:ℝ) ≤ (d:ℝ)^2 by linarith only [hhi])
  have hdm : d ≤ m d := by
    have h := Nat.mul_le_mul_right d hd
    rw [←pow_two] at h
    omega
  unfold unpaidCollisionFourthMoment largeUnpairedFourthMoment
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _s ∈ Finset.Ico 1 (J d), 2*(d:ℝ)^(-(1/4):ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      have hlen : 2*((s-1+1)*S d)+1 ≤ horizontalProfileVolume d := by
        have hJ := (Finset.mem_Ico.mp hs).2
        unfold horizontalProfileVolume
        rw [Nat.mul_comm (s-1+1) (S d),←Nat.mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      apply le_trans _ (HorizontalPins.native_fourth_bound hdim.1 hdim.2.1 hmlo hmhi
        (hdim.2.2.1.trans hdm) hdim.2.2.1 hvol hbig (by linarith only [hc.2.1] : 0 ≤ γ d)
        hc.1.le (f d) (fun t ht => (hF t ht).1) (fun t ht => (hF t ht).2) hM hlen)
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun C _ => ?_)
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun X _ => ?_)
      by_cases hp : PaidCollisionDeficit d X <;> by_cases hu : ShortUnpairedInput d X <;> simp [hp,hu]
    _ ≤ 32*(J d:ℝ)*(d:ℝ)^(-(1/4):ℝ) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      have hj : ((J d-1:ℕ):ℝ) ≤ J d := by exact_mod_cast Nat.sub_le (J d) 1
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      linarith [Nat.cast_nonneg (α:=ℝ) (J d)]

/-- On either calibrated sample, the signed fourth-moment residual may be
restricted to diagrams with large unpaired cost and unpaid dimension deficit. -/
theorem largeUnpaired_fourth_error (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) {γ : ℕ → ℝ}
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2=γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hc : ∀ᶠ d in atTop, c d 1=0 ∧ ∀ i, |c d i| ≤ 5)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d)
      (retained (c d) (K d) (12*K d+2) (S d)) ≤ 1) :
    Tendsto (fun d => let f := retained (c d) (K d) (12*K d+2) (S d)
      (K d:ℝ)^20 * (randomCollisionFourthMoment d (m d) (J d) f -
        largeUnpairedFourthMoment d (m d) (J d) f)) atTop (𝓝 0) := by
  let f := fun d => retained (c d) (K d) (12*K d+2) (S d)
  have hf : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t ∧ t.cost ≤ S d := by
    filter_upwards [hc] with d h t ht
    exact ⟨retained_support_proper _ _ _ _ h.1 t ht,retained_support_cost _ _ _ _ t ht⟩
  have hfinite := unpaid_sub_largeUnpaired_fourth f hcal hf hm
  have hdiff : Tendsto (fun d => (K d:ℝ)^20 * (unpaidCollisionFourthMoment d (m d) (J d) (f d) -
      largeUnpairedFourthMoment d (m d) (J d) (f d))) atTop (𝓝 0) := by
    have hlim := ((tendsto_rpow_neg_atTop unpairedDecay_pos).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2048^20*32)
    rw [mul_zero] at hlim
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hfinite,horizontal_log_budget,eventually_gt_atTop (0:ℕ)] with d hd hJ hp
    have hdp : (0:ℝ)< d := by exact_mod_cast hp
    have hK := pow_le_pow_left₀ (Nat.cast_nonneg (K d) : (0:ℝ) ≤ _) (polynomialDegree.bounds hp).2 20
    have hj : (J d:ℝ) ≤ (d:ℝ)^levelExponent := by linarith only [hJ.2]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    apply (mul_le_mul hK (hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ)≤32)) (Real.rpow_nonneg hdp.le _)))
      (abs_nonneg _) (by positivity)).trans_eq
    rw [mul_pow,←Real.rpow_natCast ((d:ℝ)^polynomialExponent),←Real.rpow_mul hdp.le]
    have he : (d:ℝ)^(polynomialExponent*(20:ℕ))*(d:ℝ)^levelExponent*(d:ℝ)^(-(1/4):ℝ) =
        (d:ℝ)^(-unpairedDecay) := by
      rw [←Real.rpow_add hdp,←Real.rpow_add hdp]; congr 1; unfold unpairedDecay; push_cast; ring
    change _ = (2048^20*32:ℝ)*(d:ℝ)^(-unpairedDecay)
    rw [←he]
    ring
  have hpaid := unpaid_fourth_error m c (hcal.mono fun _ h => by linarith only [h.1,h.2.2])
    (hc.mono fun _ h => h.2)
  have ht := hpaid.add hdiff
  rw [zero_add] at ht
  apply ht.congr'
  exact .of_forall fun d => by dsimp [f]; ring

theorem horizontal_collision_of_largeUnpaired_fourth (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) {γ : ℕ → ℝ}
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2=γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hc : ∀ᶠ d in atTop, c d 1=0 ∧ ∀ i, |c d i| ≤ 5)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d)
      (retained (c d) (K d) (12*K d+2) (S d)) ≤ 1)
    (hlarge : Tendsto (fun d => (K d:ℝ)^20 * largeUnpairedFourthMoment d (m d) (J d)
      (retained (c d) (K d) (12*K d+2) (S d))) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 < ‖randomCollisionPart
        (retained (c d) (K d) (12*K d+2) (S d)) s v‖}) atTop (𝓝 0) := by
  apply polynomial_random_collision_of_fourth
  have ht := (largeUnpaired_fourth_error m c hcal hc hm).add hlarge
  rw [zero_add] at ht
  apply ht.congr'
  exact .of_forall fun d => by dsimp; ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
