import roadmap.ellipsoid_clt_offset_escape
import roadmap.ellipsoid_clt_offset_deletion

/-!
# Gaussian bounded loss for atypical PSD directions

Control all choices of surviving rows by a finite union bound. If many
individual residuals exceed one, their bounded losses already give the
required estimate. Otherwise retain only residuals of size at most one
and apply the uniform Gaussian residual bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j q : ℕ}

/-! ## Trimming the residuals -/

def loss (x : ℝ) := 1 - Real.exp (-x^2)

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

theorem loss_le_sq (x : ℝ) : loss x ≤ x^2 := by
  unfold loss
  linarith [Real.add_one_le_exp (-x^2)]

theorem loss_min (x : ℝ) : min (x^2) 1 ≤ 2*loss x := by
  unfold loss
  rw [Real.exp_neg,← one_div]
  have hp : 0 < 1 + x^2 := by positivity
  have he : 1 / exp (x^2) ≤ 1 / (1+x^2) :=
    one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp (x^2)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) zero_le_two)
  field_simp
  rcases le_total (x^2) 1 with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg x]
  rw [min_eq_right h]
  linarith

private lemma trim {r : Fin j → ℝ} {a : ℝ} (hq : q ≤ j) (ha : a ≤ (q:ℝ)+1)
    (h : ∑ i, loss (r i) < a/2) :
    ∃ J : Finset (Fin j), J.card = j-q ∧ ∑ i ∈ J, r i ^ 2 < a := by
  let U := Finset.univ.filter fun i => 1 < r i ^ 2
  have hb (s : Finset (Fin j)) : ∑ i ∈ s, min (r i ^ 2) 1 < a := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => loss_min (r i))) ?_
    rw [← Finset.mul_sum]
    linarith [Finset.sum_le_univ_sum_of_nonneg (s := s) (fun i => loss_nonneg (r i))]
  have hu : U.card ≤ q := by
    have he : ∑ i ∈ U, min (r i ^ 2) 1 = (U.card:ℝ) := by
      refine (Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi =>
        min_eq_right (Finset.mem_filter.mp hi).2.le)).trans ?_
      simp
    have hh := (hb U).trans_le ha
    rw [he] at hh
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  obtain ⟨I,hI,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U) hu
    (by simpa using hq)
  refine ⟨Iᶜ,by rw [Finset.card_compl,Fintype.card_fin,hc],?_⟩
  refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) (hb Iᶜ)
  intro i hi
  refine (min_eq_left (le_of_not_gt fun hh => ?_)).symm
  exact Finset.mem_compl.mp hi (hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))

/-! ## Restricting independent Gaussian rows -/

private def keep (J : Finset (Fin j)) : Fin J.card ≃ J :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm

private lemma sum_keep (J : Finset (Fin j)) (f : Fin j → ℝ) :
    ∑ i : Fin J.card, f (keep J i) = ∑ i ∈ J, f i := by
  rw [(keep J).sum_comp (fun i : J => f i)]
  exact Finset.sum_attach J f

private lemma keep_law {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (J : Finset (Fin j)) :
    MeasurePreserving (fun Γ : Fin j → E => fun i => Γ (keep J i))
      (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have h1 : MeasurePreserving (fun Γ : Fin j → E => fun i : J => Γ i)
      (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) :=
    ⟨by fun_prop,by
      have h := Measure.infinitePi_map_restrict (fun _ : Fin j => μ) (I := J)
      rw [Measure.infinitePi_eq_pi] at h
      exact h⟩
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin J.card => μ)
    (keep J).symm
  refine (h2.comp h1).congr (by fun_prop) (.of_forall fun Γ => ?_)
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => E)
    (keep J).symm (fun k : J => Γ k) (keep J i)
  rw [Equiv.symm_apply_apply] at h
  exact h

private lemma norm_keep (J : Finset (Fin j)) (r : Fin j → ℝ) :
    ‖(toLp 2 (fun i => r (keep J i)) : V (Fin J.card))‖^2 = ∑ i ∈ J, r i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_keep J (fun i => r i ^ 2)



/-! ## Uniform Gaussian bounded loss -/

def lowLoss (S : Set (MatE d)) (z : Fin j → ℝ) (a : ℝ) : Set (Fin j → MatE d) :=
  {Γ | ∃ B ∈ S, ∑ i, loss (⟪Γ i,B⟫ + z i) < a/2}

private def lowEnergy (S : Set (MatE d)) (z : Fin j → ℝ) (a : ℝ) (J : Finset (Fin j)) :
    Set (Fin j → MatE d) :=
  {Γ | ∃ B ∈ S, ∑ i ∈ J, (⟪Γ i,B⟫ + z i)^2 < a}

private theorem survivor_bound {ζ δ ε a : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/8) (he : ε ≤ 1) (hsep : 2048*δ ≤ ζ^2)
    (hj : (d:ℝ)^2/4 * (1-δ) ≤ j) (ha : a ≤ (δ*d)^2)
    (z : Fin j → ℝ) (J : Finset (Fin j)) (hn : 0 < J.card) (hnj : (j:ℝ)*(1-δ) ≤ J.card)
    {S : Set (MatE d)} (hS : S.Nonempty)
    (hwidth : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ (d:ℝ)/2 - (d:ℝ)*ζ^2/64)
    (h : ∀ B ∈ S, ∃ T : MatE d, 1-δ ≤ ‖T‖^2 + ‖B‖^2 ∧ ‖T‖^2 + ‖B‖^2 ≤ 1+ε ∧
      (j:ℝ)*(‖T‖^2-δ) ≤ ∑ i ∈ J, (z i)^2) :
    (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowEnergy S z a J)
      ≤ 4 * exp (-((d:ℝ)*ζ^2/1024)^2/2) := by
  let v : V (Fin J.card) := toLp 2 fun i => z (keep J i)
  have H := atypical_residual hn hδ hsmall he hsep hj hnj v hS hwidth
    (by unfold v; rw [norm_keep]; exact h)
  refine le_trans ?_ H
  have hp := keep_law (stdGaussian (MatE d)) J
  refine (measureReal_mono ?_).trans (ENNReal.toReal_mono
    (measure_ne_top _ _) (hp.measure_preimage_le _))
  rintro Γ ⟨B,hB,hΓ⟩
  refine ⟨B,hB,?_⟩
  change ‖(toLp 2 fun i => ⟪Γ (keep J i),B⟫ + z (keep J i) : V (Fin J.card))‖ < δ*d
  have heq := norm_keep J (fun i => ⟪Γ i,B⟫ + z i)
  exact lt_of_not_ge fun hh => (not_le_of_gt (heq.trans_lt (hΓ.trans_le ha)))
    (pow_le_pow_left₀ (by positivity) hh 2)

/-- Trim `q` rows and retain the Gaussian lower bound for all competitors
simultaneously, with no dependence on the size of the competitor set. -/
theorem bounded_loss_tail {ζ δ ε a : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/8) (he : ε ≤ 1) (hsep : 2048*δ ≤ ζ^2)
    (hj : (d:ℝ)^2/4 * (1-δ) ≤ j) (ha : a ≤ (δ*d)^2)
    (hq : q < j) (hqn : (q:ℝ) ≤ j*δ) (haq : a ≤ (q:ℝ)+1)
    (z : Fin j → ℝ) {S : Set (MatE d)} (hS : S.Nonempty)
    (hwidth : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ (d:ℝ)/2 - (d:ℝ)*ζ^2/64)
    (h : ∀ J : Finset (Fin j), J.card = j-q → ∀ B ∈ S, ∃ T : MatE d,
      1-δ ≤ ‖T‖^2 + ‖B‖^2 ∧ ‖T‖^2 + ‖B‖^2 ≤ 1+ε ∧
      (j:ℝ)*(‖T‖^2-δ) ≤ ∑ i ∈ J, (z i)^2) :
    (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowLoss S z a) ≤
      (j:ℝ)^q * (4 * exp (-((d:ℝ)*ζ^2/1024)^2/2)) := by
  let F := Finset.univ.powersetCard (α := Fin j) (j-q)
  have hs : lowLoss S z a ⊆ ⋃ J ∈ F, lowEnergy S z a J := by
    rintro Γ ⟨B,hB,hΓ⟩
    obtain ⟨J,hJ,ht⟩ := trim hq.le haq (r := fun i => ⟪Γ i,B⟫ + z i) hΓ
    exact mem_iUnion₂.mpr ⟨J,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hJ⟩,B,hB,ht⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  let c := 4 * exp (-((d:ℝ)*ζ^2/1024)^2/2)
  refine le_trans (b := ∑ _ ∈ F, c) (Finset.sum_le_sum fun J hJ => ?_) ?_
  · have hJ' := (Finset.mem_powersetCard.mp hJ).2
    have hn : (j:ℝ)*(1-δ) ≤ J.card := by
      rw [hJ',Nat.cast_sub hq.le]
      linarith
    exact survivor_bound hδ hsmall he hsep hj ha z J (by omega) hn hS hwidth (h J hJ')
  rw [Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold c; positivity)
  have hc : F.card ≤ j^q := by
    unfold F
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,Nat.choose_symm hq.le]
    exact Nat.choose_le_pow j q
  exact_mod_cast hc

/-! ## Offsets generated by rank-one measurements -/

private lemma entropy_bound {η ζ : ℝ} (hj : 0 < j) (hj' : (j:ℝ) ≤ (d:ℝ)^2)
    (h : 4194304 * (η^6 * log j) ≤ ζ^4) :
    (j:ℝ)^⌊(j:ℝ)*η^6⌋₊ * (4 * exp (-((d:ℝ)*ζ^2/1024)^2/2)) ≤
      4 * exp (-((d:ℝ)^2 * ζ^4)/4194304) := by
  have hj0 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hl := log_nonneg hj0
  let q := ⌊(j:ℝ)*η^6⌋₊
  have he : (j:ℝ)^q = exp (q * log j) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hu : (q:ℝ)*log j ≤ (d:ℝ)^2 * (η^6 * log j) := by
    calc
      _ ≤ (j:ℝ)*η^6*log j := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hl
      _ ≤ (d:ℝ)^2*η^6*log j := by gcongr
      _ = _ := by ring
  rw [he,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  linarith only [hu,mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))]


def offsets (T : Mat d) (v : Fin j → Fin d → ℝ) (i : Fin j) :=
  frobInner (rankOneRow (v i)) T

def adequate (z : Fin j → ℝ) (η s : ℝ) : Prop :=
  ∀ J : Finset (Fin j), (Jᶜ.card:ℝ) ≤ j*η^2 →
    (j:ℝ) * (s^2 - 17*η) ≤ ∑ i ∈ J, (z i)^2

theorem inadequate_tail (j : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {T : Mat d} (hT : T.IsHermitian) (ht : ‖ofMat T‖ ≤ 1) :
    (Measure.pi fun _ : Fin j => stdGaussianPi d).real
      {v | ¬ adequate (offsets T v) η ‖ofMat T‖} ≤ exp (-(j:ℝ)*η^2) := by
  refine (measureReal_mono ?_).trans (rankOne_deletion_tail j hη hT ht)
  intro v hv
  unfold adequate at hv
  push Not at hv
  obtain ⟨J,hJ,h⟩ := hv
  exact ⟨J,hJ,h.le⟩

theorem adequate_loss_tail {η ζ ε : ℝ}
    (hη : 0 ≤ η) (hsmall : 17*η ≤ 1/8) (he : ε ≤ 1) (hsep : 2048*(17*η) ≤ ζ^2)
    (hj : 0 < j) (hlo : (d:ℝ)^2/4 * (1-17*η) ≤ j) (hhi : (j:ℝ) ≤ (d:ℝ)^2)
    (hentropy : 4194304 * (η^6 * log j) ≤ ζ^4)
    (z : Fin j → ℝ) {T : MatE d} (hz : adequate z η ‖T‖)
    {S : Set (MatE d)} (hS : S.Nonempty)
    (hwidth : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ (d:ℝ)/2 - (d:ℝ)*ζ^2/64)
    (h : ∀ B ∈ S, 1-17*η ≤ ‖T‖^2 + ‖B‖^2 ∧ ‖T‖^2 + ‖B‖^2 ≤ 1+ε) :
    (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowLoss S z (j*η^6)) ≤
      4 * exp (-((d:ℝ)^2 * ζ^4)/4194304) := by
  let q := ⌊(j:ℝ)*η^6⌋₊
  have h1 : η ≤ 1 := by linarith
  have hp : η^6 ≤ η^2 := pow_le_pow_of_le_one hη h1 (by decide)
  have hu : (q:ℝ) ≤ j * η^2 := (Nat.floor_le (by positivity : 0 ≤ (j:ℝ)*η^6)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hq : (q:ℝ) ≤ j*(17*η) := hu.trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hq' : q < j := by
    have h : (q:ℝ) < j := hq.trans_lt (by
      simpa using mul_lt_mul_of_pos_left (show 17*η < 1 by linarith) (show (0:ℝ) < j by positivity))
    exact_mod_cast h
  have ha : (j:ℝ)*η^6 ≤ (17*η*d)^2 := by
    refine (mul_le_mul hhi hp (by positivity) (by positivity)).trans ?_
    nlinarith [show 0 ≤ (d:ℝ)^2*η^2 by positivity]
  refine le_trans ?_ (entropy_bound hj hhi hentropy)
  refine bounded_loss_tail (by positivity) hsmall he hsep hlo ha hq' hq
    (Nat.lt_floor_add_one _).le z hS hwidth fun J hJ B hB => ?_
  refine ⟨T,?_⟩
  refine ⟨(h B hB).1,(h B hB).2,hz J ?_⟩
  rw [Finset.card_compl,Fintype.card_fin,hJ,Nat.sub_sub_self hq'.le]
  exact hu



/-! ## Expected optimum -/

def totalLoss (z : Fin j → ℝ) (Γ : Fin j → MatE d) (B : MatE d) :=
  ∑ i, loss (⟪Γ i,B⟫ + z i)

def bestLoss (S : Set (MatE d)) (z : Fin j → ℝ) (Γ : Fin j → MatE d) :=
  sInf (totalLoss z Γ '' S)

variable {S : Set (MatE d)} {z : Fin j → ℝ}

private theorem totalLoss_nonneg (z : Fin j → ℝ) (Γ : Fin j → MatE d) (B : MatE d) :
    0 ≤ totalLoss z Γ B := Finset.sum_nonneg fun _ _ => loss_nonneg _

private theorem totalLoss_bdd (S : Set (MatE d)) (z : Fin j → ℝ) (Γ : Fin j → MatE d) :
    BddBelow (totalLoss z Γ '' S) := by
  refine ⟨0,?_⟩
  rintro _ ⟨B,_,rfl⟩
  exact totalLoss_nonneg _ _ _

theorem bestLoss_nonneg (hS : S.Nonempty) (Γ : Fin j → MatE d) :
    0 ≤ bestLoss S z Γ := by
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨B,_,rfl⟩
  exact totalLoss_nonneg _ _ _

theorem bestLoss_le {B : MatE d} (hB : B ∈ S) (Γ : Fin j → MatE d) :
    bestLoss S z Γ ≤ totalLoss z Γ B :=
  csInf_le (totalLoss_bdd _ _ _) ⟨B,hB,rfl⟩

theorem bestLoss_lt (hS : S.Nonempty) (Γ : Fin j → MatE d) (a : ℝ) :
    bestLoss S z Γ < a ↔ ∃ B ∈ S, totalLoss z Γ B < a := by
  rw [bestLoss,csInf_lt_iff (totalLoss_bdd _ _ _) (hS.image _)]
  exact exists_mem_image

theorem measurable_bestLoss (hS : S.Nonempty) : Measurable (bestLoss S z) := by
  apply measurable_of_Iio
  intro a
  have he : bestLoss S z ⁻¹' Iio a = ⋃ B ∈ S, {Γ | totalLoss z Γ B < a} := by
    ext Γ
    simp only [mem_preimage,mem_Iio,bestLoss_lt hS,mem_iUnion,Set.mem_ofPred_eq,exists_prop]
  rw [he]
  refine IsOpen.measurableSet (isOpen_biUnion fun B _ => isOpen_lt ?_ continuous_const)
  unfold totalLoss loss
  fun_prop

theorem integrable_bestLoss (hS : S.Nonempty) {μ : Measure (Fin j → MatE d)} [IsFiniteMeasure μ] :
    Integrable (bestLoss S z) μ := by
  refine Integrable.of_bound (measurable_bestLoss hS).aestronglyMeasurable (j:ℝ)
    (.of_forall fun Γ => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg hS Γ)]
  obtain ⟨B,hB⟩ := hS
  refine (bestLoss_le hB Γ).trans ?_
  refine le_trans (b := ∑ _ : Fin j, (1:ℝ)) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  exact sub_le_self _ (Real.exp_pos _).le

theorem bestLoss_mean {η : ℝ} (hS : S.Nonempty) (hj : 0 < j)
    {μ : Measure (Fin j → MatE d)} [IsProbabilityMeasure μ]
    (h : μ.real (lowLoss S z (j*η^6)) ≤ 1/2) :
    η^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂μ := by
  have he : {Γ | (j:ℝ)*η^6/2 ≤ bestLoss S z Γ}ᶜ = lowLoss S z (j*η^6) := by
    ext Γ
    rw [mem_compl_iff,Set.mem_ofPred_eq,not_le,bestLoss_lt hS]
    rfl
  have hp : 1/2 ≤ μ.real {Γ | (j:ℝ)*η^6/2 ≤ bestLoss S z Γ} := by
    rw [← he,measureReal_compl (measurableSet_le measurable_const (measurable_bestLoss hS)),
      probReal_univ] at h
    linarith
  rw [integral_div,le_div_iff₀ (by positivity : (0:ℝ) < j)]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun Γ => bestLoss_nonneg hS Γ) (integrable_bestLoss hS) (j*η^6/2))
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (j:ℝ)*η^6)]

end EllipsoidFitting.CriticalCLT.Offset
