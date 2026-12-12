import roadmap.critical_quarter_activation
import roadmap.critical_marked_fourth_floor

/-!
# First marked collision on the calibrated samples

The full finite-label terminal coefficient approaches one at rate `1/d`.
The short input loses order `(1+T)⁻³` for the logarithmic marked cutoff.
Their difference therefore has fourth trace at least a constant times
`1/(d (1+T)^12)` at the first location.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin
  OriginalEstimatesProof ActualMixedCollision ShortCollision FramedShape VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem terminal_le_leadingVariance {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ) :
    normTerminalCoefficient γ f d m ≤ leadingVariance γ f := by
  rw [normTerminalCoefficient,weightedCovariance_eq_classes,leadingVariance_eq_sum_class_squares]
  apply Finset.sum_le_sum
  intro C _
  have hr : classTerminalRatio d m C ≤ 1 :=
    (mul_le_of_le_one_right (finiteExtensionRatio_nonneg ..) (finiteExtensionRatio_le_one hd _ _)).trans
      (finiteExtensionRatio_le_one hm _ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Cactus.classWeight_nonneg hγ C) hr) (sq_nonneg _)

private theorem marked_cutoff_subpower {η b : ℝ} (hη : 0 < η) (hu : η ≤ 1/4)
    (hb : 0 < b) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ d : ℕ in atTop, ((markedTreeCutoff η d:ℝ)+1)^j ≤ (d:ℝ)^b := by
  let a := b/(j:ℝ)
  have ha : 0 < a := div_pos hb (Nat.cast_pos.mpr hj)
  have hlog := (isLittleO_log_rpow_atTop ha).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1), hpow.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with d hl hp hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_le_one.trans hd1
  have hL := Real.log_nonneg hd1
  have hlogd : Real.log d ≤ (d:ℝ)^a := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg hL,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0 _),one_mul] using hl
  have ht : (markedTreeCutoff η d:ℝ) ≤ (η/100)*Real.log d := Nat.floor_le (mul_nonneg (by positivity) hL)
  have hth : (markedTreeCutoff η d:ℝ)+1 ≤ (d:ℝ)^a := by
    change 2 ≤ (d:ℝ)^a at hp
    linarith only [ht,hlogd,hp,mul_le_mul_of_nonneg_right (by linarith : η/100 ≤ 1/2) hL]
  apply (pow_le_pow_left₀ (by positivity) hth j).trans_eq
  rw [←Real.rpow_mul_natCast hd0,show a*(j:ℝ)=b from div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hj.ne')]

/-- At the marked cutoff the short terminal coefficient stays measurably
below the full one, despite the finite-label correction to each. -/
theorem calibrated_marked_terminal_gap {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hη : 0 < η) (hηu : η ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let T := markedTreeCutoff η d
      let γ := aspect d (m d)
      1/(36864*((T:ℝ)+1)^3) ≤ normTerminalCoefficient γ f d (m d) -
        normTerminalCoefficient γ (shortInput T f) d (m d) := by
  let A : ℝ := 1+7*300000000
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (36864*A)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,calibrated_first_bias_inverse_dimension hε hu hs fam,
    calibrated_short_mass_gap hε hu hη hηu fam,marked_cutoff_subpower hη hηu (by norm_num : (0:ℝ)<1/2) 3
      (by decide),hlarge] with d ⟨hd,hm,hc,_,_,_⟩ hb hM ht hlarge
  let f := retainedWith ε c (witness hε hu).size d
  let T := markedTreeCutoff η d
  let t : ℝ := T+1
  let γ := aspect d (m d)
  let g := shortInput T f
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have ht0 : 0 < t := by dsimp [t]; positivity
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hfull := hb (fun _ _ => 0)
  rw [backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hm) (γ:=γ) (by dsimp [γ,aspect]; ring),
    norm_smul,norm_one,mul_one,Real.norm_eq_abs] at hfull
  change |normTerminalCoefficient γ f d (m d)-1| ≤ A/(d:ℝ) at hfull
  have hv : leadingVariance γ g ≤ 1-1/(18432*t^3) := by
    change orderedMass γ g ≤ 1-1/(18432*t^3) at hM
    dsimp only [g,f,retainedWith] at hM ⊢
    rw [shortInput_retained] at hM ⊢
    exact (retained_leadingVariance_eq _ _ _ _ hc γ).le.trans hM
  have hshort := (terminal_le_leadingVariance hd (hd.trans_le hm) (γ:=γ) (by dsimp [γ,aspect]; positivity) g).trans hv
  have hdprod : 36864*A*t^3 ≤ d := by
    apply (mul_le_mul (show 36864*A ≤ (d:ℝ)^(1/2:ℝ) from hlarge) ht (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_add hd0,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  have hbudget : A/(d:ℝ) ≤ 1/(36864*t^3) := by
    apply (div_le_div_iff₀ hd0 (by positivity)).mpr
    linarith only [hdprod]
  have he : 1/(18432*t^3) = 2*(1/(36864*t^3)) := by field_simp; ring
  rw [he] at hshort
  change 1/(36864*t^3) ≤ normTerminalCoefficient γ f d (m d) - normTerminalCoefficient γ g d (m d)
  linarith only [(abs_le.mp hfull).1,hshort,hbudget]

/-- At the first marked location even the signed full-minus-short collision
has an unnormalized fourth-trace floor of order `1/(d (1+T)^12)`. -/
theorem calibrated_first_marked_fourth_floor {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hη : 0 < η) (hηu : η ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let T := markedTreeCutoff η d
      1/((4*36864^4:ℝ)*d*((T:ℝ)+1)^12) ≤ ∫ v : Fin (m d) → Fin d → ℝ,
        let A := randomCollisionPart f 1 v - randomCollisionPart (shortInput T f) 1 v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d) := by
  filter_upwards [calibrated_marked_terminal_gap hε hu hs hη hηu fam,
    calibrated_backtrack_inputs hε hu hs fam] with d hg ⟨hd,hm,_,_,_,_⟩
  let f := retainedWith ε c (witness hε hu).size d
  let T := markedTreeCutoff η d
  let t : ℝ := T+1
  let g := shortInput T f
  let z := normTerminalCoefficient (aspect d (m d)) f d (m d) - normTerminalCoefficient (aspect d (m d)) g d (m d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have ht : 0 < t := by dsimp [t]; positivity
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(36864*t^3)) (show 1/(36864*t^3) ≤ z from hg) 2
  have hquot : (1/(36864*t^3))^2/(2*d) ≤ z^2/((d:ℝ)+1) :=
    div_le_div₀ (sq_nonneg _) hsquare (by positivity) (by linarith only [hd1])
  apply le_trans _ (first_random_difference_fourth_lower hd (hd.trans_le hm) f g)
  change 1/((4*36864^4:ℝ)*d*t^12) ≤ d*(z^2/((d:ℝ)+1))^2
  calc
    _ = d*((1/(36864*t^3))^2/(2*d))^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot 2) hd0.le

/-- No fixed power `p > 1` bounds the first marked fourth trace by
`C d⁻ᵖ`, even after the short tree input has been subtracted. -/
theorem calibrated_first_marked_fourth_gt_power {ε η p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hη : 0 < η) (hηu : η ≤ 1/4) (hp : 1 < p)
    (C : ℝ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let g := shortInput (markedTreeCutoff η d) f
      C*(d:ℝ)^(-p) < ∫ v : Fin (m d) → Fin d → ℝ,
        let A := randomCollisionPart f 1 v - randomCollisionPart g 1 v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d) := by
  let q := (p-1)/2
  let b : ℝ := 4*36864^4
  have hq : 0 < q := by dsimp [q]; linarith
  have hlarge := ((tendsto_rpow_atTop hq).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (b*|C|)
  filter_upwards [calibrated_first_marked_fourth_floor hε hu hs hη hηu fam,
    marked_cutoff_subpower hη hηu hq 12 (by decide),hlarge,eventually_gt_atTop (0:ℕ)] with d hf ht hC hd
  let t : ℝ := (markedTreeCutoff η d:ℝ)+1
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; positivity
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hdp := Real.rpow_pos_of_pos hd0 q
  apply lt_of_lt_of_le _ hf
  change C*(d:ℝ)^(-p) < 1/(b*d*t^12)
  rw [Real.rpow_neg hd0.le, ←div_eq_mul_inv, div_lt_div_iff₀ (Real.rpow_pos_of_pos hd0 _) (by positivity), one_mul]
  calc
    C*(b*d*t^12) ≤ |C| *(b*d*t^12) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (b*|C|)*t^12*d := by ring
    _ ≤ (b*|C|)*(d:ℝ)^q*d := by gcongr
    _ < (d:ℝ)^q*(d:ℝ)^q*d := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC hdp) hd0
    _ = (d:ℝ)^p := by
      rw [←Real.rpow_add hd0, ←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_mul hd0.le,←Real.rpow_add hd0,Real.rpow_one]
      congr 1
      dsimp [q]
      ring

end EllipsoidFitting.Roadmap
