import roadmap.critical_vertical_tasks

/-!
# Motion of the projected identity against a deleted source

Restoring a Gaussian row changes the angular reference pairing even when the source is held
fixed at its deleted-sample value. On the full Gram window the absolute change is bounded by
a product of two fresh quadratic forms. If the deleted projected identity has bounded trace
and the deleted source has Frobenius norm at most `B`, this product has fixed-order moments
at scale `B/d²`. The receiver may depend arbitrarily on the deleted rows.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne CompressedLiftGram VerticalInverse GaussianRidgeMoments RemainingScaffold.FreshQuadraticGate
open private u12_frobInner_projPerp_comm from proof.tracefree_polar

variable {d m : ℕ}

/-- A fresh-row majorant for the change of the reference pairing with a frozen receiver. -/
noncomputable def frozenPairingMajorant (w : Fin m → Fin d → ℝ) (H : Mat d) (x : Fin d → ℝ) : ℝ :=
  100 * |x ⬝ᵥ (projPerp w (1 : Mat d) *ᵥ x)| * |x ⬝ᵥ (projPerp w H *ᵥ x)|

theorem frozen_pairing_change_le (r : Fin (m+1)) (w : Fin m → Fin d → ℝ) (H : Mat d)
    {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (x : Fin d → ℝ)
    (hg : feedbackWindow γ (r.insertNth x w)) :
    |frobInner (projPerp (r.insertNth x w) (1 : Mat d)) H - frobInner (projPerp w 1) H| ≤
      frozenPairingMajorant w H x := by
  let v : Fin (m+1) → Fin d → ℝ := r.insertNth x w
  have hrow : v r = x := Fin.insertNth_apply_same ..
  have hdel : deleteRow r v = w := by
    funext j
    exact Fin.insertNth_apply_succAbove r _ _ j
  obtain ⟨hG,hinv⟩ := gramMatrix_inverse_of_offdiag_window v hl hu hg
  have he := angular_pairing_increment r v hG H H
  dsimp only at he
  rw [hdel,hrow,sub_self] at he
  have hentry : |(gramMatrix v)⁻¹ r r| ≤ 100 := (abs_entry_le_l2_opNorm _ _ _).trans hinv
  change |frobInner (projPerp v 1) H - frobInner (projPerp w 1) H| ≤ _
  rw [he,frobInner_comm _ 0,frobInner_zero_left,zero_sub,abs_neg,abs_mul,abs_mul]
  unfold frozenPairingMajorant
  gcongr

private theorem quadratic_abs_pow_integrable (C : Mat d) (k : ℕ) :
    Integrable (fun x => |x ⬝ᵥ (C *ᵥ x)|^k) (gaussianPoint d) := by
  simpa only [Real.norm_eq_abs, abs_pow] using (integrable_gaussianPoint_quadratic_pow C k).norm

/-- Conditional even moments of the majorant, retaining all inverse powers of dimension.
The trace bound `4096` holds on the deleted Wishart event. -/
theorem frozen_pairing_majorant_moment (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (hY : (projPerp w (1 : Mat d)).trace ≤ 4096)
    (H : Mat d) (hH : H.IsSymm) {B : ℝ} (hB : 0 ≤ B) (he : frobInner H H ≤ B^2) (q : ℕ) :
    Integrable (fun x => (frozenPairingMajorant w H x)^(2*q)) (gaussianPoint d) ∧
    (∫ x, (frozenPairingMajorant w H x)^(2*q) ∂gaussianPoint d) ≤
      2*(26214400*(16*(q:ℝ)+2)^2*B/(d:ℝ)^2)^(2*q) := by
  let Y := projPerp w (1 : Mat d)
  let P := projPerp w H
  have hYY : frobInner Y Y = Y.trace := t11_frob_projPerp_one w hw
  have ht : 0 ≤ Y.trace := hYY ▸ frobInner_self_nonneg Y
  have htr : P.trace = frobInner Y H := by
    rw [show frobInner Y H = _ from u12_frobInner_projPerp_comm w hw (1 : Mat d) H, frobInner_one_left]
  have htP : |P.trace| ≤ 64*B := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,htr]
    apply (frobInner_sq_le_self_mul_self Y H).trans
    rw [hYY]
    exact (mul_le_mul hY he (frobInner_self_nonneg _) (by norm_num)).trans_eq (by ring)
  have hPe : frobInner P P ≤ (64*B)^2 := by
    have hp := frobInner_pythagoras w hw H
    change frobInner H H = _ + frobInner P P at hp
    nlinarith only [hp, he, frobInner_self_nonneg (projS w H), sq_nonneg B]
  let f := fun x : Fin d → ℝ => |x ⬝ᵥ (Y *ᵥ x)|^(2*q)
  let g := fun x : Fin d → ℝ => |x ⬝ᵥ (P *ᵥ x)|^(2*q)
  have hff : Integrable (fun x => (f x)^2) (gaussianPoint d) := by
    simpa only [f,←pow_mul] using quadratic_abs_pow_integrable Y (2*q*2)
  have hgg : Integrable (fun x => (g x)^2) (gaussianPoint d) := by
    simpa only [g,←pow_mul] using quadratic_abs_pow_integrable P (2*q*2)
  have hfg := integrable_mul_of_squares f g (by dsimp [f,g]; fun_prop) hff hgg
  let a := (16*(q:ℝ)+2)*4096/(d:ℝ)
  let b := (16*(q:ℝ)+2)*(64*B)/(d:ℝ)
  have hf : (∫ x, (f x)^2 ∂gaussianPoint d) ≤ 2*(a^(2*q))^2 := by
    have h := integral_gaussianPoint_quadratic_even_le Y (Matrix.isSymm_one.sub (projS_isSymm ..))
      (by norm_num : (0:ℝ) ≤ 4096) (by simpa [abs_of_nonneg ht] using hY)
      (by rw [hYY]; exact hY.trans (by norm_num)) (2*q)
    simpa only [f,a,←pow_mul,show 2*q*2=2*(2*q) by omega,Nat.cast_mul,Nat.cast_ofNat,
      show 8*((2:ℝ)*q)+2=16*q+2 by ring] using h
  have hg : (∫ x, (g x)^2 ∂gaussianPoint d) ≤ 2*(b^(2*q))^2 := by
    have h := integral_gaussianPoint_quadratic_even_le P (hH.sub (projS_isSymm ..))
      (by positivity : 0 ≤ 64*B) htP hPe (2*q)
    simpa only [g,b,←pow_mul,show 2*q*2=2*(2*q) by omega,Nat.cast_mul,Nat.cast_ofNat,
      show 8*((2:ℝ)*q)+2=16*q+2 by ring] using h
  have hprod : (∫ x, f x*g x ∂gaussianPoint d) ≤ 2*(a*b)^(2*q) :=
    integral_mul_le_of_square_bounds f g hff hgg hfg hf hg (by positivity)
      (by dsimp [a,b]; positivity) (by rw [mul_pow]; ring_nf; rfl)
  have hscale (x : Fin d → ℝ) : (frozenPairingMajorant w H x)^(2*q) =
      (100:ℝ)^(2*q)*(f x*g x) := by simp only [frozenPairingMajorant,f,g,Y,P,mul_pow,mul_assoc]
  simp_rw [hscale]
  refine ⟨hfg.const_mul _, ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (100:ℝ)^(2*q))).trans_eq
  rw [show (100:ℝ)^(2*q)*(2*(a*b)^(2*q)) = 2*(100*(a*b))^(2*q) by rw [mul_pow 100]; ring]
  congr 2
  dsimp [a,b]
  ring


/-- Freezing at the deleted source leaves just its pairing with the motion of the projector.
This estimate allows the restored source to depend on the new row without restriction. -/
theorem angular_pairing_change_sub_source_le (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (H : Mat d) (H₁ : (Fin d → ℝ) → Mat d) {γ : ℝ}
    (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (x : Fin d → ℝ) (hg : feedbackWindow γ (r.insertNth x w)) :
    let Y := projPerp (r.insertNth x w) (1 : Mat d)
    |(frobInner Y (H₁ x) - frobInner (projPerp w 1) H) - frobInner Y (H₁ x-H)| ≤
      frozenPairingMajorant w H x := by
  intro Y
  rw [frobInner_sub_right]
  convert frozen_pairing_change_le r w H hl hu x hg using 2
  ring

/-- A finite-dimensional tail for the same-sample pairing increment after the change
of the source has been subtracted. At moment order proportional to `log d`, a radius of
order `B (log d)² / d²` allows any fixed inverse-polynomial failure probability. -/
theorem angular_pairing_change_sub_source_tail {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (hd : 0 < d) (r : Fin (m+1)) (w : Fin m → Fin d → ℝ) (hw : IsUnit (gramMatrix w).det)
    (hY : (projPerp w (1 : Mat d)).trace ≤ 4096)
    (H : Mat d) (hH : H.IsSymm) {B : ℝ} (hB : 0 < B) (he : frobInner H H ≤ B^2)
    (H₁ : (Fin d → ℝ) → Mat d) (q : ℕ) :
    gaussianPoint d {x |
      let v : Fin (m+1) → Fin d → ℝ := r.insertNth x w
      let Y := projPerp v (1 : Mat d)
      feedbackWindow γ v ∧ 52428800*(16*(q:ℝ)+2)^2*B/(d:ℝ)^2 <
        |(frobInner Y (H₁ x) - frobInner (projPerp w 1) H) - frobInner Y (H₁ x-H)|} ≤
      ENNReal.ofReal (2*(1/2:ℝ)^(2*q)) := by
  let b := 26214400*(16*(q:ℝ)+2)^2*B/(d:ℝ)^2
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; positivity
  have h2 : 52428800*(16*(q:ℝ)+2)^2*B/(d:ℝ)^2 = 2*b := by dsimp [b]; ring
  obtain ⟨hi,hm⟩ := frozen_pairing_majorant_moment w hw hY H hH hB.le he q
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianPoint d)
    (frozenPairingMajorant w H) (fun x => by unfold frozenPairingMajorant; positivity)
    (2*q) hi (2*b) (2*b^(2*q)) (by positivity) hm
  apply (measure_mono (t := {x | 2*b < frozenPairingMajorant w H x}) ?_).trans
    (hp.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    obtain ⟨hg,hx⟩ := hx
    rw [h2] at hx
    exact hx.trans_le (angular_pairing_change_sub_source_le r w H H₁ hl hu x hg)
  · have hc : b/(2*b) = 1/2 := by field_simp
    apply le_of_eq
    rw [←hc,div_pow b (2*b),mul_div_assoc]


/-- For a moving source the exact energy of the deleted rank-one residual cancels one
inverse-Gram coefficient. This comparison holds even when `X` depends on the restored row. -/
theorem angular_motion_pairing_sq_le {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) (hg : feedbackWindow γ v) (X : Mat d) :
    let w := deleteRow r v
    let Y := projPerp w (1 : Mat d)
    (frobInner (projPerp v 1) X - frobInner Y X)^2 ≤
      100*(v r ⬝ᵥ (Y *ᵥ v r))^2*frobInner X X := by
  intro w Y
  let R := projPerp w (vecMulVec (v r) (v r))
  let a := (gramMatrix v)⁻¹ r r
  let z := v r ⬝ᵥ (Y *ᵥ v r)
  obtain ⟨hG,hinv⟩ := gramMatrix_inverse_of_offdiag_window v hl hu hg
  have hR : a*frobInner R R = 1 := inverse_gram_diagonal_mul_deleted_energy r v hG
  have ha : a ≤ 100 := (le_abs_self a).trans ((abs_entry_le_l2_opNorm _ _ _).trans hinv)
  have hsub := projPerp_deleted_row r v hG (1 : Mat d)
  change projPerp v (1 : Mat d) = Y - (a*z) • R at hsub
  rw [hsub,frobInner_comm (_-_) X,frobInner_sub_right,frobInner_comm X ((a*z) • R),
    frobInner_smul_left,frobInner_comm X Y]
  calc
    (frobInner Y X - (a*z)*frobInner R X - frobInner Y X)^2 =
        (a*z)^2*(frobInner R X)^2 := by ring
    _ ≤ (a*z)^2*(frobInner R R*frobInner X X) :=
      mul_le_mul_of_nonneg_left (frobInner_sq_le_self_mul_self R X) (sq_nonneg _)
    _ = a*z^2*frobInner X X := by
      linear_combination (a*z^2*frobInner X X)*hR
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (frobInner_self_nonneg X)


/-- The fresh angular cutoff in the interaction bound loses at most `2·4⁻ᑫ` on each
deleted sample satisfying the trace gate. It can therefore be imposed on polynomially
many rows by taking `q` proportional to `log d`. -/
theorem deleted_angular_quadratic_tail (hd : 0 < d) (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (hY : (projPerp w (1 : Mat d)).trace ≤ 4096) (q : ℕ) :
    gaussianPoint d {x | 8192*(8*(q:ℝ)+2)/(d:ℝ) <
      |x ⬝ᵥ (projPerp w (1 : Mat d) *ᵥ x)|} ≤ ENNReal.ofReal (2*(1/2:ℝ)^(2*q)) := by
  let Y := projPerp w (1 : Mat d)
  let b := (8*(q:ℝ)+2)*4096/(d:ℝ)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; positivity
  have hYY : frobInner Y Y = Y.trace := t11_frob_projPerp_one w hw
  have ht : 0 ≤ Y.trace := hYY ▸ frobInner_self_nonneg Y
  have hm := integral_gaussianPoint_quadratic_even_le Y (Matrix.isSymm_one.sub (projS_isSymm ..))
    (by norm_num : (0:ℝ) ≤ 4096) (by simpa [abs_of_nonneg ht] using hY)
    (by rw [hYY]; exact hY.trans (by norm_num)) q
  rw [show 8192*(8*(q:ℝ)+2)/(d:ℝ) = 2*b by dsimp [b]; ring]
  apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le _ _ (fun x => abs_nonneg _)
    (2*q) (quadratic_abs_pow_integrable Y _) (2*b) _ (by positivity) hm).trans
  apply ENNReal.ofReal_le_ofReal
  change 2*b^(2*q)/(2*b)^(2*q) ≤ _
  have hc : b/(2*b) = 1/2 := by field_simp
  apply le_of_eq
  rw [←hc,div_pow b (2*b),mul_div_assoc]

open ProperRecursion
open private delta_poly from roadmap.critical_mixed_leaf_covariance

/-- Squared interaction between the changes of the projector and the retained source, with
the full Gram window and the fresh quadratic-form cutoff used in the deletion estimate. -/
noncomputable def angularInteractionSq (r : Fin (m+1)) (γ u : ℝ) (H : FramedCombination)
    (v : Fin (m+1) → Fin d → ℝ) : ℝ :=
  let Y := projPerp (deleteRow r v) (1 : Mat d)
  let X := evaluateFramed v H - evaluateFramed (deleteRow r v) H
  if feedbackWindow γ v ∧ |v r ⬝ᵥ (Y *ᵥ v r)| ≤ u/(d:ℝ) then
    (frobInner (projPerp v 1) X - frobInner Y X)^2 else 0

private theorem activated_angular_interaction_cost (hd : 0 < d) (r : Fin (m+1))
    {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0) (hV : leadingVariance γ (retained c L D S) ≤ 1)
    (u : ℝ) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ((m+1:ℕ):ℝ)*(∫ v, angularInteractionSq r γ u H v ∂gaussianSample d (m+1)) ≤
      1600*u^2*FiniteForcing.costMoment γ f/(d:ℝ) := by
  intro f H
  let Δ := fun v : Fin (m+1) → Fin d → ℝ => evaluateFramed v H - evaluateFramed (deleteRow r v) H
  let E := fun v => frobInner (Δ v) (Δ v)
  have hE : Integrable E (gaussianSample d (m+1)) := by
    simp only [E, frobInner_eq_sum, ←sq]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact ((delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j)).pow 2).integrable
  let b := 100*(u/(d:ℝ))^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hlocal (v : Fin (m+1) → Fin d → ℝ) :
      (let Y := projPerp (deleteRow r v) (1 : Mat d)
       if feedbackWindow γ v ∧ |v r ⬝ᵥ (Y *ᵥ v r)| ≤ u/(d:ℝ) then
         (frobInner (projPerp v 1) (Δ v) - frobInner Y (Δ v))^2 else 0) ≤ b*E v := by
    dsimp only
    split_ifs with h
    · apply (angular_motion_pairing_sq_le hl hu r v h.1 (Δ v)).trans
      apply mul_le_mul_of_nonneg_right _ (frobInner_self_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 100)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.2 2
    · exact mul_nonneg hb (frobInner_self_nonneg _)
  have ht := integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => by
    dsimp only; split_ifs <;> positivity) (hE.const_mul b) (.of_forall hlocal)
  rw [integral_const_mul] at ht
  unfold angularInteractionSq
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (m+1))).trans
  rw [mul_left_comm]
  have he := ChainEnergy.deleted_source_energy hd r (by linarith : 0 ≤ γ) hcal c L D S K hc hV
  apply (mul_le_mul_of_nonneg_left he hb).trans_eq
  dsimp [b,f]
  field_simp
  ring


open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- On either actual calibrated family, summing the squared projector/source interaction
over every row costs at most `4.8·10¹¹ u²/d` on the stated cutoffs. -/
theorem calibrated_angular_interaction_cost {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {n : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu n c) :
    ∀ᶠ d in atTop, ∀ m : ℕ, n d = m+1 → ∀ u : ℝ,
      let γ := aspect d (n d)
      let H := source ε c (witness hε hu).size d
      (∑ r : Fin (m+1), ∫ v, angularInteractionSq r γ u H v ∂gaussianSample d (m+1)) ≤
        480000000000*u^2/(d:ℝ) := by
  let S := (witness hε hu).size
  have ha : AdmissibleFamily 0 1 n (fun d => aspect d (n d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range] with d hd hg m hm u
  let γ := aspect d (n d)
  let H := source ε c S d
  let U := 480000000000*u^2/(d:ℝ)
  have hn : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2 := by rw [←hm]; unfold γ aspect; ring
  have hb (r : Fin (m+1)) :
      (∫ v, angularInteractionSq r γ u H v ∂gaussianSample d (m+1)) ≤ U/((m+1:ℕ):ℝ) := by
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    apply (activated_angular_interaction_cost hd.1 r hg.1 hg.2 hcal (c d)
      (degree ε d) (12*degree ε d+2) (S d) (degree ε d) hd.2.2.1 hd.2.2.2.2.1 u).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    have h := mul_le_mul_of_nonneg_left hd.2.2.2.2.2 (show 0 ≤ 1600*u^2 by positivity)
    exact h.trans_eq (by ring)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [U]
  field_simp


/-- Fresh-row squared majorant averaged over a fixed deleted sample on its trace gate. -/
noncomputable def frozenSourceCost (H : FramedCombination) (w : Fin m → Fin d → ℝ) : ℝ :=
  if IsUnit (gramMatrix w).det ∧ (projPerp w (1 : Mat d)).trace ≤ 4096 then
    ∫ x, (frozenPairingMajorant w (evaluateFramed w H) x)^2 ∂gaussianPoint d else 0

/-- All rows together have vanishing squared projector-motion cost against the frozen
nonlinear source. The conditional moment absorbs the random Frobenius norm through the
actual deleted-sample source energy. -/
theorem calibrated_frozen_source_cost {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {n : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu n c) :
    ∀ᶠ d in atTop, ∀ m : ℕ, n d = m+1 →
      let H := source ε c (witness hε hu).size d
      ((m+1:ℕ):ℝ)*(∫ w, frozenSourceCost H w ∂gaussianSample d m) ≤
        64*(26214400*(18:ℝ)^2)^2/(d:ℝ) := by
  let S := (witness hε hu).size
  have ha : AdmissibleFamily 0 1 n (fun d => aspect d (n d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range,
    feedback_dimensions ha] with d hd hg hdim m hm
  let γ := aspect d (n d)
  let f := retainedWith ε c S d
  let H := source ε c S d
  let C := 2*(26214400*(18:ℝ)^2)^2/(d:ℝ)^4
  let E := fun w : Fin m → Fin d → ℝ => frobInner (evaluateFramed w H) (evaluateFramed w H)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have hE : Integrable E (gaussianSample d m) := by
    simp only [E,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable
  have hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2 := by
    have ht : (m:ℝ) ≤ (n d:ℝ) := by rw [hm]; push_cast; linarith
    exact (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq (by dsimp [γ,aspect]; ring)
  have hp : ∀ t ∈ f.support, Cactus.Proper t := retained_support_proper _ _ _ _ hd.2.2.1
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
  have hV := hd.2.2.2.2.1
  unfold retainedWith at hV
  rw [retained_leadingVariance_eq _ _ _ _ hd.2.2.1] at hV
  have he : (∫ w, E w ∂gaussianSample d m) ≤ 32*d :=
    near_source_energy hd.1 (by change 0 ≤ aspect d (n d); linarith only [hg.1]) hcal f hp hV
  have hcost (w : Fin m → Fin d → ℝ) : frozenSourceCost H w ≤ C*E w := by
    unfold frozenSourceCost
    split_ifs with h
    · have hX : 0 ≤ E w := frobInner_self_nonneg _
      have h := (frozen_pairing_majorant_moment w h.1 h.2 (evaluateFramed w H)
        (VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm w H hH)
        (Real.sqrt_nonneg (E w)) (Real.sq_sqrt hX).ge 1).2
      norm_num only [Nat.cast_one,mul_one,Nat.reduceMul,show (16:ℝ)+2=18 by norm_num] at h
      refine h.trans_eq ?_
      dsimp [C]
      rw [div_pow,mul_pow,Real.sq_sqrt hX]
      ring
    · exact mul_nonneg hC (frobInner_self_nonneg _)
  have hi := integral_mono_of_nonneg (.of_forall fun w => by
    unfold frozenSourceCost; split_ifs <;> first | exact integral_nonneg fun _ => sq_nonneg _ | rfl)
    (hE.const_mul C) (.of_forall hcost)
  rw [integral_const_mul] at hi
  have hn : ((m+1:ℕ):ℝ) ≤ (d:ℝ)^2 := by rw [←hm]; exact_mod_cast hdim.2.1
  have hnn : 0 ≤ ∫ w, frozenSourceCost H w ∂gaussianSample d m := integral_nonneg fun w => by
    unfold frozenSourceCost
    split_ifs
    · exact integral_nonneg fun _ => sq_nonneg _
    · exact le_rfl
  apply (mul_le_mul hn (hi.trans (mul_le_mul_of_nonneg_left he hC)) hnn (sq_nonneg _)).trans_eq
  dsimp [C]
  field_simp
  ring


/-- Integrating the squared interaction with the changes of the source and projector over
the restored row needs no cutoff on that row's quadratic form. The source increment has
conditional fourth moment at most `9^4` times its squared conditional energy. -/
theorem angular_mixed_row_moment (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (hy : (projPerp w (1 : Mat d)).trace ≤ 4096)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let E := fun x : Fin d → ℝ =>
      let X := evaluateFramed (r.insertNth x w) H - evaluateFramed w H
      frobInner X X
    let Y := projPerp w (1 : Mat d)
    Integrable (fun x => (x ⬝ᵥ (Y *ᵥ x))^2*E x) (gaussianPoint d) ∧
    (∫ x, (x ⬝ᵥ (Y *ᵥ x))^2*E x ∂gaussianPoint d) ≤
      (162*(18*4096:ℝ)^2/(d:ℝ)^2)*(∫ x, E x ∂gaussianPoint d) := by
  intro H E Y
  let F := fun x : Fin d → ℝ => (x ⬝ᵥ (Y *ᵥ x))^2
  have hpoly : IsPolyFn (fun x : Fin 1 → Fin d → ℝ => E (x 0)) := by
    simp only [E,frobInner_eq_sum,←sq]
    refine IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => ?_
    obtain ⟨P,_,hP⟩ := ChainEnergy.row_increment_quartic r w f K i j
    exact (show IsPolyFn (fun x : Fin 1 → Fin d → ℝ =>
      (evaluateFramed (r.insertNth (x 0) w) H - evaluateFramed w H) i j) from
      ⟨P,fun x => (hP x).symm⟩).pow 2
  have hEp (k : ℕ) : Integrable (fun x => (E x)^k) (gaussianPoint d) :=
    ((measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) (Fin d → ℝ)).measurableEmbedding).mp (hpoly.pow k).integrable
  have hE : Integrable E (gaussianPoint d) := by simpa using hEp 1
  have hFF : Integrable (fun x => (F x)^2) (gaussianPoint d) := by
    simpa only [F,←pow_mul] using integrable_gaussianPoint_quadratic_pow Y 4
  have hFE := integrable_mul_of_squares F E
    ((show Measurable F by dsimp [F]; fun_prop).aestronglyMeasurable.mul hE.aestronglyMeasurable)
    hFF (hEp 2)
  refine ⟨hFE, ?_⟩
  have hYY : frobInner Y Y = Y.trace := t11_frob_projPerp_one w hw
  have ht : 0 ≤ Y.trace := hYY ▸ frobInner_self_nonneg Y
  have F4 : (∫ x, (F x)^2 ∂gaussianPoint d) ≤ 2*((18*4096:ℝ)/(d:ℝ))^4 := by
    have h := integral_gaussianPoint_quadratic_even_le Y (Matrix.isSymm_one.sub (projS_isSymm ..))
      (by norm_num : (0:ℝ) ≤ 4096) (by simpa [abs_of_nonneg ht] using hy)
      (by rw [hYY]; exact hy.trans (by norm_num)) 2
    norm_num only [Nat.cast_ofNat, show 8*(2:ℝ)+2=18 by norm_num, pow_abs_two_mul,Nat.reduceMul] at h
    simp only [show (4:ℕ)=2*2 from rfl,pow_abs_two_mul] at h
    simpa only [F,←pow_mul,show (18:ℝ)*4096=73728 by norm_num] using h
  have hE0 : 0 ≤ ∫ x, E x ∂gaussianPoint d := integral_nonneg fun _ => frobInner_self_nonneg _
  have E2 : (∫ x, (E x)^2 ∂gaussianPoint d) ≤ 9^4*(∫ x, E x ∂gaussianPoint d)^2 :=
    ChainEnergy.row_increment_fourth r w f K
  apply integral_mul_le_of_square_bounds F E hFF (hEp 2) hFE F4 E2 (by positivity) (by positivity)
  simp only [div_eq_mul_inv]
  ring_nf
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)


/-- Conditional probability of a squared mixed increment above `t` on the full Gram window.
The bound integrates the entire fresh row at each deleted sample. -/
theorem angular_mixed_row_tail (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (hy : (projPerp w (1 : Mat d)).trace ≤ 4096)
    {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (f : DerivationTree →₀ ℝ) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let Y := projPerp w (1 : Mat d)
    let X := fun x : Fin d → ℝ => evaluateFramed (r.insertNth x w) H - evaluateFramed w H
    gaussianPoint d {x |
      let v : Fin (m+1) → Fin d → ℝ := r.insertNth x w
      feedbackWindow γ v ∧ t < (frobInner (projPerp v 1) (X x) - frobInner Y (X x))^2} ≤
      ENNReal.ofReal ((16200*(18*4096:ℝ)^2/(d:ℝ)^2)*
        (∫ x, frobInner (X x) (X x) ∂gaussianPoint d)/t) := by
  intro H Y X
  let F := fun x => (x ⬝ᵥ (Y *ᵥ x))^2*frobInner (X x) (X x)
  have hF (x) : 0 ≤ F x := mul_nonneg (sq_nonneg _) (frobInner_self_nonneg _)
  obtain ⟨hi,hm⟩ := angular_mixed_row_moment r w hw hy f K
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianPoint d) F hF 1
    (by simpa [F,H,Y,X] using hi) (t/100) _ (by positivity) (by simpa [F,H,Y,X] using hm)
  apply (measure_mono (t := {x | t/100 < F x}) ?_).trans (hp.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    let v : Fin (m+1) → Fin d → ℝ := r.insertNth x w
    have hx' : v r = x := Fin.insertNth_apply_same ..
    have hw' : deleteRow r v = w := funext fun j => Fin.insertNth_apply_succAbove r _ _ j
    have hq := angular_motion_pairing_sq_le hl hu r v hx.1 (X x)
    dsimp only at hq
    rw [hw',hx'] at hq
    change t/100 < F x
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    have hfac : 100*(x ⬝ᵥ (Y *ᵥ x))^2*frobInner (X x) (X x) = F x*100 := by
      dsimp only [F]; ring
    exact hx.2.trans_le (hq.trans_eq hfac)
  · apply le_of_eq
    dsimp only [H,X]
    rw [pow_one]
    ring

/-- The product on the right of the projector-motion square bound, averaged conditionally
on the deleted Gram and trace gates. -/
noncomputable def mixedSourceCost (r : Fin (m+1)) (H : FramedCombination)
    (w : Fin m → Fin d → ℝ) : ℝ :=
  let Y := projPerp w (1 : Mat d)
  let X := fun x : Fin d → ℝ => evaluateFramed (r.insertNth x w) H - evaluateFramed w H
  if IsUnit (gramMatrix w).det ∧ Y.trace ≤ 4096 then
    100*∫ x, (x ⬝ᵥ (Y *ᵥ x))^2 * frobInner (X x) (X x) ∂gaussianPoint d else 0

/-- Summing the fresh-row product over all deleted rows costs a constant times the retained
cost moment divided by dimension. The full Gram window makes this product dominate the
mixed angular interaction, and the conditional integral uses the entire fresh-row law. -/
theorem summed_angular_mixed_cost (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 = γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∑ r, ∫ w, mixedSourceCost r H w ∂gaussianSample d m) ≤
      259200*(18*4096:ℝ)^2*FiniteForcing.costMoment γ f/(d:ℝ) := by
  intro f H
  let A := 16200*(18*4096:ℝ)^2/(d:ℝ)^2
  let total := fun (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) =>
    let X := evaluateFramed v H - evaluateFramed (deleteRow r v) H
    frobInner X X
  have hp (r : Fin (m+1)) : IsPolyFn (total r) := by
    have hΔ (i j : Fin d) := delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j)
    simp only [total,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hΔ i j).mul (hΔ i j)
  have hr (r : Fin (m+1)) :
      (∫ w, mixedSourceCost r H w ∂gaussianSample d m) ≤ A * ∫ v, total r v ∂gaussianSample d (m+1) := by
    let mp := RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
    change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d m)) (gaussianSample d (m+1)) at mp
    have hi := mp.integrable_comp_of_integrable (hp r).integrable
    have hT := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d m))
      mp.measurable.aemeasurable (hp r).continuous.measurable.aestronglyMeasurable
    rw [mp.map_eq] at hT
    change Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => total r (r.insertNth p.1 p.2)) _ at hi
    rw [hT,integral_prod_symm _ hi,←integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.integral_prod_right.const_mul _) (.of_forall fun w => ?_)
    · filter_upwards with w
      unfold mixedSourceCost
      dsimp only
      split_ifs
      · exact mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (frobInner_self_nonneg _))
      · exact le_rfl
    · change mixedSourceCost r H w ≤ A * (∫ x, total r (r.insertNth x w) ∂gaussianPoint d)
      have hdel (x : Fin d → ℝ) : deleteRow r (r.insertNth x w) = w :=
        funext fun j => Fin.insertNth_apply_succAbove r _ _ j
      unfold mixedSourceCost
      dsimp only
      split_ifs with hg
      · have h := mul_le_mul_of_nonneg_left (angular_mixed_row_moment r w hg.1 hg.2 f K).2 (by norm_num : (0:ℝ) ≤ 100)
        apply h.trans_eq
        simp only [A,total,hdel,H]
        ring
      · exact mul_nonneg (by dsimp [A]; positivity) (integral_nonneg fun _ => frobInner_self_nonneg _)
  apply (Finset.sum_le_sum fun r _ => hr r).trans
  rw [←Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (r : Fin (m+1)) _ =>
    ChainEnergy.deleted_source_energy hd r hγ hcal c L D S K hc hV
  change (∑ r : Fin (m+1), ((m+1:ℕ):ℝ) * ∫ v, total r v ∂gaussianSample d (m+1)) ≤ _ at hsum
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hmass := le_of_mul_le_mul_left hsum (by positivity : 0 < ((m+1:ℕ):ℝ))
  apply (mul_le_mul_of_nonneg_left hmass (by dsimp [A]; positivity : 0 ≤ A)).trans_eq
  dsimp [A,f]
  field_simp
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
