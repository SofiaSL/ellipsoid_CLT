import roadmap.critical_activation_wick_moments
import roadmap.critical_fluctuation_first_high_tail
import roadmap.schatten_minkowski

/-! # Removing centered backtracks from the first eighth moment

At location one the difference of the two centered backtracking matrices is
diagonal. Its expected eighth trace is bounded by a constant times d⁻⁷ on
both calibrated families, uniformly in the short-tree cutoff. This leaves
the signed eight-copy nonbacktracking word sum at the first location. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalChainMoments ShortCollision FirstFluctuation Quantitative.polynomialWitness

open private kept_sector_moment from roadmap.critical_activation_wick_moments
open private keptSector keptAmplitude everyKept from roadmap.critical_escape_late_cost
open private treeSector from roadmap.critical_escape_marked_words
open private kept_sector_sub_short from roadmap.critical_escape_marked_suffix

/-- The first marked eighth Wick moment with all eight sectors nonbacktracking. -/
noncomputable def firstNonbackWickWords (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (2*4*(0+2)),
    if activationCopiesFit ε d (some T) X.trees then
      signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0

theorem first_nonback_trace_eq_words {d m : ℕ} (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) :
    (∫ v : Fin m → Fin d → ℝ, let N := nonbacktrackingCollisionLevel f 1 v -
      nonbacktrackingCollisionLevel (shortInput T f) 1 v
      ((N*N.transpose)^4).trace ∂gaussianSample d m) = firstNonbackWickWords ε d m T f := by
  let P := activationCopyFits ε d 0
  have he (g : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
      nonbacktrackingCollisionLevel g 1 v = keptSector P g false v := by
    change randomCollisionLevel g 0 false v = _
    rw [randomCollisionLevel_eq_supported_words]
    unfold keptSector keptAmplitude treeSector
    apply Finset.sum_congr rfl
    intro w _
    rw [ite_eq_left (show P (fun i => (w i).val) from trivial)]
  have hdiff (v : Fin m → Fin d → ℝ) :
      nonbacktrackingCollisionLevel f 1 v - nonbacktrackingCollisionLevel (shortInput T f) 1 v =
        keptSector (fun w => P w ∧ HasLongTree T w) f false v := by
    rw [he,he,kept_sector_sub_short]
  simp only [hdiff,← product_alternatingMatrix]
  rw [kept_sector_moment (q:=4) (by decide) (fun w => P w ∧ HasLongTree T w) f (fun _ => false)]
  unfold firstNonbackWickWords
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> simp_all [everyKept,P,activationCopiesFit]

private theorem eighth_le_one_add_twelfth (x : ℝ) : x^8 ≤ 1+x^12 := by
  have h8 : |x|^8=x^8 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  have h12 : |x|^12=x^12 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  rcases le_total |x| 1 with h | h
  · exact (h8.symm.le.trans (pow_le_one₀ (abs_nonneg _) h)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [←h8,←h12]
    exact (pow_le_pow_right₀ h (by decide : 8≤12)).trans (le_add_of_nonneg_left zero_le_one)

private theorem eighth_sub_le (x y : ℝ) : (x-y)^8 ≤ 256*(x^8+y^8) := by
  have h : |x-y| ≤ 2*max |x| |y| :=
    (abs_sub _ _).trans (by linarith only [le_max_left |x| |y|,le_max_right |x| |y|])
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 8
  rw [mul_pow,←abs_pow,abs_of_nonneg (by positivity : 0 ≤ (x-y)^8)] at hp
  rcases le_total |x| |y| with hl | hl
  · rw [max_eq_right hl,←abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^8)] at hp
    nlinarith only [hp,show 0 ≤ x^8 by positivity]
  · rw [max_eq_left hl,←abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^8)] at hp
    nlinarith only [hp,show 0 ≤ y^8 by positivity]

private theorem scaled_eighth_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (D : ℝ)
    (h8 : Integrable (fun v => X v^8) μ) (h12 : Integrable (fun v => X v^12) μ) :
    D^8*(∫ v,X v^8 ∂μ) ≤ 1+D^12*(∫ v,X v^12 ∂μ) := by
  have h := integral_mono (h8.const_mul (D^8))
    ((integrable_const (μ:=μ) (1:ℝ)).add (h12.const_mul (D^12)))
    (fun v => by simpa only [Pi.add_apply,mul_pow] using eighth_le_one_add_twelfth (D*X v))
  change (∫ v,D^8*X v^8 ∂μ) ≤ ∫ v,1+D^12*X v^12 ∂μ at h
  simpa only [integral_add (integrable_const (μ:=μ) (1:ℝ)) (h12.const_mul (D^12)),
    integral_const_mul,integral_const,probReal_univ,one_smul] using h

private theorem first_eighth_scale {D M C : ℝ} (hD : 0< D) (hM : D^2/8 ≤ M) (hC : 0 ≤ C) :
    D^12*(C/M^6) ≤ 8^6*C := by
  have hp : 0 < D^2/8 := by positivity
  have h := div_le_div_of_nonneg_left hC (pow_pos hp 6) (pow_le_pow_left₀ hp.le hM 6)
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hD.le 12)).trans_eq
  field_simp

private theorem entry_eighth_of_twelfth {d m : ℕ} (hd : 0 < d) (hm : (d:ℝ)^2/8 ≤ m)
    (X : (Fin m → Fin d → ℝ) → ℝ) (hX : IsPolyFn X) {C : ℝ} (hC : 0 ≤ C)
    (h12 : (∫ v, X v^12 ∂gaussianSample d m) ≤ C/(m:ℝ)^6) :
    (∫ v, X v^8 ∂gaussianSample d m) ≤ (1+8^6*C)/(d:ℝ)^8 := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  apply (le_div_iff₀ (pow_pos hd0 _)).mpr
  rw [mul_comm]
  apply (scaled_eighth_integral _ X (d:ℝ) (hX.pow 8).integrable (hX.pow 12).integrable).trans
  exact add_le_add_right ((mul_le_mul_of_nonneg_left h12 (pow_nonneg hd0.le 12)).trans
    (first_eighth_scale hd0 hm hC)) 1

private theorem backtrack_diagonal {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    centeredBacktrackLevel f 1 v = Matrix.diagonal (fun i => centeredBacktrackLevel f 1 v i i) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ hij,backtrack_off f v hij]

private theorem eighth_sub_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : Integrable (fun v => X v^8) μ) (hY : Integrable (fun v => Y v^8) μ)
    (hXY : Integrable (fun v => (X v-Y v)^8) μ) :
    (∫ v,(X v-Y v)^8 ∂μ) ≤ 256*((∫ v,X v^8 ∂μ)+(∫ v,Y v^8 ∂μ)) := by
  have h := integral_mono hXY ((hX.add hY).const_mul (256:ℝ)) (fun v => eighth_sub_le (X v) (Y v))
  change (∫ v,(X v-Y v)^8 ∂μ) ≤ ∫ v,256*(X v^8+Y v^8) ∂μ at h
  simpa only [integral_const_mul,integral_add hX hY] using h

private theorem marked_eighth_of_entry_bound {d m : ℕ} (hd : 0< d) (f g : DerivationTree →₀ ℝ)
    (K : ℝ) (hfull : ∀ i, (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel f 1 v i i)^8 ∂gaussianSample d m) ≤ K/(d:ℝ)^8)
    (hshort : ∀ i, (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel g 1 v i i)^8 ∂gaussianSample d m) ≤ K/(d:ℝ)^8) :
    (∫ v : Fin m → Fin d → ℝ, let B := centeredBacktrackLevel f 1 v - centeredBacktrackLevel g 1 v
      ((B*B.transpose)^4).trace ∂gaussianSample d m) ≤ 512*K/(d:ℝ)^7 := by
  let μ := gaussianSample d m
  let X (b : DerivationTree →₀ ℝ) (i : Fin d) (v : Fin m → Fin d → ℝ) := centeredBacktrackLevel b 1 v i i
  have hp (i : Fin d) : IsPolyFn (fun v => X f i v-X g i v) := by
    simpa only [X,sub_eq_add_neg,neg_one_mul] using
      (backtrack_poly (m:=m) f i i).add ((backtrack_poly g i i).smul (-1))
  have hi (i : Fin d) : (∫ v, (X f i v-X g i v)^8 ∂μ) ≤ 512*K/(d:ℝ)^8 := by
    have h1 := ((backtrack_poly (m:=m) f i i).pow 8).integrable
    have h2 := ((backtrack_poly (m:=m) g i i).pow 8).integrable
    apply (eighth_sub_integral μ (X f i) (X g i) h1 h2 ((hp i).pow 8).integrable).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (hfull i) (hshort i)) (by norm_num : (0:ℝ) ≤ 256)).trans_eq (by ring)
  have he (v : Fin m → Fin d → ℝ) :
      let B := centeredBacktrackLevel f 1 v - centeredBacktrackLevel g 1 v
      ((B*B.transpose)^4).trace = ∑ i,(X f i v-X g i v)^8 := by
    dsimp only
    rw [backtrack_diagonal f v,backtrack_diagonal g v,Matrix.diagonal_sub,Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_pow,Matrix.trace_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    simp [X]
    ring
  change (∫ v : Fin m → Fin d → ℝ, let B := centeredBacktrackLevel f 1 v - centeredBacktrackLevel g 1 v
    ((B*B.transpose)^4).trace ∂μ) ≤ _
  rw [integral_congr_ae (Eventually.of_forall he),integral_finsetSum _ (fun i _ => ((hp i).pow 8).integrable)]
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  apply le_of_eq
  field_simp

private theorem filter_all_eq (f : DerivationTree →₀ ℝ) [inst : DecidablePred (fun _ : DerivationTree => True)] :
    @Finsupp.filter _ _ _ (fun _ : DerivationTree => True) inst f = f := by
  ext t
  simp only [Finsupp.filter_apply,ite_true]

private theorem filter_cost_eq (T : ℕ) (f : DerivationTree →₀ ℝ) [inst : DecidablePred (fun t : DerivationTree => t.cost ≤ T)] :
    @Finsupp.filter _ _ _ (fun t : DerivationTree => t.cost ≤ T) inst f = shortInput T f := by
  ext t
  by_cases h : t.cost ≤ T <;> simp [shortInput,h]

/-- Uniform in the cutoff, the complete marked centered-backtrack eighth trace
is O(d⁻⁷) throughout the calibrated range. -/
theorem calibrated_first_centered_eighth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ T : ℕ,
      let f := retainedWith ε c (witness hε hu).size d
      (∫ v : Fin (m d) → Fin d → ℝ, let B := centeredBacktrackLevel f 1 v - centeredBacktrackLevel (shortInput T f) 1 v
        ((B*B.transpose)^4).trace ∂gaussianSample d (m d)) ≤ C/(d:ℝ)^7 := by
  obtain ⟨C,hC,hroot⟩ := rootedSquare_twelfth
  let U := (300000000:ℝ)^12*C
  let K := 1+8^6*U
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨512*K,by positivity,?_⟩
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_cost_weighted_twelfth_of_root hε hu hs fam hC.le hroot,
    feedback_dimensions hadm,eventually_gt_atTop (0:ℕ)] with d H hm hd T
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput T f
  apply marked_eighth_of_entry_bound hd f g K
  · intro i
    have h := H (fun _ => True) i
    rw [filter_all_eq] at h
    exact entry_eighth_of_twelfth hd hm.1 _ (backtrack_poly f i i) hU h
  · intro i
    have h := H (fun t => t.cost ≤ T) i
    rw [filter_cost_eq] at h
    exact entry_eighth_of_twelfth hd hm.1 _ (backtrack_poly g i i) hU h

private theorem nonback_one_symm {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    (nonbacktrackingCollisionLevel f 1 v).IsSymm := by
  have hcol : (semicircleCollision f 1 v).IsSymm := by
    rw [semicircleCollision_one]
    exact (((evaluate_isSymm f v).pow 2).sub (evaluateFramed_horizontal_isSymm f 2 v)).sub Matrix.isSymm_one
  have hcorr := backtrackNormCorrection_isSymm hd hm (γ:=aspect d m) (by unfold aspect; ring)
    f Nat.one_pos v
  have hback : (centeredBacktrackLevel f 1 v).IsSymm := by
    rw [backtrack_diagonal]
    exact Matrix.isSymm_diagonal _
  have he := semicircleCollision_eq_three_sectors f Nat.one_pos v
  rw [show nonbacktrackingCollisionLevel f 1 v = semicircleCollision f 1 v -
    backtrackNormCorrection f 1 v - centeredBacktrackLevel f 1 v by rw [he]; abel]
  exact (hcol.sub hcorr).sub hback

private theorem symm_trace_eighth_add {d : ℕ} (A B : Mat d) (hA : A.IsSymm) (hB : B.IsSymm) :
    (((A+B)*(A+B).transpose)^4).trace ≤ 128*(((A*A.transpose)^4).trace+((B*B.transpose)^4).trace) := by
  rw [(hA.add hB).eq,hA.eq,hB.eq]
  simp only [←pow_two,←pow_mul]
  convert trace_pow_add_le hA hB (by decide : Even 8) (by decide) using 1; norm_num

private theorem sector_diff_poly {d m : ℕ} (f g : DerivationTree →₀ ℝ) (k : Bool) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (randomCollisionLevel f 0 k v-randomCollisionLevel g 0 k v) i j) := by
  simpa only [Matrix.sub_apply,sub_eq_add_neg,Matrix.add_apply,Matrix.neg_apply,neg_one_mul] using
    (randomCollisionLevel_isPolyFn (n:=0) (d:=d) (m:=m) f k i j).add
      ((randomCollisionLevel_isPolyFn (n:=0) g k i j).smul (-1))

private theorem trace_eight_integrable {d m : ℕ} (A : (Fin m → Fin d → ℝ) → Mat d)
    (hp : ∀ i j, IsPolyFn (fun v => A v i j)) :
    Integrable (fun v => ((A v*(A v).transpose)^4).trace) (gaussianSample d m) := by
  apply (IsPolyFn.trace_pow (fun i j => ?_) 4).integrable
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact IsPolyFn.sum _ fun k _ => (hp i k).mul (hp j k)

/-- Quantitative removal of every first-location eighth sector containing
a centered backtrack. Only the all-nonbacktracking word sum needs a bound. -/
theorem calibrated_first_eighth_split {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ T : ℕ,
      let f := retainedWith ε c (witness hε hu).size d
      activationWickWords ε d (m d) 0 4 (some T) f ≤
        128*(firstNonbackWickWords ε d (m d) T f+C/(d:ℝ)^7) := by
  obtain ⟨C,hC,hcent⟩ := calibrated_first_centered_eighth hε hu hs fam
  refine ⟨C,hC,?_⟩
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [hcent,feedback_dimensions hadm,eventually_gt_atTop (0:ℕ)] with d hc hm hd T f
  let g := shortInput T f
  let S (k : Bool) (v : Fin (m d) → Fin d → ℝ) := randomCollisionLevel f 0 k v-randomCollisionLevel g 0 k v
  let A := S false
  let B := S true
  have hA (v) : (A v).IsSymm := (nonback_one_symm hd hm.2.2 f v).sub (nonback_one_symm hd hm.2.2 g v)
  have hB (v) : (B v).IsSymm := by
    change (centeredBacktrackLevel f 1 v - centeredBacktrackLevel g 1 v).IsSymm
    rw [backtrack_diagonal f v,backtrack_diagonal g v]
    exact (Matrix.isSymm_diagonal _).sub (Matrix.isSymm_diagonal _)
  have hI k := trace_eight_integrable (S k) (sector_diff_poly f g k)
  have hsum := trace_eight_integrable (fun v => A v+B v) (fun i j => by
    simpa only [Matrix.add_apply] using (sector_diff_poly f g false i j).add (sector_diff_poly f g true i j))
  rw [←marked_localized_trace_eq_activationWickWords (d:=d) (m:=m d) ε f T 0 4 (by decide),
    ← first_nonback_trace_eq_words (d:=d) (m:=m d) ε T f]
  have he (v : Fin (m d) → Fin d → ℝ) :
      gramLocalizedCollision ε f (0+1) v-gramLocalizedCollision ε g (0+1) v = A v+B v := by
    simp only [A,B,S,gramLocalizedCollision,ite_true,randomCollisionLevel,Bool.false_eq_true,ite_false,randomCollisionPart]
    abel
  change (∫ v, let L := gramLocalizedCollision ε f (0+1) v-gramLocalizedCollision ε g (0+1) v
            ((L*L.transpose)^4).trace ∂gaussianSample d (m d)) ≤ _
  simp_rw [he]
  have H := integral_mono hsum (((hI false).add (hI true)).const_mul 128)
    (fun v => symm_trace_eighth_add _ _ (hA v) (hB v))
  apply H.trans
  change (∫ v, 128*((((A v)*(A v).transpose)^4).trace+(((B v)*(B v).transpose)^4).trace)
    ∂gaussianSample d (m d)) ≤ _
  rw [integral_const_mul,integral_add (hI false) (hI true)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hc T) _) (by norm_num)

/-- A fixed multiple of d^(-9/4) for only the uncentered signed word sum
supplies any prescribed positive coefficient at the target d^(-11/5). -/
theorem calibrated_first_eighth_of_nonback {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (T : ℕ → ℕ) {M : ℝ}
    (hNB : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      firstNonbackWickWords ε d (m d) (T d) f ≤ M*(d:ℝ)^(-(9/4:ℝ))) {α : ℝ} (hα : 0<α) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      activationWickWords ε d (m d) 0 4 (some (T d)) f ≤ α*(d:ℝ)^(-(11/5:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := calibrated_first_eighth_split hε hu hs fam
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hNB,hbound,hg.eventually_ge_atTop (128*(M+C)/α),eventually_ge_atTop (1:ℕ)]
    with d h hsplit hg hd f
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hr : C/(d:ℝ)^7 ≤ C*(d:ℝ)^(-(9/4:ℝ)) := by
    rw [div_eq_mul_inv,←Real.rpow_natCast (d:ℝ) 7,←Real.rpow_neg hd0.le]
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  change 128*(M+C)/α ≤ (d:ℝ)^(1/20:ℝ) at hg
  apply (hsplit (T d)).trans ((mul_le_mul_of_nonneg_left (add_le_add h hr) (by norm_num : (0:ℝ) ≤ 128)).trans ?_)
  calc
    _ = (128*(M+C))*(d:ℝ)^(-(9/4:ℝ)) := by ring
    _ ≤ ((d:ℝ)^(1/20:ℝ)*α)*(d:ℝ)^(-(9/4:ℝ)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp hg) (by positivity)
    _ = α*(d:ℝ)^(-(11/5:ℝ)) := by
      rw [mul_right_comm,←Real.rpow_add hd0]
      norm_num [mul_comm]

end EllipsoidFitting.Roadmap.ProfileEscape
