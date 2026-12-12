import roadmap.critical_escape_sparse_minimum
import roadmap.critical_escape_remainder_levels
import roadmap.critical_escape_quarter_minimum

/-! # Sparse minimum-deficit diagrams on the full quarter horizon

The calibrated tree and location cutoffs both have exponent `1/12`. After
the cubic moment pays for three incidences in each length-one head, up to
fifteen remaining powers give a per-level bound `d^(-4p)` for `p < 3/32`. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private eventually_power_cap from roadmap.critical_profile_escape_rate

/-- For arbitrary calibrated degree and up to thirty effective pins at
deficit two, the full-horizon absolute Wick mass has rate `d^(-4p)` if
`kκ/2 + 4p < 1`. -/
theorem calibrated_sparse_minimum_fourth_of_budget {h k : ℕ} (hh : h ≤ 3) (hk : k ≤ 30)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hp : 0 ≤ p)
    (hbudget : (exponent ε)*(1/2)*(k:ℝ)+4*p < 1)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 < levels ε d →
      sparseMinimumFourthWithHeads h k d (m d) n (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let t := (1-((exponent ε)*(1/2)*(k:ℝ)+4*p))/200
  let a := exponent ε+t
  let w := a+2*t
  have ht : 0 < t := by dsimp only [t]; linarith
  have hκ := exponent_pos hu
  have hκ' : exponent ε < 1/6 := by unfold exponent; linarith
  have ht' : t ≤ 1/200 := by
    have hk0 := mul_nonneg hκ.le (Nat.cast_nonneg (α:=ℝ) k)
    dsimp only [t]; linarith
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have hfit : 9*t+(w*(1/2))*(k:ℝ)-1 ≤ -4*p := by
    have hkt := mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (k:ℝ) ≤ 30) ht.le
    have he : 200*t=1-((exponent ε)*(1/2)*(k:ℝ)+4*p) := by dsimp only [t]; ring
    dsimp only [w,a]; linarith only [he,hkt,ht]
  let S := (witness hε hu).size
  let N := fun d => 2*S d*(levels ε d+1)+1
  let M := fun d => thirdCostBound (degree ε d)
  have hS := calibrated_escape_schedule_bounds hε hu (show exponent ε < a by dsimp only [a]; linarith)
  have hN : ∀ᶠ d : ℕ in atTop, (N d:ℝ) ≤ (d:ℝ)^(2*a) := hS.mono fun _ h => h.2
  have hdim := eventually_power_cap 1 16 (by dsimp only [a]; linarith : (1:ℝ)*(2*a)<1) hN
  have hM := thirdCostBound_eventually_le_rpow hε hu ht
  have hlg := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 2 sparseMinimumConstant)
  filter_upwards [hS,hdim,hM,hlg,calibrated_profile_inputs _ _ fam,calibrated_third_cost _ _ fam]
    with d hsch hdim hm hlg ⟨hd,hmd,hmd',hf,hcost,hv,_⟩ hthird n hn
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have ht2 : 2 ≤ (d:ℝ)^t := (le_max_left ..).trans hlg
  have htB : sparseMinimumConstant ≤ (d:ℝ)^t := (le_max_right ..).trans hlg
  have hnd : 16*N d ≤ d := by
    rw [pow_one] at hdim
    exact_mod_cast hdim
  have hnJ : n+1 ≤ levels ε d+1 := by omega
  have hnN : 2*((n+1)*S d)+1 ≤ N d := by
    dsimp only [N]
    rw [mul_comm (n+1) (S d),←mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hnJ) _
  have hlen : ((n+1:ℕ):ℝ) ≤ (d:ℝ)^a :=
    (Nat.cast_le.mpr (hnJ.trans (le_max_right ..))).trans hsch.1
  have hs : (S d:ℝ) ≤ (d:ℝ)^a := (Nat.cast_le.mpr (le_max_left ..)).trans hsch.1
  have hs1 := Real.one_le_rpow hd1 ha
  have hW := Real.one_le_rpow hd1 hw
  have hsplus : (S d:ℝ)+1 ≤ (d:ℝ)^w := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp only [w]; linarith : a+t ≤ w))
    rw [Real.rpow_add hd0]
    nlinarith only [hs,hs1,mul_le_mul_of_nonneg_left ht2 (Real.rpow_nonneg hd0.le a)]
  have hM0 : 0 ≤ M d := by
    unfold M thirdCostBound
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  have hMplus : 1+M d ≤ (d:ℝ)^(2*t) := by
    rw [show 2*t=t+t by ring,Real.rpow_add hd0]
    change M d ≤ (d:ℝ)^t at hm
    nlinarith only [hm,ht2,mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg hd0.le t)]
  have hfirst : ((n+1:ℕ):ℝ)*(1+M d) ≤ (d:ℝ)^w := by
    rw [show w=a+2*t from rfl,Real.rpow_add hd0]
    exact mul_le_mul hlen hMplus (by positivity) (by positivity)
  have htenth := mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hsplus 7) (by positivity) (by positivity)
  have hprice := sparse_minimum_fourth_bound_of_head_budget (h:=h) (k:=k) hd (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hcost hv hM0 hthird hW hfirst (htenth.trans (by
      rw [←pow_succ']; exact pow_le_pow_right₀ hW (by decide))) (show 1 ≤ 1+M d by linarith)
    (Or.inr ⟨hh,(by linarith : (S d:ℝ) ≤ (d:ℝ)^w),by linarith⟩) hmd (hnd.trans hmd') hnd hnN
  have hQ : sparseMinimumConstant*(1+M d)^4 ≤ (d:ℝ)^(9*t) := by
    apply (mul_le_mul htB (pow_le_pow_left₀ (by positivity) hMplus 4) (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0]
    congr 1; push_cast; ring
  apply hprice.trans
  calc
    _ ≤ (d:ℝ)^(9*t)*(Real.sqrt ((d:ℝ)^w))^k/d := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ (by positivity)) hd0.le
    _ = (d:ℝ)^(9*t+(w*(1/2))*(k:ℝ)-1) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd0.le,←Real.rpow_mul_natCast hd0.le,
        ←Real.rpow_add hd0,Real.rpow_sub hd0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hfit


/-- Throughout the unshortened quarter schedule, all minimum-deficit Wick
summands with at most fifteen incidences after the head discount have a summable absolute
fourth-moment bound. For example, one can take `p=9/100>1/12`. -/
theorem calibrated_quarter_sparse_minimum_fourth_with_head_moments {h : ℕ} (hh : h ≤ 3) {p : ℝ} (hp : 0 ≤ p) (hu : p < 3/32)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 < levels (1/4) d →
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      sparseMinimumFourthWithHeads h 15 d (m d) n f ≤ (d:ℝ)^(-4*p) := by
  apply calibrated_sparse_minimum_fourth_of_budget hh (by decide) (by norm_num) (by norm_num) hp _ fam
  unfold exponent
  linarith

/-- Throughout the unshortened quarter schedule, all minimum-deficit Wick
summands with at most fifteen native incidences have a summable absolute
fourth-moment bound. For example, one can take `p=9/100>1/12`. -/
theorem calibrated_quarter_sparse_minimum_fourth {p : ℝ} (hp : 0 ≤ p) (hu : p < 3/32)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 < levels (1/4) d →
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      sparseMinimumFourth 15 d (m d) n f ≤ (d:ℝ)^(-4*p) := by
  exact calibrated_quarter_sparse_minimum_fourth_with_head_moments (h:=0) (by decide) hp hu fam

/-- Signed minimum-deficit terms with a long tree in every copy and at least
sixteen pin powers after the head discount. -/
noncomputable def denseMinimumMarkedFourthWithHeads (h d m T n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if EveryCopyLong T (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=2 ∧
      16 ≤ profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    then collisionFourthTerm d m C X else 0

/-- Signed late target without discounting the head pins. -/
noncomputable abbrev denseMinimumMarkedFourth := denseMinimumMarkedFourthWithHeads 0

theorem minimum_marked_le_dense_add_sparse_with_heads (h d m T n : ℕ) (f : DerivationTree →₀ ℝ) :
    minimumMarkedFourth d m T n f ≤ denseMinimumMarkedFourthWithHeads h d m T n f + sparseMinimumFourthWithHeads h 15 d m n f := by
  unfold minimumMarkedFourth denseMinimumMarkedFourthWithHeads sparseMinimumFourthWithHeads
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hm : EveryCopyLong T (alternatingFlip 2) X.trees <;>
    by_cases hz : (dimensionDeficit X.trees X.pattern).toNat = 2 <;>
    by_cases hi : 16 ≤ profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) <;>
    simp [hm,hz,hi,show profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ 15 ↔
      ¬16 ≤ profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) by omega,
      le_abs_self]

theorem minimum_marked_le_dense_add_sparse (d m T n : ℕ) (f : DerivationTree →₀ ℝ) :
    minimumMarkedFourth d m T n f ≤ denseMinimumMarkedFourth d m T n f + sparseMinimumFourth 15 d m n f := by
  exact minimum_marked_le_dense_add_sparse_with_heads 0 d m T n f

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- Escape on the quarter witness follows from the signed fourth root of the
late, four-marked, minimum-deficit contribution having at least sixteen
native pin powers left after the head discount. -/
theorem calibrated_quarter_escape_of_late_dense_minimum_from_pinned_cutoff {h : ℕ} (hh : h ≤ 3)
    {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      denseMinimumMarkedFourthWithHeads h d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels (1/4) d),
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ 1/8) := by
  let p : ℝ := 9/100
  apply calibrated_quarter_escape_of_late_minimum_from_pinned_cutoff hα hpow hβ hβ' fam (fun d s => b d s+(d:ℝ)^(-p))
  · filter_upwards [hb,calibrated_quarter_sparse_minimum_fourth_with_head_moments hh (p:=p) (by norm_num [p]) (by norm_num [p]) fam,
      eventually_ge_atTop (1:ℕ)] with d hmarked hsparse hd s hs
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hs
    have hsn : s-1+1=s := by omega
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hx := Real.rpow_pos_of_pos hd' (-p)
    obtain ⟨hb₀,hb₄⟩ := hmarked s hs
    refine ⟨add_nonneg hb₀ hx.le, (minimum_marked_le_dense_add_sparse_with_heads h _ _ _ _ _).trans ?_⟩
    apply (add_le_add hb₄ (hsparse (s-1) (by simpa only [hsn] using hhi))).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    nlinarith only [mul_nonneg (pow_nonneg hb₀ 3) hx.le, mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb₀ (pow_nonneg hx.le 3)]
  · have h := escape_length_decay (ε:=1/4) (p:=p) (by norm_num) (by norm_num) (by norm_num [p,exponent])
    have hlate : Tendsto (fun d : ℕ => ∑ _s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), (d:ℝ)^(-p))
        atTop (𝓝 0) := by
      apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun _ _ => by positivity) _ h
      exact .of_forall fun d => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (le_max_left ..) le_rfl) (fun _ _ _ => by positivity)
    simp only [Finset.sum_add_distrib]
    simpa only [add_zero] using hlim.add hlate

/-- Compatibility form for the earlier cutoff below one forty-fourth. -/
theorem calibrated_quarter_escape_of_late_dense_minimum_with_head_moments {h : ℕ} (hh : h ≤ 3)
    {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/44) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      denseMinimumMarkedFourthWithHeads h d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels (1/4) d),
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ 1/8) := by
  exact calibrated_quarter_escape_of_late_dense_minimum_from_pinned_cutoff hh hα hpow hβ (by linarith only [hβ']) fam b hb hlim

/-- Escape on the quarter witness follows from the signed fourth root of the
late, four-marked, minimum-deficit contribution having at least sixteen
native pin incidences. -/
theorem calibrated_quarter_escape_of_late_dense_minimum {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/44) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      denseMinimumMarkedFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels (1/4) d),
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ 1/8) := by
  exact calibrated_quarter_escape_of_late_dense_minimum_with_head_moments (h:=0) (by decide) hα hpow hβ hβ' fam b hb hlim

end EllipsoidFitting.Roadmap.ProfileEscape
