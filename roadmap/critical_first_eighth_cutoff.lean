import roadmap.critical_first_eighth_nonback

/-! # A larger tree cutoff for the first marked eighth moment

A first-location eighth word contains sixteen trees. The ordinary unpaired
word in its marked quotient therefore costs at most sixteen times the
individual tree cutoff, even at large excess deficit. The resulting count
controls all eight-copy terms supported below floor(log d / 16). -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ActualOrientedIntervals
  MinimalMarkedWick VerticalTailVariance ShortCollision
open private momentMarks from roadmap.critical_remainder_backtrack
open private deficit_of_nonzero from roadmap.critical_minimum_deficit
open private embedInput embedInput_term embedInput_injective from roadmap.critical_remainder_first_mean
open private nonback_one_symm symm_trace_eighth_add sector_diff_poly trace_eight_integrable
  from roadmap.critical_first_eighth_nonback

/-- The enlarged first-location cutoff obtained from the sixteen available tree positions. -/
noncomputable def firstMomentTreeCutoff (d : ℕ) : ℕ := ⌊Real.log d/16⌋₊

private theorem first_survivor_small {d m T : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (C : Fin (2*4) → Bool)
    (X : SupportedOriginalWickInput f (2*4*(0+2))) (hX : signedCollisionTerm d m C X ≠ 0) :
    smallUnpaired (q:=4) (n:=0) d T (4*T) X := by
  let z := (dimensionDeficit X.trees X.pattern).toNat
  have hdef := deficit_of_nonzero hd f C X hX
  have he : dimensionDeficit X.trees X.pattern = (z:ℤ) := by dsimp only [z]; omega
  have hz : 4 ≤ z := by omega
  have hverts (t : DerivationTree) (h : t∈ f.support) : (Cactus.encode t).toShape.vertexCount ≤ 3*T+1 := by
    rw [Cactus.encode_vertexCount]
    have := hcost t h
    omega
  have hp : OrientedReferenceMarkedSurvivorProperty (q:=4) (n:=0) (flip:=alternatingFlip 4)
      (d:=d) (δ:=z) (momentMarks 4 0 T) X := by
    dsimp only [signedCollisionTerm] at hX
    split_ifs at hX with hs
    · exact recoveredPatternSector_survivor_property f hd X C (alternatingFlip 4) hs.1 hs.2
        (right_ne_zero_of_mul hX) he (fun i => hverts _ (X.1 i).property)
    · contradiction
  refine ⟨hd,z,hp,?_⟩
  let Y := encodeOrientedReferenceMarkedSurvivor hd
    (⟨X,hp⟩ : OrientedReferenceMarkedSurvivorInput f 4 0 d z (flip := alternatingFlip 4) (momentMarks 4 0 T))
  let Q := encodeActualMarkedOriginalExtension hd Y.2
  change Q.1.val.referenceOrdinaryCost ≤ _
  apply (Q.1.val.referenceOrdinaryCost_le_costCap hcost).trans ((Nat.min_le_right _ _).trans ?_)
  calc (2*4*(0+2))*T = (4*T)*4 := by ring
       _ ≤ (4*T)*z := Nat.mul_le_mul_left _ hz

private theorem calibrated_short_first_nonback {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ R, firstNonbackWickWords ε d (m d) R (shortInput (firstMomentTreeCutoff d) f) ≤ 2*(d:ℝ)^(-(9/4:ℝ)) := by
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hp : 23*(1/8192:ℝ)+55*(1/8192)+(1/4)*Real.log 2 < 3/16 := by linarith only [Real.log_two_lt_d9]
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8192)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show (0:ℝ)<1 by norm_num)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8192)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [controlled_diagrams_polynomial (q:=4) (by decide) (by norm_num) hp (by norm_num),
    calibrated_profile_inputs hε hu fam,hadm.aspect_range,hlim.eventually_ge_atTop 3,hlog] with d H hc hγ h3 hlog f R
  let T := firstMomentTreeCutoff d
  let g := shortInput T f
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hc.1
  have hl := Real.log_nonneg hd1
  have hT : (T:ℝ) ≤ Real.log d / 16 := Nat.floor_le (by positivity)
  have hlog' : Real.log d ≤ (d:ℝ)^(1/8192:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg hl,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] using hlog
  let C := fun _ : Fin (2*4) => false
  change (3:ℝ) ≤ (d:ℝ)^(1/8192:ℝ) at h3
  have h := H (m d) 0 T (4*T) (aspect d (m d)) f (by simpa only [Nat.cast_zero,zero_add] using h3)
    (by linarith) (by push_cast; linarith) hc.2.2.2.1 (by unfold aspect; ring) hγ.1 hγ.2 hc.2.2.2.2.2.1 C
  rw [controlledDiagrams,Finset.sum_image (fun _ _ _ _ he => embedInput_injective he),Finset.sum_filter] at h
  simp only [embedInput_term,show 1+(3/16-1)*((4:ℕ):ℝ) = -(9/4:ℝ) by norm_num] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro X _
  have hcost : ∀ t ∈ g.support, t.cost ≤ T := fun t ht => (Finset.mem_filter.mp ht).2
  change (if activationCopiesFit ε d (some R) X.trees then signedCollisionTerm d (m d) C X else 0) ≤ _
  by_cases hlive : signedCollisionTerm d (m d) C X = 0
  · simp only [hlive,abs_zero,ite_self,le_refl]
  · rw [ite_eq_left (first_survivor_small hc.1 g hcost C X hlive)]
    split_ifs <;> first | exact le_abs_self _ | exact abs_nonneg _

private theorem shortInput_nested (T R : ℕ) (h : R ≤ T) (f : DerivationTree →₀ ℝ) :
    shortInput R (shortInput T f) = shortInput R f := by
  ext t
  by_cases hh : t.cost ≤ R
  · simp [shortInput,hh,hh.trans h]
  · simp [shortInput,hh]

private theorem nonback_nested_cutoff {ε : ℝ} {d m T R : ℕ} (hd : 0< d) (hm : 0 < m)
    (hrt : R ≤ T) (f : DerivationTree →₀ ℝ) :
    firstNonbackWickWords ε d m R f ≤
      128*(firstNonbackWickWords ε d m T f+firstNonbackWickWords ε d m R (shortInput T f)) := by
  let g := shortInput T f
  let k := shortInput R f
  have hnest : shortInput R g = k := shortInput_nested T R hrt f
  let N (h : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) := nonbacktrackingCollisionLevel h 1 v
  let A := fun v => N f v-N g v
  let B := fun v => N g v-N k v
  let μ := gaussianSample d m
  have hY (h : DerivationTree →₀ ℝ) (v) : (N h v).IsSymm := nonback_one_symm hd hm h v
  have hA := trace_eight_integrable A (sector_diff_poly f g false)
  have hB := trace_eight_integrable B (sector_diff_poly g k false)
  have hF := trace_eight_integrable (fun v => A v+B v) (fun i j => by
    simp only [Matrix.add_apply]
    exact (sector_diff_poly f g false i j).add (sector_diff_poly g k false i j))
  have hbound := integral_mono hF ((hA.add hB).const_mul (128:ℝ)) (fun v =>
    symm_trace_eighth_add (A v) (B v) ((hY f v).sub (hY g v)) ((hY g v).sub (hY k v)))
  change (∫ v, (((A v+B v)*(A v+B v).transpose)^4).trace ∂μ) ≤
    ∫ v,128*((((A v)*(A v).transpose)^4).trace+(((B v)*(B v).transpose)^4).trace) ∂μ at hbound
  rw [integral_const_mul, integral_add hA hB] at hbound
  have hR := first_nonback_trace_eq_words (d:=d) (m:=m) ε R f
  have hT := first_nonback_trace_eq_words (d:=d) (m:=m) ε T f
  have hg := first_nonback_trace_eq_words (d:=d) (m:=m) ε R g
  rw [hnest] at hg
  have he (v) : A v+B v = N f v-N k v := by dsimp only [A,B]; abel
  simp only [he] at hbound
  change (∫ v, let X := N f v-N k v; ((X*X.transpose)^4).trace ∂μ) = _ at hR
  change (∫ v, let X := A v; ((X*X.transpose)^4).trace ∂μ) = _ at hT
  change (∫ v, let X := B v; ((X*X.transpose)^4).trace ∂μ) = _ at hg
  rw [←hR,←hT]
  rw [hg] at hbound
  exact hbound

/-- At the first location, the cutoff in every marked copy can be raised to
floor(log d / 16) at a cost of at most twice d^(-9/4) inside the
eighth-trace triangle inequality. -/
theorem calibrated_nonback_cutoff_upgrade {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      firstNonbackWickWords ε d (m d) (markedTreeCutoff (1/32) d) f ≤
        128*(firstNonbackWickWords ε d (m d) (firstMomentTreeCutoff d) f+2*(d:ℝ)^(-(9/4:ℝ))) := by
  filter_upwards [calibrated_short_first_nonback hε hu fam,calibrated_profile_inputs hε hu fam]
    with d hshort hc f
  let R := markedTreeCutoff (1/32) d
  let T := firstMomentTreeCutoff d
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hc.1
  have hrt : R ≤ T := by
    apply Nat.floor_mono
    change (1/32/100:ℝ)*Real.log d ≤ Real.log d/16
    linarith only [Real.log_nonneg hd1]
  exact (nonback_nested_cutoff hc.1 (hc.1.trans_le hc.2.2.1) hrt f).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hshort R) _) (by norm_num))

end EllipsoidFitting.Roadmap.ProfileEscape
