import roadmap.critical_collision_vertex_count

/-! # Fixed-deficit collision bounds by the proportion of stem vertices

Part of the aspect discount pays for branching across the entire word.
Consequently at fixed positive deficit an unrestricted set of stem-rich
words has the full dimension rate, regardless of the number of forks.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
open private retained_vertex_majorant calibrated_vertex_inputs from roadmap.critical_collision_vertex_count

private noncomputable abbrev stemWeighted (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ where
  support := f.support
  toFun t := f t * (31/30:ℝ)^t.cost / (1024:ℝ)^(branchingVertices t)
  mem_support_toFun t := by simp [Finsupp.mem_support_iff]

/-- The factor paid by a word with V ordered vertices and decorated cost R. -/
noncomputable def stemDensityPrice (V R : ℕ) : ℝ := (1024:ℝ)^V/(31/30:ℝ)^R

private theorem filtered_stem_mass (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5)
    (P : DerivationTree → Prop) [DecidablePred P] :
    let f := (retained b L D S).filter P
    (4*∑ t : (stemWeighted f).support, |stemWeighted f t.val| *(15/16:ℝ)^t.val.cost) ≤ 1 := by
  let f := retained b L D S
  let w (t : DerivationTree) := |f t| *(31/32:ℝ)^t.cost/(1024:ℝ)^(branchingVertices t)
  have h := retained_vertex_majorant (31/32) 1024 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b L D S hb
  change (∑ t : f.support, w t.val) ≤ 1/4 at h
  rw [Finset.sum_coe_sort] at h
  have hs : (∑ t ∈ (f.filter P).support, w t) ≤ 1/4 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)).trans h
  intro g
  let v (t : DerivationTree) := |(f.filter P) t * (31/30:ℝ)^t.cost/(1024:ℝ)^(branchingVertices t)| *(15/16:ℝ)^t.cost
  change 4*(∑ t : (f.filter P).support, v t.val) ≤ 1
  rw [Finset.sum_coe_sort]
  have term (t : DerivationTree) (ht : t ∈ (f.filter P).support) : v t = w t := by
    dsimp only [v,w]
    rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp ht).2,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(1024:ℝ)^(branchingVertices t)),
      abs_of_pos (by positivity : (0:ℝ)<(31/30:ℝ)^t.cost),show (31/32:ℝ)=(31/30)*(15/16) by norm_num,mul_pow]
    ring
  rw [Finset.sum_congr rfl term]
  linarith

private theorem density_scale {f : DerivationTree →₀ ℝ} {k : ℕ} (d m : ℕ) (X : SupportedOriginalWickInput f k) :
    supportedOriginalWickWeight d m X =
      stemDensityPrice (∑ i, branchingVertices (X.trees i)) (∑ i, (X.trees i).cost) *
        supportedOriginalWickWeight (f:=stemWeighted f) d m X := by
  change (∏ i, |f (X.trees i)|)*_ = _*((∏ i, |f (X.trees i)*(31/30:ℝ)^(X.trees i).cost/(1024:ℝ)^(branchingVertices (X.trees i))|)*_)
  simp only [stemDensityPrice,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 1024),
    abs_of_pos (by norm_num : (0:ℝ) < 31/30),Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  field_simp

/-- The absolute mass at fixed deficit z is O(H d^(1-z)) whenever the
word's branching price is at most H after its decorated cost discount. The
bound is uniform in H, location, shape, and all tree cutoffs on both samples. -/
theorem calibrated_stem_density_fixed_deficit {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (z : ℕ) (hz : 0 < z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P] (k : ℕ), 0 < k →
        ∀ H : ℝ, 0 ≤ H → ∀ V : Finset (SupportedOriginalWickInput (f.filter P) k),
        (∀ X ∈ V, dimensionDeficit X.trees X.pattern = (z:ℤ) ∧
          stemDensityPrice (∑ i, branchingVertices (X.trees i)) (∑ i, (X.trees i).cost) ≤ H) →
        (∑ X ∈ V, supportedOriginalWickWeight d (m d) X) ≤ B*(d:ℝ)^(1-(z:ℝ))*H := by
  obtain ⟨B,hB,geom⟩ := actualDeficitCoefficientSum_geometric z hz
  have data := calibrated_vertex_inputs hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [data.1.aspect_range,data.2,calibrated_profile_inputs hε hu fam] with d hγ hb hd f P _ k hk H hH V hV
  let g := stemWeighted (f.filter P)
  let U : Finset (SupportedOriginalWickInput g k) := V
  have hmass := filtered_stem_mass (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hb P
  have hsum := geom (m:=m d) hd.1 hk g (fun t ht => hd.2.2.2.1 t (Finset.mem_filter.mp ht).1)
    (γ:=aspect d (m d)) (by unfold aspect; ring) (by linarith only [hγ.1]) hγ.2
  have hsub := supportedWick_ite_sum_le_actual_deficit (f:=g) (m:=m d) (d:=d) (δ:=z) (fun X => X ∈ U)
    (fun X hx => ⟨overlapMoment_ne_zero_of_witness X.trees hd.1 X.pattern X.witness,(hV X hx).1⟩)
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hsub
  calc
    _ ≤ ∑ X ∈ V, H*supportedOriginalWickWeight (f:=g) d (m d) X := Finset.sum_le_sum fun X hX =>
      (density_scale d (m d) X).le.trans (mul_le_mul_of_nonneg_right (hV X hX).2
        (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (actualWickLabelFactor_nonneg ..)))
    _ ≤ H*(B*(d:ℝ)^(1-(z:ℝ))) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hsub.trans hsum).trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hmass))) hH
    _ = _ := mul_comm _ _

/-- If decorated cost is at least 220 per vertex on average, all word
complexity is paid before using any dimension power. -/
theorem stemDensityPrice_le_one {V R : ℕ} (h : 220*V ≤ R) : stemDensityPrice V R ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < (31/30:ℝ)^R)).mpr
  have h22 : (2:ℝ) ≤ (31/30:ℝ)^22 := by norm_num
  have h220 : (1024:ℝ) ≤ (31/30:ℝ)^220 := by
    calc _ = (2:ℝ)^10 := by norm_num
         _ ≤ ((31/30:ℝ)^22)^10 := pow_le_pow_left₀ (by norm_num) h22 _
         _ = _ := by rw [←pow_mul]
  calc _ ≤ ((31/30:ℝ)^220)^V := pow_le_pow_left₀ (by norm_num) h220 _
       _ = _ := (pow_mul _ _ _).symm
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

/-- At deficit z, the whole original-word overlap integral on a specified
set of words, with absolute retained coefficients. -/
noncomputable def stemWordDeficitMass {f : DerivationTree →₀ ℝ} {k : ℕ}
    (d m z : ℕ) (W : Finset (Fin k → f.support)) : ℝ :=
  ∑ w ∈ W, (∏ i, |f (w i).val|) * ∑ p : GreedyNonzeroDeficitPattern (fun i => (w i).val) d (z:ℤ), overlapWeight d m p.val

/-- The growing-deficit sum costs at most 2H d^(1-q). Each deficit may have
a different word family. The finite cost metadata is tested at the word's
own cost before summing over words, with no maximum cost assumption. -/
theorem calibrated_stem_density_deficit_tail {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let f := f₀.filter P
      ∀ k q J : ℕ, 0 < k → 0 < q → ∀ (H : ℝ) (W : ℕ → Finset (Fin k → f.support)), 0 ≤ H →
        (∀ z ∈ Finset.Ico q J, ∀ w ∈ W z, let R := ∑ i, (w i).val.cost
          let V := ∑ i, branchingVertices (w i).val
          (2*(fixedWordCoreBase R:ℝ))^z*(14/15:ℝ)^R*stemDensityPrice V R ≤ H) →
        (∑ z ∈ Finset.Ico q J, stemWordDeficitMass d (m d) z (W z)) ≤ 2*H*(d:ℝ)^(1-(q:ℝ)) := by
  have data := calibrated_vertex_inputs hε hu fam
  filter_upwards [data.1.aspect_range,data.2,calibrated_profile_inputs hε hu fam,eventually_ge_atTop (2:ℕ)] with
    d hγ hb hd hd2 f₀ P _ f k q J hk hq H W hH price
  let g := stemWeighted f
  let wt (t : f.support) := |g t.val| *(15/16:ℝ)^t.val.cost
  have cost (t : f.support) : wt t = |f t.val| *(31/32:ℝ)^t.val.cost/(1024:ℝ)^(branchingVertices t.val) := by
    change |f t.val*(31/30:ℝ)^t.val.cost/(1024:ℝ)^(branchingVertices t.val)| * _ = _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(1024:ℝ)^(branchingVertices t.val)),
      abs_of_pos (by positivity : (0:ℝ)<(31/30:ℝ)^t.val.cost),show (31/32:ℝ)=(31/30)*(15/16) by norm_num,mul_pow]
    ring
  have hwt : 4*(∑ t, wt t) ≤ 1 := filtered_stem_mass (c d) (degree ε d) (12*degree ε d+2) _ hb P
  have nonneg (t : f.support) : 0 ≤ wt t := by dsimp only [wt]; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have single (z : ℕ) (hz : z ∈ Finset.Ico q J) :
      stemWordDeficitMass d (m d) z (W z) ≤ (H*d)*(d:ℝ)⁻¹^z := by
    let F (w : Fin k → f.support) := ((H*d)*(d:ℝ)⁻¹^z)*4^k*(∏ i, wt (w i))
    calc _ ≤ ∑ w ∈ W z, F w := by
           apply Finset.sum_le_sum
           intro w hw
           let R := ∑ i, (w i).val.cost
           let V := ∑ i, branchingVertices (w i).val
           let M := 2*(fixedWordCoreBase R:ℝ)
           let A := ∏ i, |f (w i).val|
           have bound := fixedWord_actual_deficit_mass_le_geometric (m:=m d) (fun i => (w i).val) hd.1 hk
             (hq.trans_le (Finset.mem_Ico.mp hz).1) (fun i => hd.2.2.2.1 _ (Finset.mem_filter.mp (w i).property).1)
             (R:=R) le_rfl (γ:=aspect d (m d)) (by unfold aspect; ring) (by linarith only [hγ.1]) hγ.2
           have hp := price z hz w hw
           change M^z*(14/15:ℝ)^R*((1024:ℝ)^V/(31/30:ℝ)^R) ≤ H at hp
           have prodwt : (∏ i, wt (w i)) = A*(31/32:ℝ)^R/(1024:ℝ)^V := by
             simp only [cost,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,A,R,V]
           apply (mul_le_mul_of_nonneg_left bound (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans
           have hprice := mul_le_mul_of_nonneg_right hp
             (show 0 ≤ ((d:ℝ)*(d:ℝ)⁻¹^z*4^k)*(∏ i, wt (w i)) from mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => nonneg (w i)))
           apply le_trans _ (hprice.trans_eq (by dsimp only [F]; ring))
           apply le_of_eq
           change A*((d:ℝ)*4^k*(7/8:ℝ)^R*(M/d)^z) = _
           rw [prodwt,show (31/32:ℝ)=(31/30)*(15/16) by norm_num,show (7/8:ℝ)=(14/15)*(15/16) by norm_num]
           simp only [div_pow,inv_pow,mul_pow]
           field_simp
         _ ≤ ∑ w, F w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
           dsimp only [F]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => nonneg _))
         _ = ((H*d)*(d:ℝ)⁻¹^z)*(4*(∑ t, wt t))^k := by dsimp only [F]; rw [←Finset.mul_sum,←Fintype.sum_pow,mul_pow,mul_assoc]
         _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => nonneg i)) hwt)
  have hinv : (d:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd2)
  have series := geom_sum_Ico_le_of_lt_one (inv_nonneg.mpr hd'.le) (hinv.trans_lt (by norm_num)) (m:=q) (n:=J)
  have geom : (∑ j ∈ Finset.Ico q J, (d:ℝ)⁻¹^j) ≤ 2*(d:ℝ)⁻¹^q := by
    apply series.trans ((div_le_iff₀ (by linarith : 0 < 1-(d:ℝ)⁻¹)).mpr _)
    nlinarith only [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (d:ℝ)⁻¹^q)]
  calc
    _ ≤ ∑ j ∈ Finset.Ico q J, (H*d)*(d:ℝ)⁻¹^j := Finset.sum_le_sum single
    _ ≤ (H*d)*(2*(d:ℝ)⁻¹^q) := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left geom (by positivity)
    _ = _ := by rw [Real.rpow_sub hd',Real.rpow_one,Real.rpow_natCast,inv_pow]; ring

/-- The entire growing-deficit tail on stem-rich words has the full
dimension rate when the word's geometric discount also pays its metadata.
Neither the word length nor the upper deficit cutoff enters the constant. -/
theorem calibrated_stem_rich_tail {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let f := f₀.filter P
      ∀ k q J : ℕ, 0 < k → 0 < q →
        let W := fun z => Finset.univ.filter (fun w : Fin k → f.support =>
          let R := ∑ i, (w i).val.cost
          220*(∑ i, branchingVertices (w i).val) ≤ R ∧ (2*(fixedWordCoreBase R:ℝ))^z ≤ (15/14:ℝ)^R)
        (∑ z ∈ Finset.Ico q J, stemWordDeficitMass d (m d) z (W z)) ≤ 2*(d:ℝ)^(1-(q:ℝ)) := by
  filter_upwards [calibrated_stem_density_deficit_tail hε hu fam] with d hall f₀ P _ f k q J hk hq W
  apply (hall P k q J hk hq 1 W zero_le_one _).trans_eq (by rw [mul_one])
  intro z _ w hw R V
  obtain ⟨hR,hmeta⟩ := Finset.mem_filter.mp hw |>.2
  have h1 : (2*(fixedWordCoreBase R:ℝ))^z*(14/15:ℝ)^R ≤ 1 := by
    calc _ ≤ (15/14:ℝ)^R*(14/15:ℝ)^R := mul_le_mul_of_nonneg_right hmeta (by positivity)
         _ = _ := by rw [←mul_pow]; norm_num
  exact (mul_le_mul_of_nonneg_right h1 (by dsimp [stemDensityPrice]; positivity)).trans
    (by simpa only [one_mul] using stemDensityPrice_le_one hR)

end EllipsoidFitting.Roadmap.ProfileEscape
