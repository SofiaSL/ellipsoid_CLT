import roadmap.critical_occupied_leading_energy

/-!
# Critical occupied

This module collects the following parts, each in its own section:

- `critical_occupied_leading_pricing`: Geometric energy decay of the leading occupied-cell field
- `critical_occupied_leading_full`: Full energy of the uncontracted field on occupied cells
- `critical_occupied_contracted_field`: The explicit remaining occupied-cell contractions
- `critical_occupied_single_fiber`: Fourier fibers with one contracted Gaussian pair
- `critical_occupied_single_energy`: Signed energy for exactly one Gaussian pair contraction
- `critical_occupied_single_full`: Energy of the complete field with one pair contraction
-/

/-! ## `critical_occupied_leading_pricing` -/

section

/-! # Geometric energy decay of the leading occupied-cell field

The first row and circle coincidence are charged to the two cost moments.
Their label prices contribute an inverse second power of dimension after
the matrix-size factor. Every additional coincidence gives geometric decay.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private leading_frobenius from roadmap.critical_occupied_leading_energy
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem combine_bin_price (h k : ℕ) :
    (3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3))*(1/(16*3^8):ℝ)^h*(1/256:ℝ)^k =
      (3^8*32*2^16)*(1/16:ℝ)^(h+k) := by
  rw [show 8*(h+1)=8*h+8 by omega,show 4*(k+1+3)=4*k+16 by omega,pow_add,pow_add, pow_add, pow_mul,pow_mul]
  calc _ = (3^8*32*2^16)*((3^8)*(1/(16*3^8)):ℝ)^h*((2^4)*(1/256):ℝ)^k := by rw [mul_pow,mul_pow]; ring
       _ = _ := by norm_num; ring

theorem calibrated_occupied_weighted_bin_budget {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=k+1) →
      ((3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3)))*(∑ t,∑ u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*∑ L,
        if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d (m d) else 0) ≤
        C/(d:ℝ)^2 * (1/16:ℝ)^(h+k) := by
  obtain ⟨A,hA,hpr⟩ := witness_pair_prices hε hu fam
  have ht (p : ℝ) (hp : 0< p) : Tendsto (fun d : ℕ => A*(d:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=A)).mul ((tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨(3^8*32*2^16)*(625*9*8)*(300000000:ℝ)^2,by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,hpr,
    (ht _ (by norm_num : (0:ℝ)<5/3)).eventually_le_const (by norm_num : (0:ℝ)<1/(16*3^8)),
    (ht _ (by norm_num : (0:ℝ)<2/3)).eventually_le_const (by norm_num : (0:ℝ)<1/256)] with d
    ⟨hd,hm,hb,_,_,hM⟩ hsample hprice hAs hAc f h k a P ha hP
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m d := by exact_mod_cast hd.trans_le hm
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  let u := (1/(16*3^8):ℝ)^h*(1/256:ℝ)^k
  have hU : 0≤ u := by dsimp [u]; positivity
  have he := occupied_weighted_self_energy_of_price hd (hd.trans_le hm) (by dsimp [γ,aspect]; positivity : 0≤γ)
    (by dsimp [γ,aspect];ring) f a ha P hP
    (U:=625*9/((m d:ℝ)*d)*u) (fun t w => by
      let W := (t.val.cost:ℝ)*w.val.cost
      have ht : (t.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ t.property
      have hw : (w.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ w.property
      have hW : W≤(S:ℝ)^2 := by simpa only [W,pow_two] using mul_le_mul ht hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hW0 : 0≤ W := by dsimp [W]; positivity
      have h₁ : 625*W/(m d:ℝ)≤1/(16*3^8) := (show 625*W/(m d:ℝ)≤625*(2*(S:ℝ))^2/(m d:ℝ) by
          apply div_le_div_of_nonneg_right _ hm0.le; nlinarith only [hW,sq_nonneg (S:ℝ)]).trans (hprice.1.trans hAs)
      have h₂ : 9*W/(d:ℝ)≤1/256 := (show 9*W/(d:ℝ)≤(4*(S:ℝ)+1)^2/(d:ℝ) by
          apply div_le_div_of_nonneg_right _ hd0.le; nlinarith only [hW,sq_nonneg (S:ℝ),Nat.cast_nonneg (α:=ℝ) S]).trans (hprice.2.trans hAc)
      have hx := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤625*W/(m d:ℝ)) h₁ h)
        (pow_le_pow_left₀ (by positivity : 0≤9*W/(d:ℝ)) h₂ k) (by positivity) (by positivity)
      calc _ = (625*W/(m d:ℝ))^h*(9*W/(d:ℝ))^k*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := by dsimp only [W]; rw [pow_succ,pow_succ]; ring
           _ ≤ u*(625*W/(m d:ℝ)*(9*W/(d:ℝ))) := mul_le_mul_of_nonneg_right hx (by positivity)
           _ = _ := by dsimp only [W];ring)
  have hM' : M^2≤(300000000:ℝ)^2 := pow_le_pow_left₀ hM0 hM 2
  have hm' : 1/(m d:ℝ)≤8/(d:ℝ)^2 := (div_le_div_iff₀ hm0 (sq_pos_of_pos hd0)).mpr (by linarith only [hsample])
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤(3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3)))).trans
  calc
    _ = ((3:ℝ)^(8*(h+1))*32*2^(4*(k+1+3))*(1/(16*3^8):ℝ)^h*(1/256:ℝ)^k)*(625*9)*(1/(m d:ℝ))*M^2 := by
      dsimp only [u,M,γ];field_simp
    _ ≤ ((3^8*32*2^16)*(1/16:ℝ)^(h+k))*(625*9)*(8/(d:ℝ)^2)*(300000000:ℝ)^2 := by rw [combine_bin_price];gcongr
    _ = _ := by ring

theorem calibrated_occupied_leading_bin_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=k+1) →
      (∫v,frobInner (occupiedLeadingSector f a P v) (occupiedLeadingSector f a P v) ∂gaussianSample d (m d)) ≤
        C/(d:ℝ)^2 * (1/4:ℝ)^(h+k) := by
  obtain ⟨C,hC,H⟩ := calibrated_occupied_weighted_bin_budget hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d h ⟨_,_,hc,_⟩ f j k a P ha hP
  have hx := leading_frobenius f a P _ (fun t u => orbitPrice t.val*orbitPrice u.val) (fun _ _=>mul_pos (orbitPrice_pos _) (orbitPrice_pos _))
    (occupied_leading_orbit_fiber f (retained_support_proper _ _ _ _ hc) P (j+1) (k+1) hP)
  exact hx.trans ((h j k a P ha hP).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16) (by norm_num : (1/16:ℝ)≤1/4) _) (by positivity)))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_leading_full` -/

section

/-! # Full energy of the uncontracted field on occupied cells

The geometric decay in each repeat count allows the entire signed matrix
to be summed in the original Frobenius second moment. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

private def bins (d m : ℕ) := Finset.range (m+1) ×ˢ Finset.range (d+1)
noncomputable def geometric (w : ℕ × ℕ) : ℝ := (1/2:ℝ)^(w.1+w.2)
theorem geometric_pos w : 0< geometric w := by dsimp [geometric]; positivity
theorem geometric_sum (d m : ℕ) : ∑w ∈ bins d m,geometric w≤4 := by
  simp only [bins,geometric,Finset.sum_product,pow_add,←Finset.mul_sum,←Finset.sum_mul]
  exact (mul_le_mul (sum_geometric_two_le _) (sum_geometric_two_le _) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq (by norm_num)

private theorem sum_occupied_bins {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2)
    (v : Fin m → Fin d → ℝ) :
    occupiedLeadingSector f a P v = ∑ w ∈ bins d m,occupiedLeadingSector f a
      (fun z => P z ∧ rowRepeats z.2.2=w.1+1 ∧ circleRepeats z.2.2=w.2+1) v := by
  ext i j
  simp only [occupiedLeadingSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P z ∧ z.source=i ∧ z.target=j
  · obtain ⟨hr,hk⟩ := hp z h.1
    let w : ℕ × ℕ := (rowRepeats z.2.2-1,circleRepeats z.2.2-1)
    have hw : w∈bins d m := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := rowRepeats_le_samples z; dsimp [w]; omega),
      Finset.mem_range.mpr (by have := circleRepeats_lt_dim z; dsimp [w]; omega)⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem w hw]
    · exact (ite_eq_left ⟨⟨h.1,by dsimp [w]; omega,by dsimp [w]; omega⟩,h.2⟩).symm
    · intro b _ hb
      apply ite_eq_right
      rintro ⟨⟨_,ha,hb'⟩,_⟩
      exact hb (Prod.ext (by dsimp [w]; omega) (by dsimp [w]; omega))
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun w _ => by exact ite_eq_right (fun hz => h ⟨hz.1.1,hz.2⟩)).symm

theorem geometric_frobenius {d m : ℕ} (A : ℕ × ℕ → Mat d) :
    frobInner (∑w ∈ bins d m,A w) (∑w ∈ bins d m,A w) ≤
      4*∑w ∈ bins d m, (geometric w)⁻¹*frobInner (A w) (A w) := by
  let T := bins d m
  let W := geometric
  have hW (w) : 0< W w := geometric_pos w
  have hentry (i j : Fin d) : (∑w∈T,A w i j)^2≤4*∑w∈T,(W w)⁻¹*(A w i j)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun w=>Real.sqrt (W w)) (fun w=>A w i j/Real.sqrt (W w))
    simp_rw [show ∀w,Real.sqrt (W w)*(A w i j/Real.sqrt (W w))=A w i j by intro w;field_simp [(Real.sqrt_pos.mpr (hW w)).ne'],
      div_pow,Real.sq_sqrt (hW _).le,div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (geometric_sum _ _) (Finset.sum_nonneg fun w _ => mul_nonneg (inv_nonneg.mpr (hW w).le) (sq_nonneg _)))
  simp only [frobInner_eq_sum,←sq,Matrix.sum_apply]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j).trans_eq
  simp_rw [←Finset.mul_sum]
  congr 1
  calc _ = ∑ i : Fin d,∑w∈T,∑j : Fin d,(W w)⁻¹*(A w i j)^2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
       _ = ∑w∈T,∑ i : Fin d,∑j : Fin d,(W w)⁻¹*(A w i j)^2 := Finset.sum_comm
       _ = _ := by simp_rw [←Finset.mul_sum];rfl

theorem calibrated_occupied_leading_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2) →
      (∫v,frobInner (occupiedLeadingSector f a P v) (occupiedLeadingSector f a P v) ∂gaussianSample d (m d)) ≤
        C/(d:ℝ)^2 := by
  obtain ⟨C,hC,hE⟩ := calibrated_occupied_leading_bin_energy hε hu hs fam
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [hE] with d he f a P ha hp
  let T := bins d (m d)
  let Q w := fun z : PairRecord f d (m d) => P z ∧ rowRepeats z.2.2=Prod.fst w+1 ∧ circleRepeats z.2.2=Prod.snd w+1
  let A := fun w => occupiedLeadingSector f a (Q w)
  let μ := gaussianSample d (m d)
  let X w v := frobInner (A w v) (A w v)
  have hI w : Integrable (X w) μ := by
    simp only [X,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((leading_poly f a (Q w) i j).pow 2).integrable
  have hpt v : frobInner (occupiedLeadingSector f a P v) (occupiedLeadingSector f a P v) ≤
      4*∑w∈T,(geometric w)⁻¹*X w v := by
    simp only [sum_occupied_bins f a P hp v]
    exact geometric_frobenius (m:=m d) (fun w=> A w v)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => frobInner_self_nonneg _)
    ((integrable_finsetSum T (fun w _ => (hI w).const_mul _)).const_mul 4) (ae_of_all _ hpt)).trans
  rw [integral_const_mul,integral_finsetSum T (fun w _ => (hI w).const_mul _)]
  simp_rw [integral_const_mul]
  have hterm (w : ℕ × ℕ) : (geometric w)⁻¹*(∫v,X w v ∂μ)≤ C/(d:ℝ)^2*geometric w := by
    have H := he w.1 w.2 a (Q w) ha (fun z hz => hz.2)
    have hh : (1/4:ℝ)^(w.1+w.2)=(geometric w)^2 := by
      rw [geometric,←pow_mul,mul_comm, pow_mul];norm_num
    rw [hh] at H
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (geometric_pos w).le)).trans_eq (by field_simp [(geometric_pos w).ne'])
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hterm w)) (by norm_num : (0:ℝ)≤4)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geometric_sum d (m d)) (by positivity : 0≤ C/(d:ℝ)^2)) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_contracted_field` -/

section

/-! # The explicit remaining occupied-cell contractions

Selecting a nonempty subset of coordinates forces a lower Hermite term at
each selected cell. Every unselected cell carries the highest Hermite degree.
The sum evaluates on the very same sample and with the same signs as the
original occupied-cell matrix. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- Sum of the lower Hermite terms when a pair of local factors shares a cell. -/
noncomputable def contractedCell (d : ℕ) (a b : Fin 3) (x : ℝ) : ℝ :=
  if a=0 ∨ b=0 then 0 else if a=1 ∧ b=1 then 1/d else if a=2 ∧ b=2 then
    (4/d)*(sampleHermite d 2).eval x+2*(1/(d:ℝ))^2 else (2/d)*x

theorem hermite_cell_split (d : ℕ) (a b : Fin 3) (x : ℝ) :
    (sampleHermite d a).eval x*(sampleHermite d b).eval x =
      contractedCell d a b x+(sampleHermite d (a.val+b.val)).eval x := by
  fin_cases a <;> fin_cases b <;> norm_num [contractedCell,sampleHermite] <;> ring

noncomputable def occupiedContractedWeight {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑J∈(Finset.univ : Finset (Finset (Fin m × Fin d))).erase ∅,
    (∏ p∈J,contractedCell d (leftF z p.1 p.2) (rightF z p.1 p.2) (v p.1 p.2))*
      ∏p∈Jᶜ,(sampleHermite d (occupiedLeadingIndex z p.1 p.2).val).eval (v p.1 p.2)

theorem occupied_weight_split {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) :
    z.2.2.weight v = DerivativeFourier.basis (fun s c => (occupiedLeadingIndex z s c).val) v + occupiedContractedWeight z v := by
  let L := fun p : Fin m × Fin d => contractedCell d (leftF z p.1 p.2) (rightF z p.1 p.2) (v p.1 p.2)
  let U := fun p : Fin m × Fin d => (sampleHermite d (occupiedLeadingIndex z p.1 p.2).val).eval (v p.1 p.2)
  let term := fun J : Finset (Fin m × Fin d) => (∏p∈J,L p)*∏p∈Jᶜ,U p
  have he : z.2.2.weight v=coordinateHermite (leftF z) v*coordinateHermite (rightF z) v := by
    unfold PairLabeling.weight
    rw [(Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _),
        (Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _)]
  have empty : term ∅=DerivativeFourier.basis (fun s c => (occupiedLeadingIndex z s c).val) v := by
    simp only [term,Finset.prod_empty,one_mul,Finset.compl_empty,Fintype.prod_prod_type]
    rfl
  calc
    _ = ∏p,(L p+U p) := by
      rw [he,Fintype.prod_prod_type]
      simp only [coordinateHermite,←Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun c _ => hermite_cell_split d _ _ _
    _ = ∑J,term J := Fintype.prod_add L U
    _ = term ∅ + occupiedContractedWeight z v := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    _ = _ := by rw [empty]

private def occupiedMask {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  terminalNonback z ∧ ¬cellsDisjoint z.2.2 ∧ 0< circleRepeats z.2.2

noncomputable def firstOccupiedContractions {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑z : PairRecord f d m, if occupiedMask z ∧ z.source=i ∧ z.target=j then
    terminalAmplitude (d:=d) ε f z.1 z.2.1 * occupiedContractedWeight z v else 0

theorem first_occupied_sub_contractions {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstContactFields ε f v 1-firstOccupiedContractions ε f v =
      occupiedLeadingSector f (terminalAmplitude (d:=d) ε f) occupiedMask v := by
  ext i j
  change pairSector f _ occupiedMask v i j-firstOccupiedContractions ε f v i j=_
  simp only [pairSector,firstOccupiedContractions,occupiedLeadingSector,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs
  · rw [occupied_weight_split z v,mul_add,add_sub_cancel_right]
    rfl
  · simp

private theorem occupied_repeats {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (hz : occupiedMask z) :
    0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2 := by
  refine ⟨?_,hz.2.2⟩
  by_contra! h
  apply hz.2.1
  apply cellsDisjoint_of_rows
  intro a b hh
  have : 0< rowRepeats z.2.2 := by
    rw [rowRepeats_eq]
    exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,hh⟩⟩⟩
  omega

theorem calibrated_first_occupied_contraction_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀r : ℝ,0< r → gaussianSample d (m d) {v | r<‖firstContactFields ε f v 1-firstOccupiedContractions ε f v‖} ≤
        ENNReal.ofReal (C/((d:ℝ)^2*r^2)) := by
  obtain ⟨C,hC,hE⟩ := calibrated_occupied_leading_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hE] with d he f r hr
  let M := occupiedLeadingSector (d:=d) (m:=m d) f (terminalAmplitude (d:=d) ε f) occupiedMask
  let μ := gaussianSample d (m d)
  have hi : Integrable (fun v => frobInner (M v) (M v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((leading_poly f _ _ i j).pow 2).integrable
  have h := (hi.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v => div_nonneg (frobInner_self_nonneg _) (sq_nonneg _))
    (s:={v | r<‖M v‖}) (fun v hv => by apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr; simpa only [one_mul] using
      (pow_le_pow_left₀ hr.le hv.le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at h
  simp_rw [first_occupied_sub_contractions]
  exact h.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (he _ _ (terminalAmplitude_sq ε _) occupied_repeats) (sq_nonneg _)).trans_eq (div_div ..)))

theorem calibrated_first_occupied_contracted_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstContactFields ε f v 1-firstOccupiedContractions ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  obtain ⟨C,hC,hE⟩ := calibrated_first_occupied_contraction_error hε hu hs fam
  have ht : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => zero_le)
  have hlarge := ((tendsto_rpow_atTop (by positivity : 0<2*η)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*L^2)
  filter_upwards [hlarge,hE,eventually_ge_atTop (1:ℕ)] with d hlarge he hd
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  simp only [not_le]
  apply (he (r/L) (div_pos hr hL)).trans
  apply ENNReal.ofReal_le_ofReal
  have hrd : (d:ℝ)*r^2=(d:ℝ)^(2*η) := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le]
    calc _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^((-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_one]
         _ = _ := by rw [←Real.rpow_add hd0];congr 1;push_cast;ring
  have hg : C*L^2≤(d:ℝ)*r^2 := hrd ▸ hlarge
  rw [div_le_div_iff₀ (by positivity) hd0,div_pow]
  field_simp
  exact hg

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_single_fiber` -/

section

/-! # Fourier fibers with one contracted Gaussian pair

Exactly one shared sample row now has total Hermite degree six. The
resulting Fourier array therefore identifies the marked row, leaving
one possible dimension factor for the column of the erased pair. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private T from roadmap.critical_nonback_geometry
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private sharedCells sharedRows shared_cell_count leading_shared_rows from roadmap.critical_occupied_leading_energy
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def hasPairAt (z : PairRecord f d m) (u : Fin m × Fin d) : Prop := leftF z u.1 u.2≠0 ∧ rightF z u.1 u.2≠0

noncomputable def singleOccupiedIndex (z : PairRecord f d m) (u : Fin m × Fin d) (s : Fin m) (c : Fin d) : Fin 5 :=
  if (s,c)=u then ⟨(occupiedLeadingIndex z s c).val-2,by have := (occupiedLeadingIndex z s c).isLt;omega⟩ else occupiedLeadingIndex z s c

private theorem paired_rows (z : PairRecord f d m) (u : Fin m × Fin d) (hu : hasPairAt z u) :
    u.1∈Set.range z.2.2.leftSquare ∧ u.1∈Set.range z.2.2.rightSquare := by
  constructor
  · by_contra hh
    exact hu.1 ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hh _)
  · by_contra hh
    exact hu.2 ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hh _)

private theorem total_degree_resume (z : PairRecord f d m) (u : Fin m × Fin d) (hu : hasPairAt z u) (s : Fin m) (c : Fin d) :
    (singleOccupiedIndex z u s c).val+(if (s,c)=u then 2 else 0)=(occupiedLeadingIndex z s c).val := by
  by_cases hh : (s,c)=u
  · subst u
    have hl : 0<(leftF z s c).val := Nat.pos_of_ne_zero (fun h => hu.1 (Fin.ext h))
    have hr : 0<(rightF z s c).val := Nat.pos_of_ne_zero (fun h => hu.2 (Fin.ext h))
    simp only [singleOccupiedIndex,ite_true,occupiedLeadingIndex]
    omega
  · simp [singleOccupiedIndex,hh]

theorem single_occupied_degree_six (z : PairRecord f d m) (u : Fin m × Fin d) (hu : hasPairAt z u) (s : Fin m) :
    (∑c,(singleOccupiedIndex z u s c).val)=6 ↔ s=u.1 := by
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl fun c _ => total_degree_resume z u hu s c
  simp only [Finset.sum_add_distrib,occupiedLeadingIndex] at H
  rw [show (∑c,(leftF z s c).val)=_ from placed_row_degree ..,show (∑c,(rightF z s c).val)=_ from placed_row_degree ..] at H
  obtain ⟨r,j⟩ := u
  by_cases hs : s=r
  · subst s
    have hh := paired_rows z (r,j) hu
    simp only [hh.1,hh.2,ite_true,Prod.mk.injEq,true_and] at H
    change (∑ c,(singleOccupiedIndex z (r,j) r c).val)=6 ↔ r=r
    simp only [iff_true]
    simp at H
    omega
  · simp only [Prod.mk.injEq,hs,false_and,ite_false,Finset.sum_const_zero,add_zero] at H
    split_ifs at H <;> simp_all

theorem pair_cells_card_le (z : PairRecord f d m) :
    (Finset.univ.filter (hasPairAt z)).card ≤ 8*rowRepeats z.2.2 := by
  apply (Finset.card_le_card _).trans (shared_cell_count z)
  intro u hu
  have hh := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(leading_shared_rows z _).mpr (paired_rows z u hh),?_⟩
  intro he
  have hx := congrArg Fin.val he
  change (leftF z u.1 u.2).val+(rightF z u.1 u.2).val=0 at hx
  exact hh.1 (Fin.ext (by omega))

/-- Recover the leading index from the singly contracted index, the row
of degree six, and a choice of its marked column. -/
theorem single_occupied_orbit_fiber (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : Fin m → Fin d → Fin 5) :
    let E := Finset.univ.filter (fun w : PairRecord f d m × (Fin m × Fin d) =>
      ((P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ hasPairAt w.1 w.2) ∧ singleOccupiedIndex w.1 w.2=F)
    (∑w∈E,orbitPrice w.1.1.val*orbitPrice w.1.2.1.val) ≤ (d:ℝ)*((3:ℝ)^(8*h)*32*2^(4*(k+3))) := by
  intro E
  let ρ := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let N := (3:ℝ)^(8*h)*32*2^(4*(k+3))
  have hE {w} (hw : w∈E) : ((P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ hasPairAt w.1 w.2) ∧ singleOccupiedIndex w.1 w.2=F :=
    (Finset.mem_filter.mp hw).2
  have row {w y} (hw : w∈E) (hy : y∈E) : w.2.1=y.2.1 := by
    apply (single_occupied_degree_six y.1 y.2 (hE hy).1.2 w.2.1).mp
    rw [(hE hy).2,←(hE hw).2]
    exact (single_occupied_degree_six w.1 w.2 (hE hw).1.2 _).mpr rfl
  have slice (c : Fin d) : ∑w∈E.filter (fun w => w.2.2=c),ρ w.1 ≤ N := by
    let D := E.filter (fun w => w.2.2=c)
    by_cases hh : D.Nonempty
    · obtain ⟨y,hy⟩ := hh
      obtain ⟨hyE,hyc⟩ := Finset.mem_filter.mp hy
      let Y := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=occupiedLeadingIndex y.1)
      have same {w} (hw : w∈D) : w.2=y.2 :=
        Prod.ext (row (Finset.mem_filter.mp hw).1 hyE) ((Finset.mem_filter.mp hw).2.trans hyc.symm)
      have hin : D.image Prod.fst⊆Y := by
        rintro _ hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        have hwE := (Finset.mem_filter.mp hw).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hE hwE).1.1,?_⟩
        funext s c
        apply Fin.ext
        rw [←total_degree_resume w.1 w.2 (hE hwE).1.2 s c,←total_degree_resume y.1 y.2 (hE hyE).1.2 s c,
          (hE hwE).2,(hE hyE).2,same hw]
      calc _ = ∑z∈D.image Prod.fst,ρ z := by
             rw [Finset.sum_image (fun w hw z hz he => Prod.ext he ((same hw).trans (same hz).symm))]
           _ ≤ ∑z∈Y,ρ z := Finset.sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
           _ ≤ _ := occupied_leading_orbit_fiber f hf P h k hp i j _
    · change (∑w∈D,ρ w.1)≤ N
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
      dsimp [N]; positivity
  change (∑w∈E,ρ w.1)≤(d:ℝ)*N
  rw [←Finset.sum_fiberwise E (fun w=>w.2.2)]
  exact (Finset.sum_le_sum (fun c _ => slice c)).trans_eq (by simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_single_energy` -/

section

/-! # Signed energy for exactly one Gaussian pair contraction

The resulting row of degree six specifies the row of the marked cell.
The remaining hidden column costs one factor of dimension. The two
first contact prices cover that factor at the single-location radius. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private weighted_fourier_sum mass_le_weight_sq naturals from roadmap.critical_occupied_leading_energy
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def singlePairCoeff (z : PairRecord f d m) (p : Fin m × Fin d) : ℝ :=
  ((leftF z p.1 p.2).val:ℝ)*(rightF z p.1 p.2).val / d

private theorem marked_local (d : ℕ) (a b : Fin 3) (ha : a≠0) (hb : b≠0) :
    ((a.val:ℝ)*b.val/d)^2*weight d (a.val+b.val-2) ≤ 16*weight d (a.val+b.val) := by
  let n := a.val+b.val
  have hn : 2≤ n := Nat.add_le_add (Nat.pos_of_ne_zero (fun h=>ha (Fin.ext h))) (Nat.pos_of_ne_zero (fun h=>hb (Fin.ext h)))
  have hF : (((n-2).factorial:ℕ):ℝ)≤ n.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
  have hA : ((a.val:ℝ)*b.val)^2≤16 := by fin_cases a <;> fin_cases b <;> norm_num
  have hpow : (d:ℝ)⁻¹^2*(d:ℝ)⁻¹^(n-2)=(d:ℝ)⁻¹^n := by rw [←pow_add];congr 1;omega
  change ((a.val:ℝ)*b.val/d)^2*((n-2).factorial*(d:ℝ)⁻¹^(n-2))≤16*(n.factorial*(d:ℝ)⁻¹^n)
  calc _ = (((a.val:ℝ)*b.val)^2*(n-2).factorial)*((d:ℝ)⁻¹^2*(d:ℝ)⁻¹^(n-2)) := by rw [div_eq_mul_inv];ring
       _ ≤ (16*(n.factorial:ℝ))*((d:ℝ)⁻¹^2*(d:ℝ)⁻¹^(n-2)) :=
         mul_le_mul_of_nonneg_right (mul_le_mul hA hF (Nat.cast_nonneg _) (by norm_num)) (by positivity)
       _ = _ := by rw [hpow];ring

private theorem marked_mass (z : PairRecord f d m) (p : Fin m × Fin d) (hp : hasPairAt z p) :
    (singlePairCoeff z p)^2*mass (naturals (singleOccupiedIndex z p))≤16*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_le_weight_sq z) (by norm_num : (0:ℝ)≤16))
  let G := occupiedLeadingIndex z
  let F := singleOccupiedIndex z p
  let W := fun q : Fin m × Fin d => weight d (G q.1 q.2).val
  have he : (∏ q∈Finset.univ.erase p,weight d (F q.1 q.2).val) = ∏q∈Finset.univ.erase p,W q := by
    apply Finset.prod_congr rfl;intro q hq
    simp [F,G,W,singleOccupiedIndex,(Finset.mem_erase.mp hq).1]
  change _*(∏ s,∏c,weight d (F s c).val)≤16*(∏s,∏c,W (s,c))
  rw [←Fintype.prod_prod_type (f:=fun q : Fin m × Fin d=>weight d (F q.1 q.2).val),
    ←Fintype.prod_prod_type (f:=W),←Finset.prod_erase_mul _ _ (Finset.mem_univ p),←Finset.prod_erase_mul _ W (Finset.mem_univ p),he]
  rw [mul_left_comm,mul_left_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun q _ => by dsimp [W,weight];positivity)
  simpa only [F,singleOccupiedIndex,Prod.mk.eta,ite_true,singlePairCoeff,W,G,occupiedLeadingIndex] using
    marked_local d (leftF z p.1 p.2) (rightF z p.1 p.2) hp.1 hp.2

noncomputable def singleOccupiedSector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑w : PairRecord f d m × (Fin m × Fin d),if (P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ hasPairAt w.1 w.2 then
    (a w.1.1 w.1.2.1*singlePairCoeff w.1 w.2)*basis (naturals (singleOccupiedIndex w.1 w.2)) v else 0

theorem single_occupied_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) : IsPolyFn (fun v=>singleOccupiedSector f a P v i j) := by
  unfold singleOccupiedSector
  apply IsPolyFn.sum;intro w _
  split_ifs
  · exact (basis_poly _).smul _
  · exact IsPolyFn.const _

private theorem marked_entry (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) (i j : Fin d) :
    (∫v,(singleOccupiedSector f a P v i j)^2 ∂gaussianSample d m) ≤
      ((d:ℝ)*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*(128*h))*
      ∑z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
        ((a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val))*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  let ρ := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let W := fun z : PairRecord f d m => (A z)^2/ρ z*(∫v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hρ z : 0<ρ z := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hW z : 0≤ W z := mul_nonneg (div_nonneg (sq_nonneg _) (hρ _).le) (integral_nonneg fun _ => sq_nonneg _)
  let I := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j
  let E := Finset.univ.filter (fun w : PairRecord f d m × (Fin m × Fin d) => I w.1 ∧ hasPairAt w.1 w.2)
  let B := (d:ℝ)*((3:ℝ)^(8*h)*32*2^(4*(k+3)))
  have hc F : (∑w∈E.filter (fun w=>singleOccupiedIndex w.1 w.2=F),ρ w.1) ≤ B := by
    simpa only [E,Finset.filter_filter] using single_occupied_orbit_fiber f hf P h k hp i j F
  have H := weighted_fourier_sum E (fun w=>singleOccupiedIndex w.1 w.2) (fun w=>A w.1*singlePairCoeff w.1 w.2) (fun w=>ρ w.1) (fun w=>hρ _) hc
  have hre v : singleOccupiedSector f a P v i j=∑w∈E,(A w.1*singlePairCoeff w.1 w.2)*basis (naturals (singleOccupiedIndex w.1 w.2)) v := by simp only [singleOccupiedSector,E,I,A,Finset.sum_filter]
  simp_rw [hre]
  apply H.trans
  change B*_≤(B*(128*(h:ℝ)))*(∑z,if I z then W z else 0)
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  have hpt (w) (hw : w∈E) :
      ((A w.1*singlePairCoeff w.1 w.2)^2/ρ w.1)*mass (naturals (singleOccupiedIndex w.1 w.2)) ≤ 16*W w.1 := by
    have hx := marked_mass w.1 w.2 (Finset.mem_filter.mp hw).2.2
    calc _ = ((A w.1)^2/ρ w.1)*((singlePairCoeff w.1 w.2)^2*mass (naturals (singleOccupiedIndex w.1 w.2))) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hx (div_nonneg (sq_nonneg _) (hρ _).le)).trans_eq (by dsimp [W];ring)
  apply (Finset.sum_le_sum hpt).trans
  dsimp only [E]
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : I z
  · have hcard := pair_cells_card_le z
    rw [(hp z hz.1).1] at hcard
    simp only [hz,true_and,ite_true]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (((Finset.univ.filter (hasPairAt z)).card:ℕ):ℝ)≤8*h by exact_mod_cast hcard)
      (mul_nonneg (by norm_num) (hW z))).trans_eq (by dsimp only [W,A,ρ];ring)
  · simp only [hz,false_and,ite_false,Finset.sum_const_zero,mul_zero,le_refl]

private theorem marked_frobenius (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) :
    (∫v,frobInner (singleOccupiedSector f a P v) (singleOccupiedSector f a P v) ∂gaussianSample d m) ≤
      ((d:ℝ)*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*(128*h))*
      (∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
        ∑L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let B := (d:ℝ)*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*(128*h)
  let ρ := fun t u : f.support => orbitPrice t.val*orbitPrice u.val
  let A := singleOccupiedSector f a P
  let W := fun z : PairRecord f d m => ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hE : (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((single_occupied_poly f a P i j).pow 2).integrable))
    · intro i _
      exact integrable_finsetSum _ (fun j _ => ((single_occupied_poly f a P i j).pow 2).integrable)
  apply hE.le.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => marked_entry f hf a P h k hp i j))).trans_eq ?_)
  change (∑ i,∑ j,(B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then W z else 0) = _
  simp_rw [←Finset.mul_sum]
  congr 1
  let K := fun (i j : Fin d) (z : PairRecord f d m) => if P z ∧ z.source=i ∧ z.target=j then W z else 0
  change (∑ i, ∑ j, ∑ z,K i j z)=_
  have hswap : (∑ i, ∑ j,∑ z,K i j z) = ∑ z,∑ i,∑ j,K i j z := by
    calc _ = ∑ i, ∑ z,∑ j,K i j z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [hswap]
  have h (z : PairRecord f d m) :
      (∑ i,∑ j,K i j z) = if P z then W z else 0 := by
    dsimp only [K]
    by_cases hp : P z
    · simp only [hp,true_and,ite_and]
      simp
    · simp [hp]
  simp_rw [h]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp only [W,ρ]
  split_ifs <;> simp

theorem calibrated_single_occupied_bin_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀z,P z → rowRepeats z.2.2=h+1 ∧ circleRepeats z.2.2=k+1) →
      (∫v,frobInner (singleOccupiedSector f a P v) (singleOccupiedSector f a P v) ∂gaussianSample d (m d))≤
        C/d*(1/4:ℝ)^(h+k) := by
  obtain ⟨C,hC,H⟩ := calibrated_occupied_weighted_bin_budget hε hu hs fam
  refine ⟨128*C,by positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d he ⟨hd,_,hc,_⟩ f h k a P ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hterm := mul_le_mul_of_nonneg_left (he h k a P ha hp) (show 0≤(d:ℝ)*(128*(h+1:ℕ)) by positivity)
  have hexp : ((h+1:ℕ):ℝ)≤(4:ℝ)^(h+k) := by
    have h₀ : h+1≤2^h := h.lt_two_pow_self
    exact_mod_cast (h₀.trans (Nat.pow_le_pow_left (by decide : 2≤4) h)).trans
      (Nat.pow_le_pow_right (by decide : 0<4) (Nat.le_add_right h k))
  have hgeo := mul_le_mul_of_nonneg_right hexp (show 0≤(1/16:ℝ)^(h+k) by positivity)
  rw [←mul_pow,show (4:ℝ)*(1/16)=1/4 by norm_num] at hgeo
  apply (marked_frobenius f (retained_support_proper _ _ _ _ hc) a P (h+1) (k+1) hp).trans
  apply le_trans ?_ (hterm.trans ?_)
  · apply le_of_eq;push_cast;ring
  · push_cast at hgeo ⊢
    have hh := mul_le_mul_of_nonneg_left hgeo (show 0≤128*C/d by positivity)
    convert hh using 1 <;> field_simp <;> ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_single_full` -/

section

/-! # Energy of the complete field with one pair contraction -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

open EllipsoidFitting.Roadmap.FirstFluctuation (bins geometric geometric_pos geometric_sum geometric_frobenius)

private theorem sum_marked_bins {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2)
    (v : Fin m → Fin d → ℝ) :
    singleOccupiedSector f a P v = ∑ w ∈ bins d m,singleOccupiedSector f a
      (fun z => P z ∧ rowRepeats z.2.2=w.1+1 ∧ circleRepeats z.2.2=w.2+1) v := by
  ext i j
  simp only [singleOccupiedSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let z := y.1
  by_cases h : (P z ∧ z.source=i ∧ z.target=j) ∧ hasPairAt z y.2
  · obtain ⟨hr,hk⟩ := hp z h.1.1
    let w : ℕ × ℕ := (rowRepeats z.2.2-1,circleRepeats z.2.2-1)
    have hw : w∈bins d m := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := rowRepeats_le_samples z; dsimp [w]; omega),
      Finset.mem_range.mpr (by have := circleRepeats_lt_dim z; dsimp [w]; omega)⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem w hw]
    · have hh : rowRepeats z.2.2=w.1+1 := by dsimp [w];omega
      have hk' : circleRepeats z.2.2=w.2+1 := by dsimp [w];omega
      exact (ite_eq_left ⟨⟨⟨h.1.1,hh,hk'⟩,h.1.2⟩,h.2⟩).symm
    · intro b _ hb
      apply ite_eq_right
      rintro ⟨⟨⟨_,ha,hb'⟩,_⟩,_⟩
      change rowRepeats z.2.2=b.1+1 at ha
      change circleRepeats z.2.2=b.2+1 at hb'
      exact hb (Prod.ext (by dsimp [w]; omega) (by dsimp [w]; omega))
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun w _ => by exact ite_eq_right (fun hz => h ⟨⟨hz.1.1.1,hz.1.2⟩,hz.2⟩)).symm

theorem calibrated_single_occupied_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< rowRepeats z.2.2 ∧ 0< circleRepeats z.2.2) →
      (∫v,frobInner (singleOccupiedSector f a P v) (singleOccupiedSector f a P v) ∂gaussianSample d (m d)) ≤
        C/(d:ℝ) := by
  obtain ⟨C,hC,hE⟩ := calibrated_single_occupied_bin_energy hε hu hs fam
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [hE] with d he f a P ha hp
  let T := bins d (m d)
  let Q w := fun z : PairRecord f d (m d) => P z ∧ rowRepeats z.2.2=Prod.fst w+1 ∧ circleRepeats z.2.2=Prod.snd w+1
  let A := fun w => singleOccupiedSector f a (Q w)
  let μ := gaussianSample d (m d)
  let X w v := frobInner (A w v) (A w v)
  have hI w : Integrable (X w) μ := by
    simp only [X,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((single_occupied_poly f a (Q w) i j).pow 2).integrable
  have hpt v : frobInner (singleOccupiedSector f a P v) (singleOccupiedSector f a P v) ≤
      4*∑w∈T,(geometric w)⁻¹*X w v := by
    simp only [sum_marked_bins f a P hp v]
    exact geometric_frobenius (m:=m d) (fun w=> A w v)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => frobInner_self_nonneg _)
    ((integrable_finsetSum T (fun w _ => (hI w).const_mul _)).const_mul 4) (ae_of_all _ hpt)).trans
  rw [integral_const_mul,integral_finsetSum T (fun w _ => (hI w).const_mul _)]
  simp_rw [integral_const_mul]
  have hterm (w : ℕ × ℕ) : (geometric w)⁻¹*(∫v,X w v ∂μ)≤ C/(d:ℝ)*geometric w := by
    have H := he w.1 w.2 a (Q w) ha (fun z hz => hz.2)
    have hh : (1/4:ℝ)^(w.1+w.2)=(geometric w)^2 := by
      rw [geometric,←pow_mul,mul_comm, pow_mul];norm_num
    rw [hh] at H
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (geometric_pos w).le)).trans_eq (by field_simp [(geometric_pos w).ne'])
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hterm w)) (by norm_num : (0:ℝ)≤4)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geometric_sum d (m d)) (by positivity : 0≤ C/(d:ℝ))) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
