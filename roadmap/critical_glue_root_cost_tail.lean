import roadmap.critical_glue_kernel_cost_energy
import roadmap.critical_glue_block_sampling
import roadmap.critical_glue_block_projection
import roadmap.critical_nonback_geometry_contracted

/-!
# Critical glue root cost tail

This module collects the following parts, each in its own section:

- `critical_glue_block_cost_energy`: Frobenius energy after restricting to a panel of endpoint columns
- `critical_glue_kernel_product_energy`: Charging both tree costs before exposing the root kernel
- `critical_glue_product_good`: Discarding contracted contacts with large tree-cost product
- `critical_glue_root_moments`: Homogeneous moments of the exposed contracted root kernel
- `critical_glue_root_moments_calibrated`: Calibrated logarithmic-cost tails for the contracted kernel
- `critical_glue_root_cost_tail`: An unconditional operator bound on every clean block at growing cost
-/

/-! ## `critical_glue_block_cost_energy` -/

section

/-! # Frobenius energy after restricting to a panel of endpoint columns

Both endpoints of a matrix entry must lie in the selected panel. The
resulting squared panel-size fraction is available in addition to the
tree-cost gain, with arbitrary deterministic exterior masks. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_glue_panel_cost_energy {ε : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H : ℕ} {n : Fin 3} {e c : ℕ}
    (h0 : CalibratedKernelCostEnergy hε hu m b H n e c) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (k : ℕ) (I : Fin k ↪ Fin d),
      0< T → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
      (∫ v,frobInner ((glueSector f a P n v).submatrix I I) ((glueSector f a P n v).submatrix I I) ∂gaussianSample d (m d)) ≤
        C*(k:ℝ)^2/((d:ℝ)^(e+2)*T^c) := by
  obtain ⟨C,hC,h⟩ := h0
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with d he hd1 f T a P k I hT ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd1
  let A := glueSector f a P n
  let V := C/((d:ℝ)^(e+2)*T^c)
  have hentry (i j : Fin k) : (∫ v,(A v (I i) (I j))^2 ∂gaussianSample d (m d)) ≤ V := by
    by_cases hij : i=j
    · subst j
      simp only [A,glueSector_diag_zero f a P (fun z hz => (hp z hz).1),zero_pow (by decide : 2≠0),integral_zero]
      dsimp [V]; positivity
    · have hu0 := he T a P (I i) (I j) Finset.univ hT (I.injective.ne hij) ha hp
      rw [Finset.card_univ,Fintype.card_fin] at hu0
      rw [glueSector_entry_energy_eq f a P (fun z hz => (hp z hz).1) n (I i) (I j) (I.injective.ne hij)]
      have hu' : (∫ v,∑ r,(glueRootKernel f a P n v (I i) (I j) r)^2 ∂gaussianSample d (m d)) ≤
          C/((d:ℝ)^e*T^c) := by
        apply hu0.trans
        by_cases hm : m d=0
        · simp only [hm,Nat.cast_zero,mul_zero,zero_mul,div_zero]; positivity
        · field_simp; exact le_rfl
      apply (mul_le_mul_of_nonneg_left hu' (sq_nonneg ((d:ℝ)⁻¹))).trans_eq
      dsimp [V]
      rw [pow_add]
      ring
  simp only [frobInner_eq_sum,Matrix.submatrix_apply,←sq]
  have hI (i j : Fin k) := ((glueSector_poly f a P n (I i) (I j)).pow 2).integrable
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,V]
  ring

/-- The prescribed clean-panel size is bounded above as well as below.
This upper bound turns the squared area fraction into inverse cost squared. -/
theorem glue_panel_size_mul_cost {d R : ℕ} (hfit : 2*R≤ d) :
    glueBlockSize d R*R≤2*d := by
  have h := Nat.div_mul_le_self (d-2) (4*R)
  dsimp only [glueBlockSize]
  nlinarith only [h,hfit,Nat.sub_le d 2]

/-- At fixed total cost R the usual clean block has an additional
`R^(-2)` gain in its mean squared Frobenius norm. For a contracted
one-row field this gives `C/R^4` even for unbalanced tree costs. -/
theorem calibrated_glue_exact_panel_energy {ε : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H : ℕ} {n : Fin 3} {e c : ℕ}
    (h0 : CalibratedKernelCostEnergy hε hu m b H n e c) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (R : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (I : Fin (glueBlockSize d R) ↪ Fin d),
      0< R → 2*R≤ d → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ z.1.val.cost+z.2.1.val.cost=R) →
      (∫ v,frobInner ((glueSector f a P n v).submatrix I I) ((glueSector f a P n v).submatrix I I) ∂gaussianSample d (m d)) ≤
        C/((d:ℝ)^e*(R:ℝ)^(c+2)) := by
  obtain ⟨C,hC,h⟩ := calibrated_glue_panel_cost_energy h0
  refine ⟨4*C*2^c,by positivity,?_⟩
  filter_upwards [h] with d he f R a P I hR hfit ha hp
  let k := glueBlockSize d R
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  have hd0 : (0:ℝ)< d := by exact_mod_cast (by omega : 0< d)
  have hmax (z : PairRecord f d (m d)) (hz : P z) : (R:ℝ)/2 ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) := by
    have hh : (z.1.val.cost:ℝ)+z.2.1.val.cost=R := by exact_mod_cast (hp z hz).2.2
    linarith only [hh,le_max_left (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ),le_max_right (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)]
  apply (he ((R:ℝ)/2) a P k I (by positivity) ha (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1,hmax z hz⟩)).trans
  have hratio : (k:ℝ)*R/d≤2 := (div_le_iff₀ hd0).mpr (by exact_mod_cast glue_panel_size_mul_cost hfit)
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)*R/d) hratio 2
  let W := C*2^c/((d:ℝ)^e*(R:ℝ)^(c+2))
  calc _ = W*((k:ℝ)*R/d)^2 := by
            dsimp only [W]
            rw [div_pow,pow_add,pow_add]
            field_simp
       _ ≤ W*2^2 := mul_le_mul_of_nonneg_left hpow (by dsimp [W]; positivity)
       _ = _ := by dsimp only [W]; ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_kernel_product_energy` -/

section

/-! # Charging both tree costs before exposing the root kernel

An imposed lower bound on the product of the two tree costs spends the
two available cost moments separately. This yields a fourth-power cost
saving for one shared root when both trees have comparable cost. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

theorem calibrated_product_priced_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {s e : ℕ} (hs' : s≤2) {n : Fin 3} (hn : n=0 ∨ n=2)
    (hdegree : (if n=2 then 1 else 2)+e=2*(s+1)) :
    FrobeniusEnergyAtPrice hε hu m b (s+1) n e (2-s) (· * ·) := by
  let C := (1048576:ℝ)*8*4096^(s+1)*300000000^2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [witness_contact_sample_lower hε hu fam,calibrated_backtrack_inputs hε hu hs fam,
    witness_cost_square_room hε hu hs fam 1024 (by norm_num)] with d hsample ⟨hd,hdm,hb,_,_,hM⟩ hsize f A U a P hA hU hcount ha hP
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  let w := (if n=2 then 1 else 2 : ℕ)
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hm0 : 0<(m d:ℝ) := by exact_mod_cast hd.trans_le hdm
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hroom : 512*(S:ℝ)^2/(m d:ℝ)≤1/2 := by
    apply (div_le_iff₀ hm0).mpr
    linarith only [hsize]
  have hprod (z : PairRecord f d (m d)) (hz : P z) :
      ((z.1.val.cost:ℝ)^s*(z.2.1.val.cost:ℝ)^s)*U^(2-s) ≤ (z.1.val.cost:ℝ)^2*(z.2.1.val.cost:ℝ)^2 := by
    rw [←mul_pow,←mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le (hP z hz).2.2 (2-s)) (by positivity)).trans_eq
      (by rw [←pow_add,show s+(2-s)=2 by omega])
  have hx := glueSector_priced_energy_le (s:=s) (j:=0) hA (pow_pos hU (2-s)) hd (hd.trans_le hdm) hg hcal f
    (retained_support_proper _ _ _ _ hb) (fun _ h => retained_support_cost _ _ _ _ _ h)
    hroom a ha P (fun z hz => ⟨(hP z hz).1,(hP z hz).2.1⟩) hcount hprod n hn
  simp only [pow_zero,mul_one] at hx
  apply hx.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg A)
  rw [←div_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hU.le _)
  have hscale : 512/(m d:ℝ) ≤ 4096/(d:ℝ)^2 := by
    apply (div_le_div_iff₀ hm0 (by positivity)).mpr
    linarith only [hsample]
  have hmul : glueMultiplicity d n*(d:ℝ)≤8*(d:ℝ)^w := by
    by_cases hh : n=2
    · simp [glueMultiplicity,w,hh]
    · simp only [glueMultiplicity,w,hh,ite_false]
      nlinarith only [sq_nonneg (d:ℝ)]
  have hcmp := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ)≤1048576))
    (pow_le_pow_left₀ (by positivity) hscale (s+1)) (by positivity) (by positivity)) (pow_le_pow_left₀ hM0 hM 2)
    (by positivity) (by positivity)
  calc _ = (1048576*(glueMultiplicity d n*(d:ℝ)))*(512/(m d:ℝ))^(s+1)*M^2 := by ring
       _ ≤ _ := hcmp.trans_eq (by
         dsimp only [C]
         rw [div_pow]
         have he : (d:ℝ)^w*(d:ℝ)^e=((d:ℝ)^2)^(s+1) := by rw [←pow_add,←pow_mul,hdegree]
         field_simp
         linear_combination he)

theorem calibrated_contracted_one_kernel_product_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    KernelEnergyAtPrice hε hu m b 1 0 0 2 (· * ·) :=
  kernel_energy_of_priced_frobenius (calibrated_product_priced_energy (s:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide))

theorem calibrated_contracted_two_kernel_product_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    KernelEnergyAtPrice hε hu m b 2 0 2 1 (· * ·) :=
  kernel_energy_of_priced_frobenius (calibrated_product_priced_energy (s:=1) hε hu hs fam (by decide) (Or.inl rfl) (by decide))

/-- Both trees have cost at least T. The two unused moments on each tree
give fourth-power decay for the contracted field on any set of rows. -/
theorem calibrated_contracted_balanced_kernel_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (i j : Fin d) (S : Finset (Fin (m d))),
      0< T → i≠j → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ T≤(z.1.val.cost:ℝ) ∧ T≤(z.2.1.val.cost:ℝ)) →
      (∫ v,∑ r∈S,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d (m d)) ≤ C*S.card/((m d:ℝ)*T^4) := by
  obtain ⟨C,hC,h⟩ := calibrated_contracted_one_kernel_product_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with d he f T a P i j S hT hij ha hp
  have hh := he (T*T) a P i j S (mul_pos hT hT) hij ha (fun z hz => ⟨(hp z hz).1,glueOverlap_has_row z (hp z hz).1,
    mul_le_mul (hp z hz).2.1 (hp z hz).2.2 hT.le (by positivity)⟩)
  simpa only [pow_zero,one_mul,show (T*T)^2=T^4 by ring] using hh

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_product_good` -/

section

/-! # Discarding contracted contacts with large tree-cost product

Charging the two costs separately bounds the Frobenius second moment by
C/U² on every mask requiring cost product at least U. At the chosen
power threshold this gives vanishing operator failure on the original field.
-/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open EllipsoidFitting.Roadmap.FirstFluctuation (root_count)

theorem calibrated_product_frobenius_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (U : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      0< U → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → glueOverlap z ∧ U≤(z.1.val.cost:ℝ)*(z.2.1.val.cost:ℝ)) →
      (∫v,frobInner (glueSector f a P 0 v) (glueSector f a P 0 v) ∂gaussianSample d (m d)) ≤ C/U^2 := by
  obtain ⟨C,hC,h⟩ := calibrated_product_priced_energy (s:=0) (e:=0) (n:=0) hε hu hs fam
    (by decide) (Or.inl rfl) (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with d hd f U a P hU ha hP
  have hc (t u : f.support) (q : ℕ) : Nat.card {L : CactusPair t.val u.val d (m d) // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*1*(m d)^(q+1) ≤
      ((m d)^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q := by
    rw [mul_one]
    apply root_count
    exact fun L h => ⟨glue_roots_coincide ⟨t,u,L⟩ (hP _ h.1).1,h.2⟩
  simpa only [Nat.cast_one,pow_zero,one_mul,div_one,Nat.sub_zero] using hd 1 U a P (by decide) hU hc ha
    (fun z hz => ⟨(hP z hz).1,glueOverlap_has_row z (hP z hz).1,(hP z hz).2⟩)

/-- High tree-cost product gives arbitrarily prescribed fixed shares of the
operator radius and a polynomially vanishing failure probability. -/
theorem calibrated_high_product_glue_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → glueOverlap z ∧ (d:ℝ)^((1/2:ℝ)-η/2)≤(z.1.val.cost:ℝ)*(z.2.1.val.cost:ℝ)) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L<‖glueSector f a P 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^(η/2))) := by
  obtain ⟨C,hC,h⟩ := calibrated_product_frobenius_energy hε hu hs fam
  have ht := ((tendsto_rpow_atTop (by positivity : 0<η/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*L^2*B)
  filter_upwards [h,ht,eventually_ge_atTop (1:ℕ)] with d hd hlarge hd1 f a P ha hP
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd1
  let U := (d:ℝ)^((1/2:ℝ)-η/2)
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  let D := (d:ℝ)^(η/2)
  have hU : 0< U := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hD : 0< D := Real.rpow_pos_of_pos hd0 _
  have he := hd U a P hU ha hP
  apply (glueSector_tail_of_energy f a P 0 (div_pos hr hL) he).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : U^2*r^2=D*D := by
    dsimp only [U,r,D]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1
    push_cast
    ring
  change C/U^2/(r/L)^2≤1/(B*D)
  calc
    _ = (C*L^2)/(U^2*r^2) := by field_simp
    _ = (C*L^2)/(D*D) := by rw [hpow]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (mul_pos hD hD) (mul_pos hB hD),one_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hlarge hD.le

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_moments` -/

section

/-! # Homogeneous moments of the exposed contracted root kernel

Deleting the two distinct endpoint columns removes their single incidence
on the common root row. The kernel at total cost R lies in physical chaos
degree 4R−4, including after any deterministic mask of pairs or sample rows. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph GaussianMehler GaussianPolynomialEnergy BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem erased_degree (F : FourierIndex d m) (r : Fin m) (i j : Fin d) (hij : i≠j)
    (hi : ∀s,F s i=if s=r then 1 else 0) (hj : ∀s,F s j=if s=r then 1 else 0) :
    indexDegree (eraseOuter F i j)+2=indexDegree F := by
  have h (s : Fin m) (c : Fin d) : ((eraseOuter F i j s c).val + (if (s,c)=(r,i) then 1 else 0))+
      (if (s,c)=(r,j) then 1 else 0) = (F s c).val := by
    by_cases hs : s=r <;> by_cases hi' : c=i <;> by_cases hj' : c=j <;>
      simp_all [eraseOuter,Prod.mk.injEq]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => h s c))
  have he (k : Fin d) : (∑ s : Fin m,∑ c : Fin d, if (s,c)=(r,k) then 1 else 0)=1 := by
    simp [Prod.mk.injEq,ite_and]
  simpa only [Finset.sum_add_distrib,he,Nat.add_assoc,indexDegree] using hh

theorem contracted_root_degree (z : PairRecord f d m) (hz : glueOverlap z) :
    indexDegree (eraseOuter (glueIndex z 0) z.source z.target)=4*(z.1.val.cost+z.2.1.val.cost)-4 := by
  have hi (s) : glueIndex z 0 s z.source=if s=overlapRow z hz then 1 else 0 :=
    by rw [glueIndex,dite_eq_left hz,glueBranch,single_glue_source_index z hz.1 _ (overlapRow_spec z hz).1 0]
  have hj (s) : glueIndex z 0 s z.target=if s=overlapRow z hz then 1 else 0 :=
    by rw [glueIndex,dite_eq_left hz,glue_target_unit]
  have h := erased_degree _ _ _ _ (glue_source_ne_target z hz.1) hi hj
  have h' := glueIndex_degree z hz 0
  simp only [Fin.val_zero,Nat.add_zero] at h'
  omega

theorem glueRootKernel_homogeneous (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R) (i j : Fin d) :
    ∃ W : Fin m → SamplePoly d m, (∀s,W s∈chaosSubmodule d (4*R-4)) ∧
      ∀v s,MvPolynomial.eval (fun x => v x.1 x.2) (W s)=glueRootKernel f a P 0 v i j s := by
  let Z (z : PairRecord f d m) := eraseOuter (glueIndex z 0) z.source z.target
  let deg := fun z (x : Fin m × Fin d) => (Z z x.1 x.2).val
  let W (s : Fin m) := ∑ z : PairRecord f d m, if hz : glueOverlap z then
    if (P z ∧ z.source=i ∧ z.target=j) ∧ overlapRow z hz=s then
      (glueFactor d 0*a z.1 z.2.1) • hermiteTensorPolynomial d (deg z) else 0 else 0
  refine ⟨W,fun s => Submodule.sum_mem _ (fun z _ => ?_),?_⟩
  · split_ifs with hz hh
    · apply Submodule.smul_mem
      have he : ∑ x,deg z x=4*R-4 := (Fintype.sum_prod_type _).trans
        ((contracted_root_degree z hz).trans (congrArg (fun n : ℕ => 4*n-4) (hP _ hh.1.1)))
      rw [←he]
      exact hermiteTensor_mem_chaosSubmodule _ _
    all_goals exact Submodule.zero_mem _
  · intro v s
    simp only [W,map_sum,glueRootKernel]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz hh
    · simp only [MvPolynomial.smul_eval,hermiteTensorPolynomial_eval,Fintype.prod_prod_type,deg,Z,glueIndex,
        dite_eq_left hz,hh.1.2.1,hh.1.2.2,coordinateHermite]
    all_goals exact map_zero _

private theorem kernelPolynomial (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R) (i j : Fin d)
    (S : Finset (Fin m)) (hd : 0< d) (q : ℕ) :
    ∃ G : SamplePoly d m,
      (∀v,MvPolynomial.eval (fun x => v x.1 x.2) G=∑ s∈S,(glueRootKernel f a P 0 v i j s)^2) ∧
      expectation d m (G^q)≤((8*(q:ℝ))^(4*R-4)*expectation d m G)^q := by
  obtain ⟨W,hW,he⟩ := glueRootKernel_homogeneous f a P R hP i j
  let A (s : S) := W s.val
  refine ⟨hilbertEnergyPolynomial A,fun v => ?_,homogeneous_sample_moment hd _ _ A (fun s => hW s.val)⟩
  simp only [hilbertEnergyPolynomial,map_sum,map_mul,A,he,pow_two]
  exact Finset.sum_coe_sort S (fun s => glueRootKernel f a P 0 v i j s*glueRootKernel f a P 0 v i j s)

/-- Moment of the squared kernel norm on any subset of rows. -/
theorem glueRootKernel_energy_moment (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R)
    (i j : Fin d) (S : Finset (Fin m)) (q : ℕ) :
    (∫ v,(∑ s∈S,(glueRootKernel f a P 0 v i j s)^2)^q ∂gaussianSample d m) ≤
      ((8*(q:ℝ))^(4*R-4)*(∫ v,∑ s∈S,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m))^q := by
  obtain ⟨G,he,hq⟩ := kernelPolynomial f a P R hP i j S hd q
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,he] using hq

/-- A single sum-of-squares tail includes the full conditional variance and
each individual squared root coefficient by choosing its row set. -/
theorem glueRootKernel_energy_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R)
    (i j : Fin d) (S : Finset (Fin m)) (q : ℕ) {E t : ℝ} (ht : 0< t)
    (hE : (∫ v,∑ s∈S,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m)≤ E) :
    gaussianSample d m {v | t<∑ s∈S,(glueRootKernel f a P 0 v i j s)^2} ≤
      ENNReal.ofReal ((((8*(q:ℝ))^(4*R-4)*E)/t)^q) := by
  obtain ⟨G,he,hq⟩ := kernelPolynomial f a P R hP i j S hd q
  have hpos : 0≤ expectation d m G := expectation_nonneg G (fun v => (he v).symm ▸ Finset.sum_nonneg (fun s _ => sq_nonneg _))
  have hmu : expectation d m G≤ E := by simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,he] using hE
  have hb := pow_pos ht q
  have hmark := ((integrable_eval (G^q)).div_const (t^q)).measure_le_integral
    (Eventually.of_forall (fun v => div_nonneg (by
      rw [map_pow,he]
      exact pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) hb.le))
    (s:={v | t<∑ s∈S,(glueRootKernel f a P 0 v i j s)^2}) (fun v hv => by
      apply (le_div_iff₀ hb).mpr
      rw [map_pow,he,one_mul]
      exact pow_le_pow_left₀ ht.le hv.le q)
  apply hmark.trans
  rw [integral_div,div_pow]
  apply ENNReal.ofReal_le_ofReal
  change expectation d m (G^q)/t^q ≤ _
  exact div_le_div_of_nonneg_right (hq.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hpos)
    (mul_le_mul_of_nonneg_left hmu (by positivity)) _)) hb.le

/-- Paying the fixed chaos multiplier out of exponent slack gives a
dimension-power tail. This applies to every row subset, including a singleton. -/
theorem glueRootKernel_paid_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R)
    (i j : Fin d) (S : Finset (Fin m)) (q : ℕ) (hq : 0< q) {δ κ E t : ℝ} (ht : 0< t)
    (hE : (∫ v,∑ s∈S,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m)≤ E)
    (hcost : (8*(q:ℝ))^(4*R)≤(d:ℝ)^δ) (hsize : E*(d:ℝ)^(δ+κ)≤ t) :
    gaussianSample d m {v | t<∑ s∈S,(glueRootKernel f a P 0 v i j s)^2} ≤ ENNReal.ofReal ((d:ℝ)^(-κ*q)) := by
  apply (glueRootKernel_energy_tail hd f a P R hP i j S q ht hE).trans
  apply ENNReal.ofReal_le_ofReal
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hE0 : 0≤ E := (integral_nonneg fun v => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE
  have hq1 : (1:ℝ)≤ q := by exact_mod_cast hq
  have hc : (8*(q:ℝ))^(4*R-4)≤(d:ℝ)^δ := (pow_le_pow_right₀ (by linarith only [hq1]) (Nat.sub_le _ 4)).trans hcost
  rw [Real.rpow_mul_natCast hd0.le]
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) hE0) ht.le)
  rw [Real.rpow_neg hd0.le,←one_div]
  apply (div_le_div_iff₀ ht (Real.rpow_pos_of_pos hd0 κ)).mpr
  rw [one_mul]
  calc _ ≤ ((d:ℝ)^δ*E)*(d:ℝ)^κ := by gcongr
       _ = E*(d:ℝ)^(δ+κ) := by rw [Real.rpow_add hd0]; ring
       _ ≤ _ := hsize

/-- An individual-row energy bound controls the largest coefficient on all
sample rows without assuming independence between their kernels. -/
theorem glueRootKernel_max_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.1.val.cost+z.2.1.val.cost=R)
    (i j : Fin d) (q : ℕ) {E L : ℝ} (hL : 0< L)
    (hE : ∀s,(∫ v,(glueRootKernel f a P 0 v i j s)^2 ∂gaussianSample d m)≤ E) :
    gaussianSample d m {v | ∃s, L < |glueRootKernel f a P 0 v i j s|} ≤
      (m:ℝ≥0∞)*ENNReal.ofReal ((((8*(q:ℝ))^(4*R-4)*E)/L^2)^q) := by
  let A (s : Fin m) := {v | L^2<(glueRootKernel f a P 0 v i j s)^2}
  have hs (s : Fin m) := glueRootKernel_energy_tail hd f a P R hP i j {s} q (sq_pos_of_pos hL)
    (show (∫ v,∑ k∈({s} : Finset (Fin m)),(glueRootKernel f a P 0 v i j k)^2 ∂gaussianSample d m)≤ E by simpa using hE s)
  apply (measure_mono (t:=⋃s,A s) ?_).trans ((measure_iUnion_fintype_le _ A).trans ?_)
  · rintro v ⟨s,hv⟩
    apply Set.mem_iUnion.mpr ⟨s,?_⟩
    change L^2<(glueRootKernel f a P 0 v i j s)^2
    simpa only [sq_abs] using (pow_lt_pow_left₀ hv hL.le (by decide : 2≠0))
  · exact (Finset.sum_le_sum (fun s _ => (by simpa [A] using hs s : gaussianSample d m (A s)≤_))).trans_eq (by simp [nsmul_eq_mul])

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_moments_calibrated` -/

section

/-! # Calibrated logarithmic-cost tails for the contracted kernel

For each deterministic row subset, the squared kernel norm is typically
bounded by its row fraction times a dimension slack. The bound controls
both conditional Bernstein parameters at every fixed cost up to a
logarithmic cutoff, with polynomially small failure. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_root_kernel_subset_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (S : Finset (Fin (m d))) (R q : ℕ) (δ κ : ℝ), i≠j → 0< q →
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R) →
        (8*(q:ℝ))^(4*R)≤(d:ℝ)^δ →
        gaussianSample d (m d) {v | C*S.card/(m d:ℝ)*(d:ℝ)^(δ+κ)<∑s∈S,(glueRootKernel f a P 0 v i j s)^2} ≤
          ENNReal.ofReal ((d:ℝ)^(-κ*q)) := by
  obtain ⟨K,hK,HK⟩ := calibrated_contracted_kernel_energy hε hu hs fam
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℕ)] with d he hd f a P i j S R q δ κ hij hq ha hP hc
  by_cases hS : S.Nonempty
  · have hm : 0 < m d := by obtain ⟨s,_⟩ := hS; exact Nat.zero_lt_of_lt s.isLt
    have hm' : (0:ℝ) < m d := by exact_mod_cast hm
    have hS' : (0:ℝ)< S.card := by exact_mod_cast Finset.card_pos.mpr hS
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    apply glueRootKernel_paid_tail (by omega) f a P R (fun z hz => (hP z hz).2) i j S q hq
      (E:=(K+1)*S.card/(m d:ℝ)) (δ:=δ) (κ:=κ) (by positivity) _ hc le_rfl
    exact (he a P i j S hij ha (fun z hz => (hP z hz).1)).trans (by gcongr; linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- The exponents paying for the tree cost and the failure probability
enter additively into both conditional Bernstein budgets. -/
theorem calibrated_root_kernel_uniform_tail_split {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (R q : ℕ) (δ κ : ℝ), i≠j → 0< q →
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R) →
        (8*(q:ℝ))^(4*R)≤(d:ℝ)^δ →
        gaussianSample d (m d) {v | C*(d:ℝ)^(δ+κ)<∑s,(glueRootKernel f a P 0 v i j s)^2 ∨
          ∃s, C/(m d:ℝ)*(d:ℝ)^(δ+κ)<(glueRootKernel f a P 0 v i j s)^2} ≤
          ((m d:ℝ≥0∞)+1)*ENNReal.ofReal ((d:ℝ)^(-κ*q)) := by
  obtain ⟨C,hC,HK⟩ := calibrated_root_kernel_subset_tail hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [HK] with d hh f a P i j R q δ κ hij hq ha hP hc
  let K := fun v => glueRootKernel f a P 0 v i j
  let p := ENNReal.ofReal ((d:ℝ)^(-κ*q))
  let A := {v | C*(d:ℝ)^(δ+κ)<∑s,(K v s)^2}
  let B (s : Fin (m d)) := {v | C/(m d:ℝ)*(d:ℝ)^(δ+κ)<(K v s)^2}
  have htot : gaussianSample d (m d) A≤ p := by
    have H := hh a P i j Finset.univ R q δ κ hij hq ha hP hc
    by_cases hm : (m d:ℝ)=0
    · apply (measure_mono (t:={v | (0:ℝ)<∑s,(K v s)^2}) ?_).trans
        (by simpa only [hm,div_zero,zero_mul,K,p] using H)
      intro v hv
      exact lt_of_le_of_lt (by positivity : 0≤ C*(d:ℝ)^(δ+κ)) hv
    · simpa only [K,p,A,Finset.card_univ,Fintype.card_fin,mul_div_cancel_right₀ _ hm ] using H
  have hrow (s : Fin (m d)) : gaussianSample d (m d) (B s)≤ p := by
    simpa only [K,p,B,Finset.card_singleton,Nat.cast_one,mul_one,Finset.sum_singleton ]
      using hh a P i j {s} R q δ κ hij hq ha hP hc
  apply (measure_mono (t:=A ∪ ⋃s,B s) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro v hv
    exact hv.elim Or.inl (fun ⟨s,hs⟩ => Or.inr (Set.mem_iUnion.mpr ⟨s,hs⟩))
  · apply (add_le_add htot ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun s _ => hrow s)))).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,one_mul]
    exact add_comm _ _

/-- With slack η in the logarithmic-cost condition, the full conditional
energy is at most C d^(2η) and every squared weight is at most C d^(2η)/m,
apart from failure probability (m+1) d^(-η q). -/
theorem calibrated_root_kernel_uniform_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (R q : ℕ) (η : ℝ), i≠j → 0< q →
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R) →
        (8*(q:ℝ))^(4*R)≤(d:ℝ)^η →
        gaussianSample d (m d) {v | C*(d:ℝ)^(2*η)<∑s,(glueRootKernel f a P 0 v i j s)^2 ∨
          ∃s, C/(m d:ℝ)*(d:ℝ)^(2*η)<(glueRootKernel f a P 0 v i j s)^2} ≤
          ((m d:ℝ≥0∞)+1)*ENNReal.ofReal ((d:ℝ)^(-η*q)) := by
  obtain ⟨C,hC,HK⟩ := calibrated_root_kernel_uniform_tail_split hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [HK] with d h f a P i j R q η hij hq ha hP hc
  simpa only [two_mul] using h a P i j R q η η hij hq ha hP hc

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_cost_tail` -/

section

/-! # An unconditional operator bound on every clean block at growing cost

The two conditional row-weight budgets follow from the exact second-moment
isometry and homogeneous Gaussian moments. The finite grid and the maximum
over sample rows can both be paid out of an arbitrarily small exponent loss.
-/

open MeasureTheory Filter Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private theorem clean_net_eventually {δ B : ℝ} (hδ : 0<δ) (hB : 0≤ B) :
    ∀ᶠ d : ℕ in atTop, ∀p : ℕ,p≤ d →
      (((16*p+1)^p:ℕ):ℝ)*(2*Real.exp (-(d:ℝ)^(1+δ)))≤(d:ℝ)^(-B) := by
  have hc : 0<3+B := by linarith only [hB]
  have hlog := (isLittleO_log_rpow_atTop (by positivity : 0<δ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (show 0<1/(3+B) by positivity),eventually_ge_atTop (17:ℕ)] with d hlog hd p hp
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd2 : (2:ℝ)≤ d := by exact_mod_cast (show 2≤ d by omega)
  have hd0 : 0<(d:ℝ) := zero_lt_one.trans_le hd1
  have hlog0 := Real.log_nonneg hd1
  have hscale : (3+B)*Real.log (d:ℝ)≤(d:ℝ)^(δ) := by
    simp only [Function.comp_apply,Real.norm_of_nonneg hlog0,Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] at hlog
    exact (le_of_le_of_eq (mul_le_mul_of_nonneg_left hlog hc.le) (by field_simp))
  have hcoeff : 2*(d:ℝ)+1+B≤(d:ℝ)*(3+B) := by nlinarith only [hd1,mul_nonneg (sub_nonneg.mpr hd1) hB]
  have hT : (2*(d:ℝ)+1+B)*Real.log (d:ℝ) ≤ (d:ℝ)^(1+δ) := by
    rw [Real.rpow_add hd0,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hcoeff hlog0).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hscale hd0.le))
  have hbase : 16*p+1≤ d^2 := by nlinarith only [hp,hd,Nat.mul_le_mul_right d hd]
  have hn : (16*p+1)^p≤(d^2)^d := (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by positivity) hp)
  calc
    _ ≤ (((d^2)^d:ℕ):ℝ)*((d:ℝ)*Real.exp (-(d:ℝ)^(1+δ))) := by gcongr
    _ = Real.exp (2*d*Real.log d+Real.log d-(d:ℝ)^(1+δ)) := by
      push_cast
      rw [Real.exp_sub,Real.exp_add,Real.exp_log hd0,Real.exp_neg]
      rw [show 2*(d:ℝ)*Real.log d=Real.log d*((2*d:ℕ):ℝ) by push_cast;ring,
        ←Real.rpow_def_of_pos hd0,Real.rpow_natCast,pow_mul]
      ring
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hd0 (-B)]
      apply Real.exp_le_exp.mpr
      linarith only [hT]


/-- For any positive exponent loss and prescribed polynomial failure rate,
a single moment order works for every clean block and every total cost
whose homogeneous moment factor fits the indicated dimension power. -/
theorem calibrated_glue_cost_clean_block_tail_of_order {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (η A : ℝ) (hη : 0<η) (hA : 0< A) (q : ℕ) (hq : (A+4)/(η/8)<(q:ℝ)) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ), (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      ∀ (R : ℕ), (8*(q:ℝ))^(4*R)≤(d:ℝ)^η →
      ∀ (Q : PairRecord f d (m d) → Prop), columnInvariant Q → (∀z,Q z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R) →
      ∀I : Finset (Fin d),2≤ I.card →
        gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η) <
          ‖(glueSector f a (fun z => Q z ∧ cleanGlueBlock I 0 z) 0 v).submatrix
            (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)‖} ≤ ENNReal.ofReal ((d:ℝ)^(-A)) := by
  let δ := η/8
  have hδ : 0<δ := by dsimp [δ];positivity
  have hqpos : 0< q := by exact_mod_cast (lt_trans (by positivity : 0<(A+4)/δ) hq)
  have hpay : A+4<δ*(q:ℝ) := (div_lt_iff₀' hδ).mp hq
  obtain ⟨C,hC,hK⟩ := calibrated_root_kernel_uniform_tail_split hε hu hs fam
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlarge := ((tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 72 C)
  filter_upwards [hK,feedback_dimensions hadm,hlarge,clean_net_eventually hδ (mul_nonneg hδ.le (Nat.cast_nonneg q)),
      eventually_ge_atTop (8:ℕ)] with d hK hdim hlarge hnet hd f a ha R hcost Q hinv hQ I hI
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0< d by omega)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hm : 0<(m d:ℝ) := by exact_mod_cast hdim.2.2
  have hdm : (d:ℝ)≤ (m d:ℝ) := by
    have h8 : (8:ℝ)≤ d := by exact_mod_cast hd
    nlinarith only [hdim.1,mul_le_mul_of_nonneg_right h8 hd0.le]
  let P := fun z : PairRecord f d (m d) => Q z ∧ cleanGlueBlock I 0 z
  let e : Fin I.card ↪ Fin d := (I.orderEmbOfFin rfl).toEmbedding
  let i : Fin d := e ⟨0,by omega⟩
  let j : Fin d := e ⟨1,by omega⟩
  have he (k) : e k∈I := I.orderEmbOfFin_mem rfl k
  have hij : i≠j := e.injective.ne (by simp [Fin.ext_iff])
  let K := fun v => glueRootKernel f a P 0 v i j
  let M := fun v => (glueSector f a P 0 v).submatrix e e
  let L := (d:ℝ)^(-(1/2:ℝ)+6*δ)
  let T := (d:ℝ)^(1+δ)
  let u := (d:ℝ)^(-(δ*(q:ℝ)))
  have hL : 0< L := Real.rpow_pos_of_pos hd0 _
  have hT : 0< T := Real.rpow_pos_of_pos hd0 _
  have hu0 : 0≤ u := Real.rpow_nonneg hd0.le _
  have hL2 : L^2=(d:ℝ)^(-1+12*δ) := by
    dsimp only [L]
    rw [←Real.rpow_mul_natCast hd0.le]
    congr 1
    push_cast
    ring
  have hLT : L^2*T=(d:ℝ)^(13*δ) := by
    rw [hL2,show T=(d:ℝ)^(1+δ) from rfl,←Real.rpow_add hd0]
    congr 1
    ring
  have hC' : C≤(d:ℝ)^δ := (le_max_right 72 C).trans hlarge
  have h72 : 72≤(d:ℝ)^δ := (le_max_left _ C).trans hlarge
  have hradius : 72*L*T/d≤(d:ℝ)^(-(1/2:ℝ)+η) := by
    rw [div_le_iff₀ hd0]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h72 hL.le) hT.le).trans
    dsimp only [L,T]
    rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
    conv_rhs => rhs;rw [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    dsimp only [δ]
    linarith
  have hsize : C*(d:ℝ)^(η+δ)≤ L^2*T := by
    rw [hLT]
    exact ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hd0.le _)).trans_eq (Real.rpow_add hd0 _ _).symm).trans
      (Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp only [δ];linarith))
  have hsingle : C/(m d:ℝ)*(d:ℝ)^(η+δ)≤ L^2 := by
    rw [hL2,div_mul_eq_mul_div,div_le_iff₀ hm]
    apply (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hd0.le _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hdm (Real.rpow_nonneg hd0.le _))
    rw [←Real.rpow_add hd0]
    conv_rhs => rhs; rw [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    dsimp only [δ]
    linarith
  let F := {v | C*(d:ℝ)^(η+δ)<∑s,(K v s)^2 ∨ ∃s,C/(m d:ℝ)*(d:ℝ)^(η+δ)<(K v s)^2}
  have hF : gaussianSample d (m d) F≤((m d:ENNReal)+1)*ENNReal.ofReal u := by
    simpa only [u,neg_mul] using hK a P i j R q η δ hij hqpos ha
      (fun z hz => hQ z hz.1) hcost
  let B := {v | (∀s,|K v s|≤ L) ∧ (∑s,(K v s)^2)≤ L^2*T ∧ 72*L*T/(d:ℝ)<‖M v‖}
  have hB : gaussianSample d (m d) B≤ ENNReal.ofReal u :=
    (clean_glue_block_bernstein (by omega) (by omega) f a Q (fun z h => (hQ z h).1)
      hinv 0 I e he (he _) (he _) hij L T hL hT.le).trans
      (ENNReal.ofReal_le_ofReal (hnet _ (I.card_le_univ.trans_eq (Fintype.card_fin d))))
  have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+η)<‖M v‖} ⊆ B ∪ F := by
    intro v hv
    by_cases h1 : ∀s,|K v s|≤ L
    · by_cases h2 : (∑s,(K v s)^2)≤ L^2*T
      · exact Or.inl ⟨h1,h2,hradius.trans_lt hv⟩
      · exact Or.inr (Or.inl (hsize.trans_lt (lt_of_not_ge h2)))
    · push Not at h1
      obtain ⟨s,hh⟩ := h1
      exact Or.inr (Or.inr ⟨s,hsingle.trans_lt (by simpa only [sq_abs] using pow_lt_pow_left₀ hh hL.le (by decide : 2≠0))⟩)
  apply ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hB hF))).trans
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_one,←ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add hu0 (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hut : u≤(d:ℝ)^(-A-4) := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hpay])
  have hm2 : (m d:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hdim.2.1
  have h8 : (8:ℝ)≤ d := by exact_mod_cast hd
  have h3 : (m d:ℝ)+2≤(d:ℝ)^4 := by nlinarith [sq_nonneg ((d:ℝ)^2-1),mul_le_mul_of_nonneg_right h8 hd0.le]
  calc
    u+((m d:ℝ)+1)*u = ((m d:ℝ)+2)*u := by ring
    _ ≤ (d:ℝ)^4*(d:ℝ)^(-A-4) := mul_le_mul h3 hut hu0 (by positivity)
    _ = _ := by rw [←Real.rpow_natCast (d:ℝ) 4,←Real.rpow_add hd0];congr 1;push_cast;ring

/-- Terminal signed amplitudes in the one-shared-row sector, uniformly
over every clean block and growing cost inside the moment budget. -/
theorem calibrated_single_root_clean_block_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (η A : ℝ) (hη : 0<η) (hA : 0< A) :
    ∃q : ℕ,0< q ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀R : ℕ,(8*(q:ℝ))^(4*R)≤(d:ℝ)^η → ∀I : Finset (Fin d),2≤ I.card →
        gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η) <
          ‖(glueSector f (terminalAmplitude (d:=d) ε f) (fun z => singleRootCost R z ∧ cleanGlueBlock I 0 z) 0 v).submatrix
            (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)‖} ≤ ENNReal.ofReal ((d:ℝ)^(-A)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((A+4)/(η/8))
  refine ⟨q,by exact_mod_cast (lt_trans (by positivity : 0<(A+4)/(η/8)) hq),?_⟩
  filter_upwards [calibrated_glue_cost_clean_block_tail_of_order hε hu hs fam η A hη hA q hq]
    with d hd f R hcost I hI
  exact hd _ (terminalAmplitude_sq ε f) R hcost (singleRootCost R) (singleRootCost_invariant R)
    (fun _ hz => ⟨hz.1.2.1,hz.2⟩) I hI

end EllipsoidFitting.Roadmap.FirstFluctuation

end
