import roadmap.critical_nonback_geometry

/-!
# Critical nonback

This module collects the following parts, each in its own section:

- `critical_nonback_geometry_prices`: The row and circle prices on the actual witness
- `critical_nonback_cost_prices`: Calibrated prices for two row repeats or five circle repeats
- `critical_nonback_moment_contact_tail`: Summing the sectors with at least 48 extra column coincidences
- `critical_nonback_moment_joint_tail`: Summing prescribed row and column contact counts
- `critical_nonback_moment_finite_bins`: Summing the finitely many paid row/column contact counts
- `critical_nonback_moment_orbits`: Weighted multiplicity of two fixed labeled Hermite arrays
-/

/-! ## `critical_nonback_geometry_prices` -/

section

/-! # The row and circle prices on the actual witness

A sample-row coincidence costs `O(d^(-5/3))` and a circle coincidence
costs `O(d^(-2/3))` after the quadratic tree-size factors. Thus at each
bounded pair of repeat counts with `5h+2k ≥ 12`, the matrix-size factor
and the inverse-cube Frobenius budget are paid. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness

/-- Both schedules retain quadratically many sample rows. -/
theorem witness_contact_sample_lower {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ (m d:ℝ) := by
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  exact (feedback_dimensions hadm).mono (fun _ h => h.1)

/-- Constants are independent of the repeat counts and of dimension.
Both calibration schedules have sample size bounded below by d²/8. -/
theorem witness_pair_prices {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 1≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      625*(2*(S:ℝ))^2/(m d:ℝ) ≤ C*(d:ℝ)^(-(5/3:ℝ)) ∧
      (4*(S:ℝ)+1)^2/d ≤ C*(d:ℝ)^(-(2/3:ℝ)) := by
  let A := witnessCutoff+1
  let R := 625*(4*A)^2
  let H := (8*A+1)^2
  let C := 1+8*R+H
  have hA : 0≤ A := by dsimp [A]; linarith only [witnessCutoff_pos]
  have hR : 0≤ R := by dsimp [R]; positivity
  have hH : 0≤ H := sq_nonneg _
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  filter_upwards [witness_contact_sample_lower hε hu fam,eventually_ge_atTop (1:ℕ)] with d hdim hd S
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let x := (d:ℝ)^(1/6:ℝ)
  have hx : 1≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hsize : (S:ℝ)≤ A*(2*x) := (witness_size_le hε hu d).trans (mul_le_mul_of_nonneg_left
    ((degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (show exponent ε≤1/6 by unfold exponent; linarith)) (by norm_num))) hA)
  have hx2 : x^2=(d:ℝ)^(1/3:ℝ) := by dsimp [x]; rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hrow : 625*(2*(S:ℝ))^2 ≤ R*x^2 := by
    have h := pow_le_pow_left₀ (by positivity) (show (2:ℝ)*S ≤ 4*A*x by linarith only [hsize]) 2
    dsimp [R]
    nlinarith only [h]
  have hcol : (4*(S:ℝ)+1)^2 ≤ H*x^2 := by
    have h := pow_le_pow_left₀ (by positivity) (show 4*(S:ℝ)+1 ≤ (8*A+1)*x by nlinarith only [hx,hsize]) 2
    simpa only [H,mul_pow] using h
  have hrpow : (d:ℝ)^(-(5/3:ℝ))*(d:ℝ)^2 = x^2 := by
    rw [hx2,←Real.rpow_natCast (d:ℝ),←Real.rpow_add hd0]
    norm_num
  have hcpow : (d:ℝ)^(-(2/3:ℝ))*(d:ℝ) = x^2 := by
    rw [hx2,←Real.rpow_add_one hd0.ne']
    norm_num
  constructor
  · apply (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ)<(d:ℝ)^2/8) hdim).trans
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^2/8)).mpr
    have hle := mul_le_mul_of_nonneg_right (show 8*R≤ C by dsimp [C]; linarith only [hH]) (sq_nonneg x)
    nlinarith only [hrow,hle,congrArg (C * ·) hrpow]
  · apply (div_le_iff₀ hd0).mpr
    have hle := mul_le_mul_of_nonneg_right (show H≤ C by dsimp [C]; linarith only [hR]) (sq_nonneg x)
    nlinarith only [hcol,hle,congrArg (C * ·) hcpow]

/-- On a bounded pair of repeat counts the exact contact-fiber bound
meets `C'/d³` whenever `5h+2k ≥ 12`. -/
theorem finite_paid_price {d h k : ℕ} {C r c : ℝ} (hd : 1≤ d) (hC : 1≤ C)
    (hr0 : 0≤ r) (hc0 : 0≤ c) (hr : r≤ C*(d:ℝ)^(-(5/3:ℝ))) (hc : c≤ C*(d:ℝ)^(-(2/3:ℝ)))
    (hsmall : h+k<64) (hpaid : 12≤5*h+2*k) :
    ((32:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*r^h*c^k) ≤
      (32*(2:ℝ)^516*(Real.exp 1)^2*C^64)/(d:ℝ)^3 := by
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hC0 := zero_le_one.trans hC
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 8*h+4*(k+3)≤516 by omega)
  have hcost := pow_le_pow_right₀ hC (show h+k≤64 by omega)
  have hpower : (d:ℝ)*((d:ℝ)^(-(5/3:ℝ)))^h*((d:ℝ)^(-(2/3:ℝ)))^k ≤ 1/(d:ℝ)^3 := by
    calc _ = (d:ℝ)^((1:ℝ)+(-(5/3:ℝ))*(h:ℝ)+(-(2/3:ℝ))*(k:ℝ)) := by
           rw [Real.rpow_add hd0,Real.rpow_add hd0,Real.rpow_one,Real.rpow_mul_natCast hd0.le,Real.rpow_mul_natCast hd0.le]
         _ ≤ (d:ℝ)^(-(3:ℝ)) := Real.rpow_le_rpow_of_exponent_le hd1 (by
           have H : (12:ℝ) ≤ 5*h+2*k := by exact_mod_cast hpaid
           linarith only [H])
         _ = _ := by rw [Real.rpow_neg hd0.le,Real.rpow_ofNat,one_div]
  have hrc := mul_le_mul (pow_le_pow_left₀ hr0 hr h) (pow_le_pow_left₀ hc0 hc k)
    (pow_nonneg hc0 _) (by positivity)
  have himpl := mul_le_mul h2 hrc (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hc0 _)) (by positivity)
  apply (show ((32:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*r^h*c^k) =
      (32*(d:ℝ)*(Real.exp 1)^2)*(2^(8*h+4*(k+3))*(r^h*c^k)) by ring).le.trans
  apply (mul_le_mul_of_nonneg_left himpl (by positivity : 0≤32*(d:ℝ)*(Real.exp 1)^2)).trans
  simp only [mul_pow]
  generalize (2:ℝ)^516 = D at *
  have hD : 0≤ D := by linarith only [h2, (show (0:ℝ)≤2^(8*h+4*(k+3)) by positivity)]
  calc _ = (32*D*(Real.exp 1)^2)*(C^(h+k)*
            ((d:ℝ)*((d:ℝ)^(-(5/3:ℝ)))^h*((d:ℝ)^(-(2/3:ℝ)))^k)) := by rw [pow_add]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left
           (mul_le_mul hcost hpower (by positivity) (pow_nonneg hC0 _)) (by positivity)).trans_eq (by ring)

/-- The one-row, three-column bin reaches an inverse-cube energy
budget after the calibrated tree cost moment pays for the row. -/
theorem finite_one_three_price {d m : ℕ} {C M c : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hsamp : (d:ℝ)^2/8 ≤ (m:ℝ)) (hC : 0≤ C) (hM : M≤300000000) (hc0 : 0≤ c)
    (hc : c≤ C*(d:ℝ)^(-(2/3:ℝ))) :
    ((32:ℝ)*2^(8+4*(3+3)))*((d:ℝ)*(Real.exp 1)^2*(2500/m)*M*c^3) ≤
      (32*(2:ℝ)^32*(Real.exp 1)^2*20000*300000000*C^3)/(d:ℝ)^3 := by
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hm0 : (0:ℝ) < (m:ℝ) := Nat.cast_pos.mpr hm
  have hrow : (2500:ℝ)/m ≤ 20000/(d:ℝ)^2 := by
    apply (div_le_div_iff₀ hm0 (by positivity)).mpr
    linarith only [hsamp]
  have hp : ((d:ℝ)^(-(2/3:ℝ)))^3 = 1/(d:ℝ)^2 := by
    rw [←Real.rpow_mul_natCast hd0.le]
    norm_num [Real.rpow_neg hd0.le]
  have hcol := pow_le_pow_left₀ hc0 hc 3
  rw [mul_pow,hp] at hcol
  have he := mul_le_mul_of_nonneg_right hM (by positivity : 0≤ c^3)
  have hmc := he.trans (mul_le_mul_of_nonneg_left hcol (by norm_num : (0:ℝ)≤300000000))
  have hrc := (mul_le_mul_of_nonneg_left hmc (by positivity : 0≤(2500:ℝ)/m)).trans
    (mul_le_mul_of_nonneg_right hrow (by positivity))
  apply (show ((32:ℝ)*2^(8+4*(3+3)))*((d:ℝ)*(Real.exp 1)^2*(2500/m)*M*c^3) =
      (32*(2:ℝ)^32*(d:ℝ)*(Real.exp 1)^2)*((2500/m)*(M*c^3)) by ring).le.trans
  apply (mul_le_mul_of_nonneg_left hrc (by positivity)).trans_eq
  field_simp

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_cost_prices` -/

section

/-! # Calibrated prices for two row repeats or five circle repeats

The second cost moment of both trees pays for the first two cross-tree
identifications. The remaining three column prices use the witness cutoff. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation

theorem finite_two_row_price {d m : ℕ} {M : ℝ} (hd : 0< d) (hm : 0 < m)
    (hm2 : (d:ℝ)^2/8 ≤ m) (hM0 : 0≤ M) (hM : M≤300000000) :
    (32:ℝ)*2^28*((d:ℝ)*(625/m)^2*M^2) ≤
      (32*(2:ℝ)^28*5000^2*300000000^2)/(d:ℝ)^3 := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hrow : (625:ℝ)/m≤5000/(d:ℝ)^2 := by
    apply (div_le_div_iff₀ hm0 (by positivity)).mpr
    linarith only [hm2]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hrow 2) hd0.le) (pow_le_pow_left₀ hM0 hM 2)
      (sq_nonneg _) (by positivity)) (by positivity : (0:ℝ)≤32*2^28)).trans_eq
  field_simp

theorem finite_five_column_price {d S : ℕ} {C M : ℝ} (hd : 0< d) (hC : 0≤ C)
    (hcol : (4*(S:ℝ)+1)^2/d≤ C*(d:ℝ)^(-(2/3:ℝ))) (hM0 : 0≤ M) (hM : M≤300000000) :
    (32:ℝ)*2^32*((d:ℝ)*(9/d)^5*(S:ℝ)^6*M^2) ≤
      (32*(2:ℝ)^32*9^5*300000000^2*C^3)/(d:ℝ)^3 := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hS : (S:ℝ)^2/d≤ C*(d:ℝ)^(-(2/3:ℝ)) := by
    apply le_trans _ hcol
    apply div_le_div_of_nonneg_right _ hd0.le
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith only [Nat.cast_nonneg (α:=ℝ) S]
  have hpow : ((d:ℝ)^(-(2/3:ℝ)))^3=1/(d:ℝ)^2 := by
    rw [←Real.rpow_mul_natCast hd0.le,show -(2/3:ℝ)*(3:ℕ)= -2 by norm_num,
      Real.rpow_neg hd0.le,Real.rpow_ofNat,one_div]
  have hc := pow_le_pow_left₀ (by positivity : 0≤(S:ℝ)^2/d) hS 3
  rw [mul_pow,hpow] at hc
  have h := mul_le_mul hc (pow_le_pow_left₀ hM0 hM 2) (sq_nonneg M) (by positivity)
  apply (show (32:ℝ)*2^32*((d:ℝ)*(9/d)^5*(S:ℝ)^6*M^2) =
      (32*2^32*9^5/d)*(((S:ℝ)^2/d)^3*M^2) by field_simp).le.trans
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤32*2^32*9^5/d)).trans_eq
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_moment_contact_tail` -/

section

/-! # Summing the sectors with at least 48 extra column coincidences

The contact decoder has four binary choices in the exponent per shared
column. At large dimension the column-repeat energy absorbs those choices.
There are fewer than d possible repeat counts on the actual labels. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols)

/-- Every shared physical column belongs to Fin d; the mandatory glue
uses one shared column before extra repetitions are counted. -/
theorem circleRepeats_lt_dim {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) :
    circleRepeats z.2.2 < d := by
  have h := Finset.card_le_univ (sharedCols z)
  rw [shared_card,Fintype.card_fin] at h
  omega

private theorem energy_at_fixed_contact :
    ∀ᶠ d : ℕ in atTop, ∀ (K : ℝ) (k : ℕ), 0≤ K → K ≤ (d:ℝ)^(1/2:ℝ) → 48≤ k →
      ((d:ℝ)*2^(4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^k) ≤ 1/(d:ℝ)^19 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C := (2:ℝ)^12*(Real.exp 1)^2
  filter_upwards [ht.eventually_ge_atTop 16,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with d h16 hC hd K k h0 hK hk
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h16' : (16:ℝ)≤(d:ℝ)^(1/24:ℝ) := h16
  have hratio : 16*K/d ≤ (d:ℝ)^(-(11/24:ℝ)) := by
    apply (div_le_iff₀ hd0).mpr
    apply (mul_le_mul h16' hK h0 (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [←Real.rpow_add hd0,show (1/24:ℝ)+1/2= -(11/24:ℝ)+1 by norm_num,Real.rpow_add hd0,Real.rpow_one]
  have hp : (16*K/d)^k ≤ 1/(d:ℝ)^22 := by
    apply (pow_le_pow_left₀ (by positivity : 0≤16*K/d) hratio k).trans
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_ofNat (d:ℝ) 22,one_div,←Real.rpow_neg hd0.le]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have hk' : (48:ℝ)≤ k := by exact_mod_cast hk
    linarith
  have he : ((d:ℝ)*2^(4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^k) =
       (d:ℝ)^2*C*(16*K/d)^k := by
    rw [show 4*(k+3)=12+4*k by omega,pow_add,pow_mul]
    dsimp only [C]
    norm_num only [show (2:ℝ)^4=16 by norm_num]
    rw [show 16*K/(d:ℝ)=16*(K/d) by ring,mul_pow]
    ring
  rw [he]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) hp (by positivity) (by positivity)).trans_eq
  field_simp

private theorem sector_by_contacts {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop)
    (hP : ∀ z,P z → 48≤ circleRepeats z.2.2) (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = ∑ k ∈ Finset.Ico 48 d,pairSector f a (fun z => P z ∧ circleRepeats z.2.2=k) v := by
  ext i j
  simp only [pairSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : P z ∧ z.source=i ∧ z.target=j
  · have hk := Finset.mem_Ico.mpr ⟨hP z hz.1,circleRepeats_lt_dim z⟩
    simp only [hz.1,hz.2.1,hz.2.2,ite_true,and_true,true_and,Finset.sum_ite_eq,hk]
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun h => hz ⟨h.1.1,h.2⟩)

/-- It suffices to prove the Frobenius energy bound separately at each exact
repeat count. The union of all those sectors has the displayed operator
radius and exceptional probability at a fixed repeat threshold. -/
theorem tail_of_exact_contact_energies :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (K : ℝ) (f : DerivationTree →₀ ℝ)
      (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop), 0≤ K → K ≤ (d:ℝ)^(1/2:ℝ) →
      (∀ z,P z → 48≤ circleRepeats z.2.2) →
      (∀ k ∈ Finset.Ico 48 d, let A := pairSector f a (fun z => P z ∧ circleRepeats z.2.2=k)
        (∫ v,frobInner (A v) (A v) ∂gaussianSample d m) ≤
          ((d:ℝ)*2^(4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^k)) →
      gaussianSample d m {v | 1/(d:ℝ)^3 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  filter_upwards [energy_at_fixed_contact,eventually_ge_atTop (1:ℕ)] with d hb hd m K f a P hK0 hK hP hE
  let I := Finset.Ico 48 d
  let A (k : ℕ) := pairSector f a (fun z => P z ∧ circleRepeats z.2.2=k)
  let r := 1/(d:ℝ)^4
  let E (k : ℕ) := {v | r < ‖A k v‖}
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hr : 0< r := by dsimp [r]; positivity
  have hcard : (I.card:ℝ) ≤ d := by
    exact_mod_cast (show I.card≤ d by dsimp [I]; rw [Nat.card_Ico]; omega)
  have he (k) (hk : k∈I) : gaussianSample d m (E k) ≤ ENNReal.ofReal (1/(d:ℝ)^11) := by
    apply (pairSector_tail_of_energy f a _ hr ((hE k hk).trans
      (hb K k hK0 hK (Finset.mem_Ico.mp hk).1))).trans
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp only [r]
    field_simp
  apply (measure_mono (t:=⋃ k∈I,E k) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro v hv
    by_contra hv'
    have hg (k) (hk : k∈I) : ‖A k v‖ ≤ r := by
      apply le_of_not_gt (fun h => hv' (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,h⟩⟩))
    have hsum := (norm_sum_le (s:=I) (f:=fun k => A k v)).trans (Finset.sum_le_sum hg)
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    change 1/(d:ℝ)^3 < ‖pairSector f a P v‖ at hv
    rw [sector_by_contacts f a P hP] at hv
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hsum.trans ((mul_le_mul_of_nonneg_right hcard hr.le).trans_eq (by dsimp [r]; field_simp)))
  · apply (Finset.sum_le_sum he).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤1/(d:ℝ)^11)).trans
    apply (le_of_eq (show (d:ℝ)*(1/(d:ℝ)^11)=1/(d:ℝ)^10 by field_simp)).trans
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by decide : 9≤10))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_moment_joint_tail` -/

section

/-! # Summing prescribed row and column contact counts

A joint fiber costs at most eight binary choices per repeated row and
four per repeated column. At a fixed total of 64 repeats the Gaussian
second moment absorbs all choices and all exact-count slices. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

theorem rowRepeats_le_samples {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) :
    rowRepeats z.2.2 ≤ m := by
  rw [rowRepeats_eq]
  have h := Fintype.card_le_of_injective z.2.2.rightSquare z.2.2.rightSquare.injective
  exact (Finset.card_filter_le ..).trans (by simpa only [Finset.card_univ,Fintype.card_fin] using h)

private theorem joint_slice_energy :
    ∀ᶠ d : ℕ in atTop, ∀ (K : ℝ) (h k : ℕ), 0≤ K → K ≤ (d:ℝ)^(1/2:ℝ) → 64≤ h+k →
      ((d:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^h*(K/d)^k) ≤ 1/(d:ℝ)^27 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C := (2:ℝ)^12*(Real.exp 1)^2
  filter_upwards [ht.eventually_ge_atTop 256,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with d h256 hC hd K h k h0 hK hk
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h256' : (256:ℝ)≤(d:ℝ)^(1/32:ℝ) := h256
  have hratio : 256*K/d ≤ (d:ℝ)^(-(15/32:ℝ)) := by
    apply (div_le_iff₀ hd0).mpr
    apply (mul_le_mul h256' hK h0 (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [←Real.rpow_add hd0,show (1/32:ℝ)+1/2= -(15/32:ℝ)+1 by norm_num,Real.rpow_add hd0,Real.rpow_one]
  have hp : (256*K/d)^(h+k) ≤ 1/(d:ℝ)^30 := by
    apply (pow_le_pow_left₀ (by positivity : 0≤256*K/d) hratio _).trans
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_ofNat (d:ℝ) 30,one_div,←Real.rpow_neg hd0.le]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have hh : (64:ℝ)≤((h+k:ℕ):ℝ) := by exact_mod_cast hk
    linarith only [hh]
  have he : ((d:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^h*(K/d)^k) ≤
       (d:ℝ)^2*C*(256*K/d)^(h+k) := by
    have hbit := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 8*h+4*(k+3)≤12+8*(h+k) by omega)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbit hd0.le) (by positivity)).trans_eq
    rw [pow_add (2:ℝ),pow_mul (2:ℝ),show (2:ℝ)^8=256 by norm_num,
      show 256*K/(d:ℝ)=256*(K/d) by ring,mul_pow,pow_add (K/d)]
    dsimp only [C]
    ring
  apply he.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) hp (by positivity) (by positivity)).trans_eq
  field_simp

private def jointContactCounts (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d^3)) ×ˢ (Finset.range d)).filter (fun z => 64≤ z.1+z.2)

private theorem contactCounts_card (d : ℕ) : (jointContactCounts d).card ≤ d^4 := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
  rw [Finset.card_product,Finset.card_range,Finset.card_range]
  ring

private theorem sectors_by_joint_counts {d m : ℕ} (hd : 2≤ d) (hm : m≤ d^2) (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop)
    (hP : ∀ z,P z → 64≤ rowRepeats z.2.2+circleRepeats z.2.2) (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = ∑ w ∈ jointContactCounts d,
      pairSector f a (fun z => P z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2) v := by
  ext i j
  simp only [pairSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : P z ∧ z.source=i ∧ z.target=j
  · let key := (rowRepeats z.2.2,circleRepeats z.2.2)
    have hr : rowRepeats z.2.2 < d^3 := (rowRepeats_le_samples z).trans_lt (hm.trans_lt
      (Nat.pow_lt_pow_right (by omega : 1< d) (by decide : 2<3)))
    have hk : key ∈ jointContactCounts d := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr (circleRepeats_lt_dim z)⟩, hP z hz.1⟩
    rw [ite_eq_left hz,Finset.sum_eq_single_of_mem key hk]
    · simp only [key,hz.1,hz.2.1,hz.2.2,and_self,ite_true]
    · intro w _ h
      exact ite_eq_right (fun hw => h (Prod.ext hw.1.2.1.symm hw.1.2.2.symm))
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro w _
    exact ite_eq_right (fun h => hz ⟨h.1.1,h.2⟩)

/-- A fixed threshold of 64 total row and extra-column coincidences
suffices at the calibrated sample scale. The exceptional bound covers
their entire signed sum. -/
theorem tail_of_joint_contact_energies :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (K : ℝ) (f : DerivationTree →₀ ℝ)
      (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop), m≤ d^2 → 0≤ K → K ≤ (d:ℝ)^(1/2:ℝ) →
      (∀ z,P z → 64≤ rowRepeats z.2.2+circleRepeats z.2.2) →
      (∀ h k : ℕ, h< d^3 → k< d → 64≤ h+k →
        let A := pairSector f a (fun z => P z ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
        (∫ v,frobInner (A v) (A v) ∂gaussianSample d m) ≤
          ((d:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(K/d)^h*(K/d)^k)) →
      gaussianSample d m {v | 1/(d:ℝ)^3 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  filter_upwards [joint_slice_energy,eventually_ge_atTop (2:ℕ)] with d hb hd m K f a P hm hK0 hK hP hE
  let I := jointContactCounts d
  let A (w : ℕ × ℕ) := pairSector f a (fun z => P z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2)
  let r := 1/(d:ℝ)^7
  let E (w : ℕ × ℕ) := {v | r < ‖A w v‖}
  have hd0 : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hr : 0< r := by dsimp [r]; positivity
  have hcard : (I.card:ℝ) ≤ (d:ℝ)^4 := by exact_mod_cast contactCounts_card d
  have he (w) (hw : w∈I) : gaussianSample d m (E w) ≤ ENNReal.ofReal (1/(d:ℝ)^13) := by
    obtain ⟨hmem,hbig⟩ := Finset.mem_filter.mp hw
    have h := Finset.mem_product.mp hmem
    apply (pairSector_tail_of_energy f a _ hr ((hE w.1 w.2 (Finset.mem_range.mp h.1) (Finset.mem_range.mp h.2) hbig).trans
      (hb K w.1 w.2 hK0 hK hbig))).trans
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp only [r]
    field_simp
  apply (measure_mono (t:=⋃ w∈I,E w) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro v hv
    by_contra hv'
    have hg (w) (hw : w∈I) : ‖A w v‖ ≤ r := by
      exact le_of_not_gt (fun h => hv' (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,h⟩⟩))
    have hsum := (norm_sum_le (s:=I) (f:=fun w => A w v)).trans (Finset.sum_le_sum hg)
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    change 1/(d:ℝ)^3 < ‖pairSector f a P v‖ at hv
    rw [sectors_by_joint_counts hd hm f a P hP] at hv
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hsum.trans ((mul_le_mul_of_nonneg_right hcard hr.le).trans_eq (by dsimp [r]; field_simp)))
  · apply (Finset.sum_le_sum he).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤1/(d:ℝ)^13)).trans_eq (by field_simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_moment_finite_bins` -/

section

/-! # Summing the finitely many paid row/column contact counts

Below 64 total contacts, each family above a prescribed threshold on 5h+2k can be
controlled at the first-collision operator scale from its fixed-bin
Frobenius energy. A fixed number of bins leaves any positive radius slack. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative

/-- Exact same-sample partition of any deterministic family of pair labels. -/
theorem pairSector_partition {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P Q : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = pairSector f a (fun z => P z ∧ Q z) v + pairSector f a (fun z => P z ∧ ¬Q z) v := by
  ext i j
  simp only [pairSector,Matrix.add_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Q z <;> simp [h]

private def bins (N p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter (fun w => w.1+w.2< N ∧ p≤5*w.1+2*w.2)

private theorem bins_card (N p : ℕ) : (bins N p).card ≤ N*N := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
  rw [Finset.card_product,Finset.card_range]

private theorem mem_bins {N p : ℕ} {w : ℕ × ℕ} :
    w∈bins N p ↔ w.1+w.2< N ∧ p≤5*w.1+2*w.2 := by
  rw [bins,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
  omega

attribute [local irreducible] bins

private theorem sector_by_paid_bin {p d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop)
    (hP : ∀ z,P z → rowRepeats z.2.2+circleRepeats z.2.2<64 ∧ p≤5*rowRepeats z.2.2+2*circleRepeats z.2.2)
    (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = ∑ w ∈ bins 64 p,
      pairSector f a (fun z => P z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2) v := by
  ext i j
  simp only [pairSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : P z ∧ z.source=i ∧ z.target=j
  · let key := (rowRepeats z.2.2,circleRepeats z.2.2)
    obtain ⟨h64,hpaid⟩ := hP z hz.1
    have hk : key ∈ bins 64 p := mem_bins.mpr ⟨h64,hpaid⟩
    rw [ite_eq_left hz,Finset.sum_eq_single_of_mem key hk]
    · simp only [key,hz.1,hz.2.1,hz.2.2,and_self,ite_true]
    · intro w _ h
      exact ite_eq_right (fun hw => h (Prod.ext hw.1.2.1.symm hw.1.2.2.symm))
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro w _
    exact ite_eq_right (fun h => hz ⟨h.1.1,h.2⟩)

/-- Inverse-cube squared Frobenius energy per paid bin gives its whole
signed sum an inverse-square failure probability at the critical radius. -/
theorem tail_of_finite_paid_bins {p : ℕ} (η C : ℝ) (hη : 0<η) (_hC : 0≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (f : DerivationTree →₀ ℝ)
      (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop),
      (∀ z,P z → rowRepeats z.2.2+circleRepeats z.2.2<64 ∧ p≤5*rowRepeats z.2.2+2*circleRepeats z.2.2) →
      (∀ h k : ℕ, h+k<64 → p≤5*h+2*k →
        let A := pairSector f a (fun z => P z ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
        (∫ v,frobInner (A v) (A v) ∂gaussianSample d m) ≤ C/(d:ℝ)^3) →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/2048 < ‖pairSector f a P v‖} ≤
        ENNReal.ofReal (1/(128*(d:ℝ)^2)) := by
  let B : ℝ := 2048*4096
  have hB : 0< B := by norm_num [B]
  have ht := (tendsto_rpow_atTop (show 0<2*η by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (C*B^2*(128*4096)),eventually_ge_atTop (1:ℕ)]
    with d hM hd m f a P hP hE
  let I := bins 64 p
  let A (w : ℕ × ℕ) := pairSector f a (fun z => P z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2)
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/B
  let E (w : ℕ × ℕ) := {v | r < ‖A w v‖}
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : 0< r := by dsimp [r]; positivity
  have hcard : (I.card:ℝ) ≤ 4096 := by exact_mod_cast bins_card 64 p
  have hpow : (d:ℝ)^3*((d:ℝ)^(-(1/2:ℝ)+η))^2 = (d:ℝ)^2*(d:ℝ)^(2*η) := by
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_ofNat (d:ℝ) 3,←Real.rpow_ofNat (d:ℝ) 2,
      ←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1
    push_cast
    ring
  have hprice : (C/(d:ℝ)^3)/r^2 ≤ 1/(4096*(128*(d:ℝ)^2)) := by
    dsimp only [r]
    rw [div_pow,div_div,←mul_div_assoc,hpow,div_div_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hM' : C*B^2*(128*4096) ≤ (d:ℝ)^(2*η) := hM
    nlinarith only [mul_le_mul_of_nonneg_right hM' (sq_nonneg (d:ℝ))]
  have he (w) (hw : w∈I) : gaussianSample d m (E w) ≤ ENNReal.ofReal (1/(4096*(128*(d:ℝ)^2))) := by
    obtain ⟨hw,hw'⟩ := mem_bins.mp hw
    exact (pairSector_tail_of_energy f a _ hr (hE w.1 w.2 hw hw')).trans (ENNReal.ofReal_le_ofReal hprice)
  apply (measure_mono (t:=⋃ w∈I,E w) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro v hv
    by_contra hv'
    have hg (w) (hw : w∈I) : ‖A w v‖ ≤ r := by
      exact le_of_not_gt (fun h => hv' (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,h⟩⟩))
    have hsum := (norm_sum_le (s:=I) (f:=fun w => A w v)).trans (Finset.sum_le_sum hg)
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    change (d:ℝ)^(-(1/2:ℝ)+η)/2048 < ‖pairSector f a P v‖ at hv
    rw [sector_by_paid_bin f a P hP] at hv
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hsum.trans ((mul_le_mul_of_nonneg_right hcard hr.le).trans_eq (by dsimp [r,B]; ring)))
  · apply (Finset.sum_le_sum he).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤1/(4096*(128*(d:ℝ)^2)))).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_moment_orbits` -/

section

/-! # Weighted multiplicity of two fixed labeled Hermite arrays

The exact terminal Hermite factor in the proper-family isomorphism count
cancels the cost of choosing each tree realization. The resulting normalized
mass of the two pinned fibers is at most one at all retained tree sizes. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.HorizontalJoin Quantitative
open private oneFiber from roadmap.critical_nonback_geometry

private abbrev T (t : DerivationTree) := (Cactus.encode t).toShape
private abbrev D (t : DerivationTree) := Cactus.encode_index_le_two t

/-- Hermite factorial divided by the number of binary choices in the
encoded tree. This is the reciprocal realization cost used inside a fiber. -/
noncomputable def orbitPrice (t : DerivationTree) : ℝ := (2:ℝ)^t.leafCount/(2:ℝ)^t.cost

theorem orbitPrice_pos (t : DerivationTree) : 0 < orbitPrice t := by
  dsimp [orbitPrice]
  positivity

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- Cost and leaf count are fixed by one placed array with its two boundary
columns, even if the ordered derivation realizing it changes. -/
theorem oneFiber_invariants {i j : Fin d} {F : FourierIndex d m} (x y : oneFiber f i j F) :
    x.1.val.cost=y.1.val.cost ∧ x.1.val.leafCount=y.1.val.leafCount := by
  obtain ⟨xi,xj,xF⟩ := (Finset.mem_filter.mp x.2.property).2
  obtain ⟨yi,yj,yF⟩ := (Finset.mem_filter.mp y.2.property).2
  let e := (T x.1.val).isoOfPlacedIndexEq (T y.1.val) (D _) (D _)
    (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
    (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
    x.2.val.1 x.2.val.2 y.2.val.1 y.2.val.2 (xF.trans yF.symm) (xi.trans yi.symm) (xj.trans yj.symm)
  constructor
  · simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using Fintype.card_congr e.square
  · rw [←Cactus.encode_indexTwoCount,←Cactus.encode_indexTwoCount]
    apply Fintype.sum_equiv e.square
    intro s
    apply Fintype.sum_equiv e.circle
    intro c
    rw [e.edge s c]

/-- Keep the exact leaf factor from the proper-family orbit theorem. -/
theorem oneFiber_card_mul_le (hf : ∀ t ∈ f.support, Cactus.Proper t)
    {i j : Fin d} {F : FourierIndex d m} (x : oneFiber f i j F) :
    Fintype.card (oneFiber f i j F)*2^x.1.val.leafCount ≤ 2^x.1.val.cost := by
  obtain ⟨t,L⟩ := x
  obtain ⟨hi,hj,hF⟩ := (Finset.mem_filter.mp L.property).2
  have hc (u : f.support) : ((T u.val).matchingLabelings (D u.val) i j F).card =
      Fintype.card (Iso (T t.val) (T u.val)) := by
    have h := (T t.val).matrixFourier_coeff_of_labeling (T u.val) (D _) (D _)
      (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _)
      (Cactus.encode_square_not_isolated _) (Cactus.encode_circle_not_isolated _) L.val.1 L.val.2
    rw [hi,hj,hF,matrixFourier_coeff] at h
    exact_mod_cast h
  have hbound := Cactus.proper_family_iso_count t.val (fun u : f.support => u.val)
    Subtype.val_injective (fun u => hf _ u.property)
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_coe,hc,Iso.card_comm (T t.val)] using hbound

/-- The total normalized multiplicity of one pinned Hermite array is at
most one, with no dimension or cost-cutoff factor. -/
theorem oneFiber_orbitPrice_sum_le (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (i j : Fin d) (F : FourierIndex d m) :
    (∑ z : oneFiber f i j F, orbitPrice z.1.val) ≤ 1 := by
  classical
  by_cases hn : Nonempty (oneFiber f i j F)
  · let x := hn.some
    have he (z : oneFiber f i j F) : orbitPrice z.1.val=orbitPrice x.1.val := by
      obtain ⟨hc,hl⟩ := oneFiber_invariants z x
      rw [orbitPrice,orbitPrice,hc,hl]
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => he z)
    rw [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,orbitPrice]
    rw [←mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast oneFiber_card_mul_le hf x
  · have : IsEmpty (oneFiber f i j F) := not_nonempty_iff.mp hn
    simp

/-- Joint pinned-array multiplicity from the two tree orbit counts.
Both arrays have fixed external columns and the shared column k. -/
theorem twoFiber_orbitPrice_sum_le (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (i k j : Fin d) (F G : FourierIndex d m) :
    (∑ z : oneFiber f i k F × oneFiber f k j G, orbitPrice z.1.1.val * orbitPrice z.2.1.val) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  exact (mul_le_mul (oneFiber_orbitPrice_sum_le hf i k F) (oneFiber_orbitPrice_sum_le hf k j G)
    (Finset.sum_nonneg fun _ _ => (orbitPrice_pos _).le) zero_le_one).trans_eq (one_mul _)

/-- The unweighted joint multiplicity with the exact original Hermite
factor made explicit for any nonempty realization. -/
theorem twoFiber_card_mul_le (hf : ∀ t ∈ f.support, Cactus.Proper t)
    {i k j : Fin d} {F G : FourierIndex d m} (x : oneFiber f i k F) (y : oneFiber f k j G) :
    Fintype.card (oneFiber f i k F × oneFiber f k j G)*2^(x.1.val.leafCount+y.1.val.leafCount) ≤
      2^(x.1.val.cost+y.1.val.cost) := by
  rw [Fintype.card_prod,pow_add,pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (oneFiber_card_mul_le hf x) (oneFiber_card_mul_le hf y)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
