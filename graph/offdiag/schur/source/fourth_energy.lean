import graph.offdiag.schur.source.energy
import graph.mp.weighted_binomial_bound
import graph.horizontal.source

/-!
# Fourth energy

This module collects the following parts, each in its own section:

- `fourth_energy_scalar_envelope`
- `fourth_energy_profile_sum`
-/

/-! ## `fourth_energy_scalar_envelope` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar
open InitialWrapHermite HorizontalSpaceSupport MPForcedRecurrence

noncomputable def rowPool (S u : ℕ) : ℕ := 9*S+80+212*u
noncomputable def addressBase (S E : ℕ) : ℝ :=
  ((rowPool S E+1 : ℕ) : ℝ)^386*((4*rowPool S E+1 : ℕ) : ℝ)^1544
noncomputable def baseline (S : ℕ) : ℝ :=
  16*(1922 : ℝ)^8*(17 : ℝ)^(2*S+24)*((8*S+80 : ℕ) : ℝ)^8*
    ((1024*S+4097 : ℕ) : ℝ)^8*(2 : ℝ)^(S+8)
noncomputable def ratio (S E d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ)⁻¹)*(17 : ℝ)^53*(4 : ℝ)^8*addressBase S E*(8 : ℝ)^11*2
noncomputable def envelope (S u d : ℕ) : ℝ :=
  16*(d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u*(1922 : ℝ)^8*
    (17 : ℝ)^(2*S+24+53*u)*((8*S+80+212*u : ℕ) : ℝ)^8*
    ((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u)*
    ((1024*S+4097 : ℕ) : ℝ)^8*(8 : ℝ)^(11*u)*(2 : ℝ)^(S+8+u)

/-- This bound also works at S=0. No hidden positive-size hypothesis. -/
theorem profile_pool_le_zero_pool_mul_four_pow (S u : ℕ) :
    8*S+80+212*u  ≤  (8*S+80)*4^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    calc
      _  ≤  4*(8*S+80+212*u) := by omega
      _  ≤  4*((8*S+80)*4^u) := Nat.mul_le_mul_left 4 ih
      _ = _ := by rw [pow_succ];ring

private theorem address_pow_le (S E u : ℕ) (hu : u  ≤  E) :
    ((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u)  ≤ 
      (addressBase S E)^u := by
  have hr : rowPool S u  ≤  rowPool S E := by unfold rowPool;omega
  have h1 : ((rowPool S u+1 : ℕ) : ℝ)  ≤  ((rowPool S E+1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hr 1
  have h2 : ((4*rowPool S u+1 : ℕ) : ℝ)  ≤  ((4*rowPool S E+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4*rowPool S u+1  ≤  4*rowPool S E+1 by omega)
  calc
    _  ≤  ((rowPool S E+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S E+1 : ℕ) : ℝ)^(1544*u) := by gcongr
    _ = _ := by unfold addressBase;rw [mul_pow,pow_mul,pow_mul]

/-- The true zero-surplus profile cardinal remains outside the geometric
ratio. Maximal finite addresses occur ONLY to power u. -/
theorem envelope_le_baseline_geometric (S E u d : ℕ) (hu : u  ≤  E) :
    envelope S u d  ≤  baseline S*(d : ℝ)^(-2 : ℤ)*(ratio S E d)^u := by
  have hprofile : ((8*S+80+212*u : ℕ) : ℝ)^8  ≤ 
      ((8*S+80 : ℕ) : ℝ)^8*((4 : ℝ)^8)^u := by
    have h : ((8*S+80+212*u : ℕ) : ℝ)  ≤  ((8*S+80 : ℕ) : ℝ)*(4 : ℝ)^u := by
      exact_mod_cast profile_pool_le_zero_pool_mul_four_pow S u
    calc
      _  ≤  (((8*S+80 : ℕ) : ℝ)*(4 : ℝ)^u)^8 := pow_le_pow_left₀ (by positivity) h 8
      _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 8]
  have haddress := address_pow_le S E u hu
  let C : ℝ:=16*(d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u*(1922 : ℝ)^8*
    (17 : ℝ)^(2*S+24+53*u)*((1024*S+4097 : ℕ) : ℝ)^8*(8 : ℝ)^(11*u)*
      (2 : ℝ)^(S+8+u)
  have hC : 0  ≤  C := by dsimp only [C];positivity
  have hprod : ((8*S+80+212*u : ℕ) : ℝ)^8*
      (((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u))  ≤ 
    (((8*S+80 : ℕ) : ℝ)^8*((4 : ℝ)^8)^u)*(addressBase S E)^u :=
    mul_le_mul hprofile haddress (by positivity) (by positivity)
  calc
    _ = C*(((8*S+80+212*u : ℕ) : ℝ)^8*
      (((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u))) := by
      unfold envelope C
      ring
    _  ≤  C*((((8*S+80 : ℕ) : ℝ)^8*((4 : ℝ)^8)^u)*(addressBase S E)^u) :=
      mul_le_mul_of_nonneg_left hprod hC
    _ = 16*(d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u*(1922 : ℝ)^8*
        (17 : ℝ)^(2*S+24+53*u)*
        (((8*S+80 : ℕ) : ℝ)^8*((4 : ℝ)^8)^u)*
        (addressBase S E)^u*((1024*S+4097 : ℕ) : ℝ)^8*
        (8 : ℝ)^(11*u)*(2 : ℝ)^(S+8+u) := by dsimp only [C];ring
    _ = _ := by
      unfold baseline ratio
      rw [pow_add (17 : ℝ) (2*S+24) (53*u),pow_mul (17 : ℝ) 53 u,
        pow_mul (8 : ℝ) 11 u,pow_add (2 : ℝ) (S+8) u]
      simp only [mul_pow]
      ring

/-- Honest finite own-u sum. No growing-pool infinite series and no E+1
multiplicity is used; only its explicit scalar ratio needs funding. -/
theorem finite_envelope_sum_le_two_baseline (S E d : ℕ)
    (hroom : ratio S E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope S u.val d)  ≤  2*baseline S*(d : ℝ)^(-2 : ℤ) := by
  have hr : 0  ≤  ratio S E d := by unfold ratio addressBase;positivity
  have hg : (∑u : Fin (E+1),(ratio S E d)^u.val)  ≤  2 := by
    rw [Fin.sum_univ_eq_sum_range]
    generalize ratio S E d = r at hr hroom ⊢
    have hh := finite_geometric_mass_le hr (lt_of_le_of_lt hroom (by norm_num)) (Finset.range (E+1))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2)
      (show (1/2 : ℝ)  ≤  1-r by linarith)
    norm_num at hi
    exact hh.trans hi
  calc
    _  ≤  ∑u : Fin (E+1),baseline S*(d : ℝ)^(-2 : ℤ)*(ratio S E d)^u.val :=
      Finset.sum_le_sum (fun u _=>envelope_le_baseline_geometric S E u.val d (Nat.le_of_lt_succ u.isLt))
    _ = baseline S*(d : ℝ)^(-2 : ℤ)*(∑u : Fin (E+1),(ratio S E d)^u.val) := by rw [Finset.mul_sum]
    _  ≤  baseline S*(d : ℝ)^(-2 : ℤ)*2 :=
      mul_le_mul_of_nonneg_left hg (by unfold baseline;positivity)
    _ = _ := by ring

noncomputable def sourceRadiusConstant : ℝ := 64*1922*17^3*80*4097

/-- Pure ORIGINAL source funding. The following actual-family wrapper
derives hb from the literal vertex budget; no source-size oracle is used. -/
theorem twice_baseline_le_original_budget (S Dv : ℕ) (hb : 3*S+8  ≤  8*Dv) :
    2*baseline S  ≤  (sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^8 := by
  have hDv : 1  ≤  Dv := by omega
  have hS : S+1  ≤  4*Dv := by omega
  have hprofile : ((8*S+80 : ℕ) : ℝ)^8  ≤  (80 : ℝ)^8*((S+1 : ℕ) : ℝ)^8 := by
    have h : ((8*S+80 : ℕ) : ℝ)  ≤  80*((S+1 : ℕ) : ℝ) := by push_cast;linarith
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 8
  have hroot : ((1024*S+4097 : ℕ) : ℝ)^8  ≤  (4097 : ℝ)^8*((S+1 : ℕ) : ℝ)^8 := by
    have h : ((1024*S+4097 : ℕ) : ℝ)  ≤  4097*((S+1 : ℕ) : ℝ) := by push_cast;linarith
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 8
  have hpoly : ((S+1 : ℕ) : ℝ)^16  ≤  (4 : ℝ)^16*(Dv : ℝ)^16 := by
    have h : ((S+1 : ℕ) : ℝ)  ≤  4*(Dv : ℝ) := by exact_mod_cast hS
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 16
  have hsource : (578 : ℝ)^S  ≤  (27 : ℝ)^(8*Dv) := by
    calc
      _  ≤  (19683 : ℝ)^S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      _ = (27 : ℝ)^(3*S) := by rw [pow_mul];norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (17 : ℝ)^(2*S+24)*(2 : ℝ)^(S+8)=
      (17 : ℝ)^24*(2 : ℝ)^8*(578 : ℝ)^S := by
    rw [pow_add,pow_mul,pow_add]
    have hh : (578 : ℝ)=(17 : ℝ)^2*2 := by norm_num
    rw [hh,mul_pow]
    ring
  calc
    _  ≤  (2 : ℝ)^13*(1922 : ℝ)^8*(17 : ℝ)^24*(80 : ℝ)^8*(4097 : ℝ)^8*
        (578 : ℝ)^S*((S+1 : ℕ) : ℝ)^16 := by
      unfold baseline
      rw [show 16*(1922 : ℝ)^8*(17 : ℝ)^(2*S+24)*((8*S+80 : ℕ) : ℝ)^8*
        ((1024*S+4097 : ℕ) : ℝ)^8*(2 : ℝ)^(S+8)=
        16*(1922 : ℝ)^8*((17 : ℝ)^(2*S+24)*(2 : ℝ)^(S+8))*
          ((8*S+80 : ℕ) : ℝ)^8*((1024*S+4097 : ℕ) : ℝ)^8 by ring,he]
      have hp : ((8*S+80 : ℕ) : ℝ)^8*((1024*S+4097 : ℕ) : ℝ)^8 ≤
          (80 : ℝ)^8*(4097 : ℝ)^8*((S+1 : ℕ) : ℝ)^16 := by
        calc
          _ ≤ ((80 : ℝ)^8*((S+1 : ℕ) : ℝ)^8)*
              ((4097 : ℝ)^8*((S+1 : ℕ) : ℝ)^8) :=
            mul_le_mul hprofile hroot (by positivity) (by positivity)
          _ = _ := by ring
      let C : ℝ := (2 : ℝ)^13*(1922 : ℝ)^8*(17 : ℝ)^24*(578 : ℝ)^S
      have hmul := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ C by dsimp only [C];positivity)
      convert hmul using 1 <;> dsimp only [C] <;> ring
    _  ≤  (2 : ℝ)^13*(1922 : ℝ)^8*(17 : ℝ)^24*(80 : ℝ)^8*(4097 : ℝ)^8*
        (27 : ℝ)^(8*Dv)*((4 : ℝ)^16*(Dv : ℝ)^16) := by gcongr
    _  ≤  _ := by
      have hc : (2 : ℝ)^13*(4 : ℝ)^16  ≤  (64 : ℝ)^8 := by norm_num
      let Z : ℝ := (1922 : ℝ)^8*(17 : ℝ)^24*(80 : ℝ)^8*(4097 : ℝ)^8*
        (27 : ℝ)^(8*Dv)*(Dv : ℝ)^16
      have hZ : 0 ≤ Z := by dsimp only [Z];positivity
      calc
        _ = ((2 : ℝ)^13*(4 : ℝ)^16)*Z := by dsimp only [Z];ring
        _ ≤ (64 : ℝ)^8*Z := mul_le_mul_of_nonneg_right hc hZ
        _ = _ := by
          unfold sourceRadiusConstant
          simp only [mul_pow,←pow_mul,Nat.mul_comm Dv 8]
          dsimp only [Z]
          ring

/-- Actual eight-source original budget, not an independent S premise. -/
theorem actual_eight_source_square_budget (τ : Copy (Fin 4)  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (Dv : ℕ)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) :
    3*(∑i : Copy (Fin 4),(τ i).squares)+8  ≤  8*Dv := by
  have hcard : Fintype.card (Copy (Fin 4))=8 := by simp [Copy]
  calc
    _ = ∑i : Copy (Fin 4),(3*(τ i).squares+1) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑i : Copy (Fin 4),(τ i).toShape.vertexCount :=
      Finset.sum_congr rfl (fun i _=>(hshape i).vertexCount_eq_three_mul_squares_add_one.symm)
    _  ≤  ∑_i : Copy (Fin 4),Dv := Finset.sum_le_sum (fun i _=>hDv i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_id]

/-- Final SCALAR original-source funding at finite own-u support. No
signed-family or moment estimate is assumed or asserted by this lemma. -/
theorem actual_eight_source_finite_envelope_bound
    (τ : Copy (Fin 4)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hroom : ratio (∑i : Copy (Fin 4),(τ i).squares) E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope (∑i : Copy (Fin 4),(τ i).squares) u.val d)  ≤ 
      (d : ℝ)^(-2 : ℤ)*(sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^8 := by
  have h := finite_envelope_sum_le_two_baseline (∑i : Copy (Fin 4),(τ i).squares) E d hroom
  have hf := twice_baseline_le_original_budget (∑i : Copy (Fin 4),(τ i).squares) Dv
    (actual_eight_source_square_budget τ hshape Dv hDv)
  have hdim : 0 ≤ (d : ℝ)^(-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg d) _
  have hmul := mul_le_mul_of_nonneg_right hf hdim
  exact h.trans (hmul.trans_eq (mul_comm _ _))

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar

end

/-! ## `fourth_energy_profile_sum` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar
open InitialWrapHermite SchurSourcePhysical SourceRecord HorizontalSpaceSupport BoundedProfile

noncomputable local instance fourthProfile80ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy (Fin 4)) B) := Fintype.ofFinite _

noncomputable def actualFourthProfileMass (τ : Copy (Fin 4)  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ) (γ : ℝ)
    (cutoff : Copy (Fin 4)  →  ℕ) (M : ℕ) : ℝ :=
  letI : ∀(l : BoundedNatProfile (Copy (Fin 4)) (terminalLengthHorizon τ u)) (N : ℕ),
      Fintype (FixedTerminalLayer τ l.val 4 u N d m) :=
    fun l N=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape 4 u N d m)
  ∑l : BoundedNatProfile (Copy (Fin 4)) (terminalLengthHorizon τ u),
    ∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l.val 4 u N d m,
        |Profile.fixedTerminalEnergyTerm τ l.val u N d m γ cutoff M T|)/runLabelNormalizer N

private theorem fourthProfile80_sqrt_split (d u : ℕ) (hd : 0 < d) :
    Real.sqrt ((d : ℝ)^(-((4+u : ℕ) : ℤ)))=
      (d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u := by
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have h0 : 0  ≤  (d : ℝ)^(-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg d) _
  have hi : 0  ≤  (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hpow : ((Real.sqrt ((d : ℝ)⁻¹))^u)^2=((d : ℝ)⁻¹)^u := by
    rw [←pow_mul,show u*2=2*u by omega,pow_mul,Real.sq_sqrt hi]
  have hz : (d : ℝ)^(-((4+u : ℕ) : ℤ))=
      ((d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u)^2 := by
    rw [mul_pow,hpow]
    have hs : ((d : ℝ)^(-2 : ℤ))^2=(d : ℝ)^(-4 : ℤ) := by
      rw [pow_two,←zpow_add₀ hdR]
      norm_num
    rw [hs,inv_pow,←zpow_natCast,←zpow_neg,←zpow_add₀ hdR]
    congr 1
    push_cast
    ring
  rw [hz,Real.sqrt_sq (mul_nonneg h0 (pow_nonneg (Real.sqrt_nonneg _) _))]

/-- All constants are computed from the ACTUAL eight-copy cardinal and
OWN source horizon. No profile cutoff or run horizon multiplier enters. -/
theorem actualFourthProfileMass_le_envelope
    (τ : Copy (Fin 4)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 4)  →  ℕ) (M : ℕ) :
    actualFourthProfileMass τ hshape u d m D γ cutoff M  ≤ 
      envelope (∑i : Copy (Fin 4),(τ i).squares) u d := by
  let S:=∑i : Copy (Fin 4),(τ i).squares
  have hcard : Fintype.card (Copy (Fin 4))=8 := by simp [Copy]
  have hnatcard : Nat.card (Copy (Fin 4))=8 := by rw [Nat.card_eq_fintype_card,hcard]
  have h4 : Fintype.card (Fin 4)=4 := Fintype.card_fin 4
  have hlen : terminalLengthHorizon τ u=8*S+72+212*u := by
    unfold terminalLengthHorizon
    rw [hcard]
  have hrow : terminalRowHorizon τ u=rowPool S u := by
    unfold terminalRowHorizon
    rw [hlen]
    unfold rowPool
    omega
  have hrun : terminalRunHorizon τ u=2*S+24+53*u := by
    unfold terminalRunHorizon
    rw [hcard]
  have haddress : terminalAddressPool τ u=
      (rowPool S u+1)^(386*u)*(4*rowPool S u+1)^(1544*u)*(1024*S+4097)^8 := by
    have hbase : 1+(4*(∑i : Copy (Fin 4),(τ i).squares)+2*8)*256=
        1024*S+4097 := by
      dsimp only [S]
      omega
    unfold terminalAddressPool
    rw [hrow,hnatcard,hbase]
  have h := Profile.all_profiles_energy_inverse_response_normalized_sum_le
    τ hshape u d m D hd hm hcal hγ0 hγ1 cutoff M
  simp only [h4,hcard] at h
  change actualFourthProfileMass τ hshape u d m D γ cutoff M  ≤  _ at h
  rw [hrun,hlen,haddress,fourthProfile80_sqrt_split d u (by omega : 0 < d)] at h
  convert h using 1
  dsimp only [envelope,S]
  push_cast
  ring

/-- ACTUAL finite OWN-u profile/run family, funded by the original source
vertex budget. The final centered Gaussian-family equality is separate. -/
theorem actualFourthProfileMass_finite_sum_le_original_source_budget
    (τ : Copy (Fin 4)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d m D : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 4)  →  ℕ) (M : ℕ)
    (hroom : ratio (∑i : Copy (Fin 4),(τ i).squares) E d  ≤  1/2) :
    (∑u : Fin (E+1),actualFourthProfileMass τ hshape u.val d m D γ cutoff M)  ≤ 
      (d : ℝ)^(-2 : ℤ)*(sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^8 := by
  calc
    _  ≤  ∑u : Fin (E+1),envelope (∑i : Copy (Fin 4),(τ i).squares) u.val d :=
      Finset.sum_le_sum (fun u _=>actualFourthProfileMass_le_envelope
        τ hshape u.val d m D hd hm hcal hγ0 hγ1 cutoff M)
    _  ≤  _ := actual_eight_source_finite_envelope_bound τ hshape Dv E d hDv hroom

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar

end
