import graph.offdiag.schur.source.energy
import graph.offdiag.schur.source.fourth_energy
import graph.mp.weighted_binomial_bound
import graph.horizontal.source
import graph.offdiag.schur.source.centered_energy_terminal_boxes
import graph.offdiag.schur.source.uncentered_energy_terminal_boxes
import graph.offdiag.schur.source.fixed_profile_inverse_bound
import graph.offdiag.schur.source.terminal

/-!
# Supported terminal layer

This module collects the following parts, each in its own section:

- `mean_energy_scalar_envelope`
- `mean_energy_profile_sum`
- `supported_terminal_layer`
-/

/-! ## `mean_energy_scalar_envelope` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar
open InitialWrapHermite HorizontalSpaceSupport MPForcedRecurrence

noncomputable def rowPool (S u : ℕ) : ℕ := 9*S+20+212*u
noncomputable def addressBase (S E : ℕ) : ℝ :=
  ((rowPool S E+1 : ℕ) : ℝ)^386*((4*rowPool S E+1 : ℕ) : ℝ)^1544
noncomputable def baseline (S : ℕ) : ℝ :=
  2*(1922 : ℝ)^2*(17 : ℝ)^(2*S+6)*((8*S+20 : ℕ) : ℝ)^2*
    ((1024*S+1025 : ℕ) : ℝ)^2*(2 : ℝ)^(S+2)
noncomputable def ratio (S E d : ℕ) : ℝ :=
  (d : ℝ)⁻¹*(17 : ℝ)^53*(16 : ℝ)^2*addressBase S E*(8 : ℝ)^11*2
noncomputable def envelope (S u d : ℕ) : ℝ :=
  2*((d : ℝ)⁻¹)^u*(1922 : ℝ)^2*(17 : ℝ)^(2*S+6+53*u)*
    ((8*S+20+212*u : ℕ) : ℝ)^2*
    ((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u)*
    ((1024*S+1025 : ℕ) : ℝ)^2*(8 : ℝ)^(11*u)*(2 : ℝ)^(S+2+u)

/-- Honest two-source profile growth, including S=0. -/
theorem profile_pool_le_zero_pool_mul_sixteen_pow (S u : ℕ) :
    8*S+20+212*u  ≤  (8*S+20)*16^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    calc
      _  ≤  16*(8*S+20+212*u) := by omega
      _  ≤  16*((8*S+20)*16^u) := Nat.mul_le_mul_left 16 ih
      _ = _ := by rw [pow_succ];ring

private theorem address_pow_le (S E u : ℕ) (hu : u  ≤  E) :
    ((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u)  ≤ 
      (addressBase S E)^u := by
  have hr : rowPool S u  ≤  rowPool S E := by unfold rowPool;omega
  have h1 : ((rowPool S u+1 : ℕ) : ℝ)  ≤  ((rowPool S E+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hr 1
  have h2 : ((4*rowPool S u+1 : ℕ) : ℝ)  ≤  ((4*rowPool S E+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4*rowPool S u+1  ≤  4*rowPool S E+1 by omega)
  calc
    _  ≤  ((rowPool S E+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S E+1 : ℕ) : ℝ)^(1544*u) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
        (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    _ = _ := by unfold addressBase;rw [mul_pow,pow_mul,pow_mul]

/-- The true two-copy baseline is retained. The finite address cap occurs
only in the own-surplus ratio, and the dimension factor is d^-u. -/
theorem envelope_le_baseline_geometric (S E u d : ℕ) (hu : u  ≤  E) :
    envelope S u d  ≤  baseline S*(ratio S E d)^u := by
  have hprofile : ((8*S+20+212*u : ℕ) : ℝ)^2  ≤ 
      ((8*S+20 : ℕ) : ℝ)^2*((16 : ℝ)^2)^u := by
    have h : ((8*S+20+212*u : ℕ) : ℝ)  ≤  ((8*S+20 : ℕ) : ℝ)*(16 : ℝ)^u := by
      exact_mod_cast profile_pool_le_zero_pool_mul_sixteen_pow S u
    calc
      _  ≤  (((8*S+20 : ℕ) : ℝ)*(16 : ℝ)^u)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 2]
  have haddress := address_pow_le S E u hu
  let c : ℝ := 2*((d : ℝ)⁻¹)^u*(1922 : ℝ)^2*(17 : ℝ)^(2*S+6+53*u)*
    ((1024*S+1025 : ℕ) : ℝ)^2*(8 : ℝ)^(11*u)*(2 : ℝ)^(S+2+u)
  have hc : 0  ≤  c := by dsimp only [c];positivity
  have hp : ((8*S+20+212*u : ℕ) : ℝ)^2*
      (((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u))  ≤ 
      (((8*S+20 : ℕ) : ℝ)^2*((16 : ℝ)^2)^u)*(addressBase S E)^u :=
    mul_le_mul hprofile haddress (by positivity) (by positivity)
  calc
    _ = c*(((8*S+20+212*u : ℕ) : ℝ)^2*
      (((rowPool S u+1 : ℕ) : ℝ)^(386*u)*((4*rowPool S u+1 : ℕ) : ℝ)^(1544*u))) := by
      unfold envelope c
      ring
    _  ≤  c*((((8*S+20 : ℕ) : ℝ)^2*((16 : ℝ)^2)^u)*(addressBase S E)^u) :=
      mul_le_mul_of_nonneg_left hp hc
    _ = 2*((d : ℝ)⁻¹)^u*(1922 : ℝ)^2*(17 : ℝ)^(2*S+6+53*u)*
        (((8*S+20 : ℕ) : ℝ)^2*((16 : ℝ)^2)^u)*(addressBase S E)^u*
        ((1024*S+1025 : ℕ) : ℝ)^2*(8 : ℝ)^(11*u)*(2 : ℝ)^(S+2+u) := by
      dsimp only [c]
      ring
    _ = _ := by
      unfold baseline ratio
      rw [pow_add (17 : ℝ) (2*S+6) (53*u),pow_mul (17 : ℝ) 53 u,
        pow_mul (8 : ℝ) 11 u,pow_add (2 : ℝ) (S+2) u]
      simp only [mul_pow]
      ring

/-- A finite geometric sum with no growing-pool or horizon multiplier. -/
theorem finite_envelope_sum_le_two_baseline (S E d : ℕ)
    (hroom : ratio S E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope S u.val d)  ≤  2*baseline S := by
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
    _  ≤  ∑u : Fin (E+1),baseline S*(ratio S E d)^u.val :=
      Finset.sum_le_sum (fun u _=>envelope_le_baseline_geometric S E u.val d (Nat.le_of_lt_succ u.isLt))
    _ = baseline S*(∑u : Fin (E+1),(ratio S E d)^u.val) := by rw [Finset.mul_sum]
    _  ≤  baseline S*2 := mul_le_mul_of_nonneg_left hg (by unfold baseline;positivity)
    _ = _ := by ring

noncomputable def sourceRadiusConstant : ℝ := 16*1922*17^3*20*1025

theorem sourceRadiusConstant_le_fourth : sourceRadiusConstant  ≤  FourthScalar.sourceRadiusConstant := by
  unfold sourceRadiusConstant FourthScalar.sourceRadiusConstant
  norm_num

/-- The two-original-source budget pays its own baseline after square
root; no fourth-energy profile cardinal is substituted. -/
theorem twice_baseline_le_original_budget (S Dv : ℕ) (hb : 3*S+2  ≤  2*Dv) :
    2*baseline S  ≤  (sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
  have hDv : 1  ≤  Dv := by omega
  have hS : S+1  ≤  2*Dv := by omega
  have hprofile : ((8*S+20 : ℕ) : ℝ)^2  ≤  (20 : ℝ)^2*((S+1 : ℕ) : ℝ)^2 := by
    have h : ((8*S+20 : ℕ) : ℝ)  ≤  20*((S+1 : ℕ) : ℝ) := by push_cast;linarith
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 2
  have hroot : ((1024*S+1025 : ℕ) : ℝ)^2  ≤  (1025 : ℝ)^2*((S+1 : ℕ) : ℝ)^2 := by
    have h : ((1024*S+1025 : ℕ) : ℝ)  ≤  1025*((S+1 : ℕ) : ℝ) := by push_cast;linarith
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 2
  have hpoly : ((S+1 : ℕ) : ℝ)^4  ≤  (2 : ℝ)^4*(Dv : ℝ)^4 := by
    have h : ((S+1 : ℕ) : ℝ)  ≤  2*(Dv : ℝ) := by exact_mod_cast hS
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) h 4
  have hsource : (578 : ℝ)^S  ≤  (27 : ℝ)^(2*Dv) := by
    calc
      _  ≤  (19683 : ℝ)^S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      _ = (27 : ℝ)^(3*S) := by rw [pow_mul];norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (17 : ℝ)^(2*S+6)*(2 : ℝ)^(S+2)=
      (17 : ℝ)^6*(2 : ℝ)^2*(578 : ℝ)^S := by
    rw [pow_add,pow_mul,pow_add]
    have hh : (578 : ℝ)=(17 : ℝ)^2*2 := by norm_num
    rw [hh,mul_pow]
    ring
  calc
    _  ≤  (2 : ℝ)^4*(1922 : ℝ)^2*(17 : ℝ)^6*(20 : ℝ)^2*(1025 : ℝ)^2*
        (578 : ℝ)^S*((S+1 : ℕ) : ℝ)^4 := by
      unfold baseline
      rw [show 2*(1922 : ℝ)^2*(17 : ℝ)^(2*S+6)*((8*S+20 : ℕ) : ℝ)^2*
        ((1024*S+1025 : ℕ) : ℝ)^2*(2 : ℝ)^(S+2)=
        2*(1922 : ℝ)^2*((17 : ℝ)^(2*S+6)*(2 : ℝ)^(S+2))*
          ((8*S+20 : ℕ) : ℝ)^2*((1024*S+1025 : ℕ) : ℝ)^2 by ring,he]
      have hp : ((8*S+20 : ℕ) : ℝ)^2*((1024*S+1025 : ℕ) : ℝ)^2  ≤ 
          (20 : ℝ)^2*(1025 : ℝ)^2*((S+1 : ℕ) : ℝ)^4 := by
        calc
          _  ≤  ((20 : ℝ)^2*((S+1 : ℕ) : ℝ)^2)*
              ((1025 : ℝ)^2*((S+1 : ℕ) : ℝ)^2) :=
            mul_le_mul hprofile hroot (by positivity) (by positivity)
          _ = _ := by ring
      let c : ℝ := (2 : ℝ)^4*(1922 : ℝ)^2*(17 : ℝ)^6*(578 : ℝ)^S
      have hmul := mul_le_mul_of_nonneg_left hp (show 0  ≤  c by dsimp only [c];positivity)
      convert hmul using 1 <;> dsimp only [c] <;> ring
    _  ≤  (2 : ℝ)^4*(1922 : ℝ)^2*(17 : ℝ)^6*(20 : ℝ)^2*(1025 : ℝ)^2*
        (27 : ℝ)^(2*Dv)*((2 : ℝ)^4*(Dv : ℝ)^4) := by gcongr
    _  ≤  _ := by
      have hc : (2 : ℝ)^4*(2 : ℝ)^4  ≤  (16 : ℝ)^2 := by norm_num
      let z : ℝ := (1922 : ℝ)^2*(17 : ℝ)^6*(20 : ℝ)^2*(1025 : ℝ)^2*
        (27 : ℝ)^(2*Dv)*(Dv : ℝ)^4
      have hz : 0  ≤  z := by dsimp only [z];positivity
      calc
        _ = ((2 : ℝ)^4*(2 : ℝ)^4)*z := by dsimp only [z];ring
        _  ≤  (16 : ℝ)^2*z := mul_le_mul_of_nonneg_right hc hz
        _ = _ := by
          unfold sourceRadiusConstant
          simp only [mul_pow,←pow_mul,Nat.mul_comm Dv 2]
          dsimp only [z]
          ring

/-- The exact original two-source geometric budget. -/
theorem actual_two_source_square_budget (τ : Copy (Fin 1)  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (Dv : ℕ)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) :
    3*(∑i : Copy (Fin 1),(τ i).squares)+2  ≤  2*Dv := by
  have hcard : Fintype.card (Copy (Fin 1))=2 := by simp [Copy]
  calc
    _ = ∑i : Copy (Fin 1),(3*(τ i).squares+1) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑i : Copy (Fin 1),(τ i).toShape.vertexCount :=
      Finset.sum_congr rfl (fun i _=>(hshape i).vertexCount_eq_three_mul_squares_add_one.symm)
    _  ≤  ∑_i : Copy (Fin 1),Dv := Finset.sum_le_sum (fun i _=>hDv i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_id]

theorem actual_two_source_finite_envelope_bound
    (τ : Copy (Fin 1)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hroom : ratio (∑i : Copy (Fin 1),(τ i).squares) E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope (∑i : Copy (Fin 1),(τ i).squares) u.val d)  ≤ 
      (sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 :=
  (finite_envelope_sum_le_two_baseline _ E d hroom).trans
    (twice_baseline_le_original_budget _ Dv (actual_two_source_square_budget τ hshape Dv hDv))

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar

end

/-! ## `mean_energy_profile_sum` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar
open InitialWrapHermite SchurSourcePhysical SourceRecord HorizontalSpaceSupport BoundedProfile

noncomputable local instance meanProfile81CopyDecidableEq : DecidableEq (Copy (Fin 1)) := Classical.decEq _
noncomputable local instance meanProfile81ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy (Fin 1)) B) := Fintype.ofFinite _

/-- The actual uncentered mean family on the SAME fixed own-surplus
terminal layers. All labels and the unique run normalization are retained. -/
noncomputable def actualMeanProfileMass (τ : Copy (Fin 1)  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ) (γ : ℝ)
    (cutoff : Copy (Fin 1)  →  ℕ) (M : ℕ) : ℝ :=
  letI : ∀(l : BoundedNatProfile (Copy (Fin 1)) (terminalLengthHorizon τ u)) (N : ℕ),
      Fintype (FixedTerminalLayer τ l.val 1 u N d m) :=
    fun l N=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape 1 u N d m)
  ∑l : BoundedNatProfile (Copy (Fin 1)) (terminalLengthHorizon τ u),
    ∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l.val 1 u N d m,
        |MeanProfile.fixedTerminalMeanEnergyTerm τ l.val u N d m γ cutoff M T|)/runLabelNormalizer N

private theorem meanProfile81_dimension_split (d u : ℕ) :
    (d : ℝ)^(-(u : ℤ))=((d : ℝ)⁻¹)^u := by
  rw [zpow_neg,zpow_natCast,inv_pow]

/-- Exactly two original sources contribute the profile and root powers.
The uncentered dimension factor is d^-u, including u=0. -/
theorem actualMeanProfileMass_le_envelope
    (τ : Copy (Fin 1)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 1)  →  ℕ) (M : ℕ) :
    actualMeanProfileMass τ hshape u d m D γ cutoff M  ≤ 
      envelope (∑i : Copy (Fin 1),(τ i).squares) u d := by
  let s := ∑i : Copy (Fin 1),(τ i).squares
  have hcard : Fintype.card (Copy (Fin 1))=2 := by simp [Copy]
  have hnatcard : Nat.card (Copy (Fin 1))=2 := by rw [Nat.card_eq_fintype_card,hcard]
  have h1 : Fintype.card (Fin 1)=1 := Fintype.card_fin 1
  have hlen : terminalLengthHorizon τ u=8*s+18+212*u := by
    unfold terminalLengthHorizon
    rw [hcard]
  have hrow : terminalRowHorizon τ u=rowPool s u := by
    unfold terminalRowHorizon
    rw [hlen,hcard]
    unfold rowPool
    omega
  have hrun : terminalRunHorizon τ u=2*s+6+53*u := by
    unfold terminalRunHorizon
    rw [hcard]
  have haddress : terminalAddressPool τ u=
      (rowPool s u+1)^(386*u)*(4*rowPool s u+1)^(1544*u)*(1024*s+1025)^2 := by
    have hbase : 1+(4*(∑i : Copy (Fin 1),(τ i).squares)+2*2)*256=1024*s+1025 := by
      dsimp only [s]
      omega
    unfold terminalAddressPool
    rw [hrow,hnatcard,hbase]
  have h := MeanProfile.all_profiles_mean_energy_inverse_response_normalized_sum_le
    τ hshape u d m D hd hm hcal hγ0 hγ1 cutoff M
  simp only [h1,hcard] at h
  change actualMeanProfileMass τ hshape u d m D γ cutoff M  ≤  _ at h
  rw [hrun,hlen,haddress,meanProfile81_dimension_split] at h
  convert h using 1
  dsimp only [envelope,s]
  push_cast
  ring

/-- The actual finite own-surplus/profile/run family is funded by the
original two-source vertex budget. No centered one-block gain is used. -/
theorem actualMeanProfileMass_finite_sum_le_original_source_budget
    (τ : Copy (Fin 1)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d m D : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 1)  →  ℕ) (M : ℕ)
    (hroom : ratio (∑i : Copy (Fin 1),(τ i).squares) E d  ≤  1/2) :
    (∑u : Fin (E+1),actualMeanProfileMass τ hshape u.val d m D γ cutoff M)  ≤ 
      (sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
  calc
    _  ≤  ∑u : Fin (E+1),envelope (∑i : Copy (Fin 1),(τ i).squares) u.val d :=
      Finset.sum_le_sum (fun u _=>actualMeanProfileMass_le_envelope
        τ hshape u.val d m D hd hm hcal hγ0 hγ1 cutoff M)
    _  ≤  _ := actual_two_source_finite_envelope_bound τ hshape Dv E d hDv hroom

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar

end

/-! ## `supported_terminal_layer` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile
open MultiWalkSource.RawCleanUnitState SourceRecord
variable {J : Type} [Fintype J] {N M d m : ℕ}

noncomputable local instance supported81CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _

/-- The cap is computed directly on the final terminal profile. -/
noncomputable def boundedTerminalOwnSurplusCap (τ : Copy J  →  FramedShape) (M : ℕ) : ℕ :=
  2*((∑i : Copy J,(τ i).squares)+Fintype.card (Copy J)*M+Fintype.card (Copy J))

/-- Common support for the mean and centered families. The centered BLOCK
indicator remains in its summand, rather than in this common carrier. -/
abbrev SupportedBoundedTerminal (τ : Copy J  →  FramedShape) (N M d m : ℕ) :=
  {T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ (fun _=>0) N M //
    CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val  ≠  0}

noncomputable def supportedTerminalState (τ : Copy J  →  FramedShape)
    (T : SupportedBoundedTerminal τ N M d m) : SourceClean.State τ (fun _=>0) N :=
  T.val.val.val

noncomputable def supportedTerminalOwnSurplus (τ : Copy J  →  FramedShape)
    (T : SupportedBoundedTerminal τ N M d m) : ℕ :=
  recordSurplus τ (supportedTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _=>0) (supportedTerminalState τ T)) (Fintype.card J)

theorem pairedSignedMass_ne_zero_reduced_and_mass_ne_zero
    (τ : Copy J  →  FramedShape) (X : SourceClean.State τ (fun _=>0) N)
    (h : CleanResponse.pairedSignedMass (d:=d) (m:=m) τ X  ≠  0) :
    SourceClean.Reduced τ (fun _=>0) X ∧
      pairedRootMass τ X.length (SourceClean.actualRaw τ (fun _=>0) X) d m  ≠  0 := by
  by_cases hr : SourceClean.Reduced τ (fun _=>0) X
  · refine ⟨hr,?_⟩
    simpa only [CleanResponse.pairedSignedMass,hr,ite_true] using h
  · exact False.elim (h (by simp only [CleanResponse.pairedSignedMass,hr,ite_false]))

/-- Nonemptiness comes from the COMPLETE same-raw paired palette. -/
theorem numeric_nonempty_of_pairedRootMass_ne_zero
    (τ : Copy J  →  FramedShape) (X : SourceClean.State τ (fun _=>0) N)
    (h : pairedRootMass τ X.length (SourceClean.actualRaw τ (fun _=>0) X) d m  ≠  0) :
    Nonempty (SourceClean.Numeric τ (fun _=>0) X d m) := by
  by_contra hn
  let : IsEmpty (SourceClean.Numeric τ (fun _=>0) X d m) := ⟨fun Y=>hn ⟨Y⟩⟩
  apply h
  simp only [pairedRootMass,Finset.univ_eq_empty,Finset.sum_empty,zero_mul]

/-- Every field is supplied on the SAME actual zero-unit State. -/
noncomputable def supportedTerminalLayer (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (T : SupportedBoundedTerminal τ N M d m) :
    TerminalLayer τ (Fintype.card J) (supportedTerminalOwnSurplus τ T) N d m := by
  have hs := pairedSignedMass_ne_zero_reduced_and_mass_ne_zero τ
    (supportedTerminalState τ T) T.property
  exact ⟨supportedTerminalState τ T,T.val.val.property,
    numeric_nonempty_of_pairedRootMass_ne_zero τ _ hs.2,hs.1,
    pairedRootMass_ne_zero_no_single_root_component hd τ
      (supportedTerminalState τ T).length
      (SourceClean.actualRaw τ (fun _=>0) (supportedTerminalState τ T)) hs.2,rfl⟩

theorem supportedTerminalLayer_state (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (T : SupportedBoundedTerminal τ N M d m) :
    (supportedTerminalLayer τ hd T).val=supportedTerminalState τ T := rfl

theorem supportedTerminalOwnSurplus_le_cap (τ : Copy J  →  FramedShape)
    (T : SupportedBoundedTerminal τ N M d m) :
    supportedTerminalOwnSurplus τ T  ≤  boundedTerminalOwnSurplusCap τ M := by
  change DimensionMass.pairedRootOwnSurplus τ (supportedTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _=>0) (supportedTerminalState τ T))  ≤  _
  exact DimensionMass.pairedRootOwnSurplus_le_at_length_cap τ
    (supportedTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _=>0) (supportedTerminalState τ T)) M T.val.property

/-- All indices are finite, but the full State and the fixed run index
are retained. This carrier does not assume that arbitrary raw words are small. -/
abbrev TerminalLayerCode (τ : Copy J  →  FramedShape) (E N d m : ℕ) :=
  Σu : Fin (E+1),Σl : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
    FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m

noncomputable def terminalLayerCodeState (τ : Copy J  →  FramedShape)
    {E : ℕ} (Z : TerminalLayerCode τ E N d m) : SourceClean.State τ (fun _=>0) N :=
  Z.2.2.val.val

theorem terminalLayerCode_finite (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (E N d m : ℕ) :
    Finite (TerminalLayerCode τ E N d m) := by
  let (u : Fin (E+1)) (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)) :
      Finite (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
    fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m
  infer_instance

/-- The profile is the terminal's own profile and u is its computed
recordSurplus. Only proof fields are forgotten by the decoder. -/
noncomputable def supportedTerminalCode (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : SupportedBoundedTerminal τ N M d m) :
    TerminalLayerCode τ (boundedTerminalOwnSurplusCap τ M) N d m := by
  let u : Fin (boundedTerminalOwnSurplusCap τ M+1) :=
    ⟨supportedTerminalOwnSurplus τ T,Nat.lt_succ_iff.mpr (supportedTerminalOwnSurplus_le_cap τ T)⟩
  let t : TerminalLayer τ (Fintype.card J) u.val N d m := supportedTerminalLayer τ hd T
  have hc : Fintype.card (Copy J)=2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  exact ⟨u,⟨⟨t.val.length,terminalLayer_length_le τ hshape (Fintype.card J)
    u.val N d m hc t⟩,⟨t,rfl⟩⟩⟩

theorem supportedTerminalCode_state (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : SupportedBoundedTerminal τ N M d m) :
    terminalLayerCodeState τ (supportedTerminalCode τ hd hshape T)=supportedTerminalState τ T := rfl

theorem supportedTerminalCode_surplus (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : SupportedBoundedTerminal τ N M d m) :
    (supportedTerminalCode τ hd hshape T).1.val=supportedTerminalOwnSurplus τ T := rfl

theorem supportedTerminalCode_profile (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : SupportedBoundedTerminal τ N M d m) :
    (supportedTerminalCode τ hd hshape T).2.1.val=(supportedTerminalState τ T).length := rfl

theorem supportedTerminalCode_injective (τ : Copy J  →  FramedShape) (hd : d  ≠  0)
    (hshape : ∀i,ProperHorizontalShape (τ i)) :
    Function.Injective (supportedTerminalCode (N:=N) (M:=M) (d:=d) (m:=m) τ hd hshape) := by
  intro T U h
  have hs := congrArg (terminalLayerCodeState τ) h
  change supportedTerminalState τ T=supportedTerminalState τ U at hs
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hs

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal

end
