import graph.offdiag.schur.scalar.weighted_profile_count
import graph.offdiag.schur.scalar.supported_terminal_family
import graph.offdiag.schur.source.fixed_profile_inverse_bound
import graph.offdiag.schur.source.ordinary_source_budget

/-! The actual mixed NONE palette and COMPLETE signed inverse box are
bounded together. Profile completion is canceled first; only then are
addresses, all original sectors, and genuine terminal profiles summed. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Profile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource MultiWalkSource.RawCleanUnitState FiniteUniformAverage MPInverse
open ScalarSourceRecord SourceClean SourceClean.ResponseBoxes BoundedProfile
open SourceScalar.TerminalSupport
variable {I : Type} [Fintype I]

noncomputable local instance scalarProfile87ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile I B) := Fintype.ofFinite _

private noncomputable def scalarFixedMarked (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (T : ScalarFixedTerminalLayer τ l s q v N d m) :
    MarkedGapTerminal (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) N :=
  ⟨T.val.val,T.val.property.1⟩

noncomputable def scalarFixedInverseBox (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (γ : ℝ) (cutoff : I → ℕ) (M : ℕ)
    (T : ScalarFixedTerminalLayer τ l s q v N d m) : ℝ :=
  terminalSourceResponseBox (d:=d) (m:=m) τ s (scalarFixedMarked τ l s q v N d m T)
    (fun b=>mpInversePolynomial γ (cutoff b)) M (gramFiniteFeatureScale d*γ)

private theorem abs_sum_instance_transport {X : Type} {FX GX : Fintype X}
    (f : X → ℝ) (C : ℝ) (h : |∑x∈@Finset.univ X FX,f x|  ≤  C) :
    |∑x∈@Finset.univ X GX,f x|  ≤  C := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

/-- The entire ordinary polynomial box is evaluated before absolute value.
Its physical exponent is exactly sum(l), including all inactive sectors. -/
theorem scalarFixedInverseBox_abs_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) (T : ScalarFixedTerminalLayer τ l s q v N d m) :
    |scalarFixedInverseBox τ l s q v N d m γ cutoff M T|  ≤ 
      ((Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹)^(∑b : I,l b)*
        ((1922 : ℝ)^Fintype.card I*(17 : ℝ)^N) := by
  let Z:=scalarFixedMarked τ l s q v N d m T
  have he (b : I) (f : Fin N → Fin (M+1)) :
      incidentMode Z.val.source Z.val.target Z.val.length b (fun i=>(f i).val)=
        sourceFullLengthProfile τ s Z (fun i=>(f i).val) b := by
    rw [incidentMode_eq_full_sum Z.val.source Z.val.target Z.val.length b
      (fun i : Fin N=>(f i).val)]
    rfl
  have h:=gramIndependentGapWeightSeries_inverse_clean_box_abs_le hd hm hcal hγ0 hγ1
    Z.val.source Z.val.target Z.val.length cutoff M
  have hEq : scalarFixedInverseBox τ l s q v N d m γ cutoff M T=
      ∑f : Fin N → Fin (M+1),(gramFiniteFeatureScale d*γ)^(∑i : Fin N,(f i).val)*
        ∏b : I,mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff b))
          (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode Z.val.source Z.val.target Z.val.length b (fun i=>(f i).val))) := by
    unfold scalarFixedInverseBox terminalSourceResponseBox ordinarySourceResponseProduct
    apply Finset.sum_congr rfl
    intro f hf
    refine congrArg₂ (· * ·) rfl ?_
    apply Finset.prod_congr rfl
    intro b hb
    rw [he b f]
  have hL : Z.val.length=l:=T.property
  rw [hEq]
  apply abs_sum_instance_transport
  simpa only [hL,Fintype.card_fin] using h

/-- SAME actual raw, palette and own-excess exponent; the run bound is
applied to this terminal rather than to an inherited pre-strip state. -/
theorem scalarFixedInverseTerm_abs_le_weight (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v N d m : ℕ)
    (hcopies : Fintype.card I=2*q) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) (T : ScalarFixedTerminalLayer τ l s q v N d m) :
    |scalarFixedInverseTerm τ l s q v N d m γ cutoff M T|  ≤ 
      ((d : ℝ)^((q : ℤ)-(v : ℤ))*(1922 : ℝ)^Fintype.card I*
        (17 : ℝ)^scalarTerminalRunHorizon τ v)*
          scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ (gramFiniteFeatureScale d) T := by
  let R:=Nat.card (Quotient (rowSetoid τ T.val.val.length s (actualRaw τ s T.val.val)))
  let F:=∑b : I,l b
  let r:=Real.sqrt (gramFiniteFeatureScale d*γ)
  let A:=(d : ℝ)^((q : ℤ)-(v : ℤ))
  have hγ : 0  ≤  γ/2 := by linarith
  have hA : 0  ≤  A:=zpow_nonneg (Nat.cast_nonneg d) _
  have hweight : 0  ≤  scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ (gramFiniteFeatureScale d) T := by
    rw [scalarFixedTerminal_weight_eq]
    exact div_nonneg (pow_nonneg hγ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hmass:=scalarTerminalLayer_none_signedMass_le τ s hshape q v hcopies T.val (by omega : 0 < d) hcal
  have hbox:=scalarFixedInverseBox_abs_le τ l s q v N d m hd hm hcal hγ0 hγ1 cutoff M T
  have hN:=scalarTerminalLayer_runs_le τ s hshape q v N d m hcopies T.val
  have h17 : (17 : ℝ)^N  ≤  (17 : ℝ)^scalarTerminalRunHorizon τ v :=
    pow_le_pow_right₀ (by norm_num) hN
  change |signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)*
    scalarFixedInverseBox τ l s q v N d m γ cutoff M T|  ≤  _
  rw [abs_mul]
  calc
    _  ≤  ((γ/2)^R*A)*(r⁻¹^F*((1922 : ℝ)^Fintype.card I*(17 : ℝ)^N)) :=
      mul_le_mul hmass hbox (abs_nonneg _) (mul_nonneg (pow_nonneg hγ _) hA)
    _=(A*(1922 : ℝ)^Fintype.card I*(17 : ℝ)^N)*
        scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ (gramFiniteFeatureScale d) T := by
      rw [scalarFixedTerminal_weight_eq,inv_pow]
      dsimp only [R,F,r,A]
      ring
    _  ≤  _:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h17 (mul_nonneg hA (by positivity))) hweight

/-- The per-profile completion cancels BEFORE this normalized all-N sum.
No factor for the run horizon or either finite polynomial cutoff appears. -/
theorem scalarFixed_inverse_response_normalized_sum_le
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m D : ℕ)
    (hcopies : Fintype.card I=2*q) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) :
    letI : ∀N,Fintype (ScalarFixedTerminalLayer τ l s q v N d m) :=
      fun N=>@Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l s hshape q v N d m)
    (∑N∈Finset.range (D+1),(∑T : ScalarFixedTerminalLayer τ l s q v N d m,
      |scalarFixedInverseTerm τ l s q v N d m γ cutoff M T|)/SourceRecord.runLabelNormalizer N)  ≤ 
      (d : ℝ)^((q : ℤ)-(v : ℤ))*(1922 : ℝ)^Fintype.card I*
        (17 : ℝ)^scalarTerminalRunHorizon τ v*(scalarRootRecordPool τ l s (1116*v) : ℝ)*
          Real.sqrt ((8 : ℝ)^(33*v)/(gramFiniteFeatureScale d)^(∑b : I,l b)) := by
  let (N : ℕ) : Fintype (ScalarFixedTerminalLayer τ l s q v N d m) :=
    @Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l s hshape q v N d m)
  let A:=(d : ℝ)^((q : ℤ)-(v : ℤ))*(1922 : ℝ)^Fintype.card I*
    (17 : ℝ)^scalarTerminalRunHorizon τ v
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have ha : 0 < gramFiniteFeatureScale d:=gramFiniteFeatureScale_pos (by omega : 1 < d)
  have hcount:=scalarFixedTerminalLayer_aspect_physical_normalized_sum_le
    τ l s hshape q v d m D hcopies γ (gramFiniteFeatureScale d) hγ0 hγ1 ha
  calc
    _  ≤  ∑N∈Finset.range (D+1),A*((∑T : ScalarFixedTerminalLayer τ l s q v N d m,
        scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ (gramFiniteFeatureScale d) T)/
          SourceRecord.runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (SourceRecord.runLabelNormalizer_pos N)).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun T _=>scalarFixedInverseTerm_abs_le_weight
        τ l s hshape q v N d m hcopies hd hm hcal hγ0 hγ1 cutoff M T)
    _=A*(∑N∈Finset.range (D+1),(∑T : ScalarFixedTerminalLayer τ l s q v N d m,
        scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ (gramFiniteFeatureScale d) T)/
          SourceRecord.runLabelNormalizer N) := by rw [Finset.mul_sum]
    _  ≤  A*((scalarRootRecordPool τ l s (1116*v) : ℝ)*
        Real.sqrt ((8 : ℝ)^(33*v)/(gramFiniteFeatureScale d)^(∑b : I,l b))) :=
      mul_le_mul_of_nonneg_left hcount hA
    _=_ := by dsimp only [A];ring

/-- This bound is used only after the profile-local weighted cancellation. -/
theorem scalarRootRecordPool_le_terminal_single_base (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (v : ℕ)
    (hl : (∑b : I,l b)  ≤  scalarTerminalLengthHorizon τ v) :
    scalarRootRecordPool τ l s (1116*v)  ≤ 
      (4*scalarTerminalRowHorizon τ v+1)^(5580*v)*(2*Fintype.card I+1)^Fintype.card I := by
  have hR : Nat.card (Row τ l)  ≤  scalarTerminalRowHorizon τ v := by
    rw [schurPhysicalRow_card]
    unfold scalarTerminalRowHorizon
    omega
  have h:=scalarRootRecordPool_le_single_address_base τ l s hshape (1116*v)
  have he : 5*(1116*v)=5580*v := by omega
  rw [he,Nat.card_eq_fintype_card (α:=I)] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

private theorem scalarLengthProfiles_card_le (τ : I → FramedShape) (v : ℕ) :
    Nat.card (BoundedNatProfile I (scalarTerminalLengthHorizon τ v))  ≤ 
      (Fintype.card I+scalarTerminalLengthHorizon τ v)^Fintype.card I := by
  apply (boundedNatProfile_card_le_choose I (scalarTerminalLengthHorizon τ v)).trans
  have hs : Fintype.card I+scalarTerminalLengthHorizon τ v-scalarTerminalLengthHorizon τ v=
      Fintype.card I := by omega
  rw [←Nat.choose_symm (by omega : scalarTerminalLengthHorizon τ v  ≤ 
    Fintype.card I+scalarTerminalLengthHorizon τ v),hs]
  exact Nat.choose_le_pow _ _

/-- The finite-feature reserve is three times OWN v, not a cutoff cost. -/
theorem scalar_profile_aspect_sqrt_le (τ : I → FramedShape) (v d : ℕ) (hd : 2000  ≤  d)
    (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v)) :
    Real.sqrt ((8 : ℝ)^(33*v)/(gramFiniteFeatureScale d)^(∑b : I,l.val b))  ≤ 
      (8 : ℝ)^(33*v)*(2 : ℝ)^((∑b : I,(τ b).squares)+Fintype.card I+3*v) := by
  let S:=∑b : I,(τ b).squares
  let j:=Fintype.card I
  let B:=(8 : ℝ)^(33*v)*(2 : ℝ)^(S+j+3*v)
  have hF : (∑b : I,l.val b)  ≤  8*S+9*j+212*(3*v) := by
    have h:=l.property
    change (∑b : I,l.val b)  ≤  8*S+9*j+612*v at h
    omega
  have hf:=sourceFiniteFeature_inverse_profile_le d S j (3*v) (∑b : I,l.val b) hd hF
  have hfeature : gramFiniteFeatureScale d=1-1/(d : ℝ) := by
    unfold gramFiniteFeatureScale
    rw [one_div]
  have hx : (8 : ℝ)^(33*v)/(gramFiniteFeatureScale d)^(∑b : I,l.val b)  ≤  B := by
    rw [hfeature]
    calc
      _=(8 : ℝ)^(33*v)*(1/(1-1/(d : ℝ))^(∑b : I,l.val b)) := by ring
      _  ≤  _:=mul_le_mul_of_nonneg_left hf (by positivity)
  have h8 : (1 : ℝ)  ≤  (8 : ℝ)^(33*v):=one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ)  ≤  (2 : ℝ)^(S+j+3*v):=one_le_pow₀ (by norm_num)
  have hB : 1  ≤  B := by dsimp only [B];nlinarith [mul_nonneg (sub_nonneg.mpr h8) (sub_nonneg.mpr h2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by change 0  ≤  B;linarith,?_⟩
  change (8 : ℝ)^(33*v)/(gramFiniteFeatureScale d)^(∑b : I,l.val b)  ≤  B^2
  exact hx.trans (by nlinarith)

private theorem scalarSectorChoices_le_original_baseline (S j : ℕ) :
    (2 : ℝ)^j*((2*j+1 : ℕ) : ℝ)^j  ≤  ((1024*S+512*j+1 : ℕ) : ℝ)^j := by
  by_cases hj : j=0
  · norm_num [hj]
  · have hjpos : 0 < j:=Nat.pos_of_ne_zero hj
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2*(2*j+1)  ≤  1024*S+512*j+1 by omega)

/-- All original sectors are retained in scalarOwnProfileInverseMass.
Their cardinal factor is funded only here, after each COMPLETE signed
palette and ordinary box, profile completion, and unique run normalization. -/
theorem scalarOwnProfileInverseMass_le_scalar_formula
    (τ : I → FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m D : ℕ)
    (hcopies : Fintype.card I=2*q) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I → ℕ) (M : ℕ) :
    scalarOwnProfileInverseMass τ hshape q v d m D γ cutoff M  ≤ 
      (d : ℝ)^((q : ℤ)-(v : ℤ))*(1922 : ℝ)^Fintype.card I*
        (17 : ℝ)^(2*(∑b : I,(τ b).squares)+3*Fintype.card I+153*v)*
        (((8*(∑b : I,(τ b).squares)+10*Fintype.card I+612*v : ℕ) : ℝ))^Fintype.card I*
        (((4*(9*(∑b : I,(τ b).squares)+10*Fintype.card I+612*v)+1 : ℕ) : ℝ))^(5580*v)*
        (((1024*(∑b : I,(τ b).squares)+512*Fintype.card I+1 : ℕ) : ℝ))^Fintype.card I*
        (8 : ℝ)^(33*v)*(2 : ℝ)^((∑b : I,(τ b).squares)+Fintype.card I+3*v) := by
  let (s : I → Fin 2) (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v)) (N : ℕ) :
      Fintype (ScalarFixedTerminalLayer τ l.val s q v N d m) :=
    @Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l.val s hshape q v N d m)
  let S:=∑b : I,(τ b).squares
  let j:=Fintype.card I
  let A:=(d : ℝ)^((q : ℤ)-(v : ℤ))*(1922 : ℝ)^j*(17 : ℝ)^scalarTerminalRunHorizon τ v
  let K:=((4*scalarTerminalRowHorizon τ v+1 : ℕ) : ℝ)^(5580*v)
  let J:=((2*j+1 : ℕ) : ℝ)^j
  let B:=(8 : ℝ)^(33*v)*(2 : ℝ)^(S+j+3*v)
  let P:=((j+scalarTerminalLengthHorizon τ v : ℕ) : ℝ)^j
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hK : 0  ≤  K := by dsimp only [K];positivity
  have hJ : 0  ≤  J := by dsimp only [J];positivity
  have hB : 0  ≤  B := by dsimp only [B];positivity
  have hP : 0  ≤  P := by dsimp only [P];positivity
  have hcard : (Nat.card (BoundedNatProfile I (scalarTerminalLengthHorizon τ v)) : ℝ)  ≤  P := by
    dsimp only [P,j]
    exact_mod_cast scalarLengthProfiles_card_le τ v
  have hsector : (Nat.card (I → Fin 2) : ℝ)=(2 : ℝ)^j := by
    have hn : Nat.card (I → Fin 2)=2^Fintype.card I := by
      rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
    dsimp only [j]
    exact_mod_cast hn
  have hbound : scalarOwnProfileInverseMass τ hshape q v d m D γ cutoff M  ≤ 
      (2 : ℝ)^j*P*(A*K*J*B) := by
    unfold scalarOwnProfileInverseMass
    calc
      _  ≤  ∑_s : I → Fin 2,∑_l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v),A*K*J*B := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro l hl
        apply (scalarFixed_inverse_response_normalized_sum_le
          τ l.val s hshape q v d m D hcopies hd hm hcal hγ0 hγ1 cutoff M).trans
        have hc : (scalarRootRecordPool τ l.val s (1116*v) : ℝ)  ≤  K*J := by
          dsimp only [K,J,j]
          exact_mod_cast scalarRootRecordPool_le_terminal_single_base τ l.val s hshape v l.property
        have hf:=scalar_profile_aspect_sqrt_le τ v d hd l
        have hh:=mul_le_mul (mul_le_mul_of_nonneg_left hc hA) hf (Real.sqrt_nonneg _)
          (mul_nonneg hA (mul_nonneg hK hJ))
        convert hh using 1
        dsimp only [A,K,J,B,S,j]
        ring
      _=(Nat.card (I → Fin 2) : ℝ)*
          ((Nat.card (BoundedNatProfile I (scalarTerminalLengthHorizon τ v)) : ℝ)*(A*K*J*B)) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      _  ≤  (2 : ℝ)^j*(P*(A*K*J*B)) := by
        rw [hsector]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _=_ := by ring
  have hchoices:=scalarSectorChoices_le_original_baseline S j
  have hscale : (2 : ℝ)^j*P*(A*K*J*B)=
      (A*P*K*B)*((2 : ℝ)^j*J) := by ring
  have hfinal:=hbound.trans (hscale.le.trans
    (mul_le_mul_of_nonneg_left hchoices (mul_nonneg (mul_nonneg (mul_nonneg hA hP) hK) hB)))
  have hprof : j+scalarTerminalLengthHorizon τ v=8*S+10*j+612*v := by
    dsimp only [scalarTerminalLengthHorizon,S,j]
    omega
  have hrow : scalarTerminalRowHorizon τ v=9*S+10*j+612*v := by
    dsimp only [scalarTerminalRowHorizon,scalarTerminalLengthHorizon,S,j]
    omega
  have hrun : scalarTerminalRunHorizon τ v=2*S+3*j+153*v := rfl
  dsimp only [A,K,J,B,P] at hfinal
  rw [hprof,hrow,hrun] at hfinal
  convert hfinal using 1
  dsimp only [S,j]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Profile
