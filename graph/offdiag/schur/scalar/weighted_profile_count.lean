import graph.offdiag.schur.scalar.terminal_normalized_count
import graph.offdiag.schur.source.terminal
import graph.offdiag.schur.component.dimension_mass
import graph.offdiag.schur.source.physical_funding

/-!
# Weighted profile count

This module collects the following parts, each in its own section:

- `none_palette_mass`: The actual NONE root weight is one in every original sector. The complete palette, including coincident numerical classes and inactive zero-slot circles, keeps its original common Gaussian normalizati
- `weighted_profile_count`: Completion is kept at the actual row count of EACH original profile. The actual aspect/response factor funds it before any address coarsening or sum over lengths, sectors, or run indices.
-/

/-! ## `none_palette_mass` -/

section

/-! The actual NONE root weight is one in every original sector. The
complete palette, including coincident numerical classes and inactive
zero-slot circles, keeps its original common Gaussian normalization. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport GramRankOne
variable {I : Type} [Fintype I] {d m N : ℕ}

/-- No tracefree support condition is introduced in the NONE channel. -/
theorem actualSignedRootMass_none_eq_card (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) :
    Stationary.actualSignedRootMass (d:=d) (m:=m) τ l s P (fun _=>none)=
      (Nat.card (GeneratedLabels τ l s P d m) : ℝ)*
        (d : ℝ)⁻¹^(2*Nat.card (Row τ l)) := by
  simp only [Stationary.actualSignedRootMass,schurSourceProjectedRootWeight,
    Finset.prod_const_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,←Nat.card_eq_fintype_card]

theorem actualSignedRootMass_none_nonneg (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) :
    0  ≤  Stationary.actualSignedRootMass (d:=d) (m:=m) τ l s P (fun _=>none) := by
  rw [actualSignedRootMass_none_eq_card]
  positivity

/-- The real palette cardinality, not a projector-component surrogate,
supplies exactly d to the negative mixed physical deficit. -/
theorem actualSignedRootMass_none_abs_le_dimension (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    |Stationary.actualSignedRootMass (d:=d) (m:=m) τ l s P (fun _=>none)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ l s P)))*
        (d : ℝ)^(-mixedRawDimensionDeficit τ l s P) := by
  rw [abs_of_nonneg (actualSignedRootMass_none_nonneg τ l s P),
    actualSignedRootMass_none_eq_card]
  let E:=Nat.card (Row τ l)
  let R:=Nat.card (Quotient (rowSetoid τ l s P))
  let C:=Nat.card (Quotient (circleSetoid τ l s P))
  have hc : (Nat.card (GeneratedLabels τ l s P d m) : ℝ)  ≤  (m : ℝ)^R*(d : ℝ)^C := by
    exact_mod_cast generatedLabels_card_le_class_powers (d:=d) (m:=m) τ l s P
  have he:=VerticalRootPairGramWick.normalizedGeneratedColorWeight_aspect E R C d m hd hcal
  have hδ : 1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))=
      -mixedRawDimensionDeficit τ l s P := by
    dsimp only [E,R,C,mixedRawDimensionDeficit]
    ring
  rw [hδ] at he
  exact (mul_le_mul_of_nonneg_right hc
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (2*E))).trans_eq he

theorem scalarSignedMass_none_eq_card_of_reduced (τ : I → FramedShape) (s : I → Fin 2)
    (X : SourceClean.State τ s N) (hX : SourceClean.Reduced τ s X) :
    SourceClean.signedMass (d:=d) (m:=m) τ s X (fun _=>none)=
      (Nat.card (SourceClean.Numeric τ s X d m) : ℝ)*
        (d : ℝ)⁻¹^(2*Nat.card (Row τ X.length)) := by
  rw [SourceClean.signedMass_eq_actual_of_reduced τ s X hX,
    actualSignedRootMass_none_eq_card]

/-- The exponent uses the SAME terminal's actual deficit and OWN excess.
No no-single-root or component-centering selector is assumed. -/
theorem scalarTerminalLayer_none_signedMass_le (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v : ℕ)
    (hcopies : Fintype.card I=2*q) (T : ScalarTerminalLayer τ s q v N d m)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    |SourceClean.signedMass (d:=d) (m:=m) τ s T.val (fun _=>none)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.length s
        (SourceClean.actualRaw τ s T.val))))*(d : ℝ)^((q : ℤ)-(v : ℤ)) := by
  obtain ⟨Y⟩:=T.property.2.1
  have hv:=scalarOwnExcess_spec τ T.val.length s (SourceClean.actualRaw τ s T.val)
    Y hshape q hcopies
  rw [T.property.2.2.2] at hv
  have he : -mixedRawDimensionDeficit τ T.val.length s (SourceClean.actualRaw τ s T.val)=
      (q : ℤ)-(v : ℤ) := by omega
  rw [SourceClean.signedMass_eq_actual_of_reduced τ s T.val T.property.2.2.1]
  simpa only [he] using actualSignedRootMass_none_abs_le_dimension
    τ T.val.length s (SourceClean.actualRaw τ s T.val) hd hcal

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end

/-! ## `weighted_profile_count` -/

section

/-! Completion is kept at the actual row count of EACH original profile.
The actual aspect/response factor funds it before any address coarsening
or sum over lengths, sectors, or run indices. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

noncomputable local instance scalarWeighted87RawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v d m : ℕ) :
    Fintype (ScalarReducedRawLayer τ l s q v d m) := Fintype.ofFinite _

noncomputable def scalarProfileCompletionFactor (τ : I → FramedShape) (l : I → ℕ) : ℝ :=
  (2 : ℝ)^(Nat.card (Row τ l)/2)

omit [Fintype I] in
theorem scalarProfileCompletionFactor_pos (τ : I → FramedShape) (l : I → ℕ) :
    0 < scalarProfileCompletionFactor τ l := by
  unfold scalarProfileCompletionFactor
  positivity

private theorem scalarProfileCompletionFactor_sq_le (τ : I → FramedShape) (l : I → ℕ) :
    (scalarProfileCompletionFactor τ l)^2  ≤ 
      (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I) := by
  unfold scalarProfileCompletionFactor
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  2)
  have h:=Nat.mod_add_div (Nat.card (Row τ l)) 2
  rw [schurPhysicalRow_card] at h ⊢
  omega

noncomputable def scalarAspectPhysicalWeight (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v d m : ℕ) (γ a : ℝ)
    (P : ScalarReducedRawLayer τ l s q v d m) : ℝ :=
  (γ/2)^(Nat.card (Quotient (rowSetoid τ l s P.val.val)))/
    (Real.sqrt (a*γ))^(∑b : I,l b)

/-- Both selectors and the numerical witness belong to this SAME raw. -/
theorem scalarRaw_rows_and_continuation (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (P : ScalarReducedRawLayer τ l s q v d m) :
    NoSingletonPhysicalRows τ l s P.val.val ∧
      quotientContinuationCost (rowSetoid τ l s P.val.val)  ≤  31*v := by
  obtain ⟨Y⟩:=P.val.property.1
  have hr:=(Stationary.GeneratedLabels.common_reduced_domain τ l s P.val.val Y hshape
    P.val.property.2.1 P.val.property.2.2).1
  have hc:=Stationary.GeneratedLabels.common_reduced_continuation_le τ l s P.val.val Y hshape
    P.val.property.2.1 P.val.property.2.2 q hcopies
  have hv:=scalarOwnExcess_spec τ l s P.val.val Y hshape q hcopies
  change (((mixedRawDimensionDeficit τ l s P.val.val+(q : ℤ)).toNat : ℕ) : ℤ)=
    mixedRawDimensionDeficit τ l s P.val.val+(q : ℤ) at hv
  rw [P.property] at hv
  have hC : (0 : ℤ)  ≤  quotientContinuationCost (circleSetoid τ l s P.val.val) := by
    exact_mod_cast Nat.zero_le _
  have hk : (quotientContinuationCost (rowSetoid τ l s P.val.val) : ℤ)  ≤  31*(v : ℤ) := by
    omega
  exact ⟨hr,by exact_mod_cast hk⟩

/-- Squared parity funding is valid before replacing the per-record
completion by its larger actual-profile completion. No maximal length is used. -/
theorem scalarAspectPhysical_completion_sq_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a)
    (P : ScalarReducedRawLayer τ l s q v d m) :
    (scalarProfileCompletionFactor τ l*scalarAspectPhysicalWeight τ l s q v d m γ a P)^2  ≤ 
      (8 : ℝ)^(33*v)/a^(∑b : I,l b) := by
  obtain ⟨hrows,hk⟩:=scalarRaw_rows_and_continuation τ l s hshape q v d m hcopies P
  have hγ : 0 < γ := by linarith
  have hW : 0  ≤  a*γ := (mul_pos ha hγ).le
  let F:=∑b : I,l b
  let R:=Nat.card (Quotient (rowSetoid τ l s P.val.val))
  have hroot : ((Real.sqrt (a*γ))^F)^2=(a*γ)^F := by
    rw [←pow_mul,Nat.mul_comm F 2,pow_mul,Real.sq_sqrt hW]
  have haspect : ((γ/2)^R)^2=(γ/2)^(2*R) := by
    rw [←pow_mul,Nat.mul_comm R 2]
  have hfund:=sourcePhysicalAspect_source_response_le_excess τ l s P.val.val hrows (3*v)
    (by omega : quotientContinuationCost (rowSetoid τ l s P.val.val)  ≤  11*(3*v))
    γ a hγ0 hγ1 ha
  have he : 11*(3*v)=33*v := by omega
  rw [he] at hfund
  calc
    _=((scalarProfileCompletionFactor τ l)^2*(γ/2)^(2*R))/(a*γ)^F := by
      change (scalarProfileCompletionFactor τ l*((γ/2)^R/(Real.sqrt (a*γ))^F))^2=_
      rw [←mul_div_assoc,div_pow,mul_pow,haspect,hroot]
    _  ≤  ((2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*R))/(a*γ)^F :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scalarProfileCompletionFactor_sq_le τ l)
          (pow_nonneg (by linarith : 0  ≤  γ/2) _)) (pow_nonneg hW _)
    _  ≤  _ := hfund

theorem scalarAspectPhysical_completion_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a)
    (P : ScalarReducedRawLayer τ l s q v d m) :
    scalarProfileCompletionFactor τ l*scalarAspectPhysicalWeight τ l s q v d m γ a P  ≤ 
      Real.sqrt ((8 : ℝ)^(33*v)/a^(∑b : I,l b)) := by
  have h:=scalarAspectPhysical_completion_sq_le τ l s hshape q v d m hcopies γ a hγ0 hγ1 ha P
  have hT : 0  ≤  (8 : ℝ)^(33*v)/a^(∑b : I,l b) := by positivity
  have hs:=Real.sq_sqrt hT
  have hp:=Real.sqrt_nonneg ((8 : ℝ)^(33*v)/a^(∑b : I,l b))
  nlinarith

/-- The honest fixed-profile raw count is used only after its completion
has been physically funded. The earlier record-dependent completion remains
available in the strict record-fiber theorem. -/
theorem scalarReducedRaw_aspect_physical_sum_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    (∑P : ScalarReducedRawLayer τ l s q v d m,scalarAspectPhysicalWeight τ l s q v d m γ a P)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*
        Real.sqrt ((8 : ℝ)^(33*v)/a^(∑b : I,l b)) := by
  let C:=scalarProfileCompletionFactor τ l
  let U:=Real.sqrt ((8 : ℝ)^(33*v)/a^(∑b : I,l b))
  have hC : 0 < C:=scalarProfileCompletionFactor_pos τ l
  have hU : 0  ≤  U:=Real.sqrt_nonneg _
  have hcount : (Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*C := by
    have h:=scalarReducedRaw_card_le τ l s hshape q v d m hcopies
    change (Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*(2 : ℝ)^(Nat.card (Row τ l)/2)
    exact_mod_cast h
  have hpoint (P : ScalarReducedRawLayer τ l s q v d m) :
      scalarAspectPhysicalWeight τ l s q v d m γ a P  ≤  U/C := by
    apply (le_div_iff₀ hC).mpr
    simpa only [C,U,mul_comm] using
      scalarAspectPhysical_completion_le τ l s hshape q v d m hcopies γ a hγ0 hγ1 ha P
  calc
    _  ≤  ∑_P : ScalarReducedRawLayer τ l s q v d m,U/C := Finset.sum_le_sum (fun P _=>hpoint P)
    _=(Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ)*(U/C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    _  ≤  ((scalarRootRecordPool τ l s (1116*v) : ℝ)*C)*(U/C) :=
      mul_le_mul_of_nonneg_right hcount (div_nonneg hU hC.le)
    _=_ := by field_simp [hC.ne'];ring

noncomputable def scalarFixedTerminalAspectPhysicalWeight (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (γ a : ℝ)
    (T : ScalarFixedTerminalLayer τ l s q v N d m) : ℝ :=
  scalarAspectPhysicalWeight τ l s q v d m γ a (scalarFixedTerminalRaw τ l s q v N d m T)

theorem scalarFixedTerminal_weight_eq (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (γ a : ℝ)
    (T : ScalarFixedTerminalLayer τ l s q v N d m) :
    scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ a T=
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.length s
        (SourceClean.actualRaw τ s T.val.val))))/(Real.sqrt (a*γ))^(∑b : I,l b) := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

/-- Unique all-label normalization cancels once over every run index.
There is no factor for the number of run indices or polynomial cutoffs. -/
theorem scalarFixedTerminalLayer_aspect_physical_normalized_sum_le
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m D : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    letI : ∀N,Fintype (ScalarFixedTerminalLayer τ l s q v N d m) :=
      fun N=>@Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l s hshape q v N d m)
    (∑N∈Finset.range (D+1),
      (∑T : ScalarFixedTerminalLayer τ l s q v N d m,
        scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ a T)/SourceRecord.runLabelNormalizer N)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*
        Real.sqrt ((8 : ℝ)^(33*v)/a^(∑b : I,l b)) := by
  let (N : ℕ) : Fintype (ScalarFixedTerminalLayer τ l s q v N d m) :=
    @Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l s hshape q v N d m)
  let C:=scalarProfileCompletionFactor τ l
  let U:=Real.sqrt ((8 : ℝ)^(33*v)/a^(∑b : I,l b))
  have hC : 0 < C:=scalarProfileCompletionFactor_pos τ l
  have hU : 0  ≤  U:=Real.sqrt_nonneg _
  have hpoint (N : ℕ) (T : ScalarFixedTerminalLayer τ l s q v N d m) :
      scalarFixedTerminalAspectPhysicalWeight τ l s q v N d m γ a T  ≤  U/C := by
    apply (le_div_iff₀ hC).mpr
    simpa only [C,U,scalarFixedTerminalAspectPhysicalWeight,mul_comm] using
      scalarAspectPhysical_completion_le τ l s hshape q v d m hcopies γ a hγ0 hγ1 ha
        (scalarFixedTerminalRaw τ l s q v N d m T)
  have hcount : (Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*C := by
    have h:=scalarReducedRaw_card_le τ l s hshape q v d m hcopies
    change (Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ)  ≤ 
      (scalarRootRecordPool τ l s (1116*v) : ℝ)*(2 : ℝ)^(Nat.card (Row τ l)/2)
    exact_mod_cast h
  calc
    _  ≤  ∑N∈Finset.range (D+1),
        (U/C)*((Nat.card (ScalarFixedTerminalLayer τ l s q v N d m) : ℝ)/SourceRecord.runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (SourceRecord.runLabelNormalizer_pos N)).mpr
      calc
        _  ≤  ∑_T : ScalarFixedTerminalLayer τ l s q v N d m,U/C :=
          Finset.sum_le_sum (fun T _=>hpoint N T)
        _=_ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
          ring
    _=(U/C)*∑N∈Finset.range (D+1),
        (Nat.card (ScalarFixedTerminalLayer τ l s q v N d m) : ℝ)/SourceRecord.runLabelNormalizer N := by
      rw [Finset.mul_sum]
    _  ≤  (U/C)*(Nat.card (ScalarReducedRawLayer τ l s q v d m) : ℝ) :=
      mul_le_mul_of_nonneg_left (scalarFixedTerminalLayer_normalized_sum_le_raw
        τ l s hshape q v d m D) (div_nonneg hU hC.le)
    _  ≤  (U/C)*((scalarRootRecordPool τ l s (1116*v) : ℝ)*C) :=
      mul_le_mul_of_nonneg_left hcount (div_nonneg hU hC.le)
    _=_ := by field_simp [hC.ne'];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end
