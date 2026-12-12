import graph.offdiag.schur.source.terminal
import graph.offdiag.schur.source.physical_funding

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance sourceWeighted79RawFintype (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u d m : ℕ) : Fintype (CenteredReducedRaw τ l q u d m) := Fintype.ofFinite _

/-- The completion stays at the ACTUAL physical row count of this profile. -/
noncomputable def profileCompletionFactor (τ : I  →  FramedShape) (l : I  →  ℕ) : ℝ :=
  (2 : ℝ)^(Nat.card (Row τ l)/2)

omit [Fintype I] in
theorem profileCompletionFactor_pos (τ : I  →  FramedShape) (l : I  →  ℕ) :
    0 < profileCompletionFactor τ l := by
  unfold profileCompletionFactor
  positivity

private theorem profileCompletionFactor_sq_le (τ : I  →  FramedShape) (l : I  →  ℕ) :
    (profileCompletionFactor τ l)^2  ≤ 
      (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I) := by
  unfold profileCompletionFactor
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  2)
  have h := Nat.mod_add_div (Nat.card (Row τ l)) 2
  rw [schurPhysicalRow_card] at h ⊢
  omega

/-- These are the genuine row/aspect/ordinary-source physical factors.
There is no extra response mode per copy: the denominator exponent is sum(l). -/
noncomputable def centeredAspectPhysicalWeight (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u d m : ℕ) (γ a : ℝ) (P : CenteredReducedRaw τ l q u d m) : ℝ :=
  (γ/2)^(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P.val.val)))/
    (Real.sqrt (a*γ))^(∑b : I,l b)

private theorem centeredRaw_rows_and_continuation (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (P : CenteredReducedRaw τ l q u d m) :
    NoSingletonPhysicalRows τ l (fun _=>0) P.val.val ∧
      quotientContinuationCost (rowSetoid τ l (fun _=>0) P.val.val)  ≤  11*u := by
  obtain ⟨Y⟩ := P.val.property.1
  have hr := (Stationary.GeneratedLabels.common_reduced_domain τ l (fun _=>0)
    P.val.val Y hshape P.val.property.2.1 P.val.property.2.2).1
  have hc := Stationary.GeneratedLabels.common_tracefree_reduced_continuation_le
    τ l P.val.val Y hshape P.val.property.2.1 P.val.property.2.2
      q hcopies P.property.1
  have hu := recordSurplus_spec τ l hshape P.val q hcopies P.property.1
  rw [P.property.2] at hu
  have hC : (0 : ℤ)  ≤  quotientContinuationCost (circleSetoid τ l (fun _=>0) P.val.val) := by
    exact_mod_cast Nat.zero_le _
  have hk : (quotientContinuationCost (rowSetoid τ l (fun _=>0) P.val.val) : ℤ)  ≤  11*(u : ℤ) := by
    omega
  exact ⟨hr,by exact_mod_cast hk⟩

/-- Squared funding keeps parity exact: the square of 2^floor(P/2) is
at most 2^P, so no unsupported half-integer or row-class constancy is used. -/
theorem centeredAspectPhysical_completion_sq_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a)
    (P : CenteredReducedRaw τ l q u d m) :
    (profileCompletionFactor τ l*centeredAspectPhysicalWeight τ l q u d m γ a P)^2  ≤ 
      (8 : ℝ)^(11*u)/a^(∑b : I,l b) := by
  obtain ⟨hrows,hk⟩ := centeredRaw_rows_and_continuation τ l hshape q u d m hcopies P
  have hγ : 0 < γ := by linarith
  have hW : 0  ≤  a*γ := (mul_pos ha hγ).le
  let F := ∑b : I,l b
  let R := Nat.card (Quotient (rowSetoid τ l (fun _=>0) P.val.val))
  have hroot : ((Real.sqrt (a*γ))^F)^2=(a*γ)^F := by
    rw [←pow_mul,Nat.mul_comm F 2,pow_mul,Real.sq_sqrt hW]
  have haspect : ((γ/2)^R)^2=(γ/2)^(2*R) := by
    rw [←pow_mul,Nat.mul_comm R 2]
  have hfund := sourcePhysicalAspect_source_response_le_excess τ l (fun _=>0)
    P.val.val hrows u hk γ a hγ0 hγ1 ha
  calc
    _=((profileCompletionFactor τ l)^2*(γ/2)^(2*R))/(a*γ)^F := by
      change (profileCompletionFactor τ l*((γ/2)^R/(Real.sqrt (a*γ))^F))^2=_
      rw [←mul_div_assoc,div_pow,mul_pow,haspect,hroot]
    _ ≤ ((2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*R))/(a*γ)^F :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (profileCompletionFactor_sq_le τ l)
          (pow_nonneg (by linarith : 0  ≤  γ/2) _)) (pow_nonneg hW _)
    _ ≤ _ := hfund

/-- The fixed-profile weighted completion is uniformly funded on the
actual centered numerical/reduced family, without bounding every raw word. -/
theorem centeredAspectPhysical_completion_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a)
    (P : CenteredReducedRaw τ l q u d m) :
    profileCompletionFactor τ l*centeredAspectPhysicalWeight τ l q u d m γ a P  ≤ 
      Real.sqrt ((8 : ℝ)^(11*u)/a^(∑b : I,l b)) := by
  have h := centeredAspectPhysical_completion_sq_le τ l hshape q u d m hcopies γ a hγ0 hγ1 ha P
  have hT : 0  ≤  (8 : ℝ)^(11*u)/a^(∑b : I,l b) := by positivity
  have hs := Real.sq_sqrt hT
  have hp := Real.sqrt_nonneg ((8 : ℝ)^(11*u)/a^(∑b : I,l b))
  nlinarith

/-- Genuine complete weighted raw-profile sum: actual completion and
actual aspect/physical factors cancel BEFORE the profile is forgotten. -/
theorem centeredReducedRaw_aspect_physical_sum_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    (∑P : CenteredReducedRaw τ l q u d m,
      centeredAspectPhysicalWeight τ l q u d m γ a P)  ≤ 
        (compressedRecordPool τ l (386*u) : ℝ)*
          Real.sqrt ((8 : ℝ)^(11*u)/a^(∑b : I,l b)) := by
  let C := profileCompletionFactor τ l
  let U := Real.sqrt ((8 : ℝ)^(11*u)/a^(∑b : I,l b))
  have hC : 0 < C := profileCompletionFactor_pos τ l
  have hU : 0  ≤  U := Real.sqrt_nonneg _
  have hcount : (Nat.card (CenteredReducedRaw τ l q u d m) : ℝ)  ≤ 
      (compressedRecordPool τ l (386*u) : ℝ)*C := by
    have h := centeredReducedRaw_card_le τ l hshape q u d m hcopies
    change (Nat.card (CenteredReducedRaw τ l q u d m) : ℝ)  ≤ 
      (compressedRecordPool τ l (386*u) : ℝ)*(2 : ℝ)^(Nat.card (Row τ l)/2)
    exact_mod_cast h
  have hpoint (P : CenteredReducedRaw τ l q u d m) :
      centeredAspectPhysicalWeight τ l q u d m γ a P  ≤  U/C := by
    apply (le_div_iff₀ hC).mpr
    simpa only [C,U,mul_comm] using
      centeredAspectPhysical_completion_le τ l hshape q u d m hcopies γ a hγ0 hγ1 ha P
  calc
    _ ≤ ∑_P : CenteredReducedRaw τ l q u d m,U/C := Finset.sum_le_sum (fun P _=>hpoint P)
    _=(Nat.card (CenteredReducedRaw τ l q u d m) : ℝ)*(U/C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    _ ≤ ((compressedRecordPool τ l (386*u) : ℝ)*C)*(U/C) :=
      mul_le_mul_of_nonneg_right hcount (div_nonneg hU hC.le)
    _=_ := by field_simp [hC.ne'];ring

/-- This computed SAME-raw map only forgets terminal units and labels.
Its target retains the original proper numerical support, both selectors,
centering survivor and OWN surplus. No decoder or count premise appears. -/
private noncomputable def fixedTerminalCenteredRaw (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
    CenteredReducedRaw τ l q u d m := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    exact ⟨⟨SourceClean.actualRaw τ (fun _=>0) ⟨l,Q,E,hrows⟩,
      hX.2.1,hX.2.2.1.1,hX.2.2.1.2⟩,hX.2.2.2.1,hX.2.2.2.2⟩

noncomputable def fixedTerminalAspectPhysicalWeight (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (γ a : ℝ) (T : FixedTerminalLayer τ l q u N d m) : ℝ :=
  centeredAspectPhysicalWeight τ l q u d m γ a (fixedTerminalCenteredRaw τ l q u N d m T)

/-- Unique ALL-label normalization, followed by profile-local funding.
The sum over every genuine run index has NO additional horizon factor.
A coarser address pool may be substituted only AFTER this cancellation. -/
theorem fixedTerminalLayer_aspect_physical_normalized_sum_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u d m M : ℕ) (hcopies : Fintype.card I=2*q) (γ a : ℝ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    letI : ∀N,Fintype (FixedTerminalLayer τ l q u N d m) :=
      fun N=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape q u N d m)
    (∑N∈Finset.range (M+1),
      (∑T : FixedTerminalLayer τ l q u N d m,
        fixedTerminalAspectPhysicalWeight τ l q u N d m γ a T)/runLabelNormalizer N)  ≤ 
      (compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/a^(∑b : I,l b)) := by
  let (N : ℕ) : Fintype (FixedTerminalLayer τ l q u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape q u N d m)
  let C := profileCompletionFactor τ l
  let U := Real.sqrt ((8 : ℝ)^(11*u)/a^(∑b : I,l b))
  have hC : 0 < C := profileCompletionFactor_pos τ l
  have hU : 0  ≤  U := Real.sqrt_nonneg _
  have hpoint (N : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
      fixedTerminalAspectPhysicalWeight τ l q u N d m γ a T  ≤  U/C := by
    apply (le_div_iff₀ hC).mpr
    simpa only [C,U,fixedTerminalAspectPhysicalWeight,mul_comm] using
      centeredAspectPhysical_completion_le τ l hshape q u d m hcopies γ a hγ0 hγ1 ha
        (fixedTerminalCenteredRaw τ l q u N d m T)
  have hcount : (Nat.card (CenteredReducedRaw τ l q u d m) : ℝ)  ≤ 
      (compressedRecordPool τ l (386*u) : ℝ)*C := by
    have h := centeredReducedRaw_card_le τ l hshape q u d m hcopies
    change (Nat.card (CenteredReducedRaw τ l q u d m) : ℝ)  ≤ 
      (compressedRecordPool τ l (386*u) : ℝ)*(2 : ℝ)^(Nat.card (Row τ l)/2)
    exact_mod_cast h
  calc
    _ ≤ ∑N∈Finset.range (M+1),
        (U/C)*((Nat.card (FixedTerminalLayer τ l q u N d m) : ℝ)/runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      calc
        _ ≤ ∑_T : FixedTerminalLayer τ l q u N d m,U/C := Finset.sum_le_sum (fun T _=>hpoint N T)
        _=_ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
          ring
    _=(U/C)*∑N∈Finset.range (M+1),
        (Nat.card (FixedTerminalLayer τ l q u N d m) : ℝ)/runLabelNormalizer N := by
      rw [Finset.mul_sum]
    _ ≤ (U/C)*(Nat.card (CenteredReducedRaw τ l q u d m) : ℝ) :=
      mul_le_mul_of_nonneg_left (fixedTerminalLayer_normalized_sum_le_raw τ l hshape q u d m M)
        (div_nonneg hU hC.le)
    _ ≤ (U/C)*((compressedRecordPool τ l (386*u) : ℝ)*C) :=
      mul_le_mul_of_nonneg_left hcount (div_nonneg hU hC.le)
    _=_ := by field_simp [hC.ne'];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
