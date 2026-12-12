import graph.offdiag.schur.endpoint.clean_root_family
import graph.offdiag.schur.root.inverse
import graph.offdiag.schur.endpoint.terminal
import graph.offdiag.schur.endpoint.decoder_address_bound

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource MPInverse FiniteUniformAverage
open MultiWalkSource.RawCleanUnitState EndpointClean
variable {j N d m : ℕ}

noncomputable local instance round72BoundedEndpointTerminalFintype (M : ℕ) :
    Fintype (BoundedEndpointTerminal j N M) := Fintype.ofFinite _

/-- The SAME independent h=0 gap box occurring in the actual family
identity. The inverse cutoff L and finite gap cutoff M remain distinct. -/
noncomputable def endpointTerminalRootBox (d m : ℕ) (γ : ℝ) (M L : ℕ)
    (T : EndpointTerminal j N) : ℝ :=
  ∑x : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1),
    (gramFiniteFeatureScale d*γ)^(∑e : MarkedGapCoordinate (0 : Fin N→ℕ),(x e).val)*
      endpointRootResponseProduct (d:=d) (m:=m) (fun _ : Fin j=>mpInversePolynomial γ L)
        (gapLengthProfile T 0 (fun e=>(x e).val))

/-- Every hypothesis is an own gate of the same bounded labeled State. -/
noncomputable def endpointBoundedTerminalEligible (S : Finset (Fin j))
    (d m : ℕ) (M : ℕ) (T : BoundedEndpointTerminal j N M) : Prop :=
  Nonempty (Numeric T.val.val S d m) ∧ Cross T.val.val ∧
    AllNoLeading (endpointSourceDegree j) T.val.val.length T.val.val.raw

abbrev EndpointEligibleBoundedTerminal (S : Finset (Fin j))
    (d m N M : ℕ) :=
  {T : BoundedEndpointTerminal j N M // endpointBoundedTerminalEligible S d m M T}

noncomputable local instance round72EligibleEndpointTerminalFintype
    (S : Finset (Fin j)) (d m N M : ℕ) :
    Fintype (EndpointEligibleBoundedTerminal S d m N M) := inferInstance

noncomputable def endpointEligibleSurplus (S : Finset (Fin j)) (d m q N M : ℕ)
    (T : EndpointEligibleBoundedTerminal S d m N M) : ℕ :=
  (Deficit T.val.val.val S-(q : ℤ)).toNat

private theorem endpointEligible_deficit_ge (S : Finset (Fin j)) (d m q N M : ℕ)
    (hj : 0 < j) (hjq : j=2*q) (T : EndpointEligibleBoundedTerminal S d m N M) :
    (q : ℤ) ≤ Deficit T.val.val.val S := by
  obtain ⟨X⟩ := T.property.1
  have hc := T.property.2.1
  exact endpointSectorTraceDeficit_ge_half_order hj T.val.val.val.length
    (nativeRaw T.val.val.val.length T.val.val.val.raw)
    X.samples X.gram X.root X.preserving X.gram_distinct hc S hjq

theorem endpointEligibleSurplus_spec (S : Finset (Fin j)) (d m q N M : ℕ)
    (hj : 0 < j) (hjq : j=2*q) (T : EndpointEligibleBoundedTerminal S d m N M) :
    Deficit T.val.val.val S=(q : ℤ)+(endpointEligibleSurplus S d m q N M T : ℤ) := by
  have h := sub_nonneg.mpr (endpointEligible_deficit_ge S d m q N M hj hjq T)
  have hc := Int.toNat_of_nonneg h
  unfold endpointEligibleSurplus
  omega

/-- The finite surplus is proved directly on the bounded terminal itself.
There is no PT-slack transport or original-history premise. -/
theorem endpointEligibleSurplus_le (S : Finset (Fin j)) (d m q N M : ℕ)
    (hj : 0 < j) (hjq : j=2*q) (T : EndpointEligibleBoundedTerminal S d m N M) :
    endpointEligibleSurplus S d m q N M T ≤4*j*(M+1) := by
  have hΔ := endpointEligibleSurplus_spec S d m q N M hj hjq T
  have hu := endpointSurplus_le_four_size
    (nativeRaw T.val.val.val.length T.val.val.val.raw) S hj q
    (endpointEligibleSurplus S d m q N M T) hΔ
  have hl : (∑b : Fin j,T.val.val.val.length b) ≤ j*M := by
    calc
      _ ≤ ∑_b : Fin j,M := Finset.sum_le_sum (fun b _=>T.val.property b)
      _ = j*M := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  calc
    _ ≤4*((∑b : Fin j,T.val.val.val.length b)+j) := hu
    _ ≤4*(j*M+j) := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hl j)
    _ = _ := by ring

/-- A computed finite surplus and the SAME actual State, with all labels
and all own gates. This is not a supplied finite classification. -/
noncomputable def endpointEligibleTerminalCode
    (S : Finset (Fin j)) (d m q N M : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (T : EndpointEligibleBoundedTerminal S d m N M) :
    Σu : Fin (4*j*(M+1)+1),EndpointTerminalLayer S d m q u.val N := by
  let u := endpointEligibleSurplus S d m q N M T
  have hu : u <4*j*(M+1)+1 := by
    have h := endpointEligibleSurplus_le S d m q N M hj hjq T
    omega
  refine ⟨⟨u,hu⟩,T.val.val.val,T.val.val.property,?_⟩
  change Nonempty (Numeric T.val.val.val S d m) ∧
    NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      T.val.val.val.length T.val.val.val.raw ∧ Cross T.val.val.val ∧
    AllNoLeading (endpointSourceDegree j) T.val.val.val.length T.val.val.val.raw ∧
    Deficit T.val.val.val S=(q : ℤ)+(u : ℤ)
  exact ⟨T.property.1,T.val.val.val.rows,T.property.2.1,T.property.2.2,
    endpointEligibleSurplus_spec S d m q N M hj hjq T⟩

theorem endpointEligibleTerminalCode_injective
    (S : Finset (Fin j)) (d m q N M : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    Function.Injective (endpointEligibleTerminalCode S d m q N M hj hjq) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hh := congrArg
    (fun C : (Σu : Fin (4*j*(M+1)+1),EndpointTerminalLayer S d m q u.val N)=>
      (C.2.val : State j N)) h
  exact hh

private theorem endpointResidual_zero_of_not_eligible
    (S : Finset (Fin j)) (d m N M : ℕ) (T : BoundedEndpointTerminal j N M)
    (h : ¬endpointBoundedTerminalEligible S d m M T) :
    stateResidualSectorKernel T.val.val S d m=0 := by
  by_cases hg : Cross T.val.val ∧
      AllNoLeading (endpointSourceDegree j) T.val.val.length T.val.val.raw
  · have hn : ¬Nonempty (Numeric T.val.val S d m) := fun hn=>h ⟨hn,hg⟩
    let : IsEmpty (Numeric T.val.val S d m) := ⟨fun X=>hn ⟨X⟩⟩
    rw [stateResidualSectorKernel,ite_eq_left hg]
    unfold stateSignedSectorKernel signedEndpointSectorKernel
    change (-(d : ℝ)⁻¹)^(j-S.card)*(Nat.card (Numeric T.val.val S d m) : ℝ)*
      (d : ℝ)⁻¹^(2*((∑b,T.val.val.length b)+j))=0
    rw [Nat.card_of_isEmpty]
    simp only [Nat.cast_zero,mul_zero,zero_mul]
  · rw [stateResidualSectorKernel,ite_eq_right hg]

private theorem endpoint_sum_bounded_eq_eligible
    (S : Finset (Fin j)) (d m N M : ℕ) (γ : ℝ) (L : ℕ) :
    (∑T : BoundedEndpointTerminal j N M,
      stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val)=
    ∑T : EndpointEligibleBoundedTerminal S d m N M,
      stateResidualSectorKernel T.val.val.val S d m*
        endpointTerminalRootBox d m γ M L T.val.val := by
  have hs := Fintype.sum_subtype_add_sum_subtype
    (endpointBoundedTerminalEligible S d m M)
    (fun T : BoundedEndpointTerminal j N M=>
      stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val)
  have hz : (∑T : {T : BoundedEndpointTerminal j N M //
      ¬endpointBoundedTerminalEligible S d m M T},
      stateResidualSectorKernel T.val.val.val S d m*
        endpointTerminalRootBox d m γ M L T.val.val)=0 := by
    apply Finset.sum_eq_zero
    intro T _
    rw [endpointResidual_zero_of_not_eligible S d m N M T.val T.property,zero_mul]
  rw [hz,add_zero] at hs
  exact hs.symm

private theorem endpoint_abs_sum_le_instance {A : Type*}
    (F G : Fintype A) (f : A→ℝ) (C : ℝ)
    (h : |∑a∈@Finset.univ A F,f a| ≤ C) :
    |∑a∈@Finset.univ A G,f a| ≤ C := by
  have hFG : F=G := Subsingleton.elim _ _
  cases hFG
  exact h

/-- The actual finite ROOT box bound, on the same own-surplus layer.
The analytic bound is applied, never supplied as a caller premise. -/
theorem endpointTerminalLayer_rootBox_abs_le
    (S : Finset (Fin j)) (d m q u N M L : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4)
    (T : EndpointTerminalLayer S d m q u N) :
    |endpointTerminalRootBox d m γ M L ⟨T.val,T.property.1⟩| ≤
      (2 : ℝ)^(17*(16*j+412*u)) := by
  have hs := endpointTerminalLayer_size_le S d m q u N hj hjq T
  have hn := endpointTerminalLayer_index_le S d m q u N hj hjq T
  have hb : (∑b : Fin j,T.val.length b) ≤16*j+412*u := by omega
  have hV : Fintype.card (Fin j) ≤16*j+412*u := by
    rw [Fintype.card_fin]
    omega
  have hE : Fintype.card (MarkedGapCoordinate (0 : Fin N→ℕ)) ≤16*j+412*u := by
    rw [zeroGapCoordinate_card]
    exact hn
  have hh := gramLocalTreeWeightSeries_root_inverse_terminal_size_bound hd hm hcal hγ hγ1
    (markedGapSource (⟨T.val,T.property.1⟩ : EndpointTerminal j N) 0)
    (markedGapTarget (⟨T.val,T.property.1⟩ : EndpointTerminal j N) 0)
    T.val.length M L (16*j+412*u) hb hV hE
  unfold endpointTerminalRootBox endpointRootResponseProduct
  simp_rw [gapLengthProfile_zero_incident]
  exact endpoint_abs_sum_le_instance _
    (inferInstance : Fintype (MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1))) _ _ hh

/-- Original signed sector mass on its genuine own-delta layer. Only the
nonnegative aspect power gamma/2<=1 is relaxed after the exact palette. -/
theorem endpointTerminalLayer_residual_abs_le
    (S : Finset (Fin j)) (d m q u N : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 0 ≤γ) (hγ1 : γ≤2)
    (T : EndpointTerminalLayer S d m q u N) :
    |stateResidualSectorKernel T.val S d m| ≤
      (d : ℝ)^((1 : ℤ)-(q : ℤ)-(u : ℤ)) := by
  have hg := T.property.2
  change Nonempty (Numeric T.val S d m) ∧
    NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      T.val.length T.val.raw ∧ Cross T.val ∧
    AllNoLeading (endpointSourceDegree j) T.val.length T.val.raw ∧
    Deficit T.val S=(q : ℤ)+(u : ℤ) at hg
  have ha : |stateSignedSectorKernel T.val S d m|=
      endpointNumericSectorMass (nativeRaw T.val.length T.val.raw) S d m := by
    unfold stateSignedSectorKernel signedEndpointSectorKernel endpointNumericSectorMass
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hcR : (0 : ℝ) ≤ Nat.card (NumericSectorLabels (nativeRaw T.val.length T.val.raw) S d m) :=
      Nat.cast_nonneg _
    simp only [abs_mul,abs_pow,abs_neg,abs_inv,abs_of_nonneg hdR,abs_of_nonneg hcR]
  rw [stateResidualSectorKernel,ite_eq_left ⟨hg.2.2.1,hg.2.2.2.1⟩,ha]
  have hmass := endpointNumericSectorMass_le_dimension
    (nativeRaw T.val.length T.val.raw) S d m hd hcal
  change endpointNumericSectorMass (nativeRaw T.val.length T.val.raw) S d m ≤
    (γ/2)^Nat.card (Quotient (rowSetoid (nativeRaw T.val.length T.val.raw)))*
      (d : ℝ)^(1-Deficit T.val S) at hmass
  rw [hg.2.2.2.2] at hmass
  have hp : (γ/2)^Nat.card (Quotient (rowSetoid (nativeRaw T.val.length T.val.raw))) ≤1 :=
    pow_le_one₀ (by linarith) (by linarith)
  calc
    _ ≤ _ := hmass
    _ ≤ 1*(d : ℝ)^(1-((q : ℤ)+(u : ℤ))) :=
      mul_le_mul_of_nonneg_right hp (zpow_nonneg (Nat.cast_nonneg d) _)
    _ = _ := by rw [one_mul];congr 1;ring

private theorem endpoint_denominator_pos (N : ℕ) :
    (0 : ℝ)<(((2^N*N.factorial : ℕ) : ℝ)) := by
  exact_mod_cast Nat.mul_pos (pow_pos (by norm_num : 0 < (2 : ℕ)) N) (Nat.factorial_pos N)

private theorem endpoint_dimension_split (d q u : ℕ) (hd : 0 < d) :
    (d : ℝ)^((1 : ℤ)-(q : ℤ)-(u : ℤ))=
      (d : ℝ)^((1 : ℤ)-(q : ℤ))/(d : ℝ)^u := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [zpow_sub₀ hd0,zpow_natCast]

private theorem endpoint_weighted_sum_le_injective
    {A B : Type*} [Fintype A] [Fintype B] (f : A→ B) (hf : Function.Injective f)
    (F : A→ℝ) (G : B→ℝ) (hG : ∀b,0 ≤ G b) (hFG : ∀a,F a≤ G (f a)) :
    (∑a : A,F a) ≤∑b : B,G b := by
  calc
    _ ≤∑a : A,G (f a) := Finset.sum_le_sum (fun a _=>hFG a)
    _ =∑b∈Finset.univ.image f,G b :=
      (Finset.sum_image (fun a _ b _ hab=>hf hab)).symm
    _ ≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _=>hG b)

/-- A concrete signed bounded-terminal sum is controlled by actual own
surplus layers. The computed code is injective and all invalid fibers are
proved zero before the support is restricted. -/
theorem endpointBoundedTerminal_rootKernel_abs_le_layers
    (S : Finset (Fin j)) (d m q N M L : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4) :
    |∑T : BoundedEndpointTerminal j N M,
      stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val|/
        (((2^N*N.factorial : ℕ) : ℝ)) ≤
    (d : ℝ)^((1 : ℤ)-(q : ℤ))*
      ∑u : Fin (4*j*(M+1)+1),(2 : ℝ)^(17*(16*j+412*u.val))*
        ((Nat.card (EndpointTerminalLayer S d m q u.val N) : ℝ)/
          (((2^N*N.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val := by
  classical
  let (u : Fin (4*j*(M+1)+1)) : Finite (EndpointTerminalLayer S d m q u.val N) :=
    endpointTerminalLayer_finite S d m q u.val N hj hjq
  let (u : Fin (4*j*(M+1)+1)) : Fintype (EndpointTerminalLayer S d m q u.val N) :=
    Fintype.ofFinite _
  let D : ℝ:=(((2^N*N.factorial : ℕ) : ℝ))
  let w : (Σu : Fin (4*j*(M+1)+1),EndpointTerminalLayer S d m q u.val N)→ℝ:=fun C=>
    (d : ℝ)^((1 : ℤ)-(q : ℤ))*(2 : ℝ)^(17*(16*j+412*C.1.val))/(D*(d : ℝ)^C.1.val)
  have hdN : 0 < d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdN
  have hD : 0 < D := endpoint_denominator_pos N
  have hw (C : Σu : Fin (4*j*(M+1)+1),EndpointTerminalLayer S d m q u.val N) : 0 ≤ w C := by
    dsimp only [w]
    positivity
  have hpoint (T : EndpointEligibleBoundedTerminal S d m N M) :
      |stateResidualSectorKernel T.val.val.val S d m*
          endpointTerminalRootBox d m γ M L T.val.val|/D ≤
        w (endpointEligibleTerminalCode S d m q N M hj hjq T) := by
    let C := endpointEligibleTerminalCode S d m q N M hj hjq T
    have hk := endpointTerminalLayer_residual_abs_le S d m q C.1.val N hdN hcal
      (by linarith) (by linarith) C.2
    have hz := endpointTerminalLayer_rootBox_abs_le S d m q C.1.val N M L hj hjq
      hd hm hcal hγ hγ1 C.2
    have hmul := mul_le_mul hk hz (abs_nonneg _) (zpow_nonneg (Nat.cast_nonneg d) _)
    rw [←abs_mul] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hD.le
    rw [endpoint_dimension_split d q C.1.val hdN] at hdiv
    change |stateResidualSectorKernel T.val.val.val S d m*
      endpointTerminalRootBox d m γ M L T.val.val|/D ≤_
    apply hdiv.trans_eq
    dsimp only [w]
    field_simp [ne_of_gt hD,ne_of_gt (pow_pos hdR C.1.val)]
    ring
  have hi := endpoint_weighted_sum_le_injective
    (endpointEligibleTerminalCode S d m q N M hj hjq)
    (endpointEligibleTerminalCode_injective S d m q N M hj hjq)
    (fun T=>|stateResidualSectorKernel T.val.val.val S d m*
      endpointTerminalRootBox d m γ M L T.val.val|/D) w hw hpoint
  calc
    _ = |∑T : EndpointEligibleBoundedTerminal S d m N M,
        stateResidualSectorKernel T.val.val.val S d m*
          endpointTerminalRootBox d m γ M L T.val.val|/D := by
      rw [endpoint_sum_bounded_eq_eligible S d m N M γ L]
    _ ≤(∑T : EndpointEligibleBoundedTerminal S d m N M,
        |stateResidualSectorKernel T.val.val.val S d m*
          endpointTerminalRootBox d m γ M L T.val.val|)/D :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hD.le
    _ =∑T : EndpointEligibleBoundedTerminal S d m N M,
        |stateResidualSectorKernel T.val.val.val S d m*
          endpointTerminalRootBox d m γ M L T.val.val|/D := Finset.sum_div _ _ _
    _ ≤_ := hi
    _ =_ := by
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ←Nat.card_eq_fintype_card]
      dsimp only [D]
      field_simp [ne_of_gt (endpoint_denominator_pos N),ne_of_gt (pow_pos hdR u.val)]

/-- Actual layers beyond their own proved index cap are empty. -/
theorem endpointTerminalLayer_isEmpty_of_large
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hN : 16*j+412*u < N) : IsEmpty (EndpointTerminalLayer S d m q u N) :=
  ⟨fun T=>by have h:=endpointTerminalLayer_index_le S d m q u N hj hjq T;omega⟩

private theorem endpoint_normalizedCard_zero_of_large
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hN : 16*j+412*u < N) :
    (Nat.card (EndpointTerminalLayer S d m q u N) : ℝ)/
      (((2^N*N.factorial : ℕ) : ℝ))=0 := by
  let : IsEmpty (EndpointTerminalLayer S d m q u N) :=
    endpointTerminalLayer_isEmpty_of_large S d m q u N hj hjq hN
  simp only [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

/-- An arbitrary finite original run-index range extends to the true own
index cap only by zero layers and nonnegative added count terms. -/
theorem endpointTerminalLayer_sum_normalizedCard_le_own_range
    (S : Finset (Fin j)) (d m q u D : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    (∑n : Fin (D+1),(Nat.card (EndpointTerminalLayer S d m q u n.val) : ℝ)/
      (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
    ∑n : Fin (16*j+412*u+1),(Nat.card (EndpointTerminalLayer S d m q u n.val) : ℝ)/
      (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
  let F:=Finset.range (D+1)
  let B:=16*j+412*u
  let G:=F.filter (fun n=>n≤ B)
  let f : ℕ→ℝ:=fun n=>(Nat.card (EndpointTerminalLayer S d m q u n) : ℝ)/
    (((2^n*n.factorial : ℕ) : ℝ))
  have hGF : G⊆Finset.range (B+1) := by
    intro n hn
    have h:=(Finset.mem_filter.mp hn).2
    exact Finset.mem_range.mpr (by omega)
  have hz : (∑n∈F,f n)=∑n∈G,f n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset (fun n=>n≤ B) F)
    intro n hn hnG
    have hlarge : B< n := by
      have hnot : ¬n≤ B := fun h=>hnG (Finset.mem_filter.mpr ⟨hn,h⟩)
      omega
    exact endpoint_normalizedCard_zero_of_large S d m q u n hj hjq hlarge
  change (∑n : Fin (D+1),f n.val) ≤∑n : Fin (B+1),f n.val
  rw [Fin.sum_univ_eq_sum_range f (D+1),Fin.sum_univ_eq_sum_range f (B+1)]
  change (∑n∈F,f n) ≤∑n∈Finset.range (B+1),f n
  rw [hz]
  exact Finset.sum_le_sum_of_subset_of_nonneg hGF (fun n _ _=>by dsimp only [f];positivity)

set_option exponentiation.threshold 13430 in
/-- The genuine complete bounded terminal-kernel sum. All gap signs are
contracted first, all ineligible fibers are actually zero, and the one
existing ALL-label normalization is retained. No integral claim occurs. -/
theorem endpointBoundedTerminal_rootKernel_normalized_sum_le
    (d m q D M L : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2 : ℝ)^172668*(endpointTerminalPool j (4*j*(M+1)))^322/(d : ℝ) ≤1/2) :
    (∑S : Finset (Fin j),∑n : Fin (D+1),
      |∑T : BoundedEndpointTerminal j n.val M,
        stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val|/
          (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
      2*(d : ℝ)^((1 : ℤ)-(q : ℤ))*((2 : ℝ)^6715*(j : ℝ)^2)^j := by
  let E:=4*j*(M+1)
  let dim : ℝ:=(d : ℝ)^((1 : ℤ)-(q : ℤ))
  let f : Finset (Fin j)→ℕ→ℕ→ℝ:=fun S u n=>
    (Nat.card (EndpointTerminalLayer S d m q u n) : ℝ)/(((2^n*n.factorial : ℕ) : ℝ))
  have hdR : (0 : ℝ)< d := by exact_mod_cast (show 0 < d by omega)
  have hdim : 0 ≤ dim := zpow_nonneg (Nat.cast_nonneg d) _
  have hs : (∑S : Finset (Fin j),∑n : Fin (D+1),
      |∑T : BoundedEndpointTerminal j n.val M,
        stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val|/
          (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
      ∑S : Finset (Fin j),∑n : Fin (D+1),dim*
        ∑u : Fin (E+1),(2 : ℝ)^(17*(16*j+412*u.val))*f S u.val n.val/(d : ℝ)^u.val := by
    apply Finset.sum_le_sum
    intro S _
    apply Finset.sum_le_sum
    intro n _
    exact endpointBoundedTerminal_rootKernel_abs_le_layers S d m q n.val M L hj hjq
      hd hm hcal hγ hγ1
  calc
    _ ≤_ := hs
    _ = dim*∑u : Fin (E+1),(2 : ℝ)^(17*(16*j+412*u.val))*
        (∑S : Finset (Fin j),∑n : Fin (D+1),f S u.val n.val)/(d : ℝ)^u.val := by
      simp only [Finset.mul_sum]
      have hswap (S : Finset (Fin j)) :
          (∑n : Fin (D+1),∑u : Fin (E+1),
            dim*((2 : ℝ)^(17*(16*j+412*u.val))*f S u.val n.val/(d : ℝ)^u.val))=
          ∑u : Fin (E+1),∑n : Fin (D+1),
            dim*((2 : ℝ)^(17*(16*j+412*u.val))*f S u.val n.val/(d : ℝ)^u.val) :=
        Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Finset.sum_div,Finset.mul_sum]
    _ ≤ dim*∑u : Fin (E+1),(2 : ℝ)^(17*(16*j+412*u.val))*
        (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),f S u.val n.val)/(d : ℝ)^u.val := by
      apply mul_le_mul_of_nonneg_left _ hdim
      apply Finset.sum_le_sum
      intro u _
      apply div_le_div_of_nonneg_right _ (pow_nonneg hdR.le _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      apply Finset.sum_le_sum
      intro S _
      exact endpointTerminalLayer_sum_normalizedCard_le_own_range S d m q u.val D hj hjq
    _ ≤ dim*(2*((2 : ℝ)^6715*(j : ℝ)^2)^j) := by
      apply mul_le_mul_of_nonneg_left _ hdim
      exact endpointTerminal_root_weighted_finite_mass_le_two d m q E hj hjq hdR hsmall
    _ = _ := by dsimp only [dim];ring

/-- The complete finite signed sector sum itself, after each whole ROOT
box has been formed. This is still a finite-kernel theorem, not an integral. -/
theorem endpointBoundedTerminal_rootKernel_signed_sum_abs_le
    (d m q D M L : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2 : ℝ)^172668*(endpointTerminalPool j (4*j*(M+1)))^322/(d : ℝ) ≤1/2) :
    |∑S : Finset (Fin j),∑n : Fin (D+1),
      (∑T : BoundedEndpointTerminal j n.val M,
        stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val)/
          (((2^n.val*n.val.factorial : ℕ) : ℝ))| ≤
      2*(d : ℝ)^((1 : ℤ)-(q : ℤ))*((2 : ℝ)^6715*(j : ℝ)^2)^j := by
  have ha : |∑S : Finset (Fin j),∑n : Fin (D+1),
      (∑T : BoundedEndpointTerminal j n.val M,
        stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val)/
          (((2^n.val*n.val.factorial : ℕ) : ℝ))| ≤
      ∑S : Finset (Fin j),∑n : Fin (D+1),
        |∑T : BoundedEndpointTerminal j n.val M,
          stateResidualSectorKernel T.val.val S d m*endpointTerminalRootBox d m γ M L T.val|/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro S _
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    apply Finset.sum_congr rfl
    intro n _
    rw [abs_div,abs_of_pos (endpoint_denominator_pos n.val)]
  exact ha.trans (endpointBoundedTerminal_rootKernel_normalized_sum_le
    d m q D M L hj hjq hd hm hcal hγ hγ1 hsmall)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
