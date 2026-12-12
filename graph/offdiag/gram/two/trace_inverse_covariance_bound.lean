import graph.offdiag.gram.two.trace_clean_covariance_family
import graph.offdiag.gram.two.trace_flat_terminal_alphabet_bound
import graph.offdiag.gram.two.trace_reduced_flat_residual_mass
import graph.offdiag.schur.two.copy
import graph.offdiag.gram.unscaled_inverse_mean_bias
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.mp.marked_scalar_absorption

/-!
# Trace inverse covariance bound

This module collects the following parts, each in its own section:

- `trace_flat_terminal_response_bound`
- `trace_bounded_terminal_deficit_sum`: INERT78, UNCOMPILED. The actual capped terminal family is injected into finite layers of its OWN generated deficit. The SAME State, raw pairing, oriented labels and numerical palette are retained. Emp
- `trace_inverse_covariance_bound`
-/

/-! ## `trace_flat_terminal_response_bound` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof MPInverse
open MultiWalkSource.RawCleanUnitState
open CleanNumeric
variable {δ N d m : ℕ}

private theorem terminal_response_enumeration_sum_eq {A : Type*}
    {FA GA : Fintype A} (f : A → ℝ) :
    (∑a ∈ @Finset.univ A FA,f a)=(∑a ∈ @Finset.univ A GA,f a) := by
  have h : FA=GA := Subsingleton.elim _ _
  cases h
  rfl

/-- The terminal is the literal zero-unit state already used by the
unique clean-stream reader. No new raw structure or palette is supplied. -/
noncomputable def nativeTerminalAsCleanTerminal (T : NativeTerminalLayer δ N d m) :
    MarkedGapTerminal sourceDegree sourceAttachment N := ⟨T.val,T.property.1⟩

/-- The direct finite inverse-polynomial clean box, including all
own-copy and distinct-copy strands and their exact original reciprocal. -/
theorem terminalFullLengthBox_inverse_abs_le
    (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    {γ : ℝ} (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M δ : ℕ) (hA : 1  ≤  A T.val)
    (hbase : (T.val.length 0+1)+(T.val.length 1+1)  ≤  640*δ)
    (hN : N  ≤  640*δ) :
    |terminalFullLengthBox (d:=d) (m:=m) T
      ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ)|  ≤ 
      (4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ := by
  have hh:=gramOriginalRoot_terminal_clean_box_abs_le T.val.source T.val.target
    hd hm hcal hγ0 hγ1 N0 N1 (T.val.length 0+1) (T.val.length 1+1)
    (by omega) (by omega) (A T.val) hA M δ hbase
    (by simpa only [Fintype.card_fin] using hN)
  have he : terminalFullLengthBox (d:=d) (m:=m) T
      ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ)=
      ∑f : Fin N  →  Fin (M+1),
        ((A T.val+4*cleanCrossUnits T.val.source T.val.target (fun e=>(f e).val) : ℕ) : ℝ)⁻¹*
        ((gramFiniteFeatureScale d*γ)^(∑e,(f e).val)*
          mpSeriesRootFunctional (mpInversePolynomial γ N0)
            ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
              ((T.val.length 0+1)+cleanEndpointLength T.val.source T.val.target (fun e=>(f e).val) 0))*
          mpSeriesRootFunctional (mpInversePolynomial γ N1)
            ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
              ((T.val.length 1+1)+cleanEndpointLength T.val.source T.val.target (fun e=>(f e).val) 1))) := by
    unfold terminalFullLengthBox originalRootResponseProduct
    apply Finset.sum_congr rfl
    intro f _
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,fullLengthProfile,
      cleanCrossUnits,cleanEndpointLength]
    have h0 : T.val.length 0+
        (∑i : Fin N,((if T.val.source i=0 then 1 else 0)+(if T.val.target i=0 then 1 else 0))*(f i).val)+1=
        (T.val.length 0+1)+
        ∑i : Fin N,((if T.val.source i=0 then 1 else 0)+(if T.val.target i=0 then 1 else 0))*(f i).val := by omega
    have h1 : T.val.length 1+
        (∑i : Fin N,((if T.val.source i=1 then 1 else 0)+(if T.val.target i=1 then 1 else 0))*(f i).val)+1=
        (T.val.length 1+1)+
        ∑i : Fin N,((if T.val.source i=1 then 1 else 0)+(if T.val.target i=1 then 1 else 0))*(f i).val := by omega
    rw [h0,h1]
    have hc : (∑i : Fin N,if T.val.source i ≠ T.val.target i then (f i).val else 0)=
        ∑i : Fin N,if T.val.source i=T.val.target i then 0 else (f i).val := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : T.val.source i=T.val.target i
      · rw [ite_eq_right (not_not.mpr hi),ite_eq_left hi]
      · rw [ite_eq_left hi,ite_eq_right hi]
    rw [hc]
    ring
  rw [he]
  convert hh using 1
  congr 1
  exact terminal_response_enumeration_sum_eq _

noncomputable def nativeTerminalInverseResponse
    (T : NativeTerminalLayer δ N d m) (γ : ℝ) (N0 N1 M : ℕ) (u v : Fin 4) : ℝ :=
  residualMass T.val d m (0,u) (1,v)*
    terminalFullLengthBox (d:=d) (m:=m) (nativeTerminalAsCleanTerminal T)
      ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ)

/-- Complete actual proper palette times the fully evaluated two-copy
box. The same terminal pays its dimension deficit and its edge/run caps. -/
theorem nativeTerminalInverseResponse_covariance_abs_le
    (T : NativeTerminalLayer δ N d m) {γ : ℝ}
    (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ) (u v : Fin 4) :
    |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v|  ≤ 
      (4*(d : ℝ)^(-2-(δ : ℤ)))*((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ) := by
  rcases T.property with ⟨hz,hnumeric,hnl,hcross,hδ⟩
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have hright : 0  ≤  (4*(d : ℝ)^(-2-(δ : ℤ)))*
      ((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ) := by positivity
  by_cases hHeld : Held T.val (0,u) (1,v)
  · have hA : 1  ≤  A T.val := by
      have hh:=actualA_pos_of_held_source_mate T.val.length
        (fun b=>Fin.last (T.val.length b)) T.val.raw u v hHeld
      rw [actualA_rawSumChart] at hh
      exact hh
    have hsize:=nativeTerminalLayer_own_size T
    have hbase : (T.val.length 0+1)+(T.val.length 1+1)  ≤  640*δ := by
      rw [Fin.sum_univ_two] at hsize
      omega
    have hbox:=terminalFullLengthBox_inverse_abs_le (nativeTerminalAsCleanTerminal T)
      hd hm hcal hγ0 hγ1 N0 N1 M δ hA hbase (nativeTerminalLayer_run_bound T)
    have hpal:=native_proper_palette_covariance_mass_le T.val.length T.val.raw
      (by omega : 0 < d) hcal (by linarith : 0  ≤  γ) (by linarith : γ  ≤  2)
    rw [hδ] at hpal
    change (2*(d : ℝ)⁻¹^2)^2*gaussianMass T.val d m  ≤  4*(d : ℝ)^(-2-(δ : ℤ)) at hpal
    have hmass0 : 0  ≤  gaussianMass T.val d m:=by unfold gaussianMass;positivity
    unfold nativeTerminalInverseResponse residualMass
    rw [ite_eq_left ⟨hHeld,hnl⟩,abs_mul,abs_of_nonneg (by positivity : 0  ≤  (2*(d : ℝ)⁻¹^2)^2),
      abs_mul,abs_of_nonneg hmass0]
    have hb:=mul_le_mul hpal hbox (abs_nonneg _) (by positivity)
    simpa only [mul_assoc] using hb
  · have hzero : residualMass T.val d m (0,u) (1,v)=0 := by
      unfold residualMass
      rw [ite_eq_right (fun h=>hHeld h.1)]
    unfold nativeTerminalInverseResponse
    rw [hzero,zero_mul,mul_zero,abs_zero]
    exact hright

noncomputable local instance terminalResponseFintype (δ N d m : ℕ) :
    Fintype (NativeTerminalLayer δ N d m):=Fintype.ofFinite _

set_option exponentiation.threshold 1280 in
/-- Absolute mass is taken only AFTER the complete two original
functionals and complete independent clean box. This stronger bound also
controls every actual finite terminal subfamily without cancellation. -/
theorem nativeTerminalInverseResponse_layer_absolute_mass_le
    {δ d m : ℕ} (hδ : 0 < δ) {γ : ℝ}
    (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ) (u v : Fin 4) :
    (∑n : Fin (640*δ+1),
      (∑T : NativeTerminalLayer δ n.val d m,
        |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v|)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
      (((2560*δ)^(1282*δ) : ℕ) : ℝ)*
        ((4*(d : ℝ)^(-2-(δ : ℤ)))*((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ)) := by
  let K:=(4*(d : ℝ)^(-2-(δ : ℤ)))*((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ)
  have hK : 0  ≤  K:=by dsimp only [K];positivity
  have hden (n : Fin (640*δ+1)) : (0 : ℝ) < ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) n.val) (Nat.factorial_pos n.val)
  have hterm (n : Fin (640*δ+1)) :
      (∑T : NativeTerminalLayer δ n.val d m,
        |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v|)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ)  ≤ 
      ((Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ))*K := by
    have hs : (∑T : NativeTerminalLayer δ n.val d m,
        |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v|)  ≤ 
        (Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)*K := by
      calc
        _  ≤  ∑_T : NativeTerminalLayer δ n.val d m,K :=
          Finset.sum_le_sum (fun T _=>nativeTerminalInverseResponse_covariance_abs_le T
            hd hm hcal hγ0 hγ1 N0 N1 M u v)
        _ = (Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)*K := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    calc
      _  ≤  ((Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)*K)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hs (hden n).le
      _=_ := by ring
  calc
    _  ≤  ∑n : Fin (640*δ+1),((Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ))*K := Finset.sum_le_sum (fun n _=>hterm n)
    _ = (∑n : Fin (640*δ+1),(Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ))*K := (Finset.sum_mul _ _ _).symm
    _  ≤  _ := mul_le_mul_of_nonneg_right (nativeTerminal_sum_normalized_card_le_alphabet δ d m hδ) hK

/-- The same estimate therefore bounds the actual signed layer. -/
theorem nativeTerminalInverseResponse_layer_abs_le
    {δ d m : ℕ} (hδ : 0 < δ) {γ : ℝ}
    (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ) (u v : Fin 4) :
    |∑n : Fin (640*δ+1),
      (∑T : NativeTerminalLayer δ n.val d m,
        (2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ)|  ≤ 
      (((2560*δ)^(1282*δ) : ℕ) : ℝ)*
        ((4*(d : ℝ)^(-2-(δ : ℤ)))*((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ)) := by
  have hden (n : Fin (640*δ+1)) : (0 : ℝ) < ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) n.val) (Nat.factorial_pos n.val)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun n _=>show
    |(∑T : NativeTerminalLayer δ n.val d m,
      (2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ)|  ≤ 
    (∑T : NativeTerminalLayer δ n.val d m,
      |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M u v|)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ) from by
    rw [abs_div,abs_of_pos (hden n)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hden n).le)).trans
  exact nativeTerminalInverseResponse_layer_absolute_mass_le hδ hd hm hcal hγ0 hγ1 N0 N1 M u v

noncomputable def nativeTwoTraceCovarianceAlphabet : ℝ :=
  (16*(4*(31 : ℝ)^4)^2)*(68 : ℝ)^640*(2560 : ℝ)^1282

theorem nativeTwoTraceCovarianceAlphabet_nonneg : 0  ≤  nativeTwoTraceCovarianceAlphabet := by
  unfold nativeTwoTraceCovarianceAlphabet
  positivity

set_option exponentiation.threshold 1280 in
/-- All16 actual protected-port choices and the full normalized terminal
family cost a single exponential alphabet at each OWN positive deficit. -/
theorem nativeTerminalInverseResponse_all_ports_layer_le
    {δ d m : ℕ} (hδ : 0 < δ) {γ : ℝ}
    (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ) :
    (∑uv : Fin 4×Fin 4,∑n : Fin (640*δ+1),
      (∑T : NativeTerminalLayer δ n.val d m,
        |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M uv.1 uv.2|)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
      4*(d : ℝ)^(-2-(δ : ℤ))*nativeTwoTraceCovarianceAlphabet^δ*(δ : ℝ)^(1282*δ) := by
  let A0:ℝ:=16*(4*(31 : ℝ)^4)^2
  let X:ℝ:=(68 : ℝ)^640
  let Y:ℝ:=(2560 : ℝ)^1282
  have hA : 1  ≤  A0:=by norm_num [A0]
  have hAδ : A0  ≤  A0^δ := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (show 1  ≤  δ by omega)
  have hcoeff : A0*(X^δ*Y^δ)  ≤  nativeTwoTraceCovarianceAlphabet^δ := by
    calc
      _  ≤  A0^δ*(X^δ*Y^δ) := mul_le_mul_of_nonneg_right hAδ (by dsimp only [X,Y];positivity)
      _ = _ := by unfold nativeTwoTraceCovarianceAlphabet;dsimp only [A0,X,Y];simp only [mul_pow];ring
  have halph : (((2560*δ)^(1282*δ) : ℕ) : ℝ)=Y^δ*(δ : ℝ)^(1282*δ) := by
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_mul]
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  calc
    _  ≤  ∑_uv : Fin 4×Fin 4,
        (((2560*δ)^(1282*δ) : ℕ) : ℝ)*
          ((4*(d : ℝ)^(-2-(δ : ℤ)))*((4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ)) :=
      Finset.sum_le_sum (fun uv _=>nativeTerminalInverseResponse_layer_absolute_mass_le
        hδ hd hm hcal hγ0 hγ1 N0 N1 M uv.1 uv.2)
    _ = 4*(d : ℝ)^(-2-(δ : ℤ))*(A0*(X^δ*Y^δ))*(δ : ℝ)^(1282*δ) := by
      rw [halph]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [A0,X,Y]
      ring
    _  ≤  _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff (by positivity)) (by positivity)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_bounded_terminal_deficit_sum` -/

section

/-! INERT78, UNCOMPILED. The actual capped terminal family is injected
into finite layers of its OWN generated deficit. The SAME State, raw
pairing, oriented labels and numerical palette are retained. Empty
palettes and failed held/leading gates have exactly zero weight before
any enlargement. All absolute values below are AFTER the full original
polynomial clean box has been assembled. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite OriginalEstimatesProof MPInverse
open MultiWalkSource.RawCleanUnitState
variable {N M d m : ℕ}

private def GoodBoundedTerminal (u v : Fin 4) (T : BoundedTerminal N M) : Prop :=
  Nonempty (Numeric T.val.val d m) ∧ Held T.val.val (0,u) (1,v) ∧
    MultiWalkSource.AllNoLeading sourceDegree T.val.val.length T.val.val.raw

private theorem goodBounded_cross (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    ∃z : NativeSlots T.val.val.val.length,
      nativeFactorCopy T.val.val.val.length z.1=0 ∧
      nativeFactorCopy T.val.val.val.length (T.val.val.val.raw.val z).1=1 := by
  let z : NativeSlots T.val.val.val.length:=⟨.inl ((0 : Fin 2),u),(0 : Fin 1)⟩
  refine ⟨z,rfl,?_⟩
  change nativeFactorCopy T.val.val.val.length
    (T.val.val.val.raw.val
      (⟨.inl ((0 : Fin 2),u),⟨0,by change 0<1;omega⟩⟩ : NativeSlots T.val.val.val.length)).1=1
  rw [T.property.2.1]
  rfl

private theorem goodBounded_deficit_pos (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    1  ≤  nativeDimensionDeficit T.val.val.val.length T.val.val.val.raw := by
  obtain ⟨L⟩:=T.property.1
  obtain ⟨z,hz,hm⟩:=goodBounded_cross u v T
  exact nativeDimensionDeficit_ge_one_of_numeric_crossing T.val.val.val.length
    (fun b=>Fin.last (T.val.val.val.length b)) T.val.val.val.raw L z hz hm

private noncomputable def goodBoundedDeficit (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) : ℕ :=
  (nativeDimensionDeficit T.val.val.val.length T.val.val.val.raw).toNat

private theorem goodBoundedDeficit_cast (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    (goodBoundedDeficit u v T : ℤ)=nativeDimensionDeficit T.val.val.val.length T.val.val.val.raw := by
  unfold goodBoundedDeficit
  exact Int.toNat_of_nonneg (by have h:=goodBounded_deficit_pos u v T;omega)

/-- Actual gate construction, not a supplied classifier or chart. -/
private noncomputable def goodBoundedOwnLayer (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    NativeTerminalLayer (goodBoundedDeficit u v T) N d m :=
  ⟨T.val.val.val,T.val.val.property,T.property.1,T.property.2.2,
    goodBounded_cross u v T,(goodBoundedDeficit_cast u v T).symm⟩

private theorem goodBounded_cap (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    2+∑b : Fin 2,T.val.val.val.length b  ≤  2*(M+1) := by
  have h0:=T.val.property (0 : Fin 2)
  have h1:=T.val.property (1 : Fin 2)
  rw [Fin.sum_univ_two]
  omega

private theorem goodBoundedDeficit_le_cap (u v : Fin 4)
    (T : {T : BoundedTerminal N M //GoodBoundedTerminal (d:=d) (m:=m) u v T}) :
    goodBoundedDeficit u v T  ≤  4*M+6 :=
  nativeTerminalLayer_deficit_le_four_mul_cap_add_six (goodBoundedOwnLayer u v T) M
    (goodBounded_cap u v T)

private abbrev GoodBoundedFamily (M d m : ℕ) (u v : Fin 4) :=
  Σn : Fin (2*M+1),{T : BoundedTerminal n.val M //GoodBoundedTerminal (d:=d) (m:=m) u v T}
private abbrev OwnLayerFamily (M d m : ℕ) :=
  Σδ : Fin (4*M+7),Σn : Fin (640*δ.val+1),NativeTerminalLayer δ.val n.val d m

private noncomputable def goodBoundedToOwnLayer (M d m : ℕ) (u v : Fin 4)
    (Z : GoodBoundedFamily M d m u v) : OwnLayerFamily M d m :=
  ⟨⟨goodBoundedDeficit u v Z.2,by have h:=goodBoundedDeficit_le_cap u v Z.2;omega⟩,
    ⟨⟨Z.1.val,by
        change Z.1.val < 640*goodBoundedDeficit u v Z.2+1
        have h:=nativeTerminalLayer_run_bound (goodBoundedOwnLayer u v Z.2)
        omega⟩,
      goodBoundedOwnLayer u v Z.2⟩⟩

private def goodBoundedForget (M d m : ℕ) (u v : Fin 4) (Z : GoodBoundedFamily M d m u v) :
    Σn : ℕ,State n := ⟨Z.1.val,Z.2.val.val.val⟩
private def ownLayerForget (M d m : ℕ) (Z : OwnLayerFamily M d m) :
    Σn : ℕ,State n := ⟨Z.2.1.val,Z.2.2.val⟩

private theorem goodBoundedForget_injective (M d m : ℕ) (u v : Fin 4) :
    Function.Injective (goodBoundedForget M d m u v) := by
  rintro ⟨n,T⟩ ⟨k,U⟩ h
  have hn : n=k:=Fin.ext (congrArg Sigma.fst h)
  subst k
  have hs : T.val.val.val=U.val.val.val:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have ht : T=U := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hs
  cases ht
  rfl

private theorem goodBoundedToOwnLayer_injective (M d m : ℕ) (u v : Fin 4) :
    Function.Injective (goodBoundedToOwnLayer M d m u v) := by
  intro T U h
  apply goodBoundedForget_injective M d m u v
  exact congrArg (ownLayerForget M d m) h

/-- All actual zero-mass branches are removed EXACTLY. -/
private theorem residualMass_zero_of_not_good (u v : Fin 4) (T : BoundedTerminal N M)
    (h : ¬GoodBoundedTerminal (d:=d) (m:=m) u v T) :
    residualMass T.val.val d m (0,u) (1,v)=0 := by
  by_cases hnum : Nonempty (Numeric T.val.val d m)
  · have hg : ¬(Held T.val.val (0,u) (1,v) ∧
        MultiWalkSource.AllNoLeading sourceDegree T.val.val.length T.val.val.raw) :=
      fun hg=>h ⟨hnum,hg.1,hg.2⟩
    rw [residualMass,ite_eq_right hg]
  · let : IsEmpty (Numeric T.val.val d m):=⟨fun L=>hnum ⟨L⟩⟩
    have hc : Nat.card (Numeric T.val.val d m)=0:=Nat.card_of_isEmpty
    unfold residualMass gaussianMass
    simp only [hc,Nat.cast_zero,zero_mul,ite_self]

private noncomputable def boundedTerminalAbsoluteWeight (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) {N : ℕ} (T : BoundedTerminal N M) : ℝ :=
  |(2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,u) (1,v)*
    terminalFullLengthBox (d:=d) (m:=m) T.val
      ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ))| /
    ((2^N*N.factorial : ℕ) : ℝ)

private noncomputable def ownLayerAbsoluteWeight (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) (Z : OwnLayerFamily M d m) : ℝ :=
  |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse Z.2.2 γ N0 N1 M u v| /
    ((2^Z.2.1.val*Z.2.1.val.factorial : ℕ) : ℝ)

private theorem ownLayerAbsoluteWeight_nonneg (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) (Z : OwnLayerFamily M d m) :
    0  ≤  ownLayerAbsoluteWeight γ N0 N1 M d m u v Z := by
  unfold ownLayerAbsoluteWeight
  positivity

private theorem ownLayerAbsoluteWeight_goodBounded (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) (Z : GoodBoundedFamily M d m u v) :
    ownLayerAbsoluteWeight γ N0 N1 M d m u v (goodBoundedToOwnLayer M d m u v Z)=
      boundedTerminalAbsoluteWeight γ N0 N1 M d m u v Z.2.val := rfl

noncomputable local instance boundedOwn78TerminalFintype (N M : ℕ) :
    Fintype (BoundedTerminal N M):=Fintype.ofFinite _
noncomputable local instance boundedOwn78LayerFintype (δ N d m : ℕ) :
    Fintype (NativeTerminalLayer δ N d m):=Fintype.ofFinite _

private theorem boundedOwn_sum_ite_subtype {A : Type*} [Fintype A]
    (p : A → Prop) [DecidablePred p] (f : A → ℝ) :
    (∑a : A,if p a then f a else 0)=∑a : {a //p a},f a.val := by
  calc
    _=∑a∈Finset.univ.filter p,f a:=(Finset.sum_filter (s:=Finset.univ) p f).symm
    _=_:=Finset.sum_subtype _ (fun a=>by simp) f

private theorem boundedAbsoluteWeight_eq_good_sum (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) :
    (∑n : Fin (2*M+1),∑T : BoundedTerminal n.val M,
      boundedTerminalAbsoluteWeight γ N0 N1 M d m u v T)=
    ∑Z : GoodBoundedFamily M d m u v,
      boundedTerminalAbsoluteWeight γ N0 N1 M d m u v Z.2.val := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _=∑T : BoundedTerminal n.val M,
        if GoodBoundedTerminal (d:=d) (m:=m) u v T then
          boundedTerminalAbsoluteWeight γ N0 N1 M d m u v T else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases hg : GoodBoundedTerminal (d:=d) (m:=m) u v T
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        unfold boundedTerminalAbsoluteWeight
        rw [residualMass_zero_of_not_good u v T hg,zero_mul,mul_zero,abs_zero,zero_div]
    _=_:=boundedOwn_sum_ite_subtype _ _

private theorem boundedAbsoluteWeight_le_ownLayers (γ : ℝ) (N0 N1 M d m : ℕ)
    (u v : Fin 4) :
    (∑n : Fin (2*M+1),∑T : BoundedTerminal n.val M,
      boundedTerminalAbsoluteWeight γ N0 N1 M d m u v T)  ≤ 
    ∑Z : OwnLayerFamily M d m,ownLayerAbsoluteWeight γ N0 N1 M d m u v Z := by
  rw [boundedAbsoluteWeight_eq_good_sum]
  simp_rw [←ownLayerAbsoluteWeight_goodBounded]
  exact Finset.sum_le_sum_of_injOn (goodBoundedToOwnLayer M d m u v)
    (fun _ _ _ _ h=>goodBoundedToOwnLayer_injective M d m u v h)
    (Finset.subset_univ _) (fun _ _=>le_rfl)
    (fun _ _ _=>ownLayerAbsoluteWeight_nonneg γ N0 N1 M d m u v _)

/-- Actual bounded terminals inject into their OWN finite deficit and
run layers. The cap M is only forgotten after full signed responses are
evaluated and exact zero branches removed. No layer-count premise. -/
theorem boundedTerminalInverseResponse_mass_le_own_layers
    (γ : ℝ) (N0 N1 M d m : ℕ) :
    (∑uv : Fin 4×Fin 4,∑n : Fin (2*M+1),
      (∑T : BoundedTerminal n.val M,
        |(2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,uv.1) (1,uv.2)*
          terminalFullLengthBox (d:=d) (m:=m) T.val
            ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ))|)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
    ∑δ : Fin (4*M+7),∑uv : Fin 4×Fin 4,∑n : Fin (640*δ.val+1),
      (∑T : NativeTerminalLayer δ.val n.val d m,
        |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M uv.1 uv.2|)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  calc
    _=∑uv : Fin 4×Fin 4,∑n : Fin (2*M+1),∑T : BoundedTerminal n.val M,
        boundedTerminalAbsoluteWeight γ N0 N1 M d m uv.1 uv.2 T := by
      simp only [boundedTerminalAbsoluteWeight,Finset.sum_div]
    _  ≤  ∑uv : Fin 4×Fin 4,∑Z : OwnLayerFamily M d m,
        ownLayerAbsoluteWeight γ N0 N1 M d m uv.1 uv.2 Z :=
      Finset.sum_le_sum (fun uv _=>boundedAbsoluteWeight_le_ownLayers γ N0 N1 M d m uv.1 uv.2)
    _ = _ := by
      simp only [Fintype.sum_sigma,ownLayerAbsoluteWeight,←Finset.sum_div]
      exact Finset.sum_comm

/-- The full actual bounded-terminal absolute mass is funded by the
finite OWN-deficit alphabet. Deficit zero is genuinely empty. The
polynomial degree cap belongs to the prior exact source identity; this
bound itself is valid for every N0,N1,M. -/
theorem boundedTerminalInverseResponse_mass_le_finite_deficit_sum
    {γ : ℝ} (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ) :
    (∑uv : Fin 4×Fin 4,∑n : Fin (2*M+1),
      (∑T : BoundedTerminal n.val M,
        |(2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,uv.1) (1,uv.2)*
          terminalFullLengthBox (d:=d) (m:=m) T.val
            ![mpInversePolynomial γ N0,mpInversePolynomial γ N1] M (gramFiniteFeatureScale d*γ))|)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
    ∑δ : Fin (4*M+7),if δ.val=0 then 0 else
      4*(d : ℝ)^(-2-(δ.val : ℤ))*nativeTwoTraceCovarianceAlphabet^δ.val*(δ.val : ℝ)^(1282*δ.val) := by
  apply (boundedTerminalInverseResponse_mass_le_own_layers γ N0 N1 M d m).trans
  apply Finset.sum_le_sum
  intro δ _
  by_cases hδ : δ.val=0
  · rw [ite_eq_left hδ]
    have hz :
        (∑uv : Fin 4×Fin 4,∑n : Fin (640*0+1),
          (∑T : NativeTerminalLayer 0 n.val d m,
            |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M uv.1 uv.2|)/
              ((2^n.val*n.val.factorial : ℕ) : ℝ))=0 := by
      apply Finset.sum_eq_zero
      intro uv _
      apply Finset.sum_eq_zero
      intro n _
      let : IsEmpty (NativeTerminalLayer 0 n.val d m):=nativeTerminalLayer_zero_isEmpty
      simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_div]
    let F : ℕ→ℝ := fun e=>
      ∑uv : Fin 4×Fin 4,∑n : Fin (640*e+1),
        (∑T : NativeTerminalLayer e n.val d m,
          |(2*(d : ℝ)⁻¹^2)^2*nativeTerminalInverseResponse T γ N0 N1 M uv.1 uv.2|)/
            ((2^n.val*n.val.factorial : ℕ) : ℝ)
    have he : F δ.val=F 0 := congrArg F hδ
    change F δ.val≤0
    rw [he]
    exact le_of_eq hz
  · rw [ite_eq_right hδ]
    exact nativeTerminalInverseResponse_all_ports_layer_le (by omega : 0 < δ.val)
      hd hm hcal hγ0 hγ1 N0 N1 M

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_inverse_covariance_bound` -/

section

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite OriginalEstimatesProof MPInverse
variable {d m : ℕ}

@[irreducible] noncomputable def nativeInverseTraceVarianceConstant : ℝ :=
  8*((2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet)

theorem nativeInverseTraceVarianceConstant_pos : 0 < nativeInverseTraceVarianceConstant := by
  unfold nativeInverseTraceVarianceConstant nativeTwoTraceCovarianceAlphabet
  positivity

/-- The actual two original inverse-polynomial covariance has dimension
order d^-3. The finite length horizon is justified by the OWN terminal
class ledger, not a degree-dependent multiple of a pointwise estimate. -/
theorem abs_integral_randomTraceCenter_inverse_covariance_le
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 M : ℕ)
    (hp0 : (mpInversePolynomial γ N0).derivative.natDegree  ≤  M)
    (hp1 : (mpInversePolynomial γ N1).derivative.natDegree  ≤  M)
    (hsmall : (2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet*
      (((4*M+7 : ℕ) : ℝ)^1282)/(d : ℝ)  ≤  1/2) :
    |∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v (mpInversePolynomial γ N0)-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w (mpInversePolynomial γ N0) ∂gaussianSample d m)*
      (schurRandomTraceCenter v (mpInversePolynomial γ N1)-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w (mpInversePolynomial γ N1) ∂gaussianSample d m)
      ∂gaussianSample d m|  ≤  nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
  have hdpos : 0 < d:=by omega
  have hsource:=abs_integral_randomTraceCenter_covariance_le_cleanTerminalAbsoluteMass
    (mpInversePolynomial γ N0) (mpInversePolynomial γ N1) M hp0 hp1 hdpos hcal
  have hfamily:=boundedTerminalInverseResponse_mass_le_finite_deficit_sum
    hd hm hcal hγ0 hγ1 N0 N1 M
  change cleanTerminalAbsoluteMass d m (mpInversePolynomial γ N0) (mpInversePolynomial γ N1) M γ  ≤ 
      ∑δ : Fin (4*M+7),if δ.val=0 then 0 else
        4*(d : ℝ)^(-2-(δ.val : ℤ))*nativeTwoTraceCovarianceAlphabet^δ.val*(δ.val : ℝ)^(1282*δ.val) at hfamily
  have henvelope:=finite_covariance_shifted_deficit_envelope_le hdpos
    nativeTwoTraceCovarianceAlphabet_nonneg 1282 hsmall
  have hreindex :
      (∑δ : Fin (4*M+7),if δ.val=0 then 0 else
        4*(d : ℝ)^(-2-(δ.val : ℤ))*nativeTwoTraceCovarianceAlphabet^δ.val*(δ.val : ℝ)^(1282*δ.val))=
      ∑δ∈Finset.range (4*M+7),if δ=0 then 0 else
        4*(d : ℝ)^(-2-(δ : ℤ))*nativeTwoTraceCovarianceAlphabet^δ*(δ : ℝ)^(1282*δ) :=
    Fin.sum_univ_eq_sum_range (fun δ : ℕ=>if δ=0 then 0 else
      4*(d : ℝ)^(-2-(δ : ℤ))*nativeTwoTraceCovarianceAlphabet^δ*(δ : ℝ)^(1282*δ)) (4*M+7)
  apply hsource.trans (hfamily.trans _)
  rw [hreindex]
  unfold nativeInverseTraceVarianceConstant
  exact henvelope

/-- Quantitative variance of the literal original Schur trace center.
Every cancellation occurs before absolute values and the positive
inverse-degree envelope is paid once over its supported range. -/
theorem integral_randomTraceCenter_inverse_variance_le
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N M : ℕ) (hp : (mpInversePolynomial γ N).derivative.natDegree  ≤  M)
    (hsmall : (2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet*
      (((4*M+7 : ℕ) : ℝ)^1282)/(d : ℝ)  ≤  1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v (mpInversePolynomial γ N)-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w (mpInversePolynomial γ N) ∂gaussianSample d m)^2
      ∂gaussianSample d m)  ≤  nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
  have hh:=abs_integral_randomTraceCenter_inverse_covariance_le hd hm hcal hγ0 hγ1 N N M hp hp hsmall
  have hb :
      |∫v : Fin m → Fin d → ℝ,
        (schurRandomTraceCenter v (mpInversePolynomial γ N)-
          ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w (mpInversePolynomial γ N) ∂gaussianSample d m)^2
        ∂gaussianSample d m|  ≤  nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
    simpa only [pow_two] using hh
  exact (le_abs_self _).trans hb

/-- The finite variance condition holds uniformly at the ACTUAL max and
ceiling inverse cap, for every original source satisfying its target
logarithmic budget. Only fixed powers of the cap are spent by dimension. -/
theorem eventually_integral_randomTraceCenter_inverse_variance_le_of_cap
    (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in Filter.atTop,∀ (m N Dv L : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      L  ≤  mpLongInverseCap κ d N  → 
      (∫v : Fin m → Fin d → ℝ,
        (schurRandomTraceCenter v (mpInversePolynomial γ L)-
          ∫w : Fin m → Fin d → ℝ,
            schurRandomTraceCenter w (mpInversePolynomial γ L)
            ∂gaussianSample d m)^2 ∂gaussianSample d m)  ≤ 
        nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
  let K:ℝ:=4*κ+15
  let Z:ℝ:=max 1 ((2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet)
  have hZ1 : 1  ≤  Z:=le_max_left _ _
  have hZ0 : 0  ≤  Z:=by linarith
  have hZ : (2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet  ≤  Z:=le_max_right _ _
  have hratio:=eventually_log_degree_polynomial_ratio_le_half K Z 1282 hZ0
  have hlog : ∀ᶠ d : ℕ in Filter.atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hratio,hlog,Filter.eventually_ge_atTop (2000 : ℕ)] with
    d hratio hlog hd m N Dv L γ hm hcal hγ0 hγ1 hbudget hL
  let D:=4*L+7
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have hcap : (L : ℝ)  ≤  (κ+2)*Real.log (d : ℝ) :=
    (show (L : ℝ)  ≤  (mpLongInverseCap κ d N : ℝ) by exact_mod_cast hL).trans
      (mpLongInverseCap_le_log_multiple_of_budget hκ hlog hbudget)
  have hDlog : (D : ℝ)  ≤  K*Real.log (d : ℝ) := by
    dsimp only [D,K]
    push_cast
    nlinarith only [hcap,hlog]
  have hratioD:=hratio D hDlog
  have hZpow : Z  ≤  Z^1282 := by
    simpa only [pow_one] using pow_le_pow_right₀ hZ1 (show 1  ≤  1282 by decide)
  have hDpow : (D : ℝ)^1282  ≤  ((D : ℝ)+1)^1282 :=
    pow_le_pow_left₀ (Nat.cast_nonneg D) (by linarith) 1282
  have hnum : (2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet*(D : ℝ)^1282  ≤ 
      (Z*((D : ℝ)+1))^1282 := by
    rw [mul_pow]
    exact mul_le_mul (hZ.trans hZpow) hDpow
      (pow_nonneg (Nat.cast_nonneg D) _) (pow_nonneg hZ0 _)
  have hsmall : (2 : ℝ)^1282*nativeTwoTraceCovarianceAlphabet*(D : ℝ)^1282/(d : ℝ)  ≤  1/2 :=
    (div_le_div_of_nonneg_right hnum hdR.le).trans hratioD
  have hp : (mpInversePolynomial γ L).derivative.natDegree  ≤  L :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ 1).trans (mpInversePolynomial_natDegree_le γ L))
  exact integral_randomTraceCenter_inverse_variance_le hd hm hcal hγ0 hγ1 L L hp hsmall


/-- Specialization at the exact actual maximum/ceiling inverse cap. -/
theorem eventually_integral_randomTraceCenter_inverse_long_cap_variance_le
    (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in Filter.atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      (∫v : Fin m → Fin d → ℝ,
        (schurRandomTraceCenter v (mpInversePolynomial γ (mpLongInverseCap κ d N))-
          ∫w : Fin m → Fin d → ℝ,
            schurRandomTraceCenter w (mpInversePolynomial γ (mpLongInverseCap κ d N))
            ∂gaussianSample d m)^2 ∂gaussianSample d m)  ≤ 
        nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
  filter_upwards [eventually_integral_randomTraceCenter_inverse_variance_le_of_cap κ hκ] with
    d hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  exact hd m N Dv (mpLongInverseCap κ d N) γ hm hcal hγ0 hγ1 hbudget le_rfl

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end
