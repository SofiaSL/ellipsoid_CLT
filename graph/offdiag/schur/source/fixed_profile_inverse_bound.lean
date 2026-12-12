import graph.offdiag.gram.finite.window_remainder
import graph.offdiag.schur.root.inverse
import graph.offdiag.schur.tensor_bessel_norm
import graph.offdiag.schur.root.h2_angular_receiver
import graph.offdiag.schur.source.paired_root
import graph.offdiag.schur.source.centered
import graph.offdiag.schur.source.uncentered_energy_terminal_boxes
import graph.offdiag.schur.source.weighted_profile_count

/-!
# Fixed profile inverse bound

This module collects the following parts, each in its own section:

- `inverse_geometric`
- `energy_original_degree_cap`
- `fixed_profile_inverse_bound`
-/

/-! ## `inverse_geometric` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

/-- The prefix annihilation uses the literal source response order before
applying the genuine finite-feature independent-gap Bessel inequality. -/
theorem gramIndependentGapWeightSeries_inverse_geometric_sq {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (L k : ℕ) :
    (gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2  ≤ 
      (1922*(31/32 : ℝ)^k)^2 := by
  have hh := gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1
    (mpInverseResponseTail γ L k) {k}
    (fun x hx => mpInverseResponseTail_window_decay hγ hγ1 hx L k)
  simp only [Finset.sum_singleton] at hh
  rw [←mpInverseResponseTail_root_response γ L k] at hh
  nlinarith only [hh]

/-- Genuine source-response decay, including k=0 and every actual inverse
cutoff. Its endpoint polynomial is always the ordinary original p_L. -/
theorem gramIndependentGapWeightSeries_inverse_geometric_abs {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (L k : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^k*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))|  ≤ 
      1922*(31/32 : ℝ)^k := by
  have hh := gramIndependentGapWeightSeries_inverse_geometric_sq hd hm hcal hγ hγ1 L k
  have hW : 0  ≤  gramFiniteFeatureScale d*γ := mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1 < d)).le (by linarith)
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _=(gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional
      (mpInversePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2 := by
      rw [mul_pow,←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
    _ ≤ _ := hh

/-- Complete signed shared-coordinate box. The same run enters both its
actual endpoints, including twice at an OPEN loop. No profile-size or
source-injectivity premise is introduced into this analytic lemma. -/
theorem gramIndependentGapWeightSeries_inverse_clean_box_scaled
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E  →  V) (base : V  →  ℕ) (cutoff : V  →  ℕ) (M : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(∑v : V,base v)*
      (∑x : E  →  Fin (M+1),(gramFiniteFeatureScale d*γ)^(∑e : E,(x e).val)*
        ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff v))
          (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e => (x e).val))))|  ≤ 
      (1922 : ℝ)^Fintype.card V*(17 : ℝ)^Fintype.card E := by
  have hW : 0  ≤  gramFiniteFeatureScale d*γ := mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1 < d)).le (by linarith)
  have hh := root_geometric_contraction src tgt base (gramFiniteFeatureScale d*γ)
    (31/32) hW (by norm_num) (by norm_num) (fun _ => 1922) (fun _ => by norm_num)
    (fun v k => mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff v))
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))
    (fun v k => gramIndependentGapWeightSeries_inverse_geometric_abs hd hm hcal hγ hγ1 (cutoff v) k) M
  simp only [Finset.prod_const,Finset.card_univ] at hh
  have ht : (31/32 : ℝ)^(∑v : V,base v)  ≤  1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hg : (((1-(31/32 : ℝ)^2)⁻¹))^Fintype.card E  ≤  (17 : ℝ)^Fintype.card E :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (1922 : ℝ)^Fintype.card V*(31/32 : ℝ)^(∑v : V,base v)*
      (((1-(31/32 : ℝ)^2)⁻¹))^Fintype.card E := hh
    _ ≤ (1922 : ℝ)^Fintype.card V*1*(17 : ℝ)^Fintype.card E :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hg (by positivity) (by positivity)
    _=_ := by ring

/-- Keep the EXACT physical base factor for cancellation with the actual
row-completion/aspect mass; a coarse 4^base estimate loses source budget. -/
theorem gramIndependentGapWeightSeries_inverse_clean_box_abs_le
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E  →  V) (base : V  →  ℕ) (cutoff : V  →  ℕ) (M : ℕ) :
    |∑x : E  →  Fin (M+1),(gramFiniteFeatureScale d*γ)^(∑e : E,(x e).val)*
      ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff v))
        (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (incidentMode src tgt base v (fun e => (x e).val)))|  ≤ 
      (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^(∑v : V,base v)*
        ((1922 : ℝ)^Fintype.card V*(17 : ℝ)^Fintype.card E) := by
  let b := ∑v : V,base v
  let r := Real.sqrt (gramFiniteFeatureScale d*γ)
  let z := ∑x : E  →  Fin (M+1),(gramFiniteFeatureScale d*γ)^(∑e : E,(x e).val)*
    ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff v))
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
        (incidentMode src tgt base v (fun e => (x e).val)))
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos
    (gramFiniteFeatureScale_pos (by omega : 1 < d)) (by linarith))
  have hh := gramIndependentGapWeightSeries_inverse_clean_box_scaled hd hm hcal hγ hγ1 src tgt base cutoff M
  change |r^b*z|  ≤  _ at hh
  rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le b)] at hh
  change |z|  ≤  r⁻¹^b*((1922 : ℝ)^Fintype.card V*(17 : ℝ)^Fintype.card E)
  calc
    _=r⁻¹^b*(r^b*|z|) := by rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hr.ne',one_pow,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `energy_original_degree_cap` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass
open GramRankOne InitialWrapHermite SchurSourcePhysical MPInverse
variable {J : Type} [Fintype J]

/-- The computed OWN surplus has a genuine finite physical-row cap,
even for a zero palette. Root classes lie in the actual circle classes. -/
theorem pairedRootOwnSurplus_le_twice_physicalRows
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    pairedRootOwnSurplus τ l P  ≤  2*Nat.card (Row τ l) := by
  have hgc := rootConstraintComponents_card_le_circle_classes τ l (fun _=>0) P
  rw [schurPhysicalRow_card]
  unfold pairedRootOwnSurplus generatedComponentDeficit
  omega

/-- Literal original degree support controls only the EXCESS range;
it never replaces the original baseline source/profile allowance. -/
theorem pairedRootOwnSurplus_le_at_length_cap
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (T : ℕ) (hl : ∀i,l i ≤ T) :
    pairedRootOwnSurplus τ l P  ≤ 
      2*((∑i : Copy J,(τ i).squares)+Fintype.card (Copy J)*T+Fintype.card (Copy J)) := by
  have hsum : (∑i : Copy J,l i)  ≤  Fintype.card (Copy J)*T := by
    apply (Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hl i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have h := pairedRootOwnSurplus_le_twice_physicalRows τ l P
  rw [schurPhysicalRow_card] at h
  omega

/-- This is the actual finite inverse-polynomial coefficient expansion,
using its proved polynomial degree rather than an artificial length cap. -/
theorem pairedRootOwnSurplus_inverse_degree_cap
    (τ : Copy J  →  FramedShape) (γ : ℝ) (cutoff : Copy J  →  ℕ) (T : ℕ)
    (hT : ∀i,cutoff i ≤ T)
    (L : SourceEnergyLengths (fun i=>mpInversePolynomial γ (cutoff i)))
    (P : RawPairing τ (fun i=>(L i).val) (fun _=>0)) :
    pairedRootOwnSurplus τ (fun i=>(L i).val) P  ≤ 
      2*((∑i : Copy J,(τ i).squares)+Fintype.card (Copy J)*T+Fintype.card (Copy J)) := by
  apply pairedRootOwnSurplus_le_at_length_cap τ (fun i=>(L i).val) P T
  intro i
  exact (Nat.le_of_lt_succ (L i).isLt).trans
    ((mpInversePolynomial_natDegree_le γ (cutoff i)).trans (hT i))

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass

end

/-! ## `fixed_profile_inverse_bound` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource FiniteUniformAverage MPInverse
open MultiWalkSource.RawCleanUnitState SourceClean SourceClean.ResponseBoxes SourceClean.CenteredSupport
variable {I : Type} [Fintype I] {d m : ℕ}

private noncomputable def fixedTerminalMarked (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
    MarkedGapTerminal (MultiWalkChart.sourceDegree τ (fun _=>0))
      (MultiWalkChart.sourceAttachment τ) N := ⟨T.val.val,T.val.property.1⟩

/-- Literal complete ordinary-polynomial inverse box on this SAME actual
terminal. Its physical base is sum(l), without a held-ROOT shift. -/
noncomputable def fixedTerminalInverseResponseBox (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (γ : ℝ) (cutoff : I  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l q u N d m) : ℝ :=
  terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0)
    (fixedTerminalMarked τ l q u N d m T)
    (fun b=>mpInversePolynomial γ (cutoff b)) M (gramFiniteFeatureScale d*γ)

noncomputable def fixedTerminalInverseResponseTerm (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (γ : ℝ) (cutoff : I  →  ℕ) (M : ℕ) (a : Fin d)
    (T : FixedTerminalLayer τ l q u N d m) : ℝ :=
  signedMass (m:=m) τ (fun _=>0) T.val.val (fun _=>some a)*
    fixedTerminalInverseResponseBox τ l q u N d m γ cutoff M T

private theorem fixedTerminal_weight_eq (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (γ a : ℝ) (T : FixedTerminalLayer τ l q u N d m) :
    fixedTerminalAspectPhysicalWeight τ l q u N d m γ a T=
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val))))/(Real.sqrt (a*γ))^(∑b : I,l b) := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

/-- The actual whole signed palette supplies its dimension exponent and
SAME-raw aspect power. OWN-u is computed, not imposed as a gap inequality. -/
theorem fixedTerminal_signedMass_abs_le_own_dimension
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u N d m : ℕ) (hcopies : Fintype.card I=2*q)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (T : FixedTerminalLayer τ l q u N d m) (a : Fin d) :
    |signedMass (m:=m) τ (fun _=>0) T.val.val (fun _=>some a)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val))))*(d : ℝ)^(-((q : ℤ)+(u : ℤ))) := by
  let X := T.val.val
  have hX : CenteredTerminalSupport τ X d m :=
    ⟨T.val.property.2.1,T.val.property.2.2.1,T.val.property.2.2.2.1⟩
  have hm := signedMass_traceFree_abs_le_component_dimension τ hd hcal X a hX
  let P : OccupiedActualReducedRaw τ X.length d m :=
    ⟨actualRaw τ (fun _=>0) X,hX.1,hX.2.1.1,hX.2.1.2⟩
  have hu := recordSurplus_spec τ X.length hshape P q hcopies hX.2.2
  have hPu : recordSurplus τ X.length P.val q=u := T.val.property.2.2.2.2
  rw [hPu] at hu
  dsimp only [P] at hu
  have he : 1-generatedComponentDeficit τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X)=
      -((q : ℤ)+(u : ℤ)) := by omega
  rw [he] at hm
  exact hm

private theorem abs_sum_le_instance_transport {X : Type} {FX GX : Fintype X}
    (f : X → ℝ) (C : ℝ) (h : |∑ x ∈ @Finset.univ X FX, f x| ≤ C) :
    |∑ x ∈ @Finset.univ X GX, f x| ≤ C := by
  have hx : FX=GX := Subsingleton.elim _ _
  cases hx
  exact h

/-- The genuine inverse polynomial response controls the COMPLETE shared
coordinate box. Arbitrary actual source/target incidences and every copy
cutoff are allowed; the finite box cutoff disappears by geometric decay. -/
theorem fixedTerminalInverseResponseBox_abs_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (q u N d m : ℕ)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I  →  ℕ) (M : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
    |fixedTerminalInverseResponseBox τ l q u N d m γ cutoff M T|  ≤ 
      ((Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹)^(∑b : I,l b)*
        ((1922 : ℝ)^Fintype.card I*(17 : ℝ)^N) := by
  let Z := fixedTerminalMarked τ l q u N d m T
  have he (b : I) (f : Fin N  →  Fin (M+1)) :
      incidentMode Z.val.source Z.val.target Z.val.length b (fun i=>(f i).val)=
        sourceFullLengthProfile τ (fun _=>0) Z (fun i=>(f i).val) b := by
    rw [incidentMode_eq_full_sum Z.val.source Z.val.target Z.val.length b
      (fun i : Fin N => (f i).val)]
    rfl
  have h := gramIndependentGapWeightSeries_inverse_clean_box_abs_le hd hm hcal hγ0 hγ1
    Z.val.source Z.val.target Z.val.length cutoff M
  have hEq : fixedTerminalInverseResponseBox τ l q u N d m γ cutoff M T=
      ∑f : Fin N  →  Fin (M+1),(gramFiniteFeatureScale d*γ)^(∑i : Fin N,(f i).val)*
        ∏b : I,mpSeriesCoefficientFunctional (mpInversePolynomial γ (cutoff b))
          (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode Z.val.source Z.val.target Z.val.length b (fun i=>(f i).val))) := by
    unfold fixedTerminalInverseResponseBox terminalSourceResponseBox ordinarySourceResponseProduct
    apply Finset.sum_congr rfl
    intro f hf
    refine congrArg₂ (· * ·) rfl ?_
    apply Finset.prod_congr rfl
    intro b hb
    rw [he b f]
  have hL : Z.val.length=l := T.property
  rw [hEq]
  apply abs_sum_le_instance_transport
  simpa only [hL,Fintype.card_fin] using h

/-- Pointwise bound AFTER both the entire palette and the entire signed
ordinary response box. The source factor has exactly2 runs per square;
row/aspect/physical weight remains available for profile-local funding. -/
theorem fixedTerminalInverseResponseTerm_abs_le_weight
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u N d m : ℕ) (hcopies : Fintype.card I=2*q)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I  →  ℕ) (M : ℕ) (T : FixedTerminalLayer τ l q u N d m) (a : Fin d) :
    |fixedTerminalInverseResponseTerm τ l q u N d m γ cutoff M a T|  ≤ 
      ((d : ℝ)^(-((q : ℤ)+(u : ℤ)))*(1922 : ℝ)^Fintype.card I*
        (17 : ℝ)^terminalRunHorizon τ u)*
          fixedTerminalAspectPhysicalWeight τ l q u N d m γ (gramFiniteFeatureScale d) T := by
  let R := Nat.card (Quotient (rowSetoid τ T.val.val.length (fun _=>0)
    (actualRaw τ (fun _=>0) T.val.val)))
  let F := ∑b : I,l b
  let r := Real.sqrt (gramFiniteFeatureScale d*γ)
  let D := (d : ℝ)^(-((q : ℤ)+(u : ℤ)))
  have hγ : 0  ≤  γ/2 := by linarith
  have hD : 0  ≤  D := zpow_nonneg (Nat.cast_nonneg d) _
  have hweight : 0  ≤  fixedTerminalAspectPhysicalWeight τ l q u N d m γ (gramFiniteFeatureScale d) T := by
    rw [fixedTerminal_weight_eq]
    exact div_nonneg (pow_nonneg hγ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  have hmass := fixedTerminal_signedMass_abs_le_own_dimension τ l hshape q u N d m hcopies
    (by omega : 0 < d) hcal T a
  have hbox := fixedTerminalInverseResponseBox_abs_le τ l q u N d m hd hm hcal hγ0 hγ1 cutoff M T
  have hN := terminalLayer_runs_le τ hshape q u N d m hcopies T.val
  have h17 : (17 : ℝ)^N  ≤  (17 : ℝ)^terminalRunHorizon τ u :=
    pow_le_pow_right₀ (by norm_num) hN
  unfold fixedTerminalInverseResponseTerm
  rw [abs_mul]
  calc
    _ ≤ ((γ/2)^R*D)*(r⁻¹^F*((1922 : ℝ)^Fintype.card I*(17 : ℝ)^N)) :=
      mul_le_mul hmass hbox (abs_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) hD)
    _=(D*(1922 : ℝ)^Fintype.card I*(17 : ℝ)^N)*
        fixedTerminalAspectPhysicalWeight τ l q u N d m γ (gramFiniteFeatureScale d) T := by
      rw [fixedTerminal_weight_eq,inv_pow]
      dsimp only [R,F,r,D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h17 (mul_nonneg hD (by positivity))) hweight

/-- COMPLETE actual fixed-profile OWN-u analytic sum. The unique ALL-label
normalization is canceled once by the proved weighted terminal count. There
is NO factor counting run indices or either finite polynomial cutoff. -/
theorem fixedTerminal_inverse_response_normalized_sum_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u d m D : ℕ) (hcopies : Fintype.card I=2*q)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : I  →  ℕ) (M : ℕ) (a : Fin d) :
    letI : ∀N,Fintype (FixedTerminalLayer τ l q u N d m) :=
      fun N=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape q u N d m)
    (∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l q u N d m,
        |fixedTerminalInverseResponseTerm τ l q u N d m γ cutoff M a T|)/runLabelNormalizer N)  ≤ 
      (d : ℝ)^(-((q : ℤ)+(u : ℤ)))*(1922 : ℝ)^Fintype.card I*
        (17 : ℝ)^terminalRunHorizon τ u*(compressedRecordPool τ l (386*u) : ℝ)*
          Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : I,l b)) := by
  let (N : ℕ) : Fintype (FixedTerminalLayer τ l q u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape q u N d m)
  let A := (d : ℝ)^(-((q : ℤ)+(u : ℤ)))*(1922 : ℝ)^Fintype.card I*
    (17 : ℝ)^terminalRunHorizon τ u
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hfeature : 0 < gramFiniteFeatureScale d := gramFiniteFeatureScale_pos (by omega : 1 < d)
  have hcount := fixedTerminalLayer_aspect_physical_normalized_sum_le τ l hshape
    q u d m D hcopies γ (gramFiniteFeatureScale d) hγ0 hγ1 hfeature
  calc
    _ ≤ ∑N∈Finset.range (D+1),A*
        ((∑T : FixedTerminalLayer τ l q u N d m,
          fixedTerminalAspectPhysicalWeight τ l q u N d m γ (gramFiniteFeatureScale d) T)/
            runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun T _=>fixedTerminalInverseResponseTerm_abs_le_weight
        τ l hshape q u N d m hcopies hd hm hcal hγ0 hγ1 cutoff M T a)
    _=A*(∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l q u N d m,
          fixedTerminalAspectPhysicalWeight τ l q u N d m γ (gramFiniteFeatureScale d) T)/
            runLabelNormalizer N) := by rw [Finset.mul_sum]
    _ ≤ A*((compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : I,l b))) :=
      mul_le_mul_of_nonneg_left hcount hA
    _=_ := by dsimp only [A];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord

end
