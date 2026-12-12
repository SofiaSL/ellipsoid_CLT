import proof.polynomial.vertical.created.trace
import graph.polynomial.vertical.initial_expansion
import graph.polynomial.vertical.wrap_hessian
import proof.polynomial.vertical.initial_hilbert
import graph.polynomial.vertical.created_fourth
import proof.vertical.long_single_image_probability
import proof.vertical.long_single_ward

/-!
# Witness

This module collects the following parts, each in its own section:

- `words`: Fourth moment of the signed created field on horizontal words
- `witness`: The signed single-coordinate source before projection
-/

/-! ## `words` -/

section

/-! # Fourth moment of the signed created field on horizontal words -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open Quantitative ProperRecursion InitialWrapHermite HorizontalChainMoments
  OriginalEstimatesProof MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def freshCreatedLinear (v : Fin m → Fin d → ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => freshCreatedEntry τ v)

theorem freshCreatedLinear_eq_eval (v : Fin m → Fin d → ℝ) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (hc : ∀τ∈H.support,τ.RegularColumns) :
    freshCreatedLinear v H = evalPolyMatrix (fun rc => v rc.1 rc.2) (jointCreatedOperator (framedPolynomial d m H)) := by
  simp only [framedPolynomial,freshCreatedLinear,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  exact Finset.sum_congr rfl fun τ hτ => congrArg (H τ • ·) (freshCreatedEntry_eq_eval τ (hr τ hτ) (hc τ hτ) v)

private theorem framedWord_rows (w : Fin j → f.support) : (framedWord w).DegreeFourRows := by
  apply FramedShape.chain_degreeFourRows
  intro X hX
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hX
  exact Cactus.encode_degreeFourRows _

private theorem price_sum (f : DerivationTree →₀ ℝ) (j d m : ℕ) :
    (∑ w : Fin 4 → Fin j → f.support,(∏ b,coeff (w b))*freshTracePrice (fun b => framedWord (w b)) d m) =
      ∑ k : Fin 4 → Fin 5, if ∀b,k b≠0 then ∑x : Raw f j d m,rawTerm k x else 0 := by
  classical
  unfold freshTracePrice
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ∀b,k b≠0
  · simp only [ite_eq_left hk,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [rawTerm]
    split <;> simp [mul_assoc,Finset.mul_sum]
  · simp [hk]

/-- Signed coefficients are combined only after the original marked
trace was expanded at each copy. This bound also applies to a
single encoded tree, as occurs at positive vertical depth. -/
theorem fresh_chain_le_raw (f : DerivationTree →₀ ℝ) (j d m : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, ‖freshCreatedLinear v (properHorizontalChain f j)‖^4 ∂gaussianSample d m) ≤
      2^4*(∑ k : Fin 4 → Fin 5, if ∀b,k b≠0 then ∑x : Raw f j d m,rawTerm k x else 0) := by
  let w := fun a : Fin j → f.support => ∏i,f (a i).val
  let Y := fun (a : Fin j → f.support) (v : Fin m → Fin d → ℝ) => freshCreatedEntry (framedWord a) v
  let X := fun v : Fin m → Fin d → ℝ => ∑ a,w a • Y a v
  have hX (v : Fin m → Fin d → ℝ) : freshCreatedLinear v (properHorizontalChain f j)=X v := by
    simp only [X,w,Y,properHorizontalChain,map_sum,freshCreatedLinear,Finsupp.linearCombination_single,framedWord]
  have hsym (v) : (X v).IsSymm := by
    change (X v)ᵀ=X v
    simp only [X,Y,Matrix.transpose_sum,Matrix.transpose_smul,(freshCreatedEntry_isSymm _ _).eq]
  have hpoly (i k : Fin d) : IsPolyFn (fun v => X v i k) := by
    simp only [X,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun a _ => (freshCreatedEntry_poly (framedWord a) i k).smul _)
  simp_rw [hX]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((IsPolyFn.trace_pow hpoly 4).integrable)
    (Filter.Eventually.of_forall fun v => norm_even_le_symmetric_trace (hsym v) (by decide : 0<2))).trans
  change (∫v,( (∑a,w a • Y a v)^4).trace ∂gaussianSample d m)≤_
  rw [integral_finite_sum_trace_pow_eq_words w Y (fun a => freshCreatedEntry_poly (framedWord a)) 4,
    ←price_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := fresh_trace_bounds (d:=d) (m:=m) (fun i => framedWord (a i)) (fun i => framedWord_rows (a i))
  have hab : ∏i,w (a i) ≤ ∏i,coeff (a i) := by
    apply (le_abs_self _).trans_eq
    simp only [Finset.abs_prod,w,coeff]
  apply (mul_le_mul hab h.2 h.1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans_eq
  ring

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `witness` -/

section

/-! # The signed single-coordinate source before projection

Both the horizontal arities and the vertical depths are summed at their
actual cutoffs. The same source is used in the Gram projection.
-/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalTailVariance
  InitialRootedWick.SourcePins HorizontalSpaceSupport VerticalLongNormalOccupied MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect FreshBoundaryCovariance RemainingScaffold.RadialCoefficientTransfer

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def signedCreatedField {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (L : ℕ) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (-finiteSignedActualStemPolynomial H L))

theorem signedCreated_symm {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (L : ℕ) :
    (signedCreatedField H v L).IsSymm := by
  change (signedCreatedField H v L)ᵀ=signedCreatedField H v L
  simp only [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem,
    Matrix.transpose_sum,Matrix.transpose_smul,(principalCreatedSource_isSymm _ _ _).eq]

private theorem created_stem_chain {d m S N : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (j l : ℕ) (hj : 2 ≤ j) (hN : 2*(j*S+l)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∫v : Fin m → Fin d → ℝ, ‖principalCreatedSource (properHorizontalChain f j) v l‖^4 ∂gaussianSample d m) ≤ 2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ)) := by
  let H := properHorizontalChain f j
  let p := boundarySourceDepth l
  have hg := horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f j hf hj)
  have hr := sourceMap_degreeFourRows H hg p
  have hc (τ : FramedShape) (hτ : τ∈(sourceMap H p).support) : τ.RegularColumns := by
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
    have hh := InitialRootedWick.horizontal_source_regularColumns (hg _ hσ)
    cases p with
    | none => exact hh
    | some n => exact FramedShape.stem_regularColumns n (FramedShape.wrap_regularColumns hh)
  have he (v : Fin m → Fin d → ℝ) :
      ‖principalCreatedSource (properHorizontalChain f j) v l‖=‖freshCreatedLinear v (sourceMap H p)‖ := by
    rw [freshCreatedLinear_eq_eval _ _ hr hc]
    simp only [principalCreatedSource,stemSourcePolynomial_eq_sourceMap,map_neg,norm_neg,H,p]
  simp_rw [he]
  have bound (g : DerivationTree →₀ ℝ) (a U : ℕ) (ha : 0< a) (hU : 2*(a*U)+1 ≤ N)
      (hproper : ∀t∈g.support,Cactus.Proper t) (hsize : ∀t∈g.support,t.cost ≤ U) (hmass : orderedMass γ g ≤ 1) :=
    (fresh_chain_le_raw g a d m).trans (mul_le_mul_of_nonneg_left
      (fresh_raw_fourth_le hd hγ hcal hproper hsize hmass ha hU hm hm' hNm hNd hvol hlarge) (by norm_num : (0:ℝ) ≤ 2^4))
  cases l with
  | zero =>
    change (∫v : Fin m → Fin d → ℝ,‖freshCreatedLinear v (sourceMap H none)‖^4 ∂gaussianSample d m) ≤ _
    rw [sourceMap_none]
    exact bound f j S (by omega) (by simpa using hN) hf hs hv
  | succ n =>
    change (∫v : Fin m → Fin d → ℝ,‖freshCreatedLinear v (sourceMap (properHorizontalChain f j) (some n))‖^4
      ∂gaussianSample d m) ≤ _
    rw [←stemWordInput_chain f (by omega : 0< j) n]
    exact bound _ 1 (j*S+n+1) (by decide) (by simpa [Nat.add_assoc] using hN)
      (stemWordInput_proper f hj hf n) (stemWordInput_cost f j n S hs) (stemWordInput_mass_le hγ hu f hv j n)

theorem signedCreated_fourth {d m D S L N : ℕ} (hd : 1 ≤ d) {γ B : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (b : ℕ→ℝ) (hB : 0 ≤ B) (hb : ∀j,|b j| ≤ B) (hN : 2*(D*S+L)+1 ≤ N)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∫v : Fin m → Fin d → ℝ,‖signedCreatedField (properHorizontalPolynomial b D f) v L‖^4 ∂gaussianSample d m) ≤ (L+1:ℝ)^4*(((D+1:ℝ)*B)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ)))) := by
  let H := properHorizontalPolynomial b D f
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let A := 2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have coord (l : ℕ) (v : Fin m → Fin d → ℝ) (X : FramedCombination) :
      principalCreatedSource X v l = -principalCreatedStemSourceLinear v l X := by
    simp only [principalCreatedSource,principalCreatedStemSourceLinear_apply,map_neg]
  have hI (l : ℕ) (X : FramedCombination) : Integrable (fun v : Fin m → Fin d → ℝ => ‖principalCreatedSource X v l‖^4) (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow _ (principalCreatedSource_isPolyFn X l) 4
  have hdepth (l : ℕ) (hl : l ≤ L) :
      (∫v : Fin m → Fin d → ℝ, ‖principalCreatedSource H v l‖^4 ∂gaussianSample d m) ≤ ((D+1:ℝ)*B)^4*A := by
    have hlin (v : Fin m → Fin d → ℝ) : principalCreatedSource H v l =
        ∑j∈s,b j.val • principalCreatedSource (properHorizontalChain f j.val) v l := by
      simp only [coord,H,properHorizontalPolynomial,map_sum,map_smul,Finset.sum_neg_distrib,smul_neg,s]
    simp_rw [hlin]
    apply integral_weighted_matrix_fourth_le s (fun j => b j.val) _ hA
    · calc
        _ ≤ ∑_j∈s,B := Finset.sum_le_sum fun j _ => hb j.val
        _ ≤ ∑ _j : Fin (D+1),B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hB)
        _ = _ := by simp
    · exact fun j _ => hI l _
    · intro j hj
      have hn : j.val*S+l ≤ D*S+L := Nat.add_le_add (Nat.mul_le_mul_right S (by omega : j.val ≤ D)) hl
      exact created_stem_chain hd hγ hu hcal f hf hs hv j l (Finset.mem_filter.mp hj).2 (by omega)
        hm hm' hNm hNd hvol hlarge
  simp only [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  apply integral_weighted_matrix_fourth_le _ _ _ (mul_nonneg (pow_nonneg (by positivity) _) hA)
  · simp
  · exact fun l _ => hI l H
  · exact fun l hl => hdepth l (by have := Finset.mem_range.mp hl; omega)

theorem created_witness_volume {d L : ℕ} (hT : L ≤ K d) :
    2*((12*K d+2)*polynomialWitness.size d+L)+1 ≤ horizontalProfileVolume d := by
  let S := polynomialWitness.size d
  let N := horizontalProfileVolume d
  let D := 12*K d+2
  have hS : K d ≤ S := by
    have hs := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).1
    change polynomialSizeCutoff*(K d:ℝ) ≤ (S:ℝ) at hs
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg (K d) (α:=ℝ))
      (by norm_num [polynomialSizeCutoff] : 1≤ polynomialSizeCutoff)).trans hs)
  have hN : 2*(D*S+L)+1 ≤ N := by
    have hen : D*S+L ≤ polynomialEscapeLength K d*S+S :=
      Nat.add_le_add (Nat.mul_le_mul_right S (polynomialEscapeLength_ge K d)) (hT.trans hS)
    change 2*(D*S+L)+1 ≤ 2*S*(polynomialEscapeLength K d+1)+1
    rw [show 2*S*(polynomialEscapeLength K d+1)=2*(polynomialEscapeLength K d*S+S) by ring]
    omega
  exact hN

/-- On the full polynomial witness, the signed field before Gram projection
has radius K⁻⁴ and failure O(K²⁴ d⁻¹ᐟ³). -/
theorem signed_created_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (signedCreatedField (horizontalSource c d) v (T d)) (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C : ℝ := 2^4*75^4*2^4*5^4*2
  have hlim := (polynomialDegree.pow_div_dimension 24 (t:=1/3) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := hlim.const_mul C
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal he) (.of_forall fun _ => zero_le)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/420)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,hv,horizontalProfile_sample_dimensions,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop ((2:ℝ)^10000),eventually_ge_atTop (8:ℕ),
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg h1 hvar hdim hvol hlarge hd hT hk
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let N := horizontalProfileVolume d
  let L := T d
  let k : ℝ := K d
  let H := horizontalSource c d
  let X := fun v : Fin (m d) → Fin d → ℝ => signedCreatedField H v L
  let r := finiteForcingRadius d
  have hNd : 2*N ≤ d := hdim.2.2.1
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hdim.1
  have hl := (le_div_iff₀ (sq_pos_of_pos hdpos)).mp hg.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp hg.2
  have hm : d^2 ≤ 8*m d := by exact_mod_cast (show (d:ℝ)^2 ≤ 8*m d by linarith only [hl])
  have hm' : m d ≤ d^2 := by exact_mod_cast (show (m d:ℝ) ≤ (d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hNm : 2*N ≤ m d := by
    have hh := Nat.mul_le_mul_right d hd
    rw [←pow_two] at hh
    omega
  have hN : 2*(D*S+L)+1 ≤ N := created_witness_volume hT.2.2
  have hk' : 1 ≤ k := by dsimp only [k];exact_mod_cast hk
  have hr : 0< r := by dsimp [r,finiteForcingRadius]; positivity
  have hD : (D:ℝ)+1≤15*k := by dsimp only [D,k]; push_cast; linarith only [hk']
  have hL : (L:ℝ)+1≤2*k := by
    have h : (L:ℝ)≤ k := by dsimp only [L,k]; exact_mod_cast hT.2.2
    linarith
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hmass := signedCreated_fourth (D:=D) (L:=L) hdim.1 (γ:=aspect d (m d))
    (by unfold aspect;positivity) (hg.2.trans (by norm_num)) (by unfold aspect; apply le_of_eq;ring) _
    (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar
    (activationCoefficients (K d)) (by norm_num : (0:ℝ)≤5) (activationCoefficients_abs_le _) hN hm hm' hNm hNd hvol hlarge
  have hi : Integrable (fun v => ‖X v‖^4) (gaussianSample d (m d)) :=
    integrable_polynomial_matrix_norm_pow _ (fun i j =>
      ⟨jointCreatedOperator (-finiteSignedActualStemPolynomial H L) i j,fun _ => rfl⟩) 4
  have hbad := (hi.div_const (r^4)).measure_le_integral
    (.of_forall fun v => div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_pos hr 4).le)
    (s := {v | ¬QFBound (X v) r}) (fun v hh => by
      have he : r<‖X v‖ := lt_of_not_ge fun hn => hh (qfBound_of_symmetric_operatorNorm (signedCreated_symm H v L) hn)
      exact (one_le_div (pow_pos hr 4)).mpr (pow_le_pow_left₀ hr.le he.le _))
  apply hbad.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hmass (pow_pos hr 4).le).trans
  change (L+1:ℝ)^4*(((D+1:ℝ)*5)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ))))/(1/k^4)^4 ≤ _
  calc
    _ ≤ (2*k)^4*((15*k*5)^4*(2^4*((5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ))))/(1/k^4)^4 := by gcongr
    _ = C*(k^24/(d:ℝ)^(1/3:ℝ)) := by
      dsimp only [C]
      rw [Real.rpow_neg hdpos.le]
      field_simp
      ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
