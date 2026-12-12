import graph.clean.weighted_fiber_mass
import graph.proper.correction
import graph.k2.graph_noise_allocation
import graph.terminal.metadata_smallness

/-!
# Terminal radius

This module collects the following parts, each in its own section:

- `clean_code_mass`: Weighted alphabet with the primary stream at the actual word cost
- `clean_code_alphabet`: The single finite alphabet used by the sharp weighted code sum
- `clean_radius`: Cost-two radius for the complete weighted finite code alphabet
- `clean_pair_count_sum`: Summing every possible number of actual clean pairs
- `terminal_radius`: The weighted terminal alphabet at the original full-word scale
-/

/-! ## `clean_code_mass` -/

section

/-!
# Weighted alphabet with the primary stream at the actual word cost

Every binary primary vector is summed at half the actual unmatched word
cost. Its cardinal is absorbed into the aspect weight before the unmatched
coefficient sum. The complete clean payload alphabet retains one exact
variance factor per clean packet.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords ProperOrbitCoefficientMass

theorem binary_half_cost_le_sqrt (r : ℕ) :
    (2 : ℝ)^(r/2) ≤ Real.sqrt ((2 : ℝ)^r) := by
  have hsq : ((2 : ℝ)^(r/2))^2 ≤ (2 : ℝ)^r := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2^r)
  have h0 := Real.sqrt_nonneg ((2 : ℝ)^r)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r/2)]

/-- The primary stream spends the two-valued square budget only at the
word's actual cost, preserving the independent L1 bound. -/
theorem primary_discountedWord_le_joint {u : ℕ} {f : DerivationTree →₀ ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin u → f.support) :
    (2 : ℝ)^((∑ i, ((w i).val).cost)/2) * discountedWord (γ/2) f w ≤
      discountedWord γ f w := by
  rw [jointWord_eq_regular_factor_mul_aspect hγ w]
  exact mul_le_mul_of_nonneg_right (binary_half_cost_le_sqrt _)
    (discountedWord_nonneg (γ/2) w)

noncomputable def sharpCleanCodeMass (f : DerivationTree →₀ ℝ) (γ : ℝ) (p u R : ℕ)
    (M : Type*) [Fintype M] : ℝ :=
  ∑ z : Fin p → SupportedCleanPairPayload f,
    ∑ w ∈ supportedWordsWithinCost f u R,
      ∑ _meta : M,
        ∑ _primary : Fin ((∑ i, ((w i).val).cost)/2) → Fin 2,
          cleanPayloadWordWeight f γ p z * discountedWord (γ/2) f w

/-- Exact finite alphabet summation leaves no additional orientation or
primary stream entropy in the coefficient estimate. -/
theorem sharpCleanCodeMass_le_joint (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ : ℝ} (hγ : 0 ≤ γ) (p u R : ℕ) (M : Type*) [Fintype M] :
    sharpCleanCodeMass f γ p u R M ≤
      (Nat.card M : ℝ) * (leadingVariance γ f ^ p *
        ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w) := by
  have hterm (z : Fin p → SupportedCleanPairPayload f) (w : Fin u → f.support) :
      (∑ _meta : M,
        ∑ _primary : Fin ((∑ i, ((w i).val).cost)/2) → Fin 2,
          cleanPayloadWordWeight f γ p z * discountedWord (γ/2) f w) ≤
        (Nat.card M : ℝ) * (cleanPayloadWordWeight f γ p z * discountedWord γ f w) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (primary_discountedWord_le_joint hγ w)
      (cleanPayloadWordWeight_nonneg f hγ p z)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card M))
    convert hh using 1
    ring
  unfold sharpCleanCodeMass
  calc
    _ ≤ ∑ z : Fin p → SupportedCleanPairPayload f,
        ∑ w ∈ supportedWordsWithinCost f u R,
          (Nat.card M : ℝ) * (cleanPayloadWordWeight f γ p z * discountedWord γ f w) := by
      apply Finset.sum_le_sum
      intro z _
      exact Finset.sum_le_sum (fun w _ => hterm z w)
    _ = (Nat.card M : ℝ) *
        ((∑ z : Fin p → SupportedCleanPairPayload f, cleanPayloadWordWeight f γ p z) *
          ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ = _ := by rw [sum_cleanPayloadWordWeight_eq_variance_power f hf γ p]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `clean_code_alphabet` -/

section

/-! # The single finite alphabet used by the sharp weighted code sum -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CostConstrainedWords ProperOrbitCoefficientMass

abbrev SharpCleanAlphabet (f : DerivationTree →₀ ℝ) (p u R : ℕ) (M : Type*) :=
  (Fin p → SupportedCleanPairPayload f) ×
    Σ w : supportedWordsWithinCost f u R,
      M × (Fin ((∑ i, (((w.val i).val).cost))/2) → Fin 2)

noncomputable def sharpCleanAlphabetWeight (f : DerivationTree →₀ ℝ) (γ : ℝ)
    {p u R : ℕ} {M : Type*} (z : SharpCleanAlphabet f p u R M) : ℝ :=
  cleanPayloadWordWeight f γ p z.1 * discountedWord (γ/2) f z.2.1.val

theorem sharpCleanAlphabetWeight_nonneg (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) {p u R : ℕ} {M : Type*} (z : SharpCleanAlphabet f p u R M) :
    0 ≤ sharpCleanAlphabetWeight f γ z :=
  mul_nonneg (cleanPayloadWordWeight_nonneg f hγ p z.1) (discountedWord_nonneg _ _)

theorem sum_sharpCleanAlphabetWeight_eq_mass (f : DerivationTree →₀ ℝ) (γ : ℝ)
    (p u R : ℕ) (M : Type*) [Fintype M] :
    (∑ z : SharpCleanAlphabet f p u R M, sharpCleanAlphabetWeight f γ z) =
      sharpCleanCodeMass f γ p u R M := by
  rw [Fintype.sum_prod_type]
  unfold sharpCleanCodeMass
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ w : supportedWordsWithinCost f u R,
        ∑ _meta : M, ∑ _primary : Fin ((∑ i, (((w.val i).val).cost))/2) → Fin 2,
          cleanPayloadWordWeight f γ p z * discountedWord (γ/2) f w.val := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := Finset.sum_coe_sort (supportedWordsWithinCost f u R)
      (fun w : Fin u → f.support => ∑ _meta : M,
        ∑ _primary : Fin ((∑ i, (((w i).val).cost))/2) → Fin 2,
          cleanPayloadWordWeight f γ p z * discountedWord (γ/2) f w)

/-- Once an actual encoder is injective and its weight is preserved, its
whole weighted input sum is bounded by the complete fixed alphabet. -/
theorem sum_le_sharpCleanCodeMass_of_injective {X : Type*} [Fintype X]
    (f : DerivationTree →₀ ℝ) {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (p u R : ℕ) (M : Type*) [Fintype M]
    (encode : X → SharpCleanAlphabet f p u R M) (hinj : Function.Injective encode)
    (weight : X → ℝ)
    (hweight : ∀ x, weight x ≤ c*sharpCleanAlphabetWeight f γ (encode x)) :
    (∑ x : X, weight x) ≤ c*sharpCleanCodeMass f γ p u R M := by
  calc
    _ ≤ ∑ x : X, c*sharpCleanAlphabetWeight f γ (encode x) :=
      Finset.sum_le_sum (fun x _ => hweight x)
    _ = ∑ z ∈ Finset.univ.image encode, c*sharpCleanAlphabetWeight f γ z := by
      rw [Finset.sum_image]
      exact fun x _ y _ h => hinj h
    _ ≤ ∑ z : SharpCleanAlphabet f p u R M, c*sharpCleanAlphabetWeight f γ z := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg hc (sharpCleanAlphabetWeight_nonneg f hγ z))
    _ = _ := by rw [← Finset.mul_sum,sum_sharpCleanAlphabetWeight_eq_mass]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `clean_radius` -/

section

/-! # Cost-two radius for the complete weighted finite code alphabet -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords ProperOrbitCoefficientMass

/-- This fixed-word bound is at unit leading radius. The sole factor
`2^k` for the original full step alphabet is included after peak removal. -/
theorem sharpCleanCodeMass_le_geometric_radius
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ A d h H E : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 f ≤ A)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hH0 : 0 ≤ H) (hmetadata : (4*h)^100 ≤ d)
    {T Dv p u δ R : ℕ} (hT : 3*T ≤ Dv) (hR : R ≤ 28*T*δ)
    (M : Type*) [Fintype M]
    (hH : H*(Nat.card M : ℝ)*(R+1 : ℝ) ≤ h^δ)
    (hnoise : (3 : ℝ)^(3*Dv) / Real.sqrt d ≤ E) :
    (H/d^δ)*sharpCleanCodeMass f γ p u R M ≤
      (1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+E*A)^(2*p+u) := by
  have hmass := sharpCleanCodeMass_le_joint f hf hγ0 p u R M
  have hword := supported_joint_paired_sum_le_cost_two_min f hf hγ0 hγ1 hA hL1 p u R
  have hcoef : 0 ≤ H/d^δ := div_nonneg hH0 (pow_nonneg (zero_le_one.trans hd) _)
  have hbound := K2UnitScalarEnvelope.homogeneous_cost_two_min_bound_geometric hd hh
    hmetadata hT (by omega : u ≤ 2*p+u) hR hA
    (Real.sqrt_nonneg (leadingVariance γ f)) hH hnoise
  have hexp : 2*p+u-u = 2*p := by omega
  rw [hexp] at hbound
  calc
    _ ≤ (H/d^δ)*((Nat.card M : ℝ)*(leadingVariance γ f^p *
        ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w)) :=
      mul_le_mul_of_nonneg_left hmass hcoef
    _ ≤ (H/d^δ)*((Nat.card M : ℝ)*((R+1 : ℝ)*
        min (A^u*Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R*Real.sqrt (leadingVariance γ f)^(2*p+u)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hword (Nat.cast_nonneg _)) hcoef
    _ = (H*(Nat.card M : ℝ)*(R+1 : ℝ)/d^δ)*
        min (A^u*Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R*Real.sqrt (leadingVariance γ f)^(2*p+u)) := by ring
    _ ≤ _ := hbound

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `clean_pair_count_sum` -/

section

/-! # Summing every possible number of actual clean pairs -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

noncomputable def sharpAllCleanCodeMass (f : DerivationTree →₀ ℝ) (γ : ℝ)
    (k R : ℕ) (M : Type*) [Fintype M] : ℝ :=
  ∑ p : Fin (k/2+1), sharpCleanCodeMass f γ p.val (k-2*p.val) R M

/-- The number of clean pairs is charged once to deficit metadata; it
never costs an additional exponential factor per trace block. -/
theorem sharpAllCleanCodeMass_le_geometric_radius
    (f : DerivationTree →₀ ℝ) (hf : NonnegativeMoments.Separated f)
    {γ A d h H E : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 f ≤ A)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hH0 : 0 ≤ H) (hmetadata : (4*h)^100 ≤ d)
    {T Dv k δ R : ℕ} (hT : 3*T ≤ Dv) (hR : R ≤ 28*T*δ)
    (M : Type*) [Fintype M]
    (hH : ((k/2+1 : ℕ) : ℝ)*H*(Nat.card M : ℝ)*(R+1 : ℝ) ≤ h^δ)
    (hnoise : (3 : ℝ)^(3*Dv) / Real.sqrt d ≤ E) :
    (H/d^δ)*sharpAllCleanCodeMass f γ k R M ≤
      (1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+E*A)^k := by
  let C : ℝ := (k/2+1 : ℕ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCp : 0 ≤ C*H := mul_nonneg hC.le hH0
  have hterm (p : Fin (k/2+1)) :
      C*((H/d^δ)*sharpCleanCodeMass f γ p.val (k-2*p.val) R M) ≤
        (1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+E*A)^k := by
    have hp : 2*p.val+(k-2*p.val) = k := by have := p.isLt; omega
    have hb := sharpCleanCodeMass_le_geometric_radius (p := p.val) (u := k-2*p.val) f hf hγ0 hγ1 hA hL1 hd hh hCp
      hmetadata hT hR M (by simpa only [C,Nat.cast_add,Nat.cast_one] using hH) hnoise
    rw [hp] at hb
    convert hb using 1
    ring
  have hs := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin (k/2+1)))) => hterm p)
  rw [← Finset.mul_sum] at hs
  have hright : (∑ _p : Fin (k/2+1),
      (1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+E*A)^k) =
      C*((1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+E*A)^k) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C]
  rw [hright] at hs
  apply (mul_le_mul_iff_right₀ hC).mp
  convert hs using 1
  unfold sharpAllCleanCodeMass
  rw [Finset.mul_sum]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `terminal_radius` -/

section

/-!
# The weighted terminal alphabet at the original full-word scale

The original sparse-word polynomial is reserved before radius allocation.
Every shorter terminal core uses the same original metadata base, so exact
peak covariance contraction can propagate this one bound to the full trace.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

abbrev TerminalSharpMetadata (l Dv δ : ℕ) :=
  UniversalRawMetadataAlphabet l Dv (6*δ) (36*δ) (97*δ) × (Fin (96*δ) → Fin 3)

theorem sharp_terminal_scaled_radius
    (f : DerivationTree →₀ ℝ) (hf : NonnegativeMoments.Separated f)
    {γ A d : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hA : 0 ≤ A)
    (hL1 : finiteCoefficientL1 f ≤ A) (hd : 1 ≤ d)
    {l K Dv T δ : ℕ} (hl : l ≤ K) (hT : 3*T ≤ Dv)
    (hδ : 1 ≤ δ) (hcap : δ ≤ 2*K*T+1)
    (hmeta : (4*(terminalMetadataBase K Dv : ℝ))^100 ≤ d) :
    ((K+1 : ℕ) : ℝ)^(2*δ) * ((8 : ℝ)^δ/d^δ *
      sharpAllCleanCodeMass f γ l (28*T*δ) (TerminalSharpMetadata l Dv δ)) ≤
      (1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f) +
        ((3 : ℝ)^(3*Dv)/Real.sqrt d)*A)^l := by
  let H : ℝ := (8 : ℝ)^δ*((K+1 : ℕ) : ℝ)^(2*δ)
  have hbase : (1 : ℝ) ≤ terminalMetadataBase K Dv := by
    have hb : 1 ≤ terminalMetadataBase K Dv := by have := terminalMetadataBase_pos K Dv; omega
    exact_mod_cast hb
  have hcard := terminal_metadata_radius_certificate_below hl (by omega : T ≤ Dv) hδ hcap
  have hH : ((l/2+1 : ℕ) : ℝ)*H*(Nat.card (TerminalSharpMetadata l Dv δ) : ℝ)*
      (((28*T*δ : ℕ) : ℝ)+1) ≤ (terminalMetadataBase K Dv : ℝ)^δ := by
    have hc : ((l/2+1 : ℕ) : ℝ)*(8 : ℝ)^δ*((K+1 : ℕ) : ℝ)^(2*δ)*
        (Nat.card (TerminalSharpMetadata l Dv δ) : ℝ)*(((28*T*δ : ℕ) : ℝ)+1) ≤
        (terminalMetadataBase K Dv : ℝ)^δ := by exact_mod_cast hcard
    simpa only [H,mul_assoc] using hc
  have hb := sharpAllCleanCodeMass_le_geometric_radius f hf hγ0 hγ1 hA hL1 hd hbase
    (by dsimp [H]; positivity) hmeta hT (le_refl (28*T*δ))
    (TerminalSharpMetadata l Dv δ) hH (le_refl ((3 : ℝ)^(3*Dv)/Real.sqrt d))
  convert hb using 1
  dsimp [H]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
