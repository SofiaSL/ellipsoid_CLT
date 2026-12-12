import graph.core.prefix
import graph.core.global_owner_budget
import graph.core.bounded_metadata
import graph.universal.metadata_polynomial_bound
import graph.k2.graph_noise_allocation

/-!
# Metadata smallness

This module collects the following parts, each in its own section:

- `core_metadata_budget`: Deficit budgets for every actual stopped terminal core
- `metadata_radius_certificate`: One polynomial pays the actual terminal metadata and pair-count sum
- `metadata_smallness`: Eventual certificate for the complete actual terminal metadata base
-/

/-! ## `core_metadata_budget` -/

section

/-!
# Deficit budgets for every actual stopped terminal core

These bounds apply directly to a nonempty no-adjacent-peak pattern. They
therefore apply to each terminal fiber of the fixed full-word recursion,
without identifying it with a separately chosen greedy-core presentation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

 theorem terminal_core_cuts_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (hδ : 0 < dimensionDeficit ts p) :
    (cuts ts p).card ≤ 12*(dimensionDeficit ts p).toNat := by
  have hc : ((cuts ts p).card : ℤ) ≤ (middleStepCircleOccurrences p).card +
      (coreTraceGlueCuts p).card := by exact_mod_cast cuts_card_le ts p
  have ht : ((coreTraceGlueCuts p).card : ℤ) ≤
      1+2*(middleStepCount p : ℤ)+(coreFRunStarts p).card := by
    exact_mod_cast coreTraceGlueCuts_card_le ts d p h
  have hf : ((coreFRunStarts p).card : ℤ) ≤ (middleStepCount p : ℤ)+1 := by
    exact_mod_cast coreFRunStarts_card_le_middle_add_one p hNo
  have hm := middleStepCircleOccurrences_card_le_four_deficit ts d p h
  have hs := middleStepCount_le_twice_deficit ts d p h
  have he : ((dimensionDeficit ts p).toNat : ℤ) = dimensionDeficit ts p :=
    Int.toNat_of_nonneg (by omega)
  omega

theorem terminal_core_metadata_budgets {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (hk : 0 < k)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness p) :
    (exceptionalSquareOccurrences p).card ≤ 6*(dimensionDeficit ts p).toNat ∧
    (expandedCircleCuts ts W).card ≤ 36*(dimensionDeficit ts p).toNat ∧
    (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ 97*(dimensionDeficit ts p).toNat ∧
    (sourceBadOwnerRows ts (mateVertexCuts ts W)).card ≤ 96*(dimensionDeficit ts p).toNat := by
  have he := exceptionalSquareOccurrences_card_le_six_deficit_toNat ts d p h
  have hc := terminal_core_cuts_card_le ts d p h hNo hδ
  have hx := expandedCircleCuts_card_le_three_cuts ts W
  have hs := prefixSeedRows_card_le_components ts hNo W
  have hcomp := mate_cut_component_card_le ts hk W
  change Nat.card (PhysicalComponent ts (mateVertexCuts ts W)) ≤ _ at hcomp
  have hb := actual_sourceBadOwnerRows_card_le ts W
  have hδnat : 1 ≤ (dimensionDeficit ts p).toNat := by omega
  exact ⟨he,by omega,by omega,by omega⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `metadata_radius_certificate` -/

section

/-! # One polynomial pays the actual terminal metadata and pair-count sum -/

set_option maxRecDepth 4096

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem shuffleFour (a b c d : ℕ) :
    (a*b)*(c*d) = a*c*(b*d) := by ac_rfl

private theorem shuffleSix (a b c d e f : ℕ) :
    a*b*c*d*(e*f) = (e*(a*f))*(b*c*d) := by ac_rfl

private theorem shuffleFive (a b c d e : ℕ) :
    (a*b)*(c*d*e) = (a*c)*d*(b*e) := by ac_rfl

noncomputable def terminalMetadataBase (k Dv : ℕ) : ℕ :=
  680*(5^241*3^96)*((k+1)*(Dv+1))^1000

theorem terminalMetadataBase_pos (k Dv : ℕ) : 0 < terminalMetadataBase k Dv := by
  unfold terminalMetadataBase
  positivity

set_option exponentiation.threshold 1928 in
/-- The full sparse step word and the pair-count index are included once.
The unmatched cost cutoff uses the ACTUAL fixed deficit in this certificate. -/
theorem terminal_metadata_radius_certificate_of_card {k Dv T δ N : ℕ}
    (hT : T ≤ Dv) (hδ : 1 ≤ δ) (hcap : δ ≤ 2*k*T+1)
    (hM : N ≤ ((5^241*3^96)*((k+1)*(Dv+1))^964)^δ) :
    (k/2+1)*8^δ*(k+1)^(2*δ)*N*(28*T*δ+1) ≤ terminalMetadataBase k Dv^δ := by
  unfold terminalMetadataBase
  generalize hB : (5^241*3^96 : ℕ) = B at *
  let P := (k+1)*(Dv+1)
  have hP : 1 ≤ P := by
    have : 0 < P := by dsimp [P]; positivity
    omega
  have hk : k+1 ≤ P := by dsimp [P]; nlinarith
  have hD : Dv ≤ P := by dsimp [P]; nlinarith
  have hkd : k*Dv ≤ P := by dsimp [P]; nlinarith
  have hp : k/2+1 ≤ P := (Nat.add_le_add_right (Nat.div_le_self k 2) 1).trans hk
  have hδP : δ ≤ 3*P := by
    have hkt := Nat.mul_le_mul_left k hT
    simp only [Nat.mul_assoc] at hcap
    omega
  have hR : 28*T*δ+1 ≤ 85*P^2 := by
    have hTD : T ≤ P := hT.trans hD
    have hm := Nat.mul_le_mul hTD hδP
    have hP2 : 1 ≤ P^2 := one_le_pow₀ hP
    nlinarith only [hm,hP2]
  change N ≤ (B*P^964)^δ at hM
  have hsmall : 85*P^3 ≤ (85*P^3)^δ := by
    calc
      _ = (85*P^3)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hδ
  have hSP : (k+1)^(2*δ) ≤ P^(2*δ) := Nat.pow_le_pow_left hk _
  have halpha : 8^δ*P^(2*δ)*(B*P^964)^δ = (8*B*P^966)^δ := by
    calc
      _ = 8^δ*(P^2)^δ*(B*P^964)^δ := congrArg (fun x : ℕ => 8^δ*x*(B*P^964)^δ) (pow_mul P 2 δ)
      _ = (8*P^2)^δ*(B*P^964)^δ :=
        congrArg (fun x : ℕ => x*(B*P^964)^δ) (mul_pow 8 (P^2) δ).symm
      _ = ((8*P^2)*(B*P^964))^δ := (mul_pow _ _ δ).symm
      _ = _ := by
        apply congrArg (fun n : ℕ => n^δ)
        calc
          _ = 8*B*(P^2*P^964) := shuffleFour 8 (P^2) B (P^964)
          _ = _ := congrArg (fun x : ℕ => 8*B*x) (pow_add P 2 964).symm
  calc
    _ ≤ P*8^δ*P^(2*δ)*(B*P^964)^δ*(85*P^2) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hp) hSP) hM) hR
    _ = (85*(P*P^2))*(8^δ*P^(2*δ)*(B*P^964)^δ) :=
      shuffleSix P (8^δ) (P^(2*δ)) ((B*P^964)^δ) 85 (P^2)
    _ = (85*P^3)*(8^δ*P^(2*δ)*(B*P^964)^δ) :=
      congrArg (fun x : ℕ => (85*x)*(8^δ*P^(2*δ)*(B*P^964)^δ)) (pow_succ' P 2).symm
    _ = (85*P^3)*(8*B*P^966)^δ := congrArg (fun x : ℕ => (85*P^3)*x) halpha
    _ ≤ (85*P^3)^δ*(8*B*P^966)^δ := Nat.mul_le_mul_right _ hsmall
    _ = (680*B*P^969)^δ := by
      refine ((mul_pow (85*P^3) (8*B*P^966) δ).symm).trans ?_
      apply congrArg (fun n : ℕ => n^δ)
      calc
        _ = (85*8)*B*(P^3*P^966) := shuffleFive 85 (P^3) 8 B (P^966)
        _ = _ := congrArg (fun x : ℕ => 680*B*x) (pow_add P 3 966).symm
    _ ≤ (680*B*P^1000)^δ := by
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP (by omega))
    _ = _ := rfl

 theorem terminal_metadata_radius_certificate {k Dv T δ : ℕ}
    (hT : T ≤ Dv) (hδ : 1 ≤ δ) (hcap : δ ≤ 2*k*T+1) :
    (k/2+1)*8^δ*(k+1)^(2*δ)*
      Nat.card (UniversalRawMetadataAlphabet k Dv (6*δ) (36*δ) (97*δ) ×
        (Fin (96*δ) → Fin 3))*(28*T*δ+1) ≤ terminalMetadataBase k Dv^δ :=
  terminal_metadata_radius_certificate_of_card hT hδ hcap (terminalUniversalMetadata_card_le k Dv δ)

 theorem terminal_metadata_radius_certificate_below {l k Dv T δ : ℕ}
    (hl : l ≤ k) (hT : T ≤ Dv) (hδ : 1 ≤ δ) (hcap : δ ≤ 2*k*T+1) :
    (l/2+1)*8^δ*(k+1)^(2*δ)*
      Nat.card (UniversalRawMetadataAlphabet l Dv (6*δ) (36*δ) (97*δ) ×
        (Fin (96*δ) → Fin 3))*(28*T*δ+1) ≤ terminalMetadataBase k Dv^δ := by
  have hM := terminalUniversalMetadata_card_le l Dv δ
  have hpool : (l+1)*(Dv+1) ≤ (k+1)*(Dv+1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1)
  have hM' : Nat.card (UniversalRawMetadataAlphabet l Dv (6*δ) (36*δ) (97*δ) ×
      (Fin (96*δ) → Fin 3)) ≤ ((5^241*3^96)*((k+1)*(Dv+1))^964)^δ := by
    apply hM.trans
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpool _)) _
  have hb := terminal_metadata_radius_certificate_of_card hT hδ hcap hM'
  apply le_trans _ hb
  have hpair : l/2+1 ≤ k/2+1 := Nat.add_le_add_right (Nat.div_le_div_right hl) 1
  gcongr

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `metadata_smallness` -/

section

/-! # Eventual certificate for the complete actual terminal metadata base -/

set_option maxRecDepth 4096

open Filter
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

theorem terminalMetadataBase_mono {k K Dv : ℕ} (hk : k ≤ K) :
    terminalMetadataBase k Dv ≤ terminalMetadataBase K Dv := by
  unfold terminalMetadataBase
  gcongr

theorem eventually_terminalMetadataBase_certificate (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ Dv : ℕ, (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (4*(terminalMetadataBase (2*sharpenedTraceOrder ε d) Dv : ℝ))^100 ≤ d := by
  have hh := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (680*(5^241*3^96) : ℕ)) (by positivity) 1000
  filter_upwards [hh] with d hd Dv hDv
  have hb := hd Dv hDv
  simpa only [terminalMetadataBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] using hb

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
