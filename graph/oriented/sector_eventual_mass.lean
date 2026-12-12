import graph.rectangular_collision_intervals
import graph.doubled
import graph.supported_wick_deficit_partition
import graph.reference.oriented_marked_aggregation
import graph.fixed.deficit
import graph.low

/-!
# Sector eventual mass

This module collects the following parts, each in its own section:

- `interval_layout`: Actual forward or reflected interval labels at a known copy orientation
- `sector_radius`: The actual doubled low/high sector masses fit one graph-noise radius
- `sector_deficit_split`: Actual surviving Wick sectors split into sharp low and coarse high deficit mass
- `sector_eventual_mass`: Eventual actual doubled sector mass at the requested graph-noise radius
-/

/-! ## `interval_layout` -/

section

/-! # Actual forward or reflected interval labels at a known copy orientation -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative HorizontalInterval TraceReflection
variable {c n K d m : ℕ}

def trees (ts : Fin K → DerivationTree) (flip : Bool) : Fin K → DerivationTree :=
  if flip then reverseTrees ts else ts

noncomputable def labels (ts : Fin K → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (flip : Bool) :
    TraceOccurrenceLabeling (CorePhysical.Shapes (trees ts flip)) d m := by
  cases flip
  · exact l
  · exact labeling ts l

def copyStart (i : Fin c) (flip : Bool) : ℕ :=
  RectangularCollision.start (n := n) (if flip then i.rev else i)

theorem copyEnd (i : Fin c) (flip : Bool) : copyStart (n := n) i flip+n+1 < c*(n+2) := by
  exact RectangularCollision.end_lt (if flip then i.rev else i)

def nativeBlock {K : ℕ} (flip : Bool) (a : Fin K) : Fin K := if flip then a.rev else a

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end

/-! ## `sector_radius` -/

section

/-! # The actual doubled low/high sector masses fit one graph-noise radius -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative EllipsoidFitting.Graph.HorizontalJoin

theorem doubled_oriented_sector_mass_le_graph_noise_radius
    (d q n D : ℕ) (C A : ℝ) (hq : 1 ≤ q) (hD : 1 ≤ D) (hC : 1 ≤ C) :
    2*((d : ℝ)*C^(4*q)*(2 : ℝ)^((n+2)*(4*q))*(3 : ℝ)^(12*D*q)*
        ((2*q : ℕ) : ℝ)^(8*q)/(d : ℝ)^(2*q)) +
      2*(d : ℝ)*((max 1 A)^(3*D))^(4*q)*(1/(d : ℝ))^(2*q) ≤
    (d : ℝ)*((16*C)*(2 : ℝ)^(n+1)*((d : ℝ)^(-1/2 : ℝ)*
      coefficientMomentFactor (max 1 A) q D))^(4*q) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hA : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have hA0 : 0 ≤ max (1 : ℝ) A := zero_le_one.trans hA
  have hcoeff0 : 0 ≤ coefficientMomentFactor (max 1 A) q D := by unfold coefficientMomentFactor; positivity
  have hcoeffMain : (3 : ℝ)^(3*D)*(q : ℝ)^2 ≤ coefficientMomentFactor (max 1 A) q D := by
    unfold coefficientMomentFactor
    have hb : (3 : ℝ) ≤ 3*max 1 A := by nlinarith
    have hp := pow_le_pow_left₀ (by norm_num) hb (3*D)
    have hqd : (q : ℝ) ≤ (q : ℝ)*D := le_mul_of_one_le_right (by positivity) hDR
    exact mul_le_mul hp (pow_le_pow_left₀ (by positivity) hqd 2) (by positivity) (by positivity)
  have hcoeffBudget : (max 1 A)^(3*D) ≤ coefficientMomentFactor (max 1 A) q D := by
    have hsq : (1 : ℝ) ≤ (D : ℝ)^2 := one_le_pow₀ hDR
    exact (le_mul_of_one_le_left (pow_nonneg hA0 _) hsq).trans
      (vertex_square_mul_budget_le_coefficientMomentFactor hq A)
  have hscale : (d : ℝ)^(-1/2 : ℝ)=1/Real.sqrt d := by
    rw [Real.sqrt_eq_rpow,show (-1/2 : ℝ)=-(1/2) by ring,Real.rpow_neg (Nat.cast_nonneg d)]
    simp only [one_div]
  let ζ : ℝ := (d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D
  let L : ℝ := C*(2 : ℝ)^(n+2)*(3 : ℝ)^(3*D)*((2*q : ℕ) : ℝ)^2/Real.sqrt d
  let H : ℝ := (max 1 A)^(3*D)/Real.sqrt d
  let R : ℝ := 8*C*(2 : ℝ)^(n+1)*ζ
  have hζ : 0 ≤ ζ := by dsimp only [ζ]; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hcoeff0
  have hfactor : 1 ≤ 8*C*(2 : ℝ)^(n+1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hLR : L ≤ R := by
    have hc := div_le_div_of_nonneg_right hcoeffMain (Real.sqrt_nonneg (d : ℝ))
    have hh := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 8*C*(2 : ℝ)^(n+1))
    convert hh using 1 <;> dsimp only [L,R,ζ]
    · rw [show n+2=(n+1)+1 by omega,pow_add]
      push_cast
      ring
    · rw [hscale]
      ring
  have hHR : H ≤ R := by
    have hh : H ≤ ζ := by
      dsimp only [H,ζ]
      rw [hscale]
      exact (div_le_div_of_nonneg_right hcoeffBudget (Real.sqrt_nonneg (d : ℝ))).trans_eq (by ring)
    exact hh.trans (le_mul_of_one_le_left hζ hfactor)
  have hsqrt : (Real.sqrt (d : ℝ))^(4*q)=(d : ℝ)^(2*q) := by
    rw [show 4*q=2*(2*q) by omega,pow_mul,Real.sq_sqrt (Nat.cast_nonneg d)]
  have hLpow : L^(4*q)=C^(4*q)*(2 : ℝ)^((n+2)*(4*q))*(3 : ℝ)^(12*D*q)*
      ((2*q : ℕ) : ℝ)^(8*q)/(d : ℝ)^(2*q) := by
    dsimp only [L]
    simp only [div_pow,mul_pow,←pow_mul,hsqrt]
    rw [show (3*D)*(4*q)=12*D*q by ring,show 2*(4*q)=8*q by ring]
  have hHpow : H^(4*q)=((max 1 A)^(3*D))^(4*q)*(1/(d : ℝ))^(2*q) := by
    dsimp only [H]
    rw [div_pow,hsqrt,one_div_pow]
    ring
  have hlowPow := pow_le_pow_left₀ hL hLR (4*q)
  have hhighPow := pow_le_pow_left₀ hH hHR (4*q)
  have hfour : (4 : ℝ) ≤ (2 : ℝ)^(4*q) := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = 2*(d : ℝ)*L^(4*q)+2*(d : ℝ)*H^(4*q) := by rw [hLpow,hHpow]; ring
    _ ≤ 2*(d : ℝ)*R^(4*q)+2*(d : ℝ)*R^(4*q) :=
      add_le_add (mul_le_mul_of_nonneg_left hlowPow (by positivity))
        (mul_le_mul_of_nonneg_left hhighPow (by positivity))
    _ = (d : ℝ)*(4*R^(4*q)) := by ring
    _ ≤ (d : ℝ)*((2*R)^(4*q)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      exact (mul_le_mul_of_nonneg_right hfour (pow_nonneg hR (4*q))).trans_eq
        (mul_pow (2 : ℝ) R (4*q)).symm
    _ = _ := by dsimp only [R,ζ]; congr 1; congr 1; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `sector_deficit_split` -/

section

/-! # Actual surviving Wick sectors split into sharp low and coarse high deficit mass

The hypothesis is only actual structural survival: each genuine original
Wick term has a literal marked minimal quotient with one S per copy and
its true chronological oriented tail word. Both numeric mass estimates
are proved from the actual supported weights.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick NonnegativeMoments ProperRecursion

noncomputable def orientedLowDeficits (q N r : ℕ) : Finset ℕ :=
  (Finset.Ico q N).filter (fun δ => δ< r)

theorem supported_oriented_sector_mass_le_deficit_split
    {f : DerivationTree →₀ ℝ} {q n d m T r : ℕ} {flip : Fin (2*q) → Bool}
    {A : Type*}
    (hd : 0 < d) (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n))
    (P : SupportedOriginalWickInput f (2*q*(n+2)) → Prop)
    (hstruct : ∀ X, P X → ∀ δ : ℕ, dimensionDeficit X.trees X.pattern=(δ : ℤ) →
      OrientedReferenceMarkedSurvivorProperty (d := d) (δ := δ) (flip := flip) marks X) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if P X then supportedOriginalWickWeight d m X else 0) ≤
      (∑ δ ∈ orientedLowDeficits q (2*(2*q*(n+2))*T+2) r,
        ∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
          supportedOriginalWickWeight d m X.val) +
      ∑ δ ∈ Finset.Ico r (2*(2*q*(n+2))*T+2), actualDeficitCoefficientSum f d m (2*q*(n+2)) δ := by
  classical
  let K := 2*q*(n+2)
  let N := 2*K*T+2
  have hP (X : SupportedOriginalWickInput f K) (hPX : P X) :
      0 ≤ dimensionDeficit X.trees X.pattern ∧ q ≤ (dimensionDeficit X.trees X.pattern).toNat := by
    have hnonzero := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
    have hnonneg := dimensionDeficit_nonneg X.trees d X.pattern hnonzero
    let δX := (dimensionDeficit X.trees X.pattern).toNat
    have heq : dimensionDeficit X.trees X.pattern=(δX : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
    let Y : OrientedReferenceMarkedSurvivorInput f q n d δX (flip := flip) marks :=
      ⟨X,hstruct X hPX δX heq⟩
    let I := (encodeOrientedReferenceMarkedSurvivor hd Y).1
    have hi : q ≤ I.deficit := I.2.1.property
    have hu : I.deficit ≤ δX := Nat.le_of_lt_succ I.2.1.val.isLt
    exact ⟨hnonneg,hi.trans hu⟩
  have hpoint (δ : ℕ) :
      (∑ X : SupportedOriginalWickInput f K,
        if P X ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ) then supportedOriginalWickWeight d m X else 0) ≤
      if δ< r then
        (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
          supportedOriginalWickWeight d m X.val)
      else actualDeficitCoefficientSum f d m K δ := by
    by_cases hδ : δ< r
    · simp only [hδ,ite_true]
      have hh := supportedWick_ite_sum_le_property (d := d) (m := m)
        (Qfintype := orientedReferenceMarkedSurvivorInputFintype f q n d δ (flip := flip) marks)
        (fun X => P X ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ))
        (OrientedReferenceMarkedSurvivorProperty (d := d) (δ := δ) (flip := flip) marks)
        (fun X h => hstruct X h.1 δ h.2)
      convert hh using 1
      apply Finset.sum_congr rfl
      intro X _
      by_cases hp : P X <;> by_cases he : dimensionDeficit X.trees X.pattern=(δ : ℤ) <;>
        simp [hp,he] <;> intro hcontra <;> contradiction
    · simp only [hδ,ite_false]
      have hh := supportedWick_ite_sum_le_actual_deficit (d := d) (m := m) (δ := δ)
        (fun X => P X ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ)) (by
          intro X h
          exact ⟨overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness,h.2⟩)
      convert hh using 1
      apply Finset.sum_congr rfl
      intro X _
      by_cases hp : P X <;> by_cases he : dimensionDeficit X.trees X.pattern=(δ : ℤ) <;>
        simp [hp,he] <;> intro hcontra <;> contradiction
  have hhighset : (Finset.Ico q N).filter (fun δ => ¬δ< r) ⊆ Finset.Ico r N := by
    intro δ hδ
    have hh := Finset.mem_filter.mp hδ
    have hi := Finset.mem_Ico.mp hh.1
    exact Finset.mem_Ico.mpr ⟨by omega,hi.2⟩
  have hnonneg (δ : ℕ) : 0 ≤ actualDeficitCoefficientSum f d m K δ := by
    rw [actualDeficitCoefficientSum_eq_supported_deficit_wicks]
    exact Finset.sum_nonneg (fun X _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      (actualWickLabelFactor_nonneg _ _ _ _))
  calc
    _ = ∑ δ ∈ Finset.Ico q N, ∑ X : SupportedOriginalWickInput f K,
        if P X ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ) then supportedOriginalWickWeight d m X else 0 :=
      supportedWick_property_mass_eq_deficit_partition hcost P hP
    _ ≤ ∑ δ ∈ Finset.Ico q N, if δ< r then
        (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
          supportedOriginalWickWeight d m X.val) else actualDeficitCoefficientSum f d m K δ :=
      Finset.sum_le_sum (fun δ _ => hpoint δ)
    _ = (∑ δ ∈ orientedLowDeficits q N r,
        ∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
          supportedOriginalWickWeight d m X.val) +
        ∑ δ ∈ (Finset.Ico q N).filter (fun δ => ¬δ< r), actualDeficitCoefficientSum f d m K δ := by
      simp only [orientedLowDeficits,Finset.sum_filter]
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro δ _
      by_cases hδ : δ< r <;> simp only [hδ,not_true_eq_false,not_false_eq_true,ite_true,ite_false,add_zero,zero_add]
    _ ≤ _ := add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg hhighset
      (fun δ _ _ => hnonneg δ))

/-- Universal sharp low-deficit plus actual coarse high-deficit bound for
any structurally surviving original supported sector. -/
theorem exists_supported_oriented_sector_low_high_mass_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : DerivationTree →₀ ℝ) (q n d m Dv T B r : ℕ)
      (flip : Fin (2*q) → Bool),
      0 < d → Separated f → 0 < q → 3*T ≤ Dv → B ≤ n+2 →
      1000*(r-1) ≤ 1001*q → 1001*q ≤ 1000*r →
      (((q : ℝ)+1)^20)/(d : ℝ) ≤ 1/2 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (∀ t ∈ f.support, t.cost ≤ T) → ∀ (_fallback : DerivationTree) (γ A : ℝ),
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → leadingVariance γ f=1 →
      finiteCoefficientL1 f ≤ A →
      (fixedWordCoreBase ((2*q*(n+2))*Dv) : ℝ)/d ≤ 1/2 →
      (fixedWordCoreBase ((2*q*(n+2))*Dv) : ℝ)^4000 ≤ d →
      Real.exp (720000*((n+2 : ℕ)+1 : ℝ)^2) ≤ Real.sqrt d →
      ∀ marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
        ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
          WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n),
      ∀ P : SupportedOriginalWickInput f (2*q*(n+2)) → Prop,
      (∀ X, P X → ∀ δ : ℕ, dimensionDeficit X.trees X.pattern=(δ : ℤ) →
        OrientedReferenceMarkedSurvivorProperty (d := d) (δ := δ) (flip := flip) marks X) →
      (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
        if P X then supportedOriginalWickWeight d m X else 0) ≤
        2*((d : ℝ)*C^(2*q)*(2 : ℝ)^((n+2)*(2*q))*(3 : ℝ)^(6*Dv*q)*
          (q : ℝ)^(4*q)/(d : ℝ)^q) +
        2*(d : ℝ)*((max 1 A)^(3*Dv))^(2*q)*(1/(d : ℝ))^q := by
  obtain ⟨C,hC,hlow⟩ := exists_orientedReferenceLiteralMarkedSurvivor_low_excess_sum_bound
  refine ⟨C,hC,?_⟩
  intro f q n d m Dv T B r flip hd hf hq hT hB hcut hexcess hratio hproper hvertex hcost fallback γ A
    hcal hγ hγ1 hV hA hsmall hmeta hdegree marks P hstruct
  let K := 2*q*(n+2)
  let N := 2*K*T+2
  have hF : ∀ δ ∈ orientedLowDeficits q N r, q ≤ δ ∧ 1000*δ ≤ 1001*q := by
    intro δ hδ
    have hh := Finset.mem_filter.mp hδ
    have hi := Finset.mem_Ico.mp hh.1
    exact ⟨hi.1,(Nat.mul_le_mul_left 1000 (by omega : δ ≤ r-1)).trans hcut⟩
  have hlowMass := hlow f q n d m Dv T B flip (orientedLowDeficits q N r)
    hd hf hq hT hB hF hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) hq) (by omega)
  have hKj : K ≤ (n+2)*(2*q) := by dsimp only [K]; rw [Nat.mul_comm (2*q) (n+2)]
  have hhighMass := actual_fixed_word_high_deficit_tail_scale (N := N) hd hK hq hKj hexcess f hf
    hproper hvertex hcal hγ (by linarith) hV hA hsmall hmeta hdegree
  exact (supported_oriented_sector_mass_le_deficit_split (r := r) hd hcost marks P hstruct).trans
    (add_le_add hlowMass hhighMass)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `sector_eventual_mass` -/

section

/-! # Eventual actual doubled sector mass at the requested graph-noise radius

The low/high cut is the literal integer floor cut at 1.001 times the
mandatory deficit. All numerical certificates are discharged uniformly in
the prescribed original arity window. Only actual geometric survival is
left as a structural membership premise for the native sector expansion.
-/

open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick NonnegativeMoments ProperRecursion HorizontalJoin

theorem exists_eventually_supported_oriented_sector_graph_noise_bound_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (m n Dv T B : ℕ) (γ A : ℝ)
      (f : DerivationTree →₀ ℝ),
      n+2 ≤ W.cap d → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      1 ≤ Dv → 3*T ≤ Dv → B ≤ n+2 →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      Separated f → leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (∀ t ∈ f.support, t.cost ≤ T) → finiteCoefficientL1 f ≤ A →
      ∀ (_fallback : DerivationTree) (flip : Fin (2*(2*sharpenedTraceOrder ε d)) → Bool),
      ∀ marks : (Fin (2*(2*sharpenedTraceOrder ε d)) → LiteralIntervalMarkCode B Dv) →
        ∀ ts : Fin (2*(2*sharpenedTraceOrder ε d)*(n+2)) → DerivationTree,
          WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy (2*sharpenedTraceOrder ε d) n),
      ∀ P : SupportedOriginalWickInput f (2*(2*sharpenedTraceOrder ε d)*(n+2)) → Prop,
      (∀ X, P X → ∀ δ : ℕ, dimensionDeficit X.trees X.pattern=(δ : ℤ) →
        OrientedReferenceMarkedSurvivorProperty (d := d) (δ := δ) (flip := flip) marks X) →
      (∑ X : SupportedOriginalWickInput f (2*(2*sharpenedTraceOrder ε d)*(n+2)),
        if P X then supportedOriginalWickWeight d m X else 0) ≤
        (d : ℝ)*(C*(2 : ℝ)^(n+1)*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) Dv))^(4*sharpenedTraceOrder ε d) := by
  obtain ⟨C0,hC0,hlow⟩ := exists_orientedReferenceLiteralMarkedSurvivor_low_excess_sum_bound
  refine ⟨16*C0,by linarith,?_⟩
  filter_upwards [eventually_actual_fixed_word_high_deficit_tail_doubled_at_window ε W,
    eventually_doubled_sharpenedTraceOrder_power_div_dimension_le_half ε 20,
    eventually_sharpenedTraceOrder ε] with d hhigh hratio horder
  intro m n Dv T B γ A f hn hDv hDpos hT hB hcal hγ hγ1 hf hV hproper hvertex hcost hA
    fallback flip marks P hstruct
  let q := sharpenedTraceOrder ε d
  let Q := 2*q
  let K := 2*Q*(n+2)
  let N := 2*K*T+2
  let r := 1001*Q/1000+1
  have hq : 1 ≤ q := horder.2.1
  have hQ : 0 < Q := Nat.mul_pos (by decide) hq
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) hQ) (by omega)
  have hcut : 1000*(r-1) ≤ 1001*Q := by dsimp only [r]; omega
  have hexcess : 1001*Q ≤ 1000*r := by dsimp only [r]; omega
  have hF : ∀ δ ∈ orientedLowDeficits Q N r, Q ≤ δ ∧ 1000*δ ≤ 1001*Q := by
    intro δ hδ
    have hh := Finset.mem_filter.mp hδ
    have hi := Finset.mem_Ico.mp hh.1
    exact ⟨hi.1,(Nat.mul_le_mul_left 1000 (by omega : δ ≤ r-1)).trans hcut⟩
  have hlowMass := hlow f Q n d m Dv T B flip (orientedLowDeficits Q N r)
    horder.1 hf hQ hT hB hF hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks
  have hKj : K ≤ (n+2)*(4*sharpenedTraceOrder ε d) := by
    dsimp only [K,Q,q]
    exact le_of_eq (by ring)
  have hhighMass := hhigh m K (n+2) Dv r N γ A f hK hKj hn hDv hexcess
    hcal hγ (by linarith) hf hV hproper hvertex hA
  have hmass := (supported_oriented_sector_mass_le_deficit_split (r := r)
    horder.1 hcost marks P hstruct).trans (add_le_add hlowMass hhighMass)
  have hradius := doubled_oriented_sector_mass_le_graph_noise_radius d q n Dv C0 A hq hDpos hC0
  apply hmass.trans
  simpa only [Q,show 2*(2*q)=4*q by ring,show 4*(2*q)=8*q by ring,
    show 6*Dv*(2*q)=12*Dv*q by ring,q] using hradius

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
