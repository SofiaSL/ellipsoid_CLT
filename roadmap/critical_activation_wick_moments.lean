import roadmap.critical_quarter_collision_energy
import roadmap.critical_escape_marked_suffix

/-! # Signed Wick moments for activation at every even order

The localized collision and its long-tree remainder have exact signed native
word expansions at every positive moment order. At eighth order every surviving
word has dimension deficit at least four. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalChainMoments ShortCollision
open private keptSector keptAmplitude keptSector_poly trace_kept_words everyKept suffix_eq_sum_kept
  from roadmap.critical_escape_late_cost
open private treeSector from roadmap.critical_escape_marked_words
open private kept_sector_sub_short from roadmap.critical_escape_marked_suffix

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem kept_sector_moment {n d m q : ℕ} (hq : 0 < q) (P : (Fin (n+2) → DerivationTree) → Prop) (f : DerivationTree →₀ ℝ) (C : Fin (2*q) → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin (2*q) => orientedMatrix
      (keptSector P f (C i) v)
        (alternatingFlip q i))).prod.trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if everyKept P (alternatingFlip q) X.trees then signedCollisionTerm d m C X else 0 := by
  rw [trace_kept_words,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : everyKept P (alternatingFlip q) (fun i => (w i).val)
  · simp only [hw,ite_true]
    rw [integral_trace_recovered_mixed_sectors _ _ _ (by positivity),Fintype.sum_sigma,
      Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [signedCollisionTerm]
    by_cases hp : recoveredPatternSector (fun i => (w i).val) C (alternatingFlip q) p
    · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
      split_ifs <;> simp_all
    · simp [hp,SupportedOriginalWickInput.pattern]
  · simp [hw]

private theorem kept_moment_eq_wick {d m n q : ℕ} (hq : 0 < q) (P : (Fin (n+2) → DerivationTree) → Prop)
    (f : DerivationTree →₀ ℝ) (R : (Fin m → Fin d → ℝ) → Mat d)
    (hR : ∀ v, R v = ∑ b : Bool, keptSector P f b v) :
    (∫ v, ((R v*(R v).transpose)^q).trace ∂gaussianSample d m) =
    ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if everyKept P (alternatingFlip q) X.trees then signedCollisionTerm d m C X else 0 := by
  let flip := alternatingFlip q
  let B := fun b (v : Fin m → Fin d → ℝ) => keptSector P f b v
  have he (v : Fin m → Fin d → ℝ) : ((R v*(R v).transpose)^q).trace =
      ∑ C : Fin (2*q) → Bool, (List.ofFn (fun i => orientedMatrix (B (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin (2*q)) : orientedMatrix (R v) (flip i) =
        ∑ b : Bool, orientedMatrix (B b v) (flip i) := by
      rw [←orientedMatrix_sum]
      exact congrArg (fun A => orientedMatrix A (flip i)) (hR v)
    change (List.ofFn (fun i : Fin (2*q) => orientedMatrix (R v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  change (∫ v, ((R v*(R v).transpose)^q).trace ∂gaussianSample d m) = _
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun C _ => kept_sector_moment hq P f C
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply,B] <;>
      exact keptSector_poly ..


/-- At location one the cost localization keeps every word. Starting at
location two it enforces the physical suffix budget on each oriented copy. -/
def activationCopyFits (ε : ℝ) (d : ℕ) : (n : ℕ) → (Fin (n+2) → DerivationTree) → Prop
  | 0, _ => True
  | _n+1, w => copySuffixFits ε d w

/-- The cost conditions imposed on each of the oriented copies in the trace. -/
def activationCopiesFit {n q : ℕ} (ε : ℝ) (d : ℕ) (T : Option ℕ)
    (ts : Fin (2*q*(n+2)) → DerivationTree) : Prop :=
  ∀ i, activationCopyFits ε d n (unflattenOriented (alternatingFlip q) ts i) ∧
    ∀ t ∈ T, HasLongTree t (unflattenOriented (alternatingFlip q) ts i)

/-- Native signed sum at location n+1. The optional cutoff marks each of the
2q copies with a tree whose cost exceeds it. -/
noncomputable def activationWickWords (ε : ℝ) (d m n q : ℕ) (T : Option ℕ)
    (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if activationCopiesFit ε d T X.trees then signedCollisionTerm d m C X else 0

private theorem localized_eq_kept {n d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    gramLocalizedCollision ε f (n+1) v = ∑ b : Bool, keptSector (activationCopyFits ε d n) f b v := by
  cases n with
  | zero =>
    have he (b : Bool) : randomCollisionLevel f 0 b v = keptSector (activationCopyFits ε d 0) f b v := by
      rw [randomCollisionLevel_eq_supported_words]
      unfold keptSector keptAmplitude treeSector
      apply Finset.sum_congr rfl
      intro w _
      rw [ite_eq_left (show activationCopyFits ε d 0 (fun i => (w i).val) from trivial)]
    rw [Fintype.sum_bool,←he,←he]
    simp [gramLocalizedCollision,randomCollisionLevel,randomCollisionPart,add_comm]
  | succ n =>
    unfold gramLocalizedCollision
    rw [ite_eq_right (by omega),show n+1+1-2=n by omega]
    exact suffix_eq_sum_kept ε f v

/-- At q=4 this is the exact eighth trace of the full cost-localized collision,
including its first location. -/
theorem localized_trace_eq_activationWickWords {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (n q : ℕ) (hq : 0 < q) :
    (∫ v : Fin m → Fin d → ℝ, let A := gramLocalizedCollision ε f (n+1) v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) = activationWickWords ε d m n q none f := by
  rw [kept_moment_eq_wick hq (activationCopyFits ε d n) f _ (localized_eq_kept ε f)]
  unfold activationWickWords
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> simp_all [everyKept,activationCopiesFit]

/-- At q=4 the same eight-copy signed sum with the mark on every copy equals
the eighth trace of the localized long-tree remainder. -/
theorem marked_localized_trace_eq_activationWickWords {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (T n q : ℕ) (hq : 0 < q) :
    (∫ v : Fin m → Fin d → ℝ, let A := gramLocalizedCollision ε f (n+1) v - gramLocalizedCollision ε (shortInput T f) (n+1) v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) = activationWickWords ε d m n q (some T) f := by
  let P := activationCopyFits ε d n
  have hR (v : Fin m → Fin d → ℝ) : gramLocalizedCollision ε f (n+1) v - gramLocalizedCollision ε (shortInput T f) (n+1) v =
      ∑ b : Bool, keptSector (fun w => P w ∧ HasLongTree T w) f b v := by
    rw [localized_eq_kept,localized_eq_kept,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => kept_sector_sub_short P T f b v
  rw [kept_moment_eq_wick hq (fun w => P w ∧ HasLongTree T w) f _ hR]
  unfold activationWickWords
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> simp_all [everyKept,P,activationCopiesFit]

open private deficit_of_nonzero from roadmap.critical_minimum_deficit

/-- The degree-q deficit requires only the uncentered sector. Every term in
the second sum has at least one more dimension of suppression. At eighth
order these two ranges start at deficits four and five respectively. -/
theorem activationWickWords_eq_minimum_add_excess {d m : ℕ} (hd : 0 < d)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (n q : ℕ) (T : Option ℕ) :
    activationWickWords ε d m n q T f =
      (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
        if activationCopiesFit ε d T X.trees ∧ dimensionDeficit X.trees X.pattern = (q:ℤ)
        then signedCollisionTerm d m (fun _ : Fin (2*q) => false) X else 0) +
      (∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
        if activationCopiesFit ε d T X.trees ∧ (q:ℤ) < dimensionDeficit X.trees X.pattern
        then signedCollisionTerm d m C X else 0) := by
  let M := fun (C : Fin (2*q) → Bool) => ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if activationCopiesFit ε d T X.trees ∧ dimensionDeficit X.trees X.pattern=(q:ℤ)
    then signedCollisionTerm d m C X else 0
  have he : ∑ C, M C = M (fun _ => false) := by
    apply Finset.sum_eq_single (fun _ => false)
    · intro C _ hC
      apply Finset.sum_eq_zero
      intro X _
      split_ifs with h
      · by_contra hn
        exact hC (minimum_sector_eq_false hd C X hn h.2)
      · rfl
    · simp
  unfold activationWickWords
  change _ = M (fun _ => false) + _
  rw [←he,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  unfold M
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hz : signedCollisionTerm d m C X = 0
  · simp [hz]
  have hD := deficit_of_nonzero hd f C X hz
  by_cases hm : activationCopiesFit ε d T X.trees
  · rcases hD.eq_or_lt with h | h
    · simp [hm,h.symm]
    · simp [hm,h,h.ne']
  · simp [hm]

end EllipsoidFitting.Roadmap.ProfileEscape
