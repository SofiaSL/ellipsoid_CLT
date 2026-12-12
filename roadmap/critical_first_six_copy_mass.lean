import roadmap.critical_first_pair_reduced_trace
import roadmap.critical_first_ear_contraction

/-! # Bounding the exterior multiplicity by six-copy native minimum patterns

The ordered six-copy restriction determines both exterior relations.
Consequently its ordinary pattern count bounds the number of different
exterior relations uniformly over all four-tree fillings of an ear.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision
open private inside from roadmap.critical_first_pair_gluing
open private liftOcc remaining_bounds from roadmap.critical_first_pair_reduced_trace
open private ear_word_specs from roadmap.critical_first_ear_contraction

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Rem := Fin (2*3*(0+2))
private abbrev Word (f : DerivationTree →₀ ℝ) := Pos → f.support
private abbrev Pat {f : DerivationTree →₀ ℝ} (w : Word f) := TraceOverlapPattern (Shapes (fun i => (w i).val))

private theorem relation_of_six {n : Pos → ℕ} {p q : Setoid (Σ k, Fin (n k))} {e v : Fin 8} (hv : v ≠ e)
    (eq : Setoid.comap (liftOcc (a:=n) e v) p = Setoid.comap (liftOcc (a:=n) e v) q) :
    Setoid.comap (Subtype.val : {a : Σ k, Fin (n k) // ¬inside e v a.1} → _) p = Setoid.comap Subtype.val q := by
  apply Setoid.ext
  rintro ⟨⟨k,s⟩,hk⟩ ⟨⟨l,t⟩,hl⟩
  obtain ⟨i,rfl⟩ := ((remaining_bounds e v hv).2.1 k).mpr hk
  obtain ⟨j,rfl⟩ := ((remaining_bounds e v hv).2.1 l).mpr hl
  exact Setoid.ext_iff.mp eq ⟨i,s⟩ ⟨j,t⟩

/-- Row-disjoint patterns in the minimum six-copy sector. -/
noncomputable def firstSixCopyPatterns (ts : Rem → DerivationTree) :=
  (minimumNativePatterns (q:=3) (n:=0) ts).filter fun p =>
    ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1

/-- Distinct exterior restrictions inject into row-disjoint six-copy minimum
patterns on the surviving word. -/
theorem first_outside_count_le_six {f : DerivationTree →₀ ℝ} (w : Word f) (e v : Fin 8) (P : Finset (Pat w))
    (hp : ∀ p ∈ P, FirstSeparatedEar w p e v) :
    firstOutsideCount e v P ≤ (firstSixCopyPatterns (fun j => (w (firstRemainingPosition e v j)).val)).card := by
  let I := fun k => ¬inside e v k
  let F := P.image fun p => firstPatternRestriction p I
  let R := firstSixCopyPatterns (fun j => (w (firstRemainingPosition e v j)).val)
  have get (x : F) : ∃ p ∈ P, firstPatternRestriction p I = x.val := Finset.mem_image.mp x.property
  let pick (x : F) : Pat w := (get x).choose
  have ok (x : F) := (get x).choose_spec
  have ear (x : F) : FirstSeparatedEar w (pick x) e v := hp _ (ok x).1
  let enc (x : F) : R := ⟨firstSixCopyPattern w (pick x) e v (ear x),
    Finset.mem_filter.mpr ⟨first_six_copy_minimum w (ear x),first_six_copy_rows w (ear x)⟩⟩
  have inj : Function.Injective enc := by
    intro x y eq
    have h := congrArg Subtype.val eq
    have hv := (ear x).2.2.1
    apply Subtype.ext
    rw [←(ok x).2,←(ok y).2]
    exact Prod.ext (relation_of_six hv (congrArg TraceOverlapPattern.square h))
      (relation_of_six hv (congrArg TraceOverlapPattern.circle h))
  have h := Fintype.card_le_of_injective enc inj
  have h' : F.card ≤ R.card := by simpa only [Fintype.card_coe] using h
  apply le_trans (le_of_eq ?_) h'
  unfold firstOutsideCount
  apply congrArg Finset.card
  ext z
  constructor
  · rintro hz
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a,ha,eq⟩
  · rintro hz
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a,ha,eq⟩

private theorem in_ear_range (e v : Fin 8) (hv : e ≠ v) (i : Pos) :
    i ∈ Set.range (firstEarPositions e v hv) ↔ inside e v i := by
  constructor
  · rintro ⟨⟨k,a⟩,rfl⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (![e,v] k,a))).1 = e ∨
      (finProdFinEquiv.symm (finProdFinEquiv (![e,v] k,a))).1 = v
    simp only [Equiv.symm_apply_apply]
    fin_cases k <;> simp
  · intro hi
    obtain ⟨⟨k,a⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (finProdFinEquiv.symm (finProdFinEquiv (k,a))).1 = e ∨
      (finProdFinEquiv.symm (finProdFinEquiv (k,a))).1 = v at hi
    simp only [Equiv.symm_apply_apply] at hi
    rcases hi with rfl | rfl
    · exact ⟨(0,a),rfl⟩
    · exact ⟨(1,a),rfl⟩

/-- The exterior positions in cyclic order starting from the earliest
surviving tree. -/
noncomputable def firstSixCopyOrder (e v : Fin 8) (hv : e ≠ v) : Rem ≃ FirstEarOutside e v hv :=
  let emb (i : Rem) : FirstEarOutside e v hv := ⟨firstRemainingPosition e v i, fun h =>
    ((remaining_bounds e v hv.symm).2.1 _).mp ⟨i,rfl⟩ ((in_ear_range e v hv _).mp h)⟩
  Equiv.ofBijective emb ⟨fun _ _ h => (remaining_bounds e v hv.symm).1 (congrArg Subtype.val h), by
    intro z
    obtain ⟨i,hi⟩ := ((remaining_bounds e v hv.symm).2.1 z.val).mpr (fun h => z.property ((in_ear_range e v hv _).mpr h))
    exact ⟨i,Subtype.ext hi⟩⟩

/-- The same six-copy pattern count controls the supremum across all
choices of omitted tree pairs. -/
theorem first_ear_outside_multiplicity_le_six {f : DerivationTree →₀ ℝ} (e v : Fin 8) (hv : e ≠ v)
    (P : ∀ w : Word f, Finset (Pat w)) (hp : ∀ w p, p ∈ P w → FirstSeparatedEar w p e v)
    (r : FirstEarOutside e v hv → f.support) :
    firstEarOutsideMultiplicity e v hv P r ≤
      (firstSixCopyPatterns (fun i => (r (firstSixCopyOrder e v hv i)).val)).card := by
  apply Finset.sup_le
  rintro ⟨x,y⟩ _
  let w := firstEarWord e v hv r x y
  have eq : (fun j => (w (firstRemainingPosition e v j)).val) = fun i => (r (firstSixCopyOrder e v hv i)).val := by
    funext i
    exact congrArg Subtype.val ((ear_word_specs hv r x y).2.2 (firstSixCopyOrder e v hv i))
  exact (first_outside_count_le_six w e v (P w) (hp w)).trans_eq (congrArg (fun u => (firstSixCopyPatterns u).card) eq)

/-- Full six-copy tree-amplitude mass in the row-disjoint native minimum
sector. Each twelve-tree word is counted in its original order. -/
noncomputable def firstSixCopyMass (γ : ℝ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ u : Rem → f.support, (∏ i, firstTreeAmplitude γ f (u i).val)*(firstSixCopyPatterns (fun i => (u i).val)).card

open private normTree from roadmap.critical_first_reciprocal_kernel

/-- Summing over exterior words in any fixed ear position costs at most
the same six-copy mass, independently of the two missing copy positions. -/
theorem first_ear_outside_mass_le_six {f : DerivationTree →₀ ℝ} (γ : ℝ) (e v : Fin 8) (hv : e ≠ v)
    (P : ∀ w : Word f, Finset (Pat w)) (hp : ∀ w p, p ∈ P w → FirstSeparatedEar w p e v) :
    firstEarOutsideMass γ e v hv P ≤ firstSixCopyMass γ f := by
  let E := firstSixCopyOrder e v hv
  let U := E.symm.arrowCongr (Equiv.refl f.support)
  let t (x : f.support) := firstTreeAmplitude γ f x.val
  let M (u : Rem → f.support) := (∏ i, t (u i))*((firstSixCopyPatterns fun i => (u i).val).card : ℝ)
  have eq (r : FirstEarOutside e v hv → f.support) : M (U r) =
      (∏ i, t (r i))*((firstSixCopyPatterns (fun i => (r (E i)).val)).card : ℝ) := by
    change (∏ i, t (r (E i)))*_ = _
    rw [E.prod_comp (fun i => t (r i))]
    rfl
  calc
    _ ≤ ∑ r, M (U r) := Finset.sum_le_sum fun r _ => by
      rw [eq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast first_ear_outside_multiplicity_le_six e v hv P hp r)
        (Finset.prod_nonneg fun _ _ => by dsimp [t,firstTreeAmplitude,normTree]; positivity)
    _ = _ := U.sum_comp M

/-- All 56 possible ordered choices of an ear are dominated by the same
row-disjoint six-copy mass. -/
theorem first_reduced_ear_mass_le_six (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) :
    firstReducedEarMass γ f P ≤ 56*firstSixCopyMass γ f := by
  calc
    _ ≤ ∑ _ : FirstEarChoice, firstSixCopyMass γ f := Finset.sum_le_sum fun a _ =>
      first_ear_outside_mass_le_six γ _ _ _ _ (fun _ _ hp => (Finset.mem_filter.mp hp).2)
    _ = _ := by
      have count : Fintype.card FirstEarChoice = 56 := by decide
      rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_ofNat]

end EllipsoidFitting.Roadmap.ProfileEscape
