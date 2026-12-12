import roadmap.critical_first_pair_mode_count
import roadmap.critical_first_dense_pair_count
import roadmap.critical_first_aligned_quartet_mass
import roadmap.critical_first_local_disjoint_capacity

/-! # Summing the entire first native minimum

The three possible reciprocal pair types have summable four-tree capacities.
The disjoint type uses the two-sided reconstruction count. Dense and sparse
types use the three perfect matchings of the four tree shapes. The four
local restrictions glue uniquely, so an arbitrary selection of first minima
on either calibrated family has absolute signed mass of order d⁻³. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private treeIso from roadmap.critical_first_minimum_orbits
open private isoTargetEquiv from graph.backtrack_leading_covariance

private abbrev Pos := Fin 16
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

private noncomputable abbrev within (s : CopyTrees) := Fintype.card (treeIso (s 0) (s 1))
private theorem within_eq (e : Fin 8) :
    Fintype.card (BipartiteShape.Iso (T w (copyFirstTree e)).transpose (T w (copySecondTree e))) =
      within (firstSourceTrees w e) := by
  let S := T w (copyFirstTree e)
  let U := T w (copySecondTree e)
  change Fintype.card (BipartiteShape.Iso S.transpose U) = Fintype.card (BipartiteShape.Iso S U)
  rw [BipartiteShape.Iso.card_comm S.transpose U,BipartiteShape.Iso.card_comm S U]
  exact (Fintype.card_congr (isoTargetEquiv (τ:=U) ((Cactus.encode ((w (copyFirstTree e)).val)).transposeIso
    (Cactus.encode_boundarySymmetric _)))).symm

/-- A pair capacity for every native minimum, including mixed layouts. -/
noncomputable def firstCompletePairCapacity (s t : CopyTrees) :=
  4*firstReciprocalCapacity s t + 2^1280*firstAlignedQuartetCapacity s t

theorem first_complete_pair_restrictions (F : Finset (Pat w))
    (hp : F ⊆ minimumNativePatterns (q:=4) (n:=0) _) (l : FirstFourPairLayout) (j : Fin 4) :
    (firstMixedPairRestrictions w F l j).card ≤
      firstCompletePairCapacity (firstSourceTrees w (l (j,false))) (firstSourceTrees w (l (j,true))) := by
  let e := l (j,false)
  let v := l (j,true)
  let s := firstSourceTrees w e
  let t := firstSourceTrees w v
  have ne : v ≠ e := by simp [v,e]
  let N : Option Bool → ℕ
    | none => 4*firstReciprocalCapacity s t
    | some true => 2^1280*(within s*within t)
    | some false => 2^1280*firstSparsePairCapacity s t
  apply (first_pair_restrictions_le_modes w F hp l j N ?_).trans_eq
  · change _ + 2^1280*(within s*within t) + 2^1280*firstSparsePairCapacity s t =
      _ + 2^1280*(within s*within t + firstSparsePairCapacity s t)
    rw [Nat.mul_add,Nat.add_assoc]
  · intro b A _ pat hpat mode inj
    have mins (a : A) := hp (hpat a)
    cases b with
    | none => exact first_disjoint_matched_restrictions_card w pat e v ne mins mode inj
    | some bit =>
      cases bit with
      | false => exact first_sparse_matched_restrictions_card w pat e v ne mins mode inj
      | true =>
        have data (a : A) := mode a
        have aligned (a : A) : ((firstExternalSharedClasses (pat a).square e).Nonempty ∧
            (firstExternalSharedClasses (pat a).square v).Nonempty) ∧
            (∃ E, FirstDenseAlignment (ts w) (pat a) e E) ∧ ∃ V, FirstDenseAlignment (ts w) (pat a) v V := by
          obtain ⟨W,_,_,he,hv⟩ := data a
          have atCopy (i : Fin 8) (h : FirstSharedInteriorMode w (pat a) W i true) :=
            first_dense_copy_alignment w (pat a) W (mins a) i h.1
              ((first_dense_iff_two_root_exports w (pat a) W (mins a) h.1).mpr h.2.2)
          exact ⟨⟨he.1,hv.1⟩,atCopy e he,atCopy v hv⟩
        have h := first_dense_pair_restrictions_card w pat e v mins (fun a => (aligned a).1)
          (fun a => (aligned a).2) inj
        rw [within_eq w e,within_eq w v,Nat.mul_assoc] at h
        have powers : (2:ℕ)^512 ≤ 2^1280 := Nat.pow_le_pow_right (by decide) (by decide)
        exact h.trans (Nat.mul_le_mul_right (within s*within t) powers)

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision ProperRecursion VerticalTailVariance
open private entry from roadmap.critical_first_local_pair_mass
open private normTree from roadmap.critical_first_reciprocal_kernel
open private costMoment_filter_le from roadmap.critical_first_branch_moments
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

/-- All local count types together have bounded four-tree mass. -/
theorem first_complete_local_pair_mass {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (P : FirstPatternSelector)
    (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) :
    firstLocalPairMass γ f P ≤ 4*(468*(FiniteForcing.costMoment γ f)^2) +
      ((2^1280:ℕ):ℝ)*(3*(orderedMass γ f)^2) := by
  let A := fun x : FirstTreePair f => firstTreeAmplitude γ f x.1.val*firstTreeAmplitude γ f x.2.val
  let K := fun (L : CopyTrees → CopyTrees → ℕ) (x y : FirstTreePair f) =>
    A x*A y*(L (firstCopyTreesOfPair x) (firstCopyTreesOfPair y):ℝ)
  have h := first_local_pair_mass_le_kernel (f:=f) hγ P firstCompletePairCapacity (fun w l j =>
    first_complete_pair_restrictions w _ (hp _) l j)
  change _ ≤ ∑ x, ∑ y, K firstCompletePairCapacity x y at h
  have split (x y) : K firstCompletePairCapacity x y =
      4*K firstReciprocalCapacity x y + ((2^1280:ℕ):ℝ)*K firstAlignedQuartetCapacity x y := by
    dsimp only [K,firstCompletePairCapacity]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp_rw [split,Finset.sum_add_distrib,←Finset.mul_sum] at h
  apply h.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (first_reciprocal_pair_mass hγ hf) (by norm_num))
    (mul_le_mul_of_nonneg_left (first_aligned_quartet_mass hγ hf) (Nat.cast_nonneg _))

/-- Uniform four-tree mass bound on both calibrated samples before applying
the dimensional prefactor or selecting a cutoff. -/
theorem calibrated_first_complete_local_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ P : FirstPatternSelector, (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
        firstLocalPairMass (aspect d (m d)) f P ≤ C := by
  let C : ℝ := 4*(468*(300000000:ℝ)^2) + ((2^1280:ℕ):ℝ)*3
  refine ⟨C,add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by norm_num)),?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ keep _ f P hp
  let γ := aspect d (m d)
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have proper (t) (ht : t ∈ f.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have cost := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  have mass := (orderedMass_filter_le γ hγ f₀ keep).trans hd.2.2.2.2.2.1
  have c0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)
  have m0 : 0 ≤ orderedMass γ f := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have local_le : firstLocalPairMass γ f P ≤ C := by
    apply (first_complete_local_pair_mass hγ f proper P hp).trans
    dsimp only [C]
    have cm := pow_le_pow_left₀ c0 cost 2
    have mm := pow_le_one₀ m0 mass (n:=2)
    exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (by linarith only [mm]) (Nat.cast_nonneg _))
  exact local_le

/-- The complete first minimum and every selected subfamily have absolute
signed mass O(d⁻³) on either calibrated family, with a common constant
independent of the tree cutoff and the coefficient filter. -/
theorem calibrated_first_complete_minimum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ B/(d:ℝ)^3 := by
  obtain ⟨C,hC,hbound⟩ := calibrated_first_complete_local_mass hε hu fam
  refine ⟨4^8*(40320*C^4),by positivity,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam,hbound] with d hd hb f₀ keep _ f T P hp
  have local_le := hb keep P hp
  have hγ : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  have nonneg : 0 ≤ firstLocalPairMass (aspect d (m d)) f P := by
    unfold firstLocalPairMass
    apply Finset.sum_nonneg
    intro z _
    dsimp only [entry,firstTreeAmplitude,normTree]
    positivity
  apply (first_selected_minimum_le_local_pair_mass hd.1 hd.2.1 ε T f P hp).trans
  calc
    _ ≤ ((4:ℝ)^8/(d:ℝ)^3)*(40320*C^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg local_le 4) (by norm_num)
    _ = _ := by ring

end EllipsoidFitting.Roadmap.ProfileEscape
