import roadmap.critical_first_mixed_pair_count
import roadmap.critical_first_four_pair_mass

/-! # A four-tree weighted count for the entire first minimum

For a specified quartet of trees, maximize the number of distinct restrictions
to that pair over the twelve exterior trees, the layout, and the selected
pair. Multiplying this count by the four original amplitudes gives a finite
sum. Its fourth power bounds the entire sixteen-tree minimum up to the
layout count and the original dimensional prefactor. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision
open private normTree from roadmap.critical_first_reciprocal_kernel
open private layout_count pairPositions fourWordEquiv from roadmap.critical_first_four_pair_mass
open private native_weight_le_product from roadmap.critical_first_ear_contraction
open private symmetricWeight selected_le_budget from roadmap.critical_first_minimum_matchings

private abbrev Word (f : DerivationTree →₀ ℝ) := Fin 16 → f.support
private abbrev Quartet (f : DerivationTree →₀ ℝ) := FirstTreePair f × FirstTreePair f

/-- The largest actual number of distinct pair restrictions with this quartet.
The maximum is over finitely many exterior words and pair positions. -/
noncomputable def firstLocalPairCapacity (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) (z : Quartet f) : ℕ :=
  (Finset.univ : Finset (FirstFourPairLayout × Word f × Fin 4)).sup fun v =>
    if fourWordEquiv f.support v.1 v.2.1 v.2.2 = z then
      (firstMixedPairRestrictions v.2.1 (P (fun i => (v.2.1 i).val)) v.1 v.2.2).card else 0

private theorem restriction_le (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (l : FirstFourPairLayout) (w : Word f) (j : Fin 4) :
    (firstMixedPairRestrictions w (P (fun i => (w i).val)) l j).card ≤
      firstLocalPairCapacity f P (fourWordEquiv f.support l w j) := by
  unfold firstLocalPairCapacity
  apply le_trans _ (Finset.le_sup (b:=(l,w,j)) (Finset.mem_univ _))
  simp

private noncomputable abbrev entry (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) (z : Quartet f) :=
  firstTreeAmplitude γ f z.1.1.val * firstTreeAmplitude γ f z.1.2.val *
    (firstTreeAmplitude γ f z.2.1.val * firstTreeAmplitude γ f z.2.2.val) * firstLocalPairCapacity f P z

/-- Original coefficient-weighted four-tree sum for a single paired group. -/
noncomputable def firstLocalPairMass (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) := ∑ z, entry γ f P z

private theorem split_word (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) (l : FirstFourPairLayout)
    (w : Word f) : (∏ j, firstTreeAmplitude γ f (w j).val) *
      (∏ i : Fin 4, (firstLocalPairCapacity f P (fourWordEquiv f.support l w i) : ℝ)) =
      ∏ i, entry γ f P (fourWordEquiv f.support l w i) := by
  rw [←(pairPositions l).prod_comp (fun j => firstTreeAmplitude γ f (w j).val),
    Fintype.prod_prod_type,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Fin.prod_univ_two]
  exact mul_comm _ _

/-- Sum the original nonnegative amplitudes over the whole sixteen-tree
word space before inserting the signed trace prefactor. -/
theorem first_minimum_word_weight_le_local_pair_mass {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ)
    (P : FirstPatternSelector) (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) :
    (∑ w : Word f, symmetricWeight γ w*(P (fun i => (w i).val)).card) ≤ 40320*(firstLocalPairMass γ f P)^4 := by
  let U := fun w : Word f => ∏ i, firstTreeAmplitude γ f (w i).val
  let K := fun (l : FirstFourPairLayout) (w : Word f) (i : Fin 4) => firstLocalPairCapacity f P (fourWordEquiv f.support l w i)
  have nonneg (w : Word f) : 0 ≤ U w := Finset.prod_nonneg fun _ _ => by dsimp [firstTreeAmplitude,normTree]; positivity
  have cover (w : Word f) : (P (fun i => (w i).val)).card ≤ ∑ l, ∏ i, K l w i :=
    (first_minimum_le_mixed_pair_restrictions w _ (hp _)).trans (Finset.sum_le_sum (fun l _ =>
      Finset.prod_le_prod (fun i _ => restriction_le f P l w i)))
  have one (l : FirstFourPairLayout) : (∑ w : Word f, U w * ∏ i, (K l w i : ℝ)) = (firstLocalPairMass γ f P)^4 := by
    simp_rw [show ∀ w : Word f, U w * ∏ i, (K l w i : ℝ) = ∏ i, entry γ f P (fourWordEquiv f.support l w i)
      from split_word γ f P l]
    rw [(fourWordEquiv f.support l).sum_comp (fun z => ∏ i, entry γ f P (z i)),
      ←Fintype.prod_sum (fun (_ : Fin 4) z => entry γ f P z)]
    simp [firstLocalPairMass]
  calc
    _ ≤ ∑ w : Word f, U w * ∑ l, ∏ i, (K l w i : ℝ) :=
      Finset.sum_le_sum fun w _ => mul_le_mul (native_weight_le_product γ w)
        (by exact_mod_cast cover w) (Nat.cast_nonneg _) (nonneg w)
    _ = ∑ l, ∑ w : Word f, U w * ∏ i, (K l w i : ℝ) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := by simp_rw [one]; simp [layout_count]

/-- A uniform constant for the local weighted count pays the entire first
minimum at order d⁻³. More generally the bound retains the actual fourth
power of the local count. -/
theorem first_selected_minimum_le_local_pair_mass {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) :
    |firstSelectedMinimum ε d m T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
      (40320*(firstLocalPairMass (aspect d m) f P)^4) := by
  have hγ : 0 ≤ aspect d m := by unfold aspect; positivity
  have bound := first_minimum_word_weight_le_local_pair_mass hγ f P hp
  simpa only [Nat.cast_one,one_mul] using selected_le_budget hd hm ε T f P hp (fun ts => (P ts).card)
    1 (fun _ => (one_mul _).ge) _ bound


/-- At the working eighth-moment exponent 201/100 the needed local mass
may grow like d^(99/400) for each pair. -/
theorem first_selected_minimum_of_local_pair_power {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (C : ℝ)
    (bound : firstLocalPairMass (aspect d m) f P ≤ C*(d:ℝ)^(99/400:ℝ)) :
    |firstSelectedMinimum ε d m T f P| ≤ (4^8*40320*C^4)*(d:ℝ)^(-(201/100:ℝ)) := by
  have hγ : 0 ≤ aspect d m := by unfold aspect; positivity
  have h0 : 0 ≤ firstLocalPairMass (aspect d m) f P := Finset.sum_nonneg (fun z _ => by
    dsimp only [entry,firstTreeAmplitude,normTree]; positivity)
  have h4 := pow_le_pow_left₀ h0 bound 4
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (first_selected_minimum_le_local_pair_mass hd hm ε T f P hp).trans
  calc
    _ ≤ (4^8/(d:ℝ)^3)*(40320*(C*(d:ℝ)^(99/400:ℝ))^4) := by gcongr
    _ = (4^8*40320*C^4)*((d:ℝ)^((99/400:ℝ)*4)/(d:ℝ)^3) := by
      rw [Real.rpow_mul hd'.le,Real.rpow_ofNat,mul_pow]; ring
    _ = _ := by
      rw [←Real.rpow_natCast (d:ℝ) 3,←Real.rpow_sub hd']; norm_num


/-- A kernel on the four actual tree shapes can bound the local capacity
without referring to the other twelve tree positions. -/
theorem first_local_pair_capacity_le {f : DerivationTree →₀ ℝ} (P : FirstPatternSelector)
    (K : CopyTrees → CopyTrees → ℕ) (bound : ∀ (w : Word f) (l : FirstFourPairLayout) (j : Fin 4),
      (firstMixedPairRestrictions w (P (fun i => (w i).val)) l j).card ≤
        K (firstSourceTrees w (l (j,false))) (firstSourceTrees w (l (j,true)))) (z : Quartet f) :
    firstLocalPairCapacity f P z ≤ K (firstCopyTreesOfPair z.1) (firstCopyTreesOfPair z.2) := by
  unfold firstLocalPairCapacity
  apply Finset.sup_le
  rintro ⟨l,w,j⟩ _
  split_ifs with h
  · subst z
    have side (b : Bool) : firstSourceTrees w (l (j,b)) =
        firstCopyTreesOfPair (if b then (fourWordEquiv f.support l w j).2 else (fourWordEquiv f.support l w j).1) := by
      funext i; cases b <;> fin_cases i <;> rfl
    simpa only [side,Bool.false_eq_true,if_false,if_true] using bound w l j
  · exact Nat.zero_le _

/-- The weighted sum of any pair-local majorant dominates the four-tree
mass on the original selected family. -/
theorem first_local_pair_mass_le_kernel {γ : ℝ} (hγ : 0 ≤ γ) {f : DerivationTree →₀ ℝ} (P : FirstPatternSelector)
    (K : CopyTrees → CopyTrees → ℕ) (bound : ∀ (w : Word f) (l : FirstFourPairLayout) (j : Fin 4),
      (firstMixedPairRestrictions w (P (fun i => (w i).val)) l j).card ≤
        K (firstSourceTrees w (l (j,false))) (firstSourceTrees w (l (j,true)))) :
    let A := fun x : FirstTreePair f => firstTreeAmplitude γ f x.1.val*firstTreeAmplitude γ f x.2.val
    firstLocalPairMass γ f P ≤ ∑ x, ∑ y, A x*A y*K (firstCopyTreesOfPair x) (firstCopyTreesOfPair y) := by
  intro A
  unfold firstLocalPairMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (first_local_pair_capacity_le P K bound (x,y)))
  dsimp [A,firstTreeAmplitude,normTree]
  positivity

end EllipsoidFitting.Roadmap.ProfileEscape
