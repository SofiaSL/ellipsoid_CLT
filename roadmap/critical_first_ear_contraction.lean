import roadmap.critical_first_reciprocal_kernel
import roadmap.critical_first_pair_gluing

/-! # Summing a separated ear in the minimum eighth moment

With the relations on the twelve outside trees fixed, all extensions and
all four remaining tree amplitudes have a joint bound by the square of the
second cost moment. The same estimate counts any family of outside
restrictions once per distinct restriction.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision
open private normTree from roadmap.critical_first_reciprocal_kernel
open private costMoment_filter_le from roadmap.critical_first_branch_moments

private abbrev Word (f : DerivationTree →₀ ℝ) := Fin 16 → f.support
private abbrev Pat {f : DerivationTree →₀ ℝ} (w : Word f) := TraceOverlapPattern (Shapes (fun i => (w i).val))

private theorem compatible_codes_eq {f : DerivationTree →₀ ℝ} (w : Word f) (e v : Fin 8) :
    firstCompatiblePairCodes w e v = firstCopyCompatibleCodes (firstSourceTrees w e) (firstSourceTrees w v) := by
  ext c
  simp only [firstCompatiblePairCodes,firstCopyCompatibleCodes,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨h true,h false⟩
  · intro h b
    cases b
    · exact h.2
    · exact h.1

/-- For fixed outside relations, the number of actual extensions is at
most four times the smaller of the forward and reverse capacities. -/
theorem first_pair_extensions_le_reciprocal {f : DerivationTree →₀ ℝ} (w : Word f) (e v : Fin 8) (base : Pat w) :
    (firstPairExtensions w e v base).card ≤ 4*firstReciprocalCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  have bound (i j : Fin 8) : (firstPairExtensions w i j base).card ≤
      4*firstDirectedCopyCapacity (firstSourceTrees w i) (firstSourceTrees w j) := by
    apply (first_pair_extensions_card w i j base).trans_eq
    rw [compatible_codes_eq]
    let C := (firstCopyCompatibleCodes (firstSourceTrees w i) (firstSourceTrees w j)).card
    let A := firstTreeAutCount (w (copyFirstTree j)).val
    let B := firstTreeAutCount (w (copySecondTree j)).val
    change C*(4*A*B) = 4*(C*(A*B))
    ring
  unfold firstReciprocalCapacity
  rcases le_total (firstDirectedCopyCapacity (firstSourceTrees w e) (firstSourceTrees w v))
    (firstDirectedCopyCapacity (firstSourceTrees w v) (firstSourceTrees w e)) with h | h
  · rw [min_eq_left h]; exact bound e v
  · rw [min_eq_right h,first_pair_extensions_comm w e v base]; exact bound v e

/-- Number of distinct square and circle relations seen on the twelve
remaining positions of a selected family of original patterns. -/
noncomputable def firstOutsideCount {f : DerivationTree →₀ ℝ} {w : Word f} (e v : Fin 8) (P : Finset (Pat w)) : ℕ :=
  (P.image (fun p => firstPatternRestriction p (fun i => ¬ (copyOf i = e ∨ copyOf i = v)))).card

theorem first_ear_family_card {f : DerivationTree →₀ ℝ} (w : Word f) (e v : Fin 8) (P : Finset (Pat w))
    (hp : ∀ p ∈ P, FirstSeparatedEar w p e v) :
    P.card ≤ firstOutsideCount e v P*(4*firstReciprocalCapacity (firstSourceTrees w e) (firstSourceTrees w v)) := by
  let key := fun p : Pat w => firstPatternRestriction p (fun i => ¬ (copyOf i = e ∨ copyOf i = v))
  let K := 4*firstReciprocalCapacity (firstSourceTrees w e) (firstSourceTrees w v)
  calc P.card = ∑ z ∈ P.image key, (P.filter fun p => key p = z).card :=
         Finset.card_eq_sum_card_fiberwise (fun p h => Finset.mem_image_of_mem _ h)
       _ ≤ ∑ _z ∈ P.image key, K := by
         apply Finset.sum_le_sum
         intro z hz
         obtain ⟨base,_,rfl⟩ := Finset.mem_image.mp hz
         apply (Finset.card_le_card (t:=firstPairExtensions w e v base) _).trans (first_pair_extensions_le_reciprocal w e v base)
         intro p h
         obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
         exact Finset.mem_filter.mpr ⟨(hp p h₁).1,hp p h₁,h₂⟩
       _ = _ := by simp only [Finset.sum_const,smul_eq_mul]; rfl

/-- The four original absolute amplitudes pay for every separated-ear
extension. The remaining factor counts outside relations only. The
other twelve trees may be fixed arbitrarily. -/
theorem first_ear_contraction {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (e v : Fin 8)
    (w : FirstTreePair f → FirstTreePair f → Word f)
    (hs : ∀ x y, firstSourceTrees (w x y) e = firstCopyTreesOfPair x)
    (ht : ∀ x y, firstSourceTrees (w x y) v = firstCopyTreesOfPair y)
    (P : ∀ x y, Finset (Pat (w x y))) (hp : ∀ x y p, p ∈ P x y → FirstSeparatedEar (w x y) p e v)
    (N : ℕ) (hN : ∀ x y, firstOutsideCount e v (P x y) ≤ N) :
    let A := fun x : FirstTreePair f => firstTreeAmplitude γ f x.1.val*firstTreeAmplitude γ f x.2.val
    (∑ x, ∑ y, A x*A y*(P x y).card) ≤ 1872*(FiniteForcing.costMoment γ f)^2*N := by
  intro A
  have hcap (x y) : ((P x y).card:ℝ) ≤ (N:ℝ)*(4*firstReciprocalCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)) := by
    have h := (first_ear_family_card (w x y) e v (P x y) (hp x y)).trans (Nat.mul_le_mul_right _ (hN x y))
    rw [hs,ht] at h
    exact_mod_cast h
  have h := first_reciprocal_pair_mass hγ hf
  have hA (x : FirstTreePair f) : 0 ≤ A x := by dsimp [A,firstTreeAmplitude,normTree]; positivity
  calc
    _ ≤ ∑ x, ∑ y, (4*(N:ℝ))*(A x*A y*firstReciprocalCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        (mul_le_mul_of_nonneg_left (hcap x y) (mul_nonneg (hA x) (hA y))).trans_eq (by ring)
    _ ≤ (4*(N:ℝ))*(468*(FiniteForcing.costMoment γ f)^2) := by
      simp_rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The ordered quadruple of source and destination tree positions. -/
def firstEarPositions (e v : Fin 8) (h : e ≠ v) : (Fin 2 × Fin 2) ↪ Fin 16 where
  toFun p := finProdFinEquiv (![e,v] p.1,p.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    change j = j' at h₂
    change ![e,v] i = ![e,v] i' at h₁
    subst j'
    fin_cases i <;> fin_cases i' <;> simp_all

/-- The twelve positions outside the reciprocal pair. -/
abbrev FirstEarOutside (e v : Fin 8) (h : e ≠ v) := {i : Fin 16 // i ∉ Set.range (firstEarPositions e v h)}

private noncomputable def earLayout (e v : Fin 8) (h : e ≠ v) :
    (Fin 2 × Fin 2) ⊕ FirstEarOutside e v h ≃ Fin 16 :=
  ((firstEarPositions e v h).toEquivRange.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

theorem first_ear_outside_card (e v : Fin 8) (h : e ≠ v) :
    Fintype.card (FirstEarOutside e v h) = 12 := by
  have hc := Fintype.card_congr (earLayout e v h)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hc
  omega

private def quadEquiv (α : Type*) : (Fin 2 × Fin 2 → α) ≃ (α × α) × (α × α) where
  toFun t := ((t (0,0),t (0,1)),(t (1,0),t (1,1)))
  invFun t := fun p => ![![t.1.1,t.1.2],![t.2.1,t.2.2]] p.1 p.2
  left_inv t := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

private noncomputable def wordEquiv (α : Type*) (e v : Fin 8) (h : e ≠ v) :
    (Fin 16 → α) ≃ (FirstEarOutside e v h → α) × (α × α) × (α × α) :=
  ((earLayout e v h).symm.arrowCongr (Equiv.refl α)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ α).trans
      ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr (quadEquiv α))))

/-- The original sixteen positions assembled from twelve outside trees and
two ordered pairs. All cyclic positions and the native long marks are retained. -/
noncomputable def firstEarWord {f : DerivationTree →₀ ℝ} (e v : Fin 8) (h : e ≠ v)
    (r : FirstEarOutside e v h → f.support) (x y : FirstTreePair f) : Fin 16 → f.support :=
  (wordEquiv f.support e v h).symm (r,x,y)

private theorem ear_word_specs {f : DerivationTree →₀ ℝ} {e v : Fin 8} (h : e ≠ v)
    (r : FirstEarOutside e v h → f.support) (x y : FirstTreePair f) :
    let w := firstEarWord e v h r x y
    firstSourceTrees w e = firstCopyTreesOfPair x ∧ firstSourceTrees w v = firstCopyTreesOfPair y ∧
      ∀ i : FirstEarOutside e v h, w i.val = r i := by
  let w := firstEarWord e v h r x y
  have he : wordEquiv f.support e v h w = (r,x,y) := (wordEquiv f.support e v h).apply_symm_apply _
  constructor
  · funext i
    fin_cases i
    · exact congrArg (fun t => t.2.1.1.val) he
    · exact congrArg (fun t => t.2.1.2.val) he
  constructor
  · funext i
    fin_cases i
    · exact congrArg (fun t => t.2.2.1.val) he
    · exact congrArg (fun t => t.2.2.2.val) he
  · intro i
    exact congrArg (fun t => t.1 i) he

private theorem ear_prod {f : DerivationTree →₀ ℝ} {e v : Fin 8} (h : e ≠ v)
    (t : f.support → ℝ) (r : FirstEarOutside e v h → f.support) (x y : FirstTreePair f) :
    (∏ i, t (firstEarWord e v h r x y i)) = (∏ i, t (r i))*((t x.1*t x.2)*(t y.1*t y.2)) := by
  let w := firstEarWord e v h r x y
  have he : wordEquiv f.support e v h w = (r,x,y) := (wordEquiv f.support e v h).apply_symm_apply _
  have hpos (i j : Fin 2) : w (earLayout e v h (.inl (i,j))) = (quadEquiv _).symm (x,y) (i,j) := by
    fin_cases i <;> fin_cases j
    · exact congrArg (fun t => t.2.1.1) he
    · exact congrArg (fun t => t.2.1.2) he
    · exact congrArg (fun t => t.2.2.1) he
    · exact congrArg (fun t => t.2.2.2) he
  have hout (i : FirstEarOutside e v h) : w (earLayout e v h (.inr i)) = r i := (ear_word_specs h r x y).2.2 i
  change (∏ i, t (w i)) = _
  rw [←(earLayout e v h).prod_comp (fun i => t (w i)),Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [hpos,hout,Fin.prod_univ_two]
  exact mul_comm _ _

/-- The largest number of distinct outside restrictions at fixed twelve
trees, taken over the four omitted trees. -/
noncomputable def firstEarOutsideMultiplicity {f : DerivationTree →₀ ℝ} (e v : Fin 8) (h : e ≠ v)
    (P : ∀ w : Word f, Finset (Pat w)) (r : FirstEarOutside e v h → f.support) : ℕ :=
  (Finset.univ : Finset (FirstTreePair f × FirstTreePair f)).sup (fun xy =>
    firstOutsideCount e v (P (firstEarWord e v h r xy.1 xy.2)))

/-- Weighted sum over twelve trees, counting only the distinct exterior
relations attainable at a given exterior word. -/
noncomputable def firstEarOutsideMass {f : DerivationTree →₀ ℝ} (γ : ℝ) (e v : Fin 8) (h : e ≠ v)
    (P : ∀ w : Word f, Finset (Pat w)) : ℝ :=
  ∑ r : FirstEarOutside e v h → f.support, (∏ i, firstTreeAmplitude γ f (r i).val)*
    firstEarOutsideMultiplicity e v h P r

/-- A full sixteen-position sum with a designated separated ear reduces
to one twelve-position exterior sum. This uses actual restrictions of the
selected patterns, including when the selection depends on all sixteen trees. -/
theorem first_ear_sum_le_outside_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (e v : Fin 8) (h : e ≠ v)
    (P : ∀ w : Word f, Finset (Pat w)) (hp : ∀ w p, p ∈ P w → FirstSeparatedEar w p e v) :
    (∑ w : Word f, (∏ i, firstTreeAmplitude γ f (w i).val)*(P w).card) ≤
      (1872*(FiniteForcing.costMoment γ f)^2)*firstEarOutsideMass γ e v h P := by
  let t := fun a : f.support => firstTreeAmplitude γ f a.val
  have hn (a : f.support) : 0 ≤ t a := by dsimp [t,firstTreeAmplitude,normTree]; positivity
  let E := wordEquiv f.support e v h
  let G := fun w : Word f => (∏ i, t (w i))*((P w).card:ℝ)
  change (∑ w, G w) ≤ _
  rw [←E.symm.sum_comp G,Fintype.sum_prod_type]
  unfold firstEarOutsideMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let w := firstEarWord e v h r (f:=f)
  let K := firstEarOutsideMultiplicity e v h P r
  have hK (x y : FirstTreePair f) : firstOutsideCount e v (P (w x y)) ≤ K :=
    Finset.le_sup (f:=fun xy : FirstTreePair f × FirstTreePair f => firstOutsideCount e v (P (w xy.1 xy.2))) (b:=(x,y)) (Finset.mem_univ _)
  have H := first_ear_contraction hγ hf e v w (fun x y => (ear_word_specs h r x y).1)
    (fun x y => (ear_word_specs h r x y).2.1) (fun x y => P (w x y)) (fun x y => hp (w x y)) K hK
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, (∏ i, t (firstEarWord e v h r x y i))*((P (w x y)).card:ℝ)) ≤ _
  simp_rw [ear_prod h t r,mul_assoc (∏ i, t (r i)),←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left H (Finset.prod_nonneg fun i _ => hn (r i))).trans_eq (by dsimp only [K,t]; ring)

open private symmetricWeight selected_le_budget from roadmap.critical_first_minimum_matchings
open private normTree from roadmap.critical_first_reciprocal_kernel

private theorem native_weight_le_product {f : DerivationTree →₀ ℝ} (γ : ℝ) (w : Word f) :
    symmetricWeight γ w ≤ ∏ i, firstTreeAmplitude γ f (w i).val := by
  let L := ∑ i, (w i).val.leafCount
  have hleaf : (2:ℝ)^(L/2) ≤ (Real.sqrt 2)^L := calc
    _ = (Real.sqrt 2)^(2*(L/2)) := by rw [pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) (by omega)
  simp only [firstTreeAmplitude,normTree,Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,←Finset.abs_prod]
  unfold symmetricWeight
  dsimp only
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hleaf (by positivity)) (by positivity)

/-- Ordered choices of a copy and a different partner. -/
abbrev FirstEarChoice := Σ e : Fin 8, {v : Fin 8 // e ≠ v}

/-- Part of the selection carrying a designated separated ear. -/
noncomputable def firstEarSelection {f : DerivationTree →₀ ℝ} (P : FirstPatternSelector) (a : FirstEarChoice)
    (w : Word f) : Finset (Pat w) :=
  (P (fun i => (w i).val)).filter (fun p => FirstSeparatedEar w p a.1 a.2.val)

/-- Price of all twelve-tree exterior words after removing a reciprocal
pair. The sum ranges over the 56 ordered choices of its position. -/
noncomputable def firstReducedEarMass (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) : ℝ :=
  ∑ a : FirstEarChoice, firstEarOutsideMass (f:=f) γ a.1 a.2.val a.2.property (firstEarSelection P a)

/-- At the first minimum, the contribution of every row-disjoint selection
is controlled by an explicit sum over twelve exterior trees and their
distinct restrictions, with its original d⁻³ prefactor. -/
theorem first_selected_minimum_le_twelve_tree_mass {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (hrow : ∀ (w : Word f) p, p ∈ P (fun i => (w i).val) →
      ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    let γ := aspect d m
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3*
      (1872*(FiniteForcing.costMoment γ f)^2*firstReducedEarMass γ f P) := by
  let γ := aspect d m
  let K := 1872*(FiniteForcing.costMoment γ f)^2
  let U (w : Word f) := ∏ i, firstTreeAmplitude γ f (w i).val
  let Q := @firstEarSelection f P
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have nonneg (w : Word f) : 0 ≤ U w := Finset.prod_nonneg fun _ _ => by dsimp [firstTreeAmplitude,normTree]; positivity
  have cover (w : Word f) : (P (fun i => (w i).val)).card ≤ ∑ a : FirstEarChoice, (Q a w).card := by
    apply (Finset.card_le_card (t:=Finset.univ.biUnion (fun a : FirstEarChoice => Q a w)) _).trans Finset.card_biUnion_le
    intro p hP
    obtain ⟨i,j,_,ears⟩ := first_minimum_two_ear_extensions w (hp _ hP) (hrow w p hP)
    obtain ⟨v,hv,member⟩ := ears i (Finset.mem_insert_self ..)
    exact Finset.mem_biUnion.mpr ⟨⟨i,v,hv.symm⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hP,(Finset.mem_filter.mp member).2.1⟩⟩
  have weighted : (∑ w : Word f, symmetricWeight γ w*((P (fun i => (w i).val)).card:ℝ)) ≤ K*firstReducedEarMass γ f P := calc
    _ ≤ ∑ w : Word f, U w*(∑ a : FirstEarChoice, ((Q a w).card:ℝ)) := Finset.sum_le_sum fun w _ =>
           mul_le_mul (native_weight_le_product γ w) (by exact_mod_cast cover w) (Nat.cast_nonneg _) (nonneg w)
    _ = ∑ a : FirstEarChoice, ∑ w : Word f, U w*((Q a w).card:ℝ) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ a : FirstEarChoice, K*firstEarOutsideMass γ a.1 a.2.val a.2.property (Q a) := Finset.sum_le_sum fun a _ =>
           first_ear_sum_le_outside_mass hγ hf a.1 a.2.val a.2.property (Q a) (fun _ _ h => (Finset.mem_filter.mp h).2)
    _ = _ := by rw [←Finset.mul_sum]; rfl
  simpa only [Nat.cast_one,one_mul] using selected_le_budget hd hm ε T f P hp (fun ts => (P ts).card) 1
    (fun _ => (one_mul _).ge) _ weighted

/-- On both calibrated samples the four eliminated trees and their
attachment multiplicities cost a dimension-independent constant. -/
theorem calibrated_first_minimum_twelve_tree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      (∀ (w : Word f) p, p ∈ P (fun i => (w i).val) →
        ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) →
      |firstSelectedMinimum ε d (m d) T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
        (1872*(300000000:ℝ)^2*firstReducedEarMass (aspect d (m d)) f P) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ keep _ f T P hp hrow
  have hγ : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  have hM := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  apply (first_selected_minimum_le_twelve_tree_mass hd.1 hd.2.1 ε T f
    (fun t ht => hd.2.2.2.1 _ (Finset.mem_filter.mp ht).1) P hp hrow).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)) hM _) (by norm_num)) _
  unfold firstReducedEarMass firstEarOutsideMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => by dsimp [firstTreeAmplitude,normTree]; positivity) (Nat.cast_nonneg _)

end EllipsoidFitting.Roadmap.ProfileEscape
