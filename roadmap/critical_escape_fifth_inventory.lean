import roadmap.critical_escape_paired_rows

/-! # Exceptional columns in the remaining fifth deficit

With no exceptional rows, the incidence identity fixes the total column
multiplicity. Fifteen exceptional columns have one unit of surplus over triples.
Sixteen columns have none. The cubic head savings also fix the four head
multiplicities in the fifteen-column case. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins
open private incidence_sum from roadmap.critical_profile_placement_mass
open private head_savings sum_card_triples incidentPins incidentPins_card single_head_quartet from roadmap.critical_escape_paired_rows

/-- The two possible inventories of exceptional labels at deficit five and
effective incidence above forty. Each inventory refers only to the physical
pin membership of the four heads and four tails. -/
def FifthColumnInventory {r c : ℕ} (M : PinMembership r c) : Prop :=
  r = 0 ∧
    ((c = 15 ∧ profileIncidencesWithHeads 3 M = 41 ∧
      (∃ a, (M.cols a).card = 4 ∧ ∀ b, b ≠ a → (M.cols b).card = 3) ∧
      (∃ i : Fin 4, colCount M (i,true) = 2 ∧ ∀ j, j ≠ i → colCount M (j,true) = 1)) ∨
     (c = 16 ∧ (∀ a, (M.cols a).card = 3) ∧
      (profileIncidencesWithHeads 3 M = 41 ∨ profileIncidencesWithHeads 3 M = 42)))

private theorem single_surplus {n k : ℕ} (p : Fin n → ℕ) (hmin : ∀ i, k ≤ p i)
    (hsum : ∑ i, p i = n*k+1) :
    ∃ i, p i = k+1 ∧ ∀ j, j ≠ i → p j = k := by
  let e (i) := p i-k
  have he := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun i _ => Nat.sub_add_cancel (hmin i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hsum] at he
  have he1 : ∑ i,e i = 1 := by dsimp [e]; omega
  obtain ⟨i,hi⟩ : ∃ i,e i ≠ 0 := by
    by_contra! h
    simp [h] at he1
  have hle := Finset.single_le_sum (s:=Finset.univ) (f:=e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨i,by dsimp only [e] at hi hle ⊢; dsimp only [e] at he1; omega,?_⟩
  intro j hji
  have hpair : e j + e i ≤ ∑ a,e a := by
    rw [←Finset.sum_pair hji]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have := hmin j
  dsimp only [e] at *
  omega

/-- Every surviving signed sector at deficit five and effective incidence
above forty has one of the two exact column inventories. -/
theorem live_fifth_column_inventory {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 5)
    (hi : 40 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))) :
    FifthColumnInventory (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) := by
  let flip := alternatingFlip 2
  let c := (tripleGroupClasses (nativeColGroups (p:=X.pattern) flip)).card
  let M := nativePinMembership (p:=X.pattern) flip
  let E := profileIncidencesWithHeads 3 M
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  obtain ⟨hr,hcols,hupper⟩ := live_upper_paired_inventory (z:=5) C X hlive hz hi
  change c = 15 ∨ c = 16 at hcols
  change E ≤ 42 at hupper
  change 40 < E at hi
  have hrow (u : ProfileGroup) : rowCount M u = 0 := by
    have h := Fintype.card_subtype_le (fun i => u ∈ M.rows i)
    simp only [Fintype.card_fin] at h
    exact Nat.le_zero.mp (h.trans_eq hr)
  let s := ∑ u,colCount M u
  have hsc : s = 2*c+16 := by
    have hs := (native_inventory_bounds hsect X.witness 5 hz).1
    have hr' := congrArg (4*·) hr
    change 4*(tripleGroupClasses (nativeRowGroups (p:=X.pattern) flip)).card = 0 at hr'
    change 2*(∑ u,rowCount M u)+s =
      4*(tripleGroupClasses (nativeRowGroups (p:=X.pattern) flip)).card+2*c+2*5+6 at hs
    simp only [hr',hrow,Nat.zero_add,Finset.sum_const_zero,Nat.mul_zero] at hs
    omega
  have hc : (∑ a,(M.cols a).card) = s := by
    simpa only [s,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have ht (a : Fin c) : 3 ≤ (M.cols a).card :=
    (numberedClasses_range (nativeColGroups (p:=X.pattern) flip) _).mp ⟨a,rfl⟩
  refine ⟨hr,?_⟩
  rcases hcols with h15|h16
  · have hneq : E ≠ 42 := by
      intro h
      have he := (live_top_paired_inventory (z:=5) C X hlive hz h).2.1
      change c = 16 at he
      omega
    have h41 : E = 41 := by omega
    have hsingle := single_surplus (k:=3) (fun a => (M.cols a).card) ht (by change _ = c*3+1; omega)
    refine Or.inl ⟨h15,h41,hsingle,?_⟩
    let p (i : Fin 4) := colCount M (i,true)
    have hp i : 1 ≤ p i := by
      have h := native_group_has_pin hsect X.witness (i,true)
      change 1 ≤ rowCount M (i,true) + colCount M (i,true) at h
      simpa only [hrow,zero_add,p] using h
    have hsave := head_savings M
    rw [profileIncidences] at hsave
    simp only [hrow,zero_add] at hsave
    change (∑ i,min 3 (p i)) + E = s at hsave
    obtain ⟨i,hi,hj⟩ := single_surplus (k:=1) (fun i => min 3 (p i))
      (fun i => le_min (by decide) (hp i)) (by omega)
    exact ⟨i,by change p i = 2; omega,fun j hji => by have := hj j hji; change p j = 1; omega⟩
  · refine Or.inr ⟨h16,fun a => Nat.le_antisymm (sum_card_triples M.cols ht (by change _ = 3*c; omega) a) (ht a),?_⟩
    change E = 41 ∨ E = 42
    omega

/-- The unique quadruple column in the fifteen-column inventory contains both
heads and both tails of the trace-neighbor pair opposite the double-pinned head. -/
theorem live_fifth_fifteen_quartet {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 5)
    (hi : 40 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)))
    (hc : (tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card = 15) :
    let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
    ∃ i : Fin 4, colCount M (i,true) = 2 ∧ (∀ j, j ≠ i → colCount M (j,true) = 1) ∧
      ∃ a, (∀ b, b ≠ a → (M.cols b).card = 3) ∧
        M.cols a = if i=1 ∨ i=2 then {(3,true),(0,true),(3,false),(0,false)}
                   else {(1,true),(2,true),(1,false),(2,false)} := by
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  obtain ⟨hr,h15|h16⟩ := live_fifth_column_inventory C X hlive hz hi
  swap
  · omega
  obtain ⟨_,_,⟨a,ha,ha'⟩,⟨i,hi,hi'⟩⟩ := h15
  refine ⟨i,hi,hi',a,ha',?_⟩
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  have hsingle (j : Fin 4) (hj : j ≠ i) : (incidentPins M (j,true)).card ≤ 1 := by
    have hrow := Fintype.card_subtype_le (fun a => (j,true) ∈ M.rows a)
    simp only [Fintype.card_fin] at hrow
    change rowCount M (j,true) ≤ _ at hrow
    rw [incidentPins_card,hi' j hj]
    have := hrow.trans_eq hr
    omega
  have hpair (j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) (hn : nextIndex j = k)
      (hjflip : alternatingFlip 2 j = true) (hkflip : alternatingFlip 2 k = false)
      (hcard : ({(j,true),(k,true),(j,false),(k,false)} : Finset ProfileGroup).card = 4) :
      M.cols a = {(j,true),(k,true),(j,false),(k,false)} := by
    obtain ⟨x,hx⟩ := single_head_quartet hsect X.witness j k hjk hn hjflip hkflip (hsingle j hj) (hsingle k hk)
    cases x with
    | inl b => exact Fin.elim0 (Fin.cast hr b)
    | inr b =>
      change _ ⊆ M.cols b at hx
      have hsize := Finset.card_le_card hx
      rw [hcard] at hsize
      obtain rfl : b = a := by
        by_contra hb
        have h3 : (M.cols b).card = 3 := ha' b hb
        omega
      exact (Finset.eq_of_subset_of_card_le hx (ha.trans hcard.symm).le).symm
  by_cases h : i=1 ∨ i=2
  · rw [ite_eq_left h]
    apply hpair 3 0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) <;>
      rcases h with rfl|rfl <;> decide
  · rw [ite_eq_right h]
    exact hpair 1 2 (fun hi => h (.inl hi.symm)) (fun hi => h (.inr hi.symm))
      (by decide) (by decide) (by decide) (by decide) (by decide)

end EllipsoidFitting.Roadmap.ProfileEscape
