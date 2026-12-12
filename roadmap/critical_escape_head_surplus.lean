import roadmap.critical_escape_neighbor_scale

/-! # Charging heads with few incidences to exceptional column surplus

A column of multiplicity at least four can receive a charge from a copy only
when both its head and its tail meet the column. At most half its multiplicity
can be charged, which fits in twice its excess over three. The native dimension
identity pays precisely two powers for each such excess. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private head_savings from roadmap.critical_escape_paired_rows
open private incidence_sum from roadmap.critical_profile_placement_mass

/-- The head's cubic saving and its contribution to the additional row weight. -/
noncomputable def headPayment {r c : ℕ} (M : PinMembership r c) (i : Fin 4) : ℕ :=
  min 3 (rowCount M (i,true)+colCount M (i,true)) + (rowCount M (i,true)+rowCount M (i,false))

/-- A head pays three, or it pays two and shares a column of multiplicity at
least four with its own tail. -/
def HeadSurplusPaid {r c : ℕ} (M : PinMembership r c) (i : Fin 4) : Prop :=
  3 ≤ headPayment M i ∨ (2 ≤ headPayment M i ∧
    ∃ j, (i,true) ∈ M.cols j ∧ (i,false) ∈ M.cols j ∧ 4 ≤ (M.cols j).card)

private noncomputable def chargedCopies (G : Finset ProfileGroup) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => (i,true) ∈ G ∧ (i,false) ∈ G ∧ 4 ≤ G.card)

private theorem chargedCopies_card (G : Finset ProfileGroup) :
    (chargedCopies G).card ≤ 2*(G.card-3) := by
  by_cases hg : 4 ≤ G.card
  · have hsub : (chargedCopies G) ×ˢ (Finset.univ : Finset Bool) ⊆ G := by
      rintro ⟨i,b⟩ hi
      have h := (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
      cases b
      · exact h.2.1
      · exact h.1
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool] at hh
    omega
  · simp [chargedCopies,hg]

theorem head_surplus_inventory {r c z : ℕ} (M : PinMembership r c) (ht : TriplePins M)
    (hs : 2*(∑u,rowCount M u)+(∑u,colCount M u) = 4*r+2*c+2*z+6)
    (hh : ∀ i, HeadSurplusPaid M i) : profileIncidencesWithHeads 3 M ≤ 6*z+6 := by
  let R := ∑u,rowCount M u
  let C := ∑u,colCount M u
  let U := ∑j,((M.cols j).card-3)
  let mark (i : Fin 4) (j : Fin c) : ℕ := if i∈chargedCopies (M.cols j) then 1 else 0
  have counts : (∑i,∑j,mark i j) ≤ 2*U := by
    rw [Finset.sum_comm]
    dsimp only [U]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mark,Finset.sum_boole,Nat.cast_id,Finset.filter_mem_eq_inter,Finset.univ_inter] using chargedCopies_card (M.cols j)
  have each (i : Fin 4) : 3 ≤ headPayment M i + ∑j,mark i j := by
    rcases hh i with hi | ⟨hi,j,hj⟩
    · omega
    have hm : i∈chargedCopies (M.cols j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hj' := Finset.single_le_sum (s:=Finset.univ) (f:=mark i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [show mark i j=1 by simp [mark,hm]] at hj'
    omega
  have htot := Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    headPayment,Finset.sum_add_distrib] at htot
  have hR : 3*r ≤ R := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ht.1 i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,incidence_sum] at h
    simpa [R,Nat.mul_comm] using h
  have hC : U+3*c=C := by
    have h := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => Nat.sub_add_cancel (ht.2 j))
    simpa only [U,C,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
      Nat.mul_comm c 3,incidence_sum] using h
  have hRh : (∑i : Fin 4,rowCount M (i,true)) + (∑i : Fin 4,rowCount M (i,false)) = R := by
    dsimp only [R]
    rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]
  have hsav := head_savings M
  rw [profileIncidences,Finset.sum_add_distrib] at hsav
  change _ + profileIncidencesWithHeads 3 M = R+C at hsav
  change 2*R+C=_ at hs
  omega

/-- A quotient column carrying both halves of the copy and two additional
groups supplies the surplus witness in the numbered native membership. -/
theorem headSurplusPaid_of_column {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {flip : Fin 4 → Bool} {i : Fin 4}
    (hp : 2 ≤ headPayment (nativePinMembership (p:=p) flip) i) {t : Quotient p.circle}
    (hh : (i,true) ∈ nativeColGroups flip t) (ht : (i,false) ∈ nativeColGroups flip t)
    (hc : 4 ≤ (nativeColGroups flip t).card) :
    HeadSurplusPaid (nativePinMembership (p:=p) flip) i := by
  obtain ⟨j,hj⟩ := (numberedClasses_range (nativeColGroups (p:=p) flip) t).mpr (by omega)
  refine Or.inr ⟨hp,j,?_⟩
  change (i,true) ∈ nativeColGroups flip (numberedClasses _ j) ∧
    (i,false) ∈ nativeColGroups flip (numberedClasses _ j) ∧ 4 ≤ (nativeColGroups flip (numberedClasses _ j)).card
  rw [hj]
  exact ⟨hh,ht,hc⟩

/-- With all four head payments, the four compulsory tail labels bring the
effective volume count down to fourteen at deficit two. -/
theorem tailNeighborExponent_le_of_head_surplus {n z : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {flip C : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (hz : dimensionDeficit ts p=z)
    (hh : ∀ i, HeadSurplusPaid (nativePinMembership (p:=p) flip) i) :
    tailNeighborExponent p flip ≤ 6*z+2 := by
  have htr : TriplePins (nativePinMembership (p:=p) flip) :=
    ⟨fun i => (numberedClasses_range (nativeRowGroups (p:=p) flip) _).mp ⟨i,rfl⟩,
     fun j => (numberedClasses_range (nativeColGroups (p:=p) flip) _).mp ⟨j,rfl⟩⟩
  have hp := head_surplus_inventory (nativePinMembership (p:=p) flip) htr (native_inventory_bounds h W z hz).1 hh
  unfold tailNeighborExponent
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
