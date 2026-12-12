import roadmap.critical_profile_placements

/-! # Pin factors remaining after a third cost moment at deficit two

At deficit two each group has at most ten pins, and the groups have at most
thirty pins in total. Paying for three factors in each nonempty group leaves
at most twenty-one factors across all eight groups. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins

/-- At deficit two the cubically weighted word estimate leaves at most
twenty-one factors to be bounded by the largest tree cost. -/
theorem deficit_two_third_moment_power {r c N : ℕ} (M : PinMembership r c) (hv : Valid M N 2)
    (hr : ∀ i, 3 ≤ (M.rows i).card) (hc : ∀ i, 3 ≤ (M.cols i).card) :
    (∑ u, (rowCount M u + colCount M u - 3)) ≤ 21 := by
  let p (u : ProfileGroup) := rowCount M u + colCount M u
  have hrc := valid_triple_pin_count M hv hr hc
  have hpt (u : ProfileGroup) : 10*(p u-3) ≤ 7*p u := by
    have hl : rowCount M u ≤ r := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => u ∈ M.rows i)
    have hr' : colCount M u ≤ c := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin c => u ∈ M.cols i)
    dsimp only [p]
    omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hpt u)
  rw [←Finset.mul_sum,←Finset.mul_sum] at hsum
  have htotal : (∑ u,p u) ≤ 30 := by
    simp only [p,Finset.sum_add_distrib]
    have h := hv.incidences
    omega
  change (∑ u,(p u-3)) ≤ 21
  omega

end EllipsoidFitting.Graph.HorizontalPins
