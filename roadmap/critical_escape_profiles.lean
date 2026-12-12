import roadmap.critical_pinned_word_boundaries
import graph.polynomial.horizontal.profile

/-! # Recovered exterior columns in the native fourth-trace profiles

The source and complete tail each determine their unordered pair of
exterior labels. Applying this in each of the eight groups removes a
factor of the profile volume to the eighth power, up to a factor of 16. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

/-- The pinned group price after recovering its two exterior coordinates. -/
noncomputable def recoveredGroupSquare (d m N a b : ℕ) : ℝ :=
  8^(1+4*a+2*b)*(N:ℝ)^(a+b)*(4*d) / ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

private theorem recovered_group_scale (d m N a b : ℕ) :
    (N:ℝ)^2*recoveredGroupSquare d m N a b=2*pinnedGroupSquare d m N a b := by
  unfold recoveredGroupSquare pinnedGroupSquare
  rw [pow_add (N:ℝ) (a+b) 2]
  ring

/-- The exact fixed-profile four-copy response with its two exterior
coordinates recovered in each of the four source and four tail groups. -/
theorem fixed_profile_recovered_bound {r c d m n N S : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (hs : ∀ t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u)
      (eightKernel f n) ≤ Real.sqrt (∏ u,recoveredGroupSquare d m N (R u) (C u)) := by
  intro R C
  apply (profileMass_le_sqrt _ _ _ _ _ (eightKernel_nonneg f n)).trans (Real.sqrt_le_sqrt _)
  apply Finset.prod_le_prod₀ (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro u _
  have hru := Fintype.card_le_of_embedding (M.rowPin rs u)
  have hcu := Fintype.card_le_of_embedding (M.colPin cs u)
  simp only [Fintype.card_fin] at hru hcu
  have hp : 0 < (m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hru) (by exact_mod_cast Nat.descFactorial_pos.mpr hcu)
  let j := groupLength n u
  have hj : j≤ n+1 := by dsimp only [j,groupLength]; split <;> omega
  have hJ : 2*(j*S)+1≤ N := (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hj)) 1).trans hN
  have hJ' : ((j*S:ℕ):ℝ)≤ N := by exact_mod_cast (show j*S ≤ N by omega)
  have hJ'' : ((2*(j*S)+1:ℕ):ℝ)≤ N := by exact_mod_cast hJ
  have h := pinned_word_kernel_two_boundaries hd hγ hcal (groupLength_pos n u) f hf hs hv (M.rowPin rs u) (M.colPin cs u)
  have hl : (m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ) *
      (∑ F∈Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u)), (eightKernel f n u F)^2)
      ≤ (N:ℝ)^(R u+C u)*(4*d) := by
    rw [pow_add]
    rw [Nat.cast_mul] at hJ'
    apply (le_trans (by simpa only [Nat.cast_mul] using h) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hJ' _)
      (pow_le_pow_left₀ (by positivity) hJ'' _) (by positivity) (by positivity)) (by positivity)
  unfold recoveredGroupSquare
  apply (le_div_iff₀ hp).mpr
  have hv8 : (Fintype.card ProfileGroup:ℝ) = 8 := by norm_num [ProfileGroup]
  rw [hv8,mul_assoc, mul_comm _ ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)),mul_assoc]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ)≤8^(1+4*R u+2*C u)))

theorem recovered_profile_sqrt_scale (d m N : ℕ) (R C : ProfileGroup → ℕ) :
    (N:ℝ)^8*Real.sqrt (∏ u,recoveredGroupSquare d m N (R u) (C u)) =
      16*Real.sqrt (∏ u,pinnedGroupSquare d m N (R u) (C u)) := by
  have hp := Finset.prod_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun u _ => recovered_group_scale d m N (R u) (C u))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card ProfileGroup=8 by decide] at hp
  have he := congrArg Real.sqrt hp
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    show ((N:ℝ)^2)^8=((N:ℝ)^8)^2 by ring,Real.sqrt_sq (by positivity),
    show (2:ℝ)^8=16^2 by norm_num,Real.sqrt_sq (by norm_num)] at he
  exact he

end EllipsoidFitting.Graph.HorizontalPins
