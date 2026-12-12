import roadmap.finite_forcing_energy
import graph.vertical.tail_variance

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion Quantitative VerticalTailVariance

private theorem path_cost_reindex (γ : ℝ) (b : ℕ→ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (n : ℕ) :
    let g := pathLevel b D f n
    (∑t∈g.support,(t.cost:ℝ)*(γ^t.cost*(g t)^2)) =
      ∑a : PathChoice f D, ((a.tree n).cost:ℝ)*(γ^(a.tree n).cost*(a.coefficient b n)^2) := by
  intro g
  let U := (Finset.univ : Finset (PathChoice f D)).image (PathChoice.tree n)
  have hs : g.support⊆U := by
    intro t ht
    obtain ⟨a,rfl⟩ := pathLevel_support_exists b D f n t ht
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  calc
    _ = ∑t∈U,(t.cost:ℝ)*(γ^t.cost*(g t)^2) := by
      apply Finset.sum_subset hs
      exact fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht]
    _ = ∑a : PathChoice f D, ((a.tree n).cost:ℝ)*(γ^(a.tree n).cost*(g (a.tree n))^2) :=
      Finset.sum_image (fun a _ c _ he => PathChoice.tree_injective f D n he)
    _ = _ := by simp only [g,pathLevel_apply_choice]

/-- At any stem length the row cost is the stem's own length plus the child cost.
The probability weight of a stem retains its exact geometric decay. -/
theorem path_first_cost_le {γ : ℝ} (hg : 0≤γ) (b : ℕ→ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ)
    (hv : orderedMass γ f≤1) (n : ℕ) :
    let g := pathLevel b D f n
    (∑t∈g.support,(t.cost:ℝ)*(γ^t.cost*(g t)^2)) ≤ γ^(n+1)*
      ∑j : Fin (D+1), (b j.val)^2*((n+1:ℝ)+(j.val:ℝ)^2*FiniteForcing.costMoment γ f) := by
  intro g
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hq (t) : 0≤ q t := by dsimp [q];positivity
  have hq0 : 0≤∑t,q t := Finset.sum_nonneg fun t _ => hq t
  have hq1 : ∑ t,q t≤1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  have hM : (∑t : f.support,q t*(t.val.cost:ℝ)^2) = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  rw [show (∑t∈g.support,(t.cost:ℝ)*(γ^t.cost*(g t)^2)) = _ from path_cost_reindex γ b D f n,
    Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let P := fun w : Fin j.val→ f.support => ∏i,q (w i)
  let c := fun w : Fin j.val→ f.support => ∑i,(w i).val.cost
  have hP (w) : 0≤ P w := Finset.prod_nonneg fun i _ => hq (w i)
  have hA : (∑ w,P w) ≤ 1 := by
    change (∑ w : Fin j.val→ f.support,∏i,q (w i)) ≤ 1
    rw [←Fintype.sum_pow]
    exact pow_le_one₀ hq0 hq1
  have hm := FiniteForcing.word_cost_energy j.val q (fun t => (t.val.cost:ℝ)) hq hq1
  rw [hM] at hm
  have hB : (∑w,P w*(c w:ℝ)) ≤ (j.val:ℝ)^2*FiniteForcing.costMoment γ f := by
    apply le_trans (Finset.sum_le_sum fun w _ => ?_) hm
    rw [←Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (hP w)
    exact_mod_cast (by simpa [sq] using Nat.le_mul_self (c w) : c w ≤ (c w)^2)
  let z := γ^(n+1)*(b j.val)^2
  have hz : 0≤ z := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have he (w : Fin j.val→ f.support) :
      (((PathChoice.tree n ⟨j,w⟩).cost:ℝ)*(γ^(PathChoice.tree n ⟨j,w⟩).cost*(PathChoice.coefficient b n ⟨j,w⟩)^2)) =
        z*((n+1:ℝ)*P w+P w*(c w:ℝ)) := by
    rw [PathChoice.mass_factor]
    have hc : (PathChoice.tree n (⟨j,w⟩ : PathChoice f D)).cost = n+1+c w := by
      simp only [PathChoice.tree,DerivationTree.cost_node,List.map_ofFn,List.sum_ofFn,Function.comp_def,c]
      omega
    rw [hc]
    push_cast
    dsimp only [z,P,q,c]
    ring
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hg _)
  change (b j.val)^2*((n+1:ℝ)*(∑w,P w)+∑w,P w*(c w:ℝ)) ≤ _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact add_le_add (mul_le_of_le_one_right (by positivity) hA) hB

end EllipsoidFitting.Roadmap.VerticalPolynomial
