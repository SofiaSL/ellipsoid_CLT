import graph.exact_covariance
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph
variable {d m : ℕ}
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

private theorem integral_orthogonal_sq {I : Type} [Fintype I] (F : I → Sample d m → ℝ)
    (h : ∀ i, IsPolyFn (F i))
    (ho : ∀ i j : I, i ≠ j → (∫ v, F i v * F j v ∂gaussianSample d m)=0) :
    (∫ v, (∑ i, F i v)^2 ∂gaussianSample d m) = ∑ i, ∫ v, (F i v)^2 ∂gaussianSample d m := by
  have he := integral_weighted_sum_sq Finset.univ (fun _ : I => (1:ℝ)) F (fun i _ => h i)
  simp only [one_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [sq]
  · intro j _ hn
    exact ho i j hn.symm
  · simp

/-- If each product-space component uses at most D marked rows, summing
row-centered functions costs a factor D in the second moment. Orthogonality
is required between distinct sets of occupied rows. -/
theorem marked_row_second_moment {I J : Type} [Fintype I] [Fintype J]
    (F : I → J → Sample d m → ℝ) (active : J → Finset I) (D : ℕ)
    (hF : ∀ i s, IsPolyFn (F i s))
    (h0 : ∀ i s, i ∉ active s → ∀ v, F i s v=0)
    (hD : ∀ s, (active s).card ≤ D)
    (ho : ∀ i j s t, s ≠ t → (∫ v, F i s v * F j t v ∂gaussianSample d m)=0) :
    (∫ v, (∑ i, ∑ s, F i s v)^2 ∂gaussianSample d m) ≤
      (D:ℝ) * ∑ i, ∫ v, (∑ s, F i s v)^2 ∂gaussianSample d m := by
  let G := fun s v => ∑ i, F i s v
  have gp (s) : IsPolyFn (G s) := IsPolyFn.sum _ fun i _ => hF i s
  have go (s t : J) (hst : s≠t) : (∫ v, G s v * G t v ∂gaussianSample d m) = 0 := by
    simp only [G,Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => (IsPolyFn.sum _ fun j _ => (hF i s).mul (hF j t)).integrable]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ fun j _ => ((hF i s).mul (hF j t)).integrable]
    simp only [ho _ _ _ _ hst,Finset.sum_const_zero]
  have outer (v : Sample d m) : (∑ i, ∑ s, F i s v)=∑ s, G s v := Finset.sum_comm
  simp_rw [outer]
  rw [integral_orthogonal_sq G gp go]
  have localBound (s) : (∫ v, (G s v)^2 ∂gaussianSample d m) ≤
      ∑ i, (D:ℝ)*(∫ v, (F i s v)^2 ∂gaussianSample d m) := by
    have point (v) : (G s v)^2 ≤ (D:ℝ)*∑ i, (F i s v)^2 := by
      have gs : G s v = ∑ i ∈ active s, F i s v := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ h => h0 i s h v
      rw [gs]
      apply (sq_sum_le_card_mul_sum_sq (s:=active s) (f:=fun i => F i s v)).trans
      exact mul_le_mul (by exact_mod_cast hD s)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg D)
    have h := integral_mono ((gp s).pow 2).integrable
      (((IsPolyFn.sum _ fun i _ => (hF i s).pow 2).smul (D:ℝ)).integrable) point
    rwa [integral_const_mul,integral_finsetSum _ (fun i _ => ((hF i s).pow 2).integrable),Finset.mul_sum] at h
  have inner (i : I) := integral_orthogonal_sq (F i) (hF i) (fun s t h => ho i i s t h)
  simp_rw [inner]
  simp only [Finset.mul_sum]
  exact (Finset.sum_le_sum fun s _ => localBound s).trans_eq Finset.sum_comm

/-- A row sum in which atom `k` has a specified occupied set. The second
moment costs the maximal number of occupied rows even if each row has a
different indexing family and if same-set terms have arbitrary signs. -/
theorem marked_atoms_second_moment {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (A : (i : I) → J i → Sample d m → ℝ) (rows : (i : I) → J i → Finset I) (D : ℕ)
    (hp : ∀ i k, IsPolyFn (A i k)) (hin : ∀ i k, i ∈ rows i k)
    (hD : ∀ i k, (rows i k).card ≤ D)
    (ho : ∀ i j k l, rows i k ≠ rows j l →
      (∫ v, A i k v * A j l v ∂gaussianSample d m)=0) :
    (∫ v, (∑ i, ∑ k, A i k v)^2 ∂gaussianSample d m) ≤
      (D:ℝ) * ∑ i, ∫ v, (∑ k, A i k v)^2 ∂gaussianSample d m := by
  classical
  let C := fun (i : I) (s : Finset I) => Finset.univ.filter (fun k : J i => rows i k = s)
  let F := fun (i : I) (s : Finset I) (v : Sample d m) => ∑ k ∈ C i s, A i k v
  let active := fun s : Finset I => if s.card ≤ D then s else ∅
  have pol (i s) : IsPolyFn (F i s) := IsPolyFn.sum _ fun k _ => hp i k
  have empty (i s) (hi : i ∉ active s) (v) : F i s v = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have he := (Finset.mem_filter.mp hk).2
    subst s
    exact (hi (by simp only [active,ite_eq_left (hD i k)]; exact hin i k)).elim
  have bound (s : Finset I) : (active s).card ≤ D := by
    by_cases hs : s.card ≤ D <;> simp [active,hs]
  have orth (i j s t) (hn : s≠t) :
      (∫ v, F i s v * F j t v ∂gaussianSample d m)=0 := by
    simp only [F,Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ => (IsPolyFn.sum _ fun l _ => (hp i k).mul (hp j l)).integrable]
    apply Finset.sum_eq_zero
    intro k hk
    rw [integral_finsetSum _ fun l _ => ((hp i k).mul (hp j l)).integrable]
    apply Finset.sum_eq_zero
    intro l hl
    exact ho i j k l (fun h => hn (((Finset.mem_filter.mp hk).2.symm.trans h).trans (Finset.mem_filter.mp hl).2))
  have ungroup (i : I) (v : Sample d m) : (∑ s, F i s v) = ∑ k, A i k v := by
    simp only [F,C,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  simpa only [ungroup] using marked_row_second_moment F active D pol empty bound orth

end EllipsoidFitting.Roadmap.MixedLeaf
