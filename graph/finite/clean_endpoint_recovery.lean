import graph.mp.weighted_binomial_bound
import Mathlib.Data.Nat.Choose.Bounds
import graph.finite.collision.untouched_append_mass_factor
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.schur.clean.reverse_stops

/-!
# Clean endpoint recovery

This module collects the following parts, each in its own section:

- `hit_rank_geometric_mass`: Scalar summation of the exact joint hit/rank majorant. Only the actual bounded rank ranges enter its polynomial pool. Dimension payment is an explicit pair of numerical ratios, with no source cutoff l
- `clean_fresh_unit_mass`: Exact fresh numerical mass for any finite family of clean units. It will be used only after an actual global row/circle quotient chart and complete ordered-Code inverse. No global source kernel split 
- `clean_endpoint_recovery`: An actual retained neighbor determines its insertion gap.
-/

/-! ## `hit_rank_geometric_mass` -/

section

/-! Scalar summation of the exact joint hit/rank majorant. Only the
actual bounded rank ranges enter its polynomial pool. Dimension payment
is an explicit pair of numerical ratios, with no source cutoff loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
open MPForcedRecurrence

noncomputable def hitRankBinomialMajorant (n P Q : ℕ) (u v : ℝ) : ℝ :=
  ∑i : Fin (P+1),∑j : Fin (Q+1),
    (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
      (n+2*i.val+2*j.val : ℝ)^(2*i.val+2*j.val)*u^i.val*v^j.val

private theorem finite_rank_geometric_le_two {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1/2)
    (P : ℕ) : (∑i : Fin (P+1),r^i.val) ≤ 2 := by
  have hh:=finite_geometric_mass_le hr (by linarith : r < 1) (Finset.range (P+1))
  have hi:=inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) (by linarith : 1/2 ≤ 1-r)
  norm_num at hi
  rw [Fin.sum_univ_eq_sum_range]
  exact hh.trans hi

/-- The literal hit-allocation polynomial costs only a power of the
true finite rank pool. Its two rank directions then sum geometrically. -/
theorem hitRankBinomialMajorant_le_four (n P Q : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hR : (P : ℝ)*(n+2*P+2*Q : ℝ)^2*u ≤ 1/2)
    (hC : (Q : ℝ)*(n+2*P+2*Q : ℝ)^2*v ≤ 1/2) :
    hitRankBinomialMajorant n P Q u v ≤ 4 := by
  let J : ℝ:=n+2*P+2*Q
  let a : ℝ:=(P : ℝ)*J^2*u
  let b : ℝ:=(Q : ℝ)*J^2*v
  have hJ : 0 ≤ J:=by dsimp only [J];positivity
  have ha : 0 ≤ a:=by dsimp only [a];positivity
  have hb : 0 ≤ b:=by dsimp only [b];positivity
  have hpoint (i : Fin (P+1)) (j : Fin (Q+1)) :
      (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
        (n+2*i.val+2*j.val : ℝ)^(2*i.val+2*j.val)*u^i.val*v^j.val ≤ a^i.val*b^j.val := by
    have hpi : (P.choose i.val : ℝ) ≤ (P : ℝ)^i.val := by
      exact_mod_cast Nat.choose_le_pow P i.val
    have hqj : (Q.choose j.val : ℝ) ≤ (Q : ℝ)^j.val := by
      exact_mod_cast Nat.choose_le_pow Q j.val
    have hbase : (n+2*i.val+2*j.val : ℝ) ≤ J := by
      have hi : i.val ≤ P:=Nat.le_of_lt_succ i.isLt
      have hj : j.val ≤ Q:=Nat.le_of_lt_succ j.isLt
      have hh : n+2*i.val+2*j.val ≤ n+2*P+2*Q:=by omega
      dsimp only [J]
      exact_mod_cast hh
    calc
      _ ≤ (P : ℝ)^i.val*(Q : ℝ)^j.val*J^(2*i.val+2*j.val)*u^i.val*v^j.val := by
        gcongr
      _=_:=by
        dsimp only [a,b]
        simp only [mul_pow,pow_add,pow_mul]
        ring
  have hsumA : (∑i : Fin (P+1),a^i.val) ≤ 2:=
    finite_rank_geometric_le_two ha hR P
  have hsumB : (∑j : Fin (Q+1),b^j.val) ≤ 2:=
    finite_rank_geometric_le_two hb hC Q
  calc
    _ ≤ ∑i : Fin (P+1),∑j : Fin (Q+1),a^i.val*b^j.val := by
      unfold hitRankBinomialMajorant
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun j _=>hpoint i j)
    _=(∑i : Fin (P+1),a^i.val)*(∑j : Fin (Q+1),b^j.val):=by
      rw [Finset.sum_mul_sum]
    _ ≤ 2*2:=mul_le_mul hsumA hsumB
      (Finset.sum_nonneg (fun j _=>pow_nonneg hb _)) (by norm_num)
    _=4:=by norm_num

end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `clean_fresh_unit_mass` -/

section

/-! Exact fresh numerical mass for any finite family of clean units.
It will be used only after an actual global row/circle quotient chart and
complete ordered-Code inverse. No global source kernel split is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
variable {U : Type} [Fintype U]

def FreshUnitProper {d : ℕ} (g : U × Fin 2 → Fin d) : Prop :=
  ∀ u : U, Function.Injective (fun v : Fin 2 => g (u,v))

noncomputable def freshUnitEmbeddingEquiv (d : ℕ) :
    {g : U × Fin 2 → Fin d // FreshUnitProper g} ≃ (U → (Fin 2 ↪ Fin d)) where
  toFun g := fun u => ⟨fun v => g.val (u,v),g.property u⟩
  invFun h := ⟨fun z => h z.1 z.2,fun u => (h u).injective⟩
  left_inv g := by
    apply Subtype.ext
    funext z
    rfl
  right_inv h := by
    funext u
    apply Function.Embedding.ext
    intro v
    rfl

 theorem freshUnitProper_card (d : ℕ) :
    Nat.card {g : U × Fin 2 → Fin d // FreshUnitProper g} =
      (d.descFactorial 2) ^ Fintype.card U := by
  rw [Nat.card_congr (freshUnitEmbeddingEquiv (U:=U) d),Nat.card_fun]
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]

 theorem freshUnitProper_constant_sum (d : ℕ) [DecidableEq (U × Fin 2)] (z : ℝ) :
    (∑ g : U × Fin 2 → Fin d,if FreshUnitProper g then z else 0) =
      (d.descFactorial 2 : ℝ) ^ Fintype.card U * z := by
  calc
    _ = ∑ g : {g : U × Fin 2 → Fin d // FreshUnitProper g},z := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter FreshUnitProper)
        (fun _ => by simp) (fun _ => z)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hc : Fintype.card {g : U × Fin 2 → Fin d // FreshUnitProper g} =
          (d.descFactorial 2) ^ Fintype.card U := by
        simpa only [Nat.card_eq_fintype_card] using freshUnitProper_card (U:=U) d
      rw [hc,Nat.cast_pow]

 theorem freshUnitRow_constant_sum (m : ℕ) [DecidableEq U] (z : ℝ) :
    (∑ _f : U → Fin m,z) = (m : ℝ)^Fintype.card U*z := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
end EllipsoidFitting.Graph.FiniteCollision

end

/-! ## `clean_endpoint_recovery` -/

section

/-! An actual retained neighbor determines its insertion gap. -/
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
 theorem endpointIndex_eq_of_inserted_neighbor {n : ℕ} (p : Fin (n+1)) (e : Fin n) (t : Fin 2)
    (h : if t=0 then p.val+1=(p.succAbove e).val else p.val=(p.succAbove e).val+1) :
    p=endpointIndex e t:=by
  apply Fin.ext
  by_cases ht : t=0
  · rw [ite_eq_left ht] at h
    simp only [endpointIndex,ite_eq_left ht,Fin.val_castSucc]
    by_cases he : e.castSucc< p
    · rw [Fin.succAbove_of_castSucc_lt p e he] at h
      have he' : e.val< p.val:=he
      change p.val+1=e.val at h
      omega
    · rw [Fin.succAbove_of_le_castSucc p e (le_of_not_gt he)] at h
      change p.val+1=e.val+1 at h
      omega
  · rw [ite_eq_right ht] at h
    simp only [endpointIndex,ite_eq_right ht,Fin.val_succ]
    by_cases he : e.castSucc< p
    · rw [Fin.succAbove_of_castSucc_lt p e he] at h
      change p.val=e.val+1 at h
      exact h
    · rw [Fin.succAbove_of_le_castSucc p e (le_of_not_gt he)] at h
      have he' : p.val≤ e.val:=le_of_not_gt he
      change p.val=(e.val+1)+1 at h
      omega
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
