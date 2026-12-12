import graph.finite.exceptional_count
import graph.finite.forbidden

/-! Joint nonnegative rank/profile bounds for the actual surviving
collision alphabet. Both pair lists and their carriers may vary with
the profile. Uniform list lengths are required on the full ambient box. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision
open BoundedProfile
variable {A : Type*}

theorem rank_le_list_length {r : Setoid A} {es : List (A×A)} (c : Code A r es) :
    rank c ≤ es.length := by
  rw [←selectedPositions_card]
  have hh:=(selectedPositions c).card_le_univ
  simpa only [Fintype.card_fin] using hh

/-- The complete collision alphabet is the disjoint union of its
actual rank fibers, with a derived finite rank coordinate. -/
noncomputable def codeRankFiberEquivWithin (r : Setoid A) (es : List (A×A))
    (P : ℕ) (hP : es.length ≤ P) :
    Code A r es ≃ Σk : Fin (P+1),{c : Code A r es //rank c=k.val} :=
  (Equiv.sigmaFiberEquiv (fun c : Code A r es=>
    (⟨rank c,Nat.lt_succ_of_le ((rank_le_list_length c).trans hP)⟩ : Fin (P+1)))).symm.trans
      (Equiv.sigmaCongrRight (fun k=>Equiv.subtypeEquivRight (fun c=>by
        constructor
        · intro hc;exact congrArg Fin.val hc
        · intro hc;exact Fin.ext hc)))

noncomputable def codeRankFiberEquiv (r : Setoid A) (es : List (A×A)) :
    Code A r es ≃ Σk : Fin (es.length+1),{c : Code A r es //rank c=k.val} :=
  codeRankFiberEquivWithin r es es.length le_rfl

/-- Exact rank regrouping precedes every nonnegative cardinal estimate. -/
theorem sum_code_weight_by_rank (r : Setoid A) (es : List (A×A))
    (P : ℕ) (hP : es.length ≤ P) (f : ℕ→ℝ) :
    (∑c : Code A r es,f (rank c))=
      ∑k : Fin (P+1),(Nat.card {c : Code A r es //rank c=k.val} : ℝ)*f k.val := by
  calc
    _=∑z : (Σk : Fin (P+1),{c : Code A r es //rank c=k.val}),f z.1.val := by
      apply Fintype.sum_equiv (codeRankFiberEquivWithin r es P hP)
      intro c
      rfl
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

private theorem profile_indicator_sum_le {E : Type*} [Fintype E]
    (M R : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (∑h : E→ Fin (M+1),if (∑e,(h e).val) ≤ R then z else 0) ≤
      (Fintype.card E+R : ℝ)^R*z := by
  have he : (∑h : E→ Fin (M+1),if (∑e,(h e).val) ≤ R then z else 0)=
      (Nat.card (BoundedFinProfile E M R) : ℝ)*z := by
    calc
      _=∑h∈(Finset.univ : Finset (E→ Fin (M+1))).filter
          (fun h=>(∑e,(h e).val) ≤ R),z := by rw [Finset.sum_filter]
      _=∑h : BoundedFinProfile E M R,z :=
        Finset.sum_subtype _ (fun _=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ hz
  exact_mod_cast boundedFinProfile_card_le_pow E M R

/-- Varying collision lists are regrouped by BOTH ranks before summing
profiles. The arbitrary nonnegative weight is kept; no numerical kernel
or original collision-injection independence is asserted. -/
theorem sum_varying_code_rank_profiles_le {E : Type*} [Fintype E]
    (M P Q : ℕ) (A B : (E→ Fin (M+1))→ Type*)
    (rA : ∀h,Setoid (A h)) (rB : ∀h,Setoid (B h))
    (esA : ∀h,List (A h×A h)) (esB : ∀h,List (B h×B h))
    (hP : ∀h,(esA h).length ≤ P) (hQ : ∀h,(esB h).length ≤ Q)
    (budget : ℕ→ℕ→ℕ) (w : ℕ→ℕ→ℝ) (hw : ∀i j,0 ≤ w i j) :
    (∑h : E→ Fin (M+1),∑c : Code (A h) (rA h) (esA h),
      ∑d : Code (B h) (rB h) (esB h),
        if (∑e,(h e).val) ≤ budget (rank c) (rank d) then w (rank c) (rank d) else 0) ≤
      ∑i : Fin (P+1),∑j : Fin (Q+1),
        (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
          (Fintype.card E+budget i.val j.val : ℝ)^(budget i.val j.val)*w i.val j.val := by
  have hca (h : E→ Fin (M+1)) (i : Fin (P+1)) :
      (Nat.card {c : Code (A h) (rA h) (esA h) //rank c=i.val} : ℝ) ≤
        (P.choose i.val : ℝ) := by
    exact_mod_cast (rank_code_count (rA h) (esA h) i.val).trans
      (Nat.choose_le_choose i.val (hP h))
  have hcb (h : E→ Fin (M+1)) (j : Fin (Q+1)) :
      (Nat.card {d : Code (B h) (rB h) (esB h) //rank d=j.val} : ℝ) ≤
        (Q.choose j.val : ℝ) := by
    exact_mod_cast (rank_code_count (rB h) (esB h) j.val).trans
      (Nat.choose_le_choose j.val (hQ h))
  have hsplit (h : E→ Fin (M+1)) :
      (∑c : Code (A h) (rA h) (esA h),∑d : Code (B h) (rB h) (esB h),
        if (∑e,(h e).val) ≤ budget (rank c) (rank d) then w (rank c) (rank d) else 0)=
      ∑i : Fin (P+1),∑j : Fin (Q+1),
        (Nat.card {c : Code (A h) (rA h) (esA h) //rank c=i.val} : ℝ)*
          (Nat.card {d : Code (B h) (rB h) (esB h) //rank d=j.val} : ℝ)*
            (if (∑e,(h e).val) ≤ budget i.val j.val then w i.val j.val else 0) := by
    rw [sum_code_weight_by_rank (rA h) (esA h) P (hP h)
      (fun i=>∑d : Code (B h) (rB h) (esB h),
        if (∑e,(h e).val) ≤ budget i (rank d) then w i (rank d) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_code_weight_by_rank (rB h) (esB h) Q (hQ h)
      (fun j=>if (∑e,(h e).val) ≤ budget i.val j then w i.val j else 0),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _=∑h : E→ Fin (M+1),∑i : Fin (P+1),∑j : Fin (Q+1),
        (Nat.card {c : Code (A h) (rA h) (esA h) //rank c=i.val} : ℝ)*
          (Nat.card {d : Code (B h) (rB h) (esB h) //rank d=j.val} : ℝ)*
            (if (∑e,(h e).val) ≤ budget i.val j.val then w i.val j.val else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      exact hsplit h
    _ ≤ ∑h : E→ Fin (M+1),∑i : Fin (P+1),∑j : Fin (Q+1),
        (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
          (if (∑e,(h e).val) ≤ budget i.val j.val then w i.val j.val else 0) := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hg : 0 ≤ (if (∑e,(h e).val) ≤ budget i.val j.val then w i.val j.val else 0) := by
        split_ifs
        · exact hw _ _
        · exact le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hca h i) (hcb h j) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hg
    _=∑i : Fin (P+1),∑j : Fin (Q+1),
        (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
          (∑h : E→ Fin (M+1),if (∑e,(h e).val) ≤ budget i.val j.val then w i.val j.val else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (profile_indicator_sum_le M (budget i.val j.val) (w i.val j.val) (hw _ _))
        (mul_nonneg (Nat.cast_nonneg (P.choose i.val)) (Nat.cast_nonneg (Q.choose j.val)))

/-- The genuine joint hit budget H ≤2*rankR+2*rankC specializes the
preceding uniform profile bound; rank zero costs exactly one profile. -/
theorem sum_varying_code_hit_profiles_le {E : Type*} [Fintype E]
    (M P Q : ℕ) (A B : (E→ Fin (M+1))→ Type*)
    (rA : ∀h,Setoid (A h)) (rB : ∀h,Setoid (B h))
    (esA : ∀h,List (A h×A h)) (esB : ∀h,List (B h×B h))
    (hP : ∀h,(esA h).length ≤ P) (hQ : ∀h,(esB h).length ≤ Q)
    (w : ℕ→ℕ→ℝ) (hw : ∀i j,0 ≤ w i j) :
    (∑h : E→ Fin (M+1),∑c : Code (A h) (rA h) (esA h),
      ∑d : Code (B h) (rB h) (esB h),
        if (∑e,(h e).val) ≤ 2*rank c+2*rank d then w (rank c) (rank d) else 0) ≤
      ∑i : Fin (P+1),∑j : Fin (Q+1),
        (P.choose i.val : ℝ)*(Q.choose j.val : ℝ)*
          (Fintype.card E+2*i.val+2*j.val : ℝ)^(2*i.val+2*j.val)*w i.val j.val := by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc] using
    sum_varying_code_rank_profiles_le M P Q A B rA rB esA esB hP hQ
      (fun i j=>2*i+2*j) w hw

end EllipsoidFitting.Graph.FiniteCollision
