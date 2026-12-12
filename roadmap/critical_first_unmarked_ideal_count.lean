import roadmap.critical_first_minimum_matchings
import graph.ideal.word_weight
import graph.coefficient_contraction

/-! # Unmarked ideal overlaps on sixteen trees

For each bit word, peak deletion specifies the paired positions independently
of the isomorphisms in the code. The product of the isomorphism counts of
those disjoint pairs is one term of the full matching budget. Summing over
the initial bits costs at most two choices per tree. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof

private noncomputable abbrev cap (u v : DerivationTree) :=
  Fintype.card (BipartiteShape.Iso (Cactus.encode u).toShape (Cactus.encode v).toShape)

private def hasLayout {k : ℕ} (ts : Fin k → DerivationTree) (v : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (e : A × Fin 2 ≃ Fin k),
    v ≤ ∏ i : A, cap (ts (e (i,0))) (ts (e (i,1)))

private theorem word_layout (k : ℕ) (ts : Fin k → DerivationTree) (bits : Fin k → Bool)
    (h : 0 < Nat.card (IdealWordCode k ts bits)) : hasLayout ts (Nat.card (IdealWordCode k ts bits)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain (_|_|_|n) := k
    · change 0 < Nat.card Empty at h
      simp at h
    · change 0 < Nat.card Empty at h
      simp at h
    · refine ⟨Unit,inferInstance,Equiv.punitProd (Fin 2),?_⟩
      change Nat.card (FinalPeakIso ts) ≤ ∏ _ : Unit, cap (ts 0) (ts 1)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_unique,pow_one]
      exact (finalPeakIso_card ts).le
    · let W := IdealWordCode (n+3) ts bits
      have alive : Nonempty W := Fintype.card_pos_iff.mp (by simpa only [Nat.card_eq_fintype_card] using h)
      let a : SelectedBitPeak bits := alive.some.1
      let S (a : SelectedBitPeak bits) := IdealWordCode (n+1) (fun i => ts (adjacentSkip a.val i))
        (fun i => bits (adjacentSkip a.val i))
      let M (a : SelectedBitPeak bits) := FinalPeakIso (fun i => ts (peakRotation a.val.castSucc i))
      have exact_size : Nat.card W = Nat.card (M a)*Nat.card (S a) := by
        change Nat.card (Σ a : SelectedBitPeak bits, M a × S a) = _
        rw [Nat.card_sigma]
        rw [Finset.sum_eq_single a]
        · exact Nat.card_prod ..
        · intro b _ neq; exact (neq (Subsingleton.elim ..)).elim
        · simp
      have small : 0 < Nat.card (S a) := by
        change 0 < Nat.card W at h
        rw [exact_size] at h
        by_contra! bad
        rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero] at h
        exact h.false
      obtain ⟨A,inst,L,bound⟩ := ih (n+1) (by omega) _ _ small
      let newL : (A ⊕ Unit) × Fin 2 ≃ Fin (n+3) :=
        (Equiv.sumProdDistrib A Unit (Fin 2)).trans
          ((Equiv.sumCongr L (Equiv.punitProd (Fin 2))).trans (adjacentIndexEquiv a.val))
      refine ⟨A ⊕ Unit,inferInstance,newL,?_⟩
      change Nat.card W ≤ _
      rw [exact_size,Fintype.prod_sum_type]
      have rotate : peakRotation a.val.castSucc (finalPeakTarget (n+1)) = a.val.succ := by
        apply (peakRotation_last a.val.castSucc).trans
        apply Fin.ext
        exact Nat.mod_eq_of_lt a.val.succ.isLt
      have peak : Nat.card (M a) = cap (ts a.val.castSucc) (ts a.val.succ) := by
        change Nat.card (FinalPeakIso _) = _
        rw [finalPeakIso_card]
        have source : peakRotation a.val.castSucc (finalPeakSource (n+1))=a.val.castSucc := peakRotation_penultimate _
        change cap (ts (peakRotation a.val.castSucc _)) (ts (peakRotation a.val.castSucc _)) = _
        rw [source,rotate]
      rw [peak,mul_comm]
      apply Nat.mul_le_mul bound
      rw [Fintype.prod_unique]
      exact le_rfl

private def halves {A : Type} (e : Fin 8 ≃ A) : Fin 8 ⊕ Fin 8 ≃ A × Fin 2 where
  toFun := Sum.elim (fun i => (e i,0)) (fun i => (e i,1))
  invFun := fun x => if x.2=0 then Sum.inl (e.symm x.1) else Sum.inr (e.symm x.1)
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro ⟨x,j⟩; fin_cases j <;> simp

private theorem fixed_bits (ts : Fin 16 → DerivationTree) (bits : Fin 16 → Bool) :
    Nat.card (IdealWordCode 16 ts bits) ≤ firstMatchingBudget ts := by
  by_cases pos : 0 < Nat.card (IdealWordCode 16 ts bits)
  · obtain ⟨A,inst,L,bound⟩ := word_layout 16 ts bits pos
    have size := Fintype.card_congr L
    simp only [Fintype.card_prod,Fintype.card_fin] at size
    have eq : Fin 8 ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    let perm : Equiv.Perm (Fin 16) := finSumFinEquiv.symm.trans ((halves eq).trans L)
    have addr (i : Fin 8) : perm (Fin.castAdd 8 i) = L (eq i,0) ∧ perm (Fin.natAdd 8 i) = L (eq i,1) := by
      constructor
      · exact congrArg (fun k => L (halves eq k)) (finSumFinEquiv_symm_apply_castAdd (n:=8) i)
      · exact congrArg (fun k => L (halves eq k)) (finSumFinEquiv_symm_apply_natAdd (m:=8) i)
    have paid : (∏ i : A, cap (ts (L (i,0))) (ts (L (i,1)))) = firstHalfIsoBudget (ts ∘ perm) := by
      rw [←eq.prod_comp (fun i : A => cap (ts (L (i,0))) (ts (L (i,1))))]
      unfold firstHalfIsoBudget
      apply Finset.prod_congr rfl
      intro i _
      change _ = cap (ts (perm (Fin.castAdd 8 i))) (ts (perm (Fin.natAdd 8 i)))
      rw [(addr i).1,(addr i).2]
    calc _ ≤ firstHalfIsoBudget (ts ∘ perm) := bound.trans_eq paid
         _ ≤ ∑ e : Equiv.Perm (Fin 16), firstHalfIsoBudget (ts ∘ e) :=
           Finset.single_le_sum (f:=fun e : Equiv.Perm (Fin 16) => firstHalfIsoBudget (ts ∘ e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ perm)
  · omega

/-- Every zero-deficit Wick quotient on the word is covered by the ordinary
full-tree matching budget, uniformly in its tree costs. -/
theorem first_ideal_wick_quotients_card (ts : Fin 16 → DerivationTree) :
    Nat.card (IdealOverlap ts 1) ≤ 2^16*firstMatchingBudget ts := by
  apply (idealOverlap_card_le_wordCodes ts 1).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun bits _ => fixed_bits ts bits)

end EllipsoidFitting.Roadmap.ProfileEscape
