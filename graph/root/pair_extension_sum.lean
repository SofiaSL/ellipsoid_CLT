import graph.two.slot_circle_cycle_recovery
import graph.exact_horizontal_chain_labels

/-! # Exact summation of the two literal new root coordinates

The equivalence retains the entire original source embedding. The two new
coordinates form their actual ordered injection into its complement.
Summing the original higher-Hermite factor therefore gives a signed norm
polynomial without taking absolute values of source coefficients.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PairLinearization

noncomputable def rootTwoDomain (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n+2) :=
  (Equiv.sumComm _ _).trans
    ((finSumFinEquiv : Fin 2 ⊕ Fin n ≃ Fin (2+n)).trans (finCongr (Nat.add_comm 2 n)))

noncomputable def rootTwoExtensionEquiv (n d : ℕ) :
    (Fin (n+2) ↪ Fin d) ≃ Σ c : Fin n ↪ Fin d, Fin 2 ↪ ↥(Set.range c)ᶜ :=
  (Equiv.embeddingCongr (rootTwoDomain n) (Equiv.refl (Fin d))).symm.trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

 theorem rootTwoExtensionEquiv_source {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    (rootTwoExtensionEquiv n d C).1=Fin.Embedding.tail (Fin.Embedding.tail C) := by
  apply Function.Embedding.ext
  intro a
  change C (rootTwoDomain n (Sum.inl a))=C a.succ.succ
  apply congrArg C
  apply Fin.ext
  change 2+a.val=a.val+1+1
  omega

 theorem rootTwoExtensionEquiv_zero {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    ((rootTwoExtensionEquiv n d C).2 0).val=C 0 := rfl

 theorem rootTwoExtensionEquiv_one {n d : ℕ} (C : Fin (n+2) ↪ Fin d) :
    ((rootTwoExtensionEquiv n d C).2 1).val=C 1 := rfl

 theorem sum_root_pair_extensions {n d : ℕ} (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ C : Fin (n+2) ↪ Fin d,
      pairRemainder d (x (C 0)) (x (C 1))*
        W (Fin.Embedding.tail (Fin.Embedding.tail C))) =
    ∑ c : Fin n ↪ Fin d,
      ((∑ a : ↥(Set.range c)ᶜ, x a.val^2)^2-
        (∑ a : ↥(Set.range c)ᶜ, x a.val^4)-
        ((d-n : ℕ) : ℝ)*(((d-n : ℕ) : ℝ)-1)/(d : ℝ)^2)*W c := by
  classical
  calc
    _ = ∑ p : Σ c : Fin n ↪ Fin d, Fin 2 ↪ ↥(Set.range c)ᶜ,
        pairRemainder d (x (p.2 0).val) (x (p.2 1).val)*W p.1 := by
      apply Fintype.sum_equiv (rootTwoExtensionEquiv n d)
      intro C
      rw [rootTwoExtensionEquiv_zero,rootTwoExtensionEquiv_one,rootTwoExtensionEquiv_source]
    _ = ∑ c : Fin n ↪ Fin d, (∑ e : Fin 2 ↪ ↥(Set.range c)ᶜ,
        pairRemainder d (x (e 0).val) (x (e 1).val))*W c := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [sum_twoCoordinateEmbeddings_pairRemainder d (fun a : ↥(Set.range c)ᶜ => x a.val)]
      simp only [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin]

end EllipsoidFitting.Graph.PairLinearization
