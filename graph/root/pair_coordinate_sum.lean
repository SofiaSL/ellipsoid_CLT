import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
import graph.product_gaussian_polynomial_ibp

/-!
# Pair coordinate sum

This module collects the following parts, each in its own section:

- `fixed_finite_label_multiplicity`: Exact multiplicity of all labels fixing the surviving root
- `fixed_finite_labels`: All root-fixed labels and their genuine transport
- `pair_coordinate_sum`: Sum the actual higher-Hermite root pair before taking absolute values
-/

/-! ## `fixed_finite_label_multiplicity` -/

section

/-! # Exact multiplicity of all labels fixing the surviving root

All labelings are retained, rather than choosing a stream-dependent
subset. Their exact constant factorial multiplicity can be divided out
before whole signed fibers are resummed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def singletonRootEquiv {A B : Type*} (a : A) (b : B) :
    ({a} : Set A) ≃ ({b} : Set B) where
  toFun _:=⟨b,by simp⟩
  invFun _:=⟨a,by simp⟩
  left_inv x:=Subtype.ext (Set.mem_singleton_iff.mp x.property).symm
  right_inv x:=Subtype.ext (Set.mem_singleton_iff.mp x.property).symm

 noncomputable def rootFixedLabelComplementEquiv {T : Type*} (n : ℕ) (z : T) :
    {e : Fin (n+1) ≃ T // e 0=z} ≃
      (({(0 : Fin (n+1))}ᶜ : Set (Fin (n+1))) ≃ ({z}ᶜ : Set T)) :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun e=>by
    constructor
    · intro h x
      change e x.val=z
      rw [Set.mem_singleton_iff.mp x.property,h]
    · intro h
      exact h ⟨0,by simp⟩)).trans
        (Equiv.Set.compl (singletonRootEquiv (0 : Fin (n+1)) z))

 theorem rootFixedLabel_card {T : Type*} [Fintype T] (n : ℕ) (z : T)
    (hc : Nat.card T=n+1) : Nat.card {e : Fin (n+1) ≃ T // e 0=z}=n.factorial := by
  let U:=({(0 : Fin (n+1))}ᶜ : Set (Fin (n+1)))
  let V:=({z}ᶜ : Set T)
  have hU : Fintype.card U=n:=by
    change Fintype.card {i : Fin (n+1) // ¬i=0}=n
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
    omega
  have hV : Fintype.card V=n:=by
    have hc' : Fintype.card T=n+1:=by simpa only [Nat.card_eq_fintype_card] using hc
    change Fintype.card {t : T // ¬t=z}=n
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,hc']
    omega
  rw [Nat.card_congr (rootFixedLabelComplementEquiv n z),Nat.card_eq_fintype_card]
  change Fintype.card (U ≃ V)=n.factorial
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (hU.trans hV.symm)),hU]

 theorem rootFixedLabel_weighted_average {T : Type*} [Fintype T] (n : ℕ) (z : T)
    (hc : Nat.card T=n+1) (w : ℝ) :
    (∑_e : {e : Fin (n+1) ≃ T // e 0=z},w/(n.factorial : ℝ))=w := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    rootFixedLabel_card n z hc]
  have hn : (n.factorial : ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fixed_finite_labels` -/

section

/-! # All root-fixed labels and their genuine transport

The label count is the actual finite cardinality. The distinguished zero
label is computed from the supplied surviving root. Actual equivalences
transport ALL such labels, with their exact factorial multiplicity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def rootFixedFiniteLabelZero {T : Type*} [Finite T] (z : T) : Fin (Nat.card T):=
  ⟨0,Nat.card_pos_iff.mpr ⟨⟨z⟩,inferInstance⟩⟩

 abbrev RootFixedFiniteLabels (T : Type*) [Finite T] (z : T) :=
  {e : Fin (Nat.card T) ≃ T // e (rootFixedFiniteLabelZero z)=z}

 noncomputable instance rootFixedFiniteLabelsFintype {T : Type*} [Finite T] (z : T) :
    Fintype (RootFixedFiniteLabels T z):=Fintype.ofFinite _

 theorem rootFixedFiniteLabelCard_pred_succ {T : Type*} [Finite T] (z : T) :
    Nat.card T-1+1=Nat.card T := by
  have h : 0 < Nat.card T:=Nat.card_pos_iff.mpr ⟨⟨z⟩,inferInstance⟩
  omega

 noncomputable def rootFixedFiniteLabelsSuccEquiv {T : Type*} [Finite T] (z : T) :
    {e : Fin (Nat.card T-1+1) ≃ T // e 0=z} ≃ RootFixedFiniteLabels T z:=
  Equiv.subtypeEquiv
    (Equiv.equivCongr (finCongr (rootFixedFiniteLabelCard_pred_succ z)) (Equiv.refl T))
    (fun e=>by
      change e 0=z ↔ e ((finCongr (rootFixedFiniteLabelCard_pred_succ z)).symm
        (rootFixedFiniteLabelZero z))=z
      have hz : (finCongr (rootFixedFiniteLabelCard_pred_succ z)).symm
          (rootFixedFiniteLabelZero z)=(0 : Fin (Nat.card T-1+1)):=Fin.ext rfl
      rw [hz])

 theorem rootFixedFiniteLabels_card {T : Type*} [Finite T] (z : T) :
    Nat.card (RootFixedFiniteLabels T z)=(Nat.card T-1).factorial := by
  let : Fintype T:=Fintype.ofFinite T
  rw [Nat.card_congr (rootFixedFiniteLabelsSuccEquiv z).symm]
  exact rootFixedLabel_card (Nat.card T-1) z (rootFixedFiniteLabelCard_pred_succ z).symm

 theorem rootFixedFiniteLabels_weighted_average {T : Type*} [Finite T] (z : T) (w : ℝ) :
    (∑_e : RootFixedFiniteLabels T z,w/((Nat.card T-1).factorial : ℝ))=w := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    rootFixedFiniteLabels_card z]
  have hn : (((Nat.card T-1).factorial : ℕ) : ℝ)≠0:=by
    exact_mod_cast Nat.factorial_ne_zero (Nat.card T-1)
  field_simp

 noncomputable def rootFixedFiniteLabelsTransport {T U : Type*} [Finite T] [Finite U]
    (E : T ≃ U) (z : T) : RootFixedFiniteLabels T z ≃ RootFixedFiniteLabels U (E z):=
  Equiv.subtypeEquiv (Equiv.equivCongr (finCongr (Nat.card_congr E)) E) (fun e=>by
    change e (rootFixedFiniteLabelZero z)=z ↔
      E (e ((finCongr (Nat.card_congr E)).symm (rootFixedFiniteLabelZero (E z))))=E z
    have hz : (finCongr (Nat.card_congr E)).symm (rootFixedFiniteLabelZero (E z))=
        rootFixedFiniteLabelZero z:=Fin.ext rfl
    rw [hz]
    exact E.injective.eq_iff.symm)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pair_coordinate_sum` -/

section

/-! # Sum the actual higher-Hermite root pair before taking absolute values

The ordered distinct-coordinate sum is exactly a squared sample norm,
its fourth-power correction, and its original finite Gaussian constant.
The source-column exclusion is retained as an exact signed polynomial.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PairLinearization
variable {α : Type*}

 theorem pairRemainder_eq_square_sub (d : ℕ) (x y : ℝ) :
    pairRemainder d x y=x^2*y^2-1/(d : ℝ)^2 := by
  have h := pair_square d x y
  linarith

 theorem sum_distinct_pairRemainder (d : ℕ) (s : Finset α) (x : α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s.erase a, pairRemainder d (x a) (x b)) =
      (∑ a ∈ s, x a^2)^2 - (∑ a ∈ s, x a^4) -
        (s.card : ℝ)*((s.card : ℝ)-1)/(d : ℝ)^2 := by
  classical
  have hpoint (a : α) (ha : a ∈ s) :
      (∑ b ∈ s.erase a, pairRemainder d (x a) (x b)) =
        x a^2 * ((∑ b ∈ s, x b^2)-x a^2) - ((s.card : ℝ)-1)/(d : ℝ)^2 := by
    have hs := Finset.sum_erase_add s (fun b => x b^2) ha
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_erase_add_one ha)
    push_cast at hc
    simp only [pairRemainder_eq_square_sub,Finset.sum_sub_distrib,
      ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rw [show (∑ b ∈ s.erase a, x b^2)=(∑ b ∈ s, x b^2)-x a^2 by linarith]
    rw [show ((s.erase a).card : ℝ)=(s.card : ℝ)-1 by linarith]
    ring
  calc
    _ = ∑ a ∈ s, (x a^2 * ((∑ b ∈ s, x b^2)-x a^2) -
        ((s.card : ℝ)-1)/(d : ℝ)^2) := Finset.sum_congr rfl hpoint
    _ = _ := by
      simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
        ←Finset.sum_mul,←pow_add]
      ring

 theorem sum_excluded_pairRemainder [Fintype α] (d : ℕ) (T : Finset α) (x : α → ℝ) :
    (∑ a ∈ Tᶜ, ∑ b ∈ (Tᶜ).erase a, pairRemainder d (x a) (x b)) =
      (∑ a : α, x a^2)^2 - (∑ a : α, x a^4) -
        (Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1)/(d : ℝ)^2 -
      2*(∑ a : α, x a^2)*(∑ a ∈ T, x a^2) + (∑ a ∈ T, x a^2)^2 +
        (∑ a ∈ T, x a^4) +
        (2*(Fintype.card α : ℝ)*(T.card : ℝ)-(T.card : ℝ)^2-(T.card : ℝ))/(d : ℝ)^2 := by
  classical
  have h2 : (∑ a ∈ Tᶜ, x a^2)+(∑ a ∈ T, x a^2)=∑ a : α, x a^2 := by
    exact Finset.sum_compl_add_sum _ _
  have h4 : (∑ a ∈ Tᶜ, x a^4)+(∑ a ∈ T, x a^4)=∑ a : α, x a^4 := by
    exact Finset.sum_compl_add_sum _ _
  have hc := congrArg (fun n : ℕ => (n : ℝ)) T.card_compl_add_card
  push_cast at hc
  rw [sum_distinct_pairRemainder,
    show (∑ a ∈ Tᶜ, x a^2)=(∑ a : α, x a^2)-(∑ a ∈ T, x a^2) by linarith,
    show (∑ a ∈ Tᶜ, x a^4)=(∑ a : α, x a^4)-(∑ a ∈ T, x a^4) by linarith,
    show ((Tᶜ).card : ℝ)=(Fintype.card α : ℝ)-(T.card : ℝ) by linarith]
  ring

end EllipsoidFitting.Graph.PairLinearization

end
