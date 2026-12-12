import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Set
import graph.horizontal.varying_chain_moment_domination

/-!
# Exact horizontal chain labels

This module collects the following parts, each in its own section:

- `anchored_row_subset_alphabet`: Unordered anchored-row addresses retain their factorial
- `copy_major_support_count`: Copy-major finite supports avoid one global copy address per token
- `embedding_kernel_descent`: Exact descent of injective labels through a surjective placement
- `embedding_restriction_sum`: Exact finite extension counts for injective labels
- `exact_horizontal_chain_labels`: Exact original-factor labeling range of an injective chain
-/

/-! ## `anchored_row_subset_alphabet` -/

section

/-! # Unordered anchored-row addresses retain their factorial

The selected row domain is an actual subset containing the prescribed
roots. Its extra rows are encoded by a subset of the original complement;
no enumeration of those rows is part of the alphabet.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
variable {R : Type*} [Fintype R]

abbrev AnchoredRowSubset (B : Finset R) (M : ℕ):=
  {H : Finset R//B⊆H ∧ H.card=B.card+M}

noncomputable def anchoredRowSubsetCode (B : Finset R) (M : ℕ) (H : AnchoredRowSubset B M) :
    {E : Finset R//E∈(Finset.univ\B).powersetCard M}:=by
  refine ⟨H.val\B,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
  · intro r hr
    obtain ⟨_,hn⟩:=Finset.mem_sdiff.mp hr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
  · rw [Finset.card_sdiff_of_subset H.property.1,H.property.2]
    omega

 theorem anchoredRowSubsetCode_injective (B : Finset R) (M : ℕ) :
    Function.Injective (anchoredRowSubsetCode B M):=by
  intro H J he
  have hd : H.val\B=J.val\B:=congrArg Subtype.val he
  apply Subtype.ext
  calc
    H.val=(H.val\B)∪B:=(Finset.sdiff_union_of_subset H.property.1).symm
    _=(J.val\B)∪B:=congrArg (fun E=>E∪B) hd
    _=J.val:=Finset.sdiff_union_of_subset J.property.1

 theorem anchoredRowSubset_card_le (B : Finset R) (M : ℕ) :
    Nat.card (AnchoredRowSubset B M)≤(Fintype.card R-B.card).choose M:=by
  have h:=Nat.card_le_card_of_injective (anchoredRowSubsetCode B M) (anchoredRowSubsetCode_injective B M)
  have hc : Nat.card {E : Finset R//E∈(Finset.univ\B).powersetCard M}=
      (Fintype.card R-B.card).choose M:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ]
  exact h.trans_eq hc

 theorem anchoredRowSubset_card_mul_factorial_le (B : Finset R) (M : ℕ) :
    Nat.card (AnchoredRowSubset B M)*M.factorial≤(Fintype.card R-B.card)^M:=by
  calc
    _≤(Fintype.card R-B.card).choose M*M.factorial:=
      Nat.mul_le_mul_right _ (anchoredRowSubset_card_le B M)
    _=(Fintype.card R-B.card).descFactorial M:=by
      rw [Nat.descFactorial_eq_factorial_mul_choose];ac_rfl
    _≤(Fintype.card R-B.card)^M:=Nat.descFactorial_le_pow _ _

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork

end

/-! ## `copy_major_support_count` -/

section

/-! # Copy-major finite supports avoid one global copy address per token

A fixed-cardinality subset of copy/local positions is encoded by its sorted
copy multiset and a vector of local positions. Its alphabet is bounded by
multichoose K M times B^M, hence by 2^(K+M) times B^M. No global graph
encoding or moment bound is assumed or asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CopyMajorSupport

abbrev FixedCardSupport (K B M : ℕ) :=
  {S : Finset (Fin K × Fin B) // S.card=M}

noncomputable def lexSupport {K B M : ℕ} (S : FixedCardSupport K B M) :
    Finset (Fin K ×ₗ Fin B) := S.val.image toLex

theorem lexSupport_card {K B M : ℕ} (S : FixedCardSupport K B M) :
    (lexSupport S).card=M := by
  rw [lexSupport,Finset.card_image_of_injective _ toLex.injective]
  exact S.property

/-- Canonical increasing full rows, with copy as the primary sort key. -/
noncomputable def supportRow {K B M : ℕ} (S : FixedCardSupport K B M)
    (i : Fin M) : Fin K × Fin B :=
  ofLex (((lexSupport S).orderIsoOfFin (lexSupport_card S) i).val)

theorem supportRow_mem {K B M : ℕ} (S : FixedCardSupport K B M) (i : Fin M) :
    supportRow S i∈S.val := by
  have hmem := ((lexSupport S).orderIsoOfFin (lexSupport_card S) i).property
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hmem
  unfold supportRow
  rw [←he]
  exact hx

theorem exists_supportRow_eq {K B M : ℕ} (S : FixedCardSupport K B M)
    (x : Fin K × Fin B) (hx : x∈S.val) : ∃ i : Fin M,supportRow S i=x := by
  let z : lexSupport S := ⟨toLex x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  refine ⟨((lexSupport S).orderIsoOfFin (lexSupport_card S)).symm z,?_⟩
  unfold supportRow
  rw [OrderIso.apply_symm_apply]
  rfl

theorem supportRow_copy_monotone {K B M : ℕ} (S : FixedCardSupport K B M) :
    Monotone (fun i : Fin M => (supportRow S i).1) := by
  intro i j hij
  have hlex := ((lexSupport S).orderIsoOfFin (lexSupport_card S)).monotone hij
  have hlex' : toLex (supportRow S i)≤ toLex (supportRow S j) := hlex
  rcases Prod.Lex.toLex_le_toLex.mp hlex' with hlt | ⟨heq,_⟩
  · exact hlt.le
  · exact heq.le

noncomputable def supportCopyMultiset {K B M : ℕ} (S : FixedCardSupport K B M) :
    Sym (Fin K) M :=
  ⟨(List.ofFn (fun i : Fin M => (supportRow S i).1) : Multiset (Fin K)),by simp⟩

noncomputable def supportLocalVector {K B M : ℕ} (S : FixedCardSupport K B M) :
    Fin M → Fin B := fun i => (supportRow S i).2

noncomputable def encode {K B M : ℕ} (S : FixedCardSupport K B M) :
    Sym (Fin K) M × (Fin M → Fin B) :=
  (supportCopyMultiset S,supportLocalVector S)

/-- Equal copy multisets determine their nondecreasing copy vectors. -/
theorem support_copy_vector_eq_of_multiset_eq {K B M : ℕ}
    (S T : FixedCardSupport K B M) (h : supportCopyMultiset S=supportCopyMultiset T) :
    (fun i : Fin M => (supportRow S i).1)=(fun i : Fin M => (supportRow T i).1) := by
  have hv := congrArg (fun z : Sym (Fin K) M => z.val) h
  have hp : List.Perm (List.ofFn (fun i : Fin M => (supportRow S i).1))
      (List.ofFn (fun i : Fin M => (supportRow T i).1)) := Quotient.exact hv
  have hl := List.Perm.eq_of_sortedLE (supportRow_copy_monotone S).sortedLE_ofFn
    (supportRow_copy_monotone T).sortedLE_ofFn hp
  exact List.ofFn_injective hl

theorem encode_injective {K B M : ℕ} :
    Function.Injective (encode (K := K) (B := B) (M := M)) := by
  intro S T h
  have hc := support_copy_vector_eq_of_multiset_eq S T (congrArg Prod.fst h)
  have hl : supportLocalVector S=supportLocalVector T := congrArg Prod.snd h
  have hr : supportRow S=supportRow T := by
    funext i
    exact Prod.ext (congrFun hc i) (congrFun hl i)
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := exists_supportRow_eq S x hx
    rw [←hi,congrFun hr i]
    exact supportRow_mem T i
  · intro hx
    obtain ⟨i,hi⟩ := exists_supportRow_eq T x hx
    rw [←hi,←congrFun hr i]
    exact supportRow_mem S i

/-- Sharp copy entropy: only the unordered copy multiset is counted. -/
theorem fixedCardSupport_card_le_multichoose (K B M : ℕ) :
    Nat.card (FixedCardSupport K B M)≤ Nat.multichoose K M*B^M := by
  have h := Nat.card_le_card_of_injective
    (encode (K := K) (B := B) (M := M)) encode_injective
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,
    Sym.card_sym_fin_eq_multichoose,Fintype.card_fun,Fintype.card_fin] using h

theorem multichoose_le_two_pow (K M : ℕ) :
    Nat.multichoose K M≤2^(K+M) := by
  rw [Nat.multichoose_eq]
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _))

/-- No K^M factor: every local row consumes B, and copy entropy is exponential. -/
theorem fixedCardSupport_card_le (K B M : ℕ) :
    Nat.card (FixedCardSupport K B M)≤2^(K+M)*B^M :=
  (fixedCardSupport_card_le_multichoose K B M).trans
    (Nat.mul_le_mul_right (B^M) (multichoose_le_two_pow K M))

/-- Any literal copy/local embedding transports fixed-cardinality supports
into the counted alphabet; no ambient pool enumeration is assumed. -/
noncomputable def addressedSupport {A : Type*} {K B M : ℕ}
    (address : A ↪ Fin K × Fin B) (S : {S : Finset A // S.card=M}) :
    FixedCardSupport K B M :=
  ⟨S.val.map address,by simpa only [Finset.card_map] using S.property⟩

theorem addressedSupport_injective {A : Type*} {K B M : ℕ}
    (address : A ↪ Fin K × Fin B) :
    Function.Injective (addressedSupport (M := M) address) := by
  intro S T h
  apply Subtype.ext
  exact Finset.map_injective address (congrArg Subtype.val h)

theorem addressedSupport_card_le_multichoose {A : Type*} {K B M : ℕ}
    (address : A ↪ Fin K × Fin B) :
    Nat.card {S : Finset A // S.card=M}≤ Nat.multichoose K M*B^M := by
  exact (Nat.card_le_card_of_injective (addressedSupport (M := M) address)
    (addressedSupport_injective address)).trans (fixedCardSupport_card_le_multichoose K B M)

theorem addressedSupport_card_le {A : Type*} {K B M : ℕ}
    (address : A ↪ Fin K × Fin B) :
    Nat.card {S : Finset A // S.card=M}≤2^(K+M)*B^M := by
  exact (Nat.card_le_card_of_injective (addressedSupport (M := M) address)
    (addressedSupport_injective address)).trans (fixedCardSupport_card_le K B M)

end EllipsoidFitting.Graph.CopyMajorSupport

end

/-! ## `embedding_kernel_descent` -/

section

/-!
# Exact descent of injective labels through a surjective placement

A labeling of occurrences descends to an injective labeling of placed
vertices precisely when its equality kernel is the placement kernel.
This keeps both the required glues and the forbidden extra collisions.
-/

namespace EllipsoidFitting.Graph.KernelDescent

noncomputable def descendEmbedding {A B C : Type*} (place : A → B)
    (hplace : Function.Surjective place) (label : A → C)
    (hkernel : ∀ a b, label a=label b ↔ place a=place b) : B ↪ C where
  toFun b := label (Classical.choose (hplace b))
  inj' := by
    intro b c hbc
    have he := (hkernel _ _).mp hbc
    simpa only [Classical.choose_spec (hplace b),Classical.choose_spec (hplace c)] using he

@[simp] theorem descendEmbedding_place {A B C : Type*} (place : A → B)
    (hplace : Function.Surjective place) (label : A → C)
    (hkernel : ∀ a b, label a=label b ↔ place a=place b) (a : A) :
    descendEmbedding place hplace label hkernel (place a)=label a := by
  exact (hkernel _ a).mpr (Classical.choose_spec (hplace (place a)))

/-- A genuine equivalence, rather than only a sufficient compatibility
condition on already restricted labels. -/
noncomputable def embeddingKernelEquiv {A B C : Type*} (place : A → B)
    (hplace : Function.Surjective place) :
    (B ↪ C) ≃ {label : A → C // ∀ a b, label a=label b ↔ place a=place b} where
  toFun e := ⟨e ∘ place,fun _ _ => e.injective.eq_iff⟩
  invFun l := descendEmbedding place hplace l.val l.property
  left_inv e := by
    apply Function.Embedding.ext
    intro b
    obtain ⟨a,rfl⟩ := hplace b
    exact descendEmbedding_place place hplace _ _ a
  right_inv l := by
    apply Subtype.ext
    funext a
    exact descendEmbedding_place place hplace l.val l.property a

end EllipsoidFitting.Graph.KernelDescent

end

/-! ## `embedding_restriction_sum` -/

section

/-!
# Exact finite extension counts for injective labels

A function depending only on a prescribed restriction of an injective label
sums with the exact falling-factorial count of labels on the complement.
This includes empty labeling spaces and requires no dimension inequality.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

noncomputable def embeddingDomainSplit {B V : Type*} (ι : B ↪ V) :
    B ⊕ ↥(Set.range ι)ᶜ ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range ι))

@[simp] theorem embeddingDomainSplit_inl {B V : Type*} (ι : B ↪ V) (b : B) :
    embeddingDomainSplit ι (Sum.inl b) = ι b := rfl

theorem sum_embeddings_sum_restrict {B A C : Type*}
    [Fintype B] [Fintype A] [Fintype C] (F : (B ↪ C) → ℝ) :
    (∑ L : B ⊕ A ↪ C, F (Function.Embedding.inl.trans L)) =
      ((Fintype.card C-Fintype.card B).descFactorial (Fintype.card A) : ℝ) *
        ∑ e : B ↪ C, F e := by
  classical
  let E := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted :
    (B ⊕ A ↪ C) ≃ Σ e : B ↪ C, A ↪ ↥(Set.range e)ᶜ)
  calc
    _ = ∑ z : Σ e : B ↪ C, A ↪ ↥(Set.range e)ᶜ, F z.1 := by
      apply Fintype.sum_equiv E
      intro L
      rfl
    _ = _ := by
      simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_compl_set,
        Fintype.card_range,← Finset.mul_sum]

theorem sum_embeddings_restrict {B V C : Type*}
    [Fintype B] [Fintype V] [Fintype C]
    (ι : B ↪ V) (F : (B ↪ C) → ℝ) :
    (∑ L : V ↪ C, F (ι.trans L)) =
      ((Fintype.card C-Fintype.card B).descFactorial
        (Fintype.card V-Fintype.card B) : ℝ) * ∑ e : B ↪ C, F e := by
  classical
  let E := Equiv.embeddingCongr (embeddingDomainSplit ι) (Equiv.refl C)
  calc
    _ = ∑ L : B ⊕ ↥(Set.range ι)ᶜ ↪ C,
        F (Function.Embedding.inl.trans L) := by
      apply Fintype.sum_equiv E.symm
      intro L
      rfl
    _ = _ := by
      rw [sum_embeddings_sum_restrict]
      simp only [Fintype.card_compl_set,Fintype.card_range]

theorem sum_two_embeddings_restrict {B V C B' V' C' : Type*}
    [Fintype B] [Fintype V] [Fintype C]
    [Fintype B'] [Fintype V'] [Fintype C']
    (ι : B ↪ V) (κ : B' ↪ V') (F : (B ↪ C) → (B' ↪ C') → ℝ) :
    (∑ L : V ↪ C, ∑ R : V' ↪ C', F (ι.trans L) (κ.trans R)) =
      ((Fintype.card C-Fintype.card B).descFactorial
        (Fintype.card V-Fintype.card B) : ℝ) *
      ((Fintype.card C'-Fintype.card B').descFactorial
        (Fintype.card V'-Fintype.card B') : ℝ) * ∑ e, ∑ f, F e f := by
  classical
  rw [sum_embeddings_restrict ι (fun e => ∑ R : V' ↪ C', F e (κ.trans R))]
  simp_rw [sum_embeddings_restrict κ]
  rw [← Finset.mul_sum,mul_assoc]

end EllipsoidFitting.Graph

end

/-! ## `exact_horizontal_chain_labels` -/

section

/-!
# Exact original-factor labeling range of an injective chain

All required consecutive glues and all forbidden extra collisions are encoded
by equality of the original-label kernel and the concrete chain-placement
kernel. This characterizes the range in both directions and yields an exact
finite matrix sum over original-factor atoms, not merely a domination.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalChainLabelsExact

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  OriginalEstimatesProof KernelDescent

def squarePlacement (n : ℕ) (τ : Fin (n+1) → FramedShape)
    (a : SquareOccurrence (fun i => (τ i).toShape)) :
    Fin (chain (List.ofFn τ)).toShape.squares := (actualEmbedding (n+1) τ a.1).square a.2

def circlePlacement (n : ℕ) (τ : Fin (n+1) → FramedShape)
    (a : CircleOccurrence (fun i => (τ i).toShape)) :
    Fin (chain (List.ofFn τ)).toShape.circles := (actualEmbedding (n+1) τ a.1).circle a.2

theorem squarePlacement_surjective (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    Function.Surjective (squarePlacement n τ) := by
  intro b
  obtain ⟨i,a,ha⟩ := actual_square_cover (n+1) τ b
  exact ⟨⟨i,a⟩,ha⟩

theorem circlePlacement_surjective (n : ℕ) (τ : Fin (n+1) → FramedShape) :
    Function.Surjective (circlePlacement n τ) := by
  intro b
  obtain ⟨i,a,ha⟩ := actual_circle_cover (n+1) τ (by omega) b
  exact ⟨⟨i,a⟩,ha⟩

abbrev FactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :=
  ∀ i, GraphLabels (τ i).toShape d m

def HasChainKernel {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) : Prop :=
  (∀ a b : SquareOccurrence (fun i => (τ i).toShape),
    (L a.1).1 a.2=(L b.1).1 b.2 ↔ squarePlacement n τ a=squarePlacement n τ b) ∧
  (∀ a b : CircleOccurrence (fun i => (τ i).toShape),
    (L a.1).2 a.2=(L b.1).2 b.2 ↔ circlePlacement n τ a=circlePlacement n τ b)

theorem restrict_hasChainKernel {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : GraphLabels (chain (List.ofFn τ)).toShape d m) :
    HasChainKernel τ (restrictChainLabels τ L) := by
  constructor
  · intro a b
    exact L.1.injective.eq_iff
  · intro a b
    exact L.2.injective.eq_iff

noncomputable def descendFactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) (hL : HasChainKernel τ L) :
    GraphLabels (chain (List.ofFn τ)).toShape d m :=
  (descendEmbedding (squarePlacement n τ) (squarePlacement_surjective n τ)
    (fun a => (L a.1).1 a.2) hL.1,
   descendEmbedding (circlePlacement n τ) (circlePlacement_surjective n τ)
    (fun a => (L a.1).2 a.2) hL.2)

theorem restrict_descendFactorLabels {d m n : ℕ} (τ : Fin (n+1) → FramedShape)
    (L : FactorLabels (d := d) (m := m) τ) (hL : HasChainKernel τ L) :
    restrictChainLabels τ (descendFactorLabels τ L hL)=L := by
  funext i
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    exact descendEmbedding_place (squarePlacement n τ) (squarePlacement_surjective n τ)
      (fun a => (L a.1).1 a.2) hL.1 ⟨i,a⟩
  · apply Function.Embedding.ext
    intro a
    exact descendEmbedding_place (circlePlacement n τ) (circlePlacement_surjective n τ)
      (fun a => (L a.1).2 a.2) hL.2 ⟨i,a⟩

/-- Every compatible original labeling comes from exactly one actual chain
labeling. Its compatibility condition depends only on literal label equalities. -/
noncomputable def chainFactorLabelingEquiv {d m n : ℕ} (τ : Fin (n+1) → FramedShape) :
    GraphLabels (chain (List.ofFn τ)).toShape d m ≃
      {L : FactorLabels (d := d) (m := m) τ // HasChainKernel τ L} where
  toFun L := ⟨restrictChainLabels τ L,restrict_hasChainKernel τ L⟩
  invFun L := descendFactorLabels τ L.val L.property
  left_inv L := restrictChainLabels_injective τ
    (restrict_descendFactorLabels τ (restrictChainLabels τ L) (restrict_hasChainKernel τ L))
  right_inv L := Subtype.ext (restrict_descendFactorLabels τ L.val L.property)

theorem chain_matrix_eq_original_factor_atoms {d m n : ℕ}
    (τ : Fin (n+1) → FramedShape) (v : Fin m → Fin d → ℝ) :
    (chain (List.ofFn τ)).toShape.matrix v=
      ∑ L : {L : FactorLabels (d := d) (m := m) τ // HasChainKernel τ L},
        (List.ofFn (fun i => graphAtom (τ i).toShape (L.val i) v)).prod := by
  rw [graph_matrix_eq_sum_units]
  apply Fintype.sum_equiv (chainFactorLabelingEquiv τ)
  intro L
  exact graphAtom_chain_eq τ L v

/-- Exact kernel-filtered expansion retaining the original individual factor
labels, their Hermite factors, and all extra-collision exclusions. -/
theorem chain_matrix_eq_kernel_filtered_atoms {d m n : ℕ}
    (τ : Fin (n+1) → FramedShape) (v : Fin m → Fin d → ℝ) :
    (chain (List.ofFn τ)).toShape.matrix v=
      ∑ L : FactorLabels (d := d) (m := m) τ,
        if HasChainKernel τ L then
          (List.ofFn (fun i => graphAtom (τ i).toShape (L i) v)).prod else 0 := by
  rw [chain_matrix_eq_original_factor_atoms]
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (Finset.univ.filter (HasChainKernel τ))
    (p := HasChainKernel τ) (by intro L; simp only [Finset.mem_filter,
      Finset.mem_univ,true_and])
    (fun L => (List.ofFn (fun i => graphAtom (τ i).toShape (L i) v)).prod)

end EllipsoidFitting.Graph.HorizontalChainLabelsExact

end
