import graph.rooted.open_stem_payload_mass
import graph.horizontal.stem_proper_expansion
import graph.horizontal.scaling
import graph.variance.seminorm
import graph.very_long_seed_tail

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload
open BipartiteShape

noncomputable def glueWrapIso {τ σ : FramedShape} :
    Iso τ.toShape σ.toShape ⊕ Iso τ.toShape.transpose σ.toShape →
      Iso τ.wrap.toShape σ.wrap.toShape :=
  Sum.elim FramedShape.wrapCongrIso FramedShape.wrapReverseIso

theorem glueWrapIso_injective (τ σ : FramedShape) :
    Function.Injective (@glueWrapIso τ σ) := by
  intro e f hef
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      congr 1
      apply Iso.ext
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.square (τ.wrapEmbedding.square a)) hef
        exact Fin.succ_injective _ h
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.circle (τ.wrapEmbedding.circle a)) hef
        exact Fin.succ_injective _ (Fin.succ_injective _ h)
    | inr f =>
      have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
        g.circle (τ.wrapEmbedding.circle τ.toShape.left)) hef
      change (FramedShape.wrapCongrIso e).circle (τ.wrapEmbedding.circle τ.toShape.left)=
        (FramedShape.wrapReverseIso f).circle (τ.wrapEmbedding.circle τ.toShape.left) at h
      rw [FramedShape.wrapCongrIso_circle_old,FramedShape.wrapReverseIso_circle_old,e.left] at h
      have hf : f.circle τ.toShape.left=σ.toShape.right:=f.right
      rw [hf] at h
      have hv:=congrArg Fin.val h
      change 0+1+1=1+1+1 at hv
      omega
  | inr e =>
    cases f with
    | inl f =>
      have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
        g.circle (τ.wrapEmbedding.circle τ.toShape.left)) hef
      change (FramedShape.wrapReverseIso e).circle (τ.wrapEmbedding.circle τ.toShape.left)=
        (FramedShape.wrapCongrIso f).circle (τ.wrapEmbedding.circle τ.toShape.left) at h
      rw [FramedShape.wrapReverseIso_circle_old,FramedShape.wrapCongrIso_circle_old,f.left] at h
      have he : e.circle τ.toShape.left=σ.toShape.right:=e.right
      rw [he] at h
      have hv:=congrArg Fin.val h
      change 1+1+1=0+1+1 at hv
      omega
    | inr f =>
      congr 1
      apply Iso.ext
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.square (τ.wrapEmbedding.square a)) hef
        exact Fin.succ_injective _ h
      · apply Equiv.ext
        intro a
        have h:=congrArg (fun g : Iso τ.wrap.toShape σ.wrap.toShape =>
          g.circle (τ.wrapEmbedding.circle a)) hef
        exact Fin.succ_injective _ (Fin.succ_injective _ h)

theorem wrapIso_card_eq (τ σ : FramedShape) :
    Fintype.card (Iso τ.wrap.toShape σ.wrap.toShape)=
      Fintype.card (Iso τ.toShape σ.toShape)+Fintype.card (Iso τ.toShape.transpose σ.toShape) := by
  apply Nat.le_antisymm (wrapIso_card_le τ σ)
  simpa only [Fintype.card_sum] using
    Fintype.card_le_of_injective (@glueWrapIso τ σ) (glueWrapIso_injective τ σ)

noncomputable def reverseSourceIsoEquiv (τ σ : FramedShape) (hτ : τ.BoundarySymmetric) :
    Iso τ.toShape.transpose σ.toShape≃Iso τ.toShape σ.toShape where
  toFun e:=(τ.transposeIso hτ).trans e
  invFun e:=(τ.transposeIso hτ).symm.trans e
  left_inv e:=by
    apply Iso.ext
    · apply Equiv.ext
      intro a
      change e.square ((τ.transposeIso hτ).square ((τ.transposeIso hτ).square.symm a))=e.square a
      rw [Equiv.apply_symm_apply]
    · apply Equiv.ext
      intro a
      change e.circle ((τ.transposeIso hτ).circle ((τ.transposeIso hτ).circle.symm a))=e.circle a
      rw [Equiv.apply_symm_apply]
  right_inv e:=by
    apply Iso.ext
    · apply Equiv.ext
      intro a
      change e.square ((τ.transposeIso hτ).square.symm ((τ.transposeIso hτ).square a))=e.square a
      rw [Equiv.symm_apply_apply]
    · apply Equiv.ext
      intro a
      change e.circle ((τ.transposeIso hτ).circle.symm ((τ.transposeIso hτ).circle a))=e.circle a
      rw [Equiv.symm_apply_apply]

theorem wrapIso_card_eq_twice (τ σ : FramedShape) (hτ : τ.BoundarySymmetric) :
    Fintype.card (Iso τ.wrap.toShape σ.wrap.toShape)=
      2*Fintype.card (Iso τ.toShape σ.toShape) := by
  rw [wrapIso_card_eq,Fintype.card_congr (reverseSourceIsoEquiv τ σ hτ)]
  omega

theorem stemIso_card_eq (n : ℕ) (τ σ : FramedShape) (hτ : τ.BoundarySymmetric) :
    Fintype.card (Iso (FramedShape.stem n τ).toShape (FramedShape.stem n σ).toShape)=
      2^n*Fintype.card (Iso τ.toShape σ.toShape) := by
  induction n with
  | zero => simp only [FramedShape.stem,pow_zero,one_mul];rfl
  | succ n ih =>
    change Fintype.card (Iso (FramedShape.stem n τ).wrap.toShape
      (FramedShape.stem n σ).wrap.toShape)=_
    rw [wrapIso_card_eq_twice _ _ (FramedShape.stem_boundarySymmetric n hτ),ih,pow_succ]
    ring

end EllipsoidFitting.Graph.RootedStemPayload

namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion RootedStemPayload

private theorem horizontalStemTree_encode_base (n : ℕ) (τ : FramedShape) :
    Cactus.encode (horizontalStemTree n τ)=
      FramedShape.stem n (Cactus.encode (horizontalStemTree 0 τ)) := by
  unfold horizontalStemTree
  split <;> simp only [Cactus.encode,FramedShape.stem]

private theorem horizontalStemTree_leafCount (n : ℕ) (τ : FramedShape) :
    (horizontalStemTree n τ).leafCount=(horizontalStemTree 0 τ).leafCount := by
  unfold horizontalStemTree
  split <;> simp only [DerivationTree.leafCount]

private theorem horizontalStemTree_cost (n : ℕ) (τ : FramedShape) :
    (horizontalStemTree n τ).cost=(horizontalStemTree 0 τ).cost+n := by
  unfold horizontalStemTree
  split <;> simp only [DerivationTree.cost_node] <;> omega

theorem horizontalStemTree_leadingCovariance (γ : ℝ) (n : ℕ) (τ σ : FramedShape) :
    Cactus.leadingCovariance γ (horizontalStemTree n τ) (horizontalStemTree n σ)=
      γ^n*Cactus.leadingCovariance γ (horizontalStemTree 0 τ) (horizontalStemTree 0 σ) := by
  unfold Cactus.leadingCovariance
  rw [horizontalStemTree_encode_base n τ,horizontalStemTree_encode_base n σ,
    stemIso_card_eq n _ _ (Cactus.encode_boundarySymmetric _),
    horizontalStemTree_leafCount,horizontalStemTree_cost,pow_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : (2 : ℝ)^n*(γ/2)^n=γ^n := by rw [←mul_pow];congr 1;ring
  calc
    _=((2 : ℝ)^n*(γ/2)^n)*
      ((Fintype.card (BipartiteShape.Iso (Cactus.encode (horizontalStemTree 0 τ)).toShape
        (Cactus.encode (horizontalStemTree 0 σ)).toShape) : ℝ)*
          (2 : ℝ)^(horizontalStemTree 0 τ).leafCount*(γ/2)^(horizontalStemTree 0 τ).cost) := by ring
    _=_ := by rw [hpow]

private theorem leadingVariance_mapDomain {α : Type*} (r : α → DerivationTree)
    (f : α →₀ ℝ) (γ : ℝ) :
    leadingVariance γ (Finsupp.mapDomain r f)=
      ∑a∈f.support,∑b∈f.support,f a*f b*Cactus.leadingCovariance γ (r a) (r b) := by
  change (Finsupp.mapDomain r f).sum (fun t c =>
    (Finsupp.mapDomain r f).sum (fun u b=>c*b*Cactus.leadingCovariance γ t u))=_
  have hinner (t : DerivationTree) (c : ℝ) :
      (Finsupp.mapDomain r f).sum (fun u b=>c*b*Cactus.leadingCovariance γ t u)=
        f.sum (fun u b=>c*b*Cactus.leadingCovariance γ t (r u)) := by
    exact Finsupp.sum_mapDomain_index (by intros;ring) (by intros;ring)
  simp_rw [hinner]
  have houter : (Finsupp.mapDomain r f).sum (fun t c=>
      f.sum (fun u b=>c*b*Cactus.leadingCovariance γ t (r u)))=
        f.sum (fun t c=>f.sum (fun u b=>c*b*Cactus.leadingCovariance γ (r t) (r u))) := by
    apply Finsupp.sum_mapDomain_index
    · intro t
      simp only [zero_mul,Finsupp.sum,Finset.sum_const_zero]
    · intro t a b
      simp only [add_mul,Finsupp.sum_add]
  exact houter

/-- Every signed source coefficient is retained: adding n literal root
squares multiplies its collected leading variance by gamma^n. -/
theorem horizontalStemExpansion_leadingVariance (γ : ℝ) (H : FramedCombination) (n : ℕ) :
    leadingVariance γ (horizontalStemExpansion H n)=
      γ^n*leadingVariance γ (horizontalStemExpansion H 0) := by
  rw [horizontalStemExpansion,horizontalStemExpansion,leadingVariance_mapDomain,
    leadingVariance_mapDomain]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  rw [horizontalStemTree_leadingCovariance]
  ring

end EllipsoidFitting.Graph.HorizontalStemExpansion

namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion RootedStemPayload IsomorphismReduction

/-- Add only literal squares to the root backbone, preserving every child. -/
def addRootStem (n : ℕ) : DerivationTree → DerivationTree
  | .node l ts => .node (n+l) ts

private theorem stem_add (n l : ℕ) (τ : FramedShape) :
    FramedShape.stem (n+l) τ=FramedShape.stem n (FramedShape.stem l τ) := by
  induction n with
  | zero => simp only [Nat.zero_add,FramedShape.stem]
  | succ n ih => simp only [Nat.succ_add,FramedShape.stem,ih]

theorem encode_addRootStem (n : ℕ) (t : DerivationTree) :
    Cactus.encode (addRootStem n t)=FramedShape.stem n (Cactus.encode t) := by
  cases t with
  | node l ts => simpa only [addRootStem,Cactus.encode] using (stem_add n l (FramedShape.terminal (ts.map Cactus.encode)))

theorem addRootStem_cost (n : ℕ) (t : DerivationTree) :
    (addRootStem n t).cost=t.cost+n := by
  cases t
  simp only [addRootStem,DerivationTree.cost_node]
  omega

theorem addRootStem_leafCount (n : ℕ) (t : DerivationTree) :
    (addRootStem n t).leafCount=t.leafCount := by
  cases t
  simp only [addRootStem,DerivationTree.leafCount]

def stemCongrIso (n : ℕ) {τ σ : FramedShape} (e : BipartiteShape.Iso τ.toShape σ.toShape) :
    BipartiteShape.Iso (FramedShape.stem n τ).toShape (FramedShape.stem n σ).toShape := by
  induction n with
  | zero => exact e
  | succ n ih => exact FramedShape.wrapCongrIso ih

theorem addRootStem_graphClass {t u : DerivationTree}
    (h : Cactus.graphClass t=Cactus.graphClass u) (n : ℕ) :
    Cactus.graphClass (addRootStem n t)=Cactus.graphClass (addRootStem n u) := by
  obtain ⟨e⟩ := (Cactus.graphClass_eq_iff t u).mp h
  apply (Cactus.graphClass_eq_iff _ _).mpr
  rw [encode_addRootStem,encode_addRootStem]
  exact ⟨stemCongrIso n e⟩

theorem addRootStem_leadingCovariance (γ : ℝ) (n : ℕ) (t u : DerivationTree) :
    Cactus.leadingCovariance γ (addRootStem n t) (addRootStem n u)=
      γ^n*Cactus.leadingCovariance γ t u := by
  unfold Cactus.leadingCovariance
  rw [encode_addRootStem,encode_addRootStem,
    stemIso_card_eq n _ _ (Cactus.encode_boundarySymmetric _),addRootStem_leafCount,
    addRootStem_cost,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hpow : (2 : ℝ)^n*(γ/2)^n=γ^n := by rw [←mul_pow];congr 1;ring
  calc
    _=((2 : ℝ)^n*(γ/2)^n)*
      ((Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape
        (Cactus.encode u).toShape) : ℝ)*(2 : ℝ)^t.leafCount*(γ/2)^t.cost) := by ring
    _=_ := by rw [hpow]

theorem leadingVariance_addRootStem (γ : ℝ) (f : DerivationTree →₀ ℝ) (n : ℕ) :
    leadingVariance γ (Finsupp.mapDomain (addRootStem n) f)=γ^n*leadingVariance γ f := by
  rw [leadingVariance_mapDomain]
  change (∑t∈f.support,∑u∈f.support,_)=_
  simp only [leadingVariance,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  rw [addRootStem_leadingCovariance]
  ring

theorem horizontalStemExpansion_eq_addRootStem (H : FramedCombination) (n : ℕ) :
    horizontalStemExpansion H n=
      Finsupp.mapDomain (addRootStem n) (horizontalStemExpansion H 0) := by
  unfold horizontalStemExpansion
  rw [←Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro τ _
  simp only [Function.comp_def]
  unfold horizontalStemTree
  split <;> simp only [addRootStem,Nat.add_zero]

/-- Class collection at the original root level remains valid after any
number of literal new root squares. No stem-level L1 sum is reintroduced. -/
theorem evaluate_addRootStem_collect {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (n : ℕ) :
    evaluate v (Finsupp.mapDomain (addRootStem n) (collect f))=
      evaluate v (Finsupp.mapDomain (addRootStem n) f) := by
  unfold collect evaluate
  rw [Finsupp.linearCombination_mapDomain,Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain]
  apply congrArg (fun K : DerivationTree → Mat d => Finsupp.linearCombination ℝ K f)
  funext t
  exact (Classical.choice ((Cactus.graphClass_eq_iff _ _).mp
    (addRootStem_graphClass (representative_class f (Cactus.graphClass t)) n))).matrix_eq v

/-- The original signed source may be collected once before extending all
backbone levels. The same collected L1 budget therefore controls every level. -/
theorem horizontalStem_evaluate_collected {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) (n : ℕ) :
    evaluate v (Finsupp.mapDomain (addRootStem n) (collect (horizontalStemExpansion H 0)))=
      HorizontalMPEvolution.horizontalStem H v n := by
  rw [evaluate_addRootStem_collect,←horizontalStemExpansion_eq_addRootStem,
    evaluate_horizontalStemExpansion H hH]


theorem addRootStem_proper (n : ℕ) {t : DerivationTree} (ht : Cactus.Proper t) :
    Cactus.Proper (addRootStem n t) := by
  cases ht with
  | leaf l => exact Cactus.Proper.leaf (n+l)
  | branch l ts hn hp => exact Cactus.Proper.branch (n+l) ts hn hp

theorem addRootStem_vertexCount (n : ℕ) (t : DerivationTree) :
    (Cactus.encode (addRootStem n t)).toShape.vertexCount=
      (Cactus.encode t).toShape.vertexCount+3*n := by
  rw [Cactus.encode_vertexCount,Cactus.encode_vertexCount,addRootStem_cost]
  omega

end EllipsoidFitting.Graph.HorizontalStemExpansion

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion IsomorphismReduction

noncomputable def stemCombination (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    DerivationTree →₀ ℝ :=
  ∑ n∈s,c n • Finsupp.mapDomain (addRootStem n) f

theorem stemCombination_l1_le (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    finiteCoefficientL1 (stemCombination f s c)≤
      (∑n∈s,|c n|)*finiteCoefficientL1 f := by
  apply (finiteCoefficientL1_sum_le s _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  rw [finiteCoefficientL1_smul]
  exact mul_le_mul_of_nonneg_left (finiteCoefficientL1_mapDomain_le _ f) (abs_nonneg _)

theorem stemCombination_support (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ)
    (t : DerivationTree) (ht : t∈(stemCombination f s c).support) :
    ∃n∈s,∃u∈f.support,addRootStem n u=t := by
  have hex : ∃n∈s,t∈(c n • Finsupp.mapDomain (addRootStem n) f).support := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp ht
    change (∑n∈s,c n • Finsupp.mapDomain (addRootStem n) f) t=0
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro n hn'
    exact Finsupp.notMem_support_iff.mp (fun h=>hn ⟨n,hn',h⟩)
  obtain ⟨n,hn,ht⟩:=hex
  obtain ⟨u,hu,he⟩:=Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul ht))
  exact ⟨n,hn,u,hu,he⟩

theorem stemCombination_support_proper (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) :
    ∀t∈(stemCombination f s c).support,Cactus.Proper t := by
  intro t ht
  obtain ⟨n,_hn,u,hu,rfl⟩:=stemCombination_support f s c t ht
  exact addRootStem_proper n (hf u hu)

theorem stemCombination_support_vertexCount (f : DerivationTree →₀ ℝ) (s : Finset ℕ)
    (c : ℕ → ℝ) (Dv L : ℕ)
    (hf : ∀t∈f.support,(Cactus.encode t).toShape.vertexCount≤ Dv)
    (hs : ∀n∈s,n≤ L) :
    ∀t∈(stemCombination f s c).support,(Cactus.encode t).toShape.vertexCount≤ Dv+3*L := by
  intro t ht
  obtain ⟨n,hn,u,hu,rfl⟩:=stemCombination_support f s c t ht
  rw [addRootStem_vertexCount]
  exact Nat.add_le_add (hf u hu) (Nat.mul_le_mul_left 3 (hs n hn))

theorem evaluate_stemCombination_collected {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) (s : Finset ℕ) (c : ℕ → ℝ) :
    evaluate v (stemCombination (collect (horizontalStemExpansion H 0)) s c)=
      ∑n∈s,c n • HorizontalMPEvolution.horizontalStem H v n := by
  simp only [stemCombination,map_sum,map_smul,horizontalStem_evaluate_collected v H hH]

/-- Discount coefficients at their true original tree cost. -/
noncomputable def costDiscount (η : ℝ) : (DerivationTree →₀ ℝ) →ₗ[ℝ] (DerivationTree →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun t=>Finsupp.single t (η^t.cost))

theorem costDiscount_apply (η : ℝ) (f : DerivationTree →₀ ℝ) (t : DerivationTree) :
    costDiscount η f t=f t*η^t.cost := by
  simp only [costDiscount,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hut
    simp [hut]
  · intro ht
    simp [Finsupp.notMem_support_iff.mp ht]

theorem costDiscount_support (η : ℝ) (f : DerivationTree →₀ ℝ) :
    (costDiscount η f).support⊆f.support := by
  intro t ht
  by_contra hn
  exact Finsupp.mem_support_iff.mp ht (by rw [costDiscount_apply,Finsupp.notMem_support_iff.mp hn,zero_mul])

theorem costDiscount_l1_eq {η : ℝ} (hη : 0≤η) (f : DerivationTree →₀ ℝ) :
    finiteCoefficientL1 (costDiscount η f)=∑t∈f.support,|f t| *η^t.cost := by
  unfold finiteCoefficientL1
  rw [Finsupp.sum_of_support_subset _ (costDiscount_support η f) _ (by simp)]
  apply Finset.sum_congr rfl
  intro t _
  rw [costDiscount_apply,abs_mul,abs_of_nonneg (pow_nonneg hη _)]

private theorem addRootStem_injective (n : ℕ) : Function.Injective (addRootStem n) := by
  intro t u h
  cases t with
  | node l ts =>
    cases u with
    | node k us =>
      have hh:=DerivationTree.node.inj h
      have hl : l=k:=by omega
      subst k
      exact congrArg (DerivationTree.node l) hh.2

theorem weightedMass_addRootStem (η : ℝ) (f : DerivationTree →₀ ℝ) (n : ℕ) :
    (∑t∈(Finsupp.mapDomain (addRootStem n) f).support,
      |(Finsupp.mapDomain (addRootStem n) f) t| *η^t.cost)=
        η^n*(∑t∈f.support,|f t| *η^t.cost) := by
  rw [Finsupp.mapDomain_support_of_injective (addRootStem_injective n),Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finsupp.mapDomain_apply' Set.univ f (by simp) (addRootStem_injective n).injOn (Set.mem_univ t),
      addRootStem_cost,pow_add]
    ring
  · intro t _ u _ h
    exact addRootStem_injective n h

theorem weightedMass_stemCombination_le {η : ℝ} (hη : 0≤η)
    (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    (∑t∈(stemCombination f s c).support,|(stemCombination f s c) t| *η^t.cost)≤
      (∑t∈f.support,|f t| *η^t.cost)*(∑n∈s,|c n| *η^n) := by
  rw [←costDiscount_l1_eq hη]
  change finiteCoefficientL1 (costDiscount η (∑n∈s,c n • Finsupp.mapDomain (addRootStem n) f))≤_
  simp only [map_sum,map_smul]
  apply (finiteCoefficientL1_sum_le s _).trans
  simp only [finiteCoefficientL1_smul,costDiscount_l1_eq hη,weightedMass_addRootStem η]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  exact le_of_eq (by ring)

theorem weightedMass_stemCombination_le_l1 {η : ℝ} (hη : 0≤η) (hη1 : η≤1)
    (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    (∑t∈(stemCombination f s c).support,|(stemCombination f s c) t| *η^t.cost)≤
      finiteCoefficientL1 f*(∑n∈s,|c n| *η^n) := by
  apply (weightedMass_stemCombination_le hη f s c).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun n _=>by positivity))
  change (∑t∈f.support,|f t| *η^t.cost)≤∑t∈f.support,|f t|
  exact Finset.sum_le_sum (fun t _=>mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hη hη1))

end EllipsoidFitting.Graph.HorizontalStemExpansion

namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion IsomorphismReduction

theorem leadingVariance_sqrt_stemCombination_le {γ : ℝ} (hγ : 0≤γ)
    (f : DerivationTree →₀ ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    Real.sqrt (leadingVariance γ (stemCombination f s c))≤
      Real.sqrt (leadingVariance γ f)*(∑n∈s,|c n| * (Real.sqrt γ)^n) := by
  have hsqrt (n : ℕ) : Real.sqrt (γ^n)=(Real.sqrt γ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hγ n),ih,pow_succ]
  apply (VarianceSeminorm.leadingVariance_sqrt_weighted_sum_le s hγ c
    (fun n=>Finsupp.mapDomain (addRootStem n) f)).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [leadingVariance_addRootStem,Real.sqrt_mul (pow_nonneg hγ n),hsqrt]
  ring

theorem leadingVariance_sqrt_stemCombination_collected_le {γ : ℝ} (hγ : 0≤γ)
    (H : FramedCombination) (s : Finset ℕ) (c : ℕ → ℝ) :
    Real.sqrt (leadingVariance γ (stemCombination (collect (horizontalStemExpansion H 0)) s c))≤
      Real.sqrt (leadingVariance γ (horizontalStemExpansion H 0))*
        (∑n∈s,|c n| * (Real.sqrt γ)^n) := by
  simpa only [collect_variance] using leadingVariance_sqrt_stemCombination_le hγ
    (collect (horizontalStemExpansion H 0)) s c

theorem stemCombination_collected_support_proper (H : FramedCombination)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ∀t∈(stemCombination (collect (horizontalStemExpansion H 0)) s c).support,Cactus.Proper t :=
  stemCombination_support_proper _ s c (fun t ht=>
    horizontalStemExpansion_support_proper H 0 t (collect_support _ ht))

theorem stemCombination_collected_support_vertexCount (H : FramedCombination)
    (hH : H∈horizontalSpace) (s : Finset ℕ) (c : ℕ → ℝ) (Dv L : ℕ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv) (hs : ∀n∈s,n≤ L) :
    ∀t∈(stemCombination (collect (horizontalStemExpansion H 0)) s c).support,
      (Cactus.encode t).toShape.vertexCount≤ Dv+3*(L+1) := by
  have hb : ∀t∈(collect (horizontalStemExpansion H 0)).support,
      (Cactus.encode t).toShape.vertexCount≤ Dv+3 := by
    intro t ht
    simpa only [Nat.zero_add,Nat.mul_one] using
      horizontalStemExpansion_support_vertexCount H hH Dv 0 hsize t (collect_support _ ht)
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    stemCombination_support_vertexCount _ s c (Dv+3) L hb hs

theorem stemCombination_collected_l1_le (H : FramedCombination) (s : Finset ℕ) (c : ℕ → ℝ) :
    finiteCoefficientL1 (stemCombination (collect (horizontalStemExpansion H 0)) s c)≤
      (∑n∈s,|c n|)*finiteCoefficientL1 H := by
  apply (stemCombination_l1_le _ s c).trans
  exact mul_le_mul_of_nonneg_left
    ((finiteCoefficientL1_mapDomain_le _ (horizontalStemExpansion H 0)).trans
      (horizontalStemExpansion_l1_le H 0)) (Finset.sum_nonneg (fun n _=>abs_nonneg _))

end EllipsoidFitting.Graph.HorizontalStemExpansion

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion IsomorphismReduction VerticalRawEvaluation HorizontalMPEvolution

noncomputable def rawTailCoefficient (γ : ℝ) (N T n : ℕ) : ℝ :=
  (rawPathCutMultiplier γ N n-rawPathCutMultiplier γ T n)*(-1 : ℝ)^n

def rawTailHeadLevels (T L : ℕ) : Finset ℕ:=
  (Finset.range (T+1)).filter (fun n=>n≤ L)

def rawTailFarLevels (T L : ℕ) : Finset ℕ:=
  (Finset.range (T+1)).filter (fun n=>L< n)

private theorem rawPathCutMultiplier_zero_of_lt (γ : ℝ) {N n : ℕ} (h : N< n) :
    rawPathCutMultiplier γ N n=0 := by
  have hz (k : Kind) : ¬n+k.deleted≤ N := by omega
  simp only [rawPathCutMultiplier,ite_eq_right (hz _),Finset.sum_const_zero]

theorem rawTailCoefficient_zero_below {γ : ℝ} (hγ : γ≠1) {N T n : ℕ}
    (hNT : N≤ T) (hn : n< N-2) : rawTailCoefficient γ N T n=0 := by
  unfold rawTailCoefficient
  rw [rawPathCutMultiplier_eq_one γ hγ (by omega),
    rawPathCutMultiplier_eq_one γ hγ (by omega),sub_self,zero_mul]

theorem rawTailCoefficient_abs_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (N T n : ℕ) : |rawTailCoefficient γ N T n|≤64 := by
  rw [rawTailCoefficient,abs_mul,abs_neg_one_pow,mul_one]
  exact (abs_sub _ _).trans ((add_le_add
    (VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hγ1 N n)
    (VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hγ1 T n)).trans_eq (by norm_num))

theorem evaluate_stemCombination_rawTail {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) (γ : ℝ) {N T : ℕ} (hNT : N≤ T) :
    evaluate v (stemCombination (collect (horizontalStemExpansion H 0)) (Finset.range (T+1))
      (rawTailCoefficient γ N T))=
        rawVerticalLeading v γ N H-rawVerticalLeading v γ T H := by
  rw [evaluate_stemCombination_collected v H hH]
  have hterm (n : ℕ) : rawTailCoefficient γ N T n • horizontalStem H v n=
      (rawPathCutMultiplier γ N n-rawPathCutMultiplier γ T n) • verticalLevel v n H := by
    rw [rawTailCoefficient,mul_smul,verticalLevel_eq_signed_horizontalStem]
  simp_rw [hterm,sub_smul]
  rw [Finset.sum_sub_distrib]
  have hN : (∑n∈Finset.range (T+1),rawPathCutMultiplier γ N n • verticalLevel v n H)=
      rawVerticalLeading v γ N H := by
    simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hnT hnN
    have hlo : N< n := by simp only [Finset.mem_range] at hnN;omega
    rw [rawPathCutMultiplier_zero_of_lt γ hlo,zero_smul]
  rw [hN]
  simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply]

theorem stemCombination_rawTail_head_add_far (f : DerivationTree →₀ ℝ)
    (γ : ℝ) (N T L : ℕ) :
    stemCombination f (Finset.range (T+1)) (rawTailCoefficient γ N T)=
      stemCombination f (rawTailHeadLevels T L) (rawTailCoefficient γ N T)+
        stemCombination f (rawTailFarLevels T L) (rawTailCoefficient γ N T) := by
  simp only [stemCombination,rawTailHeadLevels,rawTailFarLevels]
  have he : (Finset.range (T+1)).filter (fun n : ℕ=>L< n)=
      (Finset.range (T+1)).filter (fun n : ℕ=>¬n≤ L) := by
    ext n
    simp only [Finset.mem_filter,not_le]
  rw [he]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

private theorem geometric_subset_sum_le {η : ℝ} (hη : 0≤η) (hη1 : η<1)
    (s : Finset ℕ) (a b : ℕ) (hs : s⊆Finset.Ico a b) :
    (∑n∈s,η^n)≤η^a/(1-η) := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _=>pow_nonneg hη n)).trans
    (geom_sum_Ico_le_of_lt_one hη hη1)

theorem rawTailCoefficient_weighted_sum_le {γ η : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hη : 0≤η) (hη1 : η<1) {N T : ℕ} (hNT : N≤ T) (s : Finset ℕ)
    (hs : s⊆Finset.range (T+1)) :
    (∑n∈s,|rawTailCoefficient γ N T n| * η^n)≤64*η^(N-2)/(1-η) := by
  let S:=s.filter (fun n=>N-2≤ n)
  have he : (∑n∈s,|rawTailCoefficient γ N T n| * η^n)=
      ∑n∈S,|rawTailCoefficient γ N T n| * η^n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hlo : n< N-2 := by
      by_contra hh
      exact hnot (Finset.mem_filter.mpr ⟨hn,by omega⟩)
    rw [rawTailCoefficient_zero_below (by linarith : γ≠1) hNT hlo,abs_zero,zero_mul]
  have hS : S⊆Finset.Ico (N-2) (T+1) := by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact Finset.mem_Ico.mpr ⟨hh.2,Finset.mem_range.mp (hs hh.1)⟩
  rw [he]
  calc
    _≤∑n∈S,64*η^n := Finset.sum_le_sum (fun n _=>
      mul_le_mul_of_nonneg_right (rawTailCoefficient_abs_le hγ hγ1 N T n) (pow_nonneg hη n))
    _=64*(∑n∈S,η^n) := (Finset.mul_sum _ _ _).symm
    _≤64*(η^(N-2)/(1-η)) := mul_le_mul_of_nonneg_left
      (geometric_subset_sum_le hη hη1 S _ _ hS) (by norm_num)
    _=_ := by ring

theorem rawTailCoefficient_head_geometric {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    {N T : ℕ} (hNT : N≤ T) (L : ℕ) :
    (∑n∈rawTailHeadLevels T L,|rawTailCoefficient γ N T n| * (Real.sqrt γ)^n)≤
      2048*(7/8 : ℝ)^N := by
  have hsqrt : Real.sqrt γ≤(7/8 : ℝ) := by
    nlinarith only [Real.sq_sqrt hγ,Real.sqrt_nonneg γ,hγ1]
  have hb:=rawTailCoefficient_weighted_sum_le hγ hγ1
    (by norm_num : (0 : ℝ)≤7/8) (by norm_num : (7/8 : ℝ)<1) hNT
    (rawTailHeadLevels T L) (Finset.filter_subset _ _)
  have hpad : (7/8 : ℝ)^(N-2)≤4*(7/8 : ℝ)^N := by
    by_cases hN : 2≤ N
    · have he : (7/8 : ℝ)^N=(7/8 : ℝ)^(N-2)*(7/8 : ℝ)^2 := by rw [←pow_add,Nat.sub_add_cancel hN]
      rw [he]
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ)≤7/8) (N-2)]
    · have hh : N=0 ∨ N=1 := by omega
      rcases hh with rfl|rfl <;> norm_num
  calc
    _≤∑n∈rawTailHeadLevels T L,|rawTailCoefficient γ N T n| * (7/8 : ℝ)^n :=
      Finset.sum_le_sum (fun n _=>mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg γ) hsqrt n) (abs_nonneg _))
    _≤512*(7/8 : ℝ)^(N-2) := hb.trans_eq (by ring)
    _≤_ := by nlinarith only [hpad]

theorem rawTailCoefficient_far_geometric {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (N T L : ℕ) :
    (∑n∈rawTailFarLevels T L,|rawTailCoefficient γ N T n| * (7/8 : ℝ)^n)≤
      512*(7/8 : ℝ)^L := by
  have hs : rawTailFarLevels T L⊆Finset.Ico L (T+1) := by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega,Finset.mem_range.mp hh.1⟩
  calc
    _≤∑n∈rawTailFarLevels T L,64*(7/8 : ℝ)^n := Finset.sum_le_sum (fun n _=>
      mul_le_mul_of_nonneg_right (rawTailCoefficient_abs_le hγ hγ1 N T n) (by positivity))
    _=64*(∑n∈rawTailFarLevels T L,(7/8 : ℝ)^n) := (Finset.mul_sum _ _ _).symm
    _≤64*((7/8 : ℝ)^L/(1-7/8)) := mul_le_mul_of_nonneg_left
      (geometric_subset_sum_le (by norm_num : (0 : ℝ)≤7/8) (by norm_num)
        (rawTailFarLevels T L) L (T+1) hs) (by norm_num)
    _=_ := by ring

end EllipsoidFitting.Graph.HorizontalStemExpansion

namespace EllipsoidFitting.Graph.HorizontalStemExpansion
open Quantitative ProperRecursion IsomorphismReduction VerticalRawEvaluation

theorem rawTailCoefficient_head_sum_abs_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (N T L : ℕ) :
    (∑n∈rawTailHeadLevels T L,|rawTailCoefficient γ N T n|)≤64*(L+1 : ℝ) := by
  have hs : rawTailHeadLevels T L⊆Finset.range (L+1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have hh:=(Finset.mem_filter.mp hn).2;omega)
  calc
    _≤∑_n∈rawTailHeadLevels T L,(64 : ℝ) :=
      Finset.sum_le_sum (fun n _=>rawTailCoefficient_abs_le hγ hγ1 N T n)
    _≤∑_n∈Finset.range (L+1),(64 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by norm_num)
    _=_ := by simp;ring

theorem rawTail_head_l1_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (f : DerivationTree →₀ ℝ) (N T L : ℕ) :
    finiteCoefficientL1 (stemCombination f (rawTailHeadLevels T L) (rawTailCoefficient γ N T))≤
      (64*(L+1 : ℝ))*finiteCoefficientL1 f := by
  exact (stemCombination_l1_le _ _ _).trans (mul_le_mul_of_nonneg_right
    (rawTailCoefficient_head_sum_abs_le hγ hγ1 N T L) (finiteCoefficientL1_nonneg f))

theorem rawTail_head_sqrt_variance_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (H : FramedCombination) {N T : ℕ} (hNT : N≤ T) (L : ℕ) :
    Real.sqrt (leadingVariance γ (stemCombination (collect (horizontalStemExpansion H 0))
      (rawTailHeadLevels T L) (rawTailCoefficient γ N T)))≤
        2048*Real.sqrt (leadingVariance γ (horizontalStemExpansion H 0))*(7/8 : ℝ)^N := by
  exact (leadingVariance_sqrt_stemCombination_collected_le hγ H _ _).trans
    ((mul_le_mul_of_nonneg_left (rawTailCoefficient_head_geometric hγ hγ1 hNT L)
      (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem rawTail_far_weighted_mass_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (f : DerivationTree →₀ ℝ) (N T L : ℕ) :
    (∑t∈(stemCombination f (rawTailFarLevels T L) (rawTailCoefficient γ N T)).support,
      |(stemCombination f (rawTailFarLevels T L) (rawTailCoefficient γ N T)) t| * (7/8 : ℝ)^t.cost)≤
        512*finiteCoefficientL1 f*(7/8 : ℝ)^L := by
  exact (weightedMass_stemCombination_le_l1 (by norm_num : (0 : ℝ)≤7/8) (by norm_num) f _ _).trans
    ((mul_le_mul_of_nonneg_left (rawTailCoefficient_far_geometric hγ hγ1 N T L)
      (finiteCoefficientL1_nonneg f)).trans_eq (by ring))

theorem rawVertical_cap_difference_eq_head_add_far {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) (γ : ℝ) {N T : ℕ} (hNT : N≤ T)
    (L : ℕ) :
    rawVerticalLeading v γ N H-rawVerticalLeading v γ T H=
      evaluate v (stemCombination (collect (horizontalStemExpansion H 0))
        (rawTailHeadLevels T L) (rawTailCoefficient γ N T))+
      evaluate v (stemCombination (collect (horizontalStemExpansion H 0))
        (rawTailFarLevels T L) (rawTailCoefficient γ N T)) := by
  rw [←evaluate_stemCombination_rawTail v H hH γ hNT,stemCombination_rawTail_head_add_far,map_add]

end EllipsoidFitting.Graph.HorizontalStemExpansion
