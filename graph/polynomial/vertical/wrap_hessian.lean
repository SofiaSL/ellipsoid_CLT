import graph.vertical.row.creation_hilbert_moment
import graph.vertical.row.number
import graph.vertical.tail_variance
import graph.vertical.normal.vector_moment_tools
import graph.vertical.newest_root_derivative
import graph.offdiag.schur.original.root_receiver_alphabet

/-!
# Wrap hessian

This module collects the following parts, each in its own section:

- `scalar_creation`: The unweighted sum of the quadratic source creations
- `stem_word`: A horizontal word with a vertical stem is one proper tree
- `wrap_hessian`: The measured Hessian of a wrapped matrix is a fresh measurement of its predecessor
-/

/-! ## `scalar_creation` -/

section

/-! # The unweighted sum of the quadratic source creations -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The same terminal sample row receives both creations. The contraction
is scalar, so both free coordinate labels are summed before its energy is taken. -/
noncomputable def unweightedDoubleCreation (K : PolyMat (Fin m × Fin d) d) : SamplePoly d m :=
  ∑r : Fin m,doubleCreationRow r K

theorem unweightedDoubleCreation_energy (hd : 0< d) (N : ℕ) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀ i j,K i j∈chaosSubmodule d N) :
    expectation d m ((unweightedDoubleCreation K)^2) ≤
      (64*(N+2:ℝ)^2/(d:ℝ)^2)*(m:ℝ)*expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  let F := rowField (fun _r : Fin m => fun j i : Fin d => K i j)
  let J := fun r (_ : PUnit.{1}) => divergencePolynomial d F r
  have hF := rowField_mem_chaos (d:=d) N (fun _r : Fin m => fun j i : Fin d => K i j) (fun _ _ _ => hK _ _)
  have hJ := fun r (_ : PUnit.{1}) => divergence_mem_chaos d N F hF r
  have h1 := divergence_chaos_moment_le N F hF 1
  have h2 := divergence_chaos_moment_le (N+1) J hJ 1
  have he : divergencePolynomial d J PUnit.unit=unweightedDoubleCreation K := by
    change (∑s,creationOperator d s (divergencePolynomial d F s))=∑r : Fin m, doubleCreationRow r K
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    change (∑i,creationOperator d (r,i) (divergencePolynomial d F (r,i)))=_
    simp only [doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro i _
    rw [show divergencePolynomial d F (r,i)=∑j,creationOperator d (r,j) (K i j) from rowField_divergence _ _ _,map_sum]
    rfl
  have hfE : fieldEnergyPolynomial F=(m:ℝ) • hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
    rw [show fieldEnergyPolynomial F=_ from rowField_energy _]
    simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have hjE : fieldEnergyPolynomial J=divergenceEnergyPolynomial d F := by simp [J,fieldEnergyPolynomial,divergenceEnergyPolynomial]
  simp only [pow_one,Nat.cast_one,mul_one,hfE,map_smul,smul_eq_mul] at h1
  simp only [pow_one,Nat.cast_one,Nat.cast_add,mul_one,hjE,divergenceEnergyPolynomial,Fintype.sum_unique,he] at h2
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hE : 0≤ expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
    apply expectation_nonneg;intro v;simp only [hilbertEnergyPolynomial,map_sum,map_pow];positivity
  have hc : 8*(N+1:ℝ)/d≤8*(N+2:ℝ)/d := div_le_div_of_nonneg_right (by linarith) hd0.le
  have hmE := mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) hE
  apply h2.trans ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hc hmE)) (by positivity)).trans_eq ?_)
  ring

end EllipsoidFitting.Graph.GaussianCreationMoment

end

/-! ## `stem_word` -/

section

/-! # A horizontal word with a vertical stem is one proper tree

A fixed-arity word of proper trees, with its original product coefficient,
becomes a single tree by adjoining a nonempty vertical stem. The exact
squared mass retains one factor of the aspect ratio per new stem row.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open Quantitative ProperRecursion VerticalTailVariance VerticalLongNormalOccupied

private noncomputable def selector (j n i : ℕ) : ℝ := if i=j then (-1)^n else 0

noncomputable def stemWordInput (f : DerivationTree →₀ ℝ) (j n : ℕ) : DerivationTree →₀ ℝ :=
  pathLevel (selector j n) j f n

theorem stemWordInput_proper (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 2≤ j)
    (hf : ∀t∈f.support,Cactus.Proper t) (n : ℕ) :
    ∀t∈(stemWordInput f j n).support,Cactus.Proper t :=
  pathLevel_support_proper _ (by simp [selector,show 1≠j by omega]) j f hf n

theorem stemWordInput_cost (f : DerivationTree →₀ ℝ) (j n S : ℕ) (hs : ∀t∈f.support,t.cost≤ S) :
    ∀t∈(stemWordInput f j n).support,t.cost≤ j*S+n+1 := by
  intro t ht
  have := pathLevel_support_cost (selector j n) j S f hs n t ht
  omega

private theorem sum_last {M : Type*} [AddCommMonoid M] (j : ℕ) (F : ℕ → M)
    (hz : ∀i, i≠j → F i=0) : (∑ i : Fin (j+1), F i.val)=F j := by
  rw [Finset.sum_eq_single (Fin.last j)]
  · rfl
  · intro i _ hi
    exact hz _ (fun h => hi (Fin.ext h))
  · simp

theorem stemWordInput_mass (γ : ℝ) (f : DerivationTree →₀ ℝ) (j n : ℕ) :
    orderedMass γ (stemWordInput f j n)=γ^(n+1)*(orderedMass γ f)^j := by
  rw [stemWordInput,pathLevel_mass,sum_last j (fun i => (selector j n i)^2*(orderedMass γ f)^i)]
  · have he : ((-1:ℝ)^n)^2=1 := by rw [sq,←mul_pow]; norm_num
    simp only [selector,ite_true,he,one_mul]
  · intro i hi
    simp [selector,hi]

theorem stemWordInput_mass_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤1)
    (f : DerivationTree →₀ ℝ) (hm : orderedMass γ f≤1) (j n : ℕ) :
    orderedMass γ (stemWordInput f j n)≤1 := by
  rw [stemWordInput_mass]
  have h0 : 0≤ orderedMass γ f := Finset.sum_nonneg fun t _ => by positivity
  simpa using mul_le_mul (pow_le_one₀ hγ hγ1 (n:=n+1)) (pow_le_one₀ h0 hm (n:=j))
    (pow_nonneg h0 _) zero_le_one

private theorem chain_one (g : DerivationTree →₀ ℝ) :
    properHorizontalChain g 1=Finsupp.mapDomain Cactus.encode g := by
  unfold properHorizontalChain
  calc
    _ = ∑ t : g.support, Finsupp.single (Cactus.encode t.val) (g t.val) := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) g.support)
      intro a
      simp [List.ofFn_succ,FramedShape.chain,Equiv.funUnique,Equiv.piUnique]
    _ = _ := Finset.sum_coe_sort g.support (fun t => Finsupp.single (Cactus.encode t) (g t))

theorem stemWordInput_chain (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0< j) (n : ℕ) :
    properHorizontalChain (stemWordInput f j n) 1 =
      sourceMap (properHorizontalChain f j) (some n) := by
  rw [chain_one,stemWordInput,pathLevel_eq_arities,sum_last j (fun i => pathArity (selector j n) f n i)]
  · have hsign : (-1:ℝ)^n*(-1)^n=1 := by rw [←mul_pow]; norm_num
    simp only [pathArity,selector,ite_true,hsign,one_mul,sourceMap,properHorizontalChain,
      Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_single]
    exact Finset.sum_congr rfl fun a _ => by rw [encode_assembled_nonempty f n j hj a]; rfl
  · intro i hi
    simp [pathArity,selector,hi]

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `wrap_hessian` -/

section

/-! # The measured Hessian of a wrapped matrix is a fresh measurement of its predecessor -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open MPInsertion.GaussianIBP ProperRecursion VerticalRepeatedRowSplit SeedFirstWrapContractions
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening WrapProductBridge
variable {d m : ℕ}

theorem wrapped_hessian_eq_fresh (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    ((d:ℝ)⁻¹)^2 * MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (sourceDoubleDerivativeRow r (τ.wrap.toShape.matrixPolynomial d m)) =
        rootPairCoefficient τ d*rootPairFreshSampleWeight τ v r := by
  classical
  let e : Fin (τ.interior+2) ↪ Fin (τ.interior+4) := ⟨fun u => u.succ.succ,fun _ _ h =>
    Fin.succ_injective _ (Fin.succ_injective _ h)⟩
  have hlabel (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,C 0)
        (MvPolynomial.pderiv (r,C 1) (sourceLabelPolynomial τ.wrap S C)))=
        if r=S 0 then rootPairFreshScalar τ v S (e.trans C) else 0 := by
    by_cases hr : r=S 0
    · subst r
      rw [wrapped_boundary_double_pderiv_root]
      simp only [ite_true,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval]
      rfl
    · rw [wrapped_boundary_pderiv_zero_of_ne_root τ S C r hr 1 (by simp),map_zero,map_zero,ite_eq_right hr]
  rw [←sourceDoubleContraction_eq_actual_source_hessian]
  simp only [sourceDoubleContractionPolynomial,map_sum,Finset.mul_sum,rootPairFreshSampleWeight,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  change Fin (τ.squares+1) ↪ Fin m at S
  have hext := sum_embeddings_restrict e (fun c : Fin (τ.interior+2) ↪ Fin d => rootPairFreshScalar τ v S c)
  simp only [Fintype.card_fin,show τ.interior+4-(τ.interior+2)=2 by omega] at hext
  have hrw (C : Fin (τ.interior+4) ↪ Fin d) := hlabel S C
  change (∑C : Fin (τ.interior+4) ↪ Fin d,((d:ℝ)⁻¹)^2*MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (MvPolynomial.pderiv (r,C 0) (MvPolynomial.pderiv (r,C 1) (sourceLabelPolynomial τ.wrap S C))))=_
  simp_rw [hrw]
  by_cases hr : r=S 0
  · subst r
    simp only [ite_true,Pi.single_eq_same,mul_one]
    change (∑C : Fin (τ.interior+4) ↪ Fin d, ((d:ℝ)⁻¹)^2*rootPairFreshScalar τ v S (e.trans C))=_
    rw [←Finset.mul_sum,hext]
    dsimp only [rootPairCoefficient]
    ring
  · simp [hr]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
