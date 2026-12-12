import graph.horizontal.interval_labels
import graph.partially_centered_trace_overlap
import graph.horizontal.backtrack
import graph.marked.polynomial_absorption

/-!
# Copy support excess

This module collects the following parts, each in its own section:

- `backtrack_centering_groups`: The matched original pair is exactly its marked Gaussian group
- `copy_hitting_support`: Actual S supports inherit the one-local-position-per-copy count
- `copy_support_excess`: Actual S support spends global positions only above the copy gap
-/

/-! ## `backtrack_centering_groups` -/

section

/-!
# The matched original pair is exactly its marked Gaussian group

A two-block group uses the original factor labelings. On an actual full
backtrack its product is the square of the first tail factor, and its mean
is that factor's exact Hermite norm. Thus partial centering acts on the
matched pair while all other original groups stay random.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape FramedShape HorizontalJoin

noncomputable def TraceOccurrenceLabeling.factorWeight {K d m : ℕ}
    {τ : Fin K → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    (i : Fin K) (v : Fin m → Fin d → ℝ) : ℝ :=
  (τ i).labelingWeight v ⟨fun a => l.square ⟨i,a⟩,l.square_injective i⟩
    ⟨fun b => l.circle ⟨i,b⟩,l.circle_injective i⟩

theorem TraceOccurrenceLabeling.copyWeight_eq_factorProduct {K d m : ℕ}
    {τ : Fin K → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {G : Type*} (group : Fin K → G) (g : G) (v : Fin m → Fin d → ℝ) :
    l.copyWeight group g v=∏ i, if group i=g then l.factorWeight i v else 1 := by
  unfold TraceOccurrenceLabeling.copyWeight
  simp only [Fintype.prod_sigma,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : group i=g
  · simp only [hi,ite_true,TraceOccurrenceLabeling.factorWeight,BipartiteShape.labelingWeight,
      Function.Embedding.coeFn_mk]
  · simp only [hi,ite_false,Finset.prod_const_one]

theorem TraceOccurrenceLabeling.copyWeight_eq_pair {K d m : ℕ}
    {τ : Fin K → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {G : Type*} (group : Fin K → G) (g : G) (i n : Fin K) (hin : i≠n)
    (hgroup : ∀ t, group t=g ↔ t=i ∨ t=n) (v : Fin m → Fin d → ℝ) :
    l.copyWeight group g v=l.factorWeight i v*l.factorWeight n v := by
  rw [l.copyWeight_eq_factorProduct]
  have hf : Finset.univ.filter (fun t => group t=g)=({i,n} : Finset (Fin K)) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton]
    exact hgroup t
  rw [← Finset.prod_filter,hf,Finset.prod_pair hin]

namespace HorizontalInterval

variable {K d m : ℕ} {ts : Fin K → Quantitative.DerivationTree}
  {l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m}
  {start n : ℕ} {hend : start+n+1 < K}

/-- A full-backtrack pair has the same original-label monomial on both
factors, independently of any other residual copy or tail. -/
theorem IntervalLabeling.source_factorWeight_eq_first (L : IntervalLabeling ts l start n hend)
    (hB : L.labels.BacktracksHead) (v : Fin m → Fin d → ℝ) :
    l.factorWeight (sourceBlock start n hend) v=l.factorWeight (firstBlock start n hend) v := by
  obtain ⟨e,hes,hec⟩ := hB
  have he := labelingWeight_eq_of_labels e v L.labels.leftSquare L.labels.leftCircle
    (chainSquareLabels (n+1) (tailShapes ts start n hend) L.labels.rightSquare 0)
    (chainCircleLabels (n+1) (tailShapes ts start n hend) L.labels.rightCircle 0) hes hec
  change (Cactus.encode (ts (sourceBlock start n hend))).toShape.labelingWeight v
    L.labels.leftSquare L.labels.leftCircle = _ at he
  calc
    _ = (Cactus.encode (ts (sourceBlock start n hend))).toShape.labelingWeight v
        L.labels.leftSquare L.labels.leftCircle := by
      unfold TraceOccurrenceLabeling.factorWeight BipartiteShape.labelingWeight
      apply Finset.prod_congr rfl
      intro a _
      apply Finset.prod_congr rfl
      intro b _
      rw [L.sourceSquare a,L.sourceCircle b]
      rfl
    _ = _ := he
    _ = _ := by
      unfold TraceOccurrenceLabeling.factorWeight BipartiteShape.labelingWeight
      apply Finset.prod_congr rfl
      intro a _
      apply Finset.prod_congr rfl
      intro b _
      rw [L.tailSquare 0 a,L.tailCircle 0 b]
      rfl

/-- The compensated matched square is the exact marked original pair group,
with its actual Gaussian mean. No tail variable is averaged in this identity. -/
theorem IntervalLabeling.centered_pair_group_eq (L : IntervalLabeling ts l start n hend)
    (hB : L.labels.BacktracksHead) {G : Type*} (group : Fin K → G) (g : G)
    (hgroup : ∀ t, group t=g ↔ t=sourceBlock start n hend ∨ t=firstBlock start n hend)
    (v : Fin m → Fin d → ℝ) :
    l.copyWeight group g v-(∫ w : Fin m → Fin d → ℝ,l.copyWeight group g w ∂gaussianSample d m)=
      (l.factorWeight (firstBlock start n hend) v)^2-
        (Cactus.encode (ts (firstBlock start n hend))).toShape.hermiteNorm d := by
  have hin : sourceBlock start n hend≠firstBlock start n hend :=
    ne_of_lt (source_lt_tail start n hend 0)
  have hp (w : Fin m → Fin d → ℝ) :
      l.copyWeight group g w=(l.factorWeight (firstBlock start n hend) w)^2 := by
    rw [l.copyWeight_eq_pair group g _ _ hin hgroup,L.source_factorWeight_eq_first hB w,pow_two]
  simp_rw [hp]
  congr 1
  unfold TraceOccurrenceLabeling.factorWeight
  exact BipartiteShape.integral_labelingWeight_sq _
    (Cactus.encode_index_le_two (ts (firstBlock start n hend))) _ _

end HorizontalInterval
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `copy_hitting_support` -/

section

/-! # Actual S supports inherit the one-local-position-per-copy count -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

abbrev AddressedCopyHittingSet (k n e : ℕ) (copy : Fin k → Fin n) :=
  {S : Finset (Fin k) // S.card = n+e ∧ ∀ c, ∃ i ∈ S, copy i = c}

noncomputable def addressedCopySupportEncode {k n B e : ℕ} {copy : Fin k → Fin n}
    (address : Fin k ↪ Fin n × Fin B) (hcopy : ∀ i, (address i).1 = copy i)
    (S : AddressedCopyHittingSet k n e copy) : CopyHittingSet n B e :=
  ⟨S.val.image address,by rw [Finset.card_image_of_injective _ address.injective]; exact S.property.1,by
    intro c
    obtain ⟨i,hi,hic⟩ := S.property.2 c
    refine ⟨(address i).2,Finset.mem_image.mpr ⟨i,hi,?_⟩⟩
    exact Prod.ext ((hcopy i).trans hic) rfl⟩

theorem addressedCopySupportEncode_injective {k n B e : ℕ} {copy : Fin k → Fin n}
    (address : Fin k ↪ Fin n × Fin B) (hcopy : ∀ i, (address i).1 = copy i) :
    Function.Injective (addressedCopySupportEncode (e := e) address hcopy) := by
  intro S T he
  apply Subtype.ext
  have him : S.val.image address = T.val.image address := congrArg Subtype.val he
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp (him ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact address.injective hji ▸ hj
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp (him.symm ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact address.injective hji ▸ hj

/-- The actual flattened interval geometry supplies the required local
copy address; unequal copy lengths cause no extra global choice. -/
def intervalCopyAddress {k n : ℕ} (copy : Fin k → Fin n) (start : Fin n → ℕ)
    (B : ℕ) (hlow : ∀ i, start (copy i) ≤ i.val)
    (hhigh : ∀ i, i.val < start (copy i)+B) : Fin k ↪ Fin n × Fin B where
  toFun i := (copy i,⟨i.val-start (copy i),by have := hlow i; have := hhigh i; omega⟩)
  inj' := by
    intro i j he
    have hc : copy i = copy j := congrArg Prod.fst he
    have hn : i.val-start (copy i) = j.val-start (copy j) :=
      congrArg (fun z : Fin n × Fin B => z.2.val) he
    have hi := hlow i
    have hj := hlow j
    rw [hc] at hn hi
    exact Fin.ext (by omega)

/-- Only S positions beyond the one required in each residual copy use a
global address. This theorem applies to the original flattened word. -/
theorem addressedCopyHittingSet_card_le {k n B e : ℕ} {copy : Fin k → Fin n}
    (address : Fin k ↪ Fin n × Fin B) (hcopy : ∀ i, (address i).1 = copy i) :
    Nat.card (AddressedCopyHittingSet k n e copy) ≤ B^n*(n*B)^e :=
  (Nat.card_le_card_of_injective (addressedCopySupportEncode address hcopy)
    (addressedCopySupportEncode_injective address hcopy)).trans (copyHittingSet_card_le n B e)

/-- The actual middle support supplies the required copy-hitting set,
using the already proved genuine S gap on each minimal marked copy. -/
noncomputable def actualMiddleCopySupport {k n : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (copy : Fin k → Fin n)
    (hgap : ∀ c, ∃ i, copy i = c ∧ MiddleBlockStep p i) :
    AddressedCopyHittingSet k n (middleStepCount p-n) copy := by
  have hc := card_copies_le_middleStepCount p copy hgap
  simp only [Fintype.card_fin] at hc
  refine ⟨Finset.univ.filter (MiddleBlockStep p),?_,?_⟩
  · change middleStepCount p = n+(middleStepCount p-n)
    omega
  · intro c
    obtain ⟨i,hic,hi⟩ := hgap c
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hic⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

end

/-! ## `copy_support_excess` -/

section

/-! # Actual S support spends global positions only above the copy gap -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

/-- The copy gap supplies 2q local primary positions. Every remaining S
position is paid by excess deficit, with no extra q-degree at zero excess. -/
theorem actualMiddleCopySupport_excess_le {k q δ : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ (δ : ℤ))
    (copy : Fin k → Fin (2*q))
    (hgap : ∀ c, ∃ i, copy i = c ∧ MiddleBlockStep p i) :
    middleStepCount p-2*q ≤ 2*(δ-q) := by
  have hc := card_copies_le_middleStepCount p copy hgap
  simp only [Fintype.card_fin] at hc
  have hs := middleStepCount_le_twice_deficit ts d p h
  have hn : (middleStepCount p : ℤ) ≤ 2*(δ : ℤ) := by omega
  have hn' : middleStepCount p ≤ 2*δ := by exact_mod_cast hn
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

end
