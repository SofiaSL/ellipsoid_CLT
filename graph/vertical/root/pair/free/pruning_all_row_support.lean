import graph.vertical.root.pair.free.pruning
import graph.vertical.root.pair.protected.source_carriers
import graph.vertical.root.pair.free.boundary_primitive_mass
import graph.vertical.root.pair.boundary_singleton_no_leading
import graph.vertical.root.pair.singleton.row_exclusion

/-!
# Pruning all row support

This module collects the following parts, each in its own section:

- `pruning_row_ledger`: Actual residual free-row occurrence ledger
- `boundary_reduced_primitive`: The actual initial singleton primitive on the full NoLeading family. No admissible orientation or sample label is dropped. This includes the zero-length lower word and preserves the actual three sourc
- `pruning_all_row_support`: Every actual normalized generated row has at least two physical positions
-/

/-! ## `pruning_row_ledger` -/

section

/-! # Actual residual free-row occurrence ledger

After all genuine singleton squeezes, every unprotected generated sample
class contains at least two distinct FREE chronological positions. The
source rows and marked root positions are excluded using their literal
protected generated classes, rather than by numerical label inequality.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreePruning
open ProtectedFreeEar

abbrev FreePositions (l : B → ℕ) := Σb : B,Fin (l b)
abbrev FreeRowClasses (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) :=
  {R : Quotient (generatedRowSetoid τ k l P) // R ∉ protectedGeneratedRows τ k l P}

noncomputable def positionRowClass (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) (a : FreePositions l) : Quotient (generatedRowSetoid τ k l P) :=
  Quotient.mk _ (Sum.inr ⟨a.1,a.2.castSucc⟩)

abbrev FreeRowOccurrences (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l)
    (R : FreeRowClasses τ k l P) := {a : FreePositions l // positionRowClass τ k l P a=R.val}

theorem freeRowOccurrences_card_ge_two (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} {X : Word τ k next d m l} (h : Reduced τ k next X)
    (R : FreeRowClasses τ k l X.1) : 2 ≤ Fintype.card (FreeRowOccurrences τ k l X.1 R) := by
  by_contra hn
  have hsmall : Fintype.card (FreeRowOccurrences τ k l X.1 R) ≤ 1 := by omega
  have : Subsingleton (FreeRowOccurrences τ k l X.1 R):=Fintype.card_le_one_iff_subsingleton.mp hsmall
  obtain ⟨b,q,hq⟩:=unprotectedGeneratedRow_free τ k l X.1 R.val R.property
  apply h.2 b q
  intro x hx
  have hxR : Quotient.mk (generatedRowSetoid τ k l X.1) x=R.val := (Quotient.sound hx).trans hq
  cases x with
  | inl x =>
    rcases x with ⟨c,a⟩
    exact False.elim (R.property (hxR ▸ generatedSourceRowClass_mem_protected τ k l X.1 c a.succ))
  | inr x =>
    rcases x with ⟨c,a⟩
    induction a using Fin.lastCases with
    | last =>
      exact False.elim (R.property (hxR ▸ generatedSourceRowClass_mem_protected τ k l X.1 c 0))
    | cast a =>
      have he : (⟨⟨c,a⟩,hxR⟩ : FreeRowOccurrences τ k l X.1 R)=⟨⟨b,q⟩,hq⟩:=Subsingleton.elim _ _
      have hpos : (⟨c,a⟩ : FreePositions l)=⟨b,q⟩:=congrArg Subtype.val he
      exact congrArg (fun z : FreePositions l => (Sum.inr ⟨z.1,z.2.castSucc⟩ : PhysicalRow τ l)) hpos

theorem freeRowOccurrences_forget_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) : Function.Injective
      (fun z : ΣR : FreeRowClasses τ k l P,FreeRowOccurrences τ k l P R => z.2.val) := by
  rintro ⟨R,a,ha⟩ ⟨S,b,hb⟩ hab
  have hRS : R=S:=Subtype.ext (ha.symm.trans ((congrArg (positionRowClass τ k l P) hab).trans hb))
  subst S
  have he : (⟨a,ha⟩ : FreeRowOccurrences τ k l P R)=⟨b,hb⟩:=Subtype.ext hab
  exact congrArg (Sigma.mk R) he

theorem generatedFreeRowCount_twice_le_length (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} {X : Word τ k next d m l} (h : Reduced τ k next X) :
    2*generatedFreeRowCount τ k l X.1 ≤ ∑b : B,l b := by
  have hupper:=Fintype.card_le_of_injective _ (freeRowOccurrences_forget_injective τ k l X.1)
  have hlower : 2*Fintype.card (FreeRowClasses τ k l X.1) ≤
      Fintype.card (ΣR : FreeRowClasses τ k l X.1,FreeRowOccurrences τ k l X.1 R) := by
    rw [Fintype.card_sigma]
    calc
      2*Fintype.card (FreeRowClasses τ k l X.1)=∑_R : FreeRowClasses τ k l X.1,2 := by simp [mul_comm]
      _ ≤ ∑R : FreeRowClasses τ k l X.1,Fintype.card (FreeRowOccurrences τ k l X.1 R) :=
        Finset.sum_le_sum (fun R _ =>freeRowOccurrences_card_ge_two τ k next h R)
  have hf : Fintype.card (FreePositions l)=∑b : B,l b := by
    simp only [FreePositions,Fintype.card_sigma,Fintype.card_fin]
  change Fintype.card (ΣR : FreeRowClasses τ k l X.1,FreeRowOccurrences τ k l X.1 R) ≤
    Fintype.card (FreePositions l) at hupper
  change 2*Nat.card (FreeRowClasses τ k l X.1) ≤ _
  rw [Nat.card_eq_fintype_card]
  exact hlower.trans (hupper.trans_eq hf)

theorem normalize_free_row_budget (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) :
    2*generatedFreeRowCount τ k (normalize τ k next X).1 (normalize τ k next X).2.1 ≤
      ∑b : B,(normalize τ k next X).1 b :=
  generatedFreeRowCount_twice_le_length τ k next (normalize_reduced τ k next X)

end ProtectedFreePruning
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_reduced_primitive` -/

section

/-! The actual initial singleton primitive on the full NoLeading family.
No admissible orientation or sample label is dropped. This includes the
zero-length lower word and preserves the actual three source sectors
and cyclic trace joins. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
variable {B : Type} [Fintype B] {d m : ℕ}
namespace FreeBoundary
section Reduced
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

abbrev NoLeadingInput := Equiv.Perm (Fin 2)×
  ({X : Word τ k next d m l // NoLeadingWord τ k next X}×Fin m)
abbrev NoLeadingOutput := {Y : SingletonOutput τ k l next b (d:=d) (m:=m) //
  NoLeadingWord τ k next Y.val}

private noncomputable def noLeadingInputEquiv :
    NoLeadingInput τ k l next (d:=d) (m:=m)≃
      {x : PrimitiveInput τ k l next (d:=d) (m:=m) // NoLeadingWord τ k next x.2.1} where
  toFun x:=⟨(x.1,(x.2.1.val,x.2.2)),x.2.1.property⟩
  invFun x:=(x.val.1,(⟨x.val.2.1,x.property⟩,x.val.2.2))
  left_inv x:=by cases x;rfl
  right_inv x:=by cases x;rfl

theorem primitiveWord_noLeading_iff (x : PrimitiveInput τ k l next (d:=d) (m:=m)) :
    NoLeadingWord τ k next (primitiveWord τ k l next b x)↔NoLeadingWord τ k next x.2.1 :=by
  exact rawInsert_noLeadingWord_iff τ k next l b x.1 x.2.1.1 x.2.1.2
    (insertNumericLabels τ k l next b x.1 x.2.1.1 x.2.1.2 x.2.2)

noncomputable def noLeadingPrimitiveEquiv : NoLeadingInput τ k l next (d:=d) (m:=m)≃
    NoLeadingOutput τ k l next b (d:=d) (m:=m) :=
  (noLeadingInputEquiv τ k l next).trans
    (Equiv.subtypeEquiv (primitiveEquiv τ k l next b)
      (fun x=>(primitiveWord_noLeading_iff τ k l next b x).symm))

theorem noLeadingOutput_card : Nat.card (NoLeadingOutput τ k l next b (d:=d) (m:=m))=
    2*m*Nat.card {X : Word τ k next d m l // NoLeadingWord τ k next X} :=by
  have hp : Nat.card (Equiv.Perm (Fin 2))=2:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    norm_num
  rw [Nat.card_congr (noLeadingPrimitiveEquiv τ k l next b).symm,
    Nat.card_prod,Nat.card_prod,hp,Nat.card_fin]
  ring
end Reduced
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `pruning_all_row_support` -/

section

/-! # Every actual normalized generated row has at least two physical positions

Original source rows and retained marked roots are excluded by their actual
external mates. The terminal singleton condition therefore excludes every
singleton generated row class, including classes meeting protected sources.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type} [Fintype B]
namespace ProtectedFreePruning
open ProtectedFreeEar

section Reduced
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l)
  (hrows : ∀ b (q : Fin (τ b).squares),
    0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge q c)
  (hred : Reduced τ k next X)
include hrows hred

 theorem reduced_generatedSingletonRows_eq_empty :
    generatedSingletonRows τ k l X.1=∅ := by
  have hf : ∀ b (q : Fin (l b)),
      ¬GeneratedFreeSingleton τ k l X.2.pairing.val b q := hred.2
  have h0 := generatedSingletonRows_eq_empty_of_no_free_singleton τ k l
    X.2.sourceRows X.2.sourceCircles X.2.walkRows X.2.gramCircles
    X.2.outerLeft X.2.outerRight X.2.pairing hrows X.2.outer_distinct
    X.2.gram_distinct hf
  exact h0

 theorem reduced_rowSupport_card_ge_two (R : Quotient (generatedRowSetoid τ k l X.1)) :
    2 ≤ (quotientPhysicalSupport (generatedRowSetoid τ k l X.1) R).card := by
  have hp:=Finset.card_pos.mpr
    (quotientPhysicalSupport_nonempty (generatedRowSetoid τ k l X.1) R)
  have hn : (quotientPhysicalSupport (generatedRowSetoid τ k l X.1) R).card≠1 := by
    intro h1
    have hm : R∈generatedSingletonRows τ k l X.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩
    rw [reduced_generatedSingletonRows_eq_empty τ k next X hrows hred] at hm
    exact Finset.notMem_empty R hm
  omega

 theorem reduced_rowFiber_card_ge_two (R : Quotient (generatedRowSetoid τ k l X.1)) :
    2 ≤ Nat.card {x : PhysicalRow τ l // Quotient.mk (generatedRowSetoid τ k l X.1) x=R} := by
  have hs : Nat.card {x : PhysicalRow τ l // Quotient.mk (generatedRowSetoid τ k l X.1) x=R}=
      (quotientPhysicalSupport (generatedRowSetoid τ k l X.1) R).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,Finset.card_filter]
  rw [hs]
  exact reduced_rowSupport_card_ge_two τ k next X hrows hred R
end Reduced

section Normalized
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} (X : Configuration τ k next d m)
  (hrows : ∀ b (q : Fin (τ b).squares),
    0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge q c)
include hrows

 theorem normalize_generatedSingletonRows_eq_empty :
    generatedSingletonRows τ k (normalize τ k next X).1 (normalize τ k next X).2.1=∅ :=
  reduced_generatedSingletonRows_eq_empty τ k next (normalize τ k next X).2 hrows
    (normalize_reduced τ k next X)

 theorem normalize_rowSupport_card_ge_two
    (R : Quotient (generatedRowSetoid τ k (normalize τ k next X).1
      (normalize τ k next X).2.1)) :
    2 ≤ (quotientPhysicalSupport (generatedRowSetoid τ k (normalize τ k next X).1
      (normalize τ k next X).2.1) R).card :=
  reduced_rowSupport_card_ge_two τ k next (normalize τ k next X).2 hrows
    (normalize_reduced τ k next X) R

 theorem normalize_rowFiber_card_ge_two
    (R : Quotient (generatedRowSetoid τ k (normalize τ k next X).1
      (normalize τ k next X).2.1)) :
    2 ≤ Nat.card {x : PhysicalRow τ (normalize τ k next X).1 //
      Quotient.mk (generatedRowSetoid τ k (normalize τ k next X).1
        (normalize τ k next X).2.1) x=R} :=
  reduced_rowFiber_card_ge_two τ k next (normalize τ k next X).2 hrows
    (normalize_reduced τ k next X) R
end Normalized

end ProtectedFreePruning
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
