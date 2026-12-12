import graph.offdiag.gram.exact_finite_trace_split
import graph.overlap.rough_count

/-!
# Permutation uniqueness

This module collects the following parts, each in its own section:

- `reindex`: Literal cyclic reindexing of actual generated Gram configurations
- `permutation_uniqueness`: A genuine cyclic reindexing is fixed by one original root
-/

/-! ## `reindex` -/

section

/-! # Literal cyclic reindexing of actual generated Gram configurations

All original Gaussian factor colors and their same mate involution are
transported. Generated quotient classes, proper numerical colors and the
exact finite-label weight are retained. No freeness of a cyclic orbit is
assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

abbrev gramFactorReindex {k : ℕ} (e : Equiv.Perm (Fin k)) :
    Equiv.Perm (GramTraceFactor k) := Equiv.prodCongr e (Equiv.refl _)

abbrev gramCoordinateReindex {k : ℕ} (e : Equiv.Perm (Fin k)) :
    Equiv.Perm (GramCoordinateOccurrence k) := Equiv.prodCongr e (Equiv.refl _)

def gramSlotReindex {k : ℕ} (e : Equiv.Perm (Fin k)) :
    Equiv.Perm (GramWickSlot k) :=
  Equiv.sigmaCongrLeft (β := fun _ : GramTraceFactor k => Fin 1) (gramFactorReindex e)

@[simp] theorem gramSlotReindex_factor {k : ℕ} (e : Equiv.Perm (Fin k))
    (x : GramWickSlot k) : (gramSlotReindex e x).1=gramFactorReindex e x.1 := rfl

@[simp] theorem gramFactorReindex_coordinate {k : ℕ} (e : Equiv.Perm (Fin k))
    (x : GramTraceFactor k) :
    gramFactorCoordinate (gramFactorReindex e x)=
      gramCoordinateReindex e (gramFactorCoordinate x) := rfl

theorem gramFactorReindex_sample {k : ℕ} (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) (x : GramTraceFactor k) :
    gramFactorSample (gramFactorReindex e x)=e (gramFactorSample x) := by
  rcases x with ⟨i,u⟩
  change (if u.val<2 then e i else nextIndex (e i))=
    e (if u.val<2 then i else nextIndex i)
  split_ifs
  · rfl
  · exact (he i).symm


theorem gramReindex_symm_next {k : ℕ} (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    ∀i,e.symm (nextIndex i)=nextIndex (e.symm i) := by
  intro i
  apply e.injective
  simp only [Equiv.apply_symm_apply,he]

/-- Pull back the literal mate involution, including its factor colors. -/
def gramRawPairingReindex {k : ℕ} (P : GramRawPairing k) (e : Equiv.Perm (Fin k)) :
    GramRawPairing k := by
  let R := gramSlotReindex e
  refine ⟨R.trans (P.val.trans R.symm),?_,?_⟩
  · intro x
    change R.symm (P.val (R (R.symm (P.val (R x)))))=x
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro x h
    have hh := congrArg (gramFactorReindex e) h
    have hR (z : GramWickSlot k) :
        gramFactorReindex e (R.symm z).1=z.1 := by
      change (R (R.symm z)).1=z.1
      rw [Equiv.apply_symm_apply]
    change gramFactorReindex e (R.symm (P.val (R x))).1=gramFactorReindex e x.1 at hh
    rw [hR] at hh
    exact P.property.2 (R x) hh

@[simp] theorem gramRawPairingReindex_conjugate {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (x : GramWickSlot k) :
    gramSlotReindex e ((gramRawPairingReindex P e).val x)=
      P.val (gramSlotReindex e x) := Equiv.apply_symm_apply _ _

@[simp] theorem gramSlotReindex_symm {k : ℕ} (e : Equiv.Perm (Fin k)) :
    gramSlotReindex e.symm=(gramSlotReindex e).symm := by
  apply Equiv.ext
  rintro ⟨⟨i,u⟩,z⟩
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Subsingleton.elim _ _)

@[simp] theorem gramRawPairingReindex_apply {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (x : GramWickSlot k) :
    (gramRawPairingReindex P e).val x=
      (gramSlotReindex e).symm (P.val (gramSlotReindex e x)) := rfl

@[simp] theorem gramRawPairingReindex_symm {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) :
    gramRawPairingReindex (gramRawPairingReindex P e) e.symm=P := by
  apply Wick.Pairing.ext
  intro x
  simp only [gramRawPairingReindex_apply,gramSlotReindex_symm,Equiv.symm_symm,
    Equiv.apply_symm_apply]

def GramWickPattern.cyclicReindex {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) : GramWickPattern k where
  sample := Setoid.comap e p.sample
  coordinate := Setoid.comap (gramCoordinateReindex e) p.coordinate
  coordinate_distinct i := p.coordinate_distinct (e i)

def gramPatternPairingReindex {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramPatternPairing (p.cyclicReindex e) := by
  refine ⟨gramRawPairingReindex W.val e,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    change p.sample.r (e (gramFactorSample ((gramRawPairingReindex W.val e).val x).1))
      (e (gramFactorSample x.1))
    rw [←gramFactorReindex_sample e he,←gramFactorReindex_sample e he]
    have h := congrArg Prod.fst (W.property (gramSlotReindex e x))
    dsimp only [gramPatternCoordinate] at h
    apply Quotient.exact
    simpa only [←gramSlotReindex_factor,gramRawPairingReindex_conjugate] using h
  · apply Quotient.sound
    change p.coordinate.r
      (gramCoordinateReindex e (gramFactorCoordinate ((gramRawPairingReindex W.val e).val x).1))
      (gramCoordinateReindex e (gramFactorCoordinate x.1))
    rw [←gramFactorReindex_coordinate,←gramFactorReindex_coordinate]
    have h := congrArg Prod.snd (W.property (gramSlotReindex e x))
    dsimp only [gramPatternCoordinate] at h
    apply Quotient.exact
    simpa only [←gramSlotReindex_factor,gramRawPairingReindex_conjugate] using h

/-- The same slot conjugation transports the entire generated relation. -/
theorem gramSampleSetoid_reindex_le {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    gramSampleSetoid (gramRawPairingReindex P e) ≤ Setoid.comap e (gramSampleSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramSampleSetoid P).r
      (e (gramFactorSample ((gramRawPairingReindex P e).val x).1)) (e (gramFactorSample x.1))
    rw [←gramFactorReindex_sample e he,←gramFactorReindex_sample e he]
    change Relation.EqvGen (GramSampleStep P)
      (gramFactorSample (gramFactorReindex e ((gramRawPairingReindex P e).val x).1))
      (gramFactorSample (gramFactorReindex e x.1))
    have h := Relation.EqvGen.rel _ _ (GramSampleStep.mate (P := P) (gramSlotReindex e x))
    simpa only [←gramSlotReindex_factor,gramRawPairingReindex_conjugate] using h

theorem gramCoordinateSetoid_reindex_le {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) :
    gramCoordinateSetoid (gramRawPairingReindex P e) ≤
      Setoid.comap (gramCoordinateReindex e) (gramCoordinateSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramCoordinateSetoid P).r
      (gramCoordinateReindex e (gramFactorCoordinate ((gramRawPairingReindex P e).val x).1))
      (gramCoordinateReindex e (gramFactorCoordinate x.1))
    rw [←gramFactorReindex_coordinate,←gramFactorReindex_coordinate]
    change Relation.EqvGen (GramCoordinateStep P)
      (gramFactorCoordinate (gramFactorReindex e ((gramRawPairingReindex P e).val x).1))
      (gramFactorCoordinate (gramFactorReindex e x.1))
    have h := Relation.EqvGen.rel _ _ (GramCoordinateStep.mate (P := P) (gramSlotReindex e x))
    simpa only [←gramSlotReindex_factor,gramRawPairingReindex_conjugate] using h

theorem gramSampleSetoid_reindex_eq {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    gramSampleSetoid (gramRawPairingReindex P e)=Setoid.comap e (gramSampleSetoid P) := by
  apply le_antisymm (gramSampleSetoid_reindex_le P e he)
  intro a b h
  have hh := gramSampleSetoid_reindex_le (gramRawPairingReindex P e) e.symm
    (gramReindex_symm_next e he)
  rw [gramRawPairingReindex_symm] at hh
  have hb := hh h
  change (gramSampleSetoid (gramRawPairingReindex P e)).r (e.symm (e a)) (e.symm (e b)) at hb
  simpa only [Equiv.symm_apply_apply] using hb

theorem gramCoordinateSetoid_reindex_eq {k : ℕ} (P : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) :
    gramCoordinateSetoid (gramRawPairingReindex P e)=
      Setoid.comap (gramCoordinateReindex e) (gramCoordinateSetoid P) := by
  apply le_antisymm (gramCoordinateSetoid_reindex_le P e)
  intro a b h
  have hh := gramCoordinateSetoid_reindex_le (gramRawPairingReindex P e) e.symm
  rw [gramRawPairingReindex_symm] at hh
  have hb := hh h
  change (gramCoordinateSetoid (gramRawPairingReindex P e)).r
    ((gramCoordinateReindex e).symm (gramCoordinateReindex e a))
    ((gramCoordinateReindex e).symm (gramCoordinateReindex e b)) at hb
  simpa only [Equiv.symm_apply_apply] using hb

/-- Actual generated-minimum configurations form a cyclic action. -/
def gramMinimalConfigurationReindex {k : ℕ} (A : GramMinimalConfiguration k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramMinimalConfiguration k :=
  ⟨A.1.cyclicReindex e,gramPatternPairingReindex A.2.val e he,by
    apply GramWickPattern.ext
    · change gramSampleSetoid (gramRawPairingReindex A.2.val.val e)=
        Setoid.comap e A.1.sample
      rw [gramSampleSetoid_reindex_eq _ e he]
      exact congrArg (Setoid.comap e) (congrArg GramWickPattern.sample A.2.property)
    · change gramCoordinateSetoid (gramRawPairingReindex A.2.val.val e)=
        Setoid.comap (gramCoordinateReindex e) A.1.coordinate
      rw [gramCoordinateSetoid_reindex_eq]
      exact congrArg (Setoid.comap (gramCoordinateReindex e))
        (congrArg GramWickPattern.coordinate A.2.property)⟩

def gramMinimalConfigurationCyclicEquiv {k : ℕ} (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramMinimalConfiguration k ≃ GramMinimalConfiguration k where
  toFun A := gramMinimalConfigurationReindex A e he
  invFun A := gramMinimalConfigurationReindex A e.symm (gramReindex_symm_next e he)
  left_inv A := gramMinimalConfigurationRaw_injective (gramRawPairingReindex_symm _ e)
  right_inv A := by
    apply gramMinimalConfigurationRaw_injective
    exact gramRawPairingReindex_symm _ e.symm

def GramWickPattern.cyclicSampleEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) : Quotient (p.cyclicReindex e).sample ≃ Quotient p.sample :=
  Quotient.congr e (fun _ _ => Iff.rfl)

def GramWickPattern.cyclicCoordinateEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) : Quotient (p.cyclicReindex e).coordinate ≃ Quotient p.coordinate :=
  Quotient.congr (gramCoordinateReindex e) (fun _ _ => Iff.rfl)

@[simp] theorem gramDimensionDeficit_cyclicReindex {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) : gramDimensionDeficit (p.cyclicReindex e)=gramDimensionDeficit p := by
  unfold gramDimensionDeficit
  rw [Nat.card_congr (p.cyclicSampleEquiv e),Nat.card_congr (p.cyclicCoordinateEquiv e)]

/-- Proper colors are transported exactly, allowing coincidences between
classes whenever the original two-port inequalities allow them. -/
def GramWickPattern.cyclicColorEquiv {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (d : ℕ) :
    GramCoordinateClassLabels (p.cyclicReindex e) d ≃ GramCoordinateClassLabels p d where
  toFun c := ⟨fun C => c.val ((p.cyclicCoordinateEquiv e).symm C),by
    intro i
    change c.val (Quotient.mk (p.cyclicReindex e).coordinate (e.symm i,0))≠
      c.val (Quotient.mk (p.cyclicReindex e).coordinate (e.symm i,1))
    exact c.property (e.symm i)⟩
  invFun c := ⟨fun C => c.val (p.cyclicCoordinateEquiv e C),fun i => c.property (e i)⟩
  left_inv c := by apply Subtype.ext;funext C;simp only [Equiv.symm_apply_apply]
  right_inv c := by apply Subtype.ext;funext C;simp only [Equiv.apply_symm_apply]

theorem gramMinimalColorWeight_reindex {k : ℕ} (A : GramMinimalConfiguration k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) (d m : ℕ) :
    gramMinimalColorWeight (gramMinimalConfigurationReindex A e he) d m=
      gramMinimalColorWeight A d m := by
  unfold gramMinimalColorWeight
  change (m : ℝ)^Nat.card (Quotient (A.1.cyclicReindex e).sample)*
    (Nat.card (GramCoordinateClassLabels (A.1.cyclicReindex e) d) : ℝ)*(d : ℝ)⁻¹^(2*k)=_
  rw [Nat.card_congr (A.1.cyclicSampleEquiv e),Nat.card_congr (A.1.cyclicColorEquiv e d)]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `permutation_uniqueness` -/

section

/-! # A genuine cyclic reindexing is fixed by one original root

A permutation commuting with the literal trace successor is a translation.
Its value at any one original edge therefore determines it completely.
Rooted contraction charts need no independent rotation address.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramNextCommutingPerm_apply {k : ℕ} [NeZero k] (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) (j : Fin k) :
    e j=e 0+j := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hs : nextIndex i.castSucc=i.succ:=by
        apply Fin.ext
        change (i.val+1)%(n+1)=i.val+1
        rw [Nat.mod_eq_of_lt (by have hi:=i.isLt;omega : i.val+1 < n+1)]
      have hsa : i.castSucc+1=i.succ:=by rw [←nextIndex_eq_add_one];exact hs
      calc
        e i.succ=e (nextIndex i.castSucc):=congrArg e hs.symm
        _=nextIndex (e i.castSucc):=he _
        _=nextIndex (e 0+i.castSucc):=congrArg nextIndex ih
        _=e 0+i.succ:=by rw [nextIndex_eq_add_one,add_assoc,hsa]

 theorem gramNextCommutingPerm_eq_finCycle {k : ℕ} [NeZero k] (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    e=finCycle (e 0) := by
  apply Equiv.ext
  intro j
  rw [gramNextCommutingPerm_apply e he j,finCycle_apply,add_comm]

 theorem gramNextCommutingPerm_eq_of_apply_eq {k : ℕ} [NeZero k]
    (e f : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (hf : ∀i,f (nextIndex i)=nextIndex (f i))
    (i : Fin k) (hi : e i=f i) : e=f := by
  have h0 : e 0=f 0:=by
    apply add_right_cancel (b:=i)
    exact (gramNextCommutingPerm_apply e he i).symm.trans
      (hi.trans (gramNextCommutingPerm_apply f hf i))
  rw [gramNextCommutingPerm_eq_finCycle e he,gramNextCommutingPerm_eq_finCycle f hf,h0]

end EllipsoidFitting.Graph.CompressedLiftGram

end
