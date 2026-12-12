import graph.offdiag.gram.cyclic.permutation_uniqueness
import Mathlib.Data.Fin.Rev

/-! # Literal whole-trace reflection of the original colored mate word

Reversing an edge swaps its two sample endpoints and preserves its two
coordinate ports. The resulting slot involution conjugates the original
mate involution, retaining every Gaussian factor color.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

 def gramSampleReflectionFun {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(k-i.val)%k,Nat.mod_lt _ (by have hi:=i.isLt;omega)⟩

 theorem gramSampleReflectionFun_involutive {k : ℕ} :
    Function.Involutive (@gramSampleReflectionFun k) := by
  intro i
  apply Fin.ext
  change (k-((k-i.val)%k))%k=i.val
  by_cases hi : i.val=0
  · rw [hi,Nat.sub_zero,Nat.mod_self,Nat.sub_zero,Nat.mod_self]
  · have his:=i.isLt
    have hi0 : 0 < i.val:=Nat.pos_of_ne_zero hi
    rw [Nat.mod_eq_of_lt (by omega : k-i.val < k),show k-(k-i.val)=i.val by omega,
      Nat.mod_eq_of_lt his]

 def gramSampleReflection (k : ℕ) : Equiv.Perm (Fin k) :=
  Function.Involutive.toPerm gramSampleReflectionFun gramSampleReflectionFun_involutive

 @[simp] theorem gramSampleReflection_apply {k : ℕ} (i : Fin k) :
    gramSampleReflection k i=gramSampleReflectionFun i := rfl

 @[simp] theorem gramSampleReflection_twice {k : ℕ} (i : Fin k) :
    gramSampleReflection k (gramSampleReflection k i)=i:=gramSampleReflectionFun_involutive i

 @[simp] theorem gramSampleReflection_symm (k : ℕ) :
    (gramSampleReflection k).symm=gramSampleReflection k := rfl

 theorem gramReflection_next_rev {k : ℕ} (i : Fin k) :
    nextIndex (Fin.rev i)=gramSampleReflection k i := by
  apply Fin.ext
  change ((Fin.rev i).val+1)%k=(k-i.val)%k
  rw [Fin.val_rev]
  congr 1
  have hi:=i.isLt
  omega

 theorem gramReflection_sample_next {k : ℕ} (i : Fin k) :
    gramSampleReflection k (nextIndex i)=Fin.rev i := by
  have h:=congrArg (gramSampleReflection k) (gramReflection_next_rev (Fin.rev i))
  simpa only [Fin.rev_rev,gramSampleReflection_twice] using h

 def gramReflectionFactorFlip : Equiv.Perm (Fin 4):=finCycle (2 : Fin 4)

 @[simp] theorem gramReflectionFactorFlip_twice (u : Fin 4) :
    gramReflectionFactorFlip (gramReflectionFactorFlip u)=u := by
  fin_cases u <;> decide

 theorem gramReflectionFactorFlip_symm : gramReflectionFactorFlip.symm=gramReflectionFactorFlip := by
  apply Equiv.ext
  intro u
  apply gramReflectionFactorFlip.injective
  rw [Equiv.apply_symm_apply,gramReflectionFactorFlip_twice]

 abbrev gramFactorReflection (k : ℕ) : Equiv.Perm (GramTraceFactor k):=
  Equiv.prodCongr Fin.revPerm gramReflectionFactorFlip

 abbrev gramCoordinateReflection (k : ℕ) : Equiv.Perm (GramCoordinateOccurrence k):=
  Equiv.prodCongr Fin.revPerm (Equiv.refl _)

 def gramSlotReflection (k : ℕ) : Equiv.Perm (GramWickSlot k):=
  Equiv.sigmaCongrLeft (β:=fun _ : GramTraceFactor k=>Fin 1) (gramFactorReflection k)

 @[simp] theorem gramFactorReflection_twice {k : ℕ} (x : GramTraceFactor k) :
    gramFactorReflection k (gramFactorReflection k x)=x := by
  apply Prod.ext
  · exact Fin.rev_rev _
  · exact gramReflectionFactorFlip_twice _

 @[simp] theorem gramCoordinateReflection_twice {k : ℕ} (x : GramCoordinateOccurrence k) :
    gramCoordinateReflection k (gramCoordinateReflection k x)=x := by
  apply Prod.ext
  · exact Fin.rev_rev _
  · rfl

 @[simp] theorem gramCoordinateReflection_symm (k : ℕ) :
    (gramCoordinateReflection k).symm=gramCoordinateReflection k := by
  apply Equiv.ext
  intro x
  apply (gramCoordinateReflection k).injective
  rw [Equiv.apply_symm_apply,gramCoordinateReflection_twice]

 @[simp] theorem gramSlotReflection_factor {k : ℕ} (x : GramWickSlot k) :
    (gramSlotReflection k x).1=gramFactorReflection k x.1 := rfl

 @[simp] theorem gramSlotReflection_twice {k : ℕ} (x : GramWickSlot k) :
    gramSlotReflection k (gramSlotReflection k x)=x := by
  apply Sigma.ext
  · exact gramFactorReflection_twice x.1
  · exact heq_of_eq (Subsingleton.elim _ _)

 @[simp] theorem gramSlotReflection_symm (k : ℕ) :
    (gramSlotReflection k).symm=gramSlotReflection k := by
  apply Equiv.ext
  intro x
  apply (gramSlotReflection k).injective
  rw [Equiv.apply_symm_apply,gramSlotReflection_twice]

 theorem gramFactorReflection_sample {k : ℕ} (x : GramTraceFactor k) :
    gramFactorSample (gramFactorReflection k x)=gramSampleReflection k (gramFactorSample x) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · change nextIndex (Fin.rev i)=gramSampleReflection k i
    exact gramReflection_next_rev i
  · change nextIndex (Fin.rev i)=gramSampleReflection k i
    exact gramReflection_next_rev i
  · change Fin.rev i=gramSampleReflection k (nextIndex i)
    exact (gramReflection_sample_next i).symm
  · change Fin.rev i=gramSampleReflection k (nextIndex i)
    exact (gramReflection_sample_next i).symm

 theorem gramFactorReflection_coordinate {k : ℕ} (x : GramTraceFactor k) :
    gramFactorCoordinate (gramFactorReflection k x)=gramCoordinateReflection k (gramFactorCoordinate x) := by
  rcases x with ⟨i,u⟩
  fin_cases u <;> rfl

 def gramRawPairingReflect {k : ℕ} (P : GramRawPairing k) : GramRawPairing k := by
  let R:=gramSlotReflection k
  refine ⟨R.trans (P.val.trans R.symm),?_,?_⟩
  · intro x
    change R.symm (P.val (R (R.symm (P.val (R x)))))=x
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro x h
    have hh:=congrArg (gramFactorReflection k) h
    have hR (z : GramWickSlot k) : gramFactorReflection k (R.symm z).1=z.1:=by
      change (R (R.symm z)).1=z.1
      rw [Equiv.apply_symm_apply]
    change gramFactorReflection k (R.symm (P.val (R x))).1=gramFactorReflection k x.1 at hh
    rw [hR] at hh
    exact P.property.2 (R x) hh

 @[simp] theorem gramRawPairingReflect_apply {k : ℕ} (P : GramRawPairing k) (x : GramWickSlot k) :
    (gramRawPairingReflect P).val x=(gramSlotReflection k).symm (P.val (gramSlotReflection k x)):=rfl

 @[simp] theorem gramRawPairingReflect_conjugate {k : ℕ} (P : GramRawPairing k) (x : GramWickSlot k) :
    gramSlotReflection k ((gramRawPairingReflect P).val x)=P.val (gramSlotReflection k x):=
  Equiv.apply_symm_apply _ _

 @[simp] theorem gramRawPairingReflect_twice {k : ℕ} (P : GramRawPairing k) :
    gramRawPairingReflect (gramRawPairingReflect P)=P := by
  apply Wick.Pairing.ext
  intro x
  simp only [gramRawPairingReflect_apply,gramSlotReflection_symm,gramSlotReflection_twice]

end EllipsoidFitting.Graph.CompressedLiftGram
