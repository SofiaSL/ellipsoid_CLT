import graph.offdiag.gram.raw_trace_reflection
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# Reflection

This module collects the following parts, each in its own section:

- `reflection_kernels`: Whole-trace reflection transports the actual generated minimum
- `reflection_weight`: Exact finite-label weights and literal endpoints under reflection
-/

/-! ## `reflection_kernels` -/

section

/-! # Whole-trace reflection transports the actual generated minimum

The original reflected Gaussian mates generate exactly the pulled-back
sample and coordinate relations. Both implications follow from actual
mate paths and the proved literal involution. Proper generated minima
therefore have a genuine reflection equivalence.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

 def GramWickPattern.reflected {k : ℕ} (p : GramWickPattern k) : GramWickPattern k where
  sample:=Setoid.comap (gramSampleReflection k) p.sample
  coordinate:=Setoid.comap (gramCoordinateReflection k) p.coordinate
  coordinate_distinct i:=p.coordinate_distinct (Fin.rev i)

 def gramPatternPairingReflect {k : ℕ} {p : GramWickPattern k} (W : GramPatternPairing p) :
    GramPatternPairing p.reflected := by
  refine ⟨gramRawPairingReflect W.val,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    change p.sample.r (gramSampleReflection k (gramFactorSample ((gramRawPairingReflect W.val).val x).1))
      (gramSampleReflection k (gramFactorSample x.1))
    rw [←gramFactorReflection_sample,←gramFactorReflection_sample]
    have h:=congrArg Prod.fst (W.property (gramSlotReflection k x))
    dsimp only [gramPatternCoordinate] at h
    apply Quotient.exact
    simpa only [←gramSlotReflection_factor,gramRawPairingReflect_conjugate] using h
  · apply Quotient.sound
    change p.coordinate.r
      (gramCoordinateReflection k (gramFactorCoordinate ((gramRawPairingReflect W.val).val x).1))
      (gramCoordinateReflection k (gramFactorCoordinate x.1))
    rw [←gramFactorReflection_coordinate,←gramFactorReflection_coordinate]
    have h:=congrArg Prod.snd (W.property (gramSlotReflection k x))
    dsimp only [gramPatternCoordinate] at h
    apply Quotient.exact
    simpa only [←gramSlotReflection_factor,gramRawPairingReflect_conjugate] using h

 theorem gramSampleSetoid_reflect_le {k : ℕ} (P : GramRawPairing k) :
    gramSampleSetoid (gramRawPairingReflect P) ≤
      Setoid.comap (gramSampleReflection k) (gramSampleSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramSampleSetoid P).r
      (gramSampleReflection k (gramFactorSample ((gramRawPairingReflect P).val x).1))
      (gramSampleReflection k (gramFactorSample x.1))
    rw [←gramFactorReflection_sample,←gramFactorReflection_sample]
    change Relation.EqvGen (GramSampleStep P)
      (gramFactorSample (gramFactorReflection k ((gramRawPairingReflect P).val x).1))
      (gramFactorSample (gramFactorReflection k x.1))
    have h:=Relation.EqvGen.rel _ _ (GramSampleStep.mate (P:=P) (gramSlotReflection k x))
    simpa only [←gramSlotReflection_factor,gramRawPairingReflect_conjugate] using h

 theorem gramCoordinateSetoid_reflect_le {k : ℕ} (P : GramRawPairing k) :
    gramCoordinateSetoid (gramRawPairingReflect P) ≤
      Setoid.comap (gramCoordinateReflection k) (gramCoordinateSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramCoordinateSetoid P).r
      (gramCoordinateReflection k (gramFactorCoordinate ((gramRawPairingReflect P).val x).1))
      (gramCoordinateReflection k (gramFactorCoordinate x.1))
    rw [←gramFactorReflection_coordinate,←gramFactorReflection_coordinate]
    change Relation.EqvGen (GramCoordinateStep P)
      (gramFactorCoordinate (gramFactorReflection k ((gramRawPairingReflect P).val x).1))
      (gramFactorCoordinate (gramFactorReflection k x.1))
    have h:=Relation.EqvGen.rel _ _ (GramCoordinateStep.mate (P:=P) (gramSlotReflection k x))
    simpa only [←gramSlotReflection_factor,gramRawPairingReflect_conjugate] using h

 theorem gramSampleSetoid_reflect_eq {k : ℕ} (P : GramRawPairing k) :
    gramSampleSetoid (gramRawPairingReflect P)=
      Setoid.comap (gramSampleReflection k) (gramSampleSetoid P) := by
  apply le_antisymm (gramSampleSetoid_reflect_le P)
  intro a b h
  have hh:=gramSampleSetoid_reflect_le (gramRawPairingReflect P)
  rw [gramRawPairingReflect_twice] at hh
  have hb:=hh h
  change (gramSampleSetoid (gramRawPairingReflect P)).r
    (gramSampleReflection k (gramSampleReflection k a))
    (gramSampleReflection k (gramSampleReflection k b)) at hb
  simpa only [gramSampleReflection_twice] using hb

 theorem gramCoordinateSetoid_reflect_eq {k : ℕ} (P : GramRawPairing k) :
    gramCoordinateSetoid (gramRawPairingReflect P)=
      Setoid.comap (gramCoordinateReflection k) (gramCoordinateSetoid P) := by
  apply le_antisymm (gramCoordinateSetoid_reflect_le P)
  intro a b h
  have hh:=gramCoordinateSetoid_reflect_le (gramRawPairingReflect P)
  rw [gramRawPairingReflect_twice] at hh
  have hb:=hh h
  change (gramCoordinateSetoid (gramRawPairingReflect P)).r
    (gramCoordinateReflection k (gramCoordinateReflection k a))
    (gramCoordinateReflection k (gramCoordinateReflection k b)) at hb
  simpa only [gramCoordinateReflection_twice] using hb

 theorem gramPatternPairingReflect_minimalPattern {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) :
    gramMinimalPattern (gramPatternPairingReflect W)=(gramMinimalPattern W).reflected := by
  apply GramWickPattern.ext
  · exact gramSampleSetoid_reflect_eq W.val
  · exact gramCoordinateSetoid_reflect_eq W.val

 def gramMinimalConfigurationReflect {k : ℕ} (A : GramMinimalConfiguration k) : GramMinimalConfiguration k :=
  ⟨A.1.reflected,gramPatternPairingReflect A.2.val,by
    apply GramWickPattern.ext
    · change gramSampleSetoid (gramRawPairingReflect A.2.val.val)=Setoid.comap (gramSampleReflection k) A.1.sample
      rw [gramSampleSetoid_reflect_eq]
      exact congrArg (Setoid.comap (gramSampleReflection k)) (congrArg GramWickPattern.sample A.2.property)
    · change gramCoordinateSetoid (gramRawPairingReflect A.2.val.val)=
        Setoid.comap (gramCoordinateReflection k) A.1.coordinate
      rw [gramCoordinateSetoid_reflect_eq]
      exact congrArg (Setoid.comap (gramCoordinateReflection k))
        (congrArg GramWickPattern.coordinate A.2.property)⟩

 @[simp] theorem gramMinimalConfigurationReflect_raw {k : ℕ} (A : GramMinimalConfiguration k) :
    gramMinimalConfigurationRaw (gramMinimalConfigurationReflect A)=
      gramRawPairingReflect (gramMinimalConfigurationRaw A):=rfl

 @[simp] theorem gramMinimalConfigurationReflect_twice {k : ℕ} (A : GramMinimalConfiguration k) :
    gramMinimalConfigurationReflect (gramMinimalConfigurationReflect A)=A :=
  gramMinimalConfigurationRaw_injective (gramRawPairingReflect_twice _)

 def gramMinimalConfigurationReflectionEquiv (k : ℕ) :
    GramMinimalConfiguration k ≃ GramMinimalConfiguration k where
  toFun:=gramMinimalConfigurationReflect
  invFun:=gramMinimalConfigurationReflect
  left_inv:=gramMinimalConfigurationReflect_twice
  right_inv:=gramMinimalConfigurationReflect_twice

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reflection_weight` -/

section

/-! # Exact finite-label weights and literal endpoints under reflection

Sample and proper coordinate-color quotients are transported bijectively.
The dimension deficit and finite numerical Wick weight are unchanged.
The original endpoint map reverses its edge and swaps its source/target
side; attachment tags must retain that actual side information.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def GramWickPattern.reflectionSampleEquiv {k : ℕ} (p : GramWickPattern k) :
    Quotient p.reflected.sample ≃ Quotient p.sample:=
  Quotient.congr (gramSampleReflection k) (fun _ _=>Iff.rfl)

 def GramWickPattern.reflectionCoordinateEquiv {k : ℕ} (p : GramWickPattern k) :
    Quotient p.reflected.coordinate ≃ Quotient p.coordinate:=
  Quotient.congr (gramCoordinateReflection k) (fun _ _=>Iff.rfl)

 @[simp] theorem gramDimensionDeficit_reflected {k : ℕ} (p : GramWickPattern k) :
    gramDimensionDeficit p.reflected=gramDimensionDeficit p := by
  unfold gramDimensionDeficit
  rw [Nat.card_congr p.reflectionSampleEquiv,Nat.card_congr p.reflectionCoordinateEquiv]

 def GramWickPattern.reflectionColorEquiv {k : ℕ} (p : GramWickPattern k) (d : ℕ) :
    GramCoordinateClassLabels p.reflected d ≃ GramCoordinateClassLabels p d where
  toFun c:=⟨fun C=>c.val (p.reflectionCoordinateEquiv.symm C),by
    intro i
    change c.val (Quotient.mk p.reflected.coordinate (Fin.rev i,0))≠
      c.val (Quotient.mk p.reflected.coordinate (Fin.rev i,1))
    exact c.property (Fin.rev i)⟩
  invFun c:=⟨fun C=>c.val (p.reflectionCoordinateEquiv C),fun i=>c.property (Fin.rev i)⟩
  left_inv c:=by apply Subtype.ext;funext C;simp only [Equiv.symm_apply_apply]
  right_inv c:=by apply Subtype.ext;funext C;simp only [Equiv.apply_symm_apply]

 theorem gramMinimalColorWeight_reflect {k : ℕ} (A : GramMinimalConfiguration k) (d m : ℕ) :
    gramMinimalColorWeight (gramMinimalConfigurationReflect A) d m=gramMinimalColorWeight A d m := by
  unfold gramMinimalColorWeight
  change (m : ℝ)^Nat.card (Quotient A.1.reflected.sample)*
    (Nat.card (GramCoordinateClassLabels A.1.reflected d) : ℝ)*(d : ℝ)⁻¹^(2*k)=_
  rw [Nat.card_congr A.1.reflectionSampleEquiv,Nat.card_congr (A.1.reflectionColorEquiv d)]

 @[simp] theorem GramWickPattern.reflected_twice {k : ℕ} (p : GramWickPattern k) :
    p.reflected.reflected=p := by
  apply GramWickPattern.ext
  · apply Setoid.ext
    intro a b
    change p.sample.r (gramSampleReflection k (gramSampleReflection k a))
      (gramSampleReflection k (gramSampleReflection k b)) ↔ p.sample.r a b
    rw [gramSampleReflection_twice,gramSampleReflection_twice]
  · apply Setoid.ext
    intro a b
    change p.coordinate.r (gramCoordinateReflection k (gramCoordinateReflection k a))
      (gramCoordinateReflection k (gramCoordinateReflection k b)) ↔ p.coordinate.r a b
    rw [gramCoordinateReflection_twice,gramCoordinateReflection_twice]

 abbrev gramSampleEndpointReflection (k : ℕ) : Equiv.Perm (GramSampleEndpoint k):=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

 @[simp] theorem gramSampleEndpointReflection_twice {k : ℕ} (a : GramSampleEndpoint k) :
    gramSampleEndpointReflection k (gramSampleEndpointReflection k a)=a := by
  apply Prod.ext <;> exact Fin.rev_rev _

 theorem gramSampleEndpointClass_reflected {k : ℕ} (p : GramWickPattern k) (a : GramSampleEndpoint k) :
    p.reflectionSampleEquiv (gramSampleEndpointClass p.reflected a)=
      gramSampleEndpointClass p (gramSampleEndpointReflection k a) := by
  rcases a with ⟨i,u⟩
  fin_cases u
  · change Quotient.mk p.sample (gramSampleReflection k i)=Quotient.mk p.sample (nextIndex (Fin.rev i))
    rw [gramReflection_next_rev]
  · change Quotient.mk p.sample (gramSampleReflection k (nextIndex i))=Quotient.mk p.sample (Fin.rev i)
    rw [gramReflection_sample_next]

end EllipsoidFitting.Graph.CompressedLiftGram

end
