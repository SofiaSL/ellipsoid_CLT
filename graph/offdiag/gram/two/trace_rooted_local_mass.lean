import graph.offdiag.gram.two.trace
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.rooted.local_word_family

/-! INERT74, UNCOMPILED. Fixed-root numerical local mass for ORIGINAL
Gram H1 slots. Distinct generated sample/coordinate classes may receive
equal numerical values; only each original coordinate pair is proper.
The fixed root is supplied by the SAME retained numerical word. No
FramedShape, sample injection, selected-image discard or T-mass oracle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k n ell d m : ℕ}

abbrev GramPreservingNumeric (Q : GramRawPairing n) (d m : ℕ) :=
  {X : GramWickLabeling n d m //
    Wick.PreservesPartition (fun z=>X.numericCoordinate z.1) Q}

abbrev GramNumericAtRoot (Q : GramRawPairing n) (hn : 0 < n) (r : Fin m) :=
  {X : GramPreservingNumeric Q d m // X.val.sample (⟨0,hn⟩ : Fin n)=r}

theorem sample_kernel_le (Q : GramRawPairing n) (X : GramPreservingNumeric Q d m) :
    gramSampleSetoid Q ≤ Setoid.ker X.val.sample := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change X.val.sample (gramFactorSample (Q.val z).1)=X.val.sample (gramFactorSample z.1)
    exact congrArg Prod.fst (X.property z)

theorem coordinate_kernel_le (Q : GramRawPairing n) (X : GramPreservingNumeric Q d m) :
    gramCoordinateSetoid Q ≤ Setoid.ker X.val.coordinate := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change X.val.coordinate (gramFactorCoordinate (Q.val z).1)=
      X.val.coordinate (gramFactorCoordinate z.1)
    exact congrArg Prod.snd (X.property z)

/-- Literal descent to generated classes, allowing arbitrary numerical
coalescences. The complete mate permutation Q is unchanged. -/
noncomputable def numericGeneratedLabels (Q : GramRawPairing n)
    (X : GramPreservingNumeric Q d m) : GramGeneratedClassLabels Q d m :=
  (Quotient.lift X.val.sample (fun _a _b h=>sample_kernel_le Q X h),
    ⟨Quotient.lift X.val.coordinate (fun _a _b h=>coordinate_kernel_le Q X h),
      X.val.coordinate_distinct⟩)

noncomputable def generatedNumericLabels (Q : GramRawPairing n)
    (L : GramGeneratedClassLabels Q d m) : GramPreservingNumeric Q d m := by
  refine ⟨{
    sample:=fun i=>L.1 (Quotient.mk _ i)
    coordinate:=fun c=>L.2.val (Quotient.mk _ c)
    coordinate_distinct:=L.2.property },?_⟩
  intro z
  apply Prod.ext
  · exact congrArg L.1 (Quotient.sound
      (Relation.EqvGen.rel _ _ (GramSampleStep.mate z)))
  · exact congrArg L.2.val (Quotient.sound
      (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))

noncomputable def numericGeneratedEquiv (Q : GramRawPairing n) :
    GramPreservingNumeric Q d m≃GramGeneratedClassLabels Q d m where
  toFun:=numericGeneratedLabels Q
  invFun:=generatedNumericLabels Q
  left_inv X:=by
    apply Subtype.ext
    apply GramWickLabeling.ext <;> rfl
  right_inv L:=by
    apply Prod.ext
    · funext C
      induction C using Quotient.inductionOn with
      | h i=>rfl
    · apply Subtype.ext
      funext C
      induction C using Quotient.inductionOn with
      | h c=>rfl

abbrev GeneratedAtRoot (Q : GramRawPairing n) (hn : 0 < n) (r : Fin m) :=
  {L : GramGeneratedClassLabels Q d m //
    L.1 (Quotient.mk (gramSampleSetoid Q) (⟨0,hn⟩ : Fin n))=r}

noncomputable def numericGeneratedRootEquiv (Q : GramRawPairing n) (hn : 0 < n) (r : Fin m) :
    GramNumericAtRoot (d:=d) Q hn r≃GeneratedAtRoot (d:=d) Q hn r :=
  (numericGeneratedEquiv (d:=d) (m:=m) Q).subtypeEquiv (fun _=>Iff.rfl)

/-- Delete exactly the root value already held by the retained word.
Every other class label is arbitrary, even when it equals that value. -/
noncomputable def generatedAtRootFreeEquiv (Q : GramRawPairing n) (hn : 0 < n) (r : Fin m) :
    GeneratedAtRoot (d:=d) Q hn r≃GramRootedGeneratedClassLabels Q hn d m where
  toFun L:=(fun C=>L.val.1 C.val,L.val.2)
  invFun L:=⟨(fun C=>if h:C=Quotient.mk _ (⟨0,hn⟩ : Fin n) then r else L.1 ⟨C,h⟩,L.2),by simp⟩
  left_inv L:=by
    apply Subtype.ext
    apply Prod.ext
    · funext C
      by_cases h:C=Quotient.mk (gramSampleSetoid Q) (⟨0,hn⟩ : Fin n)
      · subst C
        simpa using L.property.symm
      · simp only [dite_eq_right h]
    · rfl
  right_inv L:=by
    apply Prod.ext
    · funext C
      simp only [dite_eq_right C.property]
    · rfl

noncomputable def gramNumericAtRootGeneratedEquiv (Q : GramRawPairing n)
    (hn : 0 < n) (r : Fin m) :
    GramNumericAtRoot (d:=d) Q hn r≃GramRootedGeneratedClassLabels Q hn d m :=
  (numericGeneratedRootEquiv (d:=d) Q hn r).trans
    (generatedAtRootFreeEquiv (d:=d) Q hn r)

theorem gramNumericAtRoot_card (Q : GramRawPairing n) (hn : 0 < n) (r : Fin m) :
    Nat.card (GramNumericAtRoot (d:=d) Q hn r)=
      Nat.card (GramRootedGeneratedClassLabels Q hn d m) :=
  Nat.card_congr (gramNumericAtRootGeneratedEquiv (d:=d) Q hn r)

/-- This equivalence is for the computed local matching of the actual
upper two-copy word, not for supplied abstract local labels. -/
noncomputable def localAtRootGeneratedEquiv
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (r : Fin m) :
    LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) r≃
      GramRootedGeneratedClassLabels (localRaw hk a hn P hP) hn0 d m :=
  gramNumericAtRootGeneratedEquiv (d:=d) (localRaw hk a hn P hP) hn0 r

theorem localAtRoot_card_eq_rooted
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (r : Fin m) :
    Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) r)=
      Nat.card (GramRootedGeneratedClassLabels (localRaw hk a hn P hP) hn0 d m) :=
  Nat.card_congr (localAtRootGeneratedEquiv hk a hn hn0 P hP r)

theorem localAtRoot_normalized_mass_eq_rooted
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (r : Fin m) :
    (Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) r) : ℝ)*(d : ℝ)⁻¹^(2*n)=
      gramRootedGeneratedColorWeight (localRaw hk a hn P hP) hn0 d m := by
  rw [localAtRoot_card_eq_rooted,gramRootedGeneratedColorWeight]

section ActualLeading
variable (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
  (P : Raw k ell) (hP : IntervalClosed hk a hn P)
  (g : GramWickPattern n) (W : GramPatternPairing g)
  (hraw : W.val=localRaw hk a hn P hP) (hδ : gramDimensionDeficit g=0)

/-- Exact actual two-copy deletion mass at the SAME retained root. The
arbitrary signed retained K may keep the original canonical rank/cut and
WHOLE-copy covariance survivor gate; neither is discarded here. -/
theorem leadingNumeric_shared_root_weighted_mass (hq0 : 0 < k-n)
    (K : NumericLabels (oldRaw hk a hn P hP) d m→ℝ) :
    ((∑L : NumericLabels P d m,K (leadingOldNumeric hk a hn hn0 P hP g W hraw hδ hq0 L))*
      (d : ℝ)⁻¹^(2*(k+ell)))=
        gramRootedGeneratedColorWeight W.val hn0 d m*
          ((∑O : NumericLabels (oldRaw hk a hn P hP) d m,K O)*
            (d : ℝ)⁻¹^(2*((k-n)+ell))) := by
  calc
    _=∑O : NumericLabels (oldRaw hk a hn P hP) d m,
        ((Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m)
          (O.val.1.sample ⟨0,hq0⟩)) : ℝ)*(d : ℝ)⁻¹^(2*n))*
            (K O*(d : ℝ)⁻¹^(2*((k-n)+ell))) :=
      leadingNumeric_shared_root_normalized_mass hk a hn hn0 P hP g W hraw hδ hq0 K
    _=∑O : NumericLabels (oldRaw hk a hn P hP) d m,
        gramRootedGeneratedColorWeight W.val hn0 d m*
          (K O*(d : ℝ)⁻¹^(2*((k-n)+ell))) := by
      apply Finset.sum_congr rfl
      intro O _
      rw [localAtRoot_normalized_mass_eq_rooted,←hraw]
    _=_ := by rw [←Finset.mul_sum,Finset.sum_mul]

end ActualLeading

/-- Complete actual local numerical word family, including the empty
rooted decoration as Unit. For positive words the root is fixed literally. -/
def RootedWordNumericFiber (d m : ℕ) (r : Fin m) :
    (n : ℕ)→ GramRootedLeadingWord n→ Type
  | 0,_=>Unit
  | n+1,C=>GramNumericAtRoot (d:=d) (gramMinimalConfigurationRaw C.val) (by omega) r

noncomputable instance rootedWordNumericFiberFintype
    (d m : ℕ) (r : Fin m) (n : ℕ) (C : GramRootedLeadingWord n) :
    Fintype (RootedWordNumericFiber d m r n C) := by
  cases n with
  | zero=>exact inferInstanceAs (Fintype Unit)
  | succ n=>
    change Fintype (GramNumericAtRoot (d:=d) (gramMinimalConfigurationRaw C.val)
      (by omega : 0 < n+1) r)
    exact Fintype.ofFinite _

noncomputable def rootedWordNumericWeight (d m : ℕ) (r : Fin m)
    (n : ℕ) (C : GramRootedLeadingWord n) : ℝ :=
  (Nat.card (RootedWordNumericFiber d m r n C) : ℝ)*(d : ℝ)⁻¹^(2*n)

theorem rootedWordNumericWeight_eq (d m : ℕ) (r : Fin m)
    (n : ℕ) (C : GramRootedLeadingWord n) :
    rootedWordNumericWeight d m r n C=gramRootedLeadingWordWeight d m n C := by
  cases n with
  | zero=>simp [rootedWordNumericWeight,RootedWordNumericFiber,gramRootedLeadingWordWeight]
  | succ n=>
    change (Nat.card (GramNumericAtRoot (d:=d) (gramMinimalConfigurationRaw C.val)
      (by omega : 0 < n+1) r) : ℝ)*(d : ℝ)⁻¹^(2*(n+1))=
        gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) (by omega) d m
    rw [gramNumericAtRoot_card,gramRootedGeneratedColorWeight]

/-- The genuine complete leading-word sum, at ANY fixed actual retained
sample value, is T's existing finite coefficient. Numerical coincidences
are all included by the quotient-label Equiv above. -/
theorem rootedWordNumericWeight_sum (d m : ℕ) (r : Fin m) (n : ℕ) :
    (∑C : GramRootedLeadingWord n,rootedWordNumericWeight d m r n C)=
      gramSampleAttachmentCoefficient n d m := by
  simp_rw [rootedWordNumericWeight_eq]
  exact gramRootedLeadingWordWeight_sum n d m

/-- Actual label-sum version, with an arbitrary signed retained scalar.
This does not replace a word/profile-dependent selector by an upper bound. -/
theorem rootedWordNumericFiber_signed_mass (d m : ℕ) (r : Fin m) (n : ℕ) (K : ℝ) :
    (∑C : GramRootedLeadingWord n,
      ∑_X : RootedWordNumericFiber d m r n C,K*(d : ℝ)⁻¹^(2*n))=
        gramSampleAttachmentCoefficient n d m*K := by
  calc
    _=∑C : GramRootedLeadingWord n,rootedWordNumericWeight d m r n C*K := by
      apply Finset.sum_congr rfl
      intro C _
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      unfold rootedWordNumericWeight
      ring
    _=_ := by rw [←Finset.sum_mul,rootedWordNumericWeight_sum]

/-- Complete local numerical fibers are summed at the retained word's
OWN sample root. Both retained traces and every signed cut/survivor weight
stay together in K until the complete polynomial functional is applied. -/
theorem completeLocalLeading_shared_root_mass
    (Q : Raw k ell) (hk : 0 < k) (n : ℕ) (K : NumericLabels Q d m→ℝ) :
    (∑O : NumericLabels Q d m,
      ∑C : GramRootedLeadingWord n,
        ∑_X : RootedWordNumericFiber d m (O.val.1.sample ⟨0,hk⟩) n C,
          K O*(d : ℝ)⁻¹^(2*n)*(d : ℝ)⁻¹^(2*(k+ell)))=
      gramSampleAttachmentCoefficient n d m*
        ((∑O : NumericLabels Q d m,K O)*(d : ℝ)⁻¹^(2*(k+ell))) := by
  have hlocal (O : NumericLabels Q d m) :
      (∑C : GramRootedLeadingWord n,
        ∑_X : RootedWordNumericFiber d m (O.val.1.sample ⟨0,hk⟩) n C,
          K O*(d : ℝ)⁻¹^(2*n)*(d : ℝ)⁻¹^(2*(k+ell)))=
        gramSampleAttachmentCoefficient n d m*(K O*(d : ℝ)⁻¹^(2*(k+ell))) := by
    calc
      _=∑C : GramRootedLeadingWord n,
          ∑_X : RootedWordNumericFiber d m (O.val.1.sample ⟨0,hk⟩) n C,
            (K O*(d : ℝ)⁻¹^(2*(k+ell)))*(d : ℝ)⁻¹^(2*n) := by
        apply Finset.sum_congr rfl
        intro C _
        apply Finset.sum_congr rfl
        intro X _
        ring
      _=_ := rootedWordNumericFiber_signed_mass d m (O.val.1.sample ⟨0,hk⟩) n _
  simp_rw [hlocal]
  rw [←Finset.mul_sum,Finset.sum_mul]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
