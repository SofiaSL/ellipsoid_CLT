import graph.offdiag.gram.zero.deficit
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.exact_finite_trace_split
import graph.offdiag.gram.fresh.core_source_ports

/-!
# Local word family

This module collects the following parts, each in its own section:

- `leading_ear`: A genuine leading ear away from a protected root
- `leading_weight`: The actual rooted leading attachment has the finite MP moment
- `local_word_family`: Genuine independent local tree-word and whole-unit families
-/

/-! ## `leading_ear` -/

section

/-! # A genuine leading ear away from a protected root

If a zero-deficit word has no sample loop, its singleton sample ear can
be chosen away from any specified root class. On the loop branch both
physical coordinate classes are literal singletons. This is an actual
Wick-support theorem, not a supplied pruning hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

private theorem gramSample_twice_card_le_add_one {t : ℕ} (g : GramWickPattern t)
    (root : Quotient g.sample)
    (hn : ∀R : Quotient g.sample,R ≠ root → (gramSamplePositions g R).card ≠ 1) :
    2*Nat.card (Quotient g.sample) ≤ t+1 := by
  let : Fintype (Quotient g.sample):=Fintype.ofFinite _
  have hpos (R : Quotient g.sample) : 0 < (gramSamplePositions g R).card := by
    apply Finset.card_pos.mpr
    induction R using Quotient.inductionOn with
    | h a =>exact ⟨a,(mem_gramSamplePositions g _ a).mpr rfl⟩
  have htwo (R : Quotient g.sample) : 2 ≤ (gramSamplePositions g R).card+(if R=root then 1 else 0) := by
    by_cases hr:R=root
    · simp only [ite_eq_left hr]
      have h:=hpos R
      omega
    · simp only [ite_eq_right hr]
      have h:=hpos R
      have hh:=hn R hr
      omega
  have hsum : (∑R : Quotient g.sample,(gramSamplePositions g R).card)=t := by
    have h:=Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk g.sample))
    rw [Fintype.card_sigma] at h
    simpa only [gramSamplePositions,Fintype.card_subtype,Fintype.card_fin] using h
  have hcount : (∑_R : Quotient g.sample,(2 : ℕ)) ≤ t+1 := by
    calc
      _ ≤ ∑R : Quotient g.sample,((gramSamplePositions g R).card+(if R=root then 1 else 0)) :=
        Finset.sum_le_sum (fun R _=>htwo R)
      _=t+1 := by
        rw [Finset.sum_add_distrib,hsum]
        simp
  have hncard : Nat.card (Quotient g.sample)=Fintype.card (Quotient g.sample):=Nat.card_eq_fintype_card
  rw [hncard]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hcount

theorem gram_zero_deficit_rooted_ear_alternative {t : ℕ} (g : GramWickPattern t)
    (W : GramPatternPairing g) (_ht : 0 < t) (hδ : gramDimensionDeficit g=0)
    (root : Quotient g.sample) :
    (∃e : Fin t,Quotient.mk g.sample e=Quotient.mk g.sample (nextIndex e)) ∨
      ∃i : Fin t,Quotient.mk g.sample i ≠ root ∧ ∀j : Fin t,g.sample.r i j → j=i := by
  by_cases hloop : ∃e : Fin t,Quotient.mk g.sample e=Quotient.mk g.sample (nextIndex e)
  · exact Or.inl hloop
  · right
    have hno : ∀e : Fin t,Quotient.mk g.sample e ≠ Quotient.mk g.sample (nextIndex e):=
      fun e he=>hloop ⟨e,he⟩
    have hc:=gramCoordinateClass_card_le_of_no_adjacent g W hno
    have hex : ∃R : Quotient g.sample,R ≠ root ∧ (gramSamplePositions g R).card=1 := by
      by_contra hn
      have hs:=gramSample_twice_card_le_add_one g root (fun R hR hcard=>hn ⟨R,hR,hcard⟩)
      unfold gramDimensionDeficit at hδ
      omega
    obtain ⟨R,hR,hcard⟩:=hex
    obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hcard
    have hic : Quotient.mk g.sample i=R := by
      apply (mem_gramSamplePositions g R i).mp
      rw [hi]
      exact Finset.mem_singleton_self _
    refine ⟨i,fun h=>hR (hic.symm.trans h),?_⟩
    intro j hij
    have hj : j ∈ gramSamplePositions g R:=
      (mem_gramSamplePositions g R j).mpr ((Quotient.sound hij).symm.trans hic)
    rw [hi] at hj
    exact Finset.mem_singleton.mp hj

theorem gram_zero_deficit_loop_coordinate_singleton {t : ℕ} (g : GramWickPattern t)
    (W : GramPatternPairing g) (ht : 0 < t) (hδ : gramDimensionDeficit g=0)
    (e : Fin t) (he : Quotient.mk g.sample e=Quotient.mk g.sample (nextIndex e))
    (u : Fin 2) (x : GramCoordinateOccurrence t) (hx : g.coordinate.r x (e,u)) : x=(e,u) := by
  have hs:=gram_selfLoop_coordinate_support_singleton_of_zero_deficit g W ht hδ e he u
  have hm : x.1 ∈ coordinateEdgeSupport g (Quotient.mk g.coordinate (e,u)):=
    (mem_coordinateEdgeSupport_iff_exists g _ x.1).mpr ⟨x.2,Quotient.sound hx⟩
  rw [hs,Finset.mem_singleton] at hm
  rcases x with ⟨a,v⟩
  change a=e at hm
  subst a
  fin_cases v <;> fin_cases u
  · rfl
  · exact False.elim (g.coordinate_distinct e hx)
  · exact False.elim (g.coordinate_distinct e (g.coordinate.symm hx))
  · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `leading_weight` -/

section

/-! # The actual rooted leading attachment has the finite MP moment

Removing one root label divides the positive-length leading trace by the
sample alphabet size. The finite coordinate scale is retained exactly.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

theorem gramMinimalColorWeight_eq_generated {k : ℕ} (C : GramMinimalConfiguration k)
    (d m : ℕ) :
    gramMinimalColorWeight C d m=gramGeneratedColorWeight (gramMinimalConfigurationRaw C) d m := by
  have hs : C.1.sample=gramSampleSetoid (gramMinimalConfigurationRaw C) :=
    (congrArg GramWickPattern.sample C.2.property).symm
  have hc : C.1.coordinate=gramCoordinateSetoid (gramMinimalConfigurationRaw C) :=
    (congrArg GramWickPattern.coordinate C.2.property).symm
  have hcard := Nat.card_congr
    (gramCoordinateClassLabels_generatedEquiv (d := d) C.1 (gramMinimalConfigurationRaw C) hc)
  unfold gramMinimalColorWeight gramGeneratedColorWeight
  rw [gramGeneratedClassLabels_card,Nat.cast_mul,Nat.cast_pow,hs,hcard]

theorem gramGeneratedColorWeight_eq_m_mul_rooted {k : ℕ} (P : GramRawPairing k)
    (hk : 0 < k) (d m : ℕ) :
    gramGeneratedColorWeight P d m=(m : ℝ)*gramRootedGeneratedColorWeight P hk d m := by
  have hC : 1 ≤ Nat.card (Quotient (gramSampleSetoid P)) := by
    let : Nonempty (Quotient (gramSampleSetoid P)) :=
      ⟨Quotient.mk _ (⟨0,hk⟩ : Fin k)⟩
    exact Nat.card_pos
  have hp : (m : ℝ)^Nat.card (Quotient (gramSampleSetoid P))=
      (m : ℝ)^(Nat.card (Quotient (gramSampleSetoid P))-1)*(m : ℝ) := by
    conv_lhs => rw [←Nat.sub_add_cancel hC]
    rw [pow_succ]
  unfold gramGeneratedColorWeight gramRootedGeneratedColorWeight
  rw [gramGeneratedClassLabels_card,gramRootedGeneratedClassLabels_card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,hp]
  ring

noncomputable def gramRootedLeadingTraceMoment {k : ℕ} (hk : 0 < k) (d m : ℕ) : ℝ :=
  ∑ C : GramMinimalConfiguration k,
    if gramDimensionDeficit C.1=0 then
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C) hk d m else 0

theorem gramFiniteLeadingTraceMoment_eq_m_mul_rooted {k : ℕ}
    (hk : 0 < k) (d m : ℕ) :
    gramFiniteLeadingTraceMoment k d m=(m : ℝ)*gramRootedLeadingTraceMoment hk d m := by
  rw [gramFiniteLeadingTraceMoment_eq_minimal_color_zero hk,
    gramRootedLeadingTraceMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hC : gramDimensionDeficit C.1=0
  · simp only [ite_eq_left hC,gramMinimalColorWeight_eq_generated]
    exact gramGeneratedColorWeight_eq_m_mul_rooted _ hk d m
  · simp only [ite_eq_right hC,mul_zero]

/-- Summing genuine leading local words gives the exact rooted MP
coefficient. The root has no independent numerical sample label. -/
theorem gramRootedLeadingTraceMoment_eq_ncMPMoment {k d m : ℕ}
    (hk : 0 < k) (hd : 1 < d) (hm : 0 < m) :
    gramRootedLeadingTraceMoment hk d m=
      (gramFiniteFeatureScale d)^k*ncMPMoment (gramFiniteFeatureAspect d m) k := by
  have hh := gramFiniteLeadingTraceMoment_eq_ncMPMoment k (m := m) hd
  rw [gramFiniteLeadingTraceMoment_eq_m_mul_rooted hk] at hh
  have hm0 : (m : ℝ)≠0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ hm0
  simpa only [mul_assoc] using hh

/-- The empty attachment is one rooted unit. It does not acquire a new
ordinary sample class from the empty cyclic word. -/
noncomputable def gramSampleAttachmentCoefficient (k d m : ℕ) : ℝ :=
  if hk : 0 < k then gramRootedLeadingTraceMoment hk d m else 1

theorem gramSampleAttachmentCoefficient_eq_ncMPMoment (k : ℕ) {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) :
    gramSampleAttachmentCoefficient k d m=
      (gramFiniteFeatureScale d)^k*ncMPMoment (gramFiniteFeatureAspect d m) k := by
  by_cases hk : 0 < k
  · rw [gramSampleAttachmentCoefficient,dite_eq_left hk,
      gramRootedLeadingTraceMoment_eq_ncMPMoment hk hd hm]
  · have hk0 : k=0 := by omega
    subst k
    simp [gramSampleAttachmentCoefficient,ncMPMoment_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `local_word_family` -/

section

/-! # Genuine independent local tree-word and whole-unit families

A positive word is an actual generated minimum of deficit zero. M0 is
one empty rooted decoration. A complete offcore sample unit retains its
actual Fin2 orientation and an independent rooted word, with its exact
finite-label weight. No global gap-family equivalence is asserted here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

 def GramRootedLeadingWord : ℕ → Type
  | 0 => Unit
  | n+1 => GramZeroDefectSlice (n+1)

 noncomputable instance gramRootedLeadingWordFintype (n : ℕ) :
    Fintype (GramRootedLeadingWord n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n => exact inferInstanceAs (Fintype (GramZeroDefectSlice (n+1)))

 noncomputable def gramRootedLeadingWordWeight (d m : ℕ) :
    (n : ℕ) → GramRootedLeadingWord n → ℝ
  | 0,_ => 1
  | n+1,C => gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val)
      (by omega : 0 < n+1) d m

 theorem gramRootedLeadingWordWeight_sum (n d m : ℕ) :
    (∑ C : GramRootedLeadingWord n,gramRootedLeadingWordWeight d m n C) =
      gramSampleAttachmentCoefficient n d m := by
  cases n with
  | zero =>
    change (∑ _C : Unit,(1 : ℝ)) = 1
    simp
  | succ n =>
    change (∑ C : GramZeroDefectSlice (n+1),
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) (by omega) d m) = _
    rw [gramSampleAttachmentCoefficient,dite_eq_left (by omega : 0 < n+1),gramRootedLeadingTraceMoment]
    rw [←Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (fun C : GramMinimalConfiguration (n+1) =>
      gramDimensionDeficit C.1 = 0)) (by simp)
        (fun C => gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C) (by omega) d m)).symm

 theorem gramRootedLeadingWordWeight_sum_eq_ncMPMoment (n : ℕ) {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) :
    (∑ C : GramRootedLeadingWord n,gramRootedLeadingWordWeight d m n C) =
      (gramFiniteFeatureScale d)^n*ncMPMoment (gramFiniteFeatureAspect d m) n := by
  rw [gramRootedLeadingWordWeight_sum,gramSampleAttachmentCoefficient_eq_ncMPMoment n hd hm]

/-- Index is total original length, including the retained singleton edge. -/
 def GramCompleteOffcoreUnit : ℕ → Type
  | 0 => Empty
  | n+1 => Equiv.Perm (Fin 2) × GramRootedLeadingWord n

 noncomputable instance gramCompleteOffcoreUnitFintype (n : ℕ) :
    Fintype (GramCompleteOffcoreUnit n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n => exact inferInstanceAs (Fintype (Equiv.Perm (Fin 2) × GramRootedLeadingWord n))

 noncomputable def gramCompleteOffcoreUnitWeight (d m : ℕ) :
    (n : ℕ) → GramCompleteOffcoreUnit n → ℝ
  | 0,C => nomatch C
  | n+1,C => ((m : ℝ)*(d : ℝ)⁻¹^2)*gramRootedLeadingWordWeight d m n C.2

 theorem gramCompleteOffcoreUnit_length_positive {n : ℕ} (C : GramCompleteOffcoreUnit n) :
    0 < n := by
  cases n with
  | zero => exact Empty.elim C
  | succ n => omega

 @[simp] theorem gramCompleteOffcoreUnitWeight_sum_zero (d m : ℕ) :
    (∑ C : GramCompleteOffcoreUnit 0,gramCompleteOffcoreUnitWeight d m 0 C) = 0 := by
  exact Finset.sum_eq_zero (fun C _ => Empty.elim C)

 theorem gramCompleteOffcoreUnitWeight_sum_succ (n d m : ℕ) :
    (∑ C : GramCompleteOffcoreUnit (n+1),gramCompleteOffcoreUnitWeight d m (n+1) C) =
      (2*(m : ℝ)*(d : ℝ)⁻¹^2)*gramSampleAttachmentCoefficient n d m := by
  change (∑ C : Equiv.Perm (Fin 2) × GramRootedLeadingWord n,
    ((m : ℝ)*(d : ℝ)⁻¹^2)*gramRootedLeadingWordWeight d m n C.2) = _
  rw [Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,show Nat.factorial 2 = 2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  rw [gramRootedLeadingWordWeight_sum]
  ring

 theorem gramCompleteOffcoreUnitWeight_sum_eq_scaled_MP (n : ℕ) {d m : ℕ} {γ : ℝ}
    (hd : 1 < d) (hm : 0 < m) (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    (∑ C : GramCompleteOffcoreUnit (n+1),gramCompleteOffcoreUnitWeight d m (n+1) C) =
      γ*(gramFiniteFeatureScale d)^n*ncMPMoment (gramFiniteFeatureAspect d m) n := by
  rw [gramCompleteOffcoreUnitWeight_sum_succ,gramSampleAttachmentCoefficient_eq_ncMPMoment n hd hm]
  have hγ : 2*(m : ℝ)*(d : ℝ)⁻¹^2 = γ := by
    simpa only [div_pow,div_eq_mul_inv,inv_pow,mul_assoc] using hcal
  rw [hγ]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
