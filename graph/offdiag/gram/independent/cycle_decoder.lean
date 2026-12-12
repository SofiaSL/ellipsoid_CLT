import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.physical_boundary_mates
import graph.offdiag.gram.bare.cycle_family_weight
import graph.offdiag.gram.independent.cycle_detector

/-!
# Cycle decoder

This module collects the following parts, each in its own section:

- `gap_uncons`: The genuine first-unit decomposition of an independent gap record
- `cycle_decoder`: Concrete original-word reconstruction of every independent cycle code
-/

/-! ## `gap_uncons` -/

section

/-! # The genuine first-unit decomposition of an independent gap record

A positive chronological unit-list has its actual first complete unit and
its shorter list tail. The final rooted word is retained, with only
length transports. No assertion about a graph decoder is used here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem gapUncons_list_trans {r s t : ℕ} (h : r=s) (g : s=t)
    (L : GramOrderedOffcoreUnitList r) :
    gramOrderedUnitListLengthEquiv g (gramOrderedUnitListLengthEquiv h L)=
      gramOrderedUnitListLengthEquiv (h.trans g) L := by
  cases h
  cases g
  rfl

private theorem gapUncons_list_refl {r : ℕ} (h : r=r)
    (L : GramOrderedOffcoreUnitList r) : gramOrderedUnitListLengthEquiv h L=L := by
  rfl

private theorem gapUncons_word_trans {r s t : ℕ} (h : r=s) (g : s=t)
    (P : GramRootedLeadingWord r) :
    gramRootedLeadingWordLengthEquiv g (gramRootedLeadingWordLengthEquiv h P)=
      gramRootedLeadingWordLengthEquiv (h.trans g) P := by
  cases h
  cases g
  rfl

private theorem gapUncons_word_refl {r : ℕ} (h : r=r)
    (P : GramRootedLeadingWord r) : gramRootedLeadingWordLengthEquiv h P=P := by
  rfl

/-- The actual successor-list equivalence supplies the head unit. -/
theorem exists_gramOrderedUnitListPrepend {r : ℕ}
    (L : GramOrderedOffcoreUnitList r) (hr : 0< r) :
    ∃ h a : ℕ,∃ hlen : (h+a)+1=r,
      ∃ U : GramCompleteOffcoreUnit (h+1),∃ T : GramOrderedOffcoreUnitList a,
        Equiv.cast (congrArg GramOrderedOffcoreUnitList hlen)
          (gramOrderedUnitListPrepend h a U T)=L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  generalize he : gramOrderedUnitListSuccEquiv s L=A
  rcases A with ⟨⟨h,hh⟩,U,T⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hh)
  subst s
  let T' : GramOrderedOffcoreUnitList a :=
    gramOrderedUnitListLengthEquiv (by omega : h+a-h=a) T
  have htail : gramOrderedUnitListLengthEquiv (by omega : a=h+a-h) T'=T := by
    dsimp only [T']
    rw [gapUncons_list_trans,gapUncons_list_refl]
  refine ⟨h,a,rfl,U,T',?_⟩
  have hi := congrArg (gramOrderedUnitListSuccEquiv (h+a)).symm he
  rw [Equiv.symm_apply_apply] at hi
  change (gramOrderedUnitListSuccEquiv (h+a)).symm
    ⟨⟨h,by omega⟩,U,gramOrderedUnitListLengthEquiv (by omega : a=h+a-h) T'⟩=L
  rw [htail]
  exact hi.symm

private theorem gapUncons_cast_mk {n m : ℕ} (hlen : n=m)
    (r : ℕ) (hr : r< n+1) (L : GramOrderedOffcoreUnitList r)
    (P : GramRootedLeadingWord (n-r)) :
    Equiv.cast (congrArg GramIndependentGapDecoration hlen)
      (⟨⟨r,hr⟩,L,P⟩ : GramIndependentGapDecoration n)=
      (⟨⟨r,by omega⟩,L,
        gramRootedLeadingWordLengthEquiv (congrArg (fun z : ℕ=>z-r) hlen) P⟩ :
        GramIndependentGapDecoration m) := by
  cases hlen
  rfl

/-- Positive unit-list length in a genuine independent gap record is
exactly one prepended complete unit followed by a shorter gap record. -/
theorem exists_gramIndependentGapPrepend {n : ℕ}
    (C : GramIndependentGapDecoration n) (hC : 0< C.1.val) :
    ∃ h t : ℕ,∃ hlen : (h+t)+1=n,
      ∃ U : GramCompleteOffcoreUnit (h+1),∃ D : GramIndependentGapDecoration t,
        C=Equiv.cast (congrArg GramIndependentGapDecoration hlen)
          (gramIndependentGapPrepend h t U D) := by
  rcases C with ⟨⟨r,hr⟩,L,P⟩
  obtain ⟨h,a,hlen,U,T,hL⟩ := exists_gramOrderedUnitListPrepend L hC
  change (h+a)+1=r at hlen
  subst r
  simp only [Equiv.cast_refl,Equiv.refl_apply] at hL
  subst L
  let t := n-(h+1)
  have ht : (h+t)+1=n := by dsimp only [t];omega
  have hat : a< t+1 := by dsimp only [t];omega
  have hword : n-((h+a)+1)=t-a := by dsimp only [t];omega
  let D : GramIndependentGapDecoration t :=
    ⟨⟨a,hat⟩,T,gramRootedLeadingWordLengthEquiv hword P⟩
  refine ⟨h,t,ht,U,D,?_⟩
  change (⟨⟨(h+a)+1,hr⟩,gramOrderedUnitListPrepend h a U T,P⟩ :
      GramIndependentGapDecoration n)=_
  dsimp only [gramIndependentGapPrepend,D]
  rw [gapUncons_cast_mk ht]
  apply congrArg (fun X : GramOrderedOffcoreUnitList ((h+a)+1) ×
      GramRootedLeadingWord (n-((h+a)+1)) =>
        (⟨⟨(h+a)+1,hr⟩,X⟩ : GramIndependentGapDecoration n))
  apply Prod.ext
  · rfl
  · rw [gapUncons_word_trans,gapUncons_word_trans,gapUncons_word_refl]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_decoder` -/

section

/-! # Concrete original-word reconstruction of every independent cycle code

Every bare orientation and chronological gap array produces an actual
proper generated minimum of precisely the stated trace length and actual
deficit two. Its normalized finite weight is exactly the independent code
weight. Consequently the whole signed coefficient identity applies to the
sum over these concrete codes. Identifying this code sum with the actual
rooted original-family trace still requires the geometric inverse.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramIndependentCycleDecode (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) : GramMinimalConfiguration (2*ell+n) :=
  gramOrderedGapArrayInsert (2*ell) n (by omega) le_rfl C.2
    (gramMinimalConfigurationLengthEquiv (by omega : ell+ell=2*ell)
      (gramBareCycleConfigurationOfOrientation ell hell C.1).val)

 theorem gramIndependentCycleDecode_deficit (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) :
    gramDimensionDeficit (gramIndependentCycleDecode ell n hell C).1=2 := by
  rw [gramIndependentCycleDecode,gramOrderedGapArrayInsert_deficit,
    gramMinimalConfigurationLengthEquiv_deficit]
  exact gramBareCyclePattern_deficit ell (by omega) C.1

 theorem gramIndependentCycleDecode_weight (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) (d m : ℕ) :
    gramMinimalColorWeight (gramIndependentCycleDecode ell n hell C) d m =
      gramIndependentDecoratedCycleWeight ell n d m C := by
  rw [gramIndependentCycleDecode,gramOrderedGapArrayInsert_weight,
    gramMinimalConfigurationLengthEquiv_weight,gramMinimalColorWeight_eq_generated]
  change gramIndependentGapArrayWeight d m (2*ell) n C.2 *
      gramGeneratedColorWeight (gramBareCycleRawPairing ell C.1) d m = _
  unfold gramIndependentDecoratedCycleWeight
  ring

 theorem gramIndependentCycleDecode_weight_sum (ell n : ℕ) (hell : 2≤ ell)
    (d m : ℕ) :
    (∑ C : GramIndependentDecoratedCycle ell n,
      gramMinimalColorWeight (gramIndependentCycleDecode ell n hell C) d m) =
      PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) := by
  simp_rw [gramIndependentCycleDecode_weight]
  symm
  rw [gramIndependentCycleWeightSeries,PowerSeries.coeff_C_mul,mul_pow,
    PowerSeries.coeff_X_pow_mul,←gramIndependentGapArrayCoefficient_eq_coeff_pow]
  unfold gramIndependentDecoratedCycleWeight gramIndependentGapArrayCoefficient
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]


 theorem gramIndependentCycleDecode_signed_weight_sum (ell n : ℕ) (hell : 2≤ ell)
    (d m : ℕ) (f : ℤ→ℝ) :
    (∑ C : GramIndependentDecoratedCycle ell n,
      f (gramDimensionDeficit (gramIndependentCycleDecode ell n hell C).1)*
        gramMinimalColorWeight (gramIndependentCycleDecode ell n hell C) d m) =
      f 2 * ∑ C : GramIndependentDecoratedCycle ell n,
        gramIndependentDecoratedCycleWeight ell n d m C := by
  simp_rw [gramIndependentCycleDecode_deficit,gramIndependentCycleDecode_weight]
  rw [Finset.mul_sum]

end EllipsoidFitting.Graph.CompressedLiftGram

end
