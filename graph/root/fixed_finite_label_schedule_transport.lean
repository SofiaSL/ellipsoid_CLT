import graph.vertical.root.pair.survival
import graph.offdiag.gram.labeled.segment_representatives

/-!
# Fixed finite label schedule transport

This module collects the following parts, each in its own section:

- `pair_source_exclusion`: Exact signed source-column correction of the root norm factor
- `fixed_finite_label_schedule_transport`: Least-label schedules commute with genuine root-fixed transport
-/

/-! ## `pair_source_exclusion` -/

section

/-! # Exact signed source-column correction of the root norm factor

The common sample-norm factor is independent of the source labels. The
remaining terms retain each genuine original source-column sum and both
finite exclusion corrections. No absolute source-label sum is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick

noncomputable def rootPairUnrestrictedFactor {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ a, x a^2)^2-(∑ a, x a^4)-(d : ℝ)*((d : ℝ)-1)/(d : ℝ)^2

noncomputable def rootPairSourceExclusion {n d : ℕ} (x : Fin d → ℝ)
    (c : Fin n ↪ Fin d) : ℝ :=
  -2*(∑ a, x a^2)*(∑ u, x (c u)^2)+(∑ u, x (c u)^2)^2+
    (∑ u, x (c u)^4)+(2*(d : ℝ)*(n : ℝ)-(n : ℝ)^2-(n : ℝ))/(d : ℝ)^2

 theorem sum_complement_embedding_add {n d : ℕ} (c : Fin n ↪ Fin d) (F : Fin d → ℝ) :
    (∑ a : ↥(Set.range c)ᶜ, F a.val)+(∑ u, F (c u))=∑ a, F a := by
  have h := Equiv.sum_comp (embeddingDomainSplit c) F
  rw [Fintype.sum_sum_type] at h
  change (∑ u, F (c u))+(∑ a : ↥(Set.range c)ᶜ, F a.val)=_ at h
  linarith

 theorem rootPairComplementFactor_eq_unrestricted_add_source {n d : ℕ}
    (x : Fin d → ℝ) (c : Fin n ↪ Fin d) :
    rootPairComplementFactor x c = rootPairUnrestrictedFactor x + rootPairSourceExclusion x c := by
  have h2 := sum_complement_embedding_add c (fun a => x a^2)
  have h4 := sum_complement_embedding_add c (fun a => x a^4)
  have hnd : n ≤ d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding c
  unfold rootPairComplementFactor rootPairUnrestrictedFactor rootPairSourceExclusion
  rw [Nat.cast_sub hnd,
    show (∑ a : ↥(Set.range c)ᶜ, x a.val^2)=(∑ a, x a^2)-(∑ u, x (c u)^2) by linarith,
    show (∑ a : ↥(Set.range c)ᶜ, x a.val^4)=(∑ a, x a^4)-(∑ u, x (c u)^4) by linarith]
  ring

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `fixed_finite_label_schedule_transport` -/

section

/-! # Least-label schedules commute with genuine root-fixed transport

The tag-label cardinality is allowed to be expressed by the actual
Nat.card on both sides. Its cast transports every label and retains the
numerical minimum of each true segment. No new scheduling choice is made.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {T U C D : Type*} [Finite T] [Finite U]

/-- The same original tag has the same numerical label after transport. -/
theorem rootFixedFiniteLabelsTransport_inverse_val (et : T≃U) (z : T)
    (e : RootFixedFiniteLabels T z) (a : T) :
    ((rootFixedFiniteLabelsTransport et z e).val.symm (et a)).val=(e.val.symm a).val := by
  have he : (rootFixedFiniteLabelsTransport et z e).val
      ((finCongr (Nat.card_congr et)) (e.val.symm a))=et a := by
    change et (e.val ((finCongr (Nat.card_congr et)).symm
      ((finCongr (Nat.card_congr et)) (e.val.symm a))))=et a
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  have hi:=congrArg (rootFixedFiniteLabelsTransport et z e).val.symm he
  rw [Equiv.symm_apply_apply] at hi
  exact (congrArg Fin.val hi).symm

omit [Finite T] in
private theorem finiteLabelSegmentFirst_finCongr {N M : ℕ} (h : N=M)
    (e : Fin N≃T) (s : T→ C) (hs : Function.Surjective s) (c : C) :
    (finiteLabelSegmentFirst ((finCongr h).symm.trans e) s hs c).val=
      (finiteLabelSegmentFirst e s hs c).val := by
  cases h
  rfl

/-- The least original label is invariant under the actual equivalences
of tag sets and their segment sets, including the literal Nat.card casts. -/
theorem rootFixedFiniteLabels_segment_first_transport (et : T≃U) (ec : C≃D)
    (z : T) (e : RootFixedFiniteLabels T z) (s : T→ C) (t : U→ D)
    (hs : Function.Surjective s) (hnat : ∀ a,t (et a)=ec (s a)) (c : C) :
    (finiteLabelSegmentFirst (rootFixedFiniteLabelsTransport et z e).val t
      (fun d=>by obtain ⟨a,ha⟩:=hs (ec.symm d);exact ⟨et a,by rw [hnat,ha,ec.apply_symm_apply]⟩)
      (ec c)).val=(finiteLabelSegmentFirst e.val s hs c).val := by
  have he : (rootFixedFiniteLabelsTransport et z e).val=
      (finCongr (Nat.card_congr et)).symm.trans (e.val.trans et) := by
    apply Equiv.ext
    intro i
    rfl
  rw [he]
  let ht : Function.Surjective t:=fun d=>by
    obtain ⟨a,ha⟩:=hs (ec.symm d)
    exact ⟨et a,by rw [hnat,ha,ec.apply_symm_apply]⟩
  exact (finiteLabelSegmentFirst_finCongr (T:=U) (Nat.card_congr et)
    (e.val.trans et) t ht (ec c)).trans
      (congrArg Fin.val (finiteLabelSegmentFirst_transport e.val et ec s t hs hnat c))

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
