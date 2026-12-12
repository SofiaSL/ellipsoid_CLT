import graph.offdiag.graph_terminal_decay
import graph.offdiag.gram.trace.wick
import graph.offdiag.gram.actual.local_strip_detector
import Mathlib.Data.Fintype.Vector
import Mathlib.RingTheory.PowerSeries.PiTopology
import graph.offdiag.gram.source.gap_corner_rebuild
import graph.offdiag.gram.whole.sample_unit_weight

/-!
# Target aligned sample unit

This module collects the following parts, each in its own section:

- `mean`: The exact first moment of the actual offdiagonal feature Gram
- `orientation_stream_resummation`: Signed resummation of the genuine two-orientation words
- `target_aligned_sample_unit`: The literal leading word of an incoming core-block unit
-/

/-! ## `mean` -/

section

/-! # The exact first moment of the actual offdiagonal feature Gram

The diagonal omission contributes its genuine finite correction1/d.
The computation uses the proved original-coordinate covariance rather than
an assumed isotropic random-feature model.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

private theorem offdiagFeature_entry_isPolyFn (i : Fin m) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => offdiagFeature v i a b) := by
  by_cases hab : a=b
  · simpa [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,hab] using
      (IsPolyFn.const (d := d) (m := m) (0 : ℝ))
  · simpa [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,Matrix.vecMulVec_apply,hab] using
      (IsPolyFn.coord i a).mul (IsPolyFn.coord i b)

private theorem pair_support_same_coordinates_iff (i j : Fin m) (a b : Fin d) :
    ({(i,a),(i,b)} : Finset (Fin m×Fin d))={(j,a),(j,b)} ↔ i=j := by
  constructor
  · intro h
    have hh : (i,a)∈({(j,a),(j,b)} : Finset (Fin m×Fin d)) := by rw [←h];simp
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hh
    rcases hh with ⟨hij,_⟩|⟨hij,_⟩ <;> exact hij
  · intro h
    subst j
    rfl

/-- Exact covariance of two actual features at the same pair of positions. -/
theorem integral_offdiagFeature_same_positions (i j : Fin m) (a b : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,offdiagFeature v i a b*offdiagFeature v j a b
      ∂gaussianSample d m)=
      if i=j then (if a=b then 0 else (1/(d : ℝ))^2) else 0 := by
  by_cases hab : a=b
  · simp [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,hab]
  · simpa only [pair_support_same_coordinates_iff,ite_eq_right hab] using
      integral_offdiagFeature_entries_mul i j a b a b hab hab

/-- The actual sample Gram has mean (1-1/d)Id, not exactly Id. -/
theorem integral_offdiagGram_entry (hd : d≠0) (i j : Fin m) :
    (∫ v : Fin m → Fin d → ℝ,offdiagGram v i j ∂gaussianSample d m)=
      if i=j then 1-1/(d : ℝ) else 0 := by
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have hint (a b : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ =>
      offdiagFeature v i a b*offdiagFeature v j a b) (gaussianSample d m) :=
    ((offdiagFeature_entry_isPolyFn i a b).mul (offdiagFeature_entry_isPolyFn j a b)).integrable
  have houter (a : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ =>
      ∑ b,offdiagFeature v i a b*offdiagFeature v j a b) (gaussianSample d m) :=
    integrable_finsetSum _ (fun b _ => hint a b)
  have heq : (fun v : Fin m → Fin d → ℝ => offdiagGram v i j)=
      fun v => ∑ a,∑ b,offdiagFeature v i a b*offdiagFeature v j a b := by
    funext v
    simp only [offdiagGram,Matrix.of_apply,frobInner_eq_sum]
  rw [heq,integral_finsetSum _ (fun a _ => houter a)]
  simp_rw [integral_finsetSum _ (fun b _ => hint _ b),integral_offdiagFeature_same_positions]
  by_cases hij : i=j
  · simp only [ite_eq_left hij]
    have hs (a : Fin d) :
        (∑ b : Fin d,if a=b then (0 : ℝ) else (1/(d : ℝ))^2)=
          ((d : ℝ)-1)*(1/(d : ℝ))^2 := by
      have he (b : Fin d) : (if a=b then (0 : ℝ) else (1/(d : ℝ))^2)=
          (1/(d : ℝ))^2-(if a=b then (1/(d : ℝ))^2 else 0) := by
        by_cases h : a=b <;> simp [h]
      simp_rw [he]
      rw [Finset.sum_sub_distrib]
      simp
      ring
    simp_rw [hs]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hdR]
  · simp [hij]

/-- The first raw Wick moment has the genuine matrix-dimension factor m. -/
theorem offdiagGramTraceWickMoment_one (hd : d≠0) :
    offdiagGramTraceWickMoment 1 d m=(m : ℝ)*(1-1/(d : ℝ)) := by
  rw [←integral_offdiagGram_trace_pow_eq]
  simp only [pow_one,Matrix.trace,Matrix.diag]
  rw [integral_finsetSum _ (fun i _ => (offdiagGram_isPolyFn i i).integrable)]
  simp only [integral_offdiagGram_entry hd,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `orientation_stream_resummation` -/

section

/-! # Signed resummation of the genuine two-orientation words

There are exactly two original orientation symbols per inserted unit.
The whole unbounded stream is summed in coefficient topology before any
absolute value is taken. A single orientation has half the physical unit
weight, so the genuine word sum gives the clean/dirty resolvent exactly.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramOrientationWord (r : ℕ):=List.Vector (Equiv.Perm (Fin 2)) r

theorem gramOrientationWord_card (r : ℕ) :
    Fintype.card (GramOrientationWord r)=2^r:=by
  rw [Fintype.card_congr (Equiv.vectorEquivFin (Equiv.Perm (Fin 2)) r),
    Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  norm_num

theorem gramOrientationWord_weight_sum (r : ℕ) (w : ℝ) (T : PowerSeries ℝ) :
    (∑_u : GramOrientationWord r,(PowerSeries.C (w/2)*T)^r)=
      (PowerSeries.C w*T)^r:=by
  rw [Finset.sum_const,Finset.card_univ,gramOrientationWord_card,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
  congr 1
  have h : (2 : PowerSeries ℝ)*PowerSeries.C (w/2)=PowerSeries.C w:=by
    change PowerSeries.C (2 : ℝ)*PowerSeries.C (w/2)=PowerSeries.C w
    rw [←map_mul]
    congr 1
    ring
  rw [←mul_assoc,h]

theorem gramOrientationStream_hasSum (w : ℝ) (T : PowerSeries ℝ)
    (hT : PowerSeries.constantCoeff T=0) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,(PowerSeries.C (w/2)*T)^r)
      ((1-PowerSeries.C w*T)⁻¹):=by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C w*T)=0:=by
    rw [map_mul,hT,mul_zero]
  have h1 : PowerSeries.constantCoeff (1-PowerSeries.C w*T)≠0:=by
    rw [map_sub,map_one,h0,sub_zero]
    exact one_ne_zero
  have hsum:=PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
  have hv : (∑'r : ℕ,(PowerSeries.C w*T)^r)=(1-PowerSeries.C w*T)⁻¹:=
    (PowerSeries.eq_inv_iff_mul_eq_one h1).mpr
      (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0)
  simpa only [gramOrientationWord_weight_sum,hv] using hsum.hasSum

/-- A whole clean stream, retaining both genuine orientations and both
independent source gaps at every original insertion. -/
theorem gramCleanOrientationStream_hasSum (d m : ℕ) (γ : ℝ) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,
      (PowerSeries.C (gramFiniteFeatureScale d*γ/2)*
        (PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2))^r)
      ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
        (gramIndependentGapWeightSeries d m)^2)⁻¹):=by
  have h:=gramOrientationStream_hasSum (gramFiniteFeatureScale d*γ)
    (PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2) (by simp)
  simpa only [mul_assoc] using h

/-- A whole dirty stream is resummed before taking its absolute value. -/
theorem gramDirtyOrientationStream_hasSum (d m : ℕ) (γ : ℝ) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,
      (PowerSeries.C (γ/2)*(PowerSeries.X*gramLocalTreeWeightSeries d m))^r)
      ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹):=by
  have h:=gramOrientationStream_hasSum γ
    (PowerSeries.X*gramLocalTreeWeightSeries d m) (by simp)
  simpa only [mul_assoc] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `target_aligned_sample_unit` -/

section

/-! # The literal leading word of an incoming core-block unit

The last original edge, seen from its offcore target sample, lies on the
core side of the bridge. Hence that whole bridge interval ends at k, and
its complement begins at the supplied original sample position. Its
first outgoing nonremoved edge is the same actual core block. The empty
leading word is included.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- An actual incoming B edge aligns the whole offcore-sample M word at
its literal original start. No positive M length is assumed. -/
theorem exists_gramTargetAlignedWholeSampleInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    ∃ I : GramWholeOffcoreSampleInterval p hk a B,I.start=a := by
  classical
  obtain ⟨α,β,hαβ,hβk,hα,_,hrange⟩ :=
    exists_gramSampleBridgeWholeEdgeInterval p W hk a (.inr B) hSB hbridge
  have hlast : GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) (.inr B)
      (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1)))) := by
    rw [hin]
    exact SimpleGraph.Reachable.refl _
  have hlastRange := (hrange ⟨k-1,by omega⟩).mp hlast
  change α≤ k-1 ∧ k-1<β at hlastRange
  have hβ : β=k := by omega
  subst β
  have hαk : α< k := by omega
  have hswap : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inr B,Sum.inl (Quotient.mk p.sample a)) := by
    simpa only [Sym2.eq_swap] using hbridge
  refine ⟨⟨α,hαk,a,?_,p.sample.refl a,hα⟩,rfl⟩
  apply Finset.ext
  intro e
  obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
  have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
  rw [mem_gramIntrinsicFarEdges_iff_blockOfEdge p W,
    gramIntrinsicFar_swap_iff_not p hk (.inr B) (.inl (Quotient.mk p.sample a)) hswap]
  have hr := hrange t
  rw [ht'] at hr
  rw [hr]
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi0 : gramChronologicalEdgeAt hk a i.val=e := hi
    have hit : i.val< k := by have := i.isLt;omega
    have heq : (⟨i.val,hit⟩ : Fin k)=t :=
      gramChronologicalEdgeAt_injective hk a (hi0.trans ht'.symm)
    have hv : i.val=t.val := congrArg (fun q : Fin k => q.val) heq
    have hiLt := i.isLt
    omega
  · intro he
    have htα : t.val<α := by have := t.isLt;omega
    exact Finset.mem_image.mpr ⟨⟨t.val,htα⟩,Finset.mem_univ _,ht'⟩

noncomputable def gramTargetAlignedWholeSampleInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    GramWholeOffcoreSampleInterval p hk a B :=
  Classical.choose (exists_gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin)

@[simp] theorem gramTargetAlignedWholeSampleInterval_start {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr B))
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (k-1))=B) :
    (gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin).start=a :=
  Classical.choose_spec (exists_gramTargetAlignedWholeSampleInterval p W hk a B hSB hbridge hin)

/-- The first original edge after all branches is the actual retained B
edge, including a unit with no branches. -/
theorem GramWholeOffcoreSampleInterval.outgoing_block_of_aligned {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hB : GramIntrinsicBridgeCore p (.inr B))
    (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (I : GramWholeOffcoreSampleInterval p hk a B) (hstart : I.start=a) :
    gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a I.length)=B := by
  let e := gramChronologicalEdgeAt hk a I.length
  have hnot : e∉gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a)) := by
    intro he
    rw [←I.edges_eq] at he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi0 : gramChronologicalEdgeAt hk a i.val=e := by
      change gramChronologicalEdgeAt hk I.start i.val=e at hi
      simpa only [hstart] using hi
    have heq : (⟨i.val,by have := i.isLt;have := I.length_lt;omega⟩ : Fin k)=
        ⟨I.length,I.length_lt⟩ := gramChronologicalEdgeAt_injective hk a hi0
    have hv : i.val=I.length := congrArg (fun q : Fin k => q.val) heq
    have hiLt := i.isLt
    omega
  have hclose : Quotient.mk p.sample e=Quotient.mk p.sample a := by
    apply Quotient.sound
    simpa only [hstart] using I.closes
  have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a))
      (.inr (gramIntrinsicDamagedBlockOfEdge p e)) := by
    have h := gramSourceAlignedAttachment_source_adj p e
    rw [hclose] at h
    exact h
  rcases gramIntrinsicFar_full_neighbor p hk (.inr B) (.inl (Quotient.mk p.sample a))
    hSB.symm hB hS _ _ (SimpleGraph.Reachable.refl _) hadj with hf|he
  · exact False.elim (hnot ((mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ e).mpr hf))
  · exact Sum.inr.inj he

end EllipsoidFitting.Graph.CompressedLiftGram

end
