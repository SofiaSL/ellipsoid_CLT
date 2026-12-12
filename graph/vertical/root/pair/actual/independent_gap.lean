import graph.vertical.root.pair.singleton.circle_selfmates
import graph.vertical.root.pair.singleton.unified_flags
import graph.vertical.root.pair.native.reduced_resources
import graph.finite.native
import graph.finite.singleton_forest_transform
import graph.mp.series_coefficient_support
import graph.finite.allocation_composition_count

/-!
# Independent gap

This module collects the following parts, each in its own section:

- `independent_gap_transform`: Complete actual Fin3 leading/singleton signed transform. Every source factor, original label and trace port is retained. The final residual has the same ALL-copy NoLeading predicate and all actual fre
- `independent_gap_moment`: The genuine full root-pair Gaussian polynomial trace after the complete signed leading and free-row singleton sums. All three source sectors and original trace gluing remain in the literal residual fa
-/

/-! ## `independent_gap_transform` -/

section

/-! Complete actual Fin3 leading/singleton signed transform. Every source
factor, original label and trace port is retained. The final residual
has the same ALL-copy NoLeading predicate and all actual free singleton
flags exhausted. It is not identified with an older reduced grammar. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ActualIndependentGap
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
open SingletonStrip FreeInterval
open CompressedLiftGram.SchurSourcePhysical.Stationary
variable {B : Type} [Fintype B] {d m : ℕ}

abbrev NoLeadingWords (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (d m : ℕ) (l : B→ℕ):={X : Word τ k next d m l //NoLeadingWord τ k next X}
noncomputable local instance allNoLeadingFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (l : B→ℕ) : Fintype (NoLeadingWords τ k next d m l):=Fintype.ofFinite _
noncomputable local instance allNativeResidualFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (l : B→ℕ) : Fintype (NativeResidualWords τ k next d m l):=Fintype.ofFinite _
noncomputable local instance reducedNoLeadingFintype (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (b : B) (n : ℕ) :
    Fintype (NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n):=Fintype.ofFinite _

noncomputable def noLeadingFreeSignedMass (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (d m : ℕ) (R : Finset B) (l : B→ℕ) (w : OriginalData τ d m→ℝ) : ℝ:=
  ∑X : NoLeadingWords τ k next d m l,noFreeIndicator τ k next R X.val*
    (w (originalData τ k next X.val)*(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l))

omit [Fintype B] in
private theorem setLength_value (l : B→ℕ) (b : B) : setLength l b (l b)=l:=by
  funext c
  by_cases hc : c=b
  · subst c;simp only [setLength_same]
  · exact setLength_other l b c (l b) hc

theorem selectedMass_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (w : OriginalData τ d m→ℝ) (R : Finset B) (n : ℕ) :
    selectedNoLeadingSignedMass (m:=m) τ k l next b w R n=
      noLeadingFreeSignedMass τ k next d m R (setLength l b n) w:=rfl

theorem selectedReducedMass_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (w : OriginalData τ d m→ℝ) (R : Finset B) (n : ℕ) :
    selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R n=
      noLeadingFreeSignedMass τ k next d m (insert b R) (setLength l b n) w:=by
  let P : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n→ Prop:=
    fun Y=>NoLaterSingleton τ k l next b Y.val
  let E : NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n≃
      {Y : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n //P Y}:={
    toFun:=fun X=>⟨⟨X.val.val,X.property⟩,X.val.property⟩
    invFun:=fun Y=>⟨⟨Y.val.val,Y.property⟩,Y.val.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  let weight (Y : WordAt τ k l next b n (d:=d) (m:=m)):=
    w (originalData τ k next Y)*(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ (setLength l b n))
  let f (Y : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n):=
    noFreeIndicator τ k next (insert b R) Y.val*weight Y.val
  let h (Y : {Y : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n //P Y}):=
    noFreeIndicator τ k next R Y.val.val*weight Y.val.val
  have he:=E.sum_comp h
  change selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R n=∑Y,h Y at he
  have hs : (∑Y : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n,f Y)=∑Y,h Y:=by
    apply Finset.sum_congr_set {Y | P Y} f h
    · intro Y hY
      have hi : NoFreeOn τ k next (insert b R) Y.val↔NoFreeOn τ k next R Y.val:=by
        rw [noFreeOn_insert τ k l next b Y.val R]
        exact and_iff_right hY
      simp only [f,h,noFreeIndicator,hi]
    · intro Y hY
      have hi : ¬NoFreeOn τ k next (insert b R) Y.val:=
        fun hh=>hY ((noFreeOn_insert τ k l next b Y.val R).mp hh).1
      simp only [f,noFreeIndicator,ite_eq_right hi,zero_mul]
  exact he.trans hs.symm

theorem noLeadingFreeSignedMass_geometric_step (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (R : Finset B) (b : B) (hb : b∉R) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    noLeadingFreeSignedMass τ k next d m R l w=
      nativeForestTransform (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) b
        (fun L=>noLeadingFreeSignedMass τ k next d m (insert b R) L w) l:=by
  have he:=selectedNoLeadingSignedMass_binomial τ k l next b w R hb (l b)
  rw [selectedMass_eq,setLength_value] at he
  simp_rw [selectedReducedMass_eq] at he
  rw [nativeForestTransform_geometric_eq_binomial]
  exact he

theorem noLeadingFreeSignedMass_geometric_iterate (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (bs : List B) (hn : bs.Nodup) (R : Finset B)
    (hs : ∀b ∈ bs,b∉R) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    noLeadingFreeSignedMass τ k next d m R l w=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>noLeadingFreeSignedMass τ k next d m (R∪bs.toFinset) L w) l:=by
  induction bs generalizing R l with
  | nil=>simp only [List.toFinset_nil,Finset.union_empty,nativeForestIterate]
  | cons b bs ih=>
    have hnod:=List.nodup_cons.mp hn
    have hb : b∉R:=hs b (by simp)
    have ht : ∀c ∈ bs,c∉insert b R:=by
      intro c hc hci
      rcases Finset.mem_insert.mp hci with hcb|hcr
      · subst c;exact hnod.1 hc
      · exact hs c (by simp [hc]) hcr
    have hset : insert b R∪bs.toFinset=R∪(b::bs).toFinset:=by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [noLeadingFreeSignedMass_geometric_step τ k next R b hb l w]
    change nativeForestTransform _ b _ l=nativeForestTransform _ b _ l
    unfold nativeForestTransform
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simpa only [hset] using ih hnod.2 (insert b R) ht (setLength l b q)

theorem noLeadingFreeSignedMass_empty_eq_nativeResidual (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    noLeadingFreeSignedMass τ k next d m ∅ l w=nativeResidualSignedMass τ k next d m l w:=by
  let E : NoLeadingWords τ k next d m l≃NativeResidualWords τ k next d m l:={
    toFun:=fun X=>⟨X.val,(noLeadingWord_iff_startLowerBound τ k next X.val).mp X.property⟩
    invFun:=fun X=>⟨X.val,(noLeadingWord_iff_startLowerBound τ k next X.val).mpr X.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have hi (Y : Word τ k next d m l) : noFreeIndicator τ k next ∅ Y=1:=by
    unfold noFreeIndicator
    apply ite_eq_left
    intro c hc
    exact (Finset.notMem_empty c hc).elim
  unfold noLeadingFreeSignedMass nativeResidualSignedMass
  simp only [hi,one_mul]
  rw [Finset.sum_mul]
  exact E.sum_comp (fun X=>w (originalData τ k next X.val)*
    (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l))

theorem nativeWordSignedMass_eq_independent_gap_forests (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (bs : List B) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ)
    (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    nativeWordSignedMass τ k next d m l w=
      nativeForestIterate (gramIndependentGapWeightSeries d m) bs
        (fun L=>noLeadingFreeSignedMass τ k next d m Finset.univ L w) l:=by
  have hs : (fun L=>nativeResidualSignedMass τ k next d m L w)=
      nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs
        (fun L=>noLeadingFreeSignedMass τ k next d m Finset.univ L w):=by
    funext L
    rw [←noLeadingFreeSignedMass_empty_eq_nativeResidual]
    have he:=noLeadingFreeSignedMass_geometric_iterate (d:=d) (m:=m) τ k next bs hn ∅
      (fun b _=>Finset.notMem_empty b) L w
    simpa only [hall,Finset.empty_union] using he
  calc
    _=nativeForestIterate (gramLocalTreeWeightSeries d m) bs
        (fun L=>nativeResidualSignedMass τ k next d m L w) l:=by
      rw [nativeWordSignedMass_eq_residual_sum,nativeForestIterate_full_expansion _ bs hn hall]
    _=nativeForestIterate (gramIndependentGapWeightSeries d m) bs
        (fun L=>noLeadingFreeSignedMass τ k next d m Finset.univ L w) l:=by
      rw [hs,nativeForestIterate_leading_singleton_comp d m bs hn]

theorem nativeWordSignedMass_eq_canonical_independent_gaps (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (l : B→ℕ) (w : OriginalData τ d m→ℝ) :
    nativeWordSignedMass τ k next d m l w=
      nativeForestIterate (gramIndependentGapWeightSeries d m) (Finset.univ : Finset B).toList
        (fun L=>noLeadingFreeSignedMass τ k next d m Finset.univ L w) l:=
  nativeWordSignedMass_eq_independent_gap_forests τ k next _ (Finset.nodup_toList _)
    (Finset.toList_toFinset _) l w

theorem actual_independent_gap_signed_polynomial_adjoint (τ : B→ FramedShape) (k : B→ Fin 3)
    (next : B→ B) (p : B→ Polynomial ℝ) (w : OriginalData τ d m→ℝ) :
    (∑l : (b : B)→ Fin ((p b).natDegree+1),(∏b,(p b).coeff (l b).val)*
      nativeWordSignedMass τ k next d m (fun b=>(l b).val) w)=
      ∑q : (b : B)→ Fin ((p b).natDegree+1),
        noLeadingFreeSignedMass τ k next d m Finset.univ (fun b=>(q b).val) w*
          ∏b,MPInverse.mpSeriesCoefficientFunctional (p b)
            (PowerSeries.X^(q b).val*gramIndependentGapWeightSeries d m^((q b).val+1)):=by
  simp_rw [nativeWordSignedMass_eq_canonical_independent_gaps]
  exact nativeForest_signed_polynomial_adjoint_canonical (gramIndependentGapWeightSeries d m) p
    (fun L=>noLeadingFreeSignedMass τ k next d m Finset.univ L w)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.ActualIndependentGap

end

/-! ## `independent_gap_moment` -/

section

/-! The genuine full root-pair Gaussian polynomial trace after the
complete signed leading and free-row singleton sums. All three source
sectors and original trace gluing remain in the literal residual family. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof
open ActualIndependentGap CompressedLiftGram MPInverse FiniteCoordinateAdjoint
namespace FreeInterval

theorem integral_rootPair_polynomial_responses_trace_eq_independent_gaps {K d m : ℕ}
    (τ : Fin K→ FramedShape) (p : Fin K→ℝ[X]) (hK : 0< K)
    (hrows : ∀b (a : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge a c=4) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑k : Fin K→ Fin 3,
        ∑q : (b : Fin K)→ Fin ((p b).natDegree+1),
          noLeadingFreeSignedMass τ k nextIndex d m Finset.univ
            (fun b=>(q b).val) (fun _=>1)*
              ∏b : Fin K,MPInverse.mpSeriesCoefficientFunctional (p b)
                (PowerSeries.X^(q b).val*
                  CompressedLiftGram.gramIndependentGapWeightSeries d m^((q b).val+1)):=by
  rw [integral_rootPair_polynomial_responses_trace_eq_native_words τ p hK hrows]
  apply Finset.sum_congr rfl
  intro k _
  convert actual_independent_gap_signed_polynomial_adjoint (d:=d) (m:=m) τ k nextIndex p (fun _=>1) using 1
  all_goals
    apply Finset.sum_congr
    · ext Z;simp
    · intro Z _;rfl

theorem integral_rootPair_polynomial_responses_trace_eq_common_box {K d m : ℕ}
    (τ : Fin K→ FramedShape) (p : Fin K→ℝ[X]) (hK : 0< K)
    (L : ℕ) (hL : ∀b,(p b).natDegree≤ L)
    (hrows : ∀b (a : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge a c=4) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑k : Fin K→ Fin 3,∑q : Fin K→ Fin (L+1),
        noLeadingFreeSignedMass τ k nextIndex d m Finset.univ
          (fun b=>(q b).val) (fun _=>1)*
            ∏b : Fin K,mpSeriesCoefficientFunctional (p b)
              (gramIndependentGapWeightSeries d m*
                (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val):=by
  rw [integral_rootPair_polynomial_responses_trace_eq_independent_gaps τ p hK hrows]
  apply Finset.sum_congr rfl
  intro k _
  let f : (Fin K→ Fin (L+1))→ℝ:=fun q=>
    noLeadingFreeSignedMass τ k nextIndex d m Finset.univ (fun b=>(q b).val) (fun _=>1)*
      ∏b : Fin K,mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val)
  have hz (q : Fin K→ Fin (L+1)) (hq : ∃b,(p b).natDegree<(q b).val) : f q=0:=by
    obtain ⟨b,hb⟩:=hq
    have hh:=mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p b)
      (gramIndependentGapWeightSeries d m) (q b).val hb
    have hp : (∏b : Fin K,mpSeriesCoefficientFunctional (p b) (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val))=0:=
      Finset.prod_eq_zero (Finset.mem_univ b) hh
    dsimp only [f]
    rw [hp,mul_zero]
  calc
    _=∑q : (b : Fin K)→ Fin ((p b).natDegree+1),
        f (finiteBoxEmbedding (fun b=>(p b).natDegree) L hL q):=by
      apply Finset.sum_congr rfl
      intro q _
      simp only [f,finiteBoxEmbedding]
      congr 1
      apply Finset.prod_congr rfl
      intro b _
      rw [independent_gap_mode_normal_form]
      rfl
    _=_:=by
      convert finiteBox_sum_eq_of_vanishing (fun b=>(p b).natDegree) L hL f hz using 1
      all_goals
        apply Finset.sum_congr
        · ext Z;simp
        · intro Z _;rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
