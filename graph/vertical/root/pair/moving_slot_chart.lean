import graph.vertical.root.pair.generated.trace_mass
import graph.pointed_label_gluing
import graph.vertical.root.pair.free.loop_identification

/-!
# Moving slot chart

This module collects the following parts, each in its own section:

- `power_entry_expansion`: The actual source response has the literal open Gram-walk expansion
- `power_trace_moment`: The genuine source response trace has its generated-class Wick mass
- `moving_slot_chart`: Original moving-slot row chart for the source-plus-Gram word
-/

/-! ## `power_entry_expansion` -/

section

/-! # The actual source response has the literal open Gram-walk expansion

Every source injection, moving output row, Gram coordinate pair and terminal
source anchor is retained. This includes zero response depth and imposes no
injectivity on the free walk. The formula is pointwise before expectation.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

abbrev SourcePathAssignment (τ : FramedShape) (n d m : ℕ) :=
  (Fin (τ.squares+1) ↪ Fin m) × (Fin (τ.interior+4) ↪ Fin d) ×
    (Fin (n+1) → Fin m) × (Fin n → Fin d × Fin d)

def SourcePathValid {τ : FramedShape} {n d m : ℕ} (x : SourcePathAssignment τ n d m) : Prop :=
  x.2.2.1 (Fin.last n)=x.1 0 ∧ ∀ e, (x.2.2.2 e).1≠(x.2.2.2 e).2

noncomputable def sourcePathProduct {τ : FramedShape} {n d m : ℕ}
    (v : Fin m → Fin d → ℝ) (x : SourcePathAssignment τ n d m) (i j : Fin d) : ℝ :=
  v (x.2.2.1 0) i*v (x.2.2.1 0) j*VerticalRootPairWick.rootPairScalar τ v x.1 x.2.1*
    gramTraceMonomial v (pathLabels x.2.2.1 x.2.2.2)

noncomputable def rootPairPowerResponse {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  offdiagLift v ((offdiagGram v^n)*ᵥVerticalRootPairWick.rootPairSampleWeight τ v)

 theorem rootPairPowerResponse_eq_aeval {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    rootPairPowerResponse τ v n=
      aeval (WrapTelescope.offdiagLiftConstraint v) (X^n : ℝ[X])
        (VerticalRepeatedRowSplit.rootPairRemainder τ v) := by
  rw [VerticalRootPairWick.rootPair_polynomial_response_eq_sample]
  simp only [map_pow,aeval_X,rootPairPowerResponse]

private theorem offdiagLift_entry {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) (i j : Fin d) :
    offdiagLift v w i j=if i=j then 0 else ∑ a, (v a i*v a j)*w a := by
  rw [offdiagLift_eq_sum]
  by_cases hij : i=j
  · simp [Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,hij]
  · simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem rootPairSampleWeight_apply {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    VerticalRootPairWick.rootPairSampleWeight τ v a=
      ∑ S : Fin (τ.squares+1) ↪ Fin m, ∑ C : Fin (τ.interior+4) ↪ Fin d,
        if a=S 0 then VerticalRootPairWick.rootPairScalar τ v S C else 0 := by
  simp only [VerticalRootPairWick.rootPairSampleWeight,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : a=S 0
  · simp [h]
  · simp [h]

private theorem gramPathWeight_eq_sum {d m n : ℕ} (v : Fin m → Fin d → ℝ)
    (A : Fin (n+1) → Fin m) :
    (∏ e : Fin n, offdiagGram v (A e.castSucc) (A e.succ))=
      ∑ D : Fin n → Fin d × Fin d,
        if ∀ e, (D e).1≠(D e).2 then gramTraceMonomial v (pathLabels A D) else 0 :=
  product_offdiagGram_entries v (fun e => (A e.castSucc,A e.succ))

/-- A genuine matrix response, with every free walk position explicit. -/
 theorem rootPairPowerResponse_entry_eq_assignments {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (n : ℕ) (i j : Fin d) :
    rootPairPowerResponse τ v n i j=
      ∑ x : SourcePathAssignment τ n d m,
        if i≠j ∧ SourcePathValid x then sourcePathProduct v x i j else 0 := by
  unfold rootPairPowerResponse
  rw [offdiagLift_entry]
  by_cases hij : i=j
  · simp only [hij,ite_true,ne_eq,not_true_eq_false,false_and,ite_false,Finset.sum_const_zero]
  · rw [ite_eq_right hij,←matrix_open_walk_sum (offdiagGram v)
      (fun a => v a i*v a j) (VerticalRootPairWick.rootPairSampleWeight τ v) n]
    simp_rw [rootPairSampleWeight_apply,Finset.mul_sum]
    simp only [SourcePathAssignment,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
    change (∑ C : Fin (τ.interior+4) ↪ Fin d,
      ∑ A : Fin (n+1) → Fin m,
        (v (A 0) i*v (A 0) j)*
          (∏ e : Fin n, offdiagGram v (A e.castSucc) (A e.succ))*
          (if A (Fin.last n)=S 0 then VerticalRootPairWick.rootPairScalar τ v S C else 0))=_
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro A _
    rw [gramPathWeight_eq_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    by_cases ha : A (Fin.last n)=S 0
    · by_cases hD : ∀ e, (D e).1≠(D e).2
      · have hv : i≠j ∧ SourcePathValid (S,C,A,D) := ⟨hij,ha,hD⟩
        rw [ite_eq_left hD,ite_eq_left ha,ite_eq_left hv]
        dsimp only [sourcePathProduct]
        ring
      · simp only [ha,hD,SourcePathValid,hij,ne_eq,not_false_eq_true,ite_true,
          and_false,ite_false,mul_zero,zero_mul]
    · simp only [ha,SourcePathValid,hij,ne_eq,not_false_eq_true,true_and,false_and,ite_false,
        mul_zero]

 theorem sourcePathProduct_eq_sectors {d m : ℕ} (τ : FramedShape) (n : ℕ)
    (v : Fin m → Fin d → ℝ) (x : SourcePathAssignment τ n d m) (i j : Fin d) :
    sourcePathProduct v x i j=
      ∑ k : Fin 3, VerticalRootPairWick.coefficient d k*
        termProduct τ k v x.1 x.2.1 (x.2.2.1 0) i j (pathLabels x.2.2.1 x.2.2.2) :=
  marked_gram_product_eq_sectors τ v x.1 x.2.1 (x.2.2.1 0) i j
    (pathLabels x.2.2.1 x.2.2.2)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `power_trace_moment` -/

section

/-! # The genuine source response trace has its generated-class Wick mass

This is an equality for the actual matrices, not for an independently
supplied response. The finite sum includes all three marked sectors and
all original Gram/source interactions at their common normalization.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof

noncomputable instance powerTraceRawPairingFintype {B : Type*} [Fintype B]
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) : Fintype (RawPairing τ k l) :=
  Fintype.ofFinite _

noncomputable def mixedTraceRawSourceEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (l : Fin K → ℕ) (d m : ℕ) :
    (TraceEndpoints K d × (∀ b, SourcePathAssignment (τ b) (l b) d m)) ≃
      MixedTraceRawLabels τ l d m where
  toFun y := ((fun b => (y.2 b).1),(fun b => (y.2 b).2.1),
    (fun b => (y.2 b).2.2.1),(fun b => (y.2 b).2.2.2),
    (fun b => (y.1 b).1),(fun b => (y.1 b).2))
  invFun x := ((fun b => (x.2.2.2.2.1 b,x.2.2.2.2.2 b)),
    (fun b => (x.1 b,x.2.1 b,x.2.2.1 b,x.2.2.2.1 b)))
  left_inv _ := rfl
  right_inv _ := rfl

 theorem mixedTraceRawSourceEquiv_valid {K d m : ℕ} (τ : Fin K → FramedShape)
    (l : Fin K → ℕ) (e : TraceEndpoints K d)
    (x : ∀ b, SourcePathAssignment (τ b) (l b) d m) :
    MixedTraceValid nextIndex (mixedTraceRawSourceEquiv τ l d m (e,x)) ↔
      CyclicTraceEndpoints e ∧ ∀ b, (e b).1≠(e b).2 ∧ SourcePathValid (x b) := by
  constructor
  · rintro ⟨ha,ht,hi,hD⟩
    exact ⟨ht,fun b => ⟨hi b,ha b,hD b⟩⟩
  · rintro ⟨ht,h⟩
    exact ⟨fun b => (h b).2.1,ht,fun b => (h b).1,fun b => (h b).2.2⟩

noncomputable def mixedTraceRawMarkedProduct {K d m : ℕ} {τ : Fin K → FramedShape}
    {l : Fin K → ℕ} (x : MixedTraceRawLabels τ l d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ b, sourcePathProduct v (x.1 b,x.2.1 b,x.2.2.1 b,x.2.2.2.1 b)
    (x.2.2.2.2.1 b) (x.2.2.2.2.2 b)

private theorem mixedTrace_sum_subtype {K d m : ℕ} {τ : Fin K → FramedShape}
    {l : Fin K → ℕ} (next : Fin K → Fin K) (F : MixedTraceRawLabels τ l d m → ℝ) :
    (∑ x : MixedTraceLabels τ l next d m, F x.val)=
      ∑ x : MixedTraceRawLabels τ l d m, if MixedTraceValid next x then F x else 0 := by
  symm
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun x : MixedTraceRawLabels τ l d m => MixedTraceValid next x)
    (F := inferInstance) (by simp)]

 theorem rootPairPowerResponse_trace_eq_marked_product {K d m : ℕ}
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (hK : 0< K) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b))).prod.trace=
      ∑ x : MixedTraceLabels τ l nextIndex d m, mixedTraceRawMarkedProduct x.val v := by
  let F : MixedTraceRawLabels τ l d m → ℝ := fun x => mixedTraceRawMarkedProduct x v
  have htrace : (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b))).prod.trace=
      ∑ y : TraceEndpoints K d × (∀ b, SourcePathAssignment (τ b) (l b) d m),
        if MixedTraceValid nextIndex (mixedTraceRawSourceEquiv τ l d m y)
        then F (mixedTraceRawSourceEquiv τ l d m y) else 0 := by
    rw [matrixProduct_trace_eq_cyclic_entries _ hK,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    simp_rw [rootPairPowerResponse_entry_eq_assignments]
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_ite_zero]
    by_cases he : CyclicTraceEndpoints e
    · simp only [he,ite_true]
      apply Finset.sum_congr rfl
      intro x _
      rw [mixedTraceRawSourceEquiv_valid]
      simp only [he,true_and]
      by_cases hx : ∀ b, (e b).1≠(e b).2 ∧ SourcePathValid (x b)
      · simp only [ite_eq_left hx]
        rfl
      · simp only [ite_eq_right hx]
    · simp only [he,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [mixedTraceRawSourceEquiv_valid]
      simp only [he,false_and,ite_false]
  rw [htrace]
  change _=(∑ x : MixedTraceLabels τ l nextIndex d m, F x.val)
  rw [mixedTrace_sum_subtype nextIndex F]
  exact (mixedTraceRawSourceEquiv τ l d m).sum_comp
    (fun x => if MixedTraceValid nextIndex x then F x else 0)

 theorem mixedTraceRawMarkedProduct_eq_sectors {K d m : ℕ} {τ : Fin K → FramedShape}
    {l : Fin K → ℕ} (x : MixedTraceLabels τ l nextIndex d m) (v : Fin m → Fin d → ℝ) :
    mixedTraceRawMarkedProduct x.val v=
      ∑ k : Fin K → Fin 3, mixedTraceSectorProduct k x v := by
  unfold mixedTraceRawMarkedProduct
  simp_rw [sourcePathProduct_eq_sectors]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.prod_mul_distrib

 theorem rootPairPowerResponse_trace_eq_sector_sum {K d m : ℕ}
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (hK : 0< K) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b))).prod.trace=
      ∑ k : Fin K → Fin 3, ∑ x : MixedTraceLabels τ l nextIndex d m,
        mixedTraceSectorProduct k x v := by
  rw [rootPairPowerResponse_trace_eq_marked_product τ l hK v]
  simp_rw [mixedTraceRawMarkedProduct_eq_sectors]
  rw [Finset.sum_comm]

/-- Exact actual mixed trace moment at the original normalization. -/
 theorem integral_rootPairPowerResponse_trace_eq_generated_classes {K d m : ℕ}
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (hK : 0< K)
    (hrows : ∀ b (q : Fin (τ b).squares), ∑ c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b))).prod.trace ∂gaussianSample d m)=
      ∑ k : Fin K → Fin 3,
        (∑ P : RawPairing τ k l, (Nat.card (GeneratedClassLabels τ k l nextIndex P d m) : ℝ)) *
          (d : ℝ)⁻¹^(2*(∑ b, ((τ b).squares+2+l b))) := by
  simp_rw [rootPairPowerResponse_trace_eq_sector_sum τ l hK]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    exact integral_mixedTraceSectorSum_eq_generated_classes τ k l nextIndex d m hrows
  · intro k _
    exact (IsPolyFn.sum Finset.univ (fun x _ => mixedTraceSectorProduct_isPolyFn k x)).integrable

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `moving_slot_chart` -/

section

/-! # Original moving-slot row chart for the source-plus-Gram word

Only the outer first-Hermite pair and the four factors of each Gram edge
move. Every source factor and retained higher-Hermite mark stays in the
complement. The moving domain is exactly four ports at each free physical
row, followed by the two incoming ports at the marked root.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*}

def MovingFactor (τ : B → FramedShape) (l : B → ℕ) (f : ProductFactor τ l) : Prop :=
  match f.2 with
  | Sum.inl (Sum.inl _) => False
  | Sum.inl (Sum.inr u) => u.val < 2
  | Sum.inr _ => True

/-- The final incoming pair is outer0/1 for an empty walk, and the last
Gram edge's right pair otherwise. -/
def lastIncomingFactor (τ : B → FramedShape) (l : B → ℕ) (b : B) (u : Fin 2) :
    ProductFactor τ l :=
  if hl : l b = 0 then ⟨b,Sum.inl (Sum.inr ⟨u.val,by have h:=u.isLt;omega⟩)⟩
  else ⟨b,Sum.inr (⟨l b-1,by omega⟩,⟨u.val+2,by have h:=u.isLt;omega⟩)⟩

theorem lastIncomingFactor_degree (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (u : Fin 2) : productDegree τ k l (lastIncomingFactor τ l b u) = 1 := by
  unfold lastIncomingFactor
  split_ifs
  · change VerticalRootPairWick.extraDegree (k b) ⟨u.val,by have h:=u.isLt;omega⟩ = 1
    simp [VerticalRootPairWick.extraDegree,show u.val ≠ 2 by omega,show u.val ≠ 3 by omega]
  · rfl

def lastIncomingSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  ⟨lastIncomingFactor τ l b u,⟨0,by rw [lastIncomingFactor_degree];omega⟩⟩

theorem lastIncomingFactor_row (τ : B → FramedShape) (l : B → ℕ) (b : B) (u : Fin 2) :
    factorRow τ l (lastIncomingFactor τ l b u) = Sum.inr ⟨b,Fin.last (l b)⟩ := by
  unfold lastIncomingFactor
  split_ifs with hl
  · simp only [factorRow,show u.val < 2 from u.isLt,ite_true]
    apply congrArg (fun q : Fin (l b+1) => (Sum.inr (⟨b,q⟩ : WalkRows l) : PhysicalRow τ l))
    apply Fin.ext
    change 0 = l b
    omega
  · simp only [factorRow,show ¬u.val+2 < 2 by omega,ite_false]
    apply congrArg (fun q : Fin (l b+1) => (Sum.inr (⟨b,q⟩ : WalkRows l) : PhysicalRow τ l))
    apply Fin.ext
    change l b-1+1 = l b
    omega

theorem lastIncomingSlot_row (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (u : Fin 2) :
    factorRow τ l (lastIncomingSlot τ k l b u).1 = Sum.inr ⟨b,Fin.last (l b)⟩ :=
  lastIncomingFactor_row τ l b u

theorem freeRowFactor_moving (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 4) : MovingFactor τ l (freeRowFactor τ l b q u) := by
  unfold freeRowFactor
  split_ifs with hu hq
  · exact hu
  · trivial
  · trivial

theorem lastIncomingFactor_moving (τ : B → FramedShape) (l : B → ℕ) (b : B) (u : Fin 2) :
    MovingFactor τ l (lastIncomingFactor τ l b u) := by
  unfold lastIncomingFactor
  split_ifs
  · exact u.isLt
  · trivial

private theorem moving_globalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1 = y.1) (hv : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x = y at hf
  subst y
  have he : r = s := Fin.ext hv
  subst s
  rfl

private def lastIncomingFactorCode (τ : B → FramedShape) (l : B → ℕ) : ProductFactor τ l → ℕ :=
  fun f => match f.2 with
    | Sum.inl (Sum.inr u) => u.val
    | Sum.inr x => x.2.val-2
    | _ => 0

private theorem lastIncomingFactorCode_apply (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (u : Fin 2) :
    lastIncomingFactorCode τ l (lastIncomingFactor τ l b u) = u.val := by
  unfold lastIncomingFactor
  split_ifs
  · rfl
  · simp only [lastIncomingFactorCode]
    omega

theorem lastIncomingSlot_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) : Function.Injective (lastIncomingSlot τ k l b) := by
  intro u v h
  have hv:=congrArg (fun z : GlobalSlots (productDegree τ k l) => lastIncomingFactorCode τ l z.1) h
  simp only [lastIncomingSlot,lastIncomingFactorCode_apply] at hv
  exact Fin.ext hv

theorem movingFactor_row (τ : B → FramedShape) (l : B → ℕ) (f : ProductFactor τ l)
    (hf : MovingFactor τ l f) :
    ∃ q : Fin (l f.1+1), factorRow τ l f = Sum.inr ⟨f.1,q⟩ := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl x => exact False.elim hf
    | inr u => exact ⟨if u.val < 2 then 0 else Fin.last (l b),rfl⟩
  | inr x => exact ⟨if x.2.val < 2 then x.1.castSucc else x.1.succ,rfl⟩

/-- Every moving factor over the marked final row is its literal incoming
port, including the empty-walk case. -/
theorem lastIncomingFactor_covers (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (f : ProductFactor τ l) (hf : MovingFactor τ l f)
    (hr : factorRow τ l f = Sum.inr ⟨b,Fin.last (l b)⟩) :
    ∃ u : Fin 2, lastIncomingFactor τ l b u = f := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases f with ⟨b',f⟩
  change b' = b at hb
  subst b'
  cases f with
  | inl f =>
    cases f with
    | inl x => exact False.elim hf
    | inr u =>
      change u.val < 2 at hf
      change (Sum.inr (⟨b,if u.val < 2 then 0 else Fin.last (l b)⟩ : WalkRows l) :
        PhysicalRow τ l) = Sum.inr ⟨b,Fin.last (l b)⟩ at hr
      have hv:=congrArg (fun x : WalkRows l => x.2.val) (Sum.inr.inj hr)
      simp only [hf,ite_true] at hv
      have hl : l b = 0 := hv.symm
      refine ⟨⟨u.val,hf⟩,?_⟩
      simp only [lastIncomingFactor,dite_eq_left hl]
  | inr x =>
    rcases x with ⟨e,u⟩
    change (Sum.inr (⟨b,if u.val < 2 then e.castSucc else e.succ⟩ : WalkRows l) :
      PhysicalRow τ l) = Sum.inr ⟨b,Fin.last (l b)⟩ at hr
    have hv:=congrArg (fun x : WalkRows l => x.2.val) (Sum.inr.inj hr)
    by_cases hu : u.val < 2
    · simp only [hu,ite_true] at hv
      have he:=e.isLt
      change e.val = l b at hv
      omega
    · simp only [hu,ite_false] at hv
      change e.val+1 = l b at hv
      have hl : l b ≠ 0 := by omega
      refine ⟨⟨u.val-2,by have h:=u.isLt;omega⟩,?_⟩
      simp only [lastIncomingFactor,dite_eq_right hl]
      apply congrArg (fun z : Fin (l b) × Fin 4 => (⟨b,Sum.inr z⟩ : ProductFactor τ l))
      apply Prod.ext <;> apply Fin.ext
      · dsimp;omega
      · dsimp;omega

theorem lastIncomingSlot_covers (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (z : GlobalSlots (productDegree τ k l)) (hm : MovingFactor τ l z.1)
    (hr : factorRow τ l z.1 = Sum.inr ⟨b,Fin.last (l b)⟩) :
    ∃ u : Fin 2, lastIncomingSlot τ k l b u = z := by
  obtain ⟨u,hu⟩:=lastIncomingFactor_covers τ l b z.1 hm hr
  refine ⟨u,moving_globalSlot_ext _ _ hu ?_⟩
  have hd:=congrArg (productDegree τ k l) hu
  rw [lastIncomingFactor_degree] at hd
  have h:=lt_of_lt_of_eq z.2.isLt hd.symm
  change 0 = z.2.val
  omega

abbrev MovingRowPorts (l : B → ℕ) := Σ b : B, (Fin (l b) × Fin 4) ⊕ Fin 2

def movingRowSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :
    MovingRowPorts l → GlobalSlots (productDegree τ k l)
  | ⟨b,Sum.inl (q,u)⟩ => freeRowSlot τ k l b q u
  | ⟨b,Sum.inr u⟩ => lastIncomingSlot τ k l b u

theorem movingRowSlot_moving (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (x : MovingRowPorts l) : MovingFactor τ l (movingRowSlot τ k l x).1 := by
  rcases x with ⟨b,x⟩
  cases x with
  | inl x => exact freeRowFactor_moving τ l b x.1 x.2
  | inr u => exact lastIncomingFactor_moving τ l b u

private theorem movingRowSlot_copy (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (x : MovingRowPorts l) : (movingRowSlot τ k l x).1.1 = x.1 := by
  rcases x with ⟨b,x⟩
  cases x with
  | inl x =>
    rcases x with ⟨q,u⟩
    change (freeRowFactor τ l b q u).1 = b
    unfold freeRowFactor
    split_ifs <;> rfl
  | inr u =>
    change (lastIncomingFactor τ l b u).1 = b
    unfold lastIncomingFactor
    split_ifs <;> rfl

private theorem movingRowSlot_same_copy_inj (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (x y : (Fin (l b) × Fin 4) ⊕ Fin 2)
    (h : movingRowSlot τ k l ⟨b,x⟩ = movingRowSlot τ k l ⟨b,y⟩) : x = y := by
  cases x with
  | inl x =>
    rcases x with ⟨q,u⟩
    cases y with
    | inl y =>
      rcases y with ⟨r,v⟩
      have hr:=congrArg (fun z : GlobalSlots (productDegree τ k l) => factorRow τ l z.1) h
      change factorRow τ l (freeRowSlot τ k l b q u).1 =
        factorRow τ l (freeRowSlot τ k l b r v).1 at hr
      rw [freeRowSlot_row,freeRowSlot_row] at hr
      have hq:=congrArg (fun z : WalkRows l => z.2.val) (Sum.inr.inj hr)
      have he : q = r := Fin.ext hq
      subst r
      have hu:=freeRowSlot_injective τ k l b q h
      exact congrArg (fun w : Fin 4 => (Sum.inl (q,w) : (Fin (l b) × Fin 4) ⊕ Fin 2)) hu
    | inr v =>
      have hr:=congrArg (fun z : GlobalSlots (productDegree τ k l) => factorRow τ l z.1) h
      change factorRow τ l (freeRowSlot τ k l b q u).1 =
        factorRow τ l (lastIncomingSlot τ k l b v).1 at hr
      rw [freeRowSlot_row,lastIncomingSlot_row] at hr
      have hq:=congrArg (fun z : WalkRows l => z.2.val) (Sum.inr.inj hr)
      have hlt:=q.isLt
      change q.val = l b at hq
      omega
  | inr u =>
    cases y with
    | inl y =>
      rcases y with ⟨q,v⟩
      have hr:=congrArg (fun z : GlobalSlots (productDegree τ k l) => factorRow τ l z.1) h
      change factorRow τ l (lastIncomingSlot τ k l b u).1 =
        factorRow τ l (freeRowSlot τ k l b q v).1 at hr
      rw [lastIncomingSlot_row,freeRowSlot_row] at hr
      have hq:=congrArg (fun z : WalkRows l => z.2.val) (Sum.inr.inj hr)
      have hlt:=q.isLt
      change l b = q.val at hq
      omega
    | inr v =>
      exact congrArg Sum.inr (lastIncomingSlot_injective τ k l b h)

theorem movingRowSlot_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :
    Function.Injective (movingRowSlot τ k l) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have hb:=congrArg (fun z : GlobalSlots (productDegree τ k l) => z.1.1) h
  rw [movingRowSlot_copy,movingRowSlot_copy] at hb
  change b = c at hb
  subst c
  have he:=movingRowSlot_same_copy_inj τ k l b x y h
  exact congrArg (fun z => (⟨b,z⟩ : MovingRowPorts l)) he

theorem movingRowSlot_covers (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (z : GlobalSlots (productDegree τ k l)) (hz : MovingFactor τ l z.1) :
    ∃ x : MovingRowPorts l, movingRowSlot τ k l x = z := by
  obtain ⟨q,hq⟩:=movingFactor_row τ l z.1 hz
  by_cases hfree : q.val < l z.1.1
  · let r : Fin (l z.1.1) := ⟨q.val,hfree⟩
    have he : r.castSucc = q := Fin.ext rfl
    have hr : factorRow τ l z.1 = Sum.inr ⟨z.1.1,r.castSucc⟩ := by rw [he];exact hq
    obtain ⟨u,hu⟩:=freeRowSlot_covers τ k l z.1.1 r z hr
    exact ⟨⟨z.1.1,Sum.inl (r,u)⟩,hu⟩
  · have he : q = Fin.last (l z.1.1) := by
      apply Fin.ext
      change q.val = l z.1.1
      have h:=q.isLt
      omega
    rw [he] at hq
    obtain ⟨u,hu⟩:=lastIncomingSlot_covers τ k l z.1.1 z hz hq
    exact ⟨⟨z.1.1,Sum.inr u⟩,hu⟩

noncomputable def movingRowSlotsEquiv (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :
    MovingRowPorts l ≃ {z : GlobalSlots (productDegree τ k l) // MovingFactor τ l z.1} :=
  Equiv.ofBijective (fun x => ⟨movingRowSlot τ k l x,movingRowSlot_moving τ k l x⟩) (by
    constructor
    · intro x y h
      exact movingRowSlot_injective τ k l (congrArg Subtype.val h)
    · intro z
      obtain ⟨x,hx⟩:=movingRowSlot_covers τ k l z.val z.property
      exact ⟨x,Subtype.ext hx⟩)

abbrev StationarySlots (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :=
  {z : GlobalSlots (productDegree τ k l) // ¬MovingFactor τ l z.1}

/-- Exact original slot split. The stationary complement retains every
source factor and every higher-Hermite slot with its original color. -/
noncomputable def movingStationarySlotsEquiv (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :
    MovingRowPorts l ⊕ StationarySlots τ k l ≃ GlobalSlots (productDegree τ k l) :=
  (Equiv.sumCongr (movingRowSlotsEquiv τ k l) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun z : GlobalSlots (productDegree τ k l) => MovingFactor τ l z.1))

theorem movingStationarySlotsEquiv_moving (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (x : MovingRowPorts l) : movingStationarySlotsEquiv τ k l (Sum.inl x) = movingRowSlot τ k l x := rfl

theorem movingStationarySlotsEquiv_stationary (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (z : StationarySlots τ k l) : movingStationarySlotsEquiv τ k l (Sum.inr z) = z.val := rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
