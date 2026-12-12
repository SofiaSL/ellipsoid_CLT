import graph.vertical.root.pair.independent.gap_builder

/-!
# Leading label weights

This module collects the following parts, each in its own section:

- `gap_numeric_coverage`: Every admissible numerical decoration of a fixed decoded raw array comes from proper lower labels and independent local rooted labels. The literal raw decoder is the only image condition; no numerical
- `leading_label_weights`: Exact numerical mass of actual leading words and native gap arrays. The retained root is never counted again. All local normalized weights are the genuine finite rooted Gram weights, including the emp
-/

/-! ## `gap_numeric_coverage` -/

section

/-! Every admissible numerical decoration of a fixed decoded raw array
comes from proper lower labels and independent local rooted labels.
The literal raw decoder is the only image condition; no numerical
surjectivity or class-label extension is assumed. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

omit [Fintype B] in
theorem wordCast_raw_fiber_surjective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} {l L : B → ℕ} (h : l=L)
    (P : RawPairing τ k l) (Y : Word τ k next d m L)
    (hY : Y.1=mixedRawLengthCast τ k h P) :
    ∃ X : Word τ k next d m l,X.1=P ∧ wordCast τ k next h X=Y := by
  cases h
  exact ⟨Y,hY,rfl⟩

 theorem leadingNumericGraft_raw_fiber_surjective (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) {d m : ℕ} (b : B) (p : Fin (l b+1))
    (t : ℕ) (C : GramRootedLeadingWord t) (P : RawPairing τ k l)
    (Y : Word τ k next d m (growLength l b t))
    (hY : Y.1=leadingRawGraft τ k l b p t C P) :
    ∃ F : LeadingWordLabels d m t C,∃ X : Word τ k next d m l,
      X.1=P ∧ leadingNumericGraft τ k l next b p t C F X=Y := by
  cases t with
  | zero =>
    obtain ⟨X,hX,he⟩:=wordCast_raw_fiber_surjective τ k next (growLength_zero l b).symm P Y hY
    exact ⟨(),X,hX,he⟩
  | succ t =>
    rcases Y with ⟨Q,Y⟩
    change Q=rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P at hY
    subst Q
    let E:=leadingIntervalNumericProductEquiv (d:=d) (m:=m) τ k l next b p
      C.val.1 C.val.2.val (by omega) P C.property
    refine ⟨(E Y).2,⟨P,(E Y).1⟩,rfl,?_⟩
    change (⟨rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P,E.symm (E Y)⟩ :
      Word τ k next d m (growLength l b (t+1)))=⟨_,Y⟩
    exact congrArg (fun Z : SameRawNumericLabels τ k (growLength l b (t+1)) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d m =>
        (⟨rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P,Z⟩ :
          Word τ k next d m (growLength l b (t+1)))) (E.symm_apply_apply Y)

 theorem leadingNumericGapArrayInsert_raw_fiber_surjective (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (b : B)
    (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) (C : IndependentLeadingGapArray r n)
    (P : RawPairing τ k l) (Y : Word τ k next d m (growLength l b n))
    (hY : Y.1=leadingRawGapArrayInsert τ k b r n l hr C P) :
    ∃ F : IndependentLeadingGapLabels d m r n C,∃ X : Word τ k next d m l,
      X.1=P ∧ leadingNumericGapArrayInsert τ k next b r n l hr C F X=Y := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      obtain ⟨X,hX,he⟩:=wordCast_raw_fiber_surjective τ k next (growLength_zero l b).symm P Y hY
      exact ⟨(),X,hX,he⟩
    | succ n => exact Empty.elim C
  | succ r ih =>
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let Q:=leadingRawGraft τ k l b p C.1.val C.2.1 P
    let hr' : r ≤ growLength l b C.1.val b+1 := by rw [growLength_same];omega
    let R:=leadingRawGapArrayInsert τ k b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q
    let h:=growLength_comp_of_le l b n C.1.val (by have hc:=C.1.isLt;omega)
    have hY' : Y.1=mixedRawLengthCast τ k h R := hY
    obtain ⟨U,hU,heU⟩:=wordCast_raw_fiber_surjective τ k next h R Y hY'
    obtain ⟨FT,HX,hHX,heT⟩:=ih (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 Q U hU
    obtain ⟨FH,X,hX,heH⟩:=leadingNumericGraft_raw_fiber_surjective τ k l next b p C.1.val C.2.1 P HX hHX
    refine ⟨(FH,FT),X,hX,?_⟩
    change wordCast τ k next h
      (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 FT
        (leadingNumericGraft τ k l next b p C.1.val C.2.1 FH X))=Y
    calc
      wordCast τ k next h
          (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 FT
            (leadingNumericGraft τ k l next b p C.1.val C.2.1 FH X))=
        wordCast τ k next h
          (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 FT HX) :=
        congrArg (fun Z : Word τ k next d m (growLength l b C.1.val) =>
          wordCast τ k next h
            (leadingNumericGapArrayInsert τ k next b r (n-C.1.val) (growLength l b C.1.val) hr' C.2.2 FT Z)) heH
      _=wordCast τ k next h U := congrArg (wordCast τ k next h) heT
      _=Y := heU

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_label_weights` -/

section

/-! Exact numerical mass of actual leading words and native gap arrays.
The retained root is never counted again. All local normalized weights
are the genuine finite rooted Gram weights, including the empty word. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
namespace FreeInterval

 theorem leadingWordLabels_normalized_card (d m n : ℕ) (C : GramRootedLeadingWord n) :
    (Nat.card (LeadingWordLabels d m n C) : ℝ)*(d : ℝ)⁻¹^(2*n)=
      gramRootedLeadingWordWeight d m n C:=by
  cases n with
  | zero=>simp [LeadingWordLabels,gramRootedLeadingWordWeight]
  | succ n=>
    change (Nat.card (RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m) : ℝ)*
      (d : ℝ)⁻¹^(2*(n+1))=gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) (by omega) d m
    rw [rootedIntervalLabels_card C.val.1 C.val.2.val (by omega) C.property]
    rfl

 theorem independentLeadingGapLabels_normalized_card (d m r n : ℕ) (C : IndependentLeadingGapArray r n) :
    (Nat.card (IndependentLeadingGapLabels d m r n C) : ℝ)*(d : ℝ)⁻¹^(2*n)=
      gramRestrictedGapArrayWeight d m r n (fun _=>false) C:=by
  induction r generalizing n with
  | zero=>
    cases n with
    | zero=>simp [IndependentLeadingGapLabels,gramRestrictedGapArrayWeight]
    | succ n=>exact Empty.elim C
  | succ r ih=>
    change (Nat.card (LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2) : ℝ)*(d : ℝ)⁻¹^(2*n)=_
    rw [Nat.card_prod,Nat.cast_mul]
    have hsplit : 2*n=2*C.1.val+2*(n-C.1.val):=by have h:=C.1.isLt;omega
    rw [hsplit,pow_add]
    calc
      _=((Nat.card (LeadingWordLabels d m C.1.val C.2.1) : ℝ)*(d : ℝ)⁻¹^(2*C.1.val))*
        ((Nat.card (IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2) : ℝ)*
          (d : ℝ)⁻¹^(2*(n-C.1.val))):=by ring
      _=gramRootedLeadingWordWeight d m C.1.val C.2.1*
        gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun _=>false) C.2.2:=by
          exact congrArg₂ (fun a b : ℝ=>a*b)
            (leadingWordLabels_normalized_card d m C.1.val C.2.1) (ih (n-C.1.val) C.2.2)
      _=gramRestrictedGapArrayWeight d m (r+1) n (fun _=>false) C:=
        congrArg (fun a : ℝ=>a*gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun _=>false) C.2.2)
          (gramRestrictedGapWeight_false C.1.val d m C.2.1).symm

 theorem independentLeadingGapLabels_normalized_sum (d m r n : ℕ) :
    (∑C : IndependentLeadingGapArray r n,
      (Nat.card (IndependentLeadingGapLabels d m r n C) : ℝ)*(d : ℝ)⁻¹^(2*n))=
        PowerSeries.coeff n ((gramLocalTreeWeightSeries d m)^r):=by
  simp_rw [independentLeadingGapLabels_normalized_card]
  have h:=gramRestrictedGapArrayCoefficient_eq_coeff_product r n d m (fun _=>false)
  simp_rw [gramRestrictedGapWeightSeries_false] at h
  simpa only [gramRestrictedGapArrayCoefficient,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
