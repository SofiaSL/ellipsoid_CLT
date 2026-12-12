import graph.vertical.root.pair.normalized.marker_pair_bounds
import graph.vertical.root.pair.normalized.hit_rank_bound
import graph.vertical.root.pair.actual.retained_collision_moment

/-!
# Marked gap gaussian moment

This module collects the following parts, each in its own section:

- `ambient_marker_pair_bounds`: Unconditional ambient canonical pair-list bounds for ALL finite hit profiles. Only actual bounded terminal lengths and literal h_i<=M are used; there is no nonempty fiber or numerical injection premis
- `marked_gap_gaussian_moment`: The complete genuine finite marked-gap Gaussian family. The original joint copy-profile and residual selector are preserved. All source/rank signs remain inside the canonical kernel. No orientation al
-/

/-! ## `ambient_marker_pair_bounds` -/

section

/-! Unconditional ambient canonical pair-list bounds for ALL finite hit
profiles. Only actual bounded terminal lengths and literal h_i<=M are
used; there is no nonempty fiber or numerical injection premise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {K n M : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
  (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M)
  (h : Fin n→ Fin (M+1))

private theorem ambientHits_sum_le : (∑i : Fin n,(h i).val) ≤ n*M := by
  calc
    _ ≤ ∑_i : Fin n,M:=Finset.sum_le_sum (fun i _=>Nat.le_of_lt_succ (h i).isLt)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

private theorem ambientHitTag_card :
    Nat.card (Σi : Fin n,Fin (h i).val)=∑i : Fin n,(h i).val := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]

theorem normalizedHitRowMarker_card_le_ambient
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv) (a : Fin K) :
    Nat.card (NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a) ≤ Dv+(n+1)*M+2 := by
  have hH:=ambientHits_sum_le h
  have hs : (σ a).squares ≤ Dv := by
    have hv:=(hσ a).vertexCount_eq_three_mul_squares_add_one
    have hd:=hDv a
    omega
  have hl:=T.property (.inr a)
  have ho : Nat.card (SourceRowMarker (σ a) (T.val.val.length (.inr a)))=
      T.val.val.length (.inr a)+(σ a).squares+2 := by
    rw [Nat.card_eq_fintype_card]
    simp only [SourceRowMarker,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega
  have hf : Nat.card {z : (Σi : Fin n,Fin (h i).val) //cleanRunSourceOccurs T.val.val z.1 a} ≤
      ∑i : Fin n,(h i).val :=
    (Nat.card_le_card_of_injective (Subtype.val :
      {z : (Σi : Fin n,Fin (h i).val) //cleanRunSourceOccurs T.val.val z.1 a}→
        (Σi : Fin n,Fin (h i).val)) Subtype.val_injective).trans_eq (ambientHitTag_card h)
  rw [Nat.card_sum]
  change Nat.card (SourceRowMarker (σ a) (T.val.val.length (.inr a)))+
    Nat.card {z : (Σi : Fin n,Fin (h i).val) //cleanRunSourceOccurs T.val.val z.1 a} ≤ _
  rw [ho]
  rw [show (n+1)*M=n*M+M by ring]
  omega

theorem normalizedHitCircleMarker_card_le_ambient
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv) (a : Fin K) :
    Nat.card (NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a) ≤
      2*Dv+2*(n+1)*M+5 := by
  have hH:=ambientHits_sum_le h
  have hs : (σ a).squares ≤ Dv := by
    have hv:=(hσ a).vertexCount_eq_three_mul_squares_add_one
    have hd:=hDv a
    omega
  have hi:=VerticalRootPairGramWick.properHorizontalShape_balanced (hσ a)
  unfold FramedShape.Balanced at hi
  have hl:=T.property (.inr a)
  have ho : Nat.card (SourceCircleMarker (σ a) (T.val.val.length (.inr a)))=
      (σ a).interior+6+2*T.val.val.length (.inr a) := by
    simp only [SourceCircleMarker,Nat.card_sum,Nat.card_prod,Nat.card_fin]
    omega
  have hf : Nat.card {z : (Σi : Fin n,Fin (h i).val)×Fin 2 //
      cleanRunSourceOccurs T.val.val z.1.1 a} ≤ 2*∑i : Fin n,(h i).val := by
    have he:=Nat.card_le_card_of_injective (Subtype.val :
      {z : (Σi : Fin n,Fin (h i).val)×Fin 2 //cleanRunSourceOccurs T.val.val z.1.1 a}→
        ((Σi : Fin n,Fin (h i).val)×Fin 2)) Subtype.val_injective
    rw [Nat.card_prod,Nat.card_fin,ambientHitTag_card h] at he
    omega
  rw [Nat.card_sum]
  change Nat.card (SourceCircleMarker (σ a) (T.val.val.length (.inr a)))+
    Nat.card {z : (Σi : Fin n,Fin (h i).val)×Fin 2 //
      cleanRunSourceOccurs T.val.val z.1.1 a} ≤ _
  rw [ho]
  rw [show 2*(n+1)*M=2*(n*M)+2*M by ring]
  omega

/-- Uniform over every ambient Fin(M+1)-valued h, including empty fibers. -/
theorem normalizedHitRowPairs_length_le_ambient
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv) :
    (normalizedHitRowPairs σ κ T.val (fun i=>(h i).val)).length ≤ K*(Dv+(n+1)*M+2)^2 := by
  have he : (normalizedHitRowPairs σ κ T.val (fun i=>(h i).val)).length=
      ∑a : Fin K,Nat.card {p : NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a×
        NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2} := by
    rw [normalizedHitRowPairs,indexedEdges_length]
    change Fintype.card (Σa : Fin K,{p : NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a×
      NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2})=_
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.card_eq_fintype_card.symm
  rw [he]
  calc
    _ ≤ ∑_a : Fin K,(Dv+(n+1)*M+2)^2 := by
      apply Finset.sum_le_sum
      intro a _
      have hp:=Nat.card_le_card_of_injective
        (Subtype.val : {p : NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a×
          NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2}→
            (NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a×
              NormalizedHitRowMarker σ κ T.val (fun i=>(h i).val) a)) Subtype.val_injective
      rw [Nat.card_prod] at hp
      exact hp.trans (by simpa only [pow_two] using
        Nat.pow_le_pow_left (normalizedHitRowMarker_card_le_ambient σ κ T h hσ Dv hDv a) 2)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem normalizedHitCirclePairs_length_le_ambient (next : Fin K→ Fin K)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv) :
    (normalizedHitCirclePairs σ κ next T.val (fun i=>(h i).val)).length ≤
      K*(2*Dv+2*(n+1)*M+5)^2 := by
  have he : (normalizedHitCirclePairs σ κ next T.val (fun i=>(h i).val)).length=
      ∑a : Fin K,Nat.card {p : NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a×
        NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2} := by
    rw [normalizedHitCirclePairs,indexedEdges_length]
    change Fintype.card (Σa : Fin K,{p : NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a×
      NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2})=_
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.card_eq_fintype_card.symm
  rw [he]
  calc
    _ ≤ ∑_a : Fin K,(2*Dv+2*(n+1)*M+5)^2 := by
      apply Finset.sum_le_sum
      intro a _
      have hp:=Nat.card_le_card_of_injective
        (Subtype.val : {p : NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a×
          NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a //p.1≠p.2}→
            (NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a×
              NormalizedHitCircleMarker σ κ T.val (fun i=>(h i).val) a)) Subtype.val_injective
      rw [Nat.card_prod] at hp
      exact hp.trans (by simpa only [pow_two] using
        Nat.pow_le_pow_left (normalizedHitCircleMarker_card_le_ambient σ κ T h hσ Dv hDv a) 2)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `marked_gap_gaussian_moment` -/

section

/-! The complete genuine finite marked-gap Gaussian family. The original
joint copy-profile and residual selector are preserved. All source/rank
signs remain inside the canonical kernel. No orientation alphabet is
summed separately and no analytic bound is asserted. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState

noncomputable local instance markedGaussRawFixedFintype
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ) :
    Fintype {X : RawCleanUnitState r α N //X.length=L}:=Fintype.ofFinite _
noncomputable local instance markedGaussStreamFixedFintype
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ) :
    Fintype {s : CleanStreamCode r α N //cleanStreamProfile s=L}:=Fintype.ofFinite _
noncomputable local instance markedGaussMarkFixedFintype
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ) :
    Fintype {x : MarkedCleanState r α N //x.1.length=L}:=Fintype.ofFinite _
noncomputable local instance markedGaussGapFixedFintype
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ) :
    Fintype {c : MarkedCleanGapCode r α N //markedGapProfile c=L}:=Fintype.ofFinite _

private noncomputable def gaussianMarkedFixedDataEquiv
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ) :
    (ΣX : {X : RawCleanUnitState r α N //X.length=L},Finset (IntrinsicUnit X.val)) ≃
      {x : MarkedCleanState r α N //x.1.length=L} where
  toFun z:=⟨⟨z.1.val,z.2⟩,z.1.property⟩
  invFun z:=⟨⟨z.val.1,z.property⟩,z.val.2⟩
  left_inv:=by rintro ⟨⟨X,hX⟩,H⟩;rfl
  right_inv:=by rintro ⟨⟨X,H⟩,hX⟩;rfl

private theorem gaussian_sum_stream_hits_eq_marked_gaps
    {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
    (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) (L : I→ℕ)
    (f : MarkedCleanState r α N→ℝ) :
    (∑s : {s : CleanStreamCode r α N //cleanStreamProfile s=L},
      ∑H : Finset (IntrinsicUnit ((cleanStreamEquiv_fixedLength L).symm s).val),
        f ⟨((cleanStreamEquiv_fixedLength L).symm s).val,H⟩)=
      ∑c : {c : MarkedCleanGapCode r α N //markedGapProfile c=L},
        f ((cleanMarkedGapEquiv_fixedLength L).symm c).val := by
  calc
    _=∑X : {X : RawCleanUnitState r α N //X.length=L},
      ∑H : Finset (IntrinsicUnit X.val),f ⟨X.val,H⟩ :=
        (sum_fixedLength_cleanStreams L (fun X=>
          ∑H : Finset (IntrinsicUnit X.val),f ⟨X.val,H⟩)).symm
    _=∑z : (ΣX : {X : RawCleanUnitState r α N //X.length=L},
        Finset (IntrinsicUnit X.val)),f ⟨z.1.val,z.2⟩ := by
      rw [Fintype.sum_sigma]
    _=∑x : {x : MarkedCleanState r α N //x.1.length=L},f x.val := by
      apply Fintype.sum_equiv (gaussianMarkedFixedDataEquiv r α N L)
      intro z
      rfl
    _=_:=sum_fixedLength_markedGapStreams L (fun x=>f x.val)

variable {K : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

private noncomputable def originalMarkedGaussianHitTerm {N : ℕ}
    (d m : ℕ)
    (x : MarkedCleanState (retainedDegree σ κ) (retainedAttachment σ) N) : ℝ :=
  if ResidualAdmissibleState σ κ next (cleanStreamEquiv x.1).1.val then
    terminalRetainedHitMass σ κ next x.1 x.2 d m (fun _ _=>1)
      ((d : ℝ)⁻¹^(2*edgeCountAt σ x.1.length)) *
        ((m : ℝ)*(d.descFactorial 2 : ℝ))^
          Fintype.card {z : IntrinsicUnit x.1 //z∉x.2}
  else 0

private noncomputable def markedGapGaussianTerm {N : ℕ}
    (d m : ℕ) (γ : ℝ)
    (c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) N) : ℝ :=
  if ResidualAdmissibleState σ κ next c.1.val then
    normalizedGaussianRetainedHitMass σ κ next c.1.val
      (fun i=>(c.2 i).2.length) d m (fun _ _=>1) *
        (gramFiniteFeatureScale d*γ/2)^
          (∑i : Fin N,MarkedWordGaps.unmarkedLength (c.2 i))
  else 0

private theorem originalMarkedGaussianHitTerm_eq {N : ℕ}
    (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (x : MarkedCleanState (retainedDegree σ κ) (retainedAttachment σ) N) :
    originalMarkedGaussianHitTerm σ κ next d m x=
      markedGapGaussianTerm σ κ next d m γ (cleanMarkedGapEquiv x) := by
  rcases x with ⟨X,H⟩
  have ht : (cleanMarkedGapEquiv ⟨X,H⟩).1.val=(cleanStreamEquiv X).1.val:=rfl
  unfold originalMarkedGaussianHitTerm markedGapGaussianTerm
  rw [ht]
  by_cases hr : ResidualAdmissibleState σ κ next (cleanStreamEquiv X).1.val
  · rw [ite_eq_left hr,ite_eq_left hr]
    have hX:= (cleanStreamEquiv_residualAdmissible_iff σ κ next X).mpr hr
    exact (compactSourceHitValue_eq_terminalRetainedHitMass σ κ next X H hX.1
      d m (fun _ _=>1) ((d : ℝ)⁻¹^(2*edgeCountAt σ X.length))).symm.trans
        (compactSourceHitValue_eq_markedGap_gaussian_kernel σ κ next X H hX.1
          d m hd hcal (fun _ _=>1))
  · rw [ite_eq_right hr,ite_eq_right hr]

private theorem original_stream_gaussian_eq_marked_family
    {N : ℕ} (L : Fin K⊕Fin K→ℕ)
    (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑s : {s : CleanStreamCode (retainedDegree σ κ) (retainedAttachment σ) N //
        cleanStreamProfile s=L},
      if ResidualAdmissibleState σ κ next s.val.1.val then
        let X:=((cleanStreamEquiv_fixedLength L).symm s).val
        ∑H : Finset (IntrinsicUnit X),terminalRetainedHitMass σ κ next X H d m (fun _ _=>1)
          ((d : ℝ)⁻¹^(2*edgeCountAt σ L)) *
            ((m : ℝ)*(d.descFactorial 2 : ℝ))^
              Fintype.card {z : IntrinsicUnit X //z∉H}
      else 0)=
      ∑c : {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) N //
          markedGapProfile c=L},markedGapGaussianTerm σ κ next d m γ c.val := by
  have hstart :
      (∑s : {s : CleanStreamCode (retainedDegree σ κ) (retainedAttachment σ) N //
          cleanStreamProfile s=L},
        if ResidualAdmissibleState σ κ next s.val.1.val then
          let X:=((cleanStreamEquiv_fixedLength L).symm s).val
          ∑H : Finset (IntrinsicUnit X),terminalRetainedHitMass σ κ next X H d m (fun _ _=>1)
            ((d : ℝ)⁻¹^(2*edgeCountAt σ L)) *
              ((m : ℝ)*(d.descFactorial 2 : ℝ))^
                Fintype.card {z : IntrinsicUnit X //z∉H}
        else 0)=
        ∑s : {s : CleanStreamCode (retainedDegree σ κ) (retainedAttachment σ) N //
            cleanStreamProfile s=L},
          ∑H : Finset (IntrinsicUnit ((cleanStreamEquiv_fixedLength L).symm s).val),
            originalMarkedGaussianHitTerm σ κ next d m
              ⟨((cleanStreamEquiv_fixedLength L).symm s).val,H⟩ := by
    apply Finset.sum_congr rfl
    intro s _
    have he : cleanStreamEquiv (((cleanStreamEquiv_fixedLength L).symm s).val)=s.val:=
      congrArg Subtype.val ((cleanStreamEquiv_fixedLength L).apply_symm_apply s)
    have ht : (cleanStreamEquiv (((cleanStreamEquiv_fixedLength L).symm s).val)).1.val=
        s.val.1.val:=congrArg (fun c=>c.1.val) he
    have hL:=((cleanStreamEquiv_fixedLength L).symm s).property
    simp only [originalMarkedGaussianHitTerm,ht,hL]
    by_cases hr : ResidualAdmissibleState σ κ next s.val.1.val <;>
      simp only [hr,ite_true,ite_false,Finset.sum_const_zero]
  calc
    _=_:=hstart
    _=∑c : {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) N //
        markedGapProfile c=L},
      originalMarkedGaussianHitTerm σ κ next d m
        ((cleanMarkedGapEquiv_fixedLength L).symm c).val :=
      gaussian_sum_stream_hits_eq_marked_gaps (retainedDegree σ κ) (retainedAttachment σ)
        N L (originalMarkedGaussianHitTerm σ κ next d m)
    _=_:=by
      apply Finset.sum_congr rfl
      intro c _
      have he : cleanMarkedGapEquiv (((cleanMarkedGapEquiv_fixedLength L).symm c).val)=c.val:=
        congrArg Subtype.val ((cleanMarkedGapEquiv_fixedLength L).apply_symm_apply c)
      exact (originalMarkedGaussianHitTerm_eq σ κ next d m hd hcal _).trans
        (congrArg (markedGapGaussianTerm σ κ next d m γ) he)

/-- The complete finite marked-gap family at the SAME original length
profile and the SAME terminal residual gate. Orientations remain literal
letters in every marked list and gap. -/
noncomputable def markedGapGaussianStreamMass (r l : Fin K→ℕ) (d m : ℕ) (γ : ℝ) : ℝ :=
  ∑n : Fin ((∑b,walkLength r l b)+1),
    (∑c : {c : MarkedCleanGapCode (retainedDegree σ κ) (retainedAttachment σ) n.val //
        markedGapProfile c=walkLength r l},
      markedGapGaussianTerm σ κ next d m γ c.val) /
        ((2^n.val*n.val.factorial : ℕ) : ℝ)

theorem retainedCollisionStreamMass_gaussian_eq_markedGap
    (r l : Fin K→ℕ) (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    retainedCollisionStreamMass σ r κ l next d m
      ((d : ℝ)⁻¹^(2*generatedClassEdgeCount (stemFamily σ r) l))=
        markedGapGaussianStreamMass σ κ next r l d m γ := by
  have hE : generatedClassEdgeCount (stemFamily σ r) l=edgeCountAt σ (walkLength r l):=by
    exact originalProfile_edgeCount σ (walkLength r l)
  unfold retainedCollisionStreamMass markedGapGaussianStreamMass
  rw [hE]
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg (fun z : ℝ=>z/((2^n.val*n.val.factorial : ℕ) : ℝ))
  exact original_stream_gaussian_eq_marked_family σ κ next (walkLength r l) d m hd hcal

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

/-- The literal raw root-pair branch keeps ALL original signed source
profiles and response modes in one exact Gaussian marked-gap identity.
No orientation resummation or MP estimate has been applied. -/
theorem integral_rawRootPairSourceResponse_trace_eq_markedGap_gaussian
    {K d m : ℕ} (σ : Fin K→ FramedShape)
    (hσ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0< K) (hd : 0< d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>rawRootPairSourceResponse (σ b) γ N v)).prod.trace
        ∂gaussianSample d m)=
      ∑r : Fin K→ Fin (N+1),(∏b,(-1 : ℝ)^(r b).val) *
        (∑k : Fin K→ Fin 3,∑q : Fin K→ Fin (N+1),
          markedGapGaussianStreamMass σ k nextIndex (fun b=>(r b).val)
            (fun b=>(q b).val) d m γ *
              ∏b,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
                (gramIndependentGapWeightSeries d m *
                  (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val)) := by
  have he:=integral_rawRootPairSourceResponse_trace_eq_retained_collisions (d:=d) (m:=m) σ hσ γ N hK
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun z : ℝ=>z * ∏b,
    mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-(r b).val))
      (gramIndependentGapWeightSeries d m *
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val))
    (retainedCollisionStreamMass_gaussian_eq_markedGap σ k nextIndex
      (fun b=>(r b).val) (fun b=>(q b).val) d m hd hcal)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
