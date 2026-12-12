import graph.offdiag.schur.actual.run_ladder_embedding
import graph.offdiag.gram.pure.detector_ratio
import graph.offdiag.schur.inverse.mixed_geometric_envelope

/-!
# Barecycle physical pointing

This module collects the following parts, each in its own section:

- `seeded_run_ladder`: One genuine entering mate pins the diagonal normal-run alphabet
- `barecycle_physical_pointing`: INERT74. Literal actual pure-cycle pointing and complete physical orientation weight. Periodic configurations are handled by the already checked source-root double count, not a free cyclic action.
-/

/-! ## `seeded_run_ladder` -/

section

/-! # One genuine entering mate pins the diagonal normal-run alphabet

The fixed seed is an actual original Wick edge. Its literal target row
pins receiver kind/copy/depth, and its target circle pins the entering
circle. The resulting actual map belongs to the already proved rooted
ladder alphabet of size at most2^N. No per-row address is supplied.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
open VerticalRootPairGramWick (literalStemRunRow literalStemRunCircle normalFiberPartner normalFiberPartner_spec)
variable {I : Type*} [Fintype I] {d m : ℕ}

omit [Fintype I] in
theorem stemReceiverPhysical_injective (σ : I→ FramedShape) (r l : I→ℕ) :
    Function.Injective (stemReceiverPhysical σ r l):=by
  intro Y Y' h
  cases Y with
  | inl Y=>
    rcases Y with ⟨b,a⟩
    cases Y' with
    | inr Y'=>cases h
    | inl Y'=>
      rcases Y' with ⟨b',a'⟩
      have hb:=congrArg Sigma.fst (Sum.inl.inj h)
      change b=b' at hb
      subst b'
      have hv:=congrArg (fun z : EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceRows (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r)=>z.2.val) (Sum.inl.inj h)
      change a.val=a'.val at hv
      exact congrArg (fun a : Fin (r b+1)=>(Sum.inl ⟨b,a⟩ : StemReceiverRow r l)) (Fin.ext hv)
  | inr Y=>
    rcases Y with ⟨b,a⟩
    cases Y' with
    | inl Y'=>cases h
    | inr Y'=>
      rcases Y' with ⟨b',a'⟩
      have hb:=congrArg Sigma.fst (Sum.inr.inj h)
      change b=b' at hb
      subst b'
      have hv:=congrArg (fun z : EllipsoidFitting.Graph.VerticalRootPairGramWick.WalkRows l=>z.2.val) (Sum.inr.inj h)
      change a.val+1=a'.val+1 at hv
      exact congrArg (fun a : Fin (l b)=>(Sum.inr ⟨b,a⟩ : StemReceiverRow r l)) (Fin.ext (by omega))

omit [Fintype I] in
theorem receiverLadderRow_tag (r l : I→ℕ) (T : I⊕I) (a : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T)) :
    VerticalRootPairGramWick.stemReceiverTag r l (receiverLadderRow r l T a)=T:=by
  cases T <;> rfl

omit [Fintype I] in
theorem receiverLadderRow_injective (r l : I→ℕ) (T : I⊕I) :
    Function.Injective (receiverLadderRow r l T):=by
  intro a a' h
  have hv:=congrArg (VerticalRootPairGramWick.stemReceiverDepth r l) h
  cases T <;> exact Fin.ext hv

omit [Fintype I] in
/-- One canonical receiver row has exactly one original slot at any of
its physical circles. This is the local raw-mate faithfulness step. -/
theorem receiver_actual_slot_eq_of_row_circle
    (σ : I→ FramedShape) (r l : I→ℕ) (s : I→ Fin 2) (T : I⊕I)
    (a : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T))
    (z z' : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l s))
    (hz : factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1=stemReceiverPhysical σ r l (receiverLadderRow r l T a))
    (hz' : factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z'.1=stemReceiverPhysical σ r l (receiverLadderRow r l T a))
    (hc : factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1=factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z'.1) : z=z':=by
  obtain ⟨u,hu⟩:=receiverLadderRowSlot_covers σ r l s T a z hz
  obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r l s T a z' hz'
  rw [←hu,←hv,receiverLadderRowSlot_circle,receiverLadderRowSlot_circle] at hc
  have hp:=receiverLadderCircle_injective σ r l T hc
  have hval:=congrArg (fun c : Fin (2*EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T+2)=>c.val) hp
  change 2*a.val+u.val=2*a.val+v.val at hval
  have huv : u=v:=Fin.ext (by omega)
  subst v
  exact hu.symm.trans hv

theorem exists_actual_seeded_normal_run_ladder
    (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (hshape : ∀b (q : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares),
      ∑c : Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2),(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge q c=4)
    (b : I) (offset n : ℕ) (hN : 2≤ n+1) (hbudget : offset+(n+1)≤ r b+1)
    (hrows : ∀a : Fin (n+1),Nat.card {Y : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A Y=S b (literalStemRunRow σ r b offset n hbudget a)}=2)
    (hprotect : ∀a : Fin (n+1),S b (literalStemRunRow σ r b offset n hbudget a)
      ∉protectedSourceSampleLabels σ r l S A)
    (hcircles : ∀c : Fin (2*(n+1)+2),Nat.card {t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x t=C b (literalStemRunCircle σ r b offset n hbudget c)}=2)
    (hboundary : ∀(c : Fin (2*(n+1)+2))(j : I)(u : Fin 2),
      C b (literalStemRunCircle σ r b offset n hbudget c)≠C j ⟨u.val,by have hu:=u.isLt;omega⟩)
    (u0 : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩))
    (hu0 : u0.1=literalStemRunCircle σ r b offset n hbudget ⟨0,by omega⟩)
    (T : I⊕I) (a0 : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T)) (c0 : Fin (2*EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T+2))
    (z0 : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(x j).1)))
    (hzr : factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z0.1=stemReceiverPhysical σ r l (receiverLadderRow r l T a0))
    (hzc : factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z0.1=receiverLadderCircle σ r l T c0)
    (hseed : W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b
      (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩) u0)=z0) :
    ∃e : RootedLadderMaps (n+1) (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T) hN a0 c0,
      (∀a,stemReceiverPhysical σ r l (receiverLadderRow r l T (e.val.1 a))=
        normalFiberPartner (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A)
          (.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)) ∧
      (∀c,receiverLadderCircle σ r l T (e.val.2 c)=normalFiberPartner
        (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x)
          (.inl ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩)) ∧
      (∀a,∀u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a),
        factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b
          (literalStemRunRow σ r b offset n hbudget a) u)).1=
            stemReceiverPhysical σ r l (receiverLadderRow r l T (e.val.1 a))):=by
  obtain ⟨T',R,E,hR,hE,hInc,hW,hOrient⟩:=exists_actual_normal_run_ladder_embedding σ r l S C A D x W
    hshape b offset n hbudget hrows hprotect hcircles hboundary
  have hphys : stemReceiverPhysical σ r l (receiverLadderRow r l T' (R ⟨0,by omega⟩))=
      stemReceiverPhysical σ r l (receiverLadderRow r l T a0):=
    (hW ⟨0,by omega⟩ u0).symm.trans
      ((congrArg (fun z : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(x j).1))=>
        factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1) hseed).trans hzr)
  have hrecv:=stemReceiverPhysical_injective σ r l hphys
  have hT:=congrArg (VerticalRootPairGramWick.stemReceiverTag r l) hrecv
  rw [receiverLadderRow_tag,receiverLadderRow_tag] at hT
  subst T'
  have hR0 : R ⟨0,by omega⟩=a0:=receiverLadderRow_injective r l T hrecv
  let p0:=normalFiberPartner (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x)
    (.inl ⟨b,literalStemRunCircle σ r b offset n hbudget ⟨0,by omega⟩⟩)
  have hp:=normalFiberPartner_spec (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x)
    (.inl ⟨b,literalStemRunCircle σ r b offset n hbudget ⟨0,by omega⟩⟩) (hcircles ⟨0,by omega⟩)
  have ht : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x (.inl ⟨b,u0.1⟩) p0:=by
    rw [hu0]
    exact ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
  have hu2 : 2≤ u0.1.val:=by
    rw [hu0]
    by_contra h
    have hv : (literalStemRunCircle σ r b offset n hbudget ⟨0,by omega⟩).val<2:=by omega
    exact hboundary ⟨0,by omega⟩ b ⟨_,hv⟩ rfl
  have hmate:=source_interior_circle_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b
    (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩) u0 hu2 p0 ht
  have he0 : receiverLadderCircle σ r l T (E ⟨0,by omega⟩)=receiverLadderCircle σ r l T c0:=
    (hE ⟨0,by omega⟩).trans (hmate.symm.trans
      ((congrArg (fun z : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(x j).1))=>
        factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1) hseed).trans hzc))
  have hE0 : E ⟨0,by omega⟩=c0:=receiverLadderCircle_injective σ r l T he0
  exact ⟨⟨(R,E),hR0,hE0,hInc,hOrient⟩,hR,hE,hW⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `barecycle_physical_pointing` -/

section

/-! INERT74. Literal actual pure-cycle pointing and complete physical
orientation weight. Periodic configurations are handled by the already
checked source-root double count, not a free cyclic action. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse MPForcedRecurrence

private theorem bareCycle_rootFunctional_C_mul (p : ℝ[X]) (S : PowerSeries ℝ) (a : ℝ) :
    mpSeriesRootFunctional p (PowerSeries.C a*S)=a*mpSeriesRootFunctional p S := by
  unfold mpSeriesRootFunctional
  simp only [PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- This is the complete literal orientation sum with its genuine
finite d proper pair count d(d-1), not a numerical independent-color model. -/
theorem gramIndependentCycleWeightSeries_eq_physical_kernel
    (ell d m : ℕ) (hell : 0 < ell) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramIndependentCycleWeightSeries ell d m=
      PowerSeries.C ((gramFiniteFeatureScale d*γ)^ell)*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell) := by
  unfold gramIndependentCycleWeightSeries
  rw [gramBareCycleGeneratedColorWeight_sum_orientations ell hell d m hd hcal]

/-- Exact actual original pure slice, including its nonfree k/(2ell)
source-pointing normalization. The complete original polynomial stays signed. -/
theorem gramActualPureSliceFunctional_eq_physical_pointing
    (ell d m : ℕ) (hell : 2 ≤ ell) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramActualPureSliceFunctional ell d m p=
      (((2*ell : ℕ) : ℝ)⁻¹)*
        ((gramFiniteFeatureScale d*γ)^ell*
          mpSeriesRootFunctional p
            ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell))) := by
  rw [gramActualPureSliceFunctional_eq_independent ell d m hell]
  change (((2*ell : ℕ) : ℝ)⁻¹)*mpSeriesRootFunctional p
    (gramIndependentCycleWeightSeries ell d m)=_
  rw [gramIndependentCycleWeightSeries_eq_physical_kernel ell d m (by omega) hd hcal,
    bareCycle_rootFunctional_C_mul]

/-- The source denominator is exactly2ell, even for periodic original
words; no orbit size or selected-image replacement appears. -/
theorem gramActualPureSliceFunctional_source_pointing
    (ell d m : ℕ) (hell : 2 ≤ ell) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    (((2*ell : ℕ) : ℝ))*gramActualPureSliceFunctional ell d m p=
      (gramFiniteFeatureScale d*γ)^ell*mpSeriesRootFunctional p
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(2*ell)) := by
  have hden : (((2*ell : ℕ) : ℝ))≠0:=by exact_mod_cast (by omega : 2*ell≠0)
  rw [gramActualPureSliceFunctional_eq_physical_pointing ell d m hell hd hcal,
    ←mul_assoc,mul_inv_cancel₀ hden,one_mul]

/-- The physical bare-cycle weight cancels the full2ell response order;
the unfunded cycle length retains its geometric decay. -/
theorem gramActualPureSliceFunctional_inverse_pointed_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N ell : ℕ) (hell : 2 ≤ ell) :
    |gramActualPureSliceFunctional ell d m (mpInversePolynomial γ N)| ≤ 
      (((2*ell : ℕ) : ℝ)⁻¹)*((4*(31 : ℝ)^4)*(31/32 : ℝ)^(2*ell)) := by
  rw [gramActualPureSliceFunctional_eq_physical_pointing ell d m hell (by omega) hcal,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (gramActualBareCycle_inverse_root_abs_le hd hm hcal hγ hγ1 N ell (by omega))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem gramActualPureSliceFunctional_inverse_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N ell : ℕ) (hell : 2 ≤ ell) :
    |gramActualPureSliceFunctional ell d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^(2*ell) := by
  have hb:=gramActualPureSliceFunctional_inverse_pointed_geometric_abs_le
    hd hm hcal hγ hγ1 N ell hell
  have hden : (1 : ℝ) ≤ ((2*ell : ℕ) : ℝ):=by exact_mod_cast (by omega : 1 ≤ 2*ell)
  have hi : (((2*ell : ℕ) : ℝ)⁻¹) ≤ 1:=by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hden
  exact hb.trans ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (one_mul _))

/-- This controls precisely the checked actual no-attachment positive
pure sector, with all lengths and all original numerical weights retained.
It is not the complete positive-defect mean or a bound on the marked sector. -/
theorem gramActualPurePositiveInverseMoment_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N : ℕ) :
    |gramActualPurePositivePolynomialMoment d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*17 := by
  have hdeg : (mpInversePolynomial γ N).natDegree ≤ 2*(N+1):=
    (mpInversePolynomial_natDegree_le γ N).trans (by omega)
  rw [gramActualPurePositivePolynomialMoment_eq_slices N d m _ hdeg]
  have hterm (r : ℕ) (hr : r∈Finset.range (N+1)) :
      |if r=0 then 0 else gramActualPureSliceFunctional (r+1) d m (mpInversePolynomial γ N)| ≤ 
      (4*(31 : ℝ)^4)*((31/32 : ℝ)^2)^r := by
    by_cases hr0 : r=0
    · rw [ite_eq_left hr0,abs_zero]
      positivity
    · rw [ite_eq_right hr0]
      have hb:=gramActualPureSliceFunctional_inverse_geometric_abs_le
        hd hm hcal hγ hγ1 N (r+1) (by omega)
      have hp : (31/32 : ℝ)^(2*(r+1)) ≤ ((31/32 : ℝ)^2)^r := by
        rw [show 2*(r+1)=2*r+2 by omega,pow_add,pow_mul]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  calc
    _ ≤ ∑r∈Finset.range (N+1),
      |if r=0 then 0 else gramActualPureSliceFunctional (r+1) d m (mpInversePolynomial γ N)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑r∈Finset.range (N+1),(4*(31 : ℝ)^4)*((31/32 : ℝ)^2)^r :=
      Finset.sum_le_sum hterm
    _=(4*(31 : ℝ)^4)*(∑r∈Finset.range (N+1),((31/32 : ℝ)^2)^r) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (4*(31 : ℝ)^4)*17 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg:=finite_geometric_mass_le (sq_nonneg (31/32 : ℝ))
        (by norm_num : (31/32 : ℝ)^2 < 1) (Finset.range (N+1))
      exact hg.trans (by norm_num)

end EllipsoidFitting.Graph.CompressedLiftGram

end
