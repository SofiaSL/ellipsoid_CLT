import graph.multi.walk.source_model
import graph.offdiag.schur.source.label_equiv
import graph.offdiag.schur.source.physical

/-!
# Tracefree sector sum

This module collects the following parts, each in its own section:

- `multi_walk_chart`: Exact full-color global chart of both actual Schur source sectors. Every retained source and output factor remains present, also at degree zero.
- `output_row_chart`: The two genuine first-Hermite colors next to an output root
- `tracefree_sector_sum`: Only the genuine second-Hermite sectors survive traceless outputs
-/

/-! ## `multi_walk_chart` -/

section

/-! Exact full-color global chart of both actual Schur source sectors.
Every retained source and output factor remains present, also at degree zero. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.MultiWalkChart
open InitialWrapHermite
variable {I : Type}

abbrev SourceFactor (τ : I → FramedShape) :=
  (Σ b : I, (Fin (τ b).squares × Fin ((τ b).interior+2)) ⊕ Fin 2) ⊕ I

def sourceDegree (τ : I → FramedShape) (s : I → Fin 2) : SourceFactor τ → ℕ
  | .inl ⟨b,.inl f⟩ => (τ b).edge f.1 f.2
  | .inl ⟨_,.inr _⟩ => 1
  | .inr b => VerticalDiagonalMixedRootWick.rootDegree (s b)

def sourceAttachment (τ : I → FramedShape) :
    SourceFactor τ → MultiWalkSource.Attachment (VerticalRootPairGramWick.SourceRows τ) I
  | .inl ⟨b,.inl f⟩ => .inl ⟨b,f.1⟩
  | .inl ⟨b,.inr _⟩ => .inr (b,1)
  | .inr b => .inr (b,0)

def factorEquiv (τ : I → FramedShape) (l : I → ℕ) :
    MultiWalkSource.Factor (SourceFactor τ) I l ≃ Factor τ l where
  toFun
    | .inl (.inl ⟨b,f⟩) => .inl ⟨b,.inl f⟩
    | .inl (.inr b) => .inr b
    | .inr ⟨b,f⟩ => .inl ⟨b,.inr f⟩
  invFun
    | .inl ⟨b,.inl f⟩ => .inl (.inl ⟨b,f⟩)
    | .inl ⟨b,.inr f⟩ => .inr ⟨b,f⟩
    | .inr b => .inl (.inr b)
  left_inv f := by
    cases f with
    | inl f => cases f with
      | inl f => rcases f with ⟨b,f⟩;rfl
      | inr b => rfl
    | inr f => rcases f with ⟨b,f⟩;rfl
  right_inv f := by
    cases f with
    | inl f => rcases f with ⟨b,f⟩;cases f <;> rfl
    | inr b => rfl

theorem factorEquiv_degree (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (f : MultiWalkSource.Factor (SourceFactor τ) I l) :
    sectorDegree τ l s (factorEquiv τ l f)=MultiWalkSource.degree (sourceDegree τ s) l f := by
  cases f with
  | inl f => cases f with
    | inl f => rcases f with ⟨b,f⟩;cases f <;> rfl
    | inr b => rfl
  | inr f => rfl

theorem factorEquiv_row (τ : I → FramedShape) (l : I → ℕ)
    (f : MultiWalkSource.Factor (SourceFactor τ) I l) :
    factorRow τ l (factorEquiv τ l f)=MultiWalkSource.factorRow (sourceAttachment τ) l f := by
  cases f with
  | inl f => cases f with
    | inl f =>
      rcases f with ⟨b,f⟩
      cases f with
      | inl f => rfl
      | inr u => simp [factorEquiv,factorRow,MultiWalkSource.factorRow,
          sourceAttachment,MultiWalkSource.attachRow]
    | inr b => rfl
  | inr f => rfl

noncomputable def slotEquiv (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ) :
    GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l) ≃
      GlobalSlots (sectorDegree τ l s) :=
  OriginalColorChart.slotEquiv _ _ (factorEquiv τ l) (factorEquiv_degree τ s l)

theorem slotEquiv_factor (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l)) :
    (slotEquiv τ s l z).1=factorEquiv τ l z.1 := rfl

noncomputable def rawPairingEquiv (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ) :
    MultiWalkSource.RawPairing (sourceDegree τ s) l ≃ RawPairing τ l s :=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv τ l) (factorEquiv_degree τ s l)

theorem rawPairingEquiv_mate (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l)
    (z : GlobalSlots (MultiWalkSource.degree (sourceDegree τ s) l)) :
    (rawPairingEquiv τ s l P).val (slotEquiv τ s l z)=slotEquiv τ s l (P.val z) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv τ l) (factorEquiv_degree τ s l) P z

theorem rowSetoid_eq (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) :
    MultiWalkSource.rowSetoid (sourceDegree τ s) (sourceAttachment τ) l P=
      rowSetoid τ l s (rawPairingEquiv τ s l P) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z =>
      have hh:=rowSetoid_mate τ l s (rawPairingEquiv τ s l P) (slotEquiv τ s l z)
      rw [rawPairingEquiv_mate,slotEquiv_factor,slotEquiv_factor,
        factorEquiv_row,factorEquiv_row] at hh
      exact hh
  · apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z =>
      obtain ⟨w,rfl⟩:=(slotEquiv τ s l).surjective z
      rw [rawPairingEquiv_mate,slotEquiv_factor,slotEquiv_factor,
        factorEquiv_row,factorEquiv_row]
      exact MultiWalkSource.rowSetoid_mate _ _ _ P w

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.MultiWalkChart

end

/-! ## `output_row_chart` -/

section

/-! # The two genuine first-Hermite colors next to an output root

At path length zero these are the original source boundary factors. At
positive length they are the two left factors of the actual first Gram
edge. Their coordinates are distinct from genuine source/Gram labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

private def outputRowCopy (τ : I→ FramedShape) (l : I→ℕ) : Row τ l→ I:=Sum.elim Sigma.fst Sigma.fst
private def outputFactorCopy (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ I:=Sum.elim Sigma.fst id

private theorem outputRowCopy_factorRow (τ : I→ FramedShape) (l : I→ℕ) (f : Factor τ l) :
    outputRowCopy τ l (factorRow τ l f)=outputFactorCopy τ l f:=by
  cases f with
  | inr b=>rfl
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inr g=>rfl
    | inl f=>cases f <;> rfl

def outputNeighborFactor (τ : I→ FramedShape) (l : I→ℕ) (b : I) (u : Fin 2) : Factor τ l:=
  if h : l b=0 then .inl ⟨b,.inl (.inr u)⟩
  else .inl ⟨b,.inr (⟨0,Nat.pos_of_ne_zero h⟩,⟨u.val,by have h:=u.isLt;omega⟩)⟩

theorem outputNeighborFactor_degree (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (u : Fin 2) : sectorDegree τ l s (outputNeighborFactor τ l b u)=1:=by
  unfold outputNeighborFactor
  split_ifs <;> rfl

/-- Every nonroot factor over the actual output row is one of these two
original first-Hermite colors; no numerical row injectivity is used. -/
theorem outputNeighborFactor_covers (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (f : Factor τ l) (hr : factorRow τ l f=.inr ⟨b,0⟩) (hf : f≠.inr b) :
    ∃u : Fin 2,outputNeighborFactor τ l b u=f:=by
  have hb:=congrArg (outputRowCopy τ l) hr
  rw [outputRowCopy_factorRow] at hb
  cases f with
  | inr b'=>
    change b'=b at hb
    subst b'
    exact False.elim (hf rfl)
  | inl f=>
    rcases f with ⟨b',f⟩
    change b'=b at hb
    subst b'
    cases f with
    | inl f=>
      cases f with
      | inl f=>cases hr
      | inr v=>
        change (Sum.inr (⟨b,Fin.last (l b)⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l)=.inr ⟨b,0⟩ at hr
        have h0:=congrArg (fun q : VerticalRootPairGramWick.WalkRows l=>q.2.val) (Sum.inr.inj hr)
        change l b=0 at h0
        exact ⟨v,by simp only [outputNeighborFactor,dite_eq_left h0]⟩
    | inr f=>
      rcases f with ⟨e,v⟩
      change (Sum.inr (⟨b,if v.val<2 then e.castSucc else e.succ⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l)=
        .inr ⟨b,0⟩ at hr
      have hh:=congrArg (fun q : VerticalRootPairGramWick.WalkRows l=>q.2.val) (Sum.inr.inj hr)
      by_cases hv : v.val<2
      · simp only [hv,ite_true] at hh
        change e.val=0 at hh
        have h0 : l b≠0:=by have he:=e.isLt;omega
        refine ⟨⟨v.val,hv⟩,?_⟩
        simp only [outputNeighborFactor,dite_eq_right h0]
        apply congrArg (fun g : Fin (l b)×Fin 4=>(Sum.inl ⟨b,Sum.inr g⟩ : Factor τ l))
        apply Prod.ext
        · exact Fin.ext hh.symm
        · rfl
      · simp only [hv,ite_false] at hh
        change e.val+1=0 at hh
        omega

/-- Distinct original endpoint ports retain distinct coordinate labels,
including the zero-length source-boundary chart. -/
theorem outputNeighborFactor_coordinate_injective
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (hD : ∀b e,(D b e).1≠(D b e).2) (b : I) : Function.Injective
      (fun u : Fin 2=>
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) x (outputNeighborFactor τ l b u)).2):=by
  intro u v h
  by_cases h0 : l b=0
  · have hc : C b ⟨u.val,by have hu:=u.isLt;omega⟩=
        C b ⟨v.val,by have hv:=v.isLt;omega⟩:=by
      simpa only [outputNeighborFactor,dite_eq_left h0,VerticalDiagonalMixedRootWick.coordinate,
        schurSourceProductCoordinate,schurSourceCoordinate,Sum.elim_inl,Sum.elim_inr] using h
    exact Fin.ext (congrArg (fun c : Fin ((τ b).interior+2)=>c.val) ((C b).injective hc))
  · fin_cases u <;> fin_cases v
    · rfl
    · exfalso
      apply hD b ⟨0,Nat.pos_of_ne_zero h0⟩
      simpa [outputNeighborFactor,h0,VerticalDiagonalMixedRootWick.coordinate,
        schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
        VerticalRootPairGramWick.pathLabels] using h
    · exfalso
      apply hD b ⟨0,Nat.pos_of_ne_zero h0⟩
      simpa [outputNeighborFactor,h0,VerticalDiagonalMixedRootWick.coordinate,
        schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
        VerticalRootPairGramWick.pathLabels] using h.symm
    · rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `tracefree_sector_sum` -/

section

/-! # Only the genuine second-Hermite sectors survive traceless outputs

The scalar constant sectors vanish by their actual projector coefficient.
This is an exact finite-sum identity, retaining all cross-copy Wick mates.
-/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {I : Type*} [Fintype I] {d m : ℕ}

theorem schurSourceProjectedCoefficient_zero_of_inactive
    (a : Fin d) (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (b : I) (hb : (x b).1≠0) :
    schurSourceProjectedCoefficient (fun _ : I=>some a) x=0:=by
  unfold schurSourceProjectedCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  simp only [schurSourceProjectedRootWeight,ite_eq_right hb]

/-- This removes zero-coefficient sectors rather than paying an
independent binary choice for each actual trace-free output root. -/
theorem sum_schurSourceProjectedCoefficient_traceFree (a : Fin d)
    (F : VerticalDiagonalMixedRootWick.Assignment I d→ℝ) :
    (∑x : VerticalDiagonalMixedRootWick.Assignment I d,
      schurSourceProjectedCoefficient (fun _ : I=>some a) x*F x)=
      ∑c : I→ Fin d,(∏b : I,traceFreeDiagonalWeight a (c b))*F (fun b=>(0,c b)):=by
  let E:=Equiv.arrowProdEquivProdArrow I (fun _=>Fin 2) (fun _=>Fin d)
  have he:=E.symm.sum_comp (fun x=>schurSourceProjectedCoefficient (fun _ : I=>some a) x*F x)
  rw [←he,Fintype.sum_prod_type]
  change (∑s : I→ Fin 2,∑c : I→ Fin d,
    schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,c b))*F (fun b=>(s b,c b)))=_
  rw [Finset.sum_eq_single (fun _ : I=>(0 : Fin 2))]
  · simp only [schurSourceProjectedCoefficient,schurSourceProjectedRootWeight,ite_true]
  · intro s _ hs
    have h : ∃b : I,s b≠0:=by
      by_contra hn
      apply hs
      funext b
      by_contra hb
      exact hn ⟨b,hb⟩
    obtain ⟨b,hb⟩:=h
    apply Finset.sum_eq_zero
    intro c _
    rw [schurSourceProjectedCoefficient_zero_of_inactive a _ b hb,zero_mul]
  · simp

/-- The actual coupled trace-free Schur numerator uses only the original
all-H₂ root sector, with exact original-source Gaussian normalization. -/
theorem integral_traceFreeSchurSourcePathProduct_eq_count (hd : d≠0)
    (τ : I→ FramedShape) (l : I→ℕ)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (a : Fin d) :
    (∫v : Fin m→ Fin d→ℝ,
      (∏b,diagonalSchurSourcePathTerm (τ b) v (S b) (C b) (A b) (D b) (some a))
        ∂gaussianSample d m)=
      ∑c : I→ Fin d,(∏b : I,traceFreeDiagonalWeight a (c b))*
        (Nat.card (SchurSourceProductPairing τ l S C A D (fun b=>(0,c b))) : ℝ)*
          (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+l b+1))):=by
  rw [integral_diagonalSchurSourcePathProduct_eq_count hd τ l hrows S C A D (fun _=>some a)]
  simp_rw [mul_assoc]
  exact sum_schurSourceProjectedCoefficient_traceFree a
    (fun x=>(Nat.card (SchurSourceProductPairing τ l S C A D x) : ℝ)*
      (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+l b+1))))

end EllipsoidFitting.Graph.CompressedLiftGram

end
