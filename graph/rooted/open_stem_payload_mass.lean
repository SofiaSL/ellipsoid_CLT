import graph.iso_gluing
import graph.clean.unpaired_budget

/-!
# Open stem payload mass

This module collects the following parts, each in its own section:

- `stem_iso_restriction`: Removing one actual clean stem square from a rooted isomorphism
- `open_stem_payload_mass`: A sharp alphabet for a genuine rooted open stem
-/

/-! ## `stem_iso_restriction` -/

section

/-! # Removing one actual clean stem square from a rooted isomorphism

The distinguished outer-left incidence identifies the new square. The old
vertex permutations restrict literally; the inner pair then determines the
one direct/reversed orientation. This is an injection of genuine graph
isomorphisms, with no supplied decoder or normal-component coverage premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload
open BipartiteShape

private theorem removeZero_pred {n m : ℕ} (e : Fin (n+1)≃Fin (m+1))
    (h0 : e 0=0) (a : Fin (n+1)) : a≠0 ↔ e a≠0 := by
  constructor
  · intro h h'
    exact h (e.injective (h'.trans h0.symm))
  · intro h h'
    exact h (by rw [h',h0])

def removeZero {n m : ℕ} (e : Fin (n+1)≃Fin (m+1)) (h0 : e 0=0) : Fin n≃Fin m :=
  (finSuccAboveEquiv (0 : Fin (n+1))).trans
    ((e.subtypeEquiv (removeZero_pred e h0)).trans
      (finSuccAboveEquiv (0 : Fin (m+1))).symm)

theorem removeZero_succ {n m : ℕ} (e : Fin (n+1)≃Fin (m+1)) (h0 : e 0=0)
    (a : Fin n) : (removeZero e h0 a).succ=e a.succ := by
  have h:=congrArg Subtype.val
    ((finSuccAboveEquiv (0 : Fin (m+1))).apply_symm_apply
      ((e.subtypeEquiv (removeZero_pred e h0)) (finSuccAboveEquiv (0 : Fin (n+1)) a)))
  change (removeZero e h0 a).succ=e a.succ at h
  exact h

private theorem removeZero_zero {n m : ℕ} (e : Fin (n+2)≃Fin (m+2))
    (h0 : e 0=0) (h1 : e (0 : Fin (n+1)).succ=(0 : Fin (m+1)).succ) :
    removeZero e h0 0=0 := by
  apply Fin.succ_injective (m+1)
  exact (removeZero_succ e h0 0).trans h1

def wrapRoot (τ : FramedShape) : Fin τ.wrap.toShape.squares:=
  ⟨0,by change 0<τ.squares+1;omega⟩

theorem wrapIso_root {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    e.square (wrapRoot τ)=wrapRoot σ := by
  have h:=e.edge (wrapRoot τ) τ.wrap.toShape.left
  rw [e.left] at h
  change (if (e.square (wrapRoot τ)).val=0 then 1 else 0)=1 at h
  apply Fin.ext
  change (e.square (wrapRoot τ)).val=0
  by_contra hn
  simp only [hn,ite_false] at h
  omega

/-- The literal old square map, after deleting the unique new square. -/
def wrapOldSquare {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    Fin τ.squares≃Fin σ.squares:=removeZero e.square (wrapIso_root e)

/-- The literal old circle map, after deleting the two fixed outer circles. -/
def wrapOldCircle {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    Fin (τ.interior+2)≃Fin (σ.interior+2) :=
  removeZero (removeZero e.circle e.left) (removeZero_zero e.circle e.left e.right)

theorem wrapOldSquare_succ {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape)
    (a : Fin τ.squares) : (wrapOldSquare e a).succ=e.square a.succ :=
  removeZero_succ e.square (wrapIso_root e) a

theorem wrapOldCircle_succ_succ {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape)
    (c : Fin (τ.interior+2)) : (wrapOldCircle e c).succ.succ=e.circle c.succ.succ := by
  have h:=removeZero_succ (removeZero e.circle e.left)
    (removeZero_zero e.circle e.left e.right) c
  exact (congrArg Fin.succ h).trans (removeZero_succ e.circle e.left c.succ)

private theorem wrap_index_old (τ : FramedShape) (a : Fin τ.squares)
    (c : Fin (τ.interior+2)) : τ.wrap.toShape.index a.succ c.succ.succ=τ.toShape.index a c := by
  simp [FramedShape.toShape,FramedShape.wrap,FramedShape.value,a.isLt,c.isLt]

theorem wrapOld_edge {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape)
    (a : Fin τ.squares) (c : Fin (τ.interior+2)) :
    σ.toShape.index (wrapOldSquare e a) (wrapOldCircle e c)=τ.toShape.index a c := by
  have h:=e.edge a.succ c.succ.succ
  rw [←wrapOldSquare_succ,←wrapOldCircle_succ_succ,wrap_index_old,wrap_index_old] at h
  exact h

private theorem wrapOldCircle_lt_two {τ σ : FramedShape}
    (e : Iso τ.wrap.toShape σ.wrap.toShape) (c : Fin (τ.interior+2)) :
    (wrapOldCircle e c).val<2 ↔ c.val<2 := by
  have h:=e.edge (wrapRoot τ) c.succ.succ
  rw [wrapIso_root,←wrapOldCircle_succ_succ] at h
  change (if (wrapOldCircle e c).val+1+1<4 then 1 else 0)=
    (if c.val+1+1<4 then 1 else 0) at h
  by_cases ha : (wrapOldCircle e c).val<2 <;> by_cases hc : c.val<2 <;>
    have ha' : ((wrapOldCircle e c).val+1+1<4 ↔ (wrapOldCircle e c).val<2) := by omega
  all_goals
    have hc' : (c.val+1+1<4 ↔ c.val<2) := by omega
    simp only [ha',hc',ha,hc,ite_true,ite_false] at h ⊢
    all_goals omega

private theorem wrapOld_boundaries {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    (wrapOldCircle e τ.toShape.left=σ.toShape.left ∧
      wrapOldCircle e τ.toShape.right=σ.toShape.right) ∨
    (wrapOldCircle e τ.toShape.right=σ.toShape.left ∧
      wrapOldCircle e τ.toShape.left=σ.toShape.right) := by
  have h0 : (wrapOldCircle e τ.toShape.left).val<2 :=
    (wrapOldCircle_lt_two e τ.toShape.left).mpr (by change (0 : ℕ)<2;decide)
  have h1 : (wrapOldCircle e τ.toShape.right).val<2 :=
    (wrapOldCircle_lt_two e τ.toShape.right).mpr (by change (1 : ℕ)<2;decide)
  have hne : wrapOldCircle e τ.toShape.left≠wrapOldCircle e τ.toShape.right :=
    fun h=>τ.boundary_distinct ((wrapOldCircle e).injective h)
  have hvals : (wrapOldCircle e τ.toShape.left).val≠(wrapOldCircle e τ.toShape.right).val :=
    fun h=>hne (Fin.ext h)
  by_cases hz : (wrapOldCircle e τ.toShape.left).val=0
  · left
    constructor
    · exact Fin.ext hz
    · apply Fin.ext
      change (wrapOldCircle e τ.toShape.right).val=1
      omega
  · right
    constructor
    · apply Fin.ext
      change (wrapOldCircle e τ.toShape.right).val=0
      omega
    · apply Fin.ext
      change (wrapOldCircle e τ.toShape.left).val=1
      omega

/-- One retained inner boundary determines the direct/reversed payload. -/
noncomputable def restrictWrapIso {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    Iso τ.toShape σ.toShape ⊕ Iso τ.toShape.transpose σ.toShape := by
  classical
  by_cases h : wrapOldCircle e τ.toShape.left=σ.toShape.left
  · refine Sum.inl {
      square := wrapOldSquare e
      circle := wrapOldCircle e
      left := h
      right := ?_
      edge := wrapOld_edge e }
    rcases wrapOld_boundaries e with h' | h'
    · exact h'.2
    · exact False.elim (σ.boundary_distinct (h.symm.trans h'.2))
  · refine Sum.inr {
      square := wrapOldSquare e
      circle := wrapOldCircle e
      left := ?_
      right := ?_
      edge := wrapOld_edge e }
    · rcases wrapOld_boundaries e with h' | h'
      · exact False.elim (h h'.1)
      · exact h'.1
    · rcases wrapOld_boundaries e with h' | h'
      · exact False.elim (h h'.1)
      · exact h'.2

private def restrictionVertices {τ σ : FramedShape} :
    (Iso τ.toShape σ.toShape ⊕ Iso τ.toShape.transpose σ.toShape)→
      (Fin τ.squares≃Fin σ.squares)×(Fin (τ.interior+2)≃Fin (σ.interior+2)) :=
  Sum.elim (fun e=>(e.square,e.circle)) (fun e=>(e.square,e.circle))

private theorem restrictionVertices_apply {τ σ : FramedShape} (e : Iso τ.wrap.toShape σ.wrap.toShape) :
    restrictionVertices (restrictWrapIso e)=(wrapOldSquare e,wrapOldCircle e) := by
  unfold restrictWrapIso
  split <;> rfl

/-- No original vertex map is lost in rooted stripping. -/
theorem restrictWrapIso_injective (τ σ : FramedShape) :
    Function.Injective (@restrictWrapIso τ σ) := by
  intro e f h
  have hv:=congrArg restrictionVertices h
  rw [restrictionVertices_apply,restrictionVertices_apply] at hv
  have hs : wrapOldSquare e=wrapOldSquare f:=congrArg Prod.fst hv
  have hc : wrapOldCircle e=wrapOldCircle f:=congrArg Prod.snd hv
  apply Iso.ext
  · apply Equiv.ext
    intro a
    change Fin (τ.squares+1) at a
    refine Fin.cases ?_ (fun b=>?_) a
    · exact (wrapIso_root e).trans (wrapIso_root f).symm
    · exact (wrapOldSquare_succ e b).symm.trans
        ((congrArg Fin.succ (congrArg (fun g : Fin τ.squares≃Fin σ.squares=>g b) hs)).trans
          (wrapOldSquare_succ f b))
  · apply Equiv.ext
    intro c
    change Fin ((τ.interior+2)+2) at c
    refine Fin.cases ?_ (fun c=>?_) c
    · exact e.left.trans f.left.symm
    · refine Fin.cases ?_ (fun c=>?_) c
      · exact e.right.trans f.right.symm
      · exact (wrapOldCircle_succ_succ e c).symm.trans
          ((congrArg (fun z : Fin (σ.interior+2)=>z.succ.succ)
            (congrArg (fun g : Fin (τ.interior+2)≃Fin (σ.interior+2)=>g c) hc)).trans
              (wrapOldCircle_succ_succ f c))

/-- The two orientations are paid once per whole rooted square, rather than
an unrestricted per-slot matching alphabet. -/
theorem wrapIso_card_le (τ σ : FramedShape) :
    Fintype.card (Iso τ.wrap.toShape σ.wrap.toShape)≤
      Fintype.card (Iso τ.toShape σ.toShape)+Fintype.card (Iso τ.toShape.transpose σ.toShape) := by
  simpa only [Fintype.card_sum] using
    Fintype.card_le_of_injective (@restrictWrapIso τ σ) (restrictWrapIso_injective τ σ)

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `open_stem_payload_mass` -/

section

/-! # A sharp alphabet for a genuine rooted open stem

An r-square strip has two incoming and two outgoing circle ports. It is the
literal stem of the empty framed source, not a proper two-boundary cactus.
Rooted stripping counts its actual vertex isomorphisms by at most 2^r. All
strip incidences are first Hermite, so its aspect-weighted payload mass is at
most gamma^r, independent of an enlarged source vertex cap.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload
open BipartiteShape OriginalEstimatesProof

def emptyFrame : FramedShape:=⟨0,0,fun _ _=>0⟩

def openStem (r : ℕ) : FramedShape:=FramedShape.stem r emptyFrame

theorem openStem_boundarySymmetric (r : ℕ) : (openStem r).BoundarySymmetric :=
  FramedShape.stem_boundarySymmetric r (by intro a;rfl)

private noncomputable def reverseSourceIsoEquiv (τ σ : FramedShape) (hτ : τ.BoundarySymmetric) :
    Iso τ.toShape.transpose σ.toShape≃Iso τ.toShape σ.toShape where
  toFun e:=(τ.transposeIso hτ).trans e
  invFun e:=(τ.transposeIso hτ).symm.trans e
  left_inv e:=by
    apply Iso.ext
    · apply Equiv.ext
      intro a
      change e.square ((τ.transposeIso hτ).square ((τ.transposeIso hτ).square.symm a))=e.square a
      rw [Equiv.apply_symm_apply]
    · apply Equiv.ext
      intro a
      change e.circle ((τ.transposeIso hτ).circle ((τ.transposeIso hτ).circle.symm a))=e.circle a
      rw [Equiv.apply_symm_apply]
  right_inv e:=by
    apply Iso.ext
    · apply Equiv.ext
      intro a
      change e.square ((τ.transposeIso hτ).square.symm ((τ.transposeIso hτ).square a))=e.square a
      rw [Equiv.symm_apply_apply]
    · apply Equiv.ext
      intro a
      change e.circle ((τ.transposeIso hτ).circle.symm ((τ.transposeIso hτ).circle a))=e.circle a
      rw [Equiv.symm_apply_apply]

private theorem reverseSourceIso_card (τ σ : FramedShape) (hτ : τ.BoundarySymmetric) :
    Fintype.card (Iso τ.toShape.transpose σ.toShape)=Fintype.card (Iso τ.toShape σ.toShape) :=
  Fintype.card_congr (reverseSourceIsoEquiv τ σ hτ)

private theorem openStem_zero_iso_card_le_one :
    Fintype.card (Iso (openStem 0).toShape (openStem 0).toShape)≤1 := by
  apply Fintype.card_le_one_iff.mpr
  intro e f
  apply Iso.ext
  · apply Equiv.ext
    intro a
    exact Fin.elim0 a
  · apply Equiv.ext
    intro c
    change Fin 2 at c
    fin_cases c
    · exact e.left.trans f.left.symm
    · exact e.right.trans f.right.symm

/-- Actual rooted vertex maps have only two choices per complete square,
not an arbitrary four-slot permutation at each row. -/
theorem openStem_iso_card_le (r : ℕ) :
    Fintype.card (Iso (openStem r).toShape (openStem r).toShape)≤2^r := by
  induction r with
  | zero=>simpa only [pow_zero] using openStem_zero_iso_card_le_one
  | succ r ih=>
    have h:=wrapIso_card_le (openStem r) (openStem r)
    rw [reverseSourceIso_card (openStem r) (openStem r) (openStem_boundarySymmetric r)] at h
    change Fintype.card (Iso (openStem (r+1)).toShape (openStem (r+1)).toShape)≤_ at h
    have htwo : Fintype.card (Iso (openStem r).toShape (openStem r).toShape)+
        Fintype.card (Iso (openStem r).toShape (openStem r).toShape)≤2^r*2 := by omega
    exact (h.trans htwo).trans_eq (pow_succ 2 r).symm

/-- Every literal strip incidence is first Hermite or absent. -/
theorem openStem_edge_le_one (r : ℕ) : ∀a c : ℕ,(openStem r).edge a c≤1 := by
  induction r with
  | zero=>intro a c;simp [openStem,FramedShape.stem,emptyFrame]
  | succ r ih=>
    intro a c
    change ((openStem r).wrap).edge a c≤1
    simp only [FramedShape.wrap,FramedShape.value]
    split_ifs <;> first | exact ih _ _ | omega

/-- There are no independent Hermite ordinal choices along the open strip. -/
theorem openStem_incidencePerms_card (r : ℕ) :
    Fintype.card (CleanIncidencePerms (openStem r).toShape)=1 := by
  have hfactor (a : Fin (openStem r).squares) (c : Fin ((openStem r).interior+2)) :
      ((openStem r).toShape.index a c).factorial=1 := by
    have h:=openStem_edge_le_one r a.val c.val
    change (openStem r).edge a.val c.val≤1 at h
    have hz : (openStem r).edge a.val c.val=0 ∨ (openStem r).edge a.val c.val=1 := by omega
    rcases hz with hz | hz <;> simp [FramedShape.toShape,hz]
  simp only [CleanIncidencePerms,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin]
  change (∏a : Fin (openStem r).squares,∏c : Fin ((openStem r).interior+2),
    ((openStem r).toShape.index a c).factorial)=1
  simp_rw [hfactor]
  simp

/-- Actual vertex and original-slot ordinal data are counted together. -/
theorem openStem_payload_card_le (r : ℕ) :
    Fintype.card (CleanBlockMatePayload (openStem r).toShape (openStem r).toShape)≤2^r := by
  rw [Fintype.card_prod,openStem_incidencePerms_card,mul_one]
  exact openStem_iso_card_le r

noncomputable def openStemPayloadMass (γ : ℝ) (r : ℕ) : ℝ:=
  (Fintype.card (CleanBlockMatePayload (openStem r).toShape (openStem r).toShape) : ℝ)*(γ/2)^r

/-- This is the entire rooted clean-strip alphabet mass, before choosing
its actual endpoint/partner anchor. No source-budget growth occurs. -/
theorem openStemPayloadMass_le {γ : ℝ} (hγ : 0≤γ) (r : ℕ) :
    openStemPayloadMass γ r≤γ^r := by
  unfold openStemPayloadMass
  calc
    _≤((2^r : ℕ) : ℝ)*(γ/2)^r:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast openStem_payload_card_le r)
        (pow_nonneg (div_nonneg hγ (by norm_num)) r)
    _=γ^r:=by
      rw [Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
      congr 1
      ring

end EllipsoidFitting.Graph.RootedStemPayload

end
