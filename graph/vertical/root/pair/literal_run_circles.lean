import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.deleted.gap
import graph.vertical.root.pair.canonical
import graph.vertical.root.pair.normal.run_receivers

/-!
# Literal run circles

This module collects the following parts, each in its own section:

- `gap_boundaries`: Literal endpoints of the computed maximal original gaps
- `gap_deleted_boundary_join`: Every extracted gap's endpoints join using deleted original slots
- `literal_run_circles`: Complete literal circle charts of an actual introduced-row run
-/

/-! ## `gap_boundaries` -/

section

/-! # Literal endpoints of the computed maximal original gaps

Strictly increasing retained edges determine each gap's two endpoints.
The endpoints are computed from the retained word, including initial,
terminal and empty gaps.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

noncomputable def chronologicalGapBegin {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) : ℕ :=
  if hj : j.val=0 then 0 else (E ⟨j.val-1,by have h:=j.isLt;omega⟩).val+1

noncomputable def chronologicalGapEnd {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) : ℕ :=
  if hj : j.val< n then (E ⟨j.val,hj⟩).val else r

theorem chronologicalGap_initial {n r : ℕ} (E : Fin n ↪ Fin r) (hE : StrictMono E)
    (e : Fin r) (a : Fin n) : E a< e ↔ a.val<(chronologicalGap E e).val := by
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun a => E a< e)
    (fun i j hji hi => (hE.monotone hji).trans_lt hi)).symm

theorem chronologicalGapEnd_le {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) :
    chronologicalGapEnd E j ≤ r := by
  unfold chronologicalGapEnd
  split_ifs with h
  · exact Nat.le_of_lt (E ⟨j.val,h⟩).isLt
  · exact le_rfl

theorem chronologicalGapBegin_le_end {n r : ℕ} (E : Fin n ↪ Fin r) (hE : StrictMono E) (j : Fin (n+1)) :
    chronologicalGapBegin E j ≤ chronologicalGapEnd E j := by
  unfold chronologicalGapBegin chronologicalGapEnd
  split_ifs with h0 hn hn
  · omega
  · omega
  · have hp : (⟨j.val-1,by have h:=j.isLt;omega⟩ : Fin n)<⟨j.val,hn⟩ := by
      change j.val-1< j.val
      omega
    have hh:=hE hp
    change (E _).val < (E _).val at hh
    omega
  · have hp:=(E ⟨j.val-1,by have h:=j.isLt;omega⟩).isLt
    omega

theorem mem_chronologicalGapEdges_iff_bounds {n r : ℕ} (E : Fin n ↪ Fin r) (hE : StrictMono E)
    (j : Fin (n+1)) (e : Fin r) :
    e ∈ chronologicalGapEdges E j ↔ chronologicalGapBegin E j ≤ e.val ∧ e.val< chronologicalGapEnd E j := by
  constructor
  · intro he
    obtain ⟨hn,hgap⟩:=(mem_chronologicalGapEdges E j e).mp he
    have hi (a : Fin n) : E a< e ↔ a.val< j.val := by
      rw [chronologicalGap_initial E hE e a,hgap]
    constructor
    · unfold chronologicalGapBegin
      split_ifs with h0
      · omega
      · have hp : (⟨j.val-1,by have h:=j.isLt;omega⟩ : Fin n).val< j.val := by
          change j.val-1< j.val
          omega
        have hh:=(hi _).mpr hp
        change (E _).val< e.val at hh
        omega
    · unfold chronologicalGapEnd
      split_ifs with hj
      · have hp : ¬E ⟨j.val,hj⟩< e := by
          rw [hi]
          exact lt_irrefl _
        have heq : E ⟨j.val,hj⟩ ≠ e := by intro h;exact hn ⟨⟨j.val,hj⟩,h⟩
        have hval : (E ⟨j.val,hj⟩).val ≠ e.val := fun h => heq (Fin.ext h)
        change ¬(E _).val< e.val at hp
        omega
      · exact e.isLt
  · rintro ⟨hlo,hup⟩
    have hp (a : Fin n) : E a< e ↔ a.val< j.val := by
      constructor
      · intro ha
        by_contra hn
        have hj : j.val< n := by have h:=a.isLt;omega
        have hle : (⟨j.val,hj⟩ : Fin n) ≤ a := by change j.val ≤ a.val;omega
        have hmon:=hE.monotone hle
        have hbound : e.val<(E ⟨j.val,hj⟩).val := by simpa only [chronologicalGapEnd,dite_eq_left hj] using hup
        change (E _).val ≤ (E _).val at hmon
        change (E a).val< e.val at ha
        omega
      · intro ha
        have h0 : j.val ≠ 0:=by omega
        have hle : a ≤ (⟨j.val-1,by have h:=j.isLt;omega⟩ : Fin n) := by change a.val ≤ j.val-1;omega
        have hmon:=hE.monotone hle
        have hbound : (E ⟨j.val-1,by have h:=j.isLt;omega⟩).val+1 ≤ e.val := by
          simpa only [chronologicalGapBegin,dite_eq_right h0] using hlo
        change (E _).val ≤ (E _).val at hmon
        change (E a).val< e.val
        omega
    have hn : e ∉ Set.range E := by
      rintro ⟨a,ha⟩
      have hna : ¬a.val< j.val := by
        intro h
        have hh:=(hp a).mpr h
        rw [ha] at hh
        exact lt_irrefl _ hh
      have hj : j.val< n := by have h:=a.isLt;omega
      have hle : (⟨j.val,hj⟩ : Fin n) ≤ a := by change j.val ≤ a.val;omega
      have hmon:=hE.monotone hle
      have hbound : e.val<(E ⟨j.val,hj⟩).val := by simpa only [chronologicalGapEnd,dite_eq_left hj] using hup
      rw [ha] at hmon
      change (E _).val ≤ e.val at hmon
      omega
    apply (mem_chronologicalGapEdges E j e).mpr
    refine ⟨hn,?_⟩
    apply Fin.ext
    change (Finset.univ.filter (fun a => E a< e)).card=j.val
    have hset : (Finset.univ.filter (fun a => E a< e))=(Finset.univ.filter (fun a : Fin n => a.val< j.val)) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hp a
    rw [hset,Fin.card_filter_val_lt,Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.ProtectedFreeEar

end

/-! ## `gap_deleted_boundary_join` -/

section

/-! # Every extracted gap's endpoints join using deleted original slots

The proof uses the retained-factor row-path law at the two actual
neighboring retained edges. Initial and final gaps use literal trace
endpoints; the final retained higher-Hermite mark remains present in all
sectors. Paths through retained source mates are never used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

noncomputable def gapBeginPosition {n r : ℕ} (E : Fin n ↪ Fin r) (hE : StrictMono E)
    (j : Fin (n+1)) : Fin (r+1) :=
  ⟨chronologicalGapBegin E j,by
    have h:=(chronologicalGapBegin_le_end E hE j).trans (chronologicalGapEnd_le E j)
    omega⟩

noncomputable def gapEndPosition {n r : ℕ} (E : Fin n ↪ Fin r) (j : Fin (n+1)) : Fin (r+1) :=
  ⟨chronologicalGapEnd E j,by have h:=chronologicalGapEnd_le E j;omega⟩

section Paths
variable (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
  (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b)) (hE : ∀ b,StrictMono (E b))
  (hR : DeletedRowRetains τ k P E) (b : B) (j : Fin (l b+1))

include hR

omit [Fintype B] in
theorem gapBegin_deleted_row_path : (deletedRowSetoid τ k P E).r
    (Sum.inr ⟨b,gapBeginPosition (E b) (hE b) j⟩) (retainedRowMap τ E (Sum.inr ⟨b,j⟩)) := by
  by_cases h0 : j.val=0
  · have hj : j=0:=Fin.ext h0
    subst j
    change (deletedRowSetoid τ k P E).r (Sum.inr ⟨b,_⟩) (Sum.inr ⟨b,retainedPositionMap (E b) 0⟩)
    rw [retainedPositionMap_zero]
    have hb : gapBeginPosition (E b) (hE b) 0=0 := by
      apply Fin.ext
      simp [gapBeginPosition,chronologicalGapBegin]
    rw [hb]
  · let a : Fin (l b):=⟨j.val-1,by have h:=j.isLt;omega⟩
    have hj : a.succ=j := by apply Fin.ext;change j.val-1+1=j.val;omega
    have hb : gapBeginPosition (E b) (hE b) j=(E b a).succ := by
      apply Fin.ext
      simp only [gapBeginPosition,chronologicalGapBegin,dite_eq_right h0,Fin.val_succ]
      rfl
    have h:=hR (literalGramSlot τ k l b a 2)
    rw [retainedSlotMap_literalGramSlot] at h
    change (deletedRowSetoid τ k P E).r (Sum.inr ⟨b,(E b a).succ⟩)
      (retainedRowMap τ E (Sum.inr ⟨b,a.succ⟩)) at h
    simpa only [hb,hj] using h

omit [Fintype B] in
theorem gapEnd_deleted_row_path : (deletedRowSetoid τ k P E).r
    (Sum.inr ⟨b,gapEndPosition (E b) j⟩) (retainedRowMap τ E (Sum.inr ⟨b,j⟩)) := by
  by_cases hn : j.val< l b
  · let a : Fin (l b):=⟨j.val,hn⟩
    have hj : a.castSucc=j := by apply Fin.ext;rfl
    have hb : gapEndPosition (E b) j=(E b a).castSucc := by
      apply Fin.ext
      simp only [gapEndPosition,chronologicalGapEnd,dite_eq_left hn,Fin.val_castSucc]
      rfl
    have h:=hR (literalGramSlot τ k l b a 0)
    rw [retainedSlotMap_literalGramSlot] at h
    change (deletedRowSetoid τ k P E).r (Sum.inr ⟨b,(E b a).castSucc⟩)
      (retainedRowMap τ E (Sum.inr ⟨b,a.castSucc⟩)) at h
    simpa only [hb,hj] using h
  · have hj : Fin.last (l b)=j := by apply Fin.ext;have h:=j.isLt;change l b=j.val;omega
    have hb : gapEndPosition (E b) j=Fin.last (r b) := by
      apply Fin.ext
      simp only [gapEndPosition,chronologicalGapEnd,dite_eq_right hn,Fin.val_last]
    let z : GlobalSlots (productDegree τ k l):=
      ⟨⟨b,Sum.inl (Sum.inr 4)⟩,⟨0,by
        change 0< VerticalRootPairWick.extraDegree (k b) 4
        norm_num [VerticalRootPairWick.extraDegree]⟩⟩
    have h:=hR z
    change (deletedRowSetoid τ k P E).r (Sum.inr ⟨b,Fin.last (r b)⟩)
      (retainedRowMap τ E (Sum.inr ⟨b,Fin.last (l b)⟩)) at h
    simpa only [hb,hj] using h

omit [Fintype B] in
theorem gap_deleted_boundary_join : (deletedRowSetoid τ k P E).r
    (Sum.inr ⟨b,gapBeginPosition (E b) (hE b) j⟩) (Sum.inr ⟨b,gapEndPosition (E b) j⟩) :=
  (deletedRowSetoid τ k P E).trans (gapBegin_deleted_row_path τ k P E hE hR b j)
    ((deletedRowSetoid τ k P E).symm (gapEnd_deleted_row_path τ k P E hR b j))

end Paths
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `literal_run_circles` -/

section

/-! # Complete literal circle charts of an actual introduced-row run

Every circle of a nonempty open run is incident to an actual row of that
run, including both end pairs. The row/circle chart preserves the exact
original Hermite index and is injective. No discarded end columns are
hidden in the run representation.
-/

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload

variable {B : Type*}

def literalStemRunCircle (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (c : Fin (2*(n+1)+2)) :
    Fin ((stemFamily σ r b).interior+2):=
  ⟨2*offset+c.val,by
    have hc:=c.isLt
    have hs:=stem_wrap_eq_succ (σ b) (r b)
    have hb : 2*offset+c.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
      rw [stem_circle_count]
      omega
    exact lt_of_lt_of_eq hb (congrArg (fun T : FramedShape=>T.interior+2) hs).symm⟩

@[simp] theorem literalStemRunCircle_val (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (c : Fin (2*(n+1)+2)) :
    (literalStemRunCircle σ r b offset n hbudget c).val=2*offset+c.val:=rfl

theorem literalStemRunCircle_injective (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) :
    Function.Injective (literalStemRunCircle σ r b offset n hbudget) := by
  intro c d he
  have hh:=congrArg Fin.val he
  change 2*offset+c.val=2*offset+d.val at hh
  apply Fin.ext
  omega

/-- Every true run incidence retains its original Hermite degree. -/
theorem literalStemRun_edge_eq (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1)) (c : Fin (2*(n+1)+2)) :
    (stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a)
      (literalStemRunCircle σ r b offset n hbudget c)=(openStem (n+1)).edge a.val c.val := by
  have ha:=a.isLt
  have hc:=c.isLt
  have hs:=stem_wrap_eq_succ (σ b) (r b)
  have hcb : 2*offset+c.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
    rw [stem_circle_count]
    omega
  have hsource:=stem_backbone_edge_eq (σ b) (r b+1) (offset+a.val) (2*offset+c.val)
    (by omega) hcb
  have hlocal:=stem_backbone_edge_eq emptyFrame (n+1) a.val c.val ha
    (by change c.val<(openStem (n+1)).interior+2;rw [openStem_circles];exact hc)
  change (openStem (n+1)).edge a.val c.val=
    (if 2*a.val≤ c.val ∧ c.val<2*a.val+4 then 1 else 0) at hlocal
  change (FramedShape.stem (r b) (σ b).wrap).edge (offset+a.val) (2*offset+c.val)=_
  rw [congrArg (fun T : FramedShape=>T.edge (offset+a.val) (2*offset+c.val)) hs,hsource,hlocal]
  split_ifs <;> omega

/-- Both literal end pairs are supported, as are all interior pairs. -/
theorem literalStemRunCircle_incident (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (c : Fin (2*(n+1)+2)) :
    ∃a : Fin (n+1),0<(stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a)
      (literalStemRunCircle σ r b offset n hbudget c) := by
  let v : ℕ:=min (c.val/2) n
  have hv : v< n+1:=by dsimp [v];have hh:=Nat.min_le_right (c.val/2) n;omega
  have hbounds : 2*v≤ c.val ∧ c.val<2*v+4 := by
    have hc:=c.isLt
    by_cases hh : c.val/2≤ n
    · dsimp [v]
      rw [Nat.min_eq_left hh]
      omega
    · dsimp [v]
      rw [Nat.min_eq_right (by omega)]
      omega
  refine ⟨⟨v,hv⟩,?_⟩
  rw [literalStemRun_edge_eq]
  have he:=stem_backbone_edge_eq emptyFrame (n+1) v c.val hv
    (by change c.val<(openStem (n+1)).interior+2;rw [openStem_circles];exact c.isLt)
  change (openStem (n+1)).edge v c.val=
    (if 2*v≤ c.val ∧ c.val<2*v+4 then 1 else 0) at he
  rw [he,ite_eq_left hbounds]
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
