import roadmap.critical_first_root_interiors
import roadmap.critical_first_root_partners
import roadmap.critical_first_surviving_reciprocity
import roadmap.critical_first_dense_copy_alignment

/-! # Reciprocal exports of a sparse row-sharing ear

At a copy whose interiors export, color each row according to whether it
exports to the partner of its common root. A cut column is interior and
therefore exports on both colors. It visits at least three surviving
copies. A single available branching column cannot support a nonconstant
row coloring of a cactus.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape CactusSeparatorProof
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private mem_copySupport row_disjoint_common_circle two_blocks_exhaust from roadmap.critical_first_regular_ears
open private dest_touch from roadmap.critical_first_surviving_reciprocity
open private boundary_cases from roadmap.critical_first_root_interiors
open private root_iff_name mem_copies from roadmap.critical_first_root_partners

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Sl := FourierSlotOccurrence (T w)
private abbrev slot (k : Pos) (s : Fin (T w k).squares) (c : Fin (T w k).circles)
    (n : Fin ((T w k).index s c)) : Sl w := ⟨⟨k,s,c⟩,n⟩
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev dst (a : Sl w) := copyOf (q:=4) (W.mate a).1.1
private abbrev Interior (a : Sl w) := a.1.2.2 ≠ (T w a.1.1).left ∧ a.1.2.2 ≠ (T w a.1.1).right

/-- All slots on interior columns of this copy export. -/
def FirstSparseCopy (e : Fin 8) : Prop := ∀ a : Sl w, copyOf a.1.1 = e → Interior w a → dst w p W a ≠ e

private theorem cut_interior (k : Pos) (s t : Fin (T w k).squares) (c : Fin (T w k).circles)
    (hs : 0 < (T w k).index s c) (ht : 0 < (T w k).index t c) (ne : s≠t) :
    c ≠ (T w k).left ∧ c ≠ (T w k).right := by
  have contra (hc : c = (T w k).left ∨ c = (T w k).right) : False := by
    have root (r : Fin (T w k).squares) (hr : 0 < (T w k).index r c) : r=encodedRootRow (ts w) k := by
      by_contra hn
      rw [encoded_boundary_circle_index (ts w) k _ hc r,ite_eq_right hn] at hr
      omega
    exact ne ((root s hs).trans (root t ht).symm)
  exact ⟨fun h => contra (Or.inl h),fun h => contra (Or.inr h)⟩

variable (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
include hp in
private theorem sparse_tree_exports_to {J : Finset (Fin 8)} {e v u : Fin 8} {k : Pos}
    (he : e ∈ J) (hk : copyOf k=e) (hv : v≠e) (sparse : FirstSparseCopy w p W e)
    (closed : FirstSurvivingCopies w p W J) {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J u x)
    (which : e=u ∨ v=u) (hits : ∃ s c n, dst w p W (slot w k s c n)=v) :
    ∀ s c n, dst w p W (slot w k s c n) ≠ e → dst w p W (slot w k s c n)=v := by
  let S := T w k
  let dest := fun (s : Fin S.squares) (c : Fin S.circles) (n : Fin (S.index s c)) => dst w p W (slot w k s c n)
  let b := fun s : Fin S.squares => decide (∃ c n, dest s c n=v)
  let color := fun (s : Fin S.squares) (_ : Fin S.circles) => b s
  have pure (s c n) (hout : dest s c n ≠ e) : b s = true ↔ dest s c n=v := by
    change decide (∃ d m, dest s d m=v) = true ↔ _
    rw [decide_eq_true_eq]
    refine ⟨fun ⟨d,m,h⟩ => ?_,fun h => ⟨c,n,h⟩⟩
    exact (first_external_mate_step w p hp W (a:=slot w k s c n) (b:=slot w k s d m) ⟨rfl,.inl rfl⟩
      (fun heq => hout (heq.trans hk)) (fun heq => hv (h.symm.trans (heq.trans hk)))).trans h
  let D := Finset.univ.filter (CircleMixed S color)
  have pin (c : Fin S.circles) (hc : c ∈ D) : Quotient.mk p.circle ⟨k,c⟩ = x := by
    obtain ⟨s,t,hs,ht,hd⟩ := (Finset.mem_filter.mp hc).2
    change b s ≠ b t at hd
    have hst := cut_interior w k s t c hs ht (fun eq => hd (congrArg b eq))
    let a := slot w k s c ⟨0,hs⟩
    let z := slot w k t c ⟨0,ht⟩
    have ha : dst w p W a ≠ e := sparse a hk hst
    have hz : dst w p W z ≠ e := sparse z hk hst
    have da := pure s c ⟨0,hs⟩ ha
    have dz := pure t c ⟨0,ht⟩ hz
    change b s=true ↔ dst w p W a=v at da
    change b t=true ↔ dst w p W z=v at dz
    have diff : dst w p W a ≠ dst w p W z := by
      intro eq
      rw [eq] at da
      exact hd (by cases bs : b s <;> cases bt : b t <;> simp_all)
    have touch := dest_touch w p W a
    have touch' := dest_touch w p W z
    let L := classCopies p.circle (fun i => copyOf i.1) (Quotient.mk p.circle ⟨k,c⟩)
    have hm : e ∈ L := hk ▸ mem_copySupport p.circle Sigma.fst ⟨k,c⟩
    apply hx (Quotient.mk p.circle ⟨k,c⟩) _ (Finset.two_lt_card_iff.mpr
      ⟨e,dst w p W a,dst w p W z,Finset.mem_inter.mpr ⟨hm,he⟩,Finset.mem_inter.mpr ⟨touch,closed a (hk ▸ he)⟩,
        Finset.mem_inter.mpr ⟨touch',closed z (hk ▸ he)⟩,Ne.symm ha,Ne.symm hz,diff⟩)
    rcases which with rfl | rfl
    · exact hm
    · by_cases bs : b s=true
      · exact (da.mp bs) ▸ touch
      · have bt : b t=true := by cases hs : b s <;> cases ht : b t <;> simp_all
        exact (dz.mp bt) ▸ touch'
  have cap : D.card ≤ 1 := Finset.card_le_one.mpr fun c hc d hd =>
    p.circle_injective k c d (Quotient.exact ((pin c hc).trans (pin d hd).symm))
  intro t d n out
  by_contra hn
  obtain ⟨s,c,m,h⟩ := hits
  have bs := (pure s c m (fun eq => hv (h.symm.trans eq))).mpr h
  have bt := fun ht => hn ((pure t d n out).mp ht)
  have lower := CactusSeparatorProof.cactus_two_color_separator (w k).val color
    ⟨s,c,t,d,Nat.zero_lt_of_lt m.isLt,Nat.zero_lt_of_lt n.isLt,fun eq => bt (eq.symm.trans bs)⟩
  have sq (r : Fin S.squares) : ¬ SquareMixed S color r := by
    rintro ⟨u₁,u₂,hu₁,hu₂,ne⟩
    exact ne rfl
  have zero : (Finset.univ.filter (SquareMixed S color)).card = 0 := by simp [sq]
  change 2*(Finset.univ.filter (SquareMixed S color)).card+D.card ≥ 2 at lower
  omega

private noncomputable abbrev rowCopies (x : Quotient p.square) := classCopies p.square (fun q => copyOf q.1) x

include hp in
/-- Every external root slot lands in the unique other copy of the root class. -/
theorem first_shared_root_export_to_partner {e v : Fin 8} {y : Quotient p.square}
    (hy : y ∈ firstExternalSharedClasses p.square e) (partners : rowCopies w p y = {e,v})
    (a : Sl w) (ha : copyOf a.1.1=e) (hr : a.1.2.1=encodedRootRow (ts w) a.1.1)
    (hout : dst w p W a ≠ e) : dst w p W a=v := by
  have cls := (root_iff_name w p hp hy (slotSquare (ts w) a) ha).mpr hr
  have mem := mem_copies w p (slotSquare (ts w) (W.mate a)) ((W.mate_square_class a).trans cls)
  change dst w p W a ∈ rowCopies w p y at mem
  rw [partners] at mem
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp mem).resolve_left hout)

include hp in
private theorem tree_hits_root_partner {e v : Fin 8} {y : Quotient p.square}
    (hy : y ∈ firstExternalSharedClasses p.square e) (partners : rowCopies w p y = {e,v}) (k : Pos) (hk : copyOf k=e) :
    ∃ s c n, dst w p W (slot w k s c n)=v := by
  have roots := first_shared_root_export_to_partner w p W hp hy partners
  obtain ⟨_,ea,eb⟩ := first_external_row_boundary_mates w p hp e ⟨y,hy⟩ W
  rcases (copy_eq_iff _ _).mp hk with rfl|rfl
  · exact ⟨_,_,_,roots (criticalLeftBoundarySlot (ts w) (copyFirstTree e)) hk rfl ea⟩
  · exact ⟨_,_,_,roots (criticalRightBoundarySlot (ts w) (copySecondTree e)) hk rfl eb⟩

include hp in
/-- With one branch at the source or its partner, all external slots go
to that partner. Internal seam mates are allowed. The theorem covers
both modes of the interiors and uses the original surviving witness. -/
theorem first_shared_ear_exports_to_partner {J : Finset (Fin 8)} {e v u : Fin 8}
    (he : e ∈ J) (hv : v≠e) (closed : FirstSurvivingCopies w p W J)
    {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J u x) (which : e=u ∨ v=u)
    {y : Quotient p.square} (hy : y ∈ firstExternalSharedClasses p.square e) (partners : rowCopies w p y = {e,v}) :
    ∀ a : Sl w, copyOf a.1.1=e → dst w p W a ≠ e → dst w p W a=v := by
  have roots := first_shared_root_export_to_partner w p W hp hy partners
  obtain ⟨b,mode,_⟩ := first_external_row_copy_interiors w p hp e ⟨y,hy⟩ W
  cases b with
  | false =>
    have sp : FirstSparseCopy w p W e := fun a ha hi eq => Bool.false_ne_true ((mode a ha hi).mp eq)
    rintro ⟨⟨k,s,c⟩,n⟩ hk hout
    exact sparse_tree_exports_to w p W hp he hk hv sp closed hx which (tree_hits_root_partner w p W hp hy partners k hk) s c n hout
  | true =>
    rintro a ha hout
    apply roots a ha _ hout
    by_contra hn
    have pos := Nat.zero_lt_of_lt a.2.isLt
    have bound (h : a.1.2.2 = (T w a.1.1).left ∨ a.1.2.2 = (T w a.1.1).right) : False := by
      rw [encoded_boundary_circle_index (ts w) a.1.1 _ h _,ite_eq_right hn] at pos
      omega
    exact hout ((mode a ha ⟨fun eq => bound (.inl eq),fun eq => bound (.inr eq)⟩).mpr rfl)

include hp in
/-- The common interior bit is dense exactly when the two outer root slots
are the only root exports. -/
theorem first_dense_iff_two_root_exports {e : Fin 8} (hex : (firstExternalSharedClasses p.square e).Nonempty) :
    FirstDenseCopy w p W e ↔ (firstExternalRootSlots w p W e).card = 2 := by
  let A := copyFirstTree e
  let B := copySecondTree e
  have hA : copyOf A=e := (copy_eq_iff _ _).mpr (.inl rfl)
  have hB : copyOf B=e := (copy_eq_iff _ _).mpr (.inr rfl)
  let L := criticalLeftBoundarySlot (ts w) A
  let R := criticalRightBoundarySlot (ts w) B
  constructor
  · intro dense
    have sub : firstExternalRootSlots w p W e ⊆ ({L,R}:Finset _) := by
      rintro ⟨⟨k,s,c⟩,n⟩ mem
      obtain ⟨hk,_,he⟩ := (Finset.mem_filter.mp mem).2
      rcases (copy_eq_iff k e).mp hk with rfl|rfl
      · have hc : c = (T w A).left := by by_contra hn; exact he (dense.1 s c n hn)
        have h := boundary_cases w (slot w A s c n)
        rcases h with h|h|h
        · exact False.elim (h.1 hc)
        · exact Finset.mem_insert.mpr (.inl h)
        · have eq := congrArg (fun a : Sl w => a.1.2.2.val) h
          have heq := congrArg Fin.val hc
          change c.val = 1 at eq
          change c.val = 0 at heq
          omega
      · have hc : c = (T w B).right := by by_contra hn; exact he (dense.2 s c n hn)
        have h := boundary_cases w (slot w B s c n)
        rcases h with h|h|h
        · exact False.elim (h.2 hc)
        · have eq := congrArg (fun a : Sl w => a.1.2.2.val) h
          have heq := congrArg Fin.val hc
          change c.val = 0 at eq
          change c.val = 1 at heq
          omega
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h))
    have cap := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
    simp only [Finset.card_singleton] at cap
    rcases first_external_root_slots_card_two_or_six w p hp e hex W with h|h <;> omega
  · intro hc
    obtain ⟨b,mode,size⟩ := first_external_row_copy_interiors w p hp e hex W
    have hb : b=true := by cases b <;> simp_all
    have seam := (first_external_row_boundary_mates w p hp e hex W).1
    have rev : W.mate (criticalLeftBoundarySlot (ts w) B) = criticalRightBoundarySlot (ts w) A := by
      rw [←seam,W.mate_involutive]
    constructor
    · intro s c n hn
      rcases boundary_cases w (slot w A s c n) with hi|h|h
      · exact (mode _ hA hi).mpr hb
      · exact False.elim (hn (Fin.ext (congrArg (fun a : Sl w => a.1.2.2.val) h)))
      · change slot w A s c n = criticalRightBoundarySlot (ts w) A at h
        change copyOf (W.mate (slot w A s c n)).1.1=e
        rw [h,seam]
        exact hB
    · intro s c n hn
      rcases boundary_cases w (slot w B s c n) with hi|h|h
      · exact (mode _ hB hi).mpr hb
      · change slot w B s c n = criticalLeftBoundarySlot (ts w) B at h
        change copyOf (W.mate (slot w B s c n)).1.1=e
        rw [h,rev]
        exact hA
      · exact False.elim (hn (Fin.ext (congrArg (fun a : Sl w => a.1.2.2.val) h)))

include hp in
/-- One dense partner forces the other to be dense for the same witness.
Consequently a row-sharing word with seven dense copies has eight. -/
theorem first_all_dense_of_seven_dense (e : Fin 8) (hex : (firstExternalSharedClasses p.square e).Nonempty)
    (other : ∀ v, v ≠ e → FirstDenseCopy w p W v) : ∀ v, FirstDenseCopy w p W v := by
  obtain ⟨y,hy⟩ := hex
  obtain ⟨v,hv,_,hvy,count⟩ := first_shared_root_partner w p hp W hy
  have h := (first_dense_iff_two_root_exports w p W hp ⟨y,hvy⟩).mp (other v hv)
  intro u
  by_cases hu : u=e
  · subst u
    exact (first_dense_iff_two_root_exports w p W hp ⟨y,hy⟩).mpr (count.trans h)
  · exact other u hu

include hp in
/-- A single surviving branch at a row-sharing copy gives a reciprocal
pair. Each original Wick mate either stays in its copy or moves to the
same unique partner, and the two copies are dense simultaneously. -/
theorem first_shared_surviving_branch_reciprocal {J : Finset (Fin 8)} {e : Fin 8} (he : e ∈ J)
    (closed : FirstSurvivingCopies w p W J) {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J e x)
    {y : Quotient p.square} (hy : y ∈ firstExternalSharedClasses p.square e) :
    ∃ v ∈ J, v≠e ∧ y ∈ firstExternalSharedClasses p.square v ∧
      (FirstDenseCopy w p W e ↔ FirstDenseCopy w p W v) ∧
      (∀ a : Sl w, copyOf a.1.1=e → dst w p W a≠e → dst w p W a=v) ∧
      ∀ a : Sl w, copyOf a.1.1=v → dst w p W a≠v → dst w p W a=e := by
  obtain ⟨v,ne,partners,hyv,balance⟩ := first_shared_root_partner w p hp W hy
  have fw := first_shared_ear_exports_to_partner w p W hp he ne closed hx (.inl rfl) hy partners
  let a := criticalLeftBoundarySlot (ts w) (copyFirstTree e)
  have ha : copyOf a.1.1=e := (copy_eq_iff _ _).mpr (.inl rfl)
  have ho := (first_external_row_boundary_mates w p hp e ⟨y,hy⟩ W).2.1
  have hv : v ∈ J := (fw a ha ho) ▸ closed a (ha ▸ he)
  refine ⟨v,hv,ne,hyv,?_,fw,first_shared_ear_exports_to_partner w p W hp hv (Ne.symm ne) closed hx
    (.inr rfl) hyv (partners.trans (Finset.pair_comm ..))⟩
  rw [first_dense_iff_two_root_exports w p W hp ⟨y,hy⟩,first_dense_iff_two_root_exports w p W hp ⟨y,hyv⟩,balance]

private abbrev RowsAt (e : Fin 8) :=
  ∀ a b : SquareOccurrence (T w), p.square.r a b → copyOf a.1=e → copyOf b.1=e → a.1=b.1

include hp in
private theorem rows_of_no_shared {e : Fin 8} (h : ¬ (firstExternalSharedClasses p.square e).Nonempty) :
    RowsAt w p e := by
  rintro ⟨k,a⟩ ⟨j,b⟩ hab hk hj
  by_contra hn
  have share : (firstCopyRowPairs p e).Nonempty := by
    rcases (copy_eq_iff k e).mp hk with rfl|rfl <;> rcases (copy_eq_iff j e).mp hj with rfl|rfl
    · exact (hn rfl).elim
    · exact ⟨⟨a,b⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩
    · exact ⟨⟨b,a⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.square.symm hab⟩⟩
    · exact (hn rfl).elim
  exact h (Finset.card_pos.mp ((first_row_sharing_forces_external_row w p hp e share).1.symm ▸ Nat.zero_lt_one))

private theorem disjoint_exports {e : Fin 8} (hr : RowsAt w p e) (a : Sl w) (ha : copyOf a.1.1=e) :
    dst w p W a ≠ e := fun hin => W.mate_block_ne a (hr _ _ (Quotient.exact (W.mate_square_class a)) hin ha)

include hp in
private theorem shared_tree_exports_if_hit {J : Finset (Fin 8)} {e v : Fin 8} {k : Pos}
    (he : e ∈ J) (hk : copyOf k=e) (hv : v ≠ e) (hex : (firstExternalSharedClasses p.square e).Nonempty)
    (closed : FirstSurvivingCopies w p W J) {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J v x)
    (hits : ∃ s c n, dst w p W (slot w k s c n)=v) :
    ∀ s c n, dst w p W (slot w k s c n) ≠ e → dst w p W (slot w k s c n)=v := by
  obtain ⟨b,mode,_⟩ := first_external_row_copy_interiors w p hp e hex W
  cases b with
  | false =>
    have sp : FirstSparseCopy w p W e := fun a ha hi eq => Bool.false_ne_true ((mode a ha hi).mp eq)
    exact sparse_tree_exports_to w p W hp he hk hv sp closed hx (.inr rfl) hits
  | true =>
    have root (s c n) (out : dst w p W (slot w k s c n) ≠ e) : s=encodedRootRow (ts w) k := by
      by_contra hn
      have bound (h : c=(T w k).left ∨ c=(T w k).right) : False := by
        have eqn := (encoded_boundary_circle_index (ts w) k _ h s).trans (ite_eq_right hn)
        exact Nat.not_lt_zero _ (n.isLt.trans_eq eqn)
      exact out ((mode _ hk ⟨fun eq => bound (.inl eq),fun eq => bound (.inr eq)⟩).mpr rfl)
    obtain ⟨t,d,m,hit⟩ := hits
    have out : dst w p W (slot w k t d m) ≠ e := fun h => hv (hit.symm.trans h)
    intro s c n ho
    have row := (root s c n ho).trans (root t d m out).symm
    subst t
    exact (first_external_mate_step w p hp W (a:=slot w k s c n) (b:=slot w k s d m) ⟨rfl,.inl rfl⟩
      (fun eq => ho (eq.trans hk)) (fun eq => out (eq.trans hk))).trans hit

include hp in
/-- A row-disjoint single-branch copy is reciprocal even when rows
are shared elsewhere in the word. Its partner is row-disjoint too. -/
theorem first_disjoint_surviving_branch_reciprocal {J : Finset (Fin 8)} {e : Fin 8}
    (closed : FirstSurvivingCopies w p W J) (he : e ∈ J) {x : Quotient p.circle}
    (hx : FirstSurvivingBranch w p J e x) (noShared : ¬ (firstExternalSharedClasses p.square e).Nonempty) :
    ∃ v ∈ J, v≠e ∧ (¬ (firstExternalSharedClasses p.square v).Nonempty) ∧
      (∀ a : Sl w, copyOf a.1.1=e → dst w p W a=v) ∧
      ∀ a : Sl w, copyOf a.1.1=v → dst w p W a=e := by
  have rows := rows_of_no_shared w p hp noShared
  have out := disjoint_exports w p W rows
  have sparse : FirstSparseCopy w p W e := fun a ha _ => out a ha
  obtain ⟨⟨k,c⟩,⟨l,d⟩,hk,hl,ne,rel,away⟩ := row_disjoint_common_circle w p e x rows hp
  change copyOf k=e at hk
  change copyOf l=e at hl
  change k≠l at ne
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (ts w k) c
  obtain ⟨t,ht⟩ := Cactus.encode_circle_not_isolated (ts w l) d
  let a := slot w k s c ⟨0,Nat.pos_of_ne_zero hs⟩
  let b := slot w l t d ⟨0,Nat.pos_of_ne_zero ht⟩
  let v := dst w p W a
  have hv : v ∈ J := closed a (hk ▸ he)
  have ve : v≠e := out a hk
  have hit : dst w p W b=v := by
    by_contra hn
    let col := Quotient.mk p.circle ⟨k,c⟩
    have ma : v ∈ classCopies p.circle (fun q => copyOf q.1) col := dest_touch w p W a
    have mb := dest_touch w p W b
    change dst w p W b ∈ classCopies p.circle (fun q => copyOf q.1) (Quotient.mk p.circle ⟨l,d⟩) at mb
    rw [←Quotient.sound rel] at mb
    have me : e ∈ classCopies p.circle (fun q => copyOf q.1) col := hk ▸ mem_copySupport p.circle Sigma.fst ⟨k,c⟩
    exact away (hx _ me (Finset.two_lt_card_iff.mpr ⟨e,v,dst w p W b,Finset.mem_inter.mpr ⟨me,he⟩,
      Finset.mem_inter.mpr ⟨ma,hv⟩,Finset.mem_inter.mpr ⟨mb,closed b (hl ▸ he)⟩,Ne.symm ve,Ne.symm (out b hl),Ne.symm hn⟩))
  have send (z : Sl w) (hz : copyOf z.1.1=e) : dst w p W z=v := by
    rcases z with ⟨⟨u,r,q⟩,n⟩
    rcases two_blocks_exhaust (hk.trans hl.symm) (hk.trans hz.symm) ne with rfl|rfl
    · exact sparse_tree_exports_to w p W hp he hk ve sparse closed hx (.inl rfl) ⟨s,c,_,rfl⟩ r q n (out _ hk)
    · exact sparse_tree_exports_to w p W hp he hl ve sparse closed hx (.inl rfl) ⟨t,d,_,hit⟩ r q n (out _ hl)
  have target_not_shared : ¬ (firstExternalSharedClasses p.square v).Nonempty := by
    rintro ⟨y,hy⟩
    obtain ⟨u,uv,pair,part,_⟩ := first_shared_root_partner w p hp W hy
    let z := W.mate a
    have hvz : copyOf z.1.1=v := rfl
    have hz : dst w p W z=e := by change copyOf (W.mate (W.mate a)).1.1=e; rw [W.mate_involutive]; exact hk
    have back := shared_tree_exports_if_hit w p W hp hv hvz (Ne.symm ve) ⟨y,hy⟩ closed hx ⟨z.1.2.1,z.1.2.2,z.2,hz⟩
    obtain ⟨r,q,n,toRoot⟩ := tree_hits_root_partner w p W hp hy pair z.1.1 hvz
    have eq : u=e := toRoot.symm.trans (back r q n (fun h => uv (toRoot.symm.trans h)))
    exact noShared ⟨y,eq ▸ part⟩
  have tv := rows_of_no_shared w p hp target_not_shared
  have extv := disjoint_exports w p W tv
  refine ⟨v,hv,ve,target_not_shared,send,?_⟩
  rintro ⟨⟨u,r,q⟩,n⟩ hu
  have hits := (first_minimum_copy_full_target_tree w p W hp e v ve send tv).1 u hu
  exact sparse_tree_exports_to w p W hp hv hu (Ne.symm ve) (fun a ha _ => extv a ha) closed hx (.inr rfl) hits r q n (extv _ hu)

include hp in
/-- Every single-branch copy in any mate-closed surviving set has a
reciprocal external partner for the specified witness. -/
theorem first_surviving_branch_partner {J : Finset (Fin 8)} {e : Fin 8} (closed : FirstSurvivingCopies w p W J)
    (he : e ∈ J) {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J e x) :
    ∃ v ∈ J, v≠e ∧ (∀ a : Sl w, copyOf a.1.1=e → dst w p W a≠e → dst w p W a=v) ∧
      ∀ a : Sl w, copyOf a.1.1=v → dst w p W a≠v → dst w p W a=e := by
  by_cases share : (firstExternalSharedClasses p.square e).Nonempty
  · obtain ⟨y,hy⟩ := share
    obtain ⟨v,hv,ve,_,_,fw,bw⟩ := first_shared_surviving_branch_reciprocal w p W hp he closed hx hy
    exact ⟨v,hv,ve,fw,bw⟩
  · obtain ⟨v,hv,ve,_,fw,bw⟩ := first_disjoint_surviving_branch_reciprocal w p W hp closed he hx share
    exact ⟨v,hv,ve,fun a ha _ => fw a ha,fun a ha _ => bw a ha⟩

end EllipsoidFitting.Roadmap.ShortCollision
