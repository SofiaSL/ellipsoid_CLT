import roadmap.critical_first_surviving_reciprocity

/-! On any four surviving copies, a column supported on three of them must
cross a gap between two of the three other surviving copies at every incident
vertex. Two tests per vertex suffice to find a copy with at most one such column. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private otherCopy_ne otherCopy_image otherCopy_injective crosses_some_gap from roadmap.critical_first_regular_ears

private theorem crossing_mono {A B : Finset (Fin 8)} (h : A ⊆ B) {i : Fin 8} {g : Fin 6}
    (hc : crossesCopyGap A i g) : crossesCopyGap B i g := by
  obtain ⟨hi,⟨a,ha,hA⟩,b,hb,hB⟩ := hc
  exact ⟨h hi,⟨a,ha,h hA⟩,b,hb,h hB⟩

private theorem two_survivor_gaps (U : Finset (Fin 8)) (hu : U.card = 4) (e : Fin 8) (he : e ∈ U) :
    ∃ g h : Fin 6, ∀ S : Finset (Fin 8), e ∈ S → 2 < (S ∩ U).card →
      crossesCopyGap S e g ∨ crossesCopyGap S e h := by
  let V := Finset.univ.filter fun a : Fin 7 => otherCopy e a ∈ U
  have image : V.image (otherCopy e) = U.erase e := by
    ext t
    constructor
    · rintro ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_erase.mpr ⟨otherCopy_ne e a,(Finset.mem_filter.mp ha).2⟩
    · intro ht
      obtain ⟨hne,htU⟩ := Finset.mem_erase.mp ht
      have h : t ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
      rw [←otherCopy_image] at h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htU⟩,rfl⟩
  have hV : V.card = 3 := by
    have h := congrArg Finset.card image
    rwa [Finset.card_image_of_injective _ (otherCopy_injective _),Finset.card_erase_of_mem he,hu] at h
  let v := V.orderEmbOfFin hV
  have pos (t : Fin 8) (ht : t ∈ U.erase e) : ∃ a : Fin 3, otherCopy e (v a) = t := by
    rw [←image] at ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,ha⟩ := (V.orderIsoOfFin hV).surjective ⟨b,hb⟩
    exact ⟨a,congrArg (fun z : V => otherCopy e z.val) ha⟩
  have h01 : (v 0).val < (v 1).val := v.strictMono (by decide : (0:Fin 3)<1)
  have h12 : (v 1).val < (v 2).val := v.strictMono (by decide : (1:Fin 3)<2)
  let g : Fin 6 := ⟨(v 0).val,by omega⟩
  let h : Fin 6 := ⟨(v 1).val,by omega⟩
  refine ⟨g,h,?_⟩
  intro S hS hc
  have ht : 1 < ((S ∩ U).erase e).card := by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hS,he⟩)]; omega
  obtain ⟨t,ht,u,hu',hne⟩ := Finset.one_lt_card.mp ht
  have mem (x : Fin 8) (hx : x ∈ (S ∩ U).erase e) : x ∈ U.erase e ∧ x ∈ S := by
    obtain ⟨hxe,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx'
    exact ⟨Finset.mem_erase.mpr ⟨hxe,h₂⟩,h₁⟩
  obtain ⟨a,ha⟩ := pos t (mem t ht).1
  obtain ⟨b,hb⟩ := pos u (mem u hu').1
  have hab : a ≠ b := fun eq => hne (ha.symm.trans ((congrArg (otherCopy e ∘ v) eq).trans hb))
  have cross {a b : Fin 3} (hab : a < b) (ha : otherCopy e (v a) ∈ S) (hb : otherCopy e (v b) ∈ S) :
      crossesCopyGap S e g ∨ crossesCopyGap S e h := by
    have hg : (v a).val < (v b).val := v.strictMono hab
    have split : a = 0 ∨ a = 1 := by omega
    rcases split with rfl | rfl
    · exact .inl ⟨hS,⟨v 0,le_rfl,ha⟩,v b,hg,hb⟩
    · exact .inr ⟨hS,⟨v 1,le_rfl,ha⟩,v b,hg,hb⟩
  rcases lt_or_gt_of_ne hab with lt | gt
  · exact cross lt (ha ▸ (mem t ht).2) (hb ▸ (mem u hu').2)
  · exact cross gt (hb ▸ (mem u hu').2) (ha ▸ (mem t ht).2)

/-- Three distinct column classes cannot each meet a fixed four-element
subset in three or more copies. -/
theorem at_most_two_large_surviving_columns {α : Type*} (S : α → Finset (Fin 8))
    (uniqueGap : ∀ e g, ∃! x, crossesCopyGap (S x) e g) (U : Finset (Fin 8)) (hc : U.card = 4)
    (x y z : α) (hx : 2 < (S x ∩ U).card) (hy : 2 < (S y ∩ U).card) (hz : 2 < (S z ∩ U).card) :
    x = y ∨ x = z ∨ y = z := by
  let missing := fun x => U \ S x
  have hmiss (a : α) (ha : 2 < (S a ∩ U).card) : (missing a).card ≤ 1 := by
    change (U \ S a).card ≤ 1
    have h := Finset.card_sdiff_add_card_inter U (S a)
    rw [Finset.inter_comm,hc] at h
    omega
  have small : ((missing x ∪ missing y) ∪ missing z).card ≤ 3 := by
    have h₁ := Finset.card_union_le (missing x) (missing y)
    have h₂ := Finset.card_union_le (missing x ∪ missing y) (missing z)
    have h₃ := hmiss x hx
    have h₄ := hmiss y hy
    have h₅ := hmiss z hz
    omega
  obtain ⟨e,heU,he⟩ := Finset.not_subset.mp (show ¬ U ⊆ (missing x ∪ missing y) ∪ missing z from
    fun sub => by have := Finset.card_le_card sub; omega)
  have mem : e ∈ S x ∧ e ∈ S y ∧ e ∈ S z := by
    simpa [missing,heU,not_or] using he
  obtain ⟨g,h,cover⟩ := two_survivor_gaps U hc e heU
  obtain ⟨a,_,ha⟩ := uniqueGap e g
  obtain ⟨b,_,hb⟩ := uniqueGap e h
  have pick (c : α) (hm : e ∈ S c) (hc : 2 < (S c ∩ U).card) : c = a ∨ c = b :=
    (cover (S c) hm hc).elim (fun hh => .inl (ha c hh)) (fun hh => .inr (hb c hh))
  rcases pick x mem.1 hx with eq | eq <;> rcases pick y mem.2.1 hy with eq' | eq' <;>
    rcases pick z mem.2.2 hz with eq'' | eq'' <;> grind

/-- Among the four surviving copies at least one supports at most one
surviving branching column. The original gap tests suffice for any choice of
the four labels and require no relabeling or deletion of the original pattern. -/
theorem first_four_survivors_probe {f : DerivationTree →₀ ℝ} (w : Fin (2*4*(0+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (U : Finset (Fin 8)) (hc : U.card = 4) :
    ∃ e ∈ U, ∃ x : Quotient p.circle, FirstSurvivingBranch w p U e x := by
  let S := classCopies p.circle (fun a => copyOf a.1)
  have gap := first_minimum_unique_gap_circle w p hp
  obtain ⟨base,_,_⟩ := gap 0 0
  let incident := fun e x => e ∈ S x ∧ 2 < (S x ∩ U).card
  by_contra no
  have bad (i : Fin 8) (hi : i ∈ U) : ∃ x y, incident i x ∧ incident i y ∧ x ≠ y := by
    by_contra none
    apply no
    by_cases some : ∃ x, incident i x
    · obtain ⟨x,hx⟩ := some
      refine ⟨i,hi,x,?_⟩
      intro y hiy hy
      by_contra hne
      exact none ⟨y,x,⟨hiy,hy⟩,hx,hne⟩
    · exact ⟨i,hi,base,fun y hi hy => (some ⟨y,hi,hy⟩).elim⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨x,y,hx,hy,hne⟩ := bad i hi
  have missing : ¬ U ⊆ S x ∩ S y := by
    intro hsub
    obtain ⟨g,hg⟩ := crosses_some_gap U i hi (by omega)
    apply hne
    exact (gap i g).unique (crossing_mono (hsub.trans Finset.inter_subset_left) hg)
      (crossing_mono (hsub.trans Finset.inter_subset_right) hg)
  obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp missing
  obtain ⟨a,b,ha,hb,hab⟩ := bad j hj
  have two (c : Quotient p.circle) (hc' : incident j c) : c = x ∨ c = y := by
    rcases at_most_two_large_surviving_columns S gap U hc x y c hx.2 hy.2 hc'.2 with e | e | e
    · exact (hne e).elim
    · exact .inl e.symm
    · exact .inr e.symm
  rcases two a ha with rfl | rfl <;> rcases two b hb with eq | eq <;>
    first | exact hab eq.symm | exact hn (Finset.mem_inter.mpr ⟨ha.1,eq ▸ hb.1⟩) |
      exact hn (Finset.mem_inter.mpr ⟨eq ▸ hb.1,ha.1⟩)

end EllipsoidFitting.Roadmap.ShortCollision
