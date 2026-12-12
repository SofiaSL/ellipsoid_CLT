import roadmap.critical_first_dense_copy_extension

/-! # Counting dense two-copy restrictions

Inside each copy a reversed tree isomorphism determines the partners of
every row and of every nonouter column. Between the copies only root rows
and outer columns can coincide. Their two relation tables and the two
isomorphisms therefore determine the restriction in any surrounding word.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private rows_agree columns_agree code outer reconstruct_on from roadmap.critical_first_dense_copy_count
open private row_cross column_cross from roadmap.critical_first_dense_copy_extension
open private inside from roadmap.critical_first_pair_gluing

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)
private abbrev IsoAt (e : Fin 8) :=
  BipartiteShape.Iso (T w (copyFirstTree e)).transpose (T w (copySecondTree e))

private theorem dense_pair_le {p q : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e v : Fin 8} {E : IsoAt w e} {V : IsoAt w v}
    (shared : (firstExternalSharedClasses p.square e).Nonempty ∧ (firstExternalSharedClasses p.square v).Nonempty)
    (pe : FirstDenseAlignment (ts w) p e E) (pv : FirstDenseAlignment (ts w) p v V)
    (qe : FirstDenseAlignment (ts w) q e E) (qv : FirstDenseAlignment (ts w) q v V) (tab : code w p=code w q) :
    (firstPatternRestriction p (inside e v)).1 ≤ (firstPatternRestriction q (inside e v)).1 ∧
      (firstPatternRestriction p (inside e v)).2 ≤ (firstPatternRestriction q (inside e v)).2 := by
  let I := fun t => t=e ∨ t=v
  have aligned {t : Fin 8} (ht : I t) : ∃ E : IsoAt w t, FirstDenseAlignment (ts w) p t E ∧
      FirstDenseAlignment (ts w) q t E := by
    rcases ht with rfl | rfl
    · exact ⟨_,pe,qe⟩
    · exact ⟨_,pv,qv⟩
  constructor
  · intro a b hab
    apply reconstruct_on p.square q.square I _ p.square_injective (congrArg Prod.fst tab) _ _ a.val b.val a.property b.property hab
    · intro i j hi eq ne r _
      obtain ⟨_,hal,hbl⟩ := aligned hi
      exact rows_agree hal hbl rfl eq.symm ne r
    · intro a b ha ne ab
      obtain ⟨_,hal,_⟩ := aligned ha
      exact row_cross w hp hal a b rfl ne.symm ab
  · intro a b hab
    apply reconstruct_on p.circle q.circle I _ p.circle_injective (congrArg Prod.snd tab) _ _ a.val b.val a.property b.property hab
    · intro i j hi eq ne c hc
      obtain ⟨_,hal,hbl⟩ := aligned hi
      exact columns_agree hal hbl rfl eq.symm ne c hc
    · intro a b ha ne ab
      obtain ⟨_,hal,_⟩ := aligned ha
      have hs : (firstExternalSharedClasses p.square (copyOf a.1)).Nonempty :=
        ha.elim (fun h => h ▸ shared.1) (fun h => h ▸ shared.2)
      exact column_cross w hp hs hal a b rfl ne.symm ab

/-- Distinct restrictions to two dense copies cost a constant times the
product of their two reversed isomorphism counts, uniformly over the
other six copies. -/
theorem first_dense_pair_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w)
    (e v : Fin 8) (mins : ∀ a, pat a ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (shared : ∀ a, (firstExternalSharedClasses (pat a).square e).Nonempty ∧
      (firstExternalSharedClasses (pat a).square v).Nonempty)
    (align : ∀ a, (∃ E, FirstDenseAlignment (ts w) (pat a) e E) ∧
      ∃ V, FirstDenseAlignment (ts w) (pat a) v V)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) = firstPatternRestriction (pat b) (inside e v) → a=b) :
    Fintype.card A ≤ 2^512 * Fintype.card (IsoAt w e) * Fintype.card (IsoAt w v) := by
  let E (a : A) := (align a).1.choose
  let V (a : A) := (align a).2.choose
  have he (a : A) : FirstDenseAlignment (ts w) (pat a) e (E a) := (align a).1.choose_spec
  have hv (a : A) : FirstDenseAlignment (ts w) (pat a) v (V a) := (align a).2.choose_spec
  let record (a : A) := ((code w (pat a),E a),V a)
  have unique : Function.Injective record := by
    intro a b eq
    have table := congrArg (fun z => z.1.1) eq
    have sameE : E a=E b := congrArg (fun z => z.1.2) eq
    have sameV : V a=V b := congrArg Prod.snd eq
    have hbe : FirstDenseAlignment (ts w) (pat b) e (E a) := sameE ▸ he b
    have hbv : FirstDenseAlignment (ts w) (pat b) v (V a) := sameV ▸ hv b
    have ab := dense_pair_le w (mins a) (shared a) (he a) (hv a) hbe hbv table
    have ba := dense_pair_le w (mins b) (shared b) hbe hbv (he a) (hv a) table.symm
    exact inj a b (Prod.ext (le_antisymm ab.1 ba.1) (le_antisymm ab.2 ba.2))
  have bd := Fintype.card_le_of_injective record unique
  have tables : Fintype.card ((Pos → Pos → Bool) × (Pos → Pos → Bool)) = 2^512 := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [←pow_mul,←pow_add]
  simpa only [Fintype.card_prod,tables] using bd

end EllipsoidFitting.Roadmap.ShortCollision
