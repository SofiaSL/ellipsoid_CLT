import roadmap.critical_escape_paired_fibers
import roadmap.critical_minimum_centered_vanishing

/-! # Exact Wick normalization throughout the minimum fourth-trace stratum

At deficit two, saturation limits each occupied row-column coordinate to
two chronological blocks. A matched slot and its mate therefore provide
the only two Fourier groups on that coordinate. Their degrees agree, so
the Wick factorial is exact even when both endpoints are exceptional. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private coordColor coord_matches coord_group_iff from graph.polynomial.horizontal.chain_factorials

private theorem slot_active {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    ActiveCoordinateAt p q.1 q.2 a.1.1 := by
  have he := coord_matches q a
  have hh := a.2.isLt
  change a.2.val < (if overlapCoordinateOf p a.1 = q then _ else 0) at hh
  rw [ite_eq_left he] at hh
  exact ⟨_,_,(Nat.zero_le _).trans_lt hh,(Prod.ext_iff.mp he).1,(Prod.ext_iff.mp he).2⟩

private theorem minimum_coordinate_cover {n m d : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 2)
    (q : OverlapCoordinate X.pattern) :
    ∃ u v : Fin 4 × Bool, u ≠ v ∧ ∀ a : CoordinateSlots X.pattern q.1 q.2,
      coordColor (alternatingFlip 2) q a = u ∨ coordColor (alternatingFlip 2) q a = v := by
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  cases isEmpty_or_nonempty (CoordinateSlots X.pattern q.1 q.2) with
  | inl he => exact ⟨(0,false),(0,true),by decide,fun a => (he.false a).elim⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    let b := (X.witness q).val a
    have huv : coordColor (alternatingFlip 2) q a ≠ coordColor (alternatingFlip 2) q b :=
      fun e => (X.witness q).property.2 a ((coord_group_iff hsect q a b).mpr e).symm
    refine ⟨_,_,huv,fun z => ?_⟩
    by_contra! h
    have hs := ShortCollision.minimum_survivor_saturated (q:=2) hd C X hlive hz
    have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
    exact ShortCollision.saturated_coordinate_not_three' X.trees X.pattern hp (by positivity) hs q.1 q.2
      (fun e => h.1 (congrArg (horizontalChainGroup (alternatingFlip 2)) e))
      (fun e => h.2 (congrArg (horizontalChainGroup (alternatingFlip 2)) e))
      (fun e => huv (congrArg (horizontalChainGroup (alternatingFlip 2)) e))
      (slot_active q z) (slot_active q a) (slot_active q b)

/-- On each quotient coordinate two distinct Fourier groups carry equal degree.
The number of legal local Wick pairings equals the factorial of that common
degree. Both degrees are zero when the coordinate is empty. -/
theorem minimum_paired_fourier_coordinate {n m d : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 2)
    (q : OverlapCoordinate X.pattern) :
    ∃ u v : ProfileGroup, u ≠ v ∧
      overlapCoordinateContractions X.pattern q = (chainTableDegree (alternatingFlip 2) q u).factorial ∧
      chainTableDegree (alternatingFlip 2) q v = chainTableDegree (alternatingFlip 2) q u ∧
      ∀ w, w ≠ u → w ≠ v → chainTableDegree (alternatingFlip 2) q w = 0 := by
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  obtain ⟨u,v,huv,hcover⟩ := minimum_coordinate_cover hd C X hlive hz q
  let color := coordColor (alternatingFlip 2) q
  let A (u : ProfileGroup) := {a : CoordinateSlots X.pattern q.1 q.2 // color a = u}
  let E := (Wick.recolorEquiv (fun a : CoordinateSlots X.pattern q.1 q.2 => a.1) color
    (coord_group_iff hsect q)).trans (Wick.twoFiberPairingEquiv color u v huv hcover)
  let e : A u ≃ A v := E (X.witness q)
  refine ⟨u,v,huv,(Nat.card_congr (E.trans (Equiv.equivCongr (Equiv.refl (A u)) e.symm))).trans Nat.card_perm,
    Nat.card_congr e.symm,?_⟩
  intro w hwu hwv
  let : IsEmpty (A w) := ⟨fun a => (hcover a.1).elim (fun h => hwu (a.2.symm.trans h))
    (fun h => hwv (a.2.symm.trans h))⟩
  exact Nat.card_of_isEmpty (α:=A w)

/-- Exact squared factorial normalization at each quotient coordinate. -/
theorem minimum_coordinate_wick_factorial {n m d : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 2)
    (q : OverlapCoordinate X.pattern) :
    (overlapCoordinateContractions X.pattern q)^2 = ∏ u, (chainTableDegree (alternatingFlip 2) q u).factorial := by
  obtain ⟨u,v,huv,he,hv,hs⟩ := minimum_paired_fourier_coordinate hd C X hlive hz q
  rw [Finset.prod_eq_mul_of_mem u v (Finset.mem_univ _) (Finset.mem_univ _) huv,he,hv,pow_two]
  rintro w _ ⟨hwu,hwv⟩
  rw [hs w hwu hwv]
  rfl

/-- The multiplicity of every live minimum-deficit fourth-trace pattern
is exactly the product of its eight square-root table factorials, at any
tail length and for every physical label embedding. -/
theorem minimum_wick_factorial {d m n : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = 2)
    (rs : Quotient X.pattern.square ↪ Fin m) (cs : Quotient X.pattern.circle ↪ Fin d) :
    (overlapContractionCount X.pattern : ℝ) =
      ∏ u, Real.sqrt (∏ x, ((labeledChainTable (alternatingFlip 2) u rs cs x).factorial:ℝ)) :=
  wick_factorial_of_coordinate_squares (minimum_coordinate_wick_factorial hd C X hlive hz) rs cs

end EllipsoidFitting.Roadmap.ProfileEscape
