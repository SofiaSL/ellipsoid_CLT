import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.rooted.singleton_circle_bound
import graph.vertical.initial.mp_defect
import graph.cactus_separator

/-!
# Separator geometry

This module collects the following parts, each in its own section:

- `charge`: Actual local charges outside the separator exceptions
- `charge_exceptions`: The two exact local separator exceptions
- `charge_sum`: Summing endpoint and internal-copy charges
- `separator_geometry`: The actual cactus separator for a wrapped horizontal source
-/

/-! ## `charge` -/

section

/-! # Actual local charges outside the separator exceptions

Every chronological copy contributes at least one. Higher sectors already
contribute two. A positive middle term supplies the second unit in either
of the two exceptional collision sectors.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem localCharge_ge_one {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K) :
    1 ≤ localCharge p k b := by
  have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  have hdi : ((singletonCirclesAt p b).card : ℤ) ≤ (repeatIndicator k b : ℤ) := by
    exact_mod_cast hd
  have hM : (0 : ℤ) ≤ (weightedMiddle p b : ℤ) := Int.natCast_nonneg _
  have hL : (0 : ℤ) ≤ (circleLoss p b : ℤ) := Int.natCast_nonneg _
  by_cases hk0 : k b=0
  · have hr : repeatIndicator k b=1 := by simp only [repeatIndicator,hk0,ite_true]
    unfold localCharge
    rw [hr] at hdi ⊢
    omega
  · have hr : repeatIndicator k b=0 := by simp only [repeatIndicator,hk0,ite_false]
    have hm' := hm b
    unfold SectorMarked at hm'
    rw [ite_eq_right hk0] at hm'
    have hpos : 1 ≤ circleLoss p b := by
      by_cases hk4 : k b=4
      · rw [ite_eq_left hk4] at hm'
        exact circleLoss_pos_of_collision p b hm'.2.1
      · rw [ite_eq_right hk4] at hm'
        rw [circleLoss_eq_two_of_boundaryMatch p b hm'.2]
        decide
    have hLi : (1 : ℤ) ≤ (circleLoss p b : ℤ) := by exact_mod_cast hpos
    unfold localCharge
    rw [hr] at hdi ⊢
    omega

theorem localCharge_ge_two_of_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K)
    (hmid : 1 ≤ weightedMiddle p b) : 2 ≤ localCharge p k b := by
  have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  have hdi : ((singletonCirclesAt p b).card : ℤ) ≤ (repeatIndicator k b : ℤ) := by
    exact_mod_cast hd
  have hMi : (1 : ℤ) ≤ (weightedMiddle p b : ℤ) := by exact_mod_cast hmid
  have hLi : (0 : ℤ) ≤ (circleLoss p b : ℤ) := Int.natCast_nonneg _
  by_cases hk0 : k b=0
  · have hr : repeatIndicator k b=1 := by simp only [repeatIndicator,hk0,ite_true]
    unfold localCharge
    rw [hr] at hdi ⊢
    omega
  · have hr : repeatIndicator k b=0 := by simp only [repeatIndicator,hk0,ite_false]
    have hm' := hm b
    unfold SectorMarked at hm'
    rw [ite_eq_right hk0] at hm'
    have hpos : 1 ≤ circleLoss p b := by
      by_cases hk4 : k b=4
      · rw [ite_eq_left hk4] at hm'
        exact circleLoss_pos_of_collision p b hm'.2.1
      · rw [ite_eq_right hk4] at hm'
        rw [circleLoss_eq_two_of_boundaryMatch p b hm'.2]
        decide
    have hLi' : (1 : ℤ) ≤ (circleLoss p b : ℤ) := by exact_mod_cast hpos
    unfold localCharge
    rw [hr] at hdi ⊢
    omega

theorem localCharge_ge_two_of_higher_sector {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K)
    (hk0 : k b ≠ 0) (hk4 : k b ≠ 4) : 2 ≤ localCharge p k b := by
  have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  have hr : repeatIndicator k b=0 := by simp only [repeatIndicator,hk0,ite_false]
  rw [hr] at hd
  have hz : (singletonCirclesAt p b).card=0 := by omega
  have hm' := hm b
  simp only [SectorMarked,ite_eq_right hk0,ite_eq_right hk4] at hm'
  have hL := circleLoss_eq_two_of_boundaryMatch p b hm'.2
  unfold localCharge
  rw [hr,hz,hL]
  have hM : (0 : ℤ) ≤ (weightedMiddle p b : ℤ) := Int.natCast_nonneg _
  omega

theorem localCharge_ge_two_of_repeat_nonexceptional {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K)
    (hk0 : k b=0) (hgood : (singletonCirclesAt p b).card=0 ∨ 1 ≤ circleLoss p b) :
    2 ≤ localCharge p k b := by
  have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  have hr : repeatIndicator k b=1 := by simp only [repeatIndicator,hk0,ite_true]
  rw [hr] at hd
  have hM : (0 : ℤ) ≤ (weightedMiddle p b : ℤ) := Int.natCast_nonneg _
  have hL : (0 : ℤ) ≤ (circleLoss p b : ℤ) := Int.natCast_nonneg _
  unfold localCharge
  rw [hr]
  rcases hgood with hgood | hgood
  · rw [hgood]
    omega
  · have hdi : ((singletonCirclesAt p b).card : ℤ) ≤ 1 := by exact_mod_cast hd
    have hLi : (1 : ℤ) ≤ (circleLoss p b : ℤ) := by exact_mod_cast hgood
    omega

theorem localCharge_ge_two_of_fresh_loss_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K)
    (hk0 : k b ≠ 0) (hL : circleLoss p b=2) : 2 ≤ localCharge p k b := by
  have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  have hr : repeatIndicator k b=0 := by simp only [repeatIndicator,hk0,ite_false]
  rw [hr] at hd
  have hz : (singletonCirclesAt p b).card=0 := by omega
  have hM : (0 : ℤ) ≤ (weightedMiddle p b : ℤ) := Int.natCast_nonneg _
  unfold localCharge
  rw [hr,hz,hL]
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `charge_exceptions` -/

section

/-! # The two exact local separator exceptions -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem localCharge_lt_two_forces_exception {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K)
    (hsmall : localCharge p k b < 2) :
    weightedMiddle p b=0 ∧
      ((k b=0 ∧ circleLoss p b=0 ∧ (singletonCirclesAt p b).card=1) ∨
        (k b=4 ∧ circleLoss p b=1 ∧ (singletonCirclesAt p b).card=0)) := by
  have hmid : weightedMiddle p b=0 := by
    by_contra hn
    have hmpos : 1 ≤ weightedMiddle p b := by omega
    have hlarge := localCharge_ge_two_of_middle p k W hK hshape hm b hmpos
    omega
  refine ⟨hmid,?_⟩
  by_cases hk0 : k b=0
  · apply Or.inl
    have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
    have hr : repeatIndicator k b=1 := by simp only [repeatIndicator,hk0,ite_true]
    rw [hr] at hd
    have hL : circleLoss p b=0 := by
      by_contra hn
      have hlarge := localCharge_ge_two_of_repeat_nonexceptional p k W hK hshape hm b
        hk0 (Or.inr (show 1 ≤ circleLoss p b by omega))
      omega
    have hT : (singletonCirclesAt p b).card=1 := by
      by_contra hn
      have hz : (singletonCirclesAt p b).card=0 := by omega
      have hlarge := localCharge_ge_two_of_repeat_nonexceptional p k W hK hshape hm b
        hk0 (Or.inl hz)
      omega
    exact ⟨hk0,hL,hT⟩
  · apply Or.inr
    have hk4 : k b=4 := by
      by_contra hn
      have hlarge := localCharge_ge_two_of_higher_sector p k W hK hshape hm b hk0 hn
      omega
    have hd := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
    have hr : repeatIndicator k b=0 := by simp only [repeatIndicator,hk0,ite_false]
    rw [hr] at hd
    have hz : (singletonCirclesAt p b).card=0 := by omega
    have hm' := hm b
    simp only [SectorMarked,ite_eq_right hk0,ite_eq_left hk4] at hm'
    have hpos := circleLoss_pos_of_collision p b hm'.2.1
    have hle := circleLoss_le_two p b
    have hL : circleLoss p b=1 := by
      by_contra hn
      have htwo : circleLoss p b=2 := by omega
      have hlarge := localCharge_ge_two_of_fresh_loss_two p k W hK hshape hm b hk0 htwo
      omega
    exact ⟨hk4,hL,hz⟩

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `charge_sum` -/

section

/-! # Summing endpoint and internal-copy charges -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- The two chronological endpoint copies cost at most two units in total. -/
theorem sum_charge_ge_twice_sub_two {K : ℕ} (hK : 1 < K) (f : Fin K → ℤ)
    (hbase : ∀ b,1 ≤ f b)
    (hinside : ∀ b,0 < b.val → b.val+1 < K → 2 ≤ f b) :
    2*(K : ℤ)-2 ≤ ∑ b,f b := by
  let first : Fin K := ⟨0,by omega⟩
  let last : Fin K := ⟨K-1,by omega⟩
  have hpoint (b : Fin K) :
      2-(if b=first then (1 : ℤ) else 0)-(if b=last then (1 : ℤ) else 0) ≤ f b := by
    by_cases hb0 : b=first
    · subst b
      have hb := hbase first
      simp only [ite_true]
      split <;> omega
    · by_cases hb1 : b=last
      · subst b
        simpa [hb0] using hbase last
      · have hpositive : 0 < b.val := by
          by_contra h
          have he : b=first := Fin.ext (by dsimp only [first]; omega)
          exact hb0 he
        have hbefore : b.val+1 < K := by
          by_contra h
          have he : b=last := Fin.ext (by dsimp only [last]; have hh := b.isLt; omega)
          exact hb1 he
        simpa only [hb0,hb1,ite_false,sub_zero] using hinside b hpositive hbefore
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hpoint b)
  simp [Finset.sum_sub_distrib] at hsum
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `separator_geometry` -/

section

/-! # The actual cactus separator for a wrapped horizontal source

A horizontal source wraps to its literal proper parent node. Nonconstant
row colors therefore give two mixed circles. Both are SOURCE circles: an
outer column meets only the new root and cannot be mixed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open Quantitative CactusSeparatorProof HorizontalSpaceSupport
open InitialWrapHermite.ChildTransport

theorem horizontal_source_wrap_is_proper {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ t : DerivationTree,Cactus.Proper t ∧ τ.wrap=Cactus.encode t := by
  obtain ⟨n,ts,hp,rfl⟩ := exists_children hτ
  refine ⟨.node 0 (List.ofFn ts),?_,?_⟩
  · apply Cactus.Proper.branch
    · simp only [List.length_ofFn]
      omega
    · intro u hu
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hu
      exact hp b
  · simp only [Cactus.encode,FramedShape.stem,List.map_ofFn,Function.comp_def]
    change (FramedShape.chain (List.ofFn (fun b => Cactus.encode (ts b)))).wrap=
      FramedShape.terminal (List.ofFn (fun b => Cactus.encode (ts b)))
    rw [List.ofFn_succ]
    rfl

private theorem encoded_row_color_two_mixed_circles (σ : FramedShape)
    (hσ : ∃ t : DerivationTree,σ=Cactus.encode t)
    (f : Fin σ.squares → Bool) (hf : ∃ u v,f u ≠ f v) :
    2 ≤ (Finset.univ.filter
      (CircleMixed σ.toShape (fun q _ => f q))).card := by
  obtain ⟨t,rfl⟩ := hσ
  obtain ⟨u,v,huv⟩ := hf
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated t u
  obtain ⟨d,hd⟩ := Cactus.encode_square_not_isolated t v
  have hs := cactus_two_color_separator t (fun q _ => f q)
    ⟨u,c,v,d,Nat.pos_of_ne_zero hc,Nat.pos_of_ne_zero hd,huv⟩
  have hz : Finset.univ.filter
      (SquareMixed (Cactus.encode t).toShape (fun q _ => f q))=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro q _
    rintro ⟨c,d,_,_,hne⟩
    exact hne rfl
  rw [hz] at hs
  simpa only [Finset.card_empty,mul_zero,zero_add] using hs

theorem wrap_mixed_circle_is_internal (τ : FramedShape)
    (f : Fin τ.wrap.squares → Bool) (c : Fin τ.wrap.toShape.circles)
    (hc : CircleMixed τ.wrap.toShape (fun q _ => f q) c) : 2 ≤ c.val := by
  obtain ⟨u,v,hu,hv,huv⟩ := hc
  by_contra hc2
  have hc0 : ¬2 ≤ c.val := hc2
  have huroot : u.val=0 := by
    by_contra hz
    change 0 < τ.wrap.edge u c at hu
    simp [FramedShape.wrap,hz,hc0] at hu
  have hvroot : v.val=0 := by
    by_contra hz
    change 0 < τ.wrap.edge v c at hv
    simp [FramedShape.wrap,hz,hc0] at hv
  exact huv (congrArg f (Fin.ext (huroot.trans hvroot.symm)))

/-- Two distinct original source circles witness every nonconstant row
coloring of the actual proper wrap. No overlap-pattern separator is assumed. -/
theorem wrap_two_mixed_source_circles_of_encoded {τ : FramedShape}
    (hτ : ∃ t : DerivationTree, τ.wrap=Cactus.encode t) (f : Fin τ.wrap.squares → Bool)
    (hf : ∃ u v,f u ≠ f v) :
    ∃ e g : Fin (τ.interior+2),e ≠ g ∧
      CircleMixed τ.wrap.toShape (fun q _ => f q) (τ.wrapEmbedding.circle e) ∧
      CircleMixed τ.wrap.toShape (fun q _ => f q) (τ.wrapEmbedding.circle g) := by
  have hc := encoded_row_color_two_mixed_circles τ.wrap hτ f hf
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (by omega :
    1 < (Finset.univ.filter (CircleMixed τ.wrap.toShape (fun q _ => f q))).card)
  have hcm := (Finset.mem_filter.mp hc).2
  have hdm := (Finset.mem_filter.mp hd).2
  have hc2 := wrap_mixed_circle_is_internal τ f c hcm
  have hd2 := wrap_mixed_circle_is_internal τ f d hdm
  let e : Fin (τ.interior+2) := ⟨c.val-2,by
    have hh := c.isLt
    change c.val < τ.interior+4 at hh
    omega⟩
  let g : Fin (τ.interior+2) := ⟨d.val-2,by
    have hh := d.isLt
    change d.val < τ.interior+4 at hh
    omega⟩
  have he : τ.wrapEmbedding.circle e=c := by
    apply Fin.ext
    change e.val+2=c.val
    dsimp only [e]
    omega
  have hg : τ.wrapEmbedding.circle g=d := by
    apply Fin.ext
    change g.val+2=d.val
    dsimp only [g]
    omega
  refine ⟨e,g,?_,?_,?_⟩
  · intro h
    exact hcd (he.symm.trans ((congrArg τ.wrapEmbedding.circle h).trans hg))
  · rw [he]
    exact hcm
  · rw [hg]
    exact hdm

theorem horizontal_source_two_mixed_source_circles {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (f : Fin τ.wrap.squares → Bool)
    (hf : ∃ u v,f u ≠ f v) :
    ∃ e g : Fin (τ.interior+2),e ≠ g ∧
      CircleMixed τ.wrap.toShape (fun q _ => f q) (τ.wrapEmbedding.circle e) ∧
      CircleMixed τ.wrap.toShape (fun q _ => f q) (τ.wrapEmbedding.circle g) :=
  wrap_two_mixed_source_circles_of_encoded (by obtain ⟨t,_,ht⟩ := horizontal_source_wrap_is_proper hτ; exact ⟨t,ht⟩) f hf

end EllipsoidFitting.Graph.InitialRootedWick

end
