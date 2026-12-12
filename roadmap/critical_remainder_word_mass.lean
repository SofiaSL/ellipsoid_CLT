import roadmap.critical_nonback_geometry_asymmetric_count
import roadmap.critical_nonback_geometry
import roadmap.critical_nonback
import roadmap.critical_fluctuation_level_upper

/-!
# Critical remainder word mass

This module collects the following parts, each in its own section:

- `critical_nonback_pinned_rows`: Shared-row self-pair mass in the first nonbacktracking collision
- `critical_nonback_pinned_energy`: Full tree-size shared-row self-pairs
- `critical_nonback_pinned_deep`: Full-support normalization for repeated-column collisions
- `critical_nonback_pinned_weighted`: Orbit-weighted Parseval for signed first-collision sectors
- `critical_remainder_word_mass`: Total cost of the actual signed horizontal words
-/

/-! ## `critical_nonback_pinned_rows` -/

section

/-! # Shared-row self-pair mass in the first nonbacktracking collision

Fix both trees and sum the squares of their original Gaussian weights over
all glued label pairs sharing a sample row. This includes the case of an
overlapping Hermite cell. An occupied row costs at most 625 in the mixed
fourth moment, while its probability of appearing in the second injection
is proportional to the product of the tree costs divided by the sample size. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

open private singleNorm coordinate_square_product from roadmap.critical_fluctuation_first
open private row_product_one_le from roadmap.critical_fluctuation_first
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The two injective row labelings meet. -/
def sharedRow {τ σ : FramedShape} {d m : ℕ} (L : PairLabeling τ σ d m) : Prop :=
  ∃ a, L.rightSquare a ∈ Set.range L.leftSquare

/-- Contribution of identical glued placements in the quadratic expansion.
The shared-row restriction retains arbitrary column coincidences. -/
noncomputable def sharedRowSelfMass (t u : DerivationTree) (d m : ℕ) : ℝ :=
  ∑ L : PairLabeling (Cactus.encode t) (Cactus.encode u) d m, if sharedRow L then
    (∫ v, L.weight v ^ 2 ∂gaussianSample d m) else 0

private def gluedColumns (τ σ : FramedShape) (d : ℕ) :=
  Σ c : Fin τ.toShape.circles ↪ Fin d, {z : Fin σ.toShape.circles ↪ Fin d // z σ.toShape.left=c τ.toShape.right}

private noncomputable instance (τ σ : FramedShape) (d : ℕ) : Fintype (gluedColumns τ σ d) :=
  inferInstanceAs (Fintype (Σ c : Fin τ.toShape.circles ↪ Fin d,
    {z : Fin σ.toShape.circles ↪ Fin d // z σ.toShape.left=c τ.toShape.right}))

private def labelEquiv (τ σ : FramedShape) (d m : ℕ) :
    PairLabeling τ σ d m ≃ (Fin τ.toShape.squares ↪ Fin m) × (Fin σ.toShape.squares ↪ Fin m) × gluedColumns τ σ d where
  toFun L := ⟨L.leftSquare,L.rightSquare,⟨L.leftCircle,⟨L.rightCircle,L.glue.symm⟩⟩⟩
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.val,p.2.2.2.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem embedding_bound (a m : ℕ) : (Fintype.card (Fin a ↪ Fin m):ℝ) ≤ (m:ℝ)^a := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  exact_mod_cast Nat.descFactorial_le_pow m a

private theorem gluedColumns_bound (τ σ : FramedShape) (d : ℕ) :
    (Fintype.card (gluedColumns τ σ d):ℝ) ≤ (d:ℝ)^τ.toShape.circles * (d:ℝ)^(σ.toShape.circles-1) := by
  let F := fun c : Fin τ.toShape.circles ↪ Fin d =>
    {z : Fin σ.toShape.circles ↪ Fin d // z σ.toShape.left=c τ.toShape.right}
  have h (c : Fin τ.toShape.circles ↪ Fin d) : (Fintype.card (F c):ℝ) ≤ (d:ℝ)^(σ.toShape.circles-1) := by
    have hx := sum_subtype_indicator (fun z : Fin σ.toShape.circles ↪ Fin d => z σ.toShape.left=c τ.toShape.right)
      (fun _ => (1:ℝ))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hx
    have hfixed := sum_embeddings_fixed_value σ.toShape.left (c τ.toShape.right)
    have hc : (Fintype.card (F c):ℝ) = ((d-1).descFactorial (σ.toShape.circles-1):ℕ) := hx.trans (by
      simp only [Fintype.card_fin] at hfixed
      apply Eq.trans _ hfixed
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> rfl)
    rw [hc]
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le d 1) _)
  change (Fintype.card (Σ c,F c):ℝ) ≤ _
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply (Finset.sum_le_sum (fun c _ => h c)).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (embedding_bound _ _) (by positivity)

private noncomputable def rowPrice {a b m : ℕ} (s : Fin a ↪ Fin m) (u : Fin b ↪ Fin m) : ℝ :=
  ∏ j, if u j ∈ Set.range s then (625:ℝ) else 1

private theorem pair_bound {d m : ℕ} (t u : DerivationTree)
    (L : PairLabeling (Cactus.encode t) (Cactus.encode u) d m) :
    (if sharedRow L then ∫ v, L.weight v ^ 2 ∂gaussianSample d m else 0) ≤
      ((Cactus.encode t).toShape.hermiteNorm d * (Cactus.encode u).toShape.hermiteNorm d) *
        (2*(rowPrice L.leftSquare L.rightSquare-1)) := by
  let τ := (Cactus.encode t).toShape
  let σ := (Cactus.encode u).toShape
  let F := τ.placedIndex (Cactus.encode_index_le_two t) L.leftSquare L.leftCircle
  let G := σ.placedIndex (Cactus.encode_index_le_two u) L.rightSquare L.rightCircle
  let N := τ.hermiteNorm d * σ.hermiteNorm d
  have hN : 0≤ N := by dsimp [N,hermiteNorm]; positivity
  have hR := row_product_one_le L.leftSquare L.rightSquare
  change 1 ≤ rowPrice L.leftSquare L.rightSquare at hR
  by_cases h : sharedRow L
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := h
    have hprice : 625 ≤ rowPrice L.leftSquare L.rightSquare := by
      let W (k : Fin σ.squares) := if L.rightSquare k ∈ Set.range L.leftSquare then (625:ℝ) else 1
      change 625 ≤ ∏ k,W k
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have he : 1 ≤ ∏ k ∈ Finset.univ.erase j,W k := by
        apply Finset.one_le_prod₀
        intro k _
        dsimp only [W]; split_ifs <;> norm_num
      have hW : W j = 625 := ite_eq_left hj
      rw [hW]
      linarith only [he]
    have he (T : BipartiteShape) (ht : ∀ a b,T.index a b≤2)
        (s : Fin T.squares ↪ Fin m) (c : Fin T.circles ↪ Fin d) :
        (∏ a,∏ b,singleNorm d (T.placedIndex ht s c a b)) = T.hermiteNorm d :=
      T.prod_placedIndex ht s c (fun _ _ k => singleNorm d k) (by intros; simp [singleNorm])
    have hi := coordinate_square_product F G
    change (∫ v, coordinateHermite F v^2*coordinateHermite G v^2 ∂gaussianSample d m) =
      (∏ a,∏ b,singleNorm d (τ.placedIndex _ _ _ a b))*(∏ a,∏ b,singleNorm d (σ.placedIndex _ _ _ a b))*_ at hi
    rw [he,he] at hi
    have hk := kernelRatio_le_row_product τ (Cactus.encode_index_le_two t) u L.leftSquare L.leftCircle
      L.rightSquare L.rightCircle
    have hk' : (kernelRatio F G:ℝ) ≤ rowPrice L.leftSquare L.rightSquare := by
      dsimp only [rowPrice]
      exact_mod_cast hk
    change (∫ v,(τ.labelingWeight v L.leftSquare L.leftCircle*σ.labelingWeight v L.rightSquare L.rightCircle)^2
      ∂gaussianSample d m) ≤ _
    simp only [mul_pow,τ.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two t),
      σ.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two u)]
    exact hi.le.trans (mul_le_mul_of_nonneg_left (by linarith only [hk',hprice]) hN)
  · rw [ite_eq_right h]
    exact mul_nonneg hN (by linarith only [hR])

theorem sharedRowSelfMass_bound {d m : ℕ} (hm : 0 < m) (t u : DerivationTree)
    (hcost : 624*(t.cost:ℝ)*u.cost ≤ (m:ℝ)) :
    sharedRowSelfMass t u d m ≤
      ((Cactus.encode t).toShape.hermiteNorm d * (Cactus.encode u).toShape.hermiteNorm d) *
      ((d:ℝ)^(Cactus.encode t).toShape.circles * (d:ℝ)^((Cactus.encode u).toShape.circles-1)) *
      ((m:ℝ)^t.cost*(m:ℝ)^u.cost) * (2496*(t.cost:ℝ)*u.cost/m) := by
  let T := Cactus.encode t
  let U := Cactus.encode u
  let N := T.toShape.hermiteNorm d * U.toShape.hermiteNorm d
  let C := (d:ℝ)^T.toShape.circles * (d:ℝ)^(U.toShape.circles-1)
  let R (s : Fin T.toShape.squares ↪ Fin m) (v : Fin U.toShape.squares ↪ Fin m) := rowPrice s v-1
  have hN : 0≤ N := by dsimp [N,hermiteNorm]; positivity
  have hC : 0≤ C := by dsimp [C]; positivity
  have hR (s v) : 0≤ R s v := sub_nonneg.mpr (row_product_one_le s v)
  have hs : T.toShape.squares=t.cost := Cactus.encode_squares _
  have hu : U.toShape.squares=u.cost := Cactus.encode_squares _
  have hr (s : Fin T.toShape.squares ↪ Fin m) : (∑ v,R s v) ≤
      (m:ℝ)^u.cost*(1248*(t.cost:ℝ)*u.cost/m) := by
    have h := row_overlap_sum_linear s (b:=U.toShape.squares) hm (by simpa only [hs,hu] using hcost)
    dsimp only [R,rowPrice]
    simpa only [hs,hu] using h
  have hrow : (∑ s : Fin T.toShape.squares ↪ Fin m,∑ v,R s v) ≤
      ((m:ℝ)^t.cost*(m:ℝ)^u.cost)*(1248*(t.cost:ℝ)*u.cost/m) := by
    apply (Finset.sum_le_sum (fun s _ => hr s)).trans
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hh := embedding_bound T.toShape.squares m
    have hh' : (Fintype.card (Fin T.toShape.squares ↪ Fin m):ℝ) ≤ (m:ℝ)^t.cost := hh.trans_eq (by rw [hs])
    exact (mul_le_mul_of_nonneg_right hh' (by positivity : 0≤(m:ℝ)^u.cost*(1248*(t.cost:ℝ)*u.cost/m))).trans_eq (by ring)
  apply (Finset.sum_le_sum (fun L _ => pair_bound t u L)).trans
  let e := labelEquiv T U d m
  change (∑ L : PairLabeling T U d m, N*(2*R L.leftSquare L.rightSquare)) ≤ _
  rw [←e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ s,∑ v,∑ _c : gluedColumns T U d,N*(2*R s v)) ≤ _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hh (s v) : (Fintype.card (gluedColumns T U d):ℝ)*(N*(2*R s v)) = (2*N*(Fintype.card (gluedColumns T U d):ℝ))*R s v := by ring
  simp_rw [hh,←Finset.mul_sum]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (gluedColumns_bound T U d) (by linarith : 0≤2*N)) hrow
    (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun v _ => hR s v) (by positivity : 0≤2*N*C)
  exact hb.trans_eq (by dsimp only [N,C,T,U]; ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_energy` -/

section

/-! # Full tree-size shared-row self-pairs

The squared coefficient of each retained pair pays for both Gaussian norms.
After summation only the second cost moment remains. The estimate applies
to signed filter differences on either calibrated Gaussian sample. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance

open private weighted_square from roadmap.critical_fluctuation_first
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

theorem tree_norm_bound {d m : ℕ} {γ : ℝ} (hd : 0< d) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (t : DerivationTree) (ht : Cactus.Proper t) :
    (Cactus.encode t).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode t) d m ≤ γ^t.cost := by
  let T := (Cactus.encode t).toShape
  have hc : 1 ≤ (Fintype.card (Iso T T):ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨Iso.refl T⟩)
  rw [encode_norm_mul_backtrackPower t hd hcal]
  calc
    _ ≤ (Fintype.card (Iso T T):ℝ)*((2:ℝ)^t.leafCount*(γ/2)^t.cost) :=
          le_mul_of_one_le_left (by positivity) hc
    _ = Cactus.leadingCovariance γ t t := by unfold Cactus.leadingCovariance; ring
    _ ≤ _ := by simpa using Cactus.leadingCovariance_row_le hg t {t} (by simpa using ht)

/-- Unit-cost normalization leaves a factor of order `d/m` for a shared
sample row, including all Hermite contacts on that row. -/
theorem sharedRowSelfMass_normalized {d m : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (t u : DerivationTree) (ht : Cactus.Proper t) (hu : Cactus.Proper u)
    (hcost : 624*(t.cost:ℝ)*u.cost ≤ (m:ℝ)) :
    sharedRowSelfMass t u d m ≤ (2496*(d:ℝ)/m)*(γ^t.cost * t.cost)*(γ^u.cost * u.cost) := by
  have hb := sharedRowSelfMass_bound hm t u (d:=d) hcost
  let Z (a : DerivationTree) := (Cactus.encode a).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode a) d m
  have hb' : sharedRowSelfMass t u d m ≤ (2496*(d:ℝ)/m)*(t.cost:ℝ)*u.cost*(Z t*Z u) := by
    apply hb.trans_eq
    dsimp only [Z,backtrackPowerFactor]
    simp only [Cactus.encode_circles,Nat.add_sub_cancel,FramedShape.toShape_squares,Cactus.encode_squares,pow_succ]
    ring
  have h0 (a) : 0≤ Z a := by dsimp [Z,backtrackPowerFactor,hermiteNorm]; positivity
  exact hb'.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul (tree_norm_bound hd hg hcal t ht) (tree_norm_bound hd hg hcal u hu)
      (h0 u) (pow_nonneg hg _)) (by positivity)).trans_eq (by ring))

/-- Sum all coincident-placement contributions with any pair coefficient
bounded in square by the original squared tree coefficients. -/
theorem sharedRow_self_pairs {d m : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hcost : ∀ t ∈ f.support,∀ u ∈ f.support,624*(t.cost:ℝ)*u.cost ≤ (m:ℝ))
    (hV : orderedMass γ f ≤ 1) (a : f.support → f.support → ℝ)
    (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2) :
    (∑ t,∑ u,(a t u)^2*sharedRowSelfMass t.val u.val d m) ≤
      (2496*(d:ℝ)/m)*FiniteForcing.costMoment γ f := by
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  let w (t : f.support) := p t*(t.val.cost:ℝ)
  let B := 2496*(d:ℝ)/m
  have hp (t) : 0≤ p t := by dsimp [p]; positivity
  have hB : 0≤ B := by dsimp [B]; positivity
  have hentry (t u : f.support) : (a t u)^2*sharedRowSelfMass t.val u.val d m ≤ B*(w t*w u) := by
    have hmass : 0 ≤ sharedRowSelfMass t.val u.val d m := by
      apply Finset.sum_nonneg
      intro L _
      split_ifs
      · exact integral_nonneg fun _ => sq_nonneg _
      · rfl
    apply (mul_le_mul (ha t u)
      (sharedRowSelfMass_normalized hd hm hg hcal t.val u.val (hf _ t.property) (hf _ u.property)
        (hcost _ t.property _ u.property)) hmass (sq_nonneg _)).trans_eq
    dsimp [B,p,w]; ring
  have htot : ∑ t,p t ≤ 1 := by
    exact (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have hsec : (∑ t,w t)^2 ≤ FiniteForcing.costMoment γ f := by
    have hc := weighted_square p (fun t => (t.val.cost:ℝ)) hp
    apply hc.trans ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (sq_nonneg _)) htot).trans_eq ?_)
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  calc
    _ ≤ ∑ t,∑ u,B*(w t*w u) := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hentry t u
    _ = B*(∑ t,w t)^2 := by simp_rw [←Finset.mul_sum,←Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsec hB

/-- On both calibrated witnesses, the full retained-tree mass of identical
shared-row placements is at most a fixed constant times `d/m`. -/
theorem calibrated_sharedRow_self_pairs {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ a : f.support → f.support → ℝ, (∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2) →
        (∑ t,∑ u,(a t u)^2*sharedRowSelfMass t.val u.val d (m d)) ≤ 2496*300000000*(d:ℝ)/m d := by
  filter_upwards [witness_cost_square_room hε hu hs fam 624 (by norm_num),calibrated_backtrack_inputs hε hu hs fam]
    with d hroom ⟨hd,hm,hb,_,hv,hM⟩ f a ha
  let γ := aspect d (m d)
  let S := (witness hε hu).size d
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hsize {t : DerivationTree} (ht : t ∈ f.support) : (t.cost:ℝ)≤ S := by
    exact_mod_cast retained_support_cost _ _ _ _ _ ht
  have hcap (t) (ht : t ∈ f.support) (u) (hu : u ∈ f.support) : 624*(t.cost:ℝ)*u.cost ≤ (m d:ℝ) := by
    apply le_trans _ hroom
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hsize ht) (hsize hu) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ)≤624)).trans_eq' (by ring)
  apply (sharedRow_self_pairs hd (hd.trans_le hm) (γ:=γ) (by dsimp [γ,aspect]; positivity)
    (by dsimp [γ,aspect]; ring) f (retained_support_proper _ _ _ _ hb) hcap hV a ha).trans
  exact (mul_le_mul_of_nonneg_left hM (by positivity : (0:ℝ)≤2496*(d:ℝ)/m d)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_deep` -/

section

/-! # Full-support normalization for repeated-column collisions

The independent count of the allowed sample and coordinate label maps is
summed against the actual squared tree coefficients. The only surviving
size factor is the repeated-column price itself. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance
open EllipsoidFitting.Roadmap.FirstFluctuation (tree_norm_bound)

/-- Single-pair energy retaining the actual two tree costs in the row price. -/
private theorem cost_pair_energy {d m S q k : ℕ} (hd : 0< d) (hm : 0 < m) (t u : DerivationTree)
    (ht : (t.cost:ℝ)≤ S) (hu : (u.cost:ℝ)≤ S)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (P : PairLabeling (Cactus.encode t) (Cactus.encode u) d m → Prop) (hP : ∀ L,P L → q≤ rowRepeats L ∧ k≤ circleRepeats L) :
    let Z := fun w : DerivationTree => (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
    (∑ L,if P L then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤
      (d:ℝ)*(Z t*Z u)*(Real.exp 1)^2*(625*((t.cost:ℝ)+u.cost)^2/m)^q*((4*(S:ℝ)+1)^2/d)^k := by
  let A := Cactus.encode t
  let B := Cactus.encode u
  let R := (A.join B).toShape.squares
  let N := (A.join B).toShape.circles
  have hR : R=t.cost+u.cost := by
    change A.squares+B.squares=_
    simp only [A,B,Cactus.encode_squares]
  have hN : N=2*t.cost+2*u.cost+1 := by
    have ht := Cactus.encode_circles t
    have hu := Cactus.encode_circles u
    change A.interior+2 = _ at ht
    change B.interior+2 = _ at hu
    change A.interior+B.interior+1+2=_
    omega
  have hR' : (R:ℝ) ≤ 2*(S:ℝ) := by rw [hR,Nat.cast_add]; linarith
  have hN' : (N:ℝ) ≤ 4*(S:ℝ)+1 := by rw [hN]; push_cast; linarith
  have hb := pair_self_energy_repeated hd hm t u q k P hP
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R) hR' 2) (by norm_num)).trans hrows)
    ((pow_le_pow_left₀ (Nat.cast_nonneg N) hN' 2).trans hcols)
  let Z (w : DerivationTree) := (Cactus.encode w).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode w) d m
  have he : A.toShape.hermiteNorm d*B.toShape.hermiteNorm d*((m:ℝ)^R*(d:ℝ)^N) = (d:ℝ)*(Z t*Z u) := by
    dsimp only [Z,backtrackPowerFactor,A,B]
    rw [hR,hN]
    simp only [Cactus.encode_circles,Nat.add_sub_cancel,FramedShape.toShape_squares,Cactus.encode_squares,pow_add,pow_one]
    ring
  change _ ≤ A.toShape.hermiteNorm d*B.toShape.hermiteNorm d*((m:ℝ)^R*(d:ℝ)^N)*(Real.exp 1)^2*
    (625*(R:ℝ)^2/m)^q*((N:ℝ)^2/d)^k at hb
  rw [he] at hb
  apply hb.trans
  apply mul_le_mul
  · rw [hR,Nat.cast_add]
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hN' 2) (Nat.cast_nonneg _)) k
  · positivity
  · dsimp [Z,backtrackPowerFactor,hermiteNorm]
    positivity

/-- Every positive column repetition beyond gluing contributes a factor
`(4S+1)^2/d` to the normalized self-pair mass. -/
theorem deep_joint_self_energy_of_budget {d m S q k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ)
    (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (c : f.support → f.support → ℝ) (hc : ∀ t u,0≤ c t u)
    (hbgt : ∀ t u,c t u * (((Cactus.encode t.val).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode t.val) d m)*
      ((Cactus.encode u.val).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode u.val) d m)) ≤
      (γ^t.val.cost*(f t.val)^2)*(γ^u.val.cost*(f u.val)^2))
    (P : ∀ t u : f.support, PairLabeling (Cactus.encode t.val) (Cactus.encode u.val) d m → Prop)
    (hP : ∀ t u L,P t u L → q≤ rowRepeats L ∧ k≤ circleRepeats L) :
    (∑ t,∑ u,c t u*(∑ L, if P t u L then ∫ v, L.weight v^2 ∂gaussianSample d m else 0)) ≤
      (d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^q*((4*(S:ℝ)+1)^2/d)^k := by
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  let C := (d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^q*((4*(S:ℝ)+1)^2/d)^k
  have hp t : 0≤ p t := by dsimp [p]; positivity
  have hC : 0≤ C := by dsimp [C]; positivity
  have hmass : ∑ t,p t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have single (t u : f.support) : c t u*(∑ L, if P t u L then ∫ v, L.weight v^2 ∂gaussianSample d m else 0) ≤
      C*(p t*p u) := by
    let Z (w : DerivationTree) := (Cactus.encode w).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode w) d m
    have ht : (t.val.cost:ℝ) ≤ S := by exact_mod_cast hs _ t.property
    have hu : (u.val.cost:ℝ) ≤ S := by exact_mod_cast hs _ u.property
    have hb := cost_pair_energy (q:=q) (k:=k) hd hm t.val u.val ht hu hrows hcols (P t u) (hP t u)
    have hrprob := pow_le_pow_left₀ (by positivity : 0≤625*((t.val.cost:ℝ)+u.val.cost)^2/m)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show (t.val.cost:ℝ)+u.val.cost≤2*(S:ℝ) by linarith) 2) (by norm_num : (0:ℝ)≤625))
          (Nat.cast_nonneg m)) q
    have hprob' := mul_le_mul_of_nonneg_right hrprob (by positivity : 0≤((4*(S:ℝ)+1)^2/d)^k)
    have hb' := mul_le_mul_of_nonneg_left hb (hc t u)
    apply hb'.trans
    calc _ = ((d:ℝ)*(Real.exp 1)^2)*(c t u*(Z t.val*Z u.val))*
                ((625*((t.val.cost:ℝ)+u.val.cost)^2/m)^q*((4*(S:ℝ)+1)^2/d)^k) := by ring
         _ ≤ ((d:ℝ)*(Real.exp 1)^2)*(p t*p u)*
                ((625*(2*(S:ℝ))^2/m)^q*((4*(S:ℝ)+1)^2/d)^k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbgt t u) (by positivity)) hprob'
                (by positivity) (by dsimp [p]; positivity)
         _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ∑ t,∑ u,C*(p t*p u) := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => single t u
    _ = C*((∑ t,p t)*(∑ t,p t)) := by simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    _ ≤ C*1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg fun t _ => hp t)).trans ((one_mul _).le.trans hmass)) hC
    _ = _ := mul_one _

/-- The original coefficients obey the normalized self-pair budget. -/
theorem deep_joint_self_energy_normalized {d m S q k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : ∀ t u : f.support, PairLabeling (Cactus.encode t.val) (Cactus.encode u.val) d m → Prop)
    (hP : ∀ t u L,P t u L → q≤ rowRepeats L ∧ k≤ circleRepeats L) :
    (∑ t,∑ u,(a t u)^2*(∑ L, if P t u L then ∫ v, L.weight v^2 ∂gaussianSample d m else 0)) ≤
      (d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^q*((4*(S:ℝ)+1)^2/d)^k := by
  apply deep_joint_self_energy_of_budget hd hm hg f hs hV hrows hcols (fun t u => (a t u)^2)
    (fun _ _ => sq_nonneg _) _ P hP
  intro t u
  let Z (w : DerivationTree) := (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
  have hZ (w) : 0≤ Z w := by dsimp [Z,hermiteNorm,backtrackPowerFactor]; positivity
  apply (mul_le_mul (ha t u) (mul_le_mul (tree_norm_bound hd hg hcal _ (hf _ t.property))
    (tree_norm_bound hd hg hcal _ (hf _ u.property)) (hZ _) (pow_nonneg hg _)) (mul_nonneg (hZ _) (hZ _))
    (sq_nonneg _)).trans_eq
  ring

/-- Column-only specialization with the unrestricted row contribution. -/
theorem deep_self_energy_normalized {d m S k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : ∀ t u : f.support, PairLabeling (Cactus.encode t.val) (Cactus.encode u.val) d m → Prop)
    (hP : ∀ t u L,P t u L → k≤ circleRepeats L) :
    (∑ t,∑ u,(a t u)^2*(∑ L, if P t u L then ∫ v, L.weight v^2 ∂gaussianSample d m else 0)) ≤
      (d:ℝ)*(Real.exp 1)^2*((4*(S:ℝ)+1)^2/d)^k := by
  simpa only [pow_zero,mul_one] using deep_joint_self_energy_normalized (q:=0) hd hm hg hcal f hf hs hV hrows hcols
    a ha P (fun t u L h => ⟨Nat.zero_le _,hP t u L h⟩)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_weighted` -/

section

/-! # Orbit-weighted Parseval for signed first-collision sectors

Weighting each placement by its two tree orbit prices keeps the class
count and its Gaussian normalization together. The two factors cancel
before the tree coefficients are summed. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion VerticalTailVariance
open private integral_weighted_coordinateHermite_mul from graph.exact_covariance
open private pairSector_poly from roadmap.critical_nonback_geometry

private theorem weighted_fourier_sum {I : Type*} [Fintype I] {d m : ℕ} {B : ℝ}
    (E : Finset I) (F : I → FourierIndex d m) (a ρ : I → ℝ) (hρ : ∀ i,0<ρ i)
    (hcard : ∀ Z, (∑ w ∈ E.filter (fun w => F w = Z),ρ w) ≤ B) :
    (∫ v, (∑ w ∈ E,a w*coordinateHermite (F w) v)^2 ∂gaussianSample d m) ≤
      B*∑ w ∈ E,((a w)^2/ρ w)*fourierWeight (F w) := by
  let c (Z : FourierIndex d m) := ∑ w ∈ E.filter (fun w => F w=Z),a w
  have he (v) : (∑ w ∈ E,a w*coordinateHermite (F w) v) = ∑ Z,c Z*coordinateHermite Z v := by
    rw [←Finset.sum_fiberwise E F]
    apply Finset.sum_congr rfl
    intro Z _
    dsimp only [c]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  have hnorm : (∫ v, (∑ Z,c Z*coordinateHermite Z v)^2 ∂gaussianSample d m) =
      ∑ Z,(c Z)^2*fourierWeight Z := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro Z _
      rw [integral_finsetSum]
      · simp [integral_weighted_coordinateHermite_mul]
      · intro Y _
        exact (((coordinateHermite_isPolyFn Y).smul _).mul ((coordinateHermite_isPolyFn Z).smul _)).integrable
    · intro Z _
      apply integrable_finsetSum
      intro Y _
      exact (((coordinateHermite_isPolyFn Y).smul _).mul ((coordinateHermite_isPolyFn Z).smul _)).integrable
  simp_rw [he]
  rw [hnorm,←Finset.sum_fiberwise E F,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Z _
  have hz := fourierWeight_nonneg Z
  let T := E.filter (fun w => F w=Z)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun w => Real.sqrt (ρ w)) (fun w => a w/Real.sqrt (ρ w))
  have hl (w) : Real.sqrt (ρ w)*(a w/Real.sqrt (ρ w))=a w := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hρ w))]
  simp_rw [hl,div_pow,Real.sq_sqrt (hρ _).le] at hcs
  have hb : (c Z)^2 ≤ B*(∑ w ∈ T,(a w)^2/ρ w) :=
    hcs.trans (mul_le_mul_of_nonneg_right (hcard Z) (Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (hρ w).le))
  apply (mul_le_mul_of_nonneg_right hb hz).trans_eq
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]

private theorem weighted_entry_energy {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (Z : PairRecord f d m → FourierIndex d m)
    (ρ : f.support → f.support → ℝ) (hρ : ∀ t u,0<ρ t u) (B : ℝ) (hrep : ∀ z,P z → ∀ v,z.2.2.weight v=coordinateHermite (Z z) v)
    (hcard : ∀ i j F, (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F),ρ z.1 z.2.1) ≤ B) (i j : Fin d) :
    (∫ v, pairSector f a P v i j ^2 ∂gaussianSample d m) ≤
      (B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
        ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v, z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j)
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  have hE z : z ∈ E ↔ P z ∧ z.source=i ∧ z.target=j := by simp [E]
  have hc (F : FourierIndex d m) : (∑ z ∈ E.filter (fun z => Z z=F),ρ z.1 z.2.1) ≤ B := by
    simpa only [E,Finset.filter_filter] using hcard i j F
  have he (v) : pairSector f a P v i j = ∑ z ∈ E,A z*coordinateHermite (Z z) v := by
    unfold pairSector
    rw [←Finset.sum_filter]
    exact Finset.sum_congr rfl fun z hz => by rw [hrep z ((hE _).mp hz).1]
  simp_rw [he]
  have h := weighted_fourier_sum E Z A (fun z => ρ z.1 z.2.1) (fun z => hρ z.1 z.2.1) hc
  apply h.trans_eq
  rw [← Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  simp_rw [hrep z ((hE _).mp hz).1,integral_coordinateHermite_sq]
  rfl

/-- The multiplicity bound charges the total positive weight in each Fourier
fiber. Its reciprocal is inserted into the self-pair sum. -/
theorem pairSector_frobenius_le_weighted {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (Z : PairRecord f d m → FourierIndex d m)
    (ρ : f.support → f.support → ℝ) (hρ : ∀ t u,0<ρ t u) (B : ℝ) (hrep : ∀ z,P z → ∀ v,z.2.2.weight v=coordinateHermite (Z z) v)
    (hcard : ∀ i j F, (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F),ρ z.1 z.2.1) ≤ B) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (B:ℝ)*(∑ t,∑ u,((a t u)^2/ρ t u) *
        ∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let A := pairSector f a P
  let W := fun z : PairRecord f d m => ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hE : (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((pairSector_poly f a P i j).pow 2).integrable))
    · intro i _
      exact integrable_finsetSum _ (fun j _ => ((pairSector_poly f a P i j).pow 2).integrable)
  apply hE.le.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => weighted_entry_energy f a P Z ρ hρ B hrep hcard i j))).trans_eq ?_)
  change (∑ i,∑ j,(B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then W z else 0) = _
  simp_rw [←Finset.mul_sum]
  congr 1
  let K := fun (i j : Fin d) (z : PairRecord f d m) => if P z ∧ z.source=i ∧ z.target=j then W z else 0
  change (∑ i, ∑ j, ∑ z,K i j z)=_
  have hswap : (∑ i, ∑ j,∑ z,K i j z) = ∑ z,∑ i,∑ j,K i j z := by
    calc _ = ∑ i, ∑ z,∑ j,K i j z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [hswap]
  have h (z : PairRecord f d m) :
      (∑ i,∑ j,K i j z) = if P z then W z else 0 := by
    dsimp only [K]
    by_cases hp : P z
    · simp only [hp,true_and,ite_and]
      simp
    · simp [hp]
  simp_rw [h]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp only [W]
  split_ifs <;> simp


/-- Exact cancellation of the two reciprocal orbit prices with the two
original finite Hermite normalizations in the repeated-label count. -/
theorem orbit_weighted_self_energy {d m S q k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → q≤ rowRepeats z.2.2 ∧ k≤ circleRepeats z.2.2) :
    (∑ t,∑ u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
      (∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0)) ≤
        (d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^q*((4*(S:ℝ)+1)^2/d)^k := by
  apply deep_joint_self_energy_of_budget hd hm hg f hs hV hrows hcols
    (fun t u => (a t u)^2/(orbitPrice t.val*orbitPrice u.val))
    (fun t u => div_nonneg (sq_nonneg _) (mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)) _
    (fun t u L => P ⟨t,u,L⟩) (fun _ _ _ h => hP _ h)
  intro t u
  have hnorm (z : DerivationTree) :
      (Cactus.encode z).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode z) d m =
        orbitPrice z*γ^z.cost := by
    rw [encode_norm_mul_backtrackPower z hd hcal,orbitPrice,div_pow]
    ring
  rw [hnorm,hnorm]
  calc _ = (a t u)^2*(γ^t.val.cost*γ^u.val.cost) := by
         field_simp [(orbitPrice_pos t.val).ne',(orbitPrice_pos u.val).ne']
       _ ≤ _ := (mul_le_mul_of_nonneg_right (ha t u) (by positivity)).trans_eq (by ring)

/-- A weighted bound on the number of reconstructions gives the full signed
matrix energy of a fixed-contact stratum. The bound is independent of any
other allocation of the matrix entries or tree signs. -/
theorem separated_exact_contact_energy {d m S k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → z.Separate ∧ circleRepeats z.2.2=k)
    {B : ℝ} (hB : 0≤ B) (hcount : ∀ i j F,
      (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F),
          orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ B) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
       B*((d:ℝ)*(Real.exp 1)^2*((4*(S:ℝ)+1)^2/d)^k) := by
  apply (pairSector_frobenius_le_weighted f a P PairRecord.rowIndex (fun t u => orbitPrice t.val*orbitPrice u.val)
    (fun t u => mul_pos (orbitPrice_pos t.val) (orbitPrice_pos u.val))
    B (fun z hz v => z.weight_eq_rowIndex (hP z hz).1 v) hcount).trans
  apply mul_le_mul_of_nonneg_left _ hB
  simpa only [pow_zero,mul_one] using orbit_weighted_self_energy (q:=0) (k:=k) hd hm hg hcal f hs hV
    hrows hcols a ha P (fun z hz => ⟨Nat.zero_le _,(hP z hz).2.ge⟩)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_remainder_word_mass` -/

section

/-! # Total cost of the actual signed horizontal words

The squared child coefficients define a subprobability law with bounded
second cost moment. Exponential tilting at log(d)/K gives a polynomially
small mass outside a total cost linear in the word length and in K. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion VerticalTailVariance OriginalEstimatesProof
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem exp_le_quadratic {x : ℝ} (hx : 0≤ x) :
    Real.exp x ≤ 1+x+x^2*Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h'
  nlinarith only [h',mul_le_mul_of_nonneg_left (by linarith only [h'] :
    Real.exp x-1 ≤ x*Real.exp x) hx]

/-- Exponential moment bound under the actual coefficient envelope. The
dimension enters only through the maximum child cost S and the tilt t. -/
private theorem child_mgf {α : Type*} [Fintype α] (p c : α → ℝ) {M t S : ℝ}
    (hp : ∀ i, 0≤ p i) (hc : ∀ i, 1≤ c i) (hS : ∀ i, c i≤ S)
    (hm : ∑ i, p i ≤ 1) (hM : ∑ i, p i*(c i)^2 ≤ M)
    (ht : 0≤ t) (hsmall : t*Real.exp (t*S)≤1) :
    ∑ i, p i*Real.exp (t*c i) ≤ Real.exp (2*M*t) := by
  have he (i) : Real.exp (t*c i) ≤ 1+(2*t)*(c i)^2 := by
    have hci := hc i
    have hti : t*Real.exp (t*c i)≤1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS i) ht)) ht).trans hsmall
    have hc' : c i ≤ (c i)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hci) (zero_le_one.trans hci)]
    apply (exp_le_quadratic (mul_nonneg ht (zero_le_one.trans hci))).trans
    nlinarith only [mul_le_mul_of_nonneg_left hc' ht,
      mul_le_mul_of_nonneg_left hti (mul_nonneg ht (sq_nonneg (c i)))]
  calc _ ≤ ∑ i, (p i+(2*t)*(p i*(c i)^2)) := Finset.sum_le_sum fun i _ =>
             (mul_le_mul_of_nonneg_left (he i) (hp i)).trans_eq (by ring)
       _ = (∑ i,p i)+(2*t)*∑ i,p i*(c i)^2 := by rw [Finset.sum_add_distrib,Finset.mul_sum]
       _ ≤ 1 + (2*t)*M := add_le_add hm (mul_le_mul_of_nonneg_left hM (by positivity))
       _ ≤ _ := by simpa only [add_comm,mul_right_comm (2:ℝ)] using Real.add_one_le_exp (2*M*t)

/-- The signed word norm uses a product of squared child weights. Excluding
total cost above 2Mj+L costs at most exp(-tL), uniformly in the length j. -/
theorem word_mass_above_linear_cost {α : Type*} [Fintype α] (p c : α → ℝ) {M t S : ℝ}
    (hp : ∀ i, 0≤ p i) (hc : ∀ i, 1≤ c i) (hS : ∀ i, c i≤ S)
    (hm : ∑ i, p i ≤ 1) (hM : ∑ i, p i*(c i)^2 ≤ M)
    (ht : 0≤ t) (hsmall : t*Real.exp (t*S)≤1) (j : ℕ) (L : ℝ) :
    (∑ w : Fin j → α, if 2*M*j+L < ∑ i, c (w i) then ∏ i,p (w i) else 0) ≤
      Real.exp (-(t*L)) := by
  let U := 2*M*j+L
  have hexp := Real.exp_pos (t*U)
  have prod_id (w : Fin j → α) : (∏ i,p (w i))*Real.exp (t*∑ i,c (w i)) =
      ∏ i,(p (w i)*Real.exp (t*c (w i))) := by rw [Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
  have hb := calc
    (∑ w : Fin j → α, if U < ∑ i,c (w i) then ∏ i,p (w i) else 0)*Real.exp (t*U)
      ≤ ∑ w : Fin j → α, ∏ i,(p (w i)*Real.exp (t*c (w i))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro w _
        rw [←prod_id]
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht))
            (Finset.prod_nonneg fun _ _ => hp _)
        · exact (zero_mul _).le.trans (mul_nonneg (Finset.prod_nonneg fun _ _ => hp _) (Real.exp_pos _).le)
    _ = (∑ i,p i*Real.exp (t*c i))^j := by simpa only using (Fintype.sum_pow (fun i => p i*Real.exp (t*c i)) j).symm
    _ ≤ (Real.exp (2*M*t))^j := pow_le_pow_left₀
          (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
          (child_mgf p c hp hc hS hm hM ht hsmall) _
  apply (le_div_iff₀ hexp).mpr hb |>.trans_eq
  rw [←Real.exp_nat_mul,←Real.exp_sub]
  congr 1
  dsimp [U]
  ring

private abbrev secondCostBound : ℝ := 300000000

/-- Threshold on the sum of child costs, in units of the original trees. -/
noncomputable def wordCostBudget (ε : ℝ) (d j : ℕ) : ℝ :=
  2*secondCostBound*j+3840*(witnessCutoff+1)*(degree ε d:ℝ)

private theorem tilt_eventually {ε : ℝ} (hκ : 1/16 ≤ exponent ε) :
    ∀ᶠ d : ℕ in atTop, let K := (degree ε d:ℝ)
      let C := witnessCutoff+1
      let t := Real.log d/(48*C*K)
      0< t ∧ t*Real.exp (t*(C*K))≤1 ∧
        Real.exp (-(t*(3840*C*K))) = (d:ℝ)^(-(80:ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound zero_lt_one,eventually_ge_atTop (2:ℕ)] with d hl hd
  let K := (degree ε d:ℝ)
  let C := witnessCutoff+1
  have hd1 : (1:ℝ)< d := by exact_mod_cast hd
  have hd0 := zero_le_one.trans_lt hd1
  have hC : 1≤ C := by dsimp [C]; linarith only [witnessCutoff_pos]
  have hC0 := zero_lt_one.trans_le hC
  have hK : (d:ℝ)^exponent ε ≤ K := Nat.le_ceil _
  have hK0 := (Real.rpow_pos_of_pos hd0 _).trans_le hK
  have hK1 : (d:ℝ)^(1/24+1/48:ℝ) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith only [hκ])).trans hK
  have hlog' : Real.log d ≤ (d:ℝ)^(1/24:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hl
  let t := Real.log d/(48*C*K)
  change 0< t ∧ t*Real.exp (t*(C*K))≤1 ∧ Real.exp (-(t*(3840*C*K)))=_
  refine ⟨div_pos (Real.log_pos hd1) (by positivity),?_,?_⟩
  · have ht : t*(C*K) = Real.log d*(1/48) := by dsimp [t]; field_simp
    rw [ht,←Real.rpow_def_of_pos hd0]
    dsimp only [t]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg hd0.le _)).trans
    rw [←Real.rpow_add hd0]
    exact hK1.trans (le_mul_of_one_le_left hK0.le (by linarith : 1≤48*C))
  · rw [Real.rpow_def_of_pos hd0]
    congr 1
    dsimp [t]
    field_simp
    ring

/-- For either calibrated input, all word lengths have at most d^(-80) of
their squared coefficient mass above the linear total-cost budget. -/
theorem word_mass_of_degree_and_moments {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hκ : 1/16 ≤ exponent ε)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hdata : ∀ᶠ d : ℕ in atTop,
      let γ := aspect d (m d)
      let f := retainedWith ε b (witness hε hu).size d
      orderedMass γ f ≤ 1 ∧ FiniteForcing.costMoment γ f ≤ 300000000) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      let γ := aspect d (m d)
      (∑ w : Fin j → f.support, if wordCostBudget ε d j < ∑ i, ((w i).val.cost:ℝ)
        then ∏ i, γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ (d:ℝ)^(-(80:ℝ)) := by
  filter_upwards [hdata,tilt_eventually hκ]
    with d ⟨hv,hM⟩ ⟨ht,hsmall,he⟩ j
  let K := (degree ε d:ℝ)
  let C := witnessCutoff+1
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  have hmass : ∑ t, p t ≤ 1 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)]
    exact hv
  have hm : ∑ t : f.support,p t*(t.val.cost:ℝ)^2 ≤ secondCostBound := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
    exact hM
  have hS (t : f.support) : (t.val.cost:ℝ) ≤ C*K :=
    (by exact_mod_cast retained_support_cost _ _ _ _ _ t.property :
      (t.val.cost:ℝ) ≤ ((witness hε hu).size d:ℝ)).trans (witness_size_le hε hu d)
  exact (word_mass_above_linear_cost p (fun t => (t.val.cost:ℝ)) (fun t => by dsimp [p,γ,aspect]; positivity)
    (fun t => by exact_mod_cast t.val.cost_pos) hS hmass hm ht.le hsmall j (3840*C*K)).trans_eq he

/-- The two calibrated samples satisfy the word-mass estimate throughout
the internal endpoint schedule. -/
theorem calibrated_word_mass {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      let γ := aspect d (m d)
      (∑ w : Fin j → f.support, if wordCostBudget ε d j < ∑ i, ((w i).val.cost:ℝ)
        then ∏ i, γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ (d:ℝ)^(-(80:ℝ)) := by
  apply word_mass_of_degree_and_moments hε hu (by unfold exponent; linarith)
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d ⟨_,_,hc,_,hv,hM⟩
  exact ⟨by simpa only [orderedMass,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv,hM⟩

end EllipsoidFitting.Roadmap.HorizontalTasks

end
