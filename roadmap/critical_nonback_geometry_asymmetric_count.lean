import roadmap.critical_fluctuation_first
import roadmap.critical_glue_block_sampling
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import graph.horizontal.full_backtrack
import graph.peak.weight_sum

/-!
# Critical nonback geometry asymmetric count

This module collects the following parts, each in its own section:

- `critical_fluctuation_first_high_gaussian`: Charging all higher Gaussian contractions to repeated sample rows
- `critical_fluctuation_first_high_root`: Twelfth moment of a centered rooted square
- `critical_fluctuation_first_mixture`: High moments of the filtered terminal backtrack
- `critical_fluctuation_first_cost_mixture`: Cost-weighted twelfth moments for the filtered diagonal backtrack
- `critical_nonback_geometry`: Squared Gaussian weights of nonfresh terminal label pairs
- `critical_nonback_geometry_asymmetric_count`: Counting repeat choices between two injectively labeled factors
-/

/-! ## `critical_fluctuation_first_high_gaussian` -/

section

/-! # Charging all higher Gaussian contractions to repeated sample rows

Each shared row has total degree four per incident tree. A sample row used
by only one tree contributes exactly its Gaussian norm. If h is the number
of repeated row labels, at most 8h original slots lie on shared rows.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped Classical BigOperators NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Quantitative Wick
open private singleNorm from roadmap.critical_fluctuation_first
open EllipsoidFitting.Roadmap.FirstFluctuation (RootLabels centeredAtom)

private theorem scalar_bound {n : ℕ} (d : ℕ) (k : Fin n → Fin 3) :
    (∫ x : ℝ, ∏ j, (sampleHermite d (k j)).eval x ^ 2 ∂gaussianReal 0 (d:ℝ≥0)⁻¹) ≤
      (∏ j, singleNorm d (k j)) * ((4*n:ℕ):ℝ)^(∑ j,(k j).val) := by
  let D : Fin n × Fin 2 → ℕ := fun p => (k p.1).val
  let A := Σ p : Fin n × Fin 2, Fin (D p)
  let U := ∑ j,(k j).val
  have sumD : (∑ p,D p) = 2*U := by simp [D,U,Fintype.sum_prod_type,Finset.mul_sum]
  have hw := hermite_product_wick_expansion_fintype d D
  have hcard : Fintype.card A = 2*U := by simpa only [A,Fintype.card_sigma,Fintype.card_fin] using sumD
  have hU : U ≤ n*2 := (Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    show (k j).val ≤ 2 from by omega).trans_eq (by simp)
  have hcount := pairing_card_le_cap_pow_half (fun a : A => a.1) (4*n) (by omega)
  rw [hcard,show 2*U/2=U by omega] at hcount
  have hh : (∫ x : ℝ, ∏ j,(sampleHermite d (k j)).eval x ^ 2 ∂gaussianReal 0 (d:ℝ≥0)⁻¹) =
      (Nat.card (Pairing (fun a : A => a.1)):ℝ)*(d:ℝ)⁻¹^U := by
    simpa only [D,Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      sumD,show 2*U/2=U by omega] using hw
  have hfac : 1 ≤ ∏ j, ((k j).val.factorial:ℝ) := Finset.one_le_prod₀ fun j _ => by
    exact_mod_cast (k j).val.factorial_pos
  rw [hh]
  simp only [singleNorm,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,one_div]
  change _ ≤ _*((d:ℝ)⁻¹^U)*_
  have hr : (Nat.card (Pairing (fun a : A => a.1)):ℝ) ≤ ((4*n:ℕ):ℝ)^U := by exact_mod_cast hcount
  nlinarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (d:ℝ)⁻¹^U),
    mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ (d:ℝ)⁻¹^U*((4*n:ℕ):ℝ)^U)]

private theorem scalar_unique {n : ℕ} (d : ℕ) (k : Fin n → Fin 3)
    (hu : ∀ j l, k j ≠ 0 → k l ≠ 0 → j=l) :
    (∫ x : ℝ, ∏ j, (sampleHermite d (k j)).eval x ^ 2 ∂gaussianReal 0 (d:ℝ≥0)⁻¹) =
      ∏ j, singleNorm d (k j) := by
  by_cases h : ∃ j, k j ≠ 0
  · obtain ⟨j,hj⟩ := h
    have h0 (l : Fin n) (hl : l ≠ j) : k l=0 := by by_contra h; exact hl (hu l j h hj)
    have hp (x : ℝ) : (∏ l,(sampleHermite d (k l)).eval x ^ 2) = (sampleHermite d (k j)).eval x ^ 2 := by
      apply Finset.prod_eq_single j <;> simp_all
    rw [show (∏ l,singleNorm d (k l))=singleNorm d (k j) from
      Finset.prod_eq_single j (fun l _ hl => by simp [h0 l hl,singleNorm]) (by simp)]
    simp_rw [hp,pow_two]
    simpa only [ite_true,singleNorm] using sampleHermite_orthogonal d (k j) (k j)
  · push Not at h
    simp [h,singleNorm]

private noncomputable def owners {a m n : ℕ} (s : Fin n → (Fin a ↪ Fin m)) (r : Fin m) :=
  Finset.univ.filter fun j => r ∈ Set.range (s j)

private theorem row_excess {a m n : ℕ} (s : Fin n → (Fin a ↪ Fin m)) :
    (∑ r, if 2 ≤ (owners s r).card then 4*(owners s r).card else 0) ≤
      8*(n*a - (Finset.univ.image (fun z : Fin n × Fin a => s z.1 z.2)).card) := by
  let V := Finset.univ.image (fun z : Fin n × Fin a => s z.1 z.2)
  have hv (r : Fin m) : r ∈ V ↔ (owners s r).Nonempty := by
    simp [V,owners,Finset.Nonempty,Set.mem_range]
  have sums : (∑ r, (owners s r).card) = n*a := by
    have hc (j : Fin n) : (Finset.univ.filter fun r => r ∈ Set.range (s j)).card = a := by
      rw [show (Finset.univ.filter fun r => r ∈ Set.range (s j))=Finset.univ.image (s j) by ext; simp]
      rw [Finset.card_image_of_injective _ (s j).injective]
      simp
    calc
      _ = ∑ r : Fin m, ∑ j : Fin n, if r ∈ Set.range (s j) then 1 else 0 := by
        simp only [owners,Finset.card_filter]
      _ = ∑ j : Fin n, ∑ r : Fin m, if r ∈ Set.range (s j) then 1 else 0 := Finset.sum_comm
      _ = ∑ _ : Fin n, a := by
        apply Finset.sum_congr rfl; intro j _
        simpa only [Finset.card_filter] using hc j
      _ = n*a := by simp
  have hsum (r : Fin m) :
      (if 2 ≤ (owners s r).card then 4*(owners s r).card else 0)+(if r ∈ V then 8 else 0) ≤
        8*(owners s r).card := by
    by_cases h : r ∈ V
    · have hpos := Finset.card_pos.mpr ((hv r).mp h)
      split_ifs <;> omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp (fun hh => h ((hv r).mpr hh))
      simp [h,he]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun r _ => hsum r
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,←Finset.mul_sum,sums] at he
  change _ ≤ 8*(n*a-V.card)
  have hvle : V.card ≤ n*a := (Finset.card_image_le).trans_eq (by simp)
  rw [Nat.mul_sub, Nat.mul_comm 8 V.card]
  simp only [Nat.cast_id] at he
  omega

theorem full_square_product_bound {d m n : ℕ} (t : DerivationTree) {i : Fin d}
    (z : Fin n → RootLabels (Cactus.encode t).toShape m i) :
    let T := (Cactus.encode t).toShape
    let s (j : Fin n) := (z j).1
    let H := n*T.squares - (Finset.univ.image (fun p : Fin n × Fin T.squares => s p.1 p.2)).card
    (∫ x, ∏ j, T.labelingWeight x (s j) (z j).2.val ^ 2 ∂gaussianSample d m) ≤
      (T.hermiteNorm d)^n * (((4*n:ℕ):ℝ)^8)^H := by
  intro T s H
  let ht := Cactus.encode_index_le_two t
  let F (j : Fin n) := T.placedIndex ht (s j) (z j).2.val
  let L (r : Fin m) (c : Fin d) (x : ℝ) := ∏ j, (sampleHermite d (F j r c)).eval x ^ 2
  let N (r : Fin m) (c : Fin d) := ∏ j, singleNorm d (F j r c)
  let V (r : Fin m) (c : Fin d) := ∑ j, (F j r c).val
  let B : ℝ := (4*n:ℕ)
  have hN (r c) : 0 ≤ N r c := Finset.prod_nonneg fun j _ => by
    unfold singleNorm; positivity
  have he (x) : (∏ j, T.labelingWeight x (s j) (z j).2.val ^ 2) = ∏ r, ∏ c,L r c (x r c) := by
    simp only [T.labelingWeight_eq_coordinateHermite ht,coordinateHermite,←Finset.prod_pow,L]
    rw [Finset.prod_comm (f:=fun j r => ∏ c,(sampleHermite d (F j r c)).eval (x r c)^2)]
    exact Finset.prod_congr rfl fun r _ => Finset.prod_comm
  have hi : (∫ x, ∏ j,T.labelingWeight x (s j) (z j).2.val ^ 2 ∂gaussianSample d m) =
      ∏ r, ∏ c, ∫ y : ℝ,L r c y ∂gaussianReal 0 (d:ℝ≥0)⁻¹ := by
    simp_rw [he]
    change (∫ x, ∏ r, ∏ c,L r c (x r c) ∂Measure.pi (fun _ : Fin m => gaussianPoint d)) = _
    rw [integral_fintype_prod_eq_prod (fun r (x : Fin d → ℝ) => ∏ c,L r c (x c))]
    exact Finset.prod_congr rfl fun r _ => integral_fintype_prod_eq_prod (L r)
  have hrow (j r) : ∑ c,(F j r c).val = if r ∈ Set.range (s j) then 4 else 0 := by
    split_ifs with h
    · obtain ⟨a,rfl⟩ := h
      rw [←Cactus.encode_row_sum t a]
      symm
      apply Fintype.sum_of_injective (z j).2.val (z j).2.val.injective
      · intro c hc; rw [show F j (s j a) c=0 from T.placedIndex_eq_zero_of_not_mem_circleRange ht _ _ _ hc]; rfl
      · intro c; exact (congrArg Fin.val (T.placedIndex_apply ht _ _ a c)).symm
    · simp [F,T.placedIndex_eq_zero_of_not_mem_squareRange ht _ _ h]
  have hdeg (r) : (∑ c,V r c) = 4*(owners s r).card := by
    unfold V; rw [Finset.sum_comm]; simp_rw [hrow]
    simp [owners,←Finset.sum_filter,mul_comm]
  have hlocal (r c) : (∫ y : ℝ,L r c y ∂gaussianReal 0 (d:ℝ≥0)⁻¹) ≤
      N r c * B^(if 2 ≤ (owners s r).card then V r c else 0) := by
    split_ifs with h
    · exact scalar_bound d _
    · rw [pow_zero,mul_one]
      apply le_of_eq (scalar_unique d _ ?_)
      intro j k hj hk
      apply Finset.card_le_one.mp (by omega : (owners s r).card ≤ 1)
      all_goals apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      · by_contra h0; exact hj (T.placedIndex_eq_zero_of_not_mem_squareRange ht _ _ h0 _)
      · by_contra h0; exact hk (T.placedIndex_eq_zero_of_not_mem_squareRange ht _ _ h0 _)
  have htot : (∏ r, ∏ c,N r c) = (T.hermiteNorm d)^n := by
    unfold N; simp_rw [Finset.prod_comm (f:=fun c j => singleNorm d (F j _ c))]
    rw [Finset.prod_comm]
    have hnorm j : (∏ r, ∏ c,singleNorm d (F j r c)) = T.hermiteNorm d :=
      T.prod_placedIndex ht _ _ (fun _ _ k => singleNorm d k) (by intros; simp [singleNorm])
    simp only [hnorm,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hsum : (∑ r, ∑ c, if 2 ≤ (owners s r).card then V r c else 0) ≤ 8*H := by
    convert row_excess s using 1
    congr 1
    funext r
    split_ifs <;> simp [*]
  rw [hi]
  have hnon (r c) : 0 ≤ ∫ y : ℝ,L r c y ∂gaussianReal 0 (d:ℝ≥0)⁻¹ :=
    integral_nonneg fun y => Finset.prod_nonneg fun _ _ => sq_nonneg _
  apply (Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun c _ => hnon r c)
    (fun r _ => Finset.prod_le_prod₀ (fun c _ => hnon r c) (fun c _ => hlocal r c))).trans
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,htot]
  by_cases hn : n=0
  · subst n; simp [H,B,V,owners]
  · rw [←pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by dsimp [B]; exact_mod_cast (show 1 ≤ 4*n by omega)) hsum)
      (pow_nonneg (by unfold hermiteNorm; positivity) _)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_high_root` -/

section

/-! # Twelfth moment of a centered rooted square

Expand the twelfth power before integrating. Centering forces overlaps in
the rows of all twelve copies. The row count pays six coincidences while
the pinned columns retain their original normalization. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (full_square_product_bound)
open private pinned_card_le from roadmap.critical_fluctuation_first
open EllipsoidFitting.Roadmap.FirstFluctuation (RootLabels pinned centeredAtom atom_poly)

private theorem sum_first_labels {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (F : (Fin n → α) → ℝ) :
    (∑ z : Fin n → α × β, F (fun j => (z j).1)) = (Fintype.card β:ℝ)^n * ∑ s,F s := by
  rw [←Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm,
    Fintype.sum_prod_type,Finset.mul_sum]
  simp [Equiv.arrowProdEquivProdArrow]

private theorem rootedSquare_twelfth_bound {d m : ℕ} (hm : 0 < m) (t : DerivationTree) (i : Fin d)
    (hroom : 144*(48:ℝ)^8*(t.cost:ℝ)^2 ≤ m)
    (hprod : ∀ z : Fin 12 → RootLabels (Cactus.encode t).toShape m i,
      (∫ x, ∏ j, (Cactus.encode t).toShape.labelingWeight x (z j).1 (z j).2.val ^ 2 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d)^12 *
          ((48:ℝ)^8)^(RepeatCount.hits (fun j => (z j).1))) :
    (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^12 ∂gaussianSample d m) ≤
      ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
        ((Real.exp 1*(144*(48:ℝ)^8)^6)*(((t.cost:ℝ)^2)/(m:ℝ))^6) := by
  let T := (Cactus.encode t).toShape
  let A := T.hermiteNorm d
  let B := (48:ℝ)^8
  let W (s : Fin 12 → (Fin T.squares ↪ Fin m)) := if RepeatCount.NoIsolated s then B^RepeatCount.hits s else 0
  let χ (z : Fin 12 → RootLabels T m i) (v : Fin m → Fin d → ℝ) := ∏ j,centeredAtom T (z j) v
  have hpos (s) : 0 ≤ W s := by dsimp [W]; split_ifs <;> positivity
  have hcenter (z : Fin 12 → RootLabels T m i) :
      (∫ x, χ z x ∂gaussianSample d m) ≤ A^12*W (fun j => (z j).1) := by
    have hh := centered_atoms_le_surviving_rows (Cactus.encode_index_le_two t) z
    apply hh.trans
    split_ifs with h
    · have hc : RepeatCount.NoIsolated (fun j => (z j).1) := h
      simpa only [W,hc,ite_true] using hprod z
    · have hc : ¬RepeatCount.NoIsolated (fun j => (z j).1) := h
      simp [W,hc]
  have hraw : (∫ v : Fin m → Fin d → ℝ, rootedSquare T i v ^12 ∂gaussianSample d m) ≤
      A^12*((Fintype.card (pinned T i):ℝ)^12*∑ s,W s) := by
    have hp (v : Fin m → Fin d → ℝ) : rootedSquare T i v ^12 = ∑ z,χ z v :=
      Fintype.sum_pow (fun l : RootLabels T m i => centeredAtom T l v) 12
    simp_rw [hp]
    rw [integral_finsetSum _ fun z _ => (IsPolyFn.prod Finset.univ (fun j _ => atom_poly T (z j))).integrable]
    apply (Finset.sum_le_sum (fun z _ => hcenter z)).trans_eq
    rw [←Finset.mul_sum, sum_first_labels]
  have hdim : T.squares = t.cost := Cactus.encode_squares t
  have hcard : B*((12*T.squares:ℕ):ℝ)^2 ≤ m := by
    rw [hdim, Nat.cast_mul]
    dsimp only [B]
    norm_num only [Nat.cast_ofNat]
    linarith only [hroom]
  have hcount := RepeatCount.weighted_noIsolated_le (n:=12) (q:=6) (a:=T.squares)
    (by decide) (by rw [hdim]; exact Nat.mul_pos (by decide) t.cost_pos) hm (B:=B) (by dsimp [B]; positivity) hcard
  have hcol := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card (pinned T i))) (pinned_card_le T i) 12
  have hsum : 0 ≤ ∑ s, W s := Finset.sum_nonneg (fun s _ => hpos s)
  have ha := mul_le_mul hcol hcount hsum (by positivity)
  apply hraw.trans ((mul_le_mul_of_nonneg_left ha (by positivity : 0≤ A^12)).trans_eq ?_)
  change A^12*(((d:ℝ)^(T.circles-1))^12*((m:ℝ)^(12*T.squares)*Real.exp 1*(B*((12*T.squares:ℕ):ℝ)^2/m)^6)) =
    (A*((m:ℝ)^T.squares*(d:ℝ)^(T.circles-1)))^12*(Real.exp 1*(144*B)^6*((t.cost:ℝ)^2/m)^6)
  rw [Nat.mul_comm 12 T.squares,pow_mul, hdim, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  ring

/-- A uniform twelfth moment for a single centered rooted square of arbitrary
tree size. The six row coincidences give the sixth power of `cost²/m`. -/
theorem rootedSquare_twelfth : ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ}, 0 < m →
    ∀ (t : DerivationTree) (i : Fin d), C*(t.cost:ℝ)^2 ≤ (m:ℝ) →
      (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^12 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
          (C*(((t.cost:ℝ)^2)/(m:ℝ))^6) := by
  let L := 144*(48:ℝ)^8
  let C := L + Real.exp 1*L^6
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro d m hm t i hroom
  have hL' : L*(t.cost:ℝ)^2 ≤ m := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ Real.exp 1*L^6)) (sq_nonneg _)).trans hroom
  have h := rootedSquare_twelfth_bound hm t i hL' (fun z => full_square_product_bound t z)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) (by positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_mixture` -/

section

/-! # High moments of the filtered terminal backtrack

Reversed isomorphic trees carry nonnegative mixture weights. Jensen's
inequality transfers a bound for a single normalized rooted square to the
actual diagonal entry without paying for the number of trees in the family. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
open private field scale scale_pos field_poly from roadmap.critical_fluctuation_first
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

theorem subprobability_twelfth {ι : Type*} [Fintype ι] (w y : ι → ℝ)
    (hw : ∀ i,0≤ w i) (hm : ∑ i,w i ≤ 1) :
    (∑ i,w i*y i)^12 ≤ ∑ i,w i*(y i)^12 := by
  have hconv := (show Even (12:ℕ) by decide).convexOn_pow (𝕜:=ℝ)
  have h := hconv.map_add_sum_le (t:=Finset.univ) (p:=y) (w:=w) (v:=1-∑ i,w i) (q:=0)
    (fun i _ => hw i) (sub_add_cancel _ _) (fun _ _ => Set.mem_univ _) (sub_nonneg.mpr hm) (Set.mem_univ _)
  simpa only [smul_eq_mul,mul_zero,zero_pow (by decide : 12≠0),zero_add] using h

/-- A uniform single-tree estimate transfers to every filter on the retained
coefficient family. Both sides involve the original Gaussian sample. -/
theorem filtered_backtrack_twelfth_of_root {d m : ℕ} (hd : 0< d) (hm : 0 < m) {γ C : ℝ}
    (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hC : 0≤ C)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (hV : leadingVariance γ (retained b L D S) ≤ 1)
    (hroot : ∀ t : DerivationTree, t.cost≤ S → ∀ i : Fin d,
      (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^ 12 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
          (C*((t.cost:ℝ)^2/m)^6)) (P : DerivationTree → Prop) (i : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel ((retained b L D S).filter P) 1 v i i)^12 ∂gaussianSample d m) ≤
      C*((S:ℝ)^2/m)^6 := by
  let f := retained b L D S
  let g := f.filter P
  let B := C*((S:ℝ)^2/m)^6
  obtain ⟨w,hw,htotal,he⟩ := filtered_backtrack_mixture hd hm hg hcal b L D S hb P i hV
  change ∀ v : Fin m → Fin d → ℝ, centeredBacktrackLevel g 1 v i i = ∑ u : g.support, w u*field u.val i v at he
  have hnorm (u : g.support) : (∫ v : Fin m → Fin d → ℝ,(field u.val i v)^12 ∂gaussianSample d m) ≤ B := by
    have hmem : u.val ∈ f.support := (Finset.mem_filter.mp u.property).1
    have hcost := retained_support_cost b L D S u.val hmem
    have h := hroot u.val hcost i
    simp only [field,div_pow,integral_div]
    apply (div_le_iff₀ (pow_pos (scale_pos _ hd hm) 12)).mpr
    have hc : (u.val.cost:ℝ) ≤ S := by exact_mod_cast hcost
    have hrat := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (Nat.cast_nonneg (α:=ℝ) m)
    have hb' : C*((u.val.cost:ℝ)^2/m)^6 ≤ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat 6) hC
    exact h.trans ((mul_le_mul_of_nonneg_left hb' (pow_nonneg (scale_pos _ hd hm).le 12)).trans_eq (mul_comm ..))
  change (∫ v : Fin m → Fin d → ℝ,(centeredBacktrackLevel g 1 v i i)^12 ∂gaussianSample d m) ≤ B
  simp_rw [he]
  have hi (u : g.support) := ((field_poly (m:=m) u.val i).pow 12).integrable.const_mul (w u)
  have hsum := ((IsPolyFn.sum Finset.univ fun (u : g.support) _ => (field_poly (m:=m) u.val i).smul (w u)).pow 12).integrable
  calc _ ≤ ∫ v,∑ u : g.support, w u*(field u.val i v)^12 ∂gaussianSample d m :=
           integral_mono hsum (integrable_finsetSum _ fun u _ => hi u) fun v =>
             subprobability_twelfth w (fun u => field u.val i v) (fun u => (hw u).1) htotal
       _ = ∑ u : g.support, w u*(∫ v : Fin m → Fin d → ℝ,(field u.val i v)^12 ∂gaussianSample d m) := by
           rw [integral_finsetSum _ fun u _ => hi u]
           simp only [integral_const_mul]
       _ ≤ ∑ u : g.support,w u*B := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hnorm u) (hw u).1
       _ ≤ B := by rw [←Finset.sum_mul]; exact mul_le_of_le_one_left (by dsimp [B]; positivity) htotal

/-- A fixed constant times the square of the retained tree cutoff is eventually
at most the sample count, uniformly for the calibrated families. -/
theorem witness_cost_square_room {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (C : ℝ) (hC : 0≤ C) :
    ∀ᶠ d : ℕ in atTop, C*((witness hε hu).size d:ℝ)^2 ≤ (m d:ℝ) := by
  let A := witnessCutoff+1
  have hA : 0≤ A := by dsimp [A]; linarith only [witnessCutoff_pos]
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ht.eventually_ge_atTop (C*(2*A)^2)]
    with d ⟨hd,hdm,_⟩ hlarge
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hsize := (witness_size_le hε hu d).trans (mul_le_mul_of_nonneg_left
    ((degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (show exponent ε≤1/4 by unfold exponent; linarith)) (by norm_num))) hA)
  change ((witness hε hu).size d:ℝ) ≤ A*(2*(d:ℝ)^(1/4:ℝ)) at hsize
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize 2) hC
  have h4 : ((d:ℝ)^(1/4:ℝ))^2=(d:ℝ)^(1/2:ℝ) := by rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have h2 : ((d:ℝ)^(1/2:ℝ))^2=(d:ℝ) := by rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hM := mul_le_mul_of_nonneg_right (show C*(2*A)^2≤(d:ℝ)^(1/2:ℝ) from hlarge) (Real.rpow_nonneg hd0.le (1/2:ℝ))
  simp only [mul_pow,h4] at hh
  rw [←sq,h2] at hM
  exact (show C*((witness hε hu).size d:ℝ)^2 ≤ (d:ℝ) by linarith only [hh,hM]).trans (by exact_mod_cast hdm)

/-- Transfer a tree-uniform twelfth moment through the actual calibrated
tree-size and sample schedules, at both endpoints. -/
theorem calibrated_filtered_twelfth_of_root {ε C : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hC : 0≤ C)
    (hroot : ∀ {d m : ℕ}, 0 < m → ∀ (t : DerivationTree) (i : Fin d), C*(t.cost:ℝ)^2 ≤ m →
      (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^ 12 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
          (C*((t.cost:ℝ)^2/m)^6)) :
    ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b (witness hε hu).size d).filter P) 1 v i i)^12 ∂gaussianSample d (m d)) ≤
        C*((((witness hε hu).size d:ℝ)^2)/(m d:ℝ))^6 := by
  filter_upwards [witness_cost_square_room hε hu hs fam C hC,calibrated_backtrack_inputs hε hu hs fam]
    with d hroom ⟨hd,hdm,hb,_,hv,_⟩ P i
  have hm := hd.trans_le hdm
  apply filtered_backtrack_twelfth_of_root hd hm (γ:=aspect d (m d)) (by unfold aspect; positivity)
    (by unfold aspect; ring) hC (b d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hb hv _ P i
  intro t ht k
  apply hroot hm t k
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) 2) hC).trans hroom

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_first_cost_mixture` -/

section

/-! # Cost-weighted twelfth moments for the filtered diagonal backtrack

Reweighting the mixture by one factor of tree cost absorbs the size of
each normalized rooted square. The calibrated second cost moment controls
the resulting mass at every cutoff.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
open private field scale scale_pos field_poly from roadmap.critical_fluctuation_first
open EllipsoidFitting.Roadmap.FirstFluctuation (subprobability_twelfth)
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- A bound on the second cost moment transfers the rooted twelfth moment to
the filtered mixture uniformly in the largest tree size. -/
theorem cost_weighted_backtrack_twelfth {d m : ℕ} (hd : 0< d) (hm : 0 < m)
    {γ C A : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hC : 0≤ C) (hA : 0< A)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (hV : leadingVariance γ (retained b L D S) ≤ 1)
    (hM : FiniteForcing.costMoment γ (retained b L D S) ≤ A)
    (hroot : ∀ t : DerivationTree, t.cost≤ S → ∀ i : Fin d,
      (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^ 12 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
          (C*((t.cost:ℝ)^2/m)^6)) (P : DerivationTree → Prop) (i : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel ((retained b L D S).filter P) 1 v i i)^12 ∂gaussianSample d m) ≤
      A^12*C/(m:ℝ)^6 := by
  let f := retained b L D S
  let g := f.filter P
  let T (u : g.support) : ℝ := u.val.cost
  have hT (u : g.support) : 0 < T u := by dsimp [T]; exact_mod_cast u.val.cost_pos
  obtain ⟨w,hw,_,he⟩ := filtered_backtrack_mixture hd hm hg hcal b L D S hb P i hV
  change ∀ v : Fin m → Fin d → ℝ, centeredBacktrackLevel g 1 v i i = ∑ u : g.support,w u*field u.val i v at he
  let p (u : g.support) := w u * T u / A
  let y (u : g.support) (v : Fin m → Fin d → ℝ) := (A / T u) * field u.val i v
  have hp (u : g.support) : 0 ≤ p u := div_nonneg (mul_nonneg (hw u).1 (hT u).le) hA.le
  have hs : g.support ⊆ f.support := fun u hu => (Finset.mem_filter.mp hu).1
  have hmass : ∑ u, p u ≤ 1 := by
    simp only [p,←Finset.sum_div,div_le_iff₀ hA,one_mul]
    calc
      _ ≤ ∑ u : g.support, (γ^u.val.cost*(f u.val)^2)*(u.val.cost:ℝ)^2 := by
        apply Finset.sum_le_sum; intro u _
        have hc : (1:ℝ) ≤ T u := by dsimp [T]; exact_mod_cast u.val.cost_pos
        exact mul_le_mul (hw u).2 ((le_mul_of_one_le_right (hT u).le hc).trans_eq (sq _).symm)
          (hT u).le (mul_nonneg (pow_nonneg hg _) (sq_nonneg _))
      _ ≤ FiniteForcing.costMoment γ f := by
        rw [Finset.sum_coe_sort g.support (fun u => (γ^u.cost*(f u)^2)*(u.cost:ℝ)^2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs fun t _ _ => by positivity
      _ ≤ A := hM
  have he' (v : Fin m → Fin d → ℝ) : centeredBacktrackLevel g 1 v i i = ∑ u,p u*y u v := by
    rw [he]
    apply Finset.sum_congr rfl; intro u _
    dsimp only [p,y]
    field_simp [(hT u).ne',hA.ne']
  have hy (u : g.support) : IsPolyFn (y u) := (field_poly u.val i).smul (A/T u)
  let B := A^12*C/(m:ℝ)^6
  have hB : 0≤ B := by dsimp [B]; positivity
  have hbound (u : g.support) : (∫ v, (y u v)^12 ∂gaussianSample d m) ≤ B := by
    have h := hroot u.val (retained_support_cost b L D S u.val (hs u.property)) i
    let N := scale u.val d m
    have hN : 0< N := scale_pos _ hd hm
    change _ ≤ N^12*(C*(T u^2/m)^6) at h
    simp only [y,field,mul_pow,div_pow,integral_const_mul,integral_div]
    change _ * ((_ / N^12)) ≤ B
    calc
      _ ≤ (A/T u)^12 * ((N^12*(C*(T u^2/m)^6))/N^12) := by
        rw [←div_pow]
        apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (pow_nonneg hN.le _))
        exact pow_nonneg (div_nonneg hA.le (hT u).le) _
      _ = B := by dsimp only [B]; field_simp [hN.ne',(hT u).ne']
  change (∫ v : Fin m → Fin d → ℝ, (centeredBacktrackLevel g 1 v i i)^12 ∂gaussianSample d m) ≤ B
  simp_rw [he']
  have hleft := ((IsPolyFn.sum Finset.univ fun (u : g.support) _ => (hy u).smul (p u)).pow 12).integrable
  have hi (u : g.support) := ((hy u).pow 12).integrable.const_mul (p u)
  calc
    _ ≤ ∫ v, ∑ u, p u*(y u v)^12 ∂gaussianSample d m :=
      integral_mono hleft (integrable_finsetSum _ fun u _ => hi u) fun v =>
        subprobability_twelfth p (fun u => y u v) hp hmass
    _ = ∑ u,p u*(∫ v, (y u v)^12 ∂gaussianSample d m) := by
      rw [integral_finsetSum _ fun u _ => hi u]
      simp only [integral_const_mul]
    _ ≤ ∑ u,p u*B := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hbound u) (hp u)
    _ ≤ B := by rw [←Finset.sum_mul]; exact mul_le_of_le_one_left hB hmass

theorem calibrated_cost_weighted_twelfth_of_root {ε C : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hC : 0≤ C)
    (hroot : ∀ {d m : ℕ}, 0 < m → ∀ (t : DerivationTree) (i : Fin d), C*(t.cost:ℝ)^2 ≤ m →
      (∫ v : Fin m → Fin d → ℝ, rootedSquare (Cactus.encode t).toShape i v ^ 12 ∂gaussianSample d m) ≤
        ((Cactus.encode t).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t) d m)^12 *
          (C*((t.cost:ℝ)^2/m)^6)) :
    ∀ᶠ d : ℕ in atTop, ∀ (P : DerivationTree → Prop) (i : Fin d),
      (∫ v : Fin (m d) → Fin d → ℝ, (centeredBacktrackLevel
        ((retainedWith ε b (witness hε hu).size d).filter P) 1 v i i)^12 ∂gaussianSample d (m d)) ≤
        (300000000:ℝ)^12*C/(m d:ℝ)^6 := by
  filter_upwards [witness_cost_square_room hε hu hs fam C hC,calibrated_backtrack_inputs hε hu hs fam]
    with d hroom ⟨hd,hdm,hb,_,hv,hM⟩ P i
  have hm := hd.trans_le hdm
  apply cost_weighted_backtrack_twelfth hd hm (γ:=aspect d (m d)) (by unfold aspect; positivity)
    (by unfold aspect; ring) hC (by norm_num) (b d) (degree ε d) (12*degree ε d+2)
    ((witness hε hu).size d) hb hv hM _ P i
  intro t ht k
  apply hroot hm t k
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) 2) hC).trans hroom

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry` -/

section

/-! # Squared Gaussian weights of nonfresh terminal label pairs

The original pair labeling embeds into two unrestricted maps on the joined
square and circle slots. Their repeated values count genuine identifications:
the prescribed glued circle has already been merged. A repeated sample row
costs at most 625 in the squared Gaussian weight. Counting both maps gives
separate inverse powers for additional row and circle identifications. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Graph.BipartiteShape Graph.FramedShape Graph.HorizontalJoin Quantitative
open private sum_le_sum_of_injective from graph.peak.weight_sum
open private sample_card_balance from graph.horizontal.full_backtrack
open private singleNorm coordinate_square_product from roadmap.critical_fluctuation_first

variable {τ σ : FramedShape} {d m : ℕ}

private abbrev rowMap (L : PairLabeling τ σ d m) :=
  joinSquareMap τ σ L.leftSquare L.rightSquare

private abbrev colMap (L : PairLabeling τ σ d m) :=
  joinCircleMap τ σ L.leftCircle L.rightCircle

/-- Number of sample-row identifications between the two factors. -/
noncomputable def rowRepeats (L : PairLabeling τ σ d m) := RepeatCount.mapHits (rowMap L)

/-- Number of circle identifications beyond the circle at the prescribed glue. -/
noncomputable def circleRepeats (L : PairLabeling τ σ d m) := RepeatCount.mapHits (colMap L)

private theorem maps_injective : Function.Injective (fun L : PairLabeling τ σ d m => (rowMap L,colMap L)) := by
  intro L R h
  have hr := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  apply PairLabeling.ext <;> apply Function.Embedding.ext <;> intro a
  · simpa only [rowMap,joinSquareMap_left] using congrFun hr ((joinLeftEmbedding τ σ).square a)
  · simpa only [rowMap,joinSquareMap_right] using congrFun hr ((joinRightEmbedding τ σ).square a)
  · simpa only [colMap,joinCircleMap_left] using congrFun hc ((joinLeftEmbedding τ σ).circle a)
  · simpa only [colMap,joinCircleMap_right _ _ _ _ L.glue,joinCircleMap_right _ _ _ _ R.glue]
      using congrFun hc ((joinRightEmbedding τ σ).circle a)

private theorem rowRepeats_eq (L : PairLabeling τ σ d m) :
    rowRepeats L = (Finset.univ.filter (fun a => L.rightSquare a ∈ Set.range L.leftSquare)).card := by
  let A := Finset.univ.image L.leftSquare
  let B := Finset.univ.image L.rightSquare
  let T := Finset.univ.filter (fun a => L.rightSquare a ∈ Set.range L.leftSquare)
  have hrow : Finset.univ.image (rowMap L) = L.sampleLabels := by
    ext r
    simp only [PairLabeling.sampleLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      rcases join_square_cover τ σ j with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact Or.inl ⟨a,(joinSquareMap_left ..).symm⟩
      · exact Or.inr ⟨a,(joinSquareMap_right ..).symm⟩
    · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
      · exact ⟨_,joinSquareMap_left _ _ _ _ a⟩
      · exact ⟨_,joinSquareMap_right _ _ _ _ a⟩
  have he : T.image L.rightSquare = A ∩ B := by
    ext r
    simp only [T,A,B,Finset.mem_image,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_range]
    constructor
    · rintro ⟨a,⟨i,hi⟩,rfl⟩
      exact ⟨⟨i,hi⟩,⟨a,rfl⟩⟩
    · rintro ⟨⟨i,hi⟩,⟨a,rfl⟩⟩
      exact ⟨a,⟨i,hi⟩,rfl⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ L.rightSquare.injective] at hc
  have hh := sample_card_balance L
  unfold rowRepeats RepeatCount.mapHits
  rw [hrow]
  change τ.toShape.squares+σ.toShape.squares-_ = T.card
  change _ + (A ∩ B).card = _ at hh
  omega

private theorem integral_pair_weight_sq_le (t u : DerivationTree)
    (L : PairLabeling (Cactus.encode t) (Cactus.encode u) d m) :
    (∫ v, L.weight v ^ 2 ∂gaussianSample d m) ≤
      (Cactus.encode t).toShape.hermiteNorm d * (Cactus.encode u).toShape.hermiteNorm d *
        (625:ℝ)^(rowRepeats L) := by
  let A := (Cactus.encode t).toShape
  let B := (Cactus.encode u).toShape
  let F := A.placedIndex (Cactus.encode_index_le_two t) L.leftSquare L.leftCircle
  let G := B.placedIndex (Cactus.encode_index_le_two u) L.rightSquare L.rightCircle
  have hn (T : BipartiteShape) (hT : ∀ a b, T.index a b ≤ 2)
      (r : Fin T.squares ↪ Fin m) (z : Fin T.circles ↪ Fin d) :
      (∏ i, ∏ j, singleNorm d (T.placedIndex hT r z i j)) = T.hermiteNorm d :=
    T.prod_placedIndex hT r z (fun _ _ k => singleNorm d k) (by intros; simp [singleNorm])
  have he := coordinate_square_product F G
  rw [hn A _ L.leftSquare L.leftCircle,hn B _ L.rightSquare L.rightCircle] at he
  have hratio := kernelRatio_le_row_product A (Cactus.encode_index_le_two t) u
    L.leftSquare L.leftCircle L.rightSquare L.rightCircle
  rw [←Finset.prod_filter] at hratio
  simp only [Finset.prod_const,←rowRepeats_eq] at hratio
  change (∫ v,(A.labelingWeight v _ _ * B.labelingWeight v _ _)^2 ∂gaussianSample d m) ≤ _
  simp_rw [mul_pow,A.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two t),
    B.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two u)]
  apply he.le.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold hermiteNorm; positivity)
  exact_mod_cast hratio

/-- Squared weights summed over identical labeled pairs in the second moment.
All identifications and the exact Hermite weights of both trees are retained.
The result applies before and after imposing the nonbacktracking restriction. -/
theorem pair_self_energy_repeated {d m : ℕ} (hd : 0< d) (hm : 0 < m) (t u : DerivationTree)
    (q k : ℕ) (P : PairLabeling (Cactus.encode t) (Cactus.encode u) d m → Prop)
    (hp : ∀ L, P L → q ≤ rowRepeats L ∧ k ≤ circleRepeats L) :
    let A := Cactus.encode t
    let B := Cactus.encode u
    let R := (join A B).toShape.squares
    let N := (join A B).toShape.circles
    625*(R:ℝ)^2 ≤ m → (N:ℝ)^2 ≤ d →
    (∑ L : PairLabeling A B d m, if P L then ∫ v, L.weight v^2 ∂gaussianSample d m else 0) ≤
      A.toShape.hermiteNorm d * B.toShape.hermiteNorm d *
        ((m:ℝ)^R * (d:ℝ)^N) * (Real.exp 1)^2 *
        (625*(R:ℝ)^2/m)^q * ((N:ℝ)^2/d)^k := by
  intro A B R N hR hN
  let M := A.toShape.hermiteNorm d * B.toShape.hermiteNorm d
  let a := fun (w : Fin R → Fin m) =>
    if q ≤ RepeatCount.mapHits w then (625:ℝ)^RepeatCount.mapHits w else 0
  let b := fun (w : Fin N → Fin d) => if k ≤ RepeatCount.mapHits w then (1:ℝ)^RepeatCount.mapHits w else 0
  let W := fun z : (Fin R → Fin m) × (Fin N → Fin d) => M*(a z.1*b z.2)
  have hM : 0 ≤ M := by dsimp [M,hermiteNorm]; positivity
  have hb0 (w) : 0 ≤ b w := by dsimp [b]; split_ifs <;> positivity
  have hW (z) : 0 ≤ W z := by dsimp [W,a,b]; split_ifs <;> positivity
  have hr0 : 0 < R := by
    change 0 < A.squares+B.squares
    simp only [A,B,Cactus.encode_squares]
    exact Nat.add_pos_left t.cost_pos _
  have hn0 : 0 < N := by change 0 < (join A B).interior+2; omega
  have ha := RepeatCount.weighted_map_hits_le (q:=q) hr0 hm (by norm_num : (0:ℝ)≤625) hR
  have hb := RepeatCount.weighted_map_hits_le (q:=k) hn0 hd (by norm_num : (0:ℝ)≤1) ((one_mul _).trans_le hN)
  calc
    _ ≤ ∑ z, W z := sum_le_sum_of_injective (fun L : PairLabeling A B d m => (rowMap L,colMap L))
      maps_injective _ W hW (by
        intro L
        by_cases h : P L
        · have h' := hp L h
          change q ≤ RepeatCount.mapHits (rowMap L) ∧ k ≤ RepeatCount.mapHits (colMap L) at h'
          simpa only [h,ite_true,W,a,b,h'.1,h'.2,one_pow,mul_one,M,rowRepeats]
            using integral_pair_weight_sq_le t u L
        · simpa only [h,ite_false] using hW (rowMap L,colMap L))
    _ = M*((∑ w,a w)*(∑ w,b w)) := by
      simp only [W,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ M*(((m:ℝ)^R*Real.exp 1*(625*(R:ℝ)^2/m)^q)*
        ((d:ℝ)^N*Real.exp 1*(1*(N:ℝ)^2/d)^k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (Finset.sum_nonneg fun w _ => hb0 w) (by positivity)) hM
    _ = _ := by dsimp only [M]; ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_geometry_asymmetric_count` -/

section

/-! # Counting repeat choices between two injectively labeled factors

For each right label whose value also appears on the left, its position
can be encoded by a left position. All remaining right labels are free.
This counts repeated values using the product of the two sizes. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
namespace ContactCode

variable {α β V : Type*} [Fintype α] [Fintype β] [Fintype V]

private abbrev Marks (β : Type*) [Fintype β] (k : ℕ) := ↥((Finset.univ : Finset β).powersetCard k)

abbrev Code (α β V : Type*) [Fintype β] (k : ℕ) :=
  (α → V) × ((S : Marks β k) × (↥S.val → α) × ({b : β // b∉S.val} → V))

noncomputable def hits (l : α → V) (r : β → V) : Finset β :=
  Finset.univ.filter fun b => r b∈Set.range l

omit [Fintype V] in
theorem mem_hits {l : α → V} {r : β → V} {b : β} : b∈hits l r ↔ r b∈Set.range l := by
  simp [hits]

noncomputable def encode {k : ℕ} (l : α → V) (r : β → V) (h : (hits l r).card=k) : Code α β V k :=
  (l,⟨⟨hits l r,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩⟩,
      fun x => ((Finset.mem_filter.mp x.property).2 : r x.val∈Set.range l).choose,fun x => r x.val⟩)

noncomputable def recoverRight {k : ℕ} (z : Code α β V k) (b : β) : V :=
  if hb : b∈z.2.1.val then z.1 (z.2.2.1 ⟨b,hb⟩) else z.2.2.2 ⟨b,hb⟩

omit [Fintype V] in
theorem recover_encode {k : ℕ} (l : α → V) (r : β → V) (h : (hits l r).card=k) (b : β) :
    recoverRight (encode l r h) b=r b := by
  unfold recoverRight encode
  dsimp only
  split_ifs with hb
  · exact ((Finset.mem_filter.mp hb).2 : r b∈Set.range l).choose_spec
  · rfl

theorem card_mul (α β V : Type*) [Fintype α] [Fintype β] [Fintype V] (k : ℕ) :
    Fintype.card (Code α β V k)*(Fintype.card V)^k ≤
      (Fintype.card V)^(Fintype.card α+Fintype.card β)*(Fintype.card α*Fintype.card β)^k := by
  have hS (s : Marks β k) : Fintype.card ↥s.val=k := by
    rw [Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp s.property).2
  have hT (s : Marks β k) : Fintype.card {b : β // b∉s.val}=Fintype.card β-k := by
    rw [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card β-·) (hS s)
  have hmarks : Fintype.card (Marks β k)=(Fintype.card β).choose k := by
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
  simp only [Code,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,hS,hT,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hmarks,Nat.cast_id]
  by_cases hk : k ≤ Fintype.card β
  · rw [pow_add,mul_pow]
    have h := Nat.choose_le_pow (Fintype.card β) k
    have he : (Fintype.card V)^(Fintype.card β-k)*(Fintype.card V)^k=(Fintype.card V)^(Fintype.card β) := by
      rw [←pow_add,Nat.sub_add_cancel hk]
    calc _ = ((Fintype.card β).choose k)*((Fintype.card V)^(Fintype.card α)*
             (Fintype.card α)^k*((Fintype.card V)^(Fintype.card β-k)*(Fintype.card V)^k)) := by ring
         _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by rw [he]; ring)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp

theorem card_mul_slots (α β V : Type*) [Fintype α] [Fintype β] [Fintype V]
    {a b n : ℕ} (ha : Fintype.card α=a) (hb : Fintype.card β=b) (hn : Fintype.card V=n) (k : ℕ) :
    Nat.card (Code α β V k)*n^k ≤ n^(a+b)*(a*b)^k := by
  rw [←ha,←hb,←hn]
  rw [Nat.card_eq_fintype_card]
  exact card_mul α β V k

end ContactCode
end EllipsoidFitting.Roadmap.FirstFluctuation

end
