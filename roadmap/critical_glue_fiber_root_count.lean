import roadmap.critical_glue_index
import roadmap.critical_remainder_word_mass
import roadmap.critical_nonback
import roadmap.critical_nonback_geometry_orbits
import roadmap.critical_nonback_cost_contact

/-!
# Critical glue fiber root count

This module collects the following parts, each in its own section:

- `critical_glue_energy_parseval`: Orbit-weighted Parseval for the two signed glue branches
- `critical_glue_two_cost_field`: Exact-cost contracted fields with two shared sample rows
- `critical_nonback_glue_visibility`: Recovering the contracted row at a shared boundary cell
- `critical_glue_cost_degree`: Physical chaos degree of either glue branch
- `critical_glue_fiber_split`: Reconstructing two row-separated trees from a single-glue Fourier array
- `critical_glue_fiber`: Orbit counts for the two Fourier branches at a single shared glue cell
- `critical_glue_fiber_root_count`: Identifications beyond the forced boundary root
-/

/-! ## `critical_glue_energy_parseval` -/

section

/-! # Orbit-weighted Parseval for the two signed glue branches

The hidden glue and the visible quadratic glue have different Fourier
multiplicities. The row-repeat tilt lets us sum over every allowed repeat
count before taking the operator norm. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private weighted_fourier_sum from roadmap.critical_remainder_word_mass

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def glueFactor (d : ℕ) (n : Fin 3) : ℝ := if n=0 then 1/(d:ℝ) else 1

/-- The exact signed branch restricted to an arbitrary deterministic mask.
Apply with a mask supported on overlapping glue pairs. -/
noncomputable def glueSector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
    (glueFactor d n*a z.1 z.2.1)*coordinateHermite (glueIndex z n) v else 0

theorem glueSector_partition (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P Q : PairRecord f d m → Prop) (n : Fin 3) (v : Fin m → Fin d → ℝ) :
    glueSector f a P n v = glueSector f a (fun z => P z ∧ Q z) n v +
      glueSector f a (fun z => P z ∧ ¬Q z) n v := by
  ext i j
  simp only [glueSector,Matrix.add_apply,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by by_cases h : Q z <;> simp [h]

theorem glueSector_terminal (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3) (v : Fin m → Fin d → ℝ) :
    glueSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ glueOverlap z) n v =
      glueFactor d n • glueBranchField ε f n v := by
  ext i j
  simp only [glueSector,glueBranchField,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : glueOverlap z <;> by_cases hp : terminalNonback z ∧ z.source=i ∧ z.target=j <;>
    simp [h,hp,glueIndex,mul_assoc]

theorem glueSector_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (i j : Fin d) :
    IsPolyFn (fun v => glueSector f a P n v i j) := by
  unfold glueSector
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · exact (coordinateHermite_isPolyFn _).smul _
  · exact IsPolyFn.const _

theorem glueSector_tail_of_energy (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) {E r : ℝ} (hr : 0< r)
    (hE : (∫ v, frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m) ≤ E) :
    gaussianSample d m {v | r < ‖glueSector f a P n v‖} ≤ ENNReal.ofReal (E/r^2) := by
  let A := glueSector f a P n
  have hI : Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((glueSector_poly f a P n i j).pow 2).integrable)
  have h := (hI.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r < ‖A v‖}) (fun v hv => by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    simpa only [one_mul] using (pow_le_pow_left₀ hr.le hv.le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg r)))

private noncomputable def rho (z : PairRecord f d m) := orbitPrice z.1.val*orbitPrice z.2.1.val
private noncomputable def tilt (z : PairRecord f d m) := rho z/(512:ℝ)^(rowRepeats z.2.2)

private theorem tilted_fiber {B : ℝ} (hB : 0≤ B) (E : Finset (PairRecord f d m))
    (hcount : ∀ k : ℕ, (∑ z∈E.filter (fun z => rowRepeats z.2.2=k),rho z) ≤ B*(256:ℝ)^k) :
    (∑ z∈E,tilt z) ≤ 2*B := by
  rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=Finset.range (m+1)) (g:=fun z => rowRepeats z.2.2)
    (fun z _ => Finset.mem_range.mpr (by have := rowRepeats_le_samples z; omega)) (fun z => tilt z)]
  have hs (k : ℕ) : (∑ z∈E.filter (fun z => rowRepeats z.2.2=k),tilt z) ≤ B*(1/2:ℝ)^k := by
    calc _ = (∑ z∈E.filter (fun z => rowRepeats z.2.2=k),rho z)/(512:ℝ)^k := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun z hz => by rw [tilt,(Finset.mem_filter.mp hz).2]
         _ ≤ _ := (div_le_div_of_nonneg_right (hcount k) (by positivity)).trans_eq (by
                rw [mul_div_assoc,←div_pow]; norm_num)
  apply (Finset.sum_le_sum (fun k _ => hs k)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hB).trans_eq (mul_comm _ _)

/-- A bound on the mass of every exact-repeat Fourier fiber, followed by
Parseval with the reciprocal tilted orbit weights. -/
theorem glueSector_tilted_parseval {B : ℝ} (hB : 0≤ B) (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (n : Fin 3)
    (hcount : ∀ k (i j : Fin d) (F : FourierIndex d m),
      (∑ z∈Finset.univ.filter (fun z : PairRecord f d m =>
        ((P z ∧ rowRepeats z.2.2=k) ∧ z.source=i ∧ z.target=j) ∧ glueIndex z n=F),rho z) ≤ B*(256:ℝ)^k) :
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m) ≤
      (2*B)*(∑ z : PairRecord f d m, if P z then
        ((glueFactor d n*a z.1 z.2.1)^2/tilt z)*fourierWeight (glueIndex z n) else 0) := by
  let A := glueSector f a P n
  let w (z : PairRecord f d m) := ((glueFactor d n*a z.1 z.2.1)^2/tilt z)*fourierWeight (glueIndex z n)
  let K (i j : Fin d) (z : PairRecord f d m) := if P z ∧ z.source=i ∧ z.target=j then w z else 0
  have hE : (∫ v,frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => ((glueSector_poly f a P n i j).pow 2).integrable)
    · exact fun i _ => integrable_finsetSum _ fun j _ => ((glueSector_poly f a P n i j).pow 2).integrable
  have hentry (i j : Fin d) : (∫ v,(A v i j)^2 ∂gaussianSample d m) ≤ (2*B)*∑ z,K i j z := by
    let E := Finset.univ.filter (fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j)
    have he (v) : A v i j = ∑ z∈E,(glueFactor d n*a z.1 z.2.1)*coordinateHermite (glueIndex z n) v := by
      dsimp only [A,glueSector,E]
      rw [Finset.sum_filter]
    simp_rw [he]
    have hc (F : FourierIndex d m) : (∑ z∈E.filter (fun z => glueIndex z n=F),tilt z) ≤ 2*B := by
      apply tilted_fiber hB
      intro k
      apply le_trans _ (hcount k i j F)
      apply le_of_eq
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    have h := weighted_fourier_sum E (fun z => glueIndex z n) (fun z => glueFactor d n*a z.1 z.2.1)
      tilt (fun z => div_pos (mul_pos (orbitPrice_pos _) (orbitPrice_pos _)) (by positivity)) hc
    apply h.trans_eq
    congr 1
    dsimp only [E]
    rw [Finset.sum_filter]
  rw [hE]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))).trans_eq
  simp_rw [←Finset.mul_sum]
  congr 1
  have hs : (∑ i,∑ j,∑ z,K i j z) = ∑ z,∑ i,∑ j,K i j z := by
    calc _ = ∑ i,∑ z,∑ j,K i j z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [hs]
  exact Finset.sum_congr rfl fun z _ => by
    by_cases hp : P z
    · simp [K,hp,ite_and,w]
    · simp [K,hp]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_two_cost_field` -/

section

/-! # Exact-cost contracted fields with two shared sample rows -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

def twoRowCost {d m : ℕ} {f : DerivationTree →₀ ℝ} (R : ℕ) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=2) ∧ z.1.val.cost+z.2.1.val.cost=R

def twoRowPowerFits {d m : ℕ} {f : DerivationTree →₀ ℝ} (ξ : ℝ) (z : PairRecord f d m) : Prop :=
  ((z.1.val.cost+z.2.1.val.cost:ℕ):ℝ)≤(d:ℝ)^ξ

/-- A uniform fixed-cost input for summing up to a power of the dimension. -/
abbrev TwoRowPowerCostTail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (η ξ : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ R : ℕ, 1≤ R → (R:ℝ)≤(d:ℝ)^ξ →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η/2) <
        ‖glueSector f (terminalAmplitude (d:=d) ε f) (twoRowCost R) 0 v‖} ≤ ENNReal.ofReal ((d:ℝ)^(-2-η/4))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_glue_visibility` -/

section

/-! # Recovering the contracted row at a shared boundary cell

The contraction removes both occurrences of the boundary column and
changes its unique shared sample row from degree eight to six. Every
other used row still has total degree four or eight. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private single_column from roadmap.critical_nonback_geometry
open private unique_unit only_glue from roadmap.critical_nonback_geometry_orbits

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- The variance branch contains no trace of the chosen glue column. -/
theorem contracted_glue_empty (z : PairRecord f d m) (r : Fin m)
    (hl : leftIndex z.2.2 r z.glue=1) (hr : rightIndex z.2.2 r z.glue=1) (s : Fin m) :
    replaceCell (pairIndex z.2.2) r z.glue 0 s z.glue=0 := by
  by_cases h : s=r
  · simp [replaceCell,h]
  have hL : (∑ s,(leftIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold leftIndex
    rw [single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle,
      ite_eq_left (Set.mem_range_self _),ite_eq_left (Or.inr rfl)]
  have hR : (∑ s,(rightIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold rightIndex
    rw [single_column z.2.1.val z.2.2.rightSquare z.2.2.rightCircle,
      ite_eq_left (show z.glue∈Set.range z.2.2.rightCircle from ⟨_,z.2.2.glue.symm⟩),
      ite_eq_left (Or.inl z.2.2.glue)]
  have hL0 := (unique_unit _ hL (show leftIndex z.2.2 r z.glue≠0 by rw [hl]; decide)).2 s h
  have hR0 := (unique_unit _ hR (show rightIndex z.2.2 r z.glue≠0 by rw [hr]; decide)).2 s h
  simp [replaceCell,pairIndex,hL0,hR0]

/-- The degree-six row of the contracted Fourier term recovers the unique
common unit cell's row even when the remaining trees share further rows. -/
theorem contracted_row_degree_six_iff {t u : DerivationTree} (L : CactusPair t u d m) (r : Fin m) (c : Fin d)
    (hl : leftIndex L r c=1) (hr : rightIndex L r c=1)
    (haway : ∀ s b,(s,b)≠(r,c) → leftIndex L s b=0 ∨ rightIndex L s b=0) (s : Fin m) :
    (∑ b,(replaceCell (pairIndex L) r c 0 s b).val)=6 ↔ s=r := by
  have he (b : Fin d) : (replaceCell (pairIndex L) r c 0 s b).val + (if (s,b)=(r,c) then 2 else 0) =
      (leftIndex L s b).val+(rightIndex L s b).val := by
    by_cases heq : (s,b)=(r,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      simp [replaceCell,hl,hr]
    · rcases haway _ _ heq with h|h
      · simp [replaceCell,heq,pairIndex,h]
      · simp [replaceCell,heq,pairIndex,h]
        split_ifs with h' <;> simp_all
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun b _ => he b)
  simp only [Finset.sum_add_distrib] at H
  rw [show (∑ b,(leftIndex L s b).val)=_ from placed_row_degree t L.leftSquare L.leftCircle s,
    show (∑ b,(rightIndex L s b).val)=_ from placed_row_degree u L.rightSquare L.rightCircle s] at H
  by_cases hs : s=r
  · subst s
    have hL : r∈Set.range L.leftSquare := by
      by_contra h
      have h0 : leftIndex L r c=0 := (Cactus.encode t).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _
      rw [hl] at h0
      contradiction
    have hR : r∈Set.range L.rightSquare := by
      by_contra h
      have h0 : rightIndex L r c=0 := (Cactus.encode u).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _
      rw [hr] at h0
      contradiction
    rw [ite_eq_left hL,ite_eq_left hR] at H
    simp at H
    omega
  · simp only [Prod.mk.injEq,hs,false_and,ite_false,Finset.sum_const_zero,add_zero] at H
    split_ifs at H <;> omega

/-- Both Fourier branches have the same unit column at the source. Its
sole incident row identifies the overlap row without a further choice. -/
theorem single_glue_source_index (z : PairRecord f d m) (hk : circleRepeats z.2.2=0)
    (r : Fin m) (hl : leftIndex z.2.2 r z.glue=1) (n : Fin 3) (s : Fin m) :
    replaceCell (pairIndex z.2.2) r z.glue n s z.source = if s=r then 1 else 0 := by
  have hne : z.source≠z.glue := fun h => by
    have he := congrArg Fin.val (z.2.2.leftCircle.injective h)
    exact (by decide : (0:ℕ)≠1) he
  have hsep : z.source∉Set.range z.2.2.rightCircle := fun he =>
    hne (only_glue z hk (Set.mem_range_self _) he)
  have hR : rightIndex z.2.2 s z.source=0 :=
    (T z.2.1.val).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hsep
  have hsymm : leftIndex z.2.2 s z.source=leftIndex z.2.2 s z.glue := by
    by_cases hs : s∈Set.range z.2.2.leftSquare
    · obtain ⟨a,rfl⟩ := hs
      apply Fin.ext
      simp only [leftIndex,PairRecord.source,PairRecord.glue,placedIndex_apply]
      exact Cactus.encode_boundarySymmetric z.1.val a.val
    · exact ((T z.1.val).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs _).trans
        ((T z.1.val).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs _).symm
  have hL : (∑ s,(leftIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold leftIndex
    rw [single_column z.1.val z.2.2.leftSquare z.2.2.leftCircle,
      ite_eq_left (Set.mem_range_self _),ite_eq_left (Or.inr rfl)]
  have hcell : (s,z.source)≠(r,z.glue) := fun he => hne (congrArg Prod.snd he)
  by_cases hs : s=r
  · subst s
    simp [replaceCell,hcell,pairIndex,hsymm,hl]
  · have hzero := (unique_unit _ hL (show leftIndex z.2.2 r z.glue≠0 by rw [hl]; decide)).2 s hs
    simp [replaceCell,hcell,pairIndex,hsymm,hzero,hR,hs]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_cost_degree` -/

section

/-! # Physical chaos degree of either glue branch

An uncontracted shared unit cell retains the two degrees at the glue.
Contracting it lowers the total Hermite degree by exactly two. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def indexDegree (F : FourierIndex d m) := ∑ r,∑ c,(F r c).val

private theorem placed_degree (t : DerivationTree) (s : Fin (Cactus.encode t).toShape.squares ↪ Fin m)
    (c : Fin (Cactus.encode t).toShape.circles ↪ Fin d) :
    indexDegree ((Cactus.encode t).toShape.placedIndex (Cactus.encode_index_le_two t) s c)=4*t.cost := by
  simp only [indexDegree,placed_row_degree]
  have h : (∑ r : Fin m, if r∈Set.range s then 4 else 0) = ∑ _j : Fin (Cactus.encode t).toShape.squares, 4 := by
    symm
    apply Fintype.sum_of_injective s s.injective
    · intro r hr
      exact ite_eq_right hr
    · intro a
      rw [ite_eq_left (Set.mem_range_self a)]
  rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  exact congrArg (4*·) (Cactus.encode_squares t)

theorem glueIndex_degree (z : PairRecord f d m) (hz : glueOverlap z) (n : Fin 3) :
    indexDegree (glueIndex z n)+2=4*(z.1.val.cost+z.2.1.val.cost)+n.val := by
  let L := z.2.2
  let r := overlapRow z hz
  let g := z.glue
  obtain ⟨hl,hr,ha⟩ := overlapRow_spec z hz
  have H (s : Fin m) (c : Fin d) :
      (glueIndex z n s c).val + (if (s,c)=(r,g) then 2 else 0) =
        (leftIndex L s c).val+(rightIndex L s c).val+(if (s,c)=(r,g) then n.val else 0) := by
    by_cases h : (s,c)=(r,g)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp only [glueIndex,dite_eq_left hz,glueBranch,replaceCell,L,r,g,ite_true,hl,hr,Fin.val_one]
      omega
    · rw [glueIndex,dite_eq_left hz,glueBranch,replaceCell,ite_eq_right h,ite_eq_right h,ite_eq_right h]
      change (pairIndex L s c).val+0 = (leftIndex L s c).val+(rightIndex L s c).val+0
      by_cases hL : leftIndex L s c=0
      · simp [pairIndex,hL]
      · have hR := (ha s c h).resolve_left hL
        change rightIndex L s c=0 at hR
        simp [pairIndex,hL,hR]
  have hsingle (x : ℕ) : ∑ s : Fin m, ∑ c : Fin d, (if (s,c)=(r,g) then x else 0) = x := by
    simp [Prod.mk.injEq,ite_and]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => H s c))
  simp only [Finset.sum_add_distrib,hsingle] at hh
  change indexDegree (glueIndex z n)+2 = indexDegree (leftIndex L)+indexDegree (rightIndex L)+n.val at hh
  rw [show indexDegree (leftIndex L)=4*z.1.val.cost from placed_degree ..,
    show indexDegree (rightIndex L)=4*z.2.1.val.cost from placed_degree ..] at hh
  omega

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_split` -/

section

/-! # Reconstructing two row-separated trees from a single-glue Fourier array

At the shared glue cell both factors have unit index. Everywhere else the
quadratic array records the occupied cells of the two trees without overlap.
Once the glue and its row are restored, recording ownership on the degree-eight
rows suffices to recover the lifted pair array. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (owner leftF rightF)
open private T from roadmap.critical_nonback_geometry
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private route forgetCopy forget_low forget_route low_ne_high from roadmap.critical_nonback_cell_lift
open EllipsoidFitting.Roadmap.FirstFluctuation (low high split_low split_high)
open private splitArray_low splitArray_high from roadmap.critical_nonback_cell_lift

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

theorem glueIndex_source (z : PairRecord f d m) (h : glueOverlap z) (n : Fin 3) (s : Fin m) :
    glueIndex z n s z.source = if s=overlapRow z h then 1 else 0 := by
  rw [glueIndex,dite_eq_left h]
  exact single_glue_source_index z h.1 _ (overlapRow_spec z h).1 n s

theorem glueIndex_restore (z : PairRecord f d m) (h : glueOverlap z) (n : Fin 3) :
    replaceCell (glueIndex z n) (overlapRow z h) z.glue 2 = glueIndex z 2 := by
  funext s c
  by_cases he : (s,c)=(overlapRow z h,z.glue) <;> simp [glueIndex,h,glueBranch,replaceCell,he]

theorem glueIndex_row_degree (z : PairRecord f d m) (hz : glueOverlap z) (s : Fin m) :
    (∑ b,(glueIndex z 2 s b).val) = (if s∈Set.range z.2.2.leftSquare then 4 else 0) +
      (if s∈Set.range z.2.2.rightSquare then 4 else 0) := by
  obtain ⟨hl,hr,ha⟩ := overlapRow_spec z hz
  have he (b) : (glueIndex z 2 s b).val = (leftIndex z.2.2 s b).val+(rightIndex z.2.2 s b).val := by
    by_cases h : (s,b)=(overlapRow z hz,z.glue)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [glueIndex,hz,glueBranch,replaceCell,hl,hr]
    · rcases ha s b h with hl'|hr'
      · simp [glueIndex,hz,glueBranch,replaceCell,h,pairIndex,hl']
      · by_cases hl' : leftIndex z.2.2 s b=0 <;> simp [glueIndex,hz,glueBranch,replaceCell,h,pairIndex,hl',hr']
  simp_rw [he,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (placed_row_degree z.1.val _ _ s) (placed_row_degree z.2.1.val _ _ s)

private theorem in_heavy (z : PairRecord f d m) (hz : glueOverlap z) (r : Fin m) :
    r∈heavyRows (glueIndex z 2) ↔ r∈Set.range z.2.2.leftSquare ∧ r∈Set.range z.2.2.rightSquare := by
  rw [heavyRows,Finset.mem_filter,glueIndex_row_degree z hz r]
  by_cases hl : r∈Set.range z.2.2.leftSquare <;> by_cases hr : r∈Set.range z.2.2.rightSquare <;>
    simp only [Finset.mem_univ,true_and,hl,hr,ite_true,ite_false] <;> decide

theorem glueIndex_heavyCells_card (z : PairRecord f d m) (hz : glueOverlap z) :
    (heavyCells (glueIndex z 2)).card ≤ 8*rowRepeats z.2.2 := by
  let U := Finset.univ.filter (fun a => z.2.2.rightSquare a ∈ Set.range z.2.2.leftSquare)
  have he : heavyRows (glueIndex z 2) = U.image z.2.2.rightSquare := by
    ext r
    rw [in_heavy z hz,Finset.mem_image]
    constructor
    · rintro ⟨hl,a,rfl⟩
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(Finset.mem_filter.mp ha).2,Set.mem_range_self _⟩
  apply (heavyCells_card_le_rows _).trans
  rw [he,Finset.card_image_of_injective _ z.2.2.rightSquare.injective,rowRepeats_eq]

noncomputable def glueSplitTag (z : PairRecord f d m) : Finset (Fin m × Fin d) :=
  (heavyCells (glueIndex z 2)).filter (fun p => rightF z p.1 p.2≠0)

theorem glueSplitTag_sub (z : PairRecord f d m) : glueSplitTag z ⊆ heavyCells (glueIndex z 2) :=
  Finset.filter_subset ..

private theorem tag_iff (z : PairRecord f d m) (hz : glueOverlap z) (r : Fin m) (c : Fin d) :
    (r,c)∈glueSplitTag z ↔ r∈owner z ∧ rightF z r c≠0 := by
  have howner : r∈owner z ↔ r∈Set.range z.2.2.leftSquare := by
    simp only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]
  simp only [glueSplitTag,heavyCells,Finset.mem_filter,Finset.mem_univ,true_and,in_heavy _ hz,howner]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  · rintro ⟨hl,hr⟩
    have hm : r∈Set.range z.2.2.rightSquare := by
      by_contra hn
      exact hr ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn c)
    refine ⟨⟨⟨hl,hm⟩,?_⟩,hr⟩
    change rightIndex z.2.2 r c≠0 at hr
    by_cases he : (r,c)=(overlapRow z hz,z.glue)
    · simp [glueIndex,hz,glueBranch,replaceCell,he]
    · have hL := ((overlapRow_spec z hz).2.2 r c he).resolve_right hr
      simpa only [glueIndex,dite_eq_left hz,glueBranch,replaceCell,ite_eq_right he,pairIndex,hL,ite_true] using hr

noncomputable def glueSplitArray (F : FourierIndex d m) (M : Finset (Fin m × Fin d))
    (r : Fin m) (g : Fin d) : FourierIndex d (m+m) :=
  fun p c => if ((p=low r ∨ p=high r) ∧ c=g) then 1 else splitArray F M p c

theorem glueSplit_index (z : PairRecord f d m) (hz : glueOverlap z) :
    (splitRecord z).rowIndex = glueSplitArray (glueIndex z 2) (glueSplitTag z) (overlapRow z hz) z.glue := by
  let r := overlapRow z hz
  obtain ⟨hl,hr,ha⟩ := overlapRow_spec z hz
  have hrow : r∈owner z := by
    by_contra hn
    have hn' : r∉Set.range z.2.2.leftSquare := by
      simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hn
    have hzero : leftIndex z.2.2 r z.glue=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn' _
    rw [show r=overlapRow z hz from rfl,hl] at hzero
    contradiction
  funext p c
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective p
  have hF (s : Fin m) (he : (s,c)≠(r,z.glue)) : glueIndex z 2 s c=pairIndex z.2.2 s c := by
    change (s,c)≠(overlapRow z hz,z.glue) at he
    simp only [glueIndex,dite_eq_left hz,glueBranch,replaceCell,ite_eq_right he]
  rcases s with s|s
  · change (splitRecord z).rowIndex (low s) c=glueSplitArray _ _ r _ (low s) c
    rw [split_low,glueSplitArray]
    simp only [EmbeddingLike.apply_eq_iff_eq,low_ne_high,or_false]
    by_cases he : (s,c)=(r,z.glue)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_left hrow,ite_eq_left ⟨rfl,rfl⟩]; exact hl
    · have hn : ¬(s=r ∧ c=z.glue) := fun h => he (Prod.ext h.1 h.2)
      rw [ite_eq_right hn,splitArray_low,hF s he]
      by_cases hs : s∈owner z
      · by_cases hb : rightF z s c=0
        · rw [ite_eq_left hs,ite_eq_right (fun h => ((tag_iff z hz s c).mp h).2 hb)]
          change leftIndex z.2.2 s c=_
          change rightIndex z.2.2 s c=0 at hb
          by_cases h : leftIndex z.2.2 s c=0 <;> simp [pairIndex,h,hb]
        · rw [ite_eq_left hs,ite_eq_left ((tag_iff z hz s c).mpr ⟨hs,hb⟩)]
          exact (ha s c he).resolve_right hb
      · have hno : s∉Set.range z.2.2.leftSquare := by
          simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hs
        have hL : leftIndex z.2.2 s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hno c
        rw [ite_eq_right hs,ite_eq_right (fun h => hs ((tag_iff z hz s c).mp h).1),pairIndex,ite_eq_left hL]
        rfl
  · change (splitRecord z).rowIndex (high s) c=glueSplitArray _ _ r _ (high s) c
    rw [split_high,glueSplitArray]
    have hrl : high s≠low r := (low_ne_high r s).symm
    simp only [hrl,EmbeddingLike.apply_eq_iff_eq,false_or]
    by_cases he : (s,c)=(r,z.glue)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_left hrow,ite_eq_left ⟨rfl,rfl⟩]; exact hr
    · have hn : ¬(s=r ∧ c=z.glue) := fun h => he (Prod.ext h.1 h.2)
      rw [ite_eq_right hn,splitArray_high,hF s he]
      by_cases hs : s∈owner z
      · by_cases hb : rightF z s c=0
        · rw [ite_eq_left hs,ite_eq_right (fun h => ((tag_iff z hz s c).mp h).2 hb),hb]
        · rw [ite_eq_left hs,ite_eq_left ((tag_iff z hz s c).mpr ⟨hs,hb⟩),pairIndex,ite_eq_left ((ha s c he).resolve_right hb)]
          rfl
      · rw [ite_eq_right hs,ite_eq_right (fun h => hs ((tag_iff z hz s c).mp h).1)]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber` -/

section

/-! # Orbit counts for the two Fourier branches at a single shared glue cell

With the external entry fixed, its source column identifies the overlap row.
Fixing the glue column restores the quadratic array. The same sparse ownership
tags used for separated cells then encode both tree factors. The quadratic
branch displays the glue on that row, while the contracted branch admits up
to one choice per physical column. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative

variable {f : DerivationTree →₀ ℝ} {d m h : ℕ}

private noncomputable abbrev price (z : PairRecord f d m) := orbitPrice z.1.val * orbitPrice z.2.1.val

private theorem common_row (n : Fin 3) (z w : PairRecord f d m) (hz : glueOverlap z) (hw : glueOverlap w)
    (hi : z.source=w.source) (hF : glueIndex z n=glueIndex w n) : overlapRow z hz=overlapRow w hw := by
  have hs := glueIndex_source z hz n (overlapRow z hz)
  simp only [ite_true] at hs
  rw [hi,hF,glueIndex_source w hw] at hs
  by_contra hn
  simp [hn] at hs

private theorem fixed_glue_orbit_sum {n : Fin 3} (hf : ∀ t∈f.support,Cactus.Proper t)
    (E : Finset (PairRecord f d m)) (i j g : Fin d) (F : FourierIndex d m)
    (hE : ∀ z∈E,glueOverlap z ∧ rowRepeats z.2.2=h ∧ z.source=i ∧ z.target=j ∧ z.glue=g ∧ glueIndex z n=F) :
    (∑ z∈E,price z) ≤ (32:ℝ)*2^(8*h+12) := by
  by_cases he : E.Nonempty
  · obtain ⟨w,hw⟩ := he
    obtain ⟨hwo,hwh,hwi,hwj,hwg,hwF⟩ := hE w hw
    let r := overlapRow w hwo
    let A := replaceCell F r g 2
    let H := heavyCells A
    have common (z) (hz : z∈E) (hzo : glueOverlap z) : overlapRow z hzo=r := by
      obtain ⟨_,_,hzi,_,_,hzF⟩ := hE z hz
      exact common_row n z w hzo hwo (hzi.trans hwi.symm) (hzF.trans hwF.symm)
    have restore (z) (hz : z∈E) : glueIndex z 2=A := by
      obtain ⟨hzo,_,_,_,hzg,hzF⟩ := hE z hz
      rw [←glueIndex_restore z hzo n,common z hz hzo,hzg,hzF]
    have hsize : H.card≤8*h := by
      simpa only [restore w hw,hwh] using glueIndex_heavyCells_card w hwo
    have hmap (z) (hz : z∈E) : glueSplitTag z∈H.powerset :=
      Finset.mem_powerset.mpr (by simpa only [restore z hz] using glueSplitTag_sub z)
    have htag (s : Finset (Fin m × Fin d)) : ∑ z∈E.filter (fun z => glueSplitTag z=s),price z ≤ (32:ℝ)*2^12 := by
      let D := E.filter (fun z => glueSplitTag z=s)
      let Q := fun z : PairRecord f d (m+m) => z.Separate ∧ circleRepeats z.2.2=0
      let F' := glueSplitArray A s r g
      let Y := Finset.univ.filter (fun z : PairRecord f d (m+m) => (Q z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F')
      have hin : D.image splitRecord ⊆ Y := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hzE,hs⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzo,_,hi,hj,hg,_⟩ := hE z hzE
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨splitRecord_separate z,hzo.1⟩,hi,hj⟩,?_⟩
        rw [glueSplit_index z hzo,restore z hzE,hs,common z hzE hzo,hg]
      calc
        _ = ∑ y∈D.image splitRecord,price y := by
          rw [Finset.sum_image (fun _ _ _ _ hh => splitRecord_injective hh)]
          rfl
        _ ≤ ∑ y∈Y,price y := Finset.sum_le_sum_of_subset_of_nonneg hin
          (fun y _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
        _ ≤ _ := by
          apply le_trans _ (row_contacts_orbit_sum_le_32 f hf Q (fun _ hh => hh) i j F')
          apply le_of_eq
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext z
          simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=H.powerset) (g:=glueSplitTag) hmap price]
    apply (Finset.sum_le_sum (fun s _ => htag s)).trans
    simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hsize)
      (show 0≤(32:ℝ)*2^12 by positivity)).trans_eq (by rw [pow_add]; ring)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    positivity

private theorem fiber_in_glues (n : Fin 3) (hf : ∀ t∈f.support,Cactus.Proper t)
    (E : Finset (PairRecord f d m)) (i j : Fin d) (F : FourierIndex d m) (G : Finset (Fin d))
    (hE : ∀ z∈E,glueOverlap z ∧ rowRepeats z.2.2=h ∧ z.source=i ∧ z.target=j ∧ glueIndex z n=F)
    (hG : ∀ z∈E,z.glue∈G) :
    (∑ z∈E,price z) ≤ G.card*32*2^(8*h+12) := by
  rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=G) (g:=PairRecord.glue) hG price]
  apply (Finset.sum_le_sum (s:=G) (fun g _ => fixed_glue_orbit_sum hf (E.filter (fun z => z.glue=g)) i j g F
    (n:=n) (h:=h) (by
      intro z hz
      obtain ⟨hzE,hzg⟩ := Finset.mem_filter.mp hz
      obtain ⟨ho,hh,hi,hj,hF⟩ := hE z hzE
      exact ⟨ho,hh,hi,hj,hzg,hF⟩))).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

/-- The contracted physical Fourier fiber pays just one dimension factor
for its invisible glue, uniformly in the costs of the two trees. -/
theorem glue_contacts_orbit_sum_le (n : Fin 3) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → glueOverlap z ∧ rowRepeats z.2.2=h) (i j : Fin d) (F : FourierIndex d m) :
    (∑ z∈Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ glueIndex z n=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (d:ℝ)*32*2^(8*h+12) := by
  apply (fiber_in_glues n hf _ i j F Finset.univ (h:=h) ?_ (fun _ _ => Finset.mem_univ _)).trans_eq
    (by simp)
  intro z hz
  obtain ⟨⟨hp',hi,hj⟩,hF⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨(hp z hp').1,(hp z hp').2,hi,hj,hF⟩

/-- In the quadratic branch the glue is visible among at most eight
occupied columns of the distinguished row. No dimension factor remains. -/
theorem glue_quadratic_orbit_sum_le (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → glueOverlap z ∧ rowRepeats z.2.2=h) (i j : Fin d) (F : FourierIndex d m) :
    (∑ z∈Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ glueIndex z 2=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (8:ℝ)*32*2^(8*h+12) := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ glueIndex z 2=F)
  have hE (z) (hz : z∈E) : glueOverlap z ∧ rowRepeats z.2.2=h ∧ z.source=i ∧ z.target=j ∧ glueIndex z 2=F := by
    obtain ⟨⟨hp',hi,hj⟩,hF⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨(hp z hp').1,(hp z hp').2,hi,hj,hF⟩
  change (∑ z∈E,price z)≤_
  by_cases hn : E.Nonempty
  · obtain ⟨w,hw⟩ := hn
    obtain ⟨hwo,_,hi,_,hwF⟩ := hE w hw
    let r := overlapRow w hwo
    let G := Finset.univ.filter (fun c => F r c≠0)
    have hs : G.card≤8 := by
      rw [Finset.card_filter]
      apply le_trans _ (show (∑ c,(F r c).val)≤8 by rw [←hwF,glueIndex_row_degree w hwo]; split_ifs <;> decide)
      apply Finset.sum_le_sum
      intro c _
      split_ifs with hc
      · exact Nat.pos_of_ne_zero (fun h => hc (Fin.ext h))
      · exact Nat.zero_le _
    have hG (z) (hz : z∈E) : z.glue∈G := by
      obtain ⟨hzo,_,hzi,_,hzF⟩ := hE z hz
      have he := common_row 2 z w hzo hwo (hzi.trans hi.symm) (hzF.trans hwF.symm)
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change F (overlapRow w hwo) z.glue ≠ 0
      rw [←hzF,←he]
      simp [glueIndex,hzo,glueBranch,replaceCell]
    exact (fiber_in_glues 2 hf E i j F G hE hG).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by norm_num)) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
    positivity

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_root_count` -/

section

/-! # Identifications beyond the forced boundary root

At an isolated shared glue cell, square zero of each tree carries the
boundary incidence. Their two sample labels therefore coincide without
choosing either internal square. Only additional shared sample rows pay
the product of the two tree costs. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private RightCols rightCols_card rowHits from roadmap.critical_nonback_geometry_orbits

def glueRoot (t : DerivationTree) : Fin (Cactus.encode t).squares :=
  ⟨0,by rw [Cactus.encode_squares]; exact t.cost_pos⟩

private theorem boundary_row (t : DerivationTree) {d m : ℕ}
    (s : Fin (T t).squares ↪ Fin m) (c : Fin (T t).circles ↪ Fin d)
    (b : Fin (T t).circles) (hb : b=(T t).left ∨ b=(T t).right) (r : Fin m)
    (h : (T t).placedIndex (Cactus.encode_index_le_two t) s c r (c b)≠0) : s (glueRoot t)=r := by
  have hs : r∈Set.range s := by
    by_contra hn
    exact h ((T t).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _)
  obtain ⟨a,rfl⟩ := hs
  apply congrArg s
  apply Fin.ext
  change 0=a.val
  by_contra hn
  have hroot := Cactus.encode_rootedBoundary t a.val
  have hi : (T t).index a b=0 := by
    rcases hb with rfl|rfl
    · exact hroot.1.trans (ite_eq_right (Ne.symm hn))
    · exact hroot.2.trans (ite_eq_right (Ne.symm hn))
  apply h
  apply Fin.ext
  simpa only [placedIndex_apply,Fin.val_zero] using hi

theorem glue_roots_coincide {f : DerivationTree →₀ ℝ} {d m : ℕ}
    (z : PairRecord f d m) (h : glueOverlap z) :
    z.2.2.leftSquare (glueRoot z.1.val)=z.2.2.rightSquare (glueRoot z.2.1.val) := by
  obtain ⟨hl,hr,_⟩ := overlapRow_spec z h
  have hL : leftIndex z.2.2 (overlapRow z h) z.glue≠0 := by rw [hl]; decide
  have hR : rightIndex z.2.2 (overlapRow z h) (z.2.2.rightCircle (T _).left)≠0 := by
    rw [←z.2.2.glue,hr]; decide
  exact (boundary_row z.1.val _ _ _ (Or.inr rfl) _ hL).trans
    (boundary_row z.2.1.val _ _ _ (Or.inl rfl) _ hR).symm

private abbrev FreeRows (u : DerivationTree) := {b : Fin (Cactus.encode u).squares // b≠glueRoot u}

private theorem free_card (u : DerivationTree) : Fintype.card (FreeRows u)=u.cost-1 := by
  rw [Fintype.card_subtype_compl]
  have hc : Fintype.card {b : Fin (Cactus.encode u).squares // b=glueRoot u}=1 := Fintype.card_unique
  rw [hc,Fintype.card_fin,Cactus.encode_squares]

private theorem free_hits {d m q : ℕ} (t u : DerivationTree) (L : CactusPair t u d m)
    (hg : L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u)) (hr : rowRepeats L=q+1) :
    (ContactCode.hits L.leftSquare (fun b : FreeRows u => L.rightSquare b.val)).card=q := by
  let H : Finset (Fin (Cactus.encode u).squares) := ContactCode.hits L.leftSquare L.rightSquare
  let H' := ContactCode.hits L.leftSquare (fun b : FreeRows u => L.rightSquare b.val)
  have hsub : H'.image Subtype.val=H.erase (glueRoot u) := by
    ext b
    rw [Finset.mem_image]
    rw [Finset.mem_erase]
    change _ ↔ b≠glueRoot u ∧ b∈ContactCode.hits L.leftSquare L.rightSquare
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,ContactCode.mem_hits.mpr ((ContactCode.mem_hits (l:=L.leftSquare) (r:=fun b : FreeRows u => L.rightSquare b.val)).mp hx)⟩
    · rintro ⟨hb,hh⟩
      exact ⟨⟨b,hb⟩,ContactCode.mem_hits.mpr ((ContactCode.mem_hits (l:=L.leftSquare) (r:=L.rightSquare)).mp hh),rfl⟩
  have hmem : glueRoot u∈H := ContactCode.mem_hits.mpr ⟨_,hg⟩
  have h := congrArg Finset.card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_erase_of_mem hmem] at h
  have hh : H.card=q+1 := (rowHits L).trans hr
  exact h.trans (by omega)

private abbrev RootCode (t u : DerivationTree) (m q : ℕ) :=
  ContactCode.Code (Fin (Cactus.encode t).squares) (FreeRows u) (Fin m) q

private abbrev CircleMaps (t u : DerivationTree) (d : ℕ) :=
  (Fin (T t).circles → Fin d) × (RightCols u → Fin d)

private theorem root_code_bound {d m q : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (hP : ∀ L,P L → L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1) :
    Fintype.card {L : CactusPair t u d m // P L} ≤ Nat.card (RootCode t u m q)*Nat.card (CircleMaps t u d) := by
  let R := RootCode t u m q
  let C := CircleMaps t u d
  let code (z : {L : CactusPair t u d m // P L}) : R × C :=
    (ContactCode.encode z.val.leftSquare (fun b : FreeRows u => z.val.rightSquare b.val)
      (free_hits t u z.val (hP _ z.property).1 (hP _ z.property).2),
      (z.val.leftCircle,fun b => z.val.rightCircle b.val))
  have hinj : Function.Injective code := by
    intro z y he
    apply Subtype.ext
    have hl := congrArg (fun p : R × C => p.1.1) he
    have hc := congrArg (fun p : R × C => p.2.1) he
    apply PairLabeling.ext <;> apply Function.Embedding.ext <;> intro x
    · exact congrFun hl x
    · by_cases hx : x=glueRoot u
      · subst x
        exact (hP _ z.property).1.symm.trans ((congrFun hl (glueRoot t)).trans (hP _ y.property).1)
      · let b : FreeRows u := ⟨x,hx⟩
        exact (ContactCode.recover_encode z.val.leftSquare (fun a : FreeRows u => z.val.rightSquare a.val)
          (free_hits t u z.val (hP _ z.property).1 (hP _ z.property).2) b).symm.trans
          ((congrArg (fun p : R × C => ContactCode.recoverRight p.1 b) he).trans
            (ContactCode.recover_encode y.val.leftSquare (fun a : FreeRows u => y.val.rightSquare a.val)
              (free_hits t u y.val (hP _ y.property).1 (hP _ y.property).2) b))
    · exact congrFun hc x
    · by_cases hx : x=(T u).left
      · subst x
        exact z.val.glue.symm.trans ((congrFun hc (T t).right).trans y.val.glue)
      · exact congrFun (congrArg (fun p : R × C => p.2.2) he) ⟨x,hx⟩
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod] at hh
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact hh

/-- The prescribed first shared row costs exactly one free sample label.
The factor from choosing positions occurs only for the other shared rows. -/
theorem glue_root_label_count {d m q : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (hP : ∀ L,P L → L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1) :
    Fintype.card {L : CactusPair t u d m // P L}*m^(q+1) ≤
      (m^(t.cost+u.cost)*d^(2*t.cost+2*u.cost+1))*(t.cost*u.cost)^q := by
  let R := Nat.card (RootCode t u m q)
  let C := Nat.card (CircleMaps t u d)
  have hr : R*m^q ≤ m^(t.cost+(u.cost-1))*(t.cost*(u.cost-1))^q :=
    ContactCode.card_mul_slots (Fin (Cactus.encode t).squares) (FreeRows u) (Fin m)
      ((Fintype.card_fin _).trans (Cactus.encode_squares t)) (free_card u) (Fintype.card_fin m) q
  have hc : C=d^(2*t.cost+2*u.cost+1) := by
    dsimp only [C,CircleMaps]
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      rightCols_card,Cactus.encode_circles,←pow_add]
    congr 1
    omega
  have hn := root_code_bound t u P hP
  change _ ≤ R*C at hn
  apply (Nat.mul_le_mul_right (m^(q+1)) hn).trans
  rw [pow_succ m q]
  calc R*C*(m^q*m) = (R*m^q)*m*C := by ring
       _ ≤ (m^(t.cost+(u.cost-1))*(t.cost*(u.cost-1))^q)*m*C :=
          Nat.mul_le_mul_right C (Nat.mul_le_mul_right m hr)
       _ = m^(t.cost+u.cost)*C*(t.cost*(u.cost-1))^q := by
          rw [show t.cost+u.cost=t.cost+(u.cost-1)+1 by have := u.cost_pos; omega,pow_succ]; ring
       _ ≤ _ := by rw [hc]; gcongr; omega

end EllipsoidFitting.Roadmap.FirstFluctuation

end
