import roadmap.critical_single_column
import roadmap.critical_remainder_random_rows
import roadmap.critical_occupied_leading_energy
import roadmap.critical_single_column_diagonal_sum
import roadmap.critical_window_tasks
import roadmap.critical_glue_full_operator

/-!
# Critical window first contacts

This module collects the following parts, each in its own section:

- `critical_single_column_offdiag_root_modes`: The two exposed cubic row modes share a visible column
- `critical_single_column_offdiag_variance`: Variance of the dense interior-contact kernel through the full tree cutoff
- `critical_single_column_offdiag_pinned`: Pinning the common glue column in the interior sector
- `critical_single_column_pins`: Fixing both outer columns in a separated tree pair
- `critical_single_column_diagonal_transfer`: Full-band operator energy at coincident boundary columns
- `critical_single_column_diagonal_full`: Removing the full diagonal of the one-extra-column contact field
- `critical_window_polynomial_contacts`: Endpoint reduction through the polynomial first-contact survivor
- `critical_window_first_contacts`: Two first-location contact fields sufficient for the critical window
-/

/-! ## `critical_single_column_offdiag_root_modes` -/

section

/-! # The two exposed cubic row modes share a visible column

In an interior contact the two boundary roots have separate sample rows.
Removing the outer unit from each leaves a cubic Hermite mode. The common
glue column survives with one unit on both roots and has no other incidence. -/

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private T from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private boundary_unit from roadmap.critical_single_column
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem erase_row_budget (F : FourierIndex d m) (r : Fin m) (i j : Fin d) (hij : i≠j) :
    (∑c,(eraseOuter F i j r c).val)+(F r i).val+(F r j).val = ∑c,(F r c).val := by
  have h (c : Fin d) : (F r c).val=(eraseOuter F i j r c).val+
      (if c=i then (F r i).val else 0)+(if c=j then (F r j).val else 0) := by
    by_cases hi : c=i
    · subst c; simp [eraseOuter,hij]
    · by_cases hj : c=j
      · subst c; simp [eraseOuter,Ne.symm hij]
      · simp [eraseOuter,hi,hj]
  calc
    _ = ∑c,((eraseOuter F i j r c).val+(if c=i then (F r i).val else 0)+
        (if c=j then (F r j).val else 0)) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun c _ => (h c).symm)

theorem stripped_pair_root_modes (z : PairRecord f d m) (hr : z.Separate) (he : exclusiveEnds z) :
    let F := eraseOuter (pairIndex z.2.2) z.source z.target
    let a := z.2.2.leftSquare (glueRoot z.1.val)
    let b := z.2.2.rightSquare (glueRoot z.2.1.val)
    (∑c,(F a c).val)=3 ∧ (∑c,(F b c).val)=3 ∧
      ∀s,F s z.glue=if s=a ∨ s=b then 1 else 0 := by
  intro F a b
  let U := pairIndex z.2.2
  have ha : a∉Set.range z.2.2.rightSquare := fun ⟨s,h⟩ => hr _ s h.symm
  have hb : b∉Set.range z.2.2.leftSquare := fun ⟨s,h⟩ => hr s _ h
  have hA c : U a c=leftIndex z.2.2 a c := by
    have hz : rightIndex z.2.2 a c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ ha _
    simp only [U,pairIndex,hz]; split_ifs with h <;> simp [*]
  have hB c : U b c=rightIndex z.2.2 b c := by
    have hz : leftIndex z.2.2 b c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hb _
    simp only [U,pairIndex,hz,ite_true]
  have hd r := pairIndex_row_degree z.2.2 (cellsDisjoint_of_rows _ hr) r
  have h₁ : (∑c,(U a c).val)=4 := by
    have hmem : a∈Set.range z.2.2.leftSquare := ⟨_,rfl⟩
    simpa only [hmem,ha,ite_true,ite_false,add_zero] using hd a
  have h₂ : (∑c,(U b c).val)=4 := by
    have hmem : b∈Set.range z.2.2.rightSquare := ⟨_,rfl⟩
    simpa only [hmem,hb,ite_true,ite_false,zero_add] using hd b
  have hAi : U a z.source=1 := (hA _).trans ((boundary_unit _ _ _ _ (Or.inl rfl) _).trans (ite_eq_left rfl))
  have hBj : U b z.target=1 := (hB _).trans ((boundary_unit _ _ _ _ (Or.inr rfl) _).trans (ite_eq_left rfl))
  have hAj : U a z.target=0 := (hA _).trans ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ he.2)
  have hBi : U b z.source=0 := (hB _).trans ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ he.1)
  have hdeg s := erase_row_budget U s _ _ (exclusiveEnds_ne he)
  refine ⟨?_,?_,?_⟩
  · have h := hdeg a
    change (∑c,(F a c).val)+(U a z.source).val+(U a z.target).val=_ at h
    rw [h₁,hAi,hAj] at h
    omega
  · have h := hdeg b
    change (∑c,(F b c).val)+(U b z.source).val+(U b z.target).val=_ at h
    rw [h₂,hBi,hBj] at h
    omega
  · intro s
    have hg1 : z.glue≠z.source := fun h => (by decide : (1:ℕ)≠0) (congrArg Fin.val (z.2.2.leftCircle.injective h))
    have hg2 : z.glue≠z.target := fun h => (by decide : (0:ℕ)≠1)
      (congrArg Fin.val (z.2.2.rightCircle.injective (z.2.2.glue.symm.trans h)))
    have hL : leftIndex z.2.2 s z.glue=if s=a then 1 else 0 :=
      boundary_unit _ _ _ _ (Or.inr rfl) _
    have hR : rightIndex z.2.2 s z.glue=if s=b then 1 else 0 := by
      rw [show z.glue=z.2.2.rightCircle (T z.2.1.val).left from z.2.2.glue]
      exact boundary_unit _ _ _ _ (Or.inl rfl) _
    simp only [F,eraseOuter,not_or.mpr ⟨hg1,hg2⟩,ite_false,pairIndex,hL,hR]
    by_cases hsa : s=a <;> by_cases hsb : s=b <;> simp [hsa,hsb]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_offdiag_variance` -/

section

/-! # Variance of the dense interior-contact kernel through the full tree cutoff

The unsigned disjoint-cell field dominates each entry in second moment.
Column permutations equidistribute its off-diagonal entry energies. The
two-column isometry then gives a bounded squared Frobenius norm for the
dense matrix of exterior coefficients, even for a fixed panel. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private integral_weighted_coordinateHermite_mul from graph.exact_covariance
open private pairSector_poly from roadmap.critical_nonback_geometry
open private columnAction perm_inside_pair from roadmap.critical_glue_block_projection
open private permute integral_permute from roadmap.critical_remainder_random_rows
open private cell_cost_energy_of_price from roadmap.critical_nonback_cost_contact
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ}

theorem fourier_family_integral {α : Type*} [Fintype α] (F : α → FourierIndex d m) (A : α → ℝ) :
    (∫v,(∑z,A z*coordinateHermite (F z) v)^2 ∂gaussianSample d m)=
      ∑z,∑w,if F z=F w then A z*A w*fourierWeight (F z) else 0 := by
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_weighted_coordinateHermite_mul]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : F w=F z
      · simp [h,mul_comm]
      · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    · exact fun w _ => (((coordinateHermite_isPolyFn _).smul _).mul ((coordinateHermite_isPolyFn _).smul _)).integrable
  · exact fun z _ => integrable_finsetSum _ (fun w _ =>
      (((coordinateHermite_isPolyFn _).smul _).mul ((coordinateHermite_isPolyFn _).smul _)).integrable)

/-- Deterministic subfamilies of disjoint-cell terms are dominated in variance
by the full field with nonnegative amplitudes. -/
theorem pairSector_cell_entry_majorant (f : DerivationTree →₀ ℝ) (a b : f.support → f.support → ℝ)
    (ha : ∀t u,|a t u|≤ b t u) (P Q : PairRecord f d m → Prop) (hp : ∀z,P z → Q z)
    (hq : ∀z,Q z → cellsDisjoint z.2.2) (i j : Fin d) :
    (∫v,(pairSector f a P v i j)^2 ∂gaussianSample d m) ≤ (∫v,(pairSector f b Q v i j)^2 ∂gaussianSample d m) := by
  let F := fun z : PairRecord f d m => pairIndex z.2.2
  let A := fun (g : f.support → f.support → ℝ) (T : PairRecord f d m → Prop) (z : PairRecord f d m) =>
    if T z ∧ z.source=i ∧ z.target=j then g z.1 z.2.1 else 0
  have he (g) (T) (ht : ∀z,T z → cellsDisjoint z.2.2) (v) :
      pairSector f g T v i j=∑z,A g T z*coordinateHermite (F z) v := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [A,F]
    split_ifs with h
    · rw [weight_eq_pairHermite _ (ht z h.1)]
    · rw [zero_mul]
  have hab (z) : |A a P z| ≤ A b Q z := by
    by_cases h : P z ∧ z.source=i ∧ z.target=j
    · have h' : Q z ∧ z.source=i ∧ z.target=j := ⟨hp _ h.1,h.2⟩
      simpa only [A,ite_eq_left h,ite_eq_left h'] using ha z.1 z.2.1
    · dsimp only [A]
      rw [ite_eq_right h,abs_zero]
      split_ifs
      · exact (abs_nonneg _).trans (ha _ _)
      · rfl
  simp_rw [he a P (fun z h => hq z (hp z h)),he b Q hq,fourier_family_integral]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ (fourierWeight_nonneg _)
    exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul (hab z) (hab w) (abs_nonneg _) ((abs_nonneg _).trans (hab z))))
  · rfl

private theorem exchange_entry (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hinv : columnInvariant P) (i j : Fin d) (e : Equiv.Perm (Fin d)) (v) :
    pairSector f a P v (e i) (e j)=pairSector f a P (permute e v) i j := by
  unfold pairSector
  rw [←Equiv.sum_comp (columnAction e)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [columnAction,Equiv.coe_fn_mk,hinv e z,
    show (permuteColumns e z).source=e z.source from rfl,show (permuteColumns e z).target=e z.target from rfl,e.injective.eq_iff]
  rfl

private theorem entry_times_offdiag_le (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hinv : columnInvariant P) (i j : Fin d) (hij : i≠j) :
    ((d:ℝ)*((d-1:ℕ):ℝ))*(∫v,(pairSector f a P v i j)^2 ∂gaussianSample d m) ≤
      ∫v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m := by
  let X := fun k l : Fin d => ∫v,(pairSector f a P v k l)^2 ∂gaussianSample d m
  have he (k l : Fin d) (hkl : k≠l) : X k l=X i j := by
    obtain ⟨e,_,hi,hj⟩ := perm_inside_pair (I:=Finset.univ) (Finset.mem_univ i) (Finset.mem_univ j)
      (Finset.mem_univ k) (Finset.mem_univ l) hij hkl
    dsimp only [X]
    rw [←hi,←hj]
    simp_rw [exchange_entry f a P hinv i j e]
    exact integral_permute e (fun v => (pairSector f a P v i j)^2)
  have hc (k : Fin d) : (∑ l,if l=k then (0:ℝ) else X i j)=((d-1:ℕ):ℝ)*X i j := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero,zero_add,Finset.sum_const,nsmul_eq_mul,
      Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin d))) fun k _ => Finset.sum_le_sum
    (s:=Finset.univ) (fun l _ => (show (if l=k then (0:ℝ) else X i j)≤ X k l by
      split_ifs with hh
      · exact integral_nonneg (fun v => sq_nonneg _)
      · exact (he k l (Ne.symm hh)).ge))
  simp_rw [hc] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at h
  apply h.trans_eq
  simp only [X,frobInner_eq_sum,←sq]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ (fun l _ => ((pairSector_poly f a P k l).pow 2).integrable)).symm
  · exact fun k _ => integrable_finsetSum _ (fun l _ => ((pairSector_poly f a P k l).pow 2).integrable)

theorem calibrated_single_interior_kernel_variance {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop), (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → singleInteriorMask z) → ∀ i j : Fin d,i≠j →
      (∫v,frobInner (outerPairKernel f a P v i j) (outerPairKernel f a P v i j) ∂gaussianSample d (m d))≤ C := by
  refine ⟨2*((32:ℝ)*2^16)*(9*300000000^2),by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,eventually_ge_atTop (2:ℕ)] with d ⟨hd,hm,hb,_,_,hM⟩ hd2 f a P ha hp i j hij
  let γ := aspect d (m d)
  let A := fun t u : f.support => |f t.val*f u.val|
  have hab (t u) : |a t u|≤ A t u :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [A,sq_abs] using ha t u)
  let Q := singleInteriorMask (d:=d) (m:=m d) (f:=f)
  let V := ∫v,frobInner (outerPairKernel f a P v i j) (outerPairKernel f a P v i j) ∂gaussianSample d (m d)
  let Y := ∫v,(pairSector f A Q v i j)^2 ∂gaussianSample d (m d)
  have hmaj := pairSector_cell_entry_majorant f a A hab P Q hp (fun _ h => h.1.2.1) i j
  rw [pairSector_exclusive_energy_eq f a P (fun z h => ⟨(hp z h).1.2.1,(hp z h).2⟩) i j hij] at hmaj
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have h0 : 0≤γ := by dsimp [γ,aspect]; positivity
  have hprice (t u : f.support) : (625*(t.val.cost:ℝ)*u.val.cost/(m d:ℝ))^0*(9*(t.val.cost:ℝ)*u.val.cost/(d:ℝ))^1 ≤
      (9/(d:ℝ))*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2 := by
    have ht : (1:ℝ)≤ t.val.cost := by exact_mod_cast t.val.cost_pos
    have hu' : (1:ℝ)≤ u.val.cost := by exact_mod_cast u.val.cost_pos
    have hh := mul_le_mul (show (t.val.cost:ℝ)≤(t.val.cost:ℝ)^2 by nlinarith) (show (u.val.cost:ℝ)≤(u.val.cost:ℝ)^2 by nlinarith)
      (Nat.cast_nonneg _) (sq_nonneg _)
    simp only [pow_zero,one_mul,pow_one]
    field_simp
    exact (show (1:ℝ)≤(t.val.cost:ℝ)*(u.val.cost:ℝ) by simpa using mul_le_mul ht hu' (by norm_num : (0:ℝ)≤1) (Nat.cast_nonneg _))
  have HE := cell_cost_energy_of_price hd (hd.trans_le hm) h0 (by dsimp [γ,aspect]; ring) f
    (retained_support_proper _ _ _ _ hb) A (fun t u => (sq_abs _).le) Q (fun _ h => ⟨h.1.2.1,h.1.2.2⟩) hprice
  have H := (entry_times_offdiag_le f A Q singleInteriorMask_invariant i j hij).trans HE
  have hM0 : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg (fun _ _ => by positivity)
  have hM2 := pow_le_pow_left₀ hM0 hM 2
  have hm' : (d:ℝ)*((d-1:ℕ):ℝ)*Y ≤ (32*2^16:ℝ)*(9*300000000^2) := by
    apply H.trans
    norm_num only [Nat.reduceMul,Nat.reduceAdd]
    rw [show (d:ℝ)*(9/d)=9 by field_simp]
    norm_num at hM2
    linarith only [hM2]
  change ((d:ℝ)⁻¹)^2*V≤ Y at hmaj
  have h := mul_le_mul_of_nonneg_left hmaj (sq_nonneg (d:ℝ))
  rw [show (d:ℝ)^2*(((d:ℝ)⁻¹)^2*V)=V by field_simp] at h
  have hY : 0≤ Y := integral_nonneg (fun _ => sq_nonneg _)
  have hD : (d:ℝ)^2≤2*((d:ℝ)*((d-1:ℕ):ℝ)) := by
    rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]
    have h2 : (2:ℝ)≤ d := by exact_mod_cast hd2
    nlinarith only [mul_le_mul_of_nonneg_left h2 hd0.le]
  exact h.trans ((mul_le_mul_of_nonneg_right hD hY).trans (by linarith only [hm']))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_offdiag_pinned` -/

section

/-! # Pinning the common glue column in the interior sector

Each nonnegative Hermite covariance contributes to the sum of pinned energies
only when its two records have the same glue. Permutations fixing the ordered
outer pair distribute this energy across its remaining columns. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion
open EllipsoidFitting.Roadmap.FirstFluctuation (fourier_family_integral)
open private columnAction from roadmap.critical_glue_block_projection
open private permute integral_permute from roadmap.critical_remainder_random_rows
variable {d m : ℕ}

private theorem partition_variance {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F : α → FourierIndex d m)
    (A : α → ℝ) (hA : ∀z,0≤ A z) (G : α → β) :
    (∑g,∫v,(∑z,(if G z=g then A z else 0)*coordinateHermite (F z) v)^2 ∂gaussianSample d m) ≤
      ∫v,(∑z,A z*coordinateHermite (F z) v)^2 ∂gaussianSample d m := by
  simp_rw [fourier_family_integral]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hf : F z=F w
  · simp only [ite_eq_left hf,ite_mul,zero_mul]
    by_cases hg : G w=G z
    · simp [hg]
    · simp [hg,mul_nonneg (mul_nonneg (hA _) (hA _)) (fourierWeight_nonneg _)]
  · simp [hf]

private theorem glue_entry_partition (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (ha : ∀t u,0≤ a t u) (P : PairRecord f d m → Prop) (hp : ∀z,P z → cellsDisjoint z.2.2) (i j : Fin d) :
    (∑g,∫v,(pairSector f a (fun z => P z ∧ z.glue=g) v i j)^2 ∂gaussianSample d m) ≤
      ∫v,(pairSector f a P v i j)^2 ∂gaussianSample d m := by
  let F := fun z : PairRecord f d m => pairIndex z.2.2
  let A := fun z : PairRecord f d m => if P z ∧ z.source=i ∧ z.target=j then a z.1 z.2.1 else 0
  have hA z : 0≤ A z := by dsimp only [A]; split_ifs <;> simp [ha]
  have hfull v : pairSector f a P v i j=∑z,A z*coordinateHermite (F z) v := by
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [A,F]
    split_ifs with h
    · rw [weight_eq_pairHermite _ (hp z h.1)]
    · rw [zero_mul]
  have hpin g v : pairSector f a (fun z => P z ∧ z.glue=g) v i j=
      ∑z,(if z.glue=g then A z else 0)*coordinateHermite (F z) v := by
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [A,F]
    by_cases hh : P z ∧ z.source=i ∧ z.target=j
    · rw [ite_eq_left hh,weight_eq_pairHermite _ (hp z hh.1)]
      simp [hh.1,hh.2.1,hh.2.2,ite_mul]
    · rw [ite_eq_right hh,ite_eq_right (fun h => hh ⟨h.1.1,h.2⟩)]
      simp
  simp_rw [hpin,hfull]
  exact partition_variance F A hA PairRecord.glue

private theorem glue_offdiag_entry_times (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hiP : columnInvariant P) (i j g : Fin d)
    (hij : i≠j) (hgi : g≠i) (hgj : g≠j) :
    ((d-2:ℕ):ℝ)*(∫v,(pairSector f a (fun z => P z ∧ z.glue=g) v i j)^2 ∂gaussianSample d m) ≤
      ∑k,∫v,(pairSector f a (fun z => P z ∧ z.glue=k) v i j)^2 ∂gaussianSample d m := by
  let X := fun k => ∫v,(pairSector f a (fun z => P z ∧ z.glue=k) v i j)^2 ∂gaussianSample d m
  have he (k) (hki : k≠i) (hkj : k≠j) : X k=X g := by
    let e := Equiv.swap g k
    have hi : e i=i := Equiv.swap_apply_of_ne_of_ne (Ne.symm hgi) (Ne.symm hki)
    have hj : e j=j := Equiv.swap_apply_of_ne_of_ne (Ne.symm hgj) (Ne.symm hkj)
    have hg : e g=k := Equiv.swap_apply_left ..
    have hsim v : pairSector f a (fun z => P z ∧ z.glue=k) v i j =
        pairSector f a (fun z => P z ∧ z.glue=g) (permute e v) i j := by
      unfold pairSector
      rw [←Equiv.sum_comp (columnAction e)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [columnAction,Equiv.coe_fn_mk,hiP e z,show (permuteColumns e z).glue=e z.glue from rfl,
        show (permuteColumns e z).source=e z.source from rfl,show (permuteColumns e z).target=e z.target from rfl]
      have hge : e z.glue=k ↔ z.glue=g := hg ▸ e.injective.eq_iff
      have hie : e z.source=i ↔ z.source=i := by simpa only [hi] using e.injective.eq_iff (a:=z.source) (b:=i)
      have hje : e z.target=j ↔ z.target=j := by simpa only [hj] using e.injective.eq_iff (a:=z.target) (b:=j)
      simp only [hge,hie,hje]
      split_ifs <;> rfl
    dsimp only [X]; simp_rw [hsim]; exact integral_permute e (fun v => (pairSector f a (fun z => P z ∧ z.glue=g) v i j)^2)
  let S := (Finset.univ.erase i).erase j
  have hS : S.card=d-2 := by
    simp [S,Finset.card_erase_of_mem,Finset.mem_erase,Ne.symm hij,Nat.sub_sub]
  calc
    _ = ∑k∈S,X g  := by simp [hS,X]
    _ = ∑k∈S,X k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (he k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => integral_nonneg (fun _ => sq_nonneg _))

theorem calibrated_single_interior_pinned_kernel_variance {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop), (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      ∀ i j g : Fin d,i≠j → g≠i → g≠j → (∀z,P z → singleInteriorMask z ∧ z.glue=g) →
      ((d-2:ℕ):ℝ)*(∫v,frobInner (outerPairKernel f a P v i j) (outerPairKernel f a P v i j) ∂gaussianSample d (m d))≤ C := by
  obtain ⟨C,hC,ht⟩ := calibrated_single_interior_kernel_variance hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop (1:ℕ)] with d hvar hd f a P ha i j g hij hgi hgj hp
  let A := fun t u : f.support => |f t.val*f u.val|
  let Q := singleInteriorMask (d:=d) (m:=m d) (f:=f)
  have hab t u : |a t u|≤ A t u :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [A,sq_abs] using ha t u)
  have hmaj := pairSector_cell_entry_majorant f a A hab P (fun z => Q z ∧ z.glue=g) hp
    (fun _ h => h.1.1.2.1) i j
  have hpE : ∀ z, P z → cellsDisjoint z.2.2 ∧ exclusiveEnds z := fun z h => ⟨(hp z h).1.1.2.1,(hp z h).1.2⟩
  have hqE : ∀ z, Q z → cellsDisjoint z.2.2 ∧ exclusiveEnds z := fun _ h => ⟨h.1.2.1,h.2⟩
  have h := (mul_le_mul_of_nonneg_left hmaj (Nat.cast_nonneg (d-2))).trans
    ((glue_offdiag_entry_times f A Q singleInteriorMask_invariant i j g hij hgi hgj).trans
      (glue_entry_partition f A (fun _ _ => abs_nonneg _) Q (fun z h => (hqE z h).1) i j))
  rw [pairSector_exclusive_energy_eq f a P hpE i j hij,pairSector_exclusive_energy_eq f A Q hqE i j hij,mul_left_comm] at h
  have hv := hvar A Q (fun _ _ => (sq_abs _).le) (fun _ h => h) i j hij
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  exact ((mul_le_mul_iff_right₀ (sq_pos_of_pos (inv_pos.mpr hd'))).mp h).trans hv

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_pins` -/

section

/-! # Fixing both outer columns in a separated tree pair

The remaining maps can be recorded by their unrestricted row labels, all
left columns except the source, and the right interior columns. This count
works also when the source and target coincide. -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape FramedShape HorizontalJoin Quantitative
  ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private integral_pair_weight_sq_le from roadmap.critical_nonback_geometry_asymmetric_count
open private weighted_entry_energy from roadmap.critical_remainder_word_mass

variable {d m : ℕ}

theorem outer_pinned_label_count (t u : DerivationTree) (i j : Fin d)
    (P : CactusPair t u d m → Prop)
    (hp : ∀L,P L → L.leftCircle (Cactus.encode t).toShape.left=i ∧ L.rightCircle (Cactus.encode u).toShape.right=j) :
    Fintype.card {L : CactusPair t u d m // P L} ≤ m^(t.cost+u.cost)*d^(2*(t.cost+u.cost)-1) := by
  let A := (Cactus.encode t).toShape
  let B := (Cactus.encode u).toShape
  let X := (Finset.univ : Finset (Fin A.circles)).erase A.left
  let Y := ((Finset.univ : Finset (Fin B.circles)).erase B.left).erase B.right
  have hne : B.right ≠ B.left := fun h => (by decide : (1:ℕ)≠0) (congrArg Fin.val h)
  let F (x : {L : CactusPair t u d m // P L}) :
      (Fin A.squares → Fin m) × (Fin B.squares → Fin m) × (↥X → Fin d) × (↥Y → Fin d) :=
    (x.val.leftSquare,x.val.rightSquare,fun a => x.val.leftCircle a.val,fun b => x.val.rightCircle b.val)
  have hinj : Function.Injective F := by
    intro x y h
    have hL : x.val.leftCircle = y.val.leftCircle := by
      apply Function.Embedding.ext
      intro a
      by_cases ha : a=A.left
      · subst a
        exact (hp _ x.property).1.trans (hp _ y.property).1.symm
      · exact congrArg (fun p : (Fin A.squares → Fin m) × (Fin B.squares → Fin m) × (↥X → Fin d) × (↥Y → Fin d) =>
          p.2.2.1 ⟨a,Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩⟩) h
    apply Subtype.ext
    apply PairLabeling.ext
    · exact Function.Embedding.ext (congrFun (congrArg Prod.fst h))
    · exact Function.Embedding.ext (congrFun (congrArg (fun p => p.2.1) h))
    · exact hL
    · apply Function.Embedding.ext
      intro b
      by_cases h₀ : b=B.left
      · subst b
        exact x.val.glue.symm.trans ((congrArg (fun g => g A.right) hL).trans y.val.glue)
      by_cases h₁ : b=B.right
      · subst b
        exact (hp _ x.property).2.trans (hp _ y.property).2.symm
      · exact congrArg (fun p : (Fin A.squares → Fin m) × (Fin B.squares → Fin m) × (↥X → Fin d) × (↥Y → Fin d) =>
          p.2.2.2 ⟨b,Finset.mem_erase.mpr ⟨h₁,Finset.mem_erase.mpr ⟨h₀,Finset.mem_univ _⟩⟩⟩) h
  have hY : B.right∈(Finset.univ : Finset (Fin B.circles)).erase B.left := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have h := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,X,Y,
    Finset.card_erase_of_mem hY,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    A,B,FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles] at h
  apply h.trans_eq
  have hu := u.cost_pos
  rw [pow_add]
  rw [show 2*(t.cost+u.cost)-1=(2*t.cost+1-1)+(2*u.cost+1-1-1) by omega,pow_add]
  ring

private theorem outer_pinned_self_energy (hd : 0< d) (t u : DerivationTree) (i j : Fin d)
    (P : CactusPair t u d m → Prop) (hp : ∀L,P L → rowRepeats L=0 ∧
      L.leftCircle (Cactus.encode t).toShape.left=i ∧ L.rightCircle (Cactus.encode u).toShape.right=j) :
    let Z := fun w : DerivationTree => (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
    (∑ L,if P L then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤ (Z t*Z u)/d := by
  intro Z
  let W := (Cactus.encode t).toShape.hermiteNorm d*(Cactus.encode u).toShape.hermiteNorm d
  have hW : 0≤ W := by dsimp [W,hermiteNorm]; positivity
  have hc : ((Finset.univ.filter P).card:ℝ)≤(m:ℝ)^(t.cost+u.cost)*(d:ℝ)^(2*(t.cost+u.cost)-1) := by
    rw [←Fintype.card_subtype]
    exact_mod_cast outer_pinned_label_count t u i j P (fun L h => (hp L h).2)
  rw [←Finset.sum_filter]
  calc _ ≤ ∑ _L∈Finset.univ.filter P,W := by
            apply Finset.sum_le_sum
            intro L h
            simpa only [(hp L (Finset.mem_filter.mp h).2).1,pow_zero,mul_one] using integral_pair_weight_sq_le t u L
       _ = ((Finset.univ.filter P).card:ℝ)*W := by simp
       _ ≤ _ := (mul_le_mul_of_nonneg_right hc hW).trans_eq (by
         apply (eq_div_iff (show (d:ℝ)≠0 by exact_mod_cast hd.ne')).mpr
         dsimp only [Z,W,backtrackPowerFactor]
         simp only [Cactus.encode_circles,Nat.add_sub_cancel,FramedShape.toShape_squares,Cactus.encode_squares]
         have he : (d:ℝ)^(2*(t.cost+u.cost)-1)*(d:ℝ)=(d:ℝ)^(2*t.cost)*(d:ℝ)^(2*u.cost) := by
           rw [←pow_succ,←pow_add,show 2*(t.cost+u.cost)-1+1=2*t.cost+2*u.cost by have := t.cost_pos;omega]
         rw [pow_add]
         linear_combination (m:ℝ)^t.cost*(m:ℝ)^u.cost*(Cactus.encode t).toShape.hermiteNorm d*
           (Cactus.encode u).toShape.hermiteNorm d*he)

private theorem pinned_band_tree_energy {γ : ℝ} (hd : 0< d) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (ha : ∀t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (R : ℕ) (hR : 1≤ R)
    (hP : ∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1 ∧
      R≤2*(z.1.val.cost+z.2.1.val.cost))
    (i j : Fin d) (t u : f.support) :
      (∑L : CactusPair t.val u.val d m,if P ⟨t,u,L⟩ ∧ PairRecord.source ⟨t,u,L⟩=i ∧ PairRecord.target ⟨t,u,L⟩=j then
        (a t u)^2/(orbitPrice t.val*orbitPrice u.val)*(∫v,L.weight v^2 ∂gaussianSample d m) else 0)≤(16/((d:ℝ)*(R:ℝ)^2))*((γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2)*(γ^u.val.cost*(f u.val)^2*(u.val.cost:ℝ)^2)) := by
  let Z := fun w : DerivationTree => (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
  let W := fun t : f.support => γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2
  let U := 16/((d:ℝ)*(R:ℝ)^2)
  have hn (w : DerivationTree) : Z w=orbitPrice w*γ^w.cost := by
    rw [show Z w =_ from encode_norm_mul_backtrackPower w hd hcal,orbitPrice,div_pow]; ring
  have hρ (t u : f.support) : 0< orbitPrice t.val*orbitPrice u.val := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  change _ ≤ U*(W t*W u)
  let Q := fun L : CactusPair t.val u.val d m => P ⟨t,u,L⟩ ∧ PairRecord.source ⟨t,u,L⟩=i ∧ PairRecord.target ⟨t,u,L⟩=j
  by_cases hx : ∃L,Q L
  · obtain ⟨L,hL⟩ := hx
    have hcost : (R:ℝ)≤4*((t.val.cost:ℝ)*u.val.cost) := by
      have hh := (hP _ hL.1).2.2.2
      have ht := t.val.cost_pos
      have hu := u.val.cost_pos
      have h₁ := Nat.mul_le_mul_left t.val.cost hu
      have h₂ := Nat.mul_le_mul_right u.val.cost ht
      exact_mod_cast (show R≤4*(t.val.cost*u.val.cost) by change R≤2*(t.val.cost+u.val.cost) at hh;omega)
    have hc := pow_le_pow_left₀ hR0.le hcost 2
    have hs := outer_pinned_self_energy hd t.val u.val i j Q (fun L hz => ⟨(hP _ hz.1).2.1,hz.2⟩)
    let ρ := orbitPrice t.val*orbitPrice u.val
    have h0 : 0≤(a t u)^2/ρ := div_nonneg (sq_nonneg _) (hρ t u).le
    change (∑ L,if Q L then (a t u)^2/ρ*_ else 0)≤_
    rw [←Finset.sum_filter,←Finset.mul_sum]
    dsimp only at hs
    have hs' : (∑L∈Finset.univ.filter Q, ∫v,L.weight v^2 ∂gaussianSample d m) ≤ Z t.val*Z u.val/d := by
      apply le_trans (le_of_eq ?_) hs
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun L _ => by
        by_cases h : Q L <;> simp only [Q] at h ⊢ <;> simp only [h,ite_true,ite_false]
    apply (mul_le_mul_of_nonneg_left hs' h0).trans
    change (a t u)^2/ρ*(Z t.val*Z u.val/d)≤_
    rw [hn,hn]
    have hcancel : (a t u)^2/ρ*((orbitPrice t.val*γ^t.val.cost)*(orbitPrice u.val*γ^u.val.cost)/d)=
        (a t u)^2*(γ^t.val.cost*γ^u.val.cost)/d := by dsimp [ρ]; field_simp [(orbitPrice_pos _).ne']
    rw [hcancel]
    apply (div_le_iff₀ hd0).mpr
    have hcost' : (1:ℝ)≤16*((t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2)/(R:ℝ)^2 :=
      (le_div_iff₀ (sq_pos_of_pos hR0)).mpr (by nlinarith only [hc])
    exact (mul_le_mul_of_nonneg_right (ha t u) (by positivity)).trans
      ((le_mul_of_one_le_right (by positivity) hcost').trans_eq (by dsimp [U,W]; field_simp))
  · have hz (L) : ¬Q L := fun h => hx ⟨L,h⟩
    change (∑ L,if Q L then _ else 0)≤_
    simp only [hz,ite_false,Finset.sum_const_zero]
    dsimp [U,W]; positivity

private theorem sum_pairs_le {f : DerivationTree →₀ ℝ} (F : PairRecord f d m → ℝ) (G : f.support → f.support → ℝ)
    (h : ∀t u, (∑L : CactusPair t.val u.val d m,F ⟨t,u,L⟩) ≤ G t u) :
    (∑z,F z) ≤ ∑t,∑u,G t u := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro t _
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun u _ => h t u

/-- Both matrix coordinates are fixed before the label sum. On a band
with total cost at least R/2 the two tree cost moments pay R². -/
theorem single_column_pinned_band_energy {γ : ℝ} (hd : 0< d) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (R : ℕ) (hR : 1≤ R)
    (hP : ∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1 ∧
      R≤2*(z.1.val.cost+z.2.1.val.cost)) (i j : Fin d) :
    (∫v,(pairSector f a P v i j)^2 ∂gaussianSample d m) ≤
      (32*2^16*16:ℝ)*(FiniteForcing.costMoment γ f)^2/((d:ℝ)*(R:ℝ)^2) := by
  classical
  let B : ℝ := 32*2^16
  let W := fun t : f.support => γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2
  have hW : ∑t,W t = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hρ (t u : f.support) : 0< orbitPrice t.val*orbitPrice u.val := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have he := weighted_entry_energy f a P (fun z => pairIndex z.2.2)
    (fun t u => orbitPrice t.val*orbitPrice u.val) hρ B (fun z hp => weight_eq_pairHermite _ (hP z hp).1)
    (fun i j F => cell_contacts_orbit_sum_le_32 (h:=0) (k:=1) f hf P (fun z hz => ⟨(hP z hz).1,(hP z hz).2.1,(hP z hz).2.2.1⟩) i j F) i j
  let U := 16/((d:ℝ)*(R:ℝ)^2)
  let F (z : PairRecord f d m) := if P z ∧ z.source=i ∧ z.target=j then
    (a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val)*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0
  have H := sum_pairs_le F (fun t u => U*(W t*W u))
    (fun t u => pinned_band_tree_energy hd hg hcal f a ha P R hR hP i j t u)
  change _ ≤ B*(∑z,F z) at he
  apply he.trans ((mul_le_mul_of_nonneg_left H (by dsimp [B]; positivity)).trans_eq ?_)
  simp_rw [←Finset.mul_sum,←Finset.sum_mul,hW]
  dsimp only [B,U]
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_diagonal_transfer` -/

section

/-! # Full-band operator energy at coincident boundary columns

Inside a clean block the diagonal is a conditional quadratic chaos. Two
pinned outer labels and the retained second cost moments pay for the
block reconstruction uniformly throughout every dyadic band. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private pairSector_poly from roadmap.critical_nonback_geometry
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private theorem diag_clean_norm_sq {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → z.source=z.target) (I : Finset (Fin d)) (i : Fin d) (hi : i∈I)
    (v : Fin m → Fin d → ℝ) :
    let A := pairSector f a (fun z => P z ∧ diagColumnClean I z) v
    ‖A‖^2≤ I.sup' ⟨i,hi⟩ (fun j => (A j j)^2) := by
  intro A
  let W := I.sup' ⟨i,hi⟩ (fun j => (A j j)^2)
  have hW : 0≤ W := (sq_nonneg _).trans (Finset.le_sup' (fun j => (A j j)^2) hi)
  have hA : A=Matrix.diagonal (fun j => A j j) := by
    ext j k
    by_cases h : j=k
    · subst k; simp
    · rw [Matrix.diagonal_apply_ne _ h]
      apply Finset.sum_eq_zero
      intro z _
      split_ifs with hz
      · exact (h (hz.2.1 ▸ hz.2.2 ▸ hp z hz.1.1)).elim
      · rfl
  change ‖A‖^2 ≤ W
  rw [hA,Matrix.l2_opNorm_diagonal]
  apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans_eq (Real.sq_sqrt hW)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg W)).mpr
  intro j
  rw [Real.norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) hW).mpr
  rw [sq_abs]
  by_cases hj : j∈I
  · exact Finset.le_sup' (fun k => (A k k)^2) hj
  · have hz : A j j=0 := by
      apply Finset.sum_eq_zero
      intro z _
      split_ifs with hz
      · exact (hj (hz.2.1 ▸ hz.1.2.1)).elim
      · rfl
    simpa only [hz,zero_pow (by decide : 2≠0)] using hW

theorem calibrated_diagonal_band_energy {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hδ : 0<δ) :
    SingleDiagonalBandEnergy hε hu m b δ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/δ)
  have hq0 : 0< q := by exact_mod_cast lt_trans (by positivity : 0<1/δ) hq
  have hpay : 1≤δ*(q:ℝ) := ((div_lt_iff₀' hδ).mp hq).le
  let V : ℝ := (32*2^16*16)*300000000^2
  let B : ℝ := 2*(8*(q:ℝ))^2
  refine ⟨64*B*V,by dsimp [B,V]; positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d ⟨hd,_,hb,_,_,hM⟩ f a P R hr hfit ha hcol hp
  let E := B*(d:ℝ)^δ*(V/((d:ℝ)*(R:ℝ)^2))
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hR0 : (0:ℝ)< R := by exact_mod_cast hr
  apply (single_column_diag_mean_square f a P R hr hfit (fun z h => ⟨(hp z h).2.2.1,(hp z h).2.2.2.2.1⟩) E ?_).trans_eq
  · dsimp only [E]
    field_simp
    <;> ring
  intro a' ha' I hI
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0< I.card by rw [hI]; exact Nat.succ_pos _)
  let Q := fun z : PairRecord f d (m d) => P z ∧ diagColumnClean I z
  let A := pairSector f a' Q
  let W := fun v => I.sup' ⟨i,hi⟩ (fun j => (A v j j)^2)
  let μ := gaussianSample d (m d)
  have hmax := diag_column_clean_max hd f a' P hcol (fun z h => ⟨(hp z h).1,(hp z h).2.2.2.1⟩) I i hi q hq0 hpay
  have hWint : Integrable W μ := by
    have hpoly j := pairSector_poly f a' Q j j
    have hsI : Integrable (fun v => ∑j∈I,(A v j j)^2) μ :=
      integrable_finsetSum _ (fun j _ => ((hpoly j).pow 2).integrable)
    apply hsI.mono' (Continuous.finset_sup'_apply ⟨i,hi⟩ (fun j _ => (hpoly j).continuous.pow 2)).aestronglyMeasurable
    apply ae_of_all
    intro v
    change ‖W v‖ ≤ _
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans (Finset.le_sup' (fun j => (A v j j)^2) hi))]
    exact Finset.sup'_le _ _ fun j hj => Finset.single_le_sum (fun k _ => sq_nonneg (A v k k)) hj
  have hi' : (∫v,‖A v‖^2 ∂μ) ≤ ∫v,W v ∂μ :=
    integral_mono (pairSector_norm_sq_integrable ..) hWint (diag_clean_norm_sq f a' P (fun z h => (hp z h).2.2.2.1) I i hi)
  have hγ : 0≤ aspect d (m d) := by unfold aspect; positivity
  have hentry := single_column_pinned_band_energy hd hγ (by unfold aspect; ring) f
    (retained_support_proper _ _ _ _ hb) a' (fun t u => (ha' t u).trans (ha t u)) Q R hr
    (fun z h => ⟨(hp z h.1).1,(hp z h.1).2.1,(hp z h.1).2.2.1,(hp z h.1).2.2.2.2.2⟩) i i
  have hM0 : 0≤ FiniteForcing.costMoment (aspect d (m d)) f := Finset.sum_nonneg fun _ _ => by positivity
  apply (hi'.trans hmax).trans
  apply mul_le_mul_of_nonneg_left (hentry.trans ?_) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM 2) (by positivity)) (by positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_diagonal_full` -/

section

/-! # Removing the full diagonal of the one-extra-column contact field

These estimates hold for both calibrated witness schedules and allow
every retained tree size. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_single_diagonal_full_energy {ε θ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hθ : 0<θ) :
    SingleDiagonalFullEnergy hε hu m b θ :=
  diagonal_full_energy_of_bands hε hu hθ (calibrated_diagonal_band_energy hε hu hs fam (by positivity))

theorem calibrated_first_single_offdiag_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstSingleColumn ε f v-firstSingleColumnOffdiag ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) :=
  first_single_offdiag_good_of_energy hε hu hη hL (calibrated_single_diagonal_full_energy hε hu hs fam hη)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_window_polynomial_contacts` -/

section

/-! # Endpoint reduction through the polynomial first-contact survivor

The first frequency needs a single event of probability tending to one.
The remaining frequencies use summable failure bounds over the low
horizon, followed by the escape estimate and the two vertical tasks. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open FirstFluctuation

def FirstPolynomialSurvivorTask (ε : ℝ) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b S d
    ‖firstPolynomialSurvivor ε (ε/800) f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16)

def LaterFrequencyContactTask (ε : ℝ) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b S d
    ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
      {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖HorizontalTasks.frequencyNonfreshDifference ε f s v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2))

theorem criticalWindow_of_polynomial_contact_tasks
    (first : OnCalibratedFamilies FirstPolynomialSurvivorTask)
    (later : OnCalibratedFamilies LaterFrequencyContactTask)
    (escape : OnCalibratedFamilies HorizontalTasks.EscapeLevelTail)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ,0<ε → CriticalWindow ε := by
  apply criticalWindow_of_common_and_vertical_tasks _ base pairing
  intro τ hτ hu hs m b fam
  exact HorizontalTasks.common_good_of_first_and_later hτ hu
    (first_collision_good_of_polynomial_survivor hτ hu hs fam (first hτ hu hs fam))
    (HorizontalTasks.calibrated_later_collision_of_frequency_tail hτ hu hs fam (later hτ hu hs fam))
    (escape hτ hu hs fam)

end EllipsoidFitting.Roadmap

end

/-! ## `critical_window_first_contacts` -/

section

/-! # Two first-location contact fields sufficient for the critical window

The first field has disjoint occupied cells, no shared row, and one extra
shared column. The second has an occupied cell in common and an extra
shared column. Their signed sum is taken on the original witness sample. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
namespace FirstFluctuation

noncomputable def firstResidualContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  firstSingleColumn ε f v + firstContactFields ε f v 1

/-- Coupling between the original first collision and the two unresolved fields. -/
theorem calibrated_first_residual_contacts {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v-firstResidualContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16) := by
  have h := calibrated_paid_full_contact_good hε hu hs fam (by positivity : 0<ε/8) (by norm_num : (0:ℝ)<32)
  apply ((HorizontalTasks.calibrated_first_collision_core_good hε hu hs fam).and h).mono
  filter_upwards with d v h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))

end FirstFluctuation
open FirstFluctuation

/-- One signed norm estimate on the two remaining first-location geometries. -/
def FirstResidualContactTask (ε : ℝ) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b S d
    ‖firstResidualContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16)

theorem criticalWindow_of_residual_contact_tasks
    (first : OnCalibratedFamilies FirstResidualContactTask)
    (later : OnCalibratedFamilies LaterFrequencyContactTask)
    (escape : OnCalibratedFamilies HorizontalTasks.EscapeLevelTail)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε := by
  apply criticalWindow_of_common_and_vertical_tasks _ base pairing
  intro τ hτ hu hs m b fam
  apply HorizontalTasks.common_good_of_first_and_later hτ hu _
    (HorizontalTasks.calibrated_later_collision_of_frequency_tail hτ hu hs fam (later hτ hu hs fam))
    (escape hτ hu hs fam)
  apply ((calibrated_first_residual_contacts hτ hu hs fam).and (first hτ hu hs fam)).mono
  filter_upwards with d v h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))

end EllipsoidFitting.Roadmap

end
