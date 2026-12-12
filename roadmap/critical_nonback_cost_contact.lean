import roadmap.critical_nonback_cell_lift
import roadmap.critical_nonback_geometry_orbits
import roadmap.critical_remainder_word_mass
import roadmap.critical_nonback_geometry
import roadmap.critical_nonback_geometry_deep
import roadmap.critical_fluctuation_first_high_tail
import roadmap.critical_fluctuation_profile
import roadmap.critical_nonback

/-!
# Critical nonback cost contact

This module collects the following parts, each in its own section:

- `critical_nonback_cell_fiber`: Orbit weights for cell-disjoint terminal pairs with shared rows
- `critical_nonback_pinned_cost`: Both tree cost moments in the signed contact energy
- `critical_nonback_pinned_tail`: A full-size signed first-collision sector with many repeated labels
- `critical_nonback_pinned_result`: The signed complement after deleting both repeated-label sectors
- `critical_nonback_first_operator`: First-location operator error of the remaining labeled pairs
- `critical_nonback_pinned_contact`: The bounded-contact remainder on the two calibrated witnesses
- `critical_nonback_pinned_joint`: The constant-contact signed remainder for the first nonbacktracking term
- `critical_nonback_cost_contact`: Summing the first row-identification cost against the tree distribution
-/

/-! ## `critical_nonback_cell_fiber` -/

section

/-! # Orbit weights for cell-disjoint terminal pairs with shared rows

Split the samples used twice into two virtual rows. The tag specifies the
second tree's occupied cells on shared rows. Each tag fixes a separated
Fourier array and preserves the external indices and all circle contacts. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative

open private row_contacts_orbit_sum_min from roadmap.critical_nonback_geometry_orbits

/-- At fixed row and circle repeat counts, the orbit-weighted multiplicity
of a cell-disjoint Fourier fiber is independent of the tree-size cutoff. -/
private theorem cell_contacts_orbit_sum_min {d m h k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ ((min d 32:ℕ):ℝ)*2^(8*h+4*(k+3)) := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F)
  let wt := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let price := fun y : PairRecord f d (m+m) => orbitPrice y.1.val*orbitPrice y.2.1.val
  let H := heavyCells F
  have hE {z} (hz : z∈E) : (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F := (Finset.mem_filter.mp hz).2
  have hT (z : PairRecord f d m) (hz : z∈E) : splitTag z ∈ H.powerset := by
    apply Finset.mem_powerset.mpr
    simpa only [(hE hz).2] using splitTag_subset z
  by_cases hn : E.Nonempty
  · obtain ⟨z0,hz0⟩ := hn
    obtain ⟨hd0,hr0,_⟩ := hp z0 (hE hz0).1.1
    have hsize : H.card ≤ 8*h := by
      simpa only [(hE hz0).2,hr0] using heavyCells_card_le z0.2.2 hd0
    have htag (s : Finset (Fin m × Fin d)) :
        (∑ z∈E.filter (fun z => splitTag z=s),wt z) ≤ ((min d 32:ℕ):ℝ)*2^(4*(k+3)) := by
      let D := E.filter (fun z => splitTag z=s)
      let Q := fun y : PairRecord f d (m+m) => y.Separate ∧ circleRepeats y.2.2=k
      let F' := splitArray F s
      let Y := Finset.univ.filter (fun y : PairRecord f d (m+m) => (Q y ∧ y.source=i ∧ y.target=j) ∧ y.rowIndex=F')
      have hin : D.image splitRecord ⊆ Y := by
        rintro y hy
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hzE,hzs⟩ := Finset.mem_filter.mp hz
        obtain ⟨⟨hzP,hi,hj⟩,hF⟩ := hE hzE
        obtain ⟨hd,_,hc⟩ := hp z hzP
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨splitRecord_separate z,hc⟩,hi,hj⟩,?_⟩
        rw [splitRecord_index z hd,hF,hzs]
      calc
        _ = ∑ y∈D.image splitRecord,price y := by
          rw [Finset.sum_image (fun _ _ _ _ h => splitRecord_injective h)]
          rfl
        _ ≤ ∑ y∈Y,price y := Finset.sum_le_sum_of_subset_of_nonneg hin
          (fun _ _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
        _ ≤ _ := by
          apply le_trans _ (row_contacts_orbit_sum_min f hf Q (fun _ h => h) i j F')
          apply le_of_eq
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext y
          simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]
    change (∑ z∈E,wt z) ≤ _
    rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=H.powerset) (g:=splitTag) hT wt]
    apply (Finset.sum_le_sum (fun s _ => htag s)).trans
    simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_add]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hsize)
      (show 0≤((min d 32:ℕ):ℝ)*2^(4*(k+3)) by positivity)
    exact h.trans_eq (by ring)
  · change (∑ z∈E,wt z) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
    positivity

theorem cell_contacts_orbit_sum_le {d m h k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (d:ℝ)*2^(8*h+4*(k+3)) :=
  (cell_contacts_orbit_sum_min f hf P hp i j F).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left d 32)) (by positivity))

theorem cell_contacts_orbit_sum_le_32 {d m h k : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : FourierIndex d m) :
    (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (32:ℝ)*2^(8*h+4*(k+3)) := by
  apply (cell_contacts_orbit_sum_min f hf P hp i j F).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right d 32) (by positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_cost` -/

section

/-! # Both tree cost moments in the signed contact energy

At fixed row and column contact counts, the self-pair estimate charges
the product of the two tree costs. After orbit normalization, summing the
squared coefficients pays one second moment on each side. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance

variable {d m S h k : ℕ} {γ : ℝ}

private theorem cell_cost_energy_of_weighted_price (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    {U : ℝ} (hprice : ∀ t u : f.support,
      (a t u)^2*((625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k) ≤
        (f t.val*f u.val)^2*(U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2)) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      ((32:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*U*(FiniteForcing.costMoment γ f)^2) := by
  let B := (32:ℝ)*2^(8*h+4*(k+3))
  let Z (w : DerivationTree) := (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
  let W (t : f.support) := γ^t.val.cost * (f t.val)^2*(t.val.cost:ℝ)^2
  have hW : ∑ t,W t = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hnorm (w : DerivationTree) : Z w=orbitPrice w*γ^w.cost := by
    rw [show Z w =_ from encode_norm_mul_backtrackPower w hd hcal,orbitPrice,div_pow]
    ring
  have horb (t u : f.support) : 0 < orbitPrice t.val*orbitPrice u.val := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  apply (pairSector_frobenius_le_weighted f a P (fun z => pairIndex z.2.2)
    (fun t u => orbitPrice t.val*orbitPrice u.val) horb B (fun z hp => weight_eq_pairHermite _ (hP z hp).1)
    (cell_contacts_orbit_sum_le_32 f hf P hP)).trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  calc _ ≤ ∑ t, ∑ u, ((d:ℝ)*U)*(W t*W u) := by
         refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
         let q := (625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k
         have hs := asymmetric_pair_energy (h:=h) (k:=k) hd hm t.val u.val (fun L => P ⟨t,u,L⟩)
           (fun L hL => (hP ⟨t,u,L⟩ hL).2)
         have h0 : 0≤(a t u)^2/(orbitPrice t.val*orbitPrice u.val) := div_nonneg (sq_nonneg _) (horb t u).le
         have hc : (a t u)^2/(orbitPrice t.val*orbitPrice u.val)*(Z t.val*Z u.val) =
             (a t u)^2*(γ^t.val.cost*γ^u.val.cost) := by
           rw [hnorm,hnorm]
           field_simp [(orbitPrice_pos _).ne',(orbitPrice_pos _).ne']
         apply (mul_le_mul_of_nonneg_left hs h0).trans
         calc _ = (d:ℝ)*((a t u)^2/(orbitPrice t.val*orbitPrice u.val)*(Z t.val*Z u.val))*q := by
                    dsimp only [Z,q]; ring
              _ = ((d:ℝ)*(γ^t.val.cost*γ^u.val.cost))*((a t u)^2*q) := by rw [hc]; ring
              _ ≤ ((d:ℝ)*(γ^t.val.cost*γ^u.val.cost))*
                    ((f t.val*f u.val)^2*(U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2)) :=
                  mul_le_mul_of_nonneg_left (hprice t u) (by positivity)
              _ = _ := by dsimp only [W]; ring
       _ = (d:ℝ)*U*(FiniteForcing.costMoment γ f)^2 := by
         simp_rw [←Finset.mul_sum,←Finset.sum_mul,hW]
         ring

private theorem cell_cost_energy_of_price (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    {U : ℝ} (hprice : ∀ t u : f.support,
      (625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k ≤
        U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      ((32:ℝ)*2^(8*h+4*(k+3)))*((d:ℝ)*U*(FiniteForcing.costMoment γ f)^2) := by
  apply cell_cost_energy_of_weighted_price hd hm hg hcal f hf a P hP
  intro t u
  exact mul_le_mul (ha t u) (hprice t u) (by positivity) (sq_nonneg _)

/-- Two exact shared sample rows and no extra shared columns. -/
theorem cell_cost_energy_two_rows (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=2 ∧ circleRepeats z.2.2=0) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (32:ℝ)*2^28*((d:ℝ)*(625/m)^2*(FiniteForcing.costMoment γ f)^2) := by
  apply cell_cost_energy_of_price hd hm hg hcal f hf a ha P hP
  intro t u
  apply le_of_eq
  ring

/-- Five extra shared columns and no shared sample row. The truncation pays
three powers of the cost of each tree after its second moment is used. -/
theorem cell_cost_energy_five_columns (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (hs : ∀ t∈f.support,t.cost≤ S) (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=5) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (32:ℝ)*2^32*((d:ℝ)*(9/d)^5*(S:ℝ)^6*(FiniteForcing.costMoment γ f)^2) := by
  rw [mul_assoc (d:ℝ) ((9/d)^5) ((S:ℝ)^6)]
  apply cell_cost_energy_of_price hd hm hg hcal f hf a ha P hP
  intro t u
  have hpow (w : f.support) := pow_le_pow_left₀ (Nat.cast_nonneg w.val.cost)
    (show (w.val.cost:ℝ)≤ S by exact_mod_cast hs w.val w.property) 3
  have hp := mul_le_mul (hpow t) (hpow u) (by positivity) (by positivity)
  calc _ = ((9/(d:ℝ))^5*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2)*((t.val.cost:ℝ)^3*(u.val.cost:ℝ)^3) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_tail` -/

section

/-! # A full-size signed first-collision sector with many repeated labels

When the two constituent trees occupy disjoint Hermite cells, each extra
row or column identification reduces their total label mass. A logarithmic
number of identifications per binary reconstruction choice pays for all
distinct placements having the same Fourier array. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The same integer threshold works for a repeated row or a repeated
non-glue column. The two trees may share both kinds of label. -/
def manyCellDisjointRepeats {f : DerivationTree →₀ ℝ} {d m : ℕ} (S : ℕ) (z : PairRecord f d m) : Prop :=
  cellsDisjoint z.2.2 ∧ (repeatThreshold d (10*S) ≤ rowRepeats z.2.2 ∨
    repeatThreshold d (10*S) ≤ circleRepeats z.2.2)

private theorem sector_cell_energy {d m S : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost≤ S)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2) :
    (∫ v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (d:ℝ)*2^(10*S)*(∑ t,∑ u,(a t u)^2*∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let Z (z : PairRecord f d m) := pairIndex z.2.2
  have hc (i j : Fin d) (F : FourierIndex d m) :
      (Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F)).card ≤ d*2^(10*S) := by
    let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ Z z=F)
    let g (z : E) : CellDisjointFiber f i j F := by
      refine ⟨z.val,?_⟩
      obtain ⟨⟨hp,hi,hj⟩,hF⟩ := (Finset.mem_filter.mp z.property).2
      exact ⟨hP _ hp,hi,hj,hF⟩
    have h := Fintype.card_le_of_injective g (fun _ _ h => Subtype.ext
      (congrArg (fun x : CellDisjointFiber f i j F => x.val) h))
    simpa only [E,Fintype.card_coe] using h.trans (cellDisjointFiber_card_le hf hs i j F)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using pairSector_frobenius_le_arrays f a P Z _
    (fun z h v => weight_eq_pairHermite z.2.2 (hP z h) v) hc

/-- Exceptional-probability bound for any deterministic portion of the
cell-disjoint repeated-label sector on either calibrated witness. -/
theorem calibrated_manyCellDisjointRepeats {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → manyCellDisjointRepeats S z) →
        gaussianSample d (m d) {v | 1/(d:ℝ)^4 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^7) := by
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [witness_pair_columns hε hu,calibrated_backtrack_inputs hε hu hs fam,feedback_dimensions had,
    eventually_ge_atTop (5000:ℕ)] with d hcols ⟨hd,hdm,hb,_,hv,_⟩ hdim hd5000 S f a P ha hP
  let K := (4*(S:ℝ)+1)^2
  let n := 10*S
  let j := repeatThreshold d n
  let γ := aspect d (m d)
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hm := hd.trans_le hdm
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hm0 : 0<(m d:ℝ) := by exact_mod_cast hm
  have hr : (625:ℝ)*d ≤ m d := by
    have h : (5000:ℝ)≤ d := by exact_mod_cast hd5000
    exact (show (625:ℝ)*d ≤ (d:ℝ)^2/8 by nlinarith only [mul_le_mul_of_nonneg_right h hd0.le]).trans hdim.1
  have hcap : (2*(S:ℝ))^2 ≤ K := by dsimp only [K]; apply pow_le_pow_left₀ (by positivity); linarith only [Nat.cast_nonneg (α:=ℝ) S]
  have hK : K≤(d:ℝ) := hcols.trans ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hraw : 625*(2*(S:ℝ))^2 ≤ (m d:ℝ) := (mul_le_mul_of_nonneg_left (hcap.trans hK) (by norm_num)).trans hr
  have hbase : 625*(2*(S:ℝ))^2/(m d:ℝ) ≤ K/d := by
    apply (div_le_div_iff₀ hm0 hd0).mpr
    calc _ = ((2*(S:ℝ))^2)*(625*d) := by ring
         _ ≤ K*(m d:ℝ) := mul_le_mul hcap hr (by positivity) (by dsimp [K]; positivity)
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hp (t) (ht : t ∈ f.support) := retained_support_proper _ _ _ _ hb t ht
  have hS (t) (ht : t ∈ f.support) : t.cost≤ S := retained_support_cost _ _ _ _ _ ht
  let H (Q : PairRecord f d (m d) → Prop) := ∑ t,∑ u,(a t u)^2 * ∑ L, if Q ⟨t,u,L⟩ then
    ∫ v,L.weight v^2 ∂gaussianSample d (m d) else 0
  let U := (d:ℝ)*(Real.exp 1)^2*(K/d)^j
  let Q (z : PairRecord f d (m d)) := P z ∧ j≤ rowRepeats z.2.2
  let Q' (z : PairRecord f d (m d)) := P z ∧ ¬j≤ rowRepeats z.2.2
  have hQR : H Q ≤ U := by
    have hh := deep_joint_self_energy_normalized (q:=j) (k:=0) hd hm hg (by dsimp [γ,aspect]; ring)
      f hp hS hV hraw hK a ha (fun t u L => Q ⟨t,u,L⟩) (fun _ _ _ h => ⟨h.2,Nat.zero_le _⟩)
    simp only [pow_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase j) (by positivity))
  have hQC : H Q' ≤ U := deep_self_energy_normalized hd hm hg (by dsimp [γ,aspect]; ring)
    f hp hS hV hraw hK a ha (fun t u L => Q' ⟨t,u,L⟩) (fun _ _ _ h => ((hP _ h.1).2.resolve_left h.2))
  have he : H P=H Q+H Q' := by
    dsimp only [H]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [←mul_add,←Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp only [Q,Q']
    by_cases h : P ⟨t,u,L⟩ <;> by_cases hr : j≤ rowRepeats L <;> simp [h,hr]
  have henergy := sector_cell_energy f hp hS a P (fun z h => (hP z h).1)
  have hpay := pay_repeats (n:=n) (by omega : 9≤ d) (by dsimp [K]; positivity : 0≤ K) hcols
  have hmom : (∫ v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d (m d)) ≤ 2/(d:ℝ)^15 := by
    change _ ≤ (d:ℝ)*2^n*H P at henergy
    rw [he,mul_add] at henergy
    apply henergy.trans
    have hl : (d:ℝ)*2^n*U ≤ 1/(d:ℝ)^15 := hpay
    exact (add_le_add ((mul_le_mul_of_nonneg_left hQR (by positivity)).trans hl)
      ((mul_le_mul_of_nonneg_left hQC (by positivity)).trans hl)).trans_eq (by ring)
  apply (pairSector_tail_of_energy f a P (by positivity : 0<1/(d:ℝ)^4) hmom).trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_result` -/

section

/-! # The signed complement after deleting both repeated-label sectors

Row-separated pairs use the sharper row-ownership multiplicity. All other
pairs with disjoint occupied Hermite cells use cell ownership, including
pairs whose two trees share sample rows. The subtractions are on the same
Gaussian sample. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- Keep precisely the original nonbacktracking placements outside the two
proved repeated-label regions. -/
noncomputable def remainingCellDisjoint {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f)
    (fun z => terminalNonback z ∧ ¬deepSeparated S z ∧ ¬manyCellDisjointRepeats S z) v

theorem separated_sub_cell_remainder {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    remainingSeparated ε S f v - remainingCellDisjoint ε S f v =
      pairSector f (terminalAmplitude (d:=d) ε f)
        (fun z => (terminalNonback z ∧ ¬deepSeparated S z) ∧ manyCellDisjointRepeats S z) v := by
  ext i j
  simp only [remainingSeparated,remainingCellDisjoint,pairSector,Matrix.sub_apply,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : manyCellDisjointRepeats S z <;> simp [h,and_assoc]

/-- The actual first-location signed remainder may discard every one of these
placements, including distinct-label interference, with probability error
at most `3d⁻⁷` for an operator error of at most `2d⁻³`. -/
theorem calibrated_first_cell_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 2/(d:ℝ)^3 <
        ‖nonbacktrackingDifference ε f v - remainingCellDisjoint ε S f v‖} ≤ ENNReal.ofReal (3/(d:ℝ)^7) := by
  filter_upwards [calibrated_first_deep_remainder hε hu hs fam,calibrated_manyCellDisjointRepeats hε hu hs fam,
    eventually_ge_atTop (1:ℕ)] with d hdeep hcell hd S f
  let A := @nonbacktrackingDifference d (m d) ε f
  let B := @remainingSeparated d (m d) ε S f
  let C := @remainingCellDisjoint d (m d) ε S f
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hbc : gaussianSample d (m d) {v | 1/(d:ℝ)^4 < ‖B v-C v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^7) := by
    simpa only [B,C,separated_sub_cell_remainder] using
      hcell (terminalAmplitude (d:=d) ε f) (fun z => (terminalNonback z ∧ ¬deepSeparated S z) ∧ manyCellDisjointRepeats S z)
        (terminalAmplitude_sq ε f) (fun _ h => h.2)
  have hr : 1/(d:ℝ)^4 ≤ 1/(d:ℝ)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by decide))
  have hsub : {v | 2/(d:ℝ)^3 < ‖A v-C v‖} ⊆ {v | 1/(d:ℝ)^3 < ‖A v-B v‖} ∪ {v | 1/(d:ℝ)^4 < ‖B v-C v‖} := by
    intro v hv
    by_contra h
    have hn : ¬(1/(d:ℝ)^3 < ‖A v-B v‖ ∨ 1/(d:ℝ)^4 < ‖B v-C v‖) := h
    have hl := (norm_add_le (A v-B v) (B v-C v)).trans
      (add_le_add (le_of_not_gt (not_or.mp hn).1) ((le_of_not_gt (not_or.mp hn).2).trans hr))
    rw [sub_add_sub_cancel] at hl
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hl.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hdeep hbc).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 1/(d:ℝ)^9 ≤ 1/(d:ℝ)^7 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by decide))
  change 1/(d:ℝ)^9+2/(d:ℝ)^7 ≤ 3/(d:ℝ)^7
  calc _ ≤ 1/(d:ℝ)^7+2/(d:ℝ)^7 := add_le_add he le_rfl
       _ = _ := by ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_first_operator` -/

section

/-! # First-location operator error of the remaining labeled pairs

The centered backtracks and the high-repeat nonbacktracking pairs can both
be discarded on the original sample at inverse-square exceptional probability. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalTasks
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The error from the actual centered matrix to the surviving signed pairs
has inverse three-quarters radius on both calibrated samples. -/
theorem calibrated_centered_first_remaining {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | C*(d:ℝ)^(-(3/4:ℝ)) <
        ‖centeredMatchedRemainder ε f 1 v-remainingCellDisjoint ε S f v‖} ≤ ENNReal.ofReal (1/(8*(d:ℝ)^2)) := by
  obtain ⟨B,hB,hb⟩ := calibrated_backtrack_three_quarters hε hu hs fam
  have ht := (tendsto_rpow_atTop (show 0<(ε/16)/100 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [hb,calibrated_first_cell_remainder hε hu hs fam,calibrated_backtrack_inputs hε hu hs fam,
    ht.eventually_ge_atTop 3,eventually_ge_atTop (48:ℕ)] with d hb hcell ⟨hd,hm,_⟩ hgate h48 S f
  let r := (d:ℝ)^(-(3/4:ℝ))
  let N (v : Fin (m d) → Fin d → ℝ) := nonbacktrackingDifference ε f v
  let A (v : Fin (m d) → Fin d → ℝ) := centeredMatchedRemainder ε f 1 v
  let U (v : Fin (m d) → Fin d → ℝ) := backtrackDifference ε f v
  let V (v : Fin (m d) → Fin d → ℝ) := remainingCellDisjoint ε S f v
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have he (v) : A v-V v = U v+(N v-V v) := by
    change centeredMatchedRemainder ε f 1 v-_ = _
    rw [first_centered_split hε hu b hd (hd.trans_le hm) hgate]
    dsimp only [U,N]
    abel
  have hr : 2/(d:ℝ)^3 ≤ 2*r := by
    rw [div_eq_mul_inv,←Real.rpow_ofNat (d:ℝ) 3,←Real.rpow_neg hd0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : -(3:ℝ)≤ -(3/4:ℝ))) (by norm_num)
  have hp : 3/(d:ℝ)^7 ≤ 1/(16*(d:ℝ)^2) := by
    have h5 := (show (48:ℝ)≤ d by exact_mod_cast h48).trans (le_self_pow₀ hd1 (by decide : 5≠0))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h5 (sq_nonneg (d:ℝ))]
  have hsub : {v | (B+2)*r < ‖A v-V v‖} ⊆ {v | B*r < ‖U v‖} ∪ {v | 2/(d:ℝ)^3 < ‖N v-V v‖} := by
    intro v hv
    by_contra h
    have hh : ¬(B*r < ‖U v‖ ∨ 2/(d:ℝ)^3 < ‖N v-V v‖) := h
    have hn := (norm_add_le (U v) (N v-V v)).trans
      (add_le_add (le_of_not_gt (not_or.mp hh).1) ((le_of_not_gt (not_or.mp hh).2).trans hr))
    rw [←he] at hn
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hn.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hb (hcell.trans (ENNReal.ofReal_le_ofReal hp))).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_contact` -/

section

/-! # The bounded-contact remainder on the two calibrated witnesses

For disjoint sample rows, all labels with at least 48 extra common columns
can be removed together. The circle cutoff is independent of tree size.
For overlapping rows with disjoint Hermite cells the previous, growing
repeat threshold continues to apply. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- Arbitrary deterministic signed subsets of row-separated placements with
at least 48 repeated columns meet the operator budget at full tree size. -/
theorem calibrated_fixed_contact_sector {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → z.Separate ∧ 48≤ circleRepeats z.2.2) →
        gaussianSample d (m d) {v | 1/(d:ℝ)^3 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  filter_upwards [tail_of_exact_contact_energies,witness_pair_columns hε hu,
    witness_cost_square_room hε hu hs fam 2500 (by norm_num),calibrated_backtrack_inputs hε hu hs fam]
    with d htail hcol hrow ⟨hd,hm,hb,_,hv,_⟩ f a P ha hP
  let γ := aspect d (m d)
  let S := (witness hε hu).size d
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hproper : ∀ t ∈ f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  have hsize (t) (ht : t ∈ f.support) : t.cost≤ S := retained_support_cost _ _ _ _ _ ht
  have hR : 625*(2*(S:ℝ))^2 ≤ (m d:ℝ) := by
    change 2500*(S:ℝ)^2 ≤ (m d:ℝ) at hrow
    linarith only [hrow]
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hC : (4*(S:ℝ)+1)^2 ≤ (d:ℝ) := hcol.trans
    ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _))
  apply htail (m d) ((4*(S:ℝ)+1)^2) f a P (sq_nonneg _) hcol (fun z h => (hP z h).2)
  intro k _
  let Q (z : PairRecord f d (m d)) := P z ∧ circleRepeats z.2.2=k
  have hQ (z) (h : Q z) : z.Separate ∧ circleRepeats z.2.2=k := ⟨(hP z h.1).1,h.2⟩
  exact separated_exact_contact_energy hd (hd.trans_le hm) (γ:=γ) (by dsimp [γ,aspect]; positivity)
    (by dsimp [γ,aspect]; ring) f hsize hV hR hC a ha Q hQ (by positivity) (row_contacts_orbit_sum_le f hproper Q hQ)

/-- The surviving placements on disjoint rows have at most 47 extra common
columns. The bound on cell-disjoint pairs with a repeated row is also kept. -/
noncomputable def remainingFixedContacts {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f)
    (fun z => (terminalNonback z ∧ ¬deepSeparated S z ∧ ¬manyCellDisjointRepeats S z) ∧
      ¬(z.Separate ∧ 48≤ circleRepeats z.2.2)) v

private theorem cell_sub_fixed {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    remainingCellDisjoint ε S f v - remainingFixedContacts ε S f v =
      pairSector f (terminalAmplitude (d:=d) ε f)
        (fun z => (terminalNonback z ∧ ¬deepSeparated S z ∧ ¬manyCellDisjointRepeats S z) ∧
          (z.Separate ∧ 48≤ circleRepeats z.2.2)) v := by
  ext i j
  simp only [remainingFixedContacts,remainingCellDisjoint,pairSector,Matrix.sub_apply,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z.Separate ∧ 48≤ circleRepeats z.2.2 <;>
    by_cases ht : terminalNonback z ∧ ¬deepSeparated S z ∧ ¬manyCellDisjointRepeats S z <;>
    by_cases hi : z.source=i ∧ z.target=j <;> simp [h,ht,hi]

/-- High-probability reduction of the actual capped-minus-short matrix to
the signed bounded-contact remainder on the same Gaussian sample. -/
theorem calibrated_first_fixed_contacts {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 3/(d:ℝ)^3 <
        ‖nonbacktrackingDifference ε f v - remainingFixedContacts ε S f v‖} ≤ ENNReal.ofReal (4/(d:ℝ)^7) := by
  filter_upwards [calibrated_first_cell_remainder hε hu hs fam,calibrated_fixed_contact_sector hε hu hs fam,
    eventually_ge_atTop (1:ℕ)] with d herr hfixed hd S f
  let A := @nonbacktrackingDifference d (m d) ε f
  let B := @remainingCellDisjoint d (m d) ε S f
  let C := @remainingFixedContacts d (m d) ε S f
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hbc : gaussianSample d (m d) {v | 1/(d:ℝ)^3 < ‖B v-C v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
    simpa only [B,C,cell_sub_fixed] using hfixed (terminalAmplitude (d:=d) ε f)
      (fun z => (terminalNonback z ∧ ¬deepSeparated S z ∧ ¬manyCellDisjointRepeats S z) ∧
        (z.Separate ∧ 48≤ circleRepeats z.2.2)) (terminalAmplitude_sq ε f) (fun _ h => h.2)
  have hsub : {v | 3/(d:ℝ)^3 < ‖A v-C v‖} ⊆ {v | 2/(d:ℝ)^3 < ‖A v-B v‖} ∪ {v | 1/(d:ℝ)^3 < ‖B v-C v‖} := by
    intro v hv
    by_contra h
    have he : ¬(2/(d:ℝ)^3 < ‖A v-B v‖ ∨ 1/(d:ℝ)^3 < ‖B v-C v‖) := h
    have hl := (norm_add_le (A v-B v) (B v-C v)).trans
      (add_le_add (le_of_not_gt (not_or.mp he).1) (le_of_not_gt (not_or.mp he).2))
    rw [sub_add_sub_cancel] at hl
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hl.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add herr hbc).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 1/(d:ℝ)^9 ≤ 1/(d:ℝ)^7 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by decide))
  calc _ ≤ 3/(d:ℝ)^7+1/(d:ℝ)^7 := add_le_add le_rfl he
       _ = _ := by ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_joint` -/

section

/-! # The constant-contact signed remainder for the first nonbacktracking term

Two dimension-independent cutoffs remove large overlaps from the original
matrix. For disjoint sample rows, keep at most 47 extra common columns.
For pairs with disjoint occupied Gaussian cells, keep at most 63 common
rows and extra columns combined. Both tests act on actual labeled trees. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq first_difference_eq_sector from roadmap.critical_nonback_geometry_deep

/-- Full Frobenius energy in one joint-contact stratum, with its signed
Fourier interference and the true Gaussian row and column prices. -/
private theorem cell_exact_energy_of_card {d m S r k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=r ∧ circleRepeats z.2.2=k)
    (B : ℝ) (hB : 0≤ B) (hcard : ∀ i j F,(∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ pairIndex z.2.2=F),orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ B) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      B*((d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^r*((4*(S:ℝ)+1)^2/d)^k) := by
  apply (pairSector_frobenius_le_weighted f a P (fun z => pairIndex z.2.2)
    (fun t u => orbitPrice t.val*orbitPrice u.val) (fun t u => mul_pos (orbitPrice_pos t.val) (orbitPrice_pos u.val))
    B (fun z h => weight_eq_pairHermite z.2.2 (hP z h).1) hcard).trans
  exact mul_le_mul_of_nonneg_left (orbit_weighted_self_energy hd hm hg hcal f hs hV hrows hcols a ha P
    (fun z h => ⟨(hP z h).2.1.ge,(hP z h).2.2.ge⟩)) hB

/-- Full energy in one exact joint-contact stratum using the dimension
bound for choices of the glue coordinate. -/
theorem cell_exact_contact_energy {d m S r k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=r ∧ circleRepeats z.2.2=k) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      ((d:ℝ)*2^(8*r+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^r*((4*(S:ℝ)+1)^2/d)^k) := by
  apply cell_exact_energy_of_card hd hm hg hcal f hs hV hrows hcols a ha P hP _
    (by positivity) (cell_contacts_orbit_sum_le f hf P hP)

/-- An exact joint contact stratum pays at most 32 choices for the glue. -/
theorem cell_exact_contact_energy_32 {d m S r k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2 ≤ (m:ℝ)) (hcols : (4*(S:ℝ)+1)^2 ≤ (d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=r ∧ circleRepeats z.2.2=k) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      ((32:ℝ)*2^(8*r+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(625*(2*(S:ℝ))^2/m)^r*((4*(S:ℝ)+1)^2/d)^k) := by
  apply cell_exact_energy_of_card hd hm hg hcal f hs hV hrows hcols a ha P hP _
    (by positivity) (cell_contacts_orbit_sum_le_32 f hf P hP)

/-- The full signed sum of any selected cell-disjoint placements with at
least 64 total repeated sample rows and extra common columns. -/
theorem calibrated_fixed_joint_sector {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → cellsDisjoint z.2.2 ∧ 64≤ rowRepeats z.2.2+circleRepeats z.2.2) →
        gaussianSample d (m d) {v | 1/(d:ℝ)^3 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [tail_of_joint_contact_energies,witness_pair_columns hε hu,calibrated_backtrack_inputs hε hu hs fam,
    feedback_dimensions had,eventually_ge_atTop (5000:ℕ)] with d htail hcol ⟨hd,hdm,hb,_,hv,_⟩ hdim hd5000 f a P ha hP
  let γ := aspect d (m d)
  let S := (witness hε hu).size d
  let K := (4*(S:ℝ)+1)^2
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hm := hd.trans_le hdm
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hm0 : 0<(m d:ℝ) := by exact_mod_cast hm
  have hr : (625:ℝ)*d ≤ m d := by
    have h : (5000:ℝ)≤ d := by exact_mod_cast hd5000
    exact (show (625:ℝ)*d ≤ (d:ℝ)^2/8 by nlinarith only [mul_le_mul_of_nonneg_right h hd0.le]).trans hdim.1
  have hcap : (2*(S:ℝ))^2 ≤ K := by
    dsimp only [K]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [Nat.cast_nonneg (α:=ℝ) S]
  have hK : K≤(d:ℝ) := hcol.trans ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hraw : 625*(2*(S:ℝ))^2 ≤ (m d:ℝ) := (mul_le_mul_of_nonneg_left (hcap.trans hK) (by norm_num)).trans hr
  have hbase : 625*(2*(S:ℝ))^2/(m d:ℝ) ≤ K/d := by
    apply (div_le_div_iff₀ hm0 hd0).mpr
    calc _ = ((2*(S:ℝ))^2)*(625*d) := by ring
         _ ≤ K*(m d:ℝ) := mul_le_mul hcap hr (by positivity) (by dsimp [K]; positivity)
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hproper : ∀ t ∈ f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  have hsize (t) (ht : t ∈ f.support) : t.cost≤ S := retained_support_cost _ _ _ _ _ ht
  apply htail (m d) K f a P hdim.2.1 (sq_nonneg _) hcol (fun z hz => (hP z hz).2)
  intro r k _ _ _
  let Q (z : PairRecord f d (m d)) := P z ∧ rowRepeats z.2.2=r ∧ circleRepeats z.2.2=k
  let B := (d:ℝ)*2^(8*r+4*(k+3))
  have hQ (z) (hz : Q z) : cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=r ∧ circleRepeats z.2.2=k :=
    ⟨(hP z hz.1).1,hz.2⟩
  have hE := cell_exact_contact_energy hd hm hg (by dsimp [γ,aspect]; ring) f hproper hsize hV
    hraw hK a ha Q hQ
  have hprob := pow_le_pow_left₀ (by positivity : 0≤625*(2*(S:ℝ))^2/(m d:ℝ)) hbase r
  apply hE.trans (mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity : 0≤ B))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprob (by positivity)) (by positivity)

/-- A signed labeled placement passes this test exactly when neither
dimension-independent cutoff removes it. -/
def lowContacts {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  ¬(z.Separate ∧ 48≤ circleRepeats z.2.2) ∧
  ¬(cellsDisjoint z.2.2 ∧ 64≤ rowRepeats z.2.2+circleRepeats z.2.2)

/-- Actual capped-minus-short first-location difference on the surviving
nonbacktracking labeled tree pairs. -/
noncomputable def remainingJointContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ lowContacts z) v

/-- The operator error from both constant cutoffs, including all interference
between different signed tree pairs on the same Gaussian sample. -/
theorem calibrated_first_joint_contacts {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 2/(d:ℝ)^3 <
        ‖nonbacktrackingDifference ε f v - remainingJointContacts ε f v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^9) := by
  filter_upwards [calibrated_fixed_contact_sector hε hu hs fam,calibrated_fixed_joint_sector hε hu hs fam]
    with d hsep hjoint f
  let A := terminalAmplitude (d:=d) ε f
  let X (z : PairRecord f d (m d)) := z.Separate ∧ 48≤ circleRepeats z.2.2
  let Y (z : PairRecord f d (m d)) := cellsDisjoint z.2.2 ∧ 64≤ rowRepeats z.2.2+circleRepeats z.2.2
  let B := pairSector f A (fun z => terminalNonback z ∧ X z)
  let C := pairSector f A (fun z => (terminalNonback z ∧ ¬X z) ∧ Y z)
  have he (v) : nonbacktrackingDifference ε f v - remainingJointContacts ε f v = B v+C v := by
    rw [first_difference_eq_sector,remainingJointContacts]
    ext i j
    simp only [B,C,pairSector,Matrix.sub_apply,Matrix.add_apply,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hl : lowContacts z ↔ ¬X z ∧ ¬Y z := Iff.rfl
    simp only [hl]
    by_cases h : X z <;> by_cases h' : Y z <;> by_cases hn : terminalNonback z <;>
      by_cases hi : z.source=i ∧ z.target=j <;> simp [h,h',hn,hi,A]
  have hB := hsep A (fun z => terminalNonback z ∧ X z) (terminalAmplitude_sq ε f) (fun _ h => h.2)
  have hC := hjoint A (fun z => (terminalNonback z ∧ ¬X z) ∧ Y z) (terminalAmplitude_sq ε f) (fun _ h => h.2)
  have hsub : {v | 2/(d:ℝ)^3 < ‖nonbacktrackingDifference ε f v - remainingJointContacts ε f v‖} ⊆
      {v | 1/(d:ℝ)^3 < ‖B v‖} ∪ {v | 1/(d:ℝ)^3 < ‖C v‖} := by
    intro v hv
    by_contra h
    have hn : ¬(1/(d:ℝ)^3<‖B v‖ ∨ 1/(d:ℝ)^3<‖C v‖) := h
    have hle := (norm_add_le (B v) (C v)).trans
      (add_le_add (le_of_not_gt (not_or.mp hn).1) (le_of_not_gt (not_or.mp hn).2))
    rw [←he] at hle
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hle.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hB hC).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_cost_contact` -/

section

/-! # Summing the first row-identification cost against the tree distribution

The retained coefficients have a bounded second cost moment. For a single
shared row this moment pays the actual squared sum of the two tree costs,
removing the full polynomial cutoff from that row price. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance
open private cost_pair_energy from roadmap.critical_remainder_word_mass

theorem cell_one_row_contact_energy {d m S k : ℕ} {γ : ℝ} (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hproper : ∀ t∈f.support,Cactus.Proper t)
    (hs : ∀ t∈f.support,t.cost≤ S) (hV : orderedMass γ f ≤ 1)
    (hrows : 625*(2*(S:ℝ))^2≤(m:ℝ)) (hcols : (4*(S:ℝ)+1)^2≤(d:ℝ))
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop)
    (hP : ∀ z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=1 ∧ circleRepeats z.2.2=k) :
    (∫ v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      ((32:ℝ)*2^(8+4*(k+3)))*((d:ℝ)*(Real.exp 1)^2*(2500/m)*FiniteForcing.costMoment γ f*((4*(S:ℝ)+1)^2/d)^k) := by
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  let w (t : f.support) := p t*(t.val.cost:ℝ)^2
  let rho (t u : f.support) := orbitPrice t.val*orbitPrice u.val
  let C := (d:ℝ)*(Real.exp 1)^2*(625/m)*((4*(S:ℝ)+1)^2/d)^k
  have hr (t u) : 0< rho t u := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hp (t) : 0≤ p t := by dsimp [p]; positivity
  have hw (t) : 0≤ w t := mul_nonneg (hp t) (sq_nonneg _)
  have hC : 0≤ C := by dsimp [C]; positivity
  have ht t : ((t:f.support).val.cost:ℝ)≤ S := by exact_mod_cast hs _ t.property
  have hmass : (∑ t,p t)≤1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have hmoment : (∑ t,w t)=FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have single (t u : f.support) : (a t u)^2/rho t u*(∑ L,if P ⟨t,u,L⟩ then
      ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤ C*2*(w t*p u+p t*w u) := by
    have hraw := cost_pair_energy (q:=1) (k:=k) hd hm t.val u.val (ht t) (ht u) hrows hcols
      (fun L => P ⟨t,u,L⟩) (fun L h => ⟨(hP _ h).2.1.ge,(hP _ h).2.2.ge⟩)
    let Z (t : f.support) := (Cactus.encode t.val).toShape.hermiteNorm d * backtrackPowerFactor (Cactus.encode t.val) d m
    have hZ (t : f.support) : Z t=orbitPrice t.val*γ^t.val.cost := by
      dsimp only [Z]
      rw [encode_norm_mul_backtrackPower t.val hd hcal,orbitPrice,div_pow]
      ring
    have hn : (a t u)^2/rho t u*(Z t*Z u)≤ p t*p u := by
      rw [hZ,hZ]
      calc _ = (a t u)^2*(γ^t.val.cost*γ^u.val.cost) := by
             dsimp [rho]
             field_simp [(orbitPrice_pos t.val).ne',(orbitPrice_pos u.val).ne']
           _ ≤ _ := (mul_le_mul_of_nonneg_right (ha t u) (by positivity)).trans_eq (by dsimp [p]; ring)
    apply (mul_le_mul_of_nonneg_left hraw (div_nonneg (sq_nonneg _) (hr t u).le)).trans
    calc _ = (C*((t.val.cost:ℝ)+u.val.cost)^2)*((a t u)^2/rho t u*(Z t*Z u)) := by
                dsimp only [C,Z]; ring
         _ ≤ (C*((t.val.cost:ℝ)+u.val.cost)^2)*(p t*p u) :=
                mul_le_mul_of_nonneg_left hn (mul_nonneg hC (sq_nonneg _))
         _ = (C*(p t*p u))*((t.val.cost:ℝ)+u.val.cost)^2 := by ring
         _ ≤ (C*(p t*p u))*(2*((t.val.cost:ℝ)^2+(u.val.cost:ℝ)^2)) := by
                apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (mul_nonneg (hp t) (hp u)))
                nlinarith only [sq_nonneg ((t.val.cost:ℝ)-u.val.cost)]
         _ = _ := by dsimp only [w]; ring
  apply (pairSector_frobenius_le_weighted f a P (fun z => pairIndex z.2.2) rho hr _
    (fun z h => weight_eq_pairHermite z.2.2 (hP z h).1) (cell_contacts_orbit_sum_le_32 f hproper P hP)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun u _ => single t u))).trans
  have hsums : ∑ t,∑ u,C*2*(w t*p u+p t*w u) =
      C*2*((∑ t,w t)*(∑ t,p t)+(∑ t,p t)*(∑ t,w t)) := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    exact congrArg₂ (·+·) Finset.sum_comm Finset.sum_comm
  have hmp := mul_le_mul_of_nonneg_left hmass (Finset.sum_nonneg (s:=Finset.univ) fun t _ => hw t)
  have hpm := mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg (s:=Finset.univ) fun t _ => hw t)
  rw [hsums]
  apply (mul_le_mul_of_nonneg_left (add_le_add hmp hpm) (by positivity : 0≤ C*2)).trans_eq
  rw [hmoment]
  dsimp only [C]
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end
