import roadmap.critical_occupied

/-!
# Two Wick contractions on different rows of a first contact

Within the two-contraction field we order the marked cells by their sample rows.
These rows have residual degree six and can be read from the observed Hermite
array. Only the two marked columns need to be specified to reconstruct the
uncontracted array. For higher orders we bound the dimension cost of restoring
all erased row and unpinned column labels by one dimension factor per Wick pair.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private total_degree_resume paired_rows marked_local marked_mass from roadmap.critical_occupied
open private weighted_fourier_sum naturals from roadmap.critical_occupied_leading_energy
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

abbrev TwoMarks (d m : ℕ) := (Fin m × Fin d) × (Fin m × Fin d)

def distinctRowMarks (z : PairRecord f d m) (w : TwoMarks d m) : Prop :=
  w.1.1 < w.2.1 ∧ hasPairAt z w.1 ∧ hasPairAt z w.2

noncomputable def twoRowOccupiedIndex (z : PairRecord f d m) (w : TwoMarks d m)
    (s : Fin m) (c : Fin d) : Fin 5 :=
  if s=w.2.1 then singleOccupiedIndex z w.2 s c else singleOccupiedIndex z w.1 s c

private theorem two_degrees_six (z : PairRecord f d m) (w : TwoMarks d m) (hw : distinctRowMarks z w)
    (s : Fin m) : (∑c,(twoRowOccupiedIndex z w s c).val)=6 ↔ s=w.1.1 ∨ s=w.2.1 := by
  by_cases h : s=w.2.1
  · simp only [twoRowOccupiedIndex,h,ite_true,or_true,iff_true]
    exact (single_occupied_degree_six z w.2 hw.2.2 _).mpr rfl
  · simp only [twoRowOccupiedIndex,h,ite_false,or_false,single_occupied_degree_six z w.1 hw.2.1]

private theorem marks_of_same_index {z y : PairRecord f d m} {w v : TwoMarks d m}
    (hw : distinctRowMarks z w) (hv : distinctRowMarks y v)
    (he : twoRowOccupiedIndex z w=twoRowOccupiedIndex y v) :
    w.1.1=v.1.1 ∧ w.2.1=v.2.1 := by
  have H (s : Fin m) : s=w.1.1 ∨ s=w.2.1 ↔ s=v.1.1 ∨ s=v.2.1 := by
    rw [←two_degrees_six z w hw,←two_degrees_six y v hv,he]
  have hl := (H w.1.1).mp (Or.inl rfl)
  have hr := (H w.2.1).mp (Or.inr rfl)
  obtain hl|hl := hl <;> obtain hr|hr := hr
  · exact (hw.1.ne (hl.trans hr.symm)).elim
  · exact ⟨hl,hr⟩
  · exact (lt_asymm (hl ▸ hr ▸ hw.1) hv.1).elim
  · exact (hw.1.ne (hl.trans hr.symm)).elim

private theorem two_balance (z : PairRecord f d m) (w : TwoMarks d m) (hw : distinctRowMarks z w)
    (s : Fin m) (c : Fin d) :
    (twoRowOccupiedIndex z w s c).val + (if (s,c)=w.1 then 2 else 0) +
      (if (s,c)=w.2 then 2 else 0) = (occupiedLeadingIndex z s c).val := by
  by_cases h : s=w.2.1
  · have hn : (s,c)≠w.1 := fun he => hw.1.ne ((congrArg Prod.fst he).symm.trans h)
    rw [ite_eq_right hn,add_zero]
    simpa only [twoRowOccupiedIndex,ite_eq_left h] using total_degree_resume z w.2 hw.2.2 s c
  · have hn : (s,c)≠w.2 := fun he => h (congrArg Prod.fst he)
    simpa only [twoRowOccupiedIndex,h,ite_false,hn,add_zero] using total_degree_resume z w.1 hw.2.1 s c

/-- At fixed observed array and endpoints, two ordered marks on distinct rows cost
at most two free column labels in the orbit-weighted fiber. -/
theorem two_row_occupied_orbit_fiber (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : Fin m → Fin d → Fin 5) :
    let E := Finset.univ.filter (fun w : PairRecord f d m × TwoMarks d m =>
      ((P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ distinctRowMarks w.1 w.2) ∧ twoRowOccupiedIndex w.1 w.2=F)
    (∑w∈E,orbitPrice w.1.1.val*orbitPrice w.1.2.1.val) ≤ (d:ℝ)^2*((3:ℝ)^(8*h)*32*2^(4*(k+3))) := by
  intro E
  let ρ := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let N := (3:ℝ)^(8*h)*32*2^(4*(k+3))
  let col := fun w : PairRecord f d m × TwoMarks d m => (w.2.1.2,w.2.2.2)
  have hE {w} (hw : w∈E) := (Finset.mem_filter.mp hw).2
  have slice (c : Fin d × Fin d) : ∑w∈E.filter (fun w => col w=c),ρ w.1 ≤ N := by
    let D := E.filter (fun w => col w=c)
    by_cases hh : D.Nonempty
    · obtain ⟨y,hy⟩ := hh
      obtain ⟨hyE,hyc⟩ := Finset.mem_filter.mp hy
      let Y := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=occupiedLeadingIndex y.1)
      have same {w} (hw : w∈D) : w.2=y.2 := by
        obtain ⟨hwE,hwc⟩ := Finset.mem_filter.mp hw
        obtain ⟨hl,hr⟩ := marks_of_same_index (hE hwE).1.2 (hE hyE).1.2 ((hE hwE).2.trans (hE hyE).2.symm)
        have hc := hwc.trans hyc.symm
        exact Prod.ext (Prod.ext hl (congrArg (fun x : Fin d × Fin d => x.1) hc)) (Prod.ext hr (congrArg (fun x : Fin d × Fin d => x.2) hc))
      have hin : D.image Prod.fst⊆Y := by
        rintro _ hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        have hwE := (Finset.mem_filter.mp hw).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hE hwE).1.1,?_⟩
        funext s c
        apply Fin.ext
        rw [←two_balance w.1 w.2 (hE hwE).1.2 s c,←two_balance y.1 y.2 (hE hyE).1.2 s c,
          (hE hwE).2,(hE hyE).2,same hw]
      calc _ = ∑z∈D.image Prod.fst,ρ z := by
             rw [Finset.sum_image (fun w hw z hz he => Prod.ext he ((same hw).trans (same hz).symm))]
           _ ≤ ∑z∈Y,ρ z := Finset.sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
           _ ≤ _ := occupied_leading_orbit_fiber f hf P h k hp i j _
    · change (∑w∈D,ρ w.1)≤ N
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
      dsimp [N]; positivity
  change (∑w∈E,ρ w.1)≤(d:ℝ)^2*N
  rw [←Finset.sum_fiberwise E col]
  exact (Finset.sum_le_sum (fun c _ => slice c)).trans_eq (by simp [pow_two])


/-- Each marked cell contributes its one-pair Hermite coefficient. Every other
cell stays at its leading degree, including cells shared by the two trees. -/
theorem two_row_pair_product (z : PairRecord f d m) (w : TwoMarks d m) (hw : distinctRowMarks z w)
    (v : Fin m → Fin d → ℝ) :
    let G := fun p : Fin m × Fin d =>
      (sampleHermite d (occupiedLeadingIndex z p.1 p.2).val).eval (v p.1 p.2)
    let S := fun p : Fin m × Fin d => singlePairCoeff z p *
      (sampleHermite d ((occupiedLeadingIndex z p.1 p.2).val-2)).eval (v p.1 p.2)
    (singlePairCoeff z w.1*singlePairCoeff z w.2)*basis (naturals (twoRowOccupiedIndex z w)) v =
      S w.1*S w.2*∏p∈(Finset.univ.erase w.1).erase w.2,G p := by
  intro G S
  let B := fun p : Fin m × Fin d =>
    (sampleHermite d (twoRowOccupiedIndex z w p.1 p.2).val).eval (v p.1 p.2)
  have hn : w.2≠w.1 := fun he => hw.1.ne (congrArg Prod.fst he).symm
  have he : (∏p∈(Finset.univ.erase w.1).erase w.2,B p) = ∏p∈(Finset.univ.erase w.1).erase w.2,G p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp₂,hp₁⟩ := Finset.mem_erase.mp hp
    have hp₁' := (Finset.mem_erase.mp hp₁).1
    by_cases hr : p.1=w.2.1 <;> simp only [B,G,twoRowOccupiedIndex,hr,ite_true,ite_false,
      singleOccupiedIndex,Prod.mk.eta,ite_eq_right hp₁',ite_eq_right hp₂]
  change _*(∏s,∏c,B (s,c))=_
  rw [←Fintype.prod_prod_type (f:=B),←Finset.mul_prod_erase _ B (Finset.mem_univ w.1),
    ←Finset.mul_prod_erase _ B (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩),he]
  simp only [B,S,twoRowOccupiedIndex,ite_eq_right hw.1.ne,ite_true,singleOccupiedIndex,Prod.mk.eta]
  ring

/-- Sum of the terms with exactly two contracted pairs on distinct rows, with their signed amplitudes. -/
noncomputable def twoRowOccupiedSector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑w : PairRecord f d m × TwoMarks d m,
    if (P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ distinctRowMarks w.1 w.2 then
      (a w.1.1 w.1.2.1*(singlePairCoeff w.1 w.2.1*singlePairCoeff w.1 w.2.2))*
        basis (naturals (twoRowOccupiedIndex w.1 w.2)) v else 0

private theorem two_row_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) : IsPolyFn (fun v=>twoRowOccupiedSector f a P v i j) := by
  unfold twoRowOccupiedSector
  apply IsPolyFn.sum
  intro w _
  split_ifs
  · exact (basis_poly _).smul _
  · exact IsPolyFn.const _

private theorem two_marked_mass (z : PairRecord f d m) (w : TwoMarks d m)
    (hw : distinctRowMarks z w) :
    (singlePairCoeff z w.1*singlePairCoeff z w.2)^2 * mass (naturals (twoRowOccupiedIndex z w)) ≤
      256*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m) := by
  let W := fun q : Fin m × Fin d => weight d (singleOccupiedIndex z w.1 q.1 q.2).val
  let F := twoRowOccupiedIndex z w
  have same (q : Fin m × Fin d) (hq : q≠w.2) : F q.1 q.2=singleOccupiedIndex z w.1 q.1 q.2 := by
    by_cases h : q.1=w.2.1
    · have hn : q≠w.1 := fun he => hw.1.ne ((congrArg Prod.fst he).symm.trans h)
      simp only [F,twoRowOccupiedIndex,ite_eq_left h,singleOccupiedIndex,Prod.mk.eta,ite_eq_right hq,ite_eq_right hn]
    · simp [F,twoRowOccupiedIndex,h]
  have hn : w.2≠w.1 := fun he => hw.1.ne (congrArg Prod.fst he).symm
  have he : (∏ q∈Finset.univ.erase w.2,weight d (F q.1 q.2).val)=∏q∈Finset.univ.erase w.2,W q := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [same q (Finset.mem_erase.mp hq).1]
  have hpoint : (singlePairCoeff z w.2)^2*weight d (F w.2.1 w.2.2).val ≤16*W w.2 := by
    simpa only [F,W,twoRowOccupiedIndex,ite_true,singleOccupiedIndex,Prod.mk.eta,ite_true,ite_eq_right hn,singlePairCoeff,occupiedLeadingIndex] using
      marked_local d (leftF z w.2.1 w.2.2) (rightF z w.2.1 w.2.2) hw.2.2.1 hw.2.2.2
  have hlocal : (singlePairCoeff z w.2)^2*mass (naturals F) ≤ 16*mass (naturals (singleOccupiedIndex z w.1)) := by
    change _*(∏s,∏c,weight d (F s c).val)≤16*(∏s,∏c,W (s,c))
    rw [←Fintype.prod_prod_type (f:=fun q : Fin m × Fin d=>weight d (F q.1 q.2).val),
      ←Fintype.prod_prod_type (f:=W),←Finset.prod_erase_mul _ _ (Finset.mem_univ w.2),←Finset.prod_erase_mul _ W (Finset.mem_univ w.2),he]
    rw [mul_left_comm,mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left hpoint (Finset.prod_nonneg fun q _ => by dsimp [W,weight];positivity)
  have h₁ := mul_le_mul_of_nonneg_left hlocal (sq_nonneg (singlePairCoeff z w.1))
  have h₂ := mul_le_mul_of_nonneg_left (marked_mass z w.1 hw.2.1) (by norm_num : (0:ℝ)≤16)
  change _*mass (naturals F) ≤ _
  rw [mul_pow,mul_assoc]
  apply h₁.trans
  linarith only [h₂]

private theorem two_marks_card (z : PairRecord f d m) :
    (Finset.univ.filter (distinctRowMarks z)).card ≤ (8*rowRepeats z.2.2)^2 := by
  let T := Finset.univ.filter (hasPairAt z)
  have hs : Finset.univ.filter (distinctRowMarks z) ⊆ T ×ˢ T := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2⟩⟩
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_product,←sq]
  exact Nat.pow_le_pow_left (pair_cells_card_le z) _

private theorem two_marked_entry (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) (i j : Fin d) :
    (∫v,(twoRowOccupiedSector f a P v i j)^2 ∂gaussianSample d m) ≤
      ((d:ℝ)^2*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*((256*(8*h)^2)))*
      ∑z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
        ((a z.1 z.2.1)^2/(orbitPrice z.1.val*orbitPrice z.2.1.val))*(∫v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let A := fun z : PairRecord f d m => a z.1 z.2.1
  let ρ := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let W := fun z : PairRecord f d m => (A z)^2/ρ z*(∫v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hρ z : 0<ρ z := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  have hW z : 0≤ W z := mul_nonneg (div_nonneg (sq_nonneg _) (hρ _).le) (integral_nonneg fun _ => sq_nonneg _)
  let I := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j
  let E := Finset.univ.filter (fun w : PairRecord f d m × TwoMarks d m => I w.1 ∧ distinctRowMarks w.1 w.2)
  let B := (d:ℝ)^2*((3:ℝ)^(8*h)*32*2^(4*(k+3)))
  have hc F : (∑w∈E.filter (fun w=>twoRowOccupiedIndex w.1 w.2=F),ρ w.1) ≤ B := by
    simpa only [E,Finset.filter_filter] using two_row_occupied_orbit_fiber f hf P h k hp i j F
  have H := weighted_fourier_sum E (fun w=>twoRowOccupiedIndex w.1 w.2) (fun w=>A w.1*(singlePairCoeff w.1 w.2.1*singlePairCoeff w.1 w.2.2)) (fun w=>ρ w.1) (fun w=>hρ _) hc
  have hre v : twoRowOccupiedSector f a P v i j=∑w∈E,(A w.1*(singlePairCoeff w.1 w.2.1*singlePairCoeff w.1 w.2.2))*basis (naturals (twoRowOccupiedIndex w.1 w.2)) v := by simp only [twoRowOccupiedSector,E,I,A,Finset.sum_filter]
  simp_rw [hre]
  apply H.trans
  change B*_≤(B*(256*(8*(h:ℝ))^2))*(∑z,if I z then W z else 0)
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
  have hpt (w) (hw : w∈E) :
      ((A w.1*(singlePairCoeff w.1 w.2.1*singlePairCoeff w.1 w.2.2))^2/ρ w.1)*mass (naturals (twoRowOccupiedIndex w.1 w.2)) ≤ 256*W w.1 := by
    have hx := two_marked_mass w.1 w.2 (Finset.mem_filter.mp hw).2.2
    calc _ = ((A w.1)^2/ρ w.1)*(((singlePairCoeff w.1 w.2.1*singlePairCoeff w.1 w.2.2))^2*mass (naturals (twoRowOccupiedIndex w.1 w.2))) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hx (div_nonneg (sq_nonneg _) (hρ _).le)).trans_eq (by dsimp [W];ring)
  apply (Finset.sum_le_sum hpt).trans
  dsimp only [E]
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : I z
  · have hcard := two_marks_card z
    rw [(hp z hz.1).1] at hcard
    simp only [hz,true_and,ite_true]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (((Finset.univ.filter (distinctRowMarks z)).card:ℕ):ℝ)≤(8*h)^2 by exact_mod_cast hcard)
      (mul_nonneg (by norm_num) (hW z))).trans_eq (by dsimp only [W,A,ρ];ring)
  · simp only [hz,false_and,ite_false,Finset.sum_const_zero,mul_zero,le_refl]

private theorem two_marked_frobenius (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) :
    (∫v,frobInner (twoRowOccupiedSector f a P v) (twoRowOccupiedSector f a P v) ∂gaussianSample d m) ≤
      ((d:ℝ)^2*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*((256*(8*h)^2)))*
      (∑t,∑u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*
        ∑L,if P ⟨t,u,L⟩ then ∫v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let B := (d:ℝ)^2*((3:ℝ)^(8*h)*32*2^(4*(k+3)))*((256*(8*h)^2))
  let ρ := fun t u : f.support => orbitPrice t.val*orbitPrice u.val
  let A := twoRowOccupiedSector f a P
  let W := fun z : PairRecord f d m => ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hE : (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((two_row_poly f a P i j).pow 2).integrable))
    · intro i _
      exact integrable_finsetSum _ (fun j _ => ((two_row_poly f a P i j).pow 2).integrable)
  apply hE.le.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => two_marked_entry f hf a P h k hp i j))).trans_eq ?_)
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
  dsimp only [W,ρ]
  split_ifs <;> simp


open EllipsoidFitting.Graph.VerticalTailVariance
open private bins from roadmap.critical_occupied

private theorem two_bin_price (h k : ℕ) :
    (3:ℝ)^(8*(h+2))*32*2^(4*(k+1+3))*(1/(16*3^8):ℝ)^h*(1/256:ℝ)^k =
      (3^16*32*2^16)*(1/16:ℝ)^(h+k) := by
  rw [show 8*(h+2)=8*h+16 by omega,show 4*(k+1+3)=4*k+16 by omega,pow_add,pow_add, pow_add, pow_mul,pow_mul]
  calc _ = (3^16*32*2^16)*((3^8)*(1/(16*3^8)):ℝ)^h*((2^4)*(1/256):ℝ)^k := by rw [mul_pow,mul_pow]; ring
       _ = _ := by norm_num; ring

private theorem two_row_weighted_bin_budget {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → rowRepeats z.2.2=h+2 ∧ circleRepeats z.2.2=k+1) →
      ((3:ℝ)^(8*(h+2))*32*2^(4*(k+1+3)))*(∑ t,∑ u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*∑ L,
        if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d (m d) else 0) ≤
        C/(d:ℝ)^2 * (d:ℝ)^(-(5/3:ℝ)) * (1/16:ℝ)^(h+k) := by
  obtain ⟨A,hA,hpr⟩ := witness_pair_prices hε hu fam
  have ht (p : ℝ) (hp : 0< p) : Tendsto (fun d : ℕ => A*(d:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=A)).mul ((tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hA0 : 0≤ A := le_trans zero_le_one hA
  refine ⟨(3^16*32*2^16)*(625*9*8)*(300000000:ℝ)^2*A,by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,hpr,
    (ht _ (by norm_num : (0:ℝ)<5/3)).eventually_le_const (by norm_num : (0:ℝ)<1/(16*3^8)),
    (ht _ (by norm_num : (0:ℝ)<2/3)).eventually_le_const (by norm_num : (0:ℝ)<1/256)] with d
    ⟨hd,hm,hb,_,_,hM⟩ hsample hprice hAs hAc f h k a P ha hP
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m d := by exact_mod_cast hd.trans_le hm
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  let u := (1/(16*3^8):ℝ)^h*(1/256:ℝ)^k
  have hU : 0≤ u := by dsimp [u]; positivity
  have he := occupied_weighted_self_energy_of_price hd (hd.trans_le hm) (by dsimp [γ,aspect]; positivity : 0≤γ)
    (by dsimp [γ,aspect];ring) f a ha P hP
    (U:=625*9/((m d:ℝ)*d)*u*(A*(d:ℝ)^(-(5/3:ℝ)))) (fun t w => by
      let W := (t.val.cost:ℝ)*w.val.cost
      have ht : (t.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ t.property
      have hw : (w.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ w.property
      have hW : W≤(S:ℝ)^2 := by simpa only [W,pow_two] using mul_le_mul ht hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hW0 : 0≤ W := by dsimp [W]; positivity
      have h₁ : 625*W/(m d:ℝ)≤1/(16*3^8) := (show 625*W/(m d:ℝ)≤625*(2*(S:ℝ))^2/(m d:ℝ) by
          apply div_le_div_of_nonneg_right _ hm0.le; nlinarith only [hW,sq_nonneg (S:ℝ)]).trans (hprice.1.trans hAs)
      have h₂ : 9*W/(d:ℝ)≤1/256 := (show 9*W/(d:ℝ)≤(4*(S:ℝ)+1)^2/(d:ℝ) by
          apply div_le_div_of_nonneg_right _ hd0.le; nlinarith only [hW,sq_nonneg (S:ℝ),Nat.cast_nonneg (α:=ℝ) S]).trans (hprice.2.trans hAc)
      have hsqr : 625*W/(m d:ℝ) ≤ A*(d:ℝ)^(-(5/3:ℝ)) := (show 625*W/(m d:ℝ)≤625*(2*(S:ℝ))^2/(m d:ℝ) by
          apply div_le_div_of_nonneg_right _ hm0.le; nlinarith only [hW,sq_nonneg (S:ℝ)]).trans hprice.1
      have hx := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤625*W/(m d:ℝ)) h₁ h)
        (pow_le_pow_left₀ (by positivity : 0≤9*W/(d:ℝ)) h₂ k) (by positivity) (by positivity)
      calc _ = (625*W/(m d:ℝ))^h*(9*W/(d:ℝ))^k*(625*W/(m d:ℝ)*(9*W/(d:ℝ)))*(625*W/(m d:ℝ)) := by dsimp only [W]; rw [pow_succ,pow_succ,pow_succ]; ring
           _ ≤ u*(625*W/(m d:ℝ)*(9*W/(d:ℝ)))*(A*(d:ℝ)^(-(5/3:ℝ))) := mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) hsqr (by positivity) (by positivity)
           _ = _ := by dsimp only [W];ring)
  have hM' : M^2≤(300000000:ℝ)^2 := pow_le_pow_left₀ hM0 hM 2
  have hm' : 1/(m d:ℝ)≤8/(d:ℝ)^2 := (div_le_div_iff₀ hm0 (sq_pos_of_pos hd0)).mpr (by linarith only [hsample])
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤(3:ℝ)^(8*(h+2))*32*2^(4*(k+1+3)))).trans
  calc
    _ = ((3:ℝ)^(8*(h+2))*32*2^(4*(k+1+3))*(1/(16*3^8):ℝ)^h*(1/256:ℝ)^k)*(625*9)*(1/(m d:ℝ))*M^2*(A*(d:ℝ)^(-(5/3:ℝ))) := by
      dsimp only [u,M,γ];field_simp
    _ ≤ ((3^16*32*2^16)*(1/16:ℝ)^(h+k))*(625*9)*(8/(d:ℝ)^2)*(300000000:ℝ)^2*(A*(d:ℝ)^(-(5/3:ℝ))) := by rw [two_bin_price];gcongr
    _ = _ := by ring


/-- In a bin with at least two shared rows and one additional shared column,
two distinct contracted rows have energy of order at most `d^(-5/3)`.
The bound is geometric in the remaining repeat counts at full tree cost. -/
theorem calibrated_two_row_occupied_bin_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀z,P z → rowRepeats z.2.2=h+2 ∧ circleRepeats z.2.2=k+1) →
      (∫v,frobInner (twoRowOccupiedSector f a P v) (twoRowOccupiedSector f a P v) ∂gaussianSample d (m d))≤
        C*(d:ℝ)^(-(5/3:ℝ))*(1/4:ℝ)^(h+k) := by
  obtain ⟨C,hC,H⟩ := two_row_weighted_bin_budget hε hu hs fam
  refine ⟨65536*C,by positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d he ⟨hd,_,hc,_⟩ f h k a P ha hp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hterm := mul_le_mul_of_nonneg_left (he h k a P ha hp) (show 0≤(d:ℝ)^2*(256*(8*(h+2:ℕ))^2) by positivity)
  have hnat : h+2≤2*2^h := by have := h.lt_two_pow_self; omega
  have hreal : ((h:ℝ)+2)^2 ≤ 4*(4:ℝ)^(h+k) := by
    have hh : (h:ℝ)+2≤2*(2:ℝ)^h := by exact_mod_cast hnat
    calc _ ≤ (2*(2:ℝ)^h)^2 := pow_le_pow_left₀ (by positivity) hh 2
         _ = 4*(4:ℝ)^h := by rw [mul_pow,←pow_mul,Nat.mul_comm h 2,pow_mul];norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (Nat.le_add_right _ _)) (by norm_num)
  have hgeo := mul_le_mul_of_nonneg_right hreal (show 0≤(1/16:ℝ)^(h+k) by positivity)
  rw [mul_assoc,←mul_pow,show (4:ℝ)*(1/16)=1/4 by norm_num] at hgeo
  apply (two_marked_frobenius f (retained_support_proper _ _ _ _ hc) a P (h+2) (k+1) hp).trans
  apply le_trans ?_ (hterm.trans ?_)
  · apply le_of_eq;push_cast;ring
  · push_cast
    have H := mul_le_mul_of_nonneg_left hgeo (show 0≤16384*C*(d:ℝ)^(-(5/3:ℝ)) by positivity)
    convert H using 1 <;> field_simp <;> ring
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

private theorem two_marked_rows_repeat (z : PairRecord f d m) (w : TwoMarks d m) (hw : distinctRowMarks z w) :
    2 ≤ rowRepeats z.2.2 := by
  obtain ⟨hl,u,hu⟩ := paired_rows z w.1 hw.2.1
  obtain ⟨hr,v,hv⟩ := paired_rows z w.2 hw.2.2
  rw [rowRepeats_eq]
  apply Finset.one_lt_card.mpr
  refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu ▸ hl⟩,
    v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv ▸ hr⟩,?_⟩
  rintro rfl
  exact hw.1.ne (hu.symm.trans hv)

private theorem sum_two_marked_bins {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → 0< circleRepeats z.2.2)
    (v : Fin m → Fin d → ℝ) :
    twoRowOccupiedSector f a P v = ∑ w ∈ bins d m,twoRowOccupiedSector f a
      (fun z => P z ∧ rowRepeats z.2.2=w.1+2 ∧ circleRepeats z.2.2=w.2+1) v := by
  ext i j
  simp only [twoRowOccupiedSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let z := y.1
  by_cases h : (P z ∧ z.source=i ∧ z.target=j) ∧ distinctRowMarks z y.2
  · have hr := two_marked_rows_repeat z y.2 h.2
    have hk := hp z h.1.1
    let w : ℕ × ℕ := (rowRepeats z.2.2-2,circleRepeats z.2.2-1)
    have hw : w∈bins d m := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := rowRepeats_le_samples z; dsimp [w]; omega),
      Finset.mem_range.mpr (by have := circleRepeats_lt_dim z; dsimp [w]; omega)⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem w hw]
    · have hh : rowRepeats z.2.2=w.1+2 := by dsimp [w];omega
      have hk' : circleRepeats z.2.2=w.2+1 := by dsimp [w];omega
      exact (ite_eq_left ⟨⟨⟨h.1.1,hh,hk'⟩,h.1.2⟩,h.2⟩).symm
    · intro b _ hb
      apply ite_eq_right
      rintro ⟨⟨⟨_,ha,hb'⟩,_⟩,_⟩
      change rowRepeats z.2.2=b.1+2 at ha
      change circleRepeats z.2.2=b.2+1 at hb'
      exact hb (Prod.ext (by dsimp [w]; omega) (by dsimp [w]; omega))
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun w _ => by exact ite_eq_right (fun hz => h ⟨⟨hz.1.1.1,hz.1.2⟩,hz.2⟩)).symm

theorem calibrated_two_row_occupied_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → 0< circleRepeats z.2.2) →
      (∫v,frobInner (twoRowOccupiedSector f a P v) (twoRowOccupiedSector f a P v) ∂gaussianSample d (m d)) ≤
        C*(d:ℝ)^(-(5/3:ℝ)) := by
  obtain ⟨C,hC,hE⟩ := calibrated_two_row_occupied_bin_energy hε hu hs fam
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [hE] with d he f a P ha hp
  let T := bins d (m d)
  let Q w := fun z : PairRecord f d (m d) => P z ∧ rowRepeats z.2.2=Prod.fst w+2 ∧ circleRepeats z.2.2=Prod.snd w+1
  let A := fun w => twoRowOccupiedSector f a (Q w)
  let μ := gaussianSample d (m d)
  let X w v := frobInner (A w v) (A w v)
  have hI w : Integrable (X w) μ := by
    simp only [X,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((two_row_poly f a (Q w) i j).pow 2).integrable
  have hpt v : frobInner (twoRowOccupiedSector f a P v) (twoRowOccupiedSector f a P v) ≤
      4*∑w∈T,(geometric w)⁻¹*X w v := by
    simp only [sum_two_marked_bins f a P hp v]
    exact geometric_frobenius (m:=m d) (fun w=> A w v)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => frobInner_self_nonneg _)
    ((integrable_finsetSum T (fun w _ => (hI w).const_mul _)).const_mul 4) (ae_of_all _ hpt)).trans
  rw [integral_const_mul,integral_finsetSum T (fun w _ => (hI w).const_mul _)]
  simp_rw [integral_const_mul]
  have hterm (w : ℕ × ℕ) : (geometric w)⁻¹*(∫v,X w v ∂μ)≤ C*(d:ℝ)^(-(5/3:ℝ))*geometric w := by
    have H := he w.1 w.2 a (Q w) ha (fun z hz => hz.2)
    have hh : (1/4:ℝ)^(w.1+w.2)=(geometric w)^2 := by
      rw [geometric,←pow_mul,mul_comm, pow_mul];norm_num
    rw [hh] at H
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (geometric_pos w).le)).trans_eq (by field_simp [(geometric_pos w).ne'])
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hterm w)) (by norm_num : (0:ℝ)≤4)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geometric_sum d (m d)) (by positivity : 0≤ C*(d:ℝ)^(-(5/3:ℝ)))) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)


open private occupiedMask occupied_repeats from roadmap.critical_occupied
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- The distinct-row, exactly-two-pair field in the signed first-contact expansion,
with its original witness amplitudes. -/
noncomputable def firstTwoRowContractions (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  twoRowOccupiedSector f (terminalAmplitude (d:=d) ε f) occupiedMask v

/-- Even at radius `d^(-1/2)/L`, the whole two-row field has vanishing failure probability. -/
theorem calibrated_first_two_row_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ L : ℝ,0< L → gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ))/L < ‖firstTwoRowContractions ε f v‖}
        ≤ ENNReal.ofReal (C*L^2*(d:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨C,hC,hE⟩ := calibrated_two_row_occupied_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with d he hd f L hL
  let M := firstTwoRowContractions (d:=d) (m:=m d) ε f
  let μ := gaussianSample d (m d)
  let r := (d:ℝ)^(-(1/2:ℝ))/L
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : 0< r := div_pos (Real.rpow_pos_of_pos hd0 _) hL
  have hi : Integrable (fun v => frobInner (M v) (M v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((two_row_poly f _ _ i j).pow 2).integrable
  have h := (hi.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v => div_nonneg (frobInner_self_nonneg _) (sq_nonneg _))
    (s:={v | r<‖M v‖}) (fun v hv => by apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr; simpa only [one_mul] using
      (pow_le_pow_left₀ hr.le hv.le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at h
  apply h.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (he _ _ (terminalAmplitude_sq ε _) (fun z h=> (occupied_repeats z h).2)) (sq_nonneg _)).trans_eq ?_))
  apply (div_eq_iff (ne_of_gt (sq_pos_of_pos hr))).mpr
  dsimp only [r]
  rw [div_pow,←Real.rpow_mul_natCast hd0.le]
  have H : (d:ℝ)^(-(2/3:ℝ))*(d:ℝ)^((-(1/2:ℝ))*(2:ℕ))=(d:ℝ)^(-(5/3:ℝ)) := by rw [←Real.rpow_add hd0];norm_num
  rw [←H]
  field_simp


theorem calibrated_first_two_row_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0≤η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstTwoRowContractions ε f v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  obtain ⟨C,_,hE⟩ := calibrated_first_two_row_tail hε hu hs fam
  have ht : Tendsto (fun d : ℕ => C*L^2*(d:ℝ)^(-(2/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C*L^2)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have H := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H (.of_forall fun _=>zero_le)
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with d he hd
  apply (measure_mono _).trans (he L hL)
  intro v hv
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hpow := Real.rpow_le_rpow_of_exponent_le hd1 (le_add_of_nonneg_right hη : -(1/2:ℝ)≤-(1/2:ℝ)+η)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow hL.le) (lt_of_not_ge hv)


/-! ## Missing row and column labels at arbitrary contraction order -/

open private placed_row_degree from roadmap.critical_nonback_cell_lift

/-- Used sample rows invisible in the remaining Hermite array. -/
noncomputable def hiddenOccupiedRows (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) : Finset (Fin m) :=
  z.2.2.sampleLabels.filter fun s => ∀c, remainingOccupiedIndex z K s c=0

/-- A fully erased sample row consumes four Wick pairs. -/
theorem occupied_hidden_row_pair_count (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {s : Fin m} (hs : s∈hiddenOccupiedRows z K) :
    (∑c,K s c)=4 := by
  obtain ⟨hused,hzero⟩ := Finset.mem_filter.mp hs
  have hrow : (s∈Set.range z.2.2.leftSquare) ∨ (s∈Set.range z.2.2.rightSquare) := by
    simpa only [PairLabeling.sampleLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hused
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => occupied_cell_balance z hK s c)
  simp only [hzero,Fin.val_zero,zero_add,←Finset.mul_sum,occupiedLeadingIndex,Finset.sum_add_distrib] at he
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (hK s c).1)
  have hr := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (hK s c).2)
  rw [show (∑c,(leftF z s c).val)=_ from placed_row_degree ..] at he hl
  rw [show (∑c,(rightF z s c).val)=_ from placed_row_degree ..] at he hr
  rcases hrow with H|H <;> split_ifs at * <;> omega

theorem occupied_hidden_rows_count (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) :
    4*(hiddenOccupiedRows z K).card ≤ wickPairCount K := by
  let S := hiddenOccupiedRows z K
  calc
    _ = ∑s∈S,4 := by simp [S,Nat.mul_comm]
    _ = ∑s∈S,∑c,K s c := Finset.sum_congr rfl (fun s hs => (occupied_hidden_row_pair_count z hK hs).symm)
    _ ≤ ∑s,∑c,K s c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- A fresh erased row allows at most `m` labels and a fresh erased column at
most `d`. With `m ≤ d²`, the corresponding dimension exponent is bounded by
the number of contracted Wick pairs. -/
theorem occupied_hidden_label_exponent (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) :
    2*(hiddenOccupiedRows z K).card+(hiddenUnpinnedColumns z K).card ≤ wickPairCount K := by
  have hr := occupied_hidden_rows_count z hK
  have hc := occupied_hidden_unpinned_column_count_le_pairs_add_one z hK
  omega

theorem occupied_hidden_label_choices (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (hd : 0< d) (hm : m≤ d^2) :
    m^(hiddenOccupiedRows z K).card*d^(hiddenUnpinnedColumns z K).card ≤ d^wickPairCount K := by
  calc _ ≤ (d^2)^(hiddenOccupiedRows z K).card*d^(hiddenUnpinnedColumns z K).card :=
         Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
       _ = d^(2*(hiddenOccupiedRows z K).card+(hiddenUnpinnedColumns z K).card) := by rw [←pow_mul,←pow_add]
       _ ≤ _ := Nat.pow_le_pow_right hd (occupied_hidden_label_exponent z hK)

end EllipsoidFitting.Roadmap.FirstFluctuation
