import roadmap.critical_occupied
import roadmap.critical_occupied_leading_energy
import roadmap.critical_nonback_geometry_contracted
import roadmap.critical_glue_kernel_cost_energy
import roadmap.critical_remainder_random_rows
import roadmap.critical_glue_row_structure_average
import roadmap.critical_glue_full_sum
import roadmap.critical_glue_full_operator

/-!
# Critical single column diagonal sum

This module collects the following parts, each in its own section:

- `critical_occupied_higher_contractions`: The signed occupied field with at least two pair contractions
- `critical_single_column_diagonal`: Conditional degree two at a repeated external column
- `critical_single_column_diagonal_blocks`: Reconstructing the diagonal sector from one-column endpoint blocks
- `critical_single_column_diagonal_sum`: Summing repeated-endpoint diagonal estimates through full tree cost
-/

/-! ## `critical_occupied_higher_contractions` -/

section

/-! # The signed occupied field with at least two pair contractions

Two different marked cells each supply at least one pair. At a single
marked cell only the constant term of the degree-two times degree-two
product supplies two pairs. Both contributions keep the original signs. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private naturals from roadmap.critical_occupied_leading_energy
open private occupiedMask occupied_repeats from roadmap.critical_occupied
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def upperAt (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) (p : Fin m × Fin d) : ℝ :=
  (sampleHermite d (occupiedLeadingIndex z p.1 p.2).val).eval (v p.1 p.2)

private noncomputable def doubleCell (d : ℕ) (a b : Fin 3) : ℝ :=
  if a=2 ∧ b=2 then 2*(1/(d:ℝ))^2 else 0

private theorem split_contracted_cell (d : ℕ) (a b : Fin 3) (x : ℝ) :
    contractedCell d a b x = ((a.val:ℝ)*b.val/d)*(sampleHermite d (a.val+b.val-2)).eval x + doubleCell d a b := by
  fin_cases a <;> fin_cases b <;> norm_num [contractedCell,doubleCell,sampleHermite] <;> ring <;> simp

/-- The exact higher contraction coefficient of one labeled pair of records. -/
noncomputable def higherOccupiedWeight (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∑J∈(Finset.univ : Finset (Finset (Fin m × Fin d))).filter (fun J => 2≤ J.card),
    (∏p∈J,contractedCell d (leftF z p.1 p.2) (rightF z p.1 p.2) (v p.1 p.2))*
      ∏p∈Jᶜ,upperAt z v p) +
    ∑p : Fin m × Fin d,doubleCell d (leftF z p.1 p.2) (rightF z p.1 p.2) * ∏q∈Finset.univ.erase p,upperAt z v q

private theorem split_nonempty {α : Type*} [Fintype α] [DecidableEq α] (g : Finset α → ℝ) :
    (∑J∈Finset.univ.erase ∅,g J)=(∑p,g {p})+
      ∑J∈(Finset.univ : Finset (Finset α)).filter (fun J=>2≤ J.card),g J := by
  let D := (Finset.univ : Finset (Finset α)).erase ∅
  have h₁ : D.filter (fun J=>J.card=1)=Finset.univ.image (fun p : α=>({p}:Finset α)) := by
    ext J
    simp only [D,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_image,true_and,Finset.card_eq_one]
    constructor
    · rintro ⟨_,p,rfl⟩;exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩;exact ⟨Finset.singleton_ne_empty _,p,rfl⟩
  have h₂ : D.filter (fun J=>¬J.card=1)=Finset.univ.filter (fun J : Finset α=>2≤ J.card) := by
    ext J
    simp only [D,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    have he := (not_congr (Finset.card_eq_zero (s:=J)))
    constructor
    · rintro ⟨hn,hc⟩
      have := he.mpr hn
      omega
    · intro h
      exact ⟨he.mp (by omega),by omega⟩
  change (∑J∈D,g J)=_
  rw [←Finset.sum_filter_add_sum_filter_not D (fun J=>J.card=1),h₁,h₂,Finset.sum_image]
  exact fun _ _ _ _ h=>Finset.singleton_injective h

private theorem single_pair_product (z : PairRecord f d m) (p : Fin m × Fin d) (v : Fin m → Fin d → ℝ) :
    singlePairCoeff z p*basis (naturals (singleOccupiedIndex z p)) v =
      (singlePairCoeff z p*(sampleHermite d ((occupiedLeadingIndex z p.1 p.2).val-2)).eval (v p.1 p.2))*
      ∏q∈Finset.univ.erase p,upperAt z v q := by
  let V := fun q : Fin m × Fin d => (sampleHermite d (singleOccupiedIndex z p q.1 q.2).val).eval (v q.1 q.2)
  have hprod : (∏q∈Finset.univ.erase p,V q)=∏q∈Finset.univ.erase p,upperAt z v q := by
    apply Finset.prod_congr rfl;intro q hq
    simp [V,upperAt,singleOccupiedIndex,(Finset.mem_erase.mp hq).1]
  change _*(∏s,∏c,V (s,c))=_
  rw [←Fintype.prod_prod_type (f:=V),←Finset.mul_prod_erase _ V (Finset.mem_univ p),hprod,←mul_assoc]
  simp [V,singleOccupiedIndex]

private theorem coeff_zero (z : PairRecord f d m) (p : Fin m × Fin d) (h : ¬hasPairAt z p) : singlePairCoeff z p=0 := by
  by_cases ha : leftF z p.1 p.2=0
  · simp [singlePairCoeff,ha]
  · have hb : rightF z p.1 p.2=0 := by by_contra hh;exact h ⟨ha,hh⟩
    simp [singlePairCoeff,hb]

theorem occupied_higher_weight_split (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) :
    occupiedContractedWeight z v = higherOccupiedWeight z v+
       ∑p : Fin m × Fin d,if hasPairAt z p then singlePairCoeff z p*basis (naturals (singleOccupiedIndex z p)) v else 0 := by
  unfold occupiedContractedWeight higherOccupiedWeight
  rw [split_nonempty]
  simp only [Finset.prod_singleton,Finset.compl_singleton]
  let U := upperAt z v
  let X := fun p : Fin m × Fin d=> ∏q∈Finset.univ.erase p,U q
  let G := fun J : Finset (Fin m × Fin d) =>
    (∏p∈J,contractedCell d (leftF z p.1 p.2) (rightF z p.1 p.2) (v p.1 p.2))*∏p∈Jᶜ,U p
  change (∑p : Fin m × Fin d,contractedCell d _ _ _*X p)+(∑J∈Finset.univ.filter (fun J=>2≤ J.card),G J)=
    ((∑J∈Finset.univ.filter (fun J=>2≤ J.card),G J)+_) + _
  conv_rhs => rw [add_assoc]
  rw [add_comm (∑_p : Fin m × Fin d,_),add_right_inj,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [split_contracted_cell,add_mul,add_comm]
  congr 1
  by_cases h : hasPairAt z p
  · rw [ite_eq_left h,single_pair_product];rfl
  · rw [ite_eq_right h]
    change (singlePairCoeff z p*_)*_=0
    rw [coeff_zero z p h,zero_mul,zero_mul]

noncomputable def firstHigherOccupiedContractions {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑z : PairRecord f d m, if occupiedMask z ∧ z.source=i ∧ z.target=j then
    terminalAmplitude (d:=d) ε f z.1 z.2.1 * higherOccupiedWeight z v else 0

theorem first_occupied_sub_higher (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstOccupiedContractions ε f v-firstHigherOccupiedContractions ε f v =
      singleOccupiedSector f (terminalAmplitude (d:=d) ε f) occupiedMask v := by
  ext i j
  simp only [firstOccupiedContractions,firstHigherOccupiedContractions,Matrix.sub_apply,←Finset.sum_sub_distrib,
    singleOccupiedSector,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : occupiedMask z ∧ z.source=i ∧ z.target=j
  · simp only [h,ite_true,true_and,occupied_higher_weight_split,mul_add,add_sub_cancel_left,Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [h]

theorem calibrated_single_occupied_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀r : ℝ,0< r → gaussianSample d (m d) {v | r<‖firstOccupiedContractions ε f v-firstHigherOccupiedContractions ε f v‖} ≤
        ENNReal.ofReal (C/((d:ℝ)*r^2)) := by
  obtain ⟨C,hC,hE⟩ := calibrated_single_occupied_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hE] with d he f r hr
  let M := singleOccupiedSector (d:=d) (m:=m d) f (terminalAmplitude (d:=d) ε f) occupiedMask
  let μ := gaussianSample d (m d)
  have hi : Integrable (fun v => frobInner (M v) (M v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((single_occupied_poly f _ _ i j).pow 2).integrable
  have h := (hi.div_const (r^2)).measure_le_integral (Eventually.of_forall fun v => div_nonneg (frobInner_self_nonneg _) (sq_nonneg _))
    (s:={v | r<‖M v‖}) (fun v hv => by apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr; simpa only [one_mul] using
      (pow_le_pow_left₀ hr.le hv.le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at h
  simp_rw [first_occupied_sub_higher]
  exact h.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (he _ _ (terminalAmplitude_sq ε _) occupied_repeats) (sq_nonneg _)).trans_eq (div_div ..)))

theorem calibrated_first_higher_occupied_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstContactFields ε f v 1-firstHigherOccupiedContractions ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  let f := fun d=>retainedWith ε b (witness hε hu).size d
  let r := fun d : ℕ=>(d:ℝ)^(-(1/2:ℝ)+η)
  have hL' : 0<2*L := by positivity
  have htop := calibrated_first_occupied_contracted_good hε hu hs fam hη hL'
  have hsingle : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖firstOccupiedContractions ε (f d) v-firstHigherOccupiedContractions ε (f d) v‖≤ r d/(2*L)) := by
    obtain ⟨C,hC,hE⟩ := calibrated_single_occupied_error hε hu hs fam
    have ht : Tendsto (fun d : ℕ=>C*(2*L)^2/(d:ℝ)^(2*η)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0<2*η)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have he := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _=>zero_le)
    filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with d htail hd
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    have hr : 0< r d := Real.rpow_pos_of_pos hd0 _
    simp only [not_le]
    apply (htail (r d/(2*L)) (div_pos hr hL')).trans
    apply ENNReal.ofReal_le_ofReal
    have hrd : (d:ℝ)*(r d)^2=(d:ℝ)^(2*η) := by
      dsimp only [r]
      rw [←Real.rpow_mul_natCast hd0.le]
      calc _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^((-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_one]
           _ = _ := by rw [←Real.rpow_add hd0];congr 1;push_cast;ring
    rw [←hrd,div_pow]
    exact le_of_eq (by field_simp)
  apply (htop.and hsingle).mono
  filter_upwards with d v hv
  change ‖firstContactFields ε (f d) v 1-firstHigherOccupiedContractions ε (f d) v‖ ≤ r d/L
  rw [←sub_add_sub_cancel (firstContactFields ε (f d) v 1) (firstOccupiedContractions ε (f d) v) (firstHigherOccupiedContractions ε (f d) v)]
  exact ((norm_add_le _ _).trans (add_le_add hv.1 hv.2)).trans_eq (by change r d/(2*L)+r d/(2*L)=r d/L;ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_diagonal` -/

section

/-! # Conditional degree two at a repeated external column

If the two external columns coincide, each constituent contributes one
Hermite degree at the same external label. On a block containing no other
used label, the entire signed entry is a quadratic chaos in the fresh
sample, and each endpoint in the block has the same conditional law. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative GaussianMehler GaussianPolynomialEnergy
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private single_column from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (labels_iff)
open private permute_label from roadmap.critical_glue_fiber_unit_tail
open private columnAction perm_mem swap_ne_outside from roadmap.critical_glue_block_projection
open private permute integral_permute from roadmap.critical_remainder_random_rows
open private pairSector_poly from roadmap.critical_nonback_geometry
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def diagColumnClean (I : Finset (Fin d)) (z : PairRecord f d m) : Prop :=
  z.source∈I ∧ ∀ c∈z.2.2.coordinateLabels,c∈I → c=z.source

private def onPanel (I : Finset (Fin d)) (F : FourierIndex d m) : FourierIndex d m :=
  fun s c => if c∈I then F s c else 0

private theorem split_on_panel (I : Finset (Fin d)) (F : FourierIndex d m) (v y : Fin m → Fin d → ℝ) :
    coordinateHermite F (refreshGlueColumns I v y) =
      coordinateHermite (onPanel Iᶜ F) v * coordinateHermite (onPanel I F) y := by
  simp only [coordinateHermite,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun c _ => ?_
  by_cases h : c∈I <;> simp [onPanel,refreshGlueColumns,h]

theorem diagonal_panel_degree (I : Finset (Fin d)) (z : PairRecord f d m)
    (hI : diagColumnClean I z) (hd : cellsDisjoint z.2.2) (he : z.source=z.target) :
    indexDegree (onPanel I (pairIndex z.2.2))=2 := by
  have hac (c : Fin d) : colDegree (pairIndex z.2.2) c =
      colDegree (leftIndex z.2.2) c+colDegree (rightIndex z.2.2) c := by
    simp only [colDegree,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases hd r c with hl|hr
    · simp [pairIndex,hl]
    · by_cases hl : leftIndex z.2.2 r c=0 <;> simp [pairIndex,hl,hr]
  have hc : colDegree (pairIndex z.2.2) z.source=2 := by
    rw [hac,leftIndex,rightIndex,single_column,single_column]
    have hl : z.source∈Set.range z.2.2.leftCircle := Set.mem_range_self _
    have hr : z.source∈Set.range z.2.2.rightCircle := he ▸ Set.mem_range_self _
    simp only [hl,hr,ite_true]
    rw [ite_eq_left (Or.inl True.intro),ite_eq_left (Or.inr he)]
  rw [indexDegree,Finset.sum_comm]
  apply (Finset.sum_eq_single z.source ?_ (by simp)).trans
  · simpa only [onPanel,hI.1,ite_true,colDegree] using hc
  intro c _ hne
  by_cases h : c∈I
  · have hout : c∉z.2.2.coordinateLabels := fun hmem => hne (hI.2 c hmem h)
    have hh := not_or.mp (fun h => hout ((labels_iff z c).mpr h))
    simp only [onPanel,h,ite_true]
    change colDegree _ c=0
    rw [hac,leftIndex,rightIndex,single_column,single_column,ite_eq_right hh.1,ite_eq_right hh.2]
  · simp [onPanel,h]

/-- All entries of the clean signed field are homogeneous of degree two in
the refreshed columns, with the exterior sample fixed. -/
theorem diagonal_panel_homogeneous (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀ z,P z → cellsDisjoint z.2.2 ∧ z.source=z.target)
    (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) :
    HomogeneousMatrix 2 (fun y => pairSector f a (fun z => P z ∧ diagColumnClean I z) (refreshGlueColumns I v y)) := by
  let F := fun z : PairRecord f d m => pairIndex z.2.2
  let c := fun z : PairRecord f d m => a z.1 z.2.1*coordinateHermite (onPanel Iᶜ (F z)) v
  let Q := fun (z : PairRecord f d m) (i j : Fin d) => (P z ∧ diagColumnClean I z) ∧ z.source=i ∧ z.target=j
  obtain ⟨W,hW,he⟩ := homogeneous_of_entries (fun z => onPanel I (F z)) c Q
    (fun z _ _ hz => diagonal_panel_degree I z hz.1.2 (hp z hz.1.1).1 (hp z hz.1.1).2)
  refine ⟨W,hW,fun y i j => ?_⟩
  rw [←he]
  unfold pairSector
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Q z i j
  · rw [ite_eq_left h,ite_eq_left h,weight_eq_pairHermite _ (hp z h.1.1).1,split_on_panel I]
    exact (mul_assoc ..).symm
  · rw [ite_eq_right h,ite_eq_right h]

private theorem diag_swap_clean (I : Finset (Fin d)) {i j : Fin d} (hi : i∈I) (hj : j∈I)
    (z : PairRecord f d m) : diagColumnClean I (permuteColumns (Equiv.swap i j) z) ↔ diagColumnClean I z := by
  let e := Equiv.swap i j
  have he : ∀c,c∉I → e c=c := swap_ne_outside hi hj
  have hmem (c) : e c∈I ↔ c∈I := perm_mem I e he c
  change (e z.source∈I ∧ _) ↔ _
  rw [hmem]
  apply and_congr Iff.rfl
  constructor
  · intro h c hc hI
    exact e.injective (h (e c) ((permute_label e z c).mpr hc) ((hmem c).mpr hI))
  · intro h c hc hI
    obtain ⟨x,rfl⟩ := e.surjective c
    exact congrArg e (h x ((permute_label e z x).mp hc) ((hmem x).mp hI))

private theorem diag_panel_swap (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : columnInvariant P) (I : Finset (Fin d))
    (v y : Fin m → Fin d → ℝ) {i j : Fin d} (hi : i∈I) (hj : j∈I) :
    let A := pairSector f a (fun z => P z ∧ diagColumnClean I z)
    A (refreshGlueColumns I v (permute (Equiv.swap i j) y)) i i = A (refreshGlueColumns I v y) j j := by
  intro A
  let e := Equiv.swap i j
  have he : ∀c,c∉I → e c=c := swap_ne_outside hi hj
  have hv : refreshGlueColumns I v (permute e y) = permute e (refreshGlueColumns I v y) := by
    funext s c
    by_cases h : c∈I
    · simp only [permute,refreshGlueColumns,h,(perm_mem I e he c).mpr h,ite_true]
    · simp only [permute,refreshGlueColumns,h,he c h,ite_false]
  change A (refreshGlueColumns I v (permute e y)) i i=_
  rw [hv]
  unfold A pairSector
  apply Fintype.sum_equiv (columnAction e)
  intro z
  let w := refreshGlueColumns I v y
  have hb : (P (columnAction e z) ∧ diagColumnClean I (columnAction e z)) ↔ P z ∧ diagColumnClean I z :=
    and_congr (hp e z) (diag_swap_clean I hi hj z)
  have hi' : e i=j := Equiv.swap_apply_left _ _
  have hsrc : (columnAction e z).source=j ↔ z.source=i := by change e z.source=j ↔ _; rw [←hi',e.injective.eq_iff]
  have htgt : (columnAction e z).target=j ↔ z.target=i := by change e z.target=j ↔ _; rw [←hi',e.injective.eq_iff]
  simp only [hb,hsrc,htgt]
  split_ifs <;> rfl

private theorem poly_sup_pow_integrable (I : Finset (Fin d)) (hI : I.Nonempty)
    (X : Fin d → (Fin m → Fin d → ℝ) → ℝ) (hX : ∀i,IsPolyFn (X i)) (t : ℕ) :
    Integrable (fun y => (I.sup' hI (fun i => (X i y)^2))^t) (gaussianSample d m) := by
  have hm := (Continuous.finset_sup'_apply hI (fun i _ => (hX i).continuous.pow 2)).pow t
  apply (integrable_finsetSum I (fun i _ => (((hX i).pow 2).pow t).integrable)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro y
  obtain ⟨i,hi,he⟩ := I.exists_mem_eq_sup' hI (fun i => (X i y)^2)
  simp only [Pi.pow_apply]
  rw [he,Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  exact Finset.single_le_sum (fun i _ => pow_nonneg (sq_nonneg (X i y)) t) hi

private theorem homogeneous_diag_max (hd : 0< d) (A : (Fin m → Fin d → ℝ) → Mat d) (hA : HomogeneousMatrix 2 A)
    (I : Finset (Fin d)) (i : Fin d) (hi : i∈I) (q : ℕ) (hq : 0< q) {B : ℝ} (hB : 0≤ B) (hcard : (I.card:ℝ)≤ B^q)
    (hcommon : ∀j∈I,(∫y,(A y j j)^2 ∂gaussianSample d m)=∫y,(A y i i)^2 ∂gaussianSample d m) :
    (∫y,I.sup' ⟨i,hi⟩ (fun j => (A y j j)^2) ∂gaussianSample d m) ≤
      (8*(q:ℝ))^2*B*(∫y,(A y i i)^2 ∂gaussianSample d m) := by
  obtain ⟨P,hP,he⟩ := hA
  let μ := gaussianSample d m
  let X := fun j (y : Fin m → Fin d → ℝ) => (A y j j)^2
  let M := fun y => I.sup' ⟨i,hi⟩ (fun j => X j y)
  let c := (8*(q:ℝ))^2
  let E := ∫y,X i y ∂μ
  have hE : 0≤ E := integral_nonneg fun _ => sq_nonneg _
  have hpoly j : IsPolyFn (fun y => A y j j) := ⟨P (j,j),fun v => he v j j⟩
  have hM y : 0≤ M y := (sq_nonneg _).trans (Finset.le_sup' (fun j => X j y) hi)
  have hMi : Integrable M μ := by simpa only [pow_one] using poly_sup_pow_integrable I ⟨i,hi⟩ (fun j y => A y j j) hpoly 1
  have hMiq : Integrable (fun y => (M y)^q) μ := poly_sup_pow_integrable I ⟨i,hi⟩ (fun j y => A y j j) hpoly q
  have hqmoment j (hj : j∈I) : (∫y,(X j y)^q ∂μ)≤(c*E)^q := by
    let Q := fun _ : Unit => P (j,j)
    have h := homogeneous_sample_moment hd 2 q Q (fun _ => hP (j,j))
    have hev y : MvPolynomial.eval (fun x => y x.1 x.2) (hilbertEnergyPolynomial Q) = X j y := by
      simp [hilbertEnergyPolynomial,Q,X,he]
    simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,hev] at h
    exact h.trans_eq (congrArg (fun x => (c*x)^q) (hcommon j hj))
  apply le_of_not_gt
  intro hn
  have hsmall := pow_lt_pow_left₀ hn (mul_nonneg (mul_nonneg (sq_nonneg _) hB) hE) hq.ne'
  apply hsmall.not_ge
  change (∫y,M y ∂μ)^q ≤ (c*B*E)^q
  have hj : (∫y,M y ∂μ)^q ≤ ∫y,(M y)^q ∂μ :=
    (convexOn_pow q).map_integral_le (by fun_prop) isClosed_Ici (.of_forall hM) hMi hMiq
  apply hj.trans
  have hsum := integrable_finsetSum I (fun j _ => (((hpoly j).pow 2).pow q).integrable)
  apply (integral_mono hMiq hsum (fun y => by
    obtain ⟨j,hj,heq⟩ := I.exists_mem_eq_sup' ⟨i,hi⟩ (fun j => X j y)
    change (I.sup' ⟨i,hi⟩ (fun j => X j y))^q≤_
    rw [heq]
    exact Finset.single_le_sum (fun j _ => pow_nonneg (sq_nonneg (A y j j)) q) hj)).trans
  rw [integral_finsetSum I (fun j _ => (((hpoly j).pow 2).pow q).integrable)]
  apply (Finset.sum_le_sum hqmoment).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (mul_nonneg (sq_nonneg _) hE) _)).trans_eq
    (by rw [←mul_pow]; congr 1; ring)

/-- The maximum squared diagonal entry on a reserved column block costs
only a fixed quadratic-chaos moment and an arbitrary dimension slack. -/
theorem diag_column_clean_max (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hcol : columnInvariant P) (hP : ∀z,P z → cellsDisjoint z.2.2 ∧ z.source=z.target)
    (I : Finset (Fin d)) (i : Fin d) (hi : i∈I) (q : ℕ) (hq : 0< q) {δ : ℝ} (hδ : 1≤δ*(q:ℝ)) :
    let A := pairSector f a (fun z => P z ∧ diagColumnClean I z)
    (∫v,I.sup' ⟨i,hi⟩ (fun j => (A v j j)^2) ∂gaussianSample d m) ≤
      2*(8*(q:ℝ))^2*(d:ℝ)^δ*(∫v,(A v i i)^2 ∂gaussianSample d m) := by
  intro A
  let μ := gaussianSample d m
  let M := fun v => I.sup' ⟨i,hi⟩ (fun j => (A v j j)^2)
  let X := fun v => (A v i i)^2
  let C := (8*(q:ℝ))^2*(d:ℝ)^δ
  have hC : 0≤ C := by dsimp [C]; positivity
  have hX : Integrable X μ := ((pairSector_poly f a _ i i).pow 2).integrable
  have hx : 0 ≤ ∫v,X v ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hM : Integrable M μ := by
    simpa only [pow_one] using poly_sup_pow_integrable I ⟨i,hi⟩ (fun j v => A v j j) (fun j => pairSector_poly f a _ j j) 1
  let refresh := refreshGlueColumns (m:=m) I
  let H := measurePreserving_refreshGlueColumns (m:=m) I
  have hrefresh (F : (Fin m → Fin d → ℝ) → ℝ) (hF : Integrable F μ) :
      (∫v,∫y,F (refresh v y) ∂μ ∂μ)=∫v,F v ∂μ := by
    symm
    calc _ = ∫z,F (Function.uncurry (refreshGlueColumns I) z) ∂μ.prod μ := by
              change (∫v,F v ∂gaussianSample d m)=_
              rw [←H.map_eq,integral_map H.measurable.aemeasurable (by simpa only [H.map_eq] using hF.aestronglyMeasurable)]
         _ = _ := integral_prod _ (H.integrable_comp_of_integrable hF)
  have hcard : (I.card:ℝ)≤((d:ℝ)^δ)^q := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    apply (show (I.card:ℝ)≤ d by exact_mod_cast I.card_le_univ.trans_eq (Fintype.card_fin d)).trans
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hδ)
  have hn v : (∫y,M (refresh v y) ∂μ)≤ C*(∫y,X (refresh v y) ∂μ) := by
    apply homogeneous_diag_max hd _ (diagonal_panel_homogeneous f a P hP I v) I i hi q hq (Real.rpow_nonneg (Nat.cast_nonneg d) _) hcard
    intro j hj
    have ht := integral_permute (Equiv.swap i j) (fun y => (A (refresh v y) i i)^2)
    change (∫ y, (A (refresh v (permute (Equiv.swap i j) y)) i i)^2 ∂μ)=_ at ht
    rw [←ht]
    exact integral_congr_ae (.of_forall fun y => congrArg (·^2) (diag_panel_swap f a P hcol I v y hi hj).symm)
  have hg := integral_mono (H.integrable_comp_of_integrable hM).integral_prod_left
    ((H.integrable_comp_of_integrable hX).integral_prod_left.const_mul C) hn
  change (∫v,∫y,M (refresh v y) ∂μ ∂μ)≤∫v,C*(∫y,X (refresh v y) ∂μ) ∂μ at hg
  rw [integral_const_mul,hrefresh M hM,hrefresh X hX] at hg
  exact hg.trans (by change C*(∫v,X v ∂μ)≤_; dsimp only [C] at *; linarith only [mul_nonneg hC hx])

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_diagonal_blocks` -/

section

/-! # Reconstructing the diagonal sector from one-column endpoint blocks

When the extra column identification equates the two endpoints, a pair
of total cost S uses exactly 2S physical columns. Fixing the width of a
block throughout a cost band lets us reconstruct its signed matrix by
rescaling tree amplitudes by their exact multiplicities. -/

open MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape FramedShape HorizontalJoin Quantitative
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols)
open private coordinate_card_balance from graph.horizontal.full_backtrack
open private pairSector_poly from roadmap.critical_nonback_geometry
open private reconstruction_integral from roadmap.critical_glue_row_structure_average

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

theorem pairSector_norm_sq_integrable (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) :
    Integrable (fun v => ‖pairSector f a P v‖^2) (gaussianSample d m) := by
  let A := pairSector f a P
  have hm : Measurable A := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (pairSector_poly f a P i j).continuous.measurable
  have hi : Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ((pairSector_poly f a P i j).pow 2).integrable))
  apply hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
  exact .of_forall fun v => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ShortTrees.opNorm_sq_le_frobInner (A v)

theorem single_column_diag_block_count (z : PairRecord f d m) (hk : circleRepeats z.2.2=1) (l : ℕ) (hl : 1≤ l) :
    ((Finset.univ.powersetCard l).filter (fun I => diagColumnClean I z)).card =
      (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-1) := by
  let U := insert z.source z.2.2.coordinateLabelsᶜ
  have hr : z.source∈z.2.2.coordinateLabels := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hh := coordinate_card_balance z.2.2
  change z.2.2.coordinateLabels.card+(sharedCols z).card=
    (Cactus.encode z.1.val).toShape.circles+(Cactus.encode z.2.1.val).toShape.circles at hh
  rw [shared_card,hk,Cactus.encode_circles,Cactus.encode_circles] at hh
  have hU : U.card-1=d-2*(z.1.val.cost+z.2.1.val.cost) := by
    simp only [U,Finset.card_insert_of_notMem (show z.source∉z.2.2.coordinateLabelsᶜ by simpa using hr),
      Finset.card_compl,Fintype.card_fin,Nat.add_sub_cancel]
    omega
  have hs : (Finset.univ.powersetCard l).filter (fun I => diagColumnClean I z) =
      (U.powersetCard l).filter (fun I => ({z.source}:Finset _)⊆I) := by
    ext I
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.singleton_subset_iff,diagColumnClean]
    constructor
    · rintro ⟨hI,hi,hn⟩
      refine ⟨⟨fun c hc => ?_,hI⟩,hi⟩
      by_cases h : c∈z.2.2.coordinateLabels
      · exact Finset.mem_insert.mpr (Or.inl (hn c h hc))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_compl.mpr h))
    · rintro ⟨⟨hI,hl'⟩,hi⟩
      exact ⟨hl',hi,fun c hc hin => (Finset.mem_insert.mp (hI hin)).resolve_right (by simpa using hc)⟩
  rw [hs,Finset.card_filter_powersetCard_subset _ _ _ (by simp [U]) (by simpa using hl),Finset.card_singleton,hU]

private noncomputable def diagBandAmplitude (d R l : ℕ) (a : f.support → f.support → ℝ) (t u : f.support) : ℝ :=
  min 1 (((d-2*R).choose (l-1):ℝ)/((d-2*(t.val.cost+u.val.cost)).choose (l-1):ℝ))*a t u

private theorem diagBandAmplitude_le (a : f.support → f.support → ℝ) (d R l : ℕ) (t u : f.support) :
    (diagBandAmplitude d R l a t u)^2≤(a t u)^2 := by
  have hn : 0 ≤ min 1 (((d-2*R).choose (l-1):ℝ)/((d-2*(t.val.cost+u.val.cost)).choose (l-1):ℝ)) :=
    le_min zero_le_one (by positivity)
  simpa only [diagBandAmplitude,mul_pow,one_pow,one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (min_le_left ..) 2) (sq_nonneg (a t u))

theorem single_column_diag_reconstruction (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R l : ℕ) (hl : 1≤ l)
    (hp : ∀z,P z → circleRepeats z.2.2=1 ∧ z.1.val.cost+z.2.1.val.cost≤ R) (v : Fin m → Fin d → ℝ) :
    ∑I∈Finset.univ.powersetCard l,pairSector f (diagBandAmplitude d R l a) (fun z => P z ∧ diagColumnClean I z) v =
      (((d-2*R).choose (l-1):ℕ):ℝ) • pairSector f a P v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pairSector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hx : P z ∧ z.source=i ∧ z.target=j
  · let c := (d-2*R).choose (l-1)
    let n := (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-1)
    have hc : c≤ n := Nat.choose_le_choose _ (by have hh := (hp z hx.1).2;omega)
    simp only [hx.1,hx.2.1,hx.2.2,eq_self,true_and,and_true,ite_true,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      single_column_diag_block_count z (hp z hx.1).1 l hl]
    change (n:ℝ)*((min 1 ((c:ℝ)/n)*_)*_)=(c:ℝ)*(_*_)
    by_cases hn : n=0
    · simp [hn,show c=0 by omega]
    · have hn0 : (0:ℝ)< n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [min_eq_right ((div_le_one hn0).mpr (by exact_mod_cast hc))]
      field_simp
  · have hi I : ¬((P z ∧ diagColumnClean I z) ∧ z.source=i ∧ z.target=j) := fun h => hx ⟨h.1.1,h.2⟩
    simp [hx,hi]

theorem single_column_diag_mean_square (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hR : 1≤ R) (hfit : 2*R≤ d)
    (hp : ∀z,P z → circleRepeats z.2.2=1 ∧ z.1.val.cost+z.2.1.val.cost≤ R) (E : ℝ)
    (hE : ∀a' : f.support → f.support → ℝ, (∀t u,(a' t u)^2≤(a t u)^2) →
      ∀I : Finset (Fin d),I.card=glueRowBlockSize d (2*R) →
      (∫v,‖pairSector f a' (fun z => P z ∧ diagColumnClean I z) v‖^2 ∂gaussianSample d m)≤ E) :
    (∫v,‖pairSector f a P v‖^2 ∂gaussianSample d m)≤(8*(R:ℝ))^2*E := by
  let l := glueRowBlockSize d (2*R)
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  have hl : 1≤ l := Nat.le_add_left 1 _
  have hld : l≤ d := by dsimp [l,glueRowBlockSize]; have := Nat.div_le_self (d-1) (2*(2*R));omega
  have hc : S.card=d.choose l := by simp [S]
  have h := reconstruction_integral (gaussianSample d m) S (Finset.card_pos.mp (hc ▸ Nat.choose_pos hld)) _
    (fun I => pairSector f (diagBandAmplitude d R l a) (fun z => P z ∧ diagColumnClean I z))
    ((d-2*R).choose (l-1)) (8*R) E (single_column_diag_reconstruction f a P R l hl hp)
    (hc ▸ (one_label_sampling_loss d (2*R) (by omega) hfit).trans_eq (by ring))
    (fun _ _ => pairSector_norm_sq_integrable ..)
    (fun _ hI => hE _ (diagBandAmplitude_le a d R l) _ (Finset.mem_powersetCard.mp hI).2)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_diagonal_sum` -/

section

/-! # Summing repeated-endpoint diagonal estimates through full tree cost

A dyadic band for the actual diagonal needs only its second moment. Combining
all the signed bands costs at most the square of their number. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private bins bins_price totalCost from roadmap.critical_glue_full_sum
open private reconstruction_integral from roadmap.critical_glue_row_structure_average

private theorem dyadic_sum {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hcap : ∀ z : PairRecord f d m,totalCost z≤ d/4) (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = ∑ k∈bins d,pairSector f a (fun z => P z ∧ Nat.log 2 (totalCost z)=k) v := by
  ext i j
  simp only [pairSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let k := Nat.log 2 (totalCost z)
  have hk : k∈bins d := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hcap z)))
  by_cases hh : P z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left hh,Finset.sum_eq_single_of_mem k hk]
    · exact (ite_eq_left ⟨⟨hh.1,rfl⟩,hh.2⟩).symm
    · exact fun l _ hl => ite_eq_right (fun h => hl h.1.2.symm)
  · rw [ite_eq_right hh]
    exact (Finset.sum_eq_zero fun l _ => by exact ite_eq_right fun h => hh ⟨h.1.1,h.2⟩).symm

abbrev SingleDiagonalBandEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (R : ℕ),
      1≤ R → 2*R≤ d → (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P →
      (∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1 ∧ z.source=z.target ∧
        z.1.val.cost+z.2.1.val.cost≤ R ∧ R≤2*(z.1.val.cost+z.2.1.val.cost)) →
      (∫v,‖pairSector f a P v‖^2 ∂gaussianSample d (m d))≤ C*(d:ℝ)^θ/d

abbrev SingleDiagonalFullEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P →
    (∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1 ∧ z.source=z.target) →
    (∫v,‖pairSector f a P v‖^2 ∂gaussianSample d (m d))≤ C*(d:ℝ)^θ/d

theorem diagonal_full_energy_of_bands {ε θ : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : 0<θ) (hband : SingleDiagonalBandEnergy hε hu m b (θ/2)) : SingleDiagonalFullEnergy hε hu m b θ := by
  obtain ⟨C,hC,h⟩ := hband
  refine ⟨C,hC,?_⟩
  filter_upwards [h,bins_price (by positivity : 0<θ/4),witness_pair_columns hε hu,eventually_ge_atTop (4:ℕ)]
    with d he hbins hcol hd f a P ha hcov hp
  let S := (witness hε hu).size d
  let I := bins d
  let Q := fun k (z : PairRecord f d (m d)) => P z ∧ Nat.log 2 (totalCost z)=k
  let A := fun k => pairSector (d:=d) (m:=m d) f a (Q k)
  let w := C*(d:ℝ)^(θ/2)/d
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (by omega : 1≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hcol' : (4*(S:ℝ)+1)^2≤(d:ℝ) := hcol.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1))
  have hsize : 8*S≤ d := by exact_mod_cast (show 8*(S:ℝ)≤ d by nlinarith only [hcol',sq_nonneg (4*(S:ℝ))])
  have hcap (z : PairRecord f d (m d)) : totalCost z≤ d/4 := by
    have ht : z.1.val.cost≤ S := retained_support_cost _ _ _ _ _ z.1.property
    have ht' : z.2.1.val.cost≤ S := retained_support_cost _ _ _ _ _ z.2.1.property
    dsimp only [totalCost]; omega
  have hbin (k : ℕ) (hk : k∈I) : (∫v,‖A k v‖^2 ∂gaussianSample d (m d))≤ w := by
    have hkd : k≤ Nat.log 2 (d/4) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : 2^k≤ d/4 := (Nat.pow_le_pow_right (by decide : 0<2) hkd).trans (Nat.pow_log_le_self 2 (by omega : d/4≠0))
    apply he a (Q k) (2^(k+1)) (show 0<2^(k+1) by positivity) (by rw [pow_succ];omega) ha
      (fun e z => and_congr (hcov e z) Iff.rfl)
    intro z hz
    have heq : Nat.log 2 (totalCost z)=k := hz.2
    have ht : 0< totalCost z := Nat.add_pos_left z.1.val.cost_pos _
    refine ⟨(hp z hz.1).1,(hp z hz.1).2.1,(hp z hz.1).2.2.1,(hp z hz.1).2.2.2,?_,?_⟩
    · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (totalCost z)).le.trans_eq (by rw [heq])
    · rw [pow_succ,←heq]
      change 2^Nat.log 2 (totalCost z)*2≤2*totalCost z
      have hl := Nat.pow_log_le_self 2 ht.ne'
      omega
  have hI : I.Nonempty := Finset.mem_range.mpr (Nat.succ_pos _) |> fun h => ⟨0,h⟩
  have hi := reconstruction_integral (gaussianSample d (m d)) I hI (pairSector f a P) A 1 I.card w
    (fun v => by simpa only [Nat.cast_one,one_smul] using (dyadic_sum f a P hcap v).symm)
    (by simp) (fun k _ => pairSector_norm_sq_integrable f a (Q k)) hbin
  apply hi.trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg I.card) hbins 2) (by dsimp [w];positivity : 0≤ w)).trans_eq
  dsimp only [w]
  rw [←Real.rpow_mul_natCast hd0.le]
  calc (d:ℝ)^(θ/4*(2:ℕ))*(C*(d:ℝ)^(θ/2)/d) = C*((d:ℝ)^(θ/4*(2:ℕ))*(d:ℝ)^(θ/2))/d := by ring
       _ = _ := by rw [←Real.rpow_add hd0,show θ/4*(2:ℕ)+θ/2=θ by push_cast;ring]

theorem diagonal_full_tail_of_energy {ε η L : ℝ} {hε : 0<ε} {hu : ε<1/2} {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hη : 0<η) (hL : 0< L) (hE : SingleDiagonalFullEnergy hε hu m b η) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P →
      (∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1 ∧ z.source=z.target) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^(η/2)) := by
  obtain ⟨C,hC,h⟩ := hE
  have ht := (tendsto_rpow_atTop (by positivity : 0<η/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,ht.eventually_ge_atTop (C*L^2),eventually_ge_atTop (1:ℕ)] with d he hbig hd f a P ha hco hp
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d)) (fun v => ‖pairSector f a P v‖)
    (fun _ => norm_nonneg _) 2 (pairSector_norm_sq_integrable ..) _ _ (by positivity) (he a P ha hco hp)).trans
  apply ENNReal.ofReal_le_ofReal
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hr : 0< r := by dsimp [r];positivity
  have hkey : (d:ℝ)*r^2=((d:ℝ)^η)^2 := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le]
    calc _ = (d:ℝ)^((1:ℝ)+(-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_add hd0,Real.rpow_one]
         _ = _ := by congr 1; push_cast; ring
  have hc : C*L^2≤(d:ℝ)^(η/2) := hbig
  change (C*(d:ℝ)^η/d)/(r/L)^2≤_
  calc _ = (C*L^2)*(d:ℝ)^η/((d:ℝ)*r^2) := by rw [div_pow,div_div_eq_mul_div]; ring
       _ = (C*L^2)/(d:ℝ)^η := by rw [hkey];field_simp
       _ ≤ (d:ℝ)^(η/2)/(d:ℝ)^η := div_le_div_of_nonneg_right hc (by positivity)
       _ = _ := by
         rw [show (d:ℝ)^η=(d:ℝ)^(η/2)*(d:ℝ)^(η/2) by rw [←Real.rpow_add hd0];congr 1;ring]
         field_simp

private def singleContact {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  terminalNonback z ∧ cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1

/-- The disjoint-row one-extra-column contacts with distinct external labels. -/
noncomputable def firstSingleColumnOffdiag {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f) (fun z => singleContact z ∧ z.source≠z.target) v

private def singleDiag {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  singleContact z ∧ z.source=z.target

open private permute_nonback permute_contacts permute_left permute_right from roadmap.critical_glue_fiber_unit_tail
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open EllipsoidFitting.Roadmap.FirstFluctuation (good_of_inverse_power)
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private theorem singleDiag_invariant {d m : ℕ} {f : DerivationTree →₀ ℝ} :
    columnInvariant (singleDiag (f:=f) (d:=d) (m:=m)) := by
  intro e z
  have hcell : cellsDisjoint (permuteColumns e z).2.2 ↔ cellsDisjoint z.2.2 := by
    constructor
    · intro h r c
      simpa only [permute_left,permute_right] using h r (e c)
    · intro h r c
      obtain ⟨j,rfl⟩ := e.surjective c
      simpa only [permute_left,permute_right] using h r j
  have hrow : rowRepeats (permuteColumns e z).2.2=rowRepeats z.2.2 := rfl
  have hdiag : (permuteColumns e z).source=(permuteColumns e z).target ↔ z.source=z.target := e.injective.eq_iff
  simp only [singleDiag,singleContact,permute_nonback,hcell,hrow,permute_contacts,hdiag]

theorem first_single_sub_offdiag {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstSingleColumn ε f v-firstSingleColumnOffdiag ε f v =
      pairSector f (terminalAmplitude (d:=d) ε f) singleDiag v := by
  let a := terminalAmplitude (d:=d) ε f
  change pairSector f a singleContact v - _ = _
  rw [pairSector_partition f a singleContact (fun z => z.source=z.target)]
  exact add_sub_cancel_right ..

theorem first_single_offdiag_good_of_energy {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hη : 0<η) (hL : 0< L)
    (hE : SingleDiagonalFullEnergy hε hu m b η) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstSingleColumn ε f v-firstSingleColumnOffdiag ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  apply good_of_inverse_power (η/2) (by positivity)
  filter_upwards [diagonal_full_tail_of_energy hη hL hE] with d hd
  simp only [not_le,first_single_sub_offdiag]
  exact hd _ singleDiag (terminalAmplitude_sq ε _) singleDiag_invariant
    (fun z hz => ⟨hz.1.2.1,hz.1.2.2.1,hz.1.2.2.2,hz.2⟩)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
