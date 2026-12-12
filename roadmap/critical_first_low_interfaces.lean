import roadmap.critical_matrix_interface_large
import roadmap.poincare_reductions

/-! # The remaining occupied interfaces in the first semicircle collision -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal NNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private Marks mkCount mkCoeff mkMode contractionCoeff labeled_wick_expansion from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
open private occupiedMask from roadmap.critical_occupied
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def cellMark {m d : ℕ} (p : Fin m × Fin d) : Marks m d := fun q => if q=p then 1 else 0

private theorem cellMark_injective {m d : ℕ} : Function.Injective (cellMark (m:=m) (d:=d)) := by
  intro p q h
  by_contra he
  have := congrFun h p
  simp [cellMark,he] at this

private theorem cellMark_ne_zero {m d : ℕ} (p : Fin m × Fin d) : cellMark p≠0 := by
  intro h
  have := congrFun h p
  simp [cellMark] at this

def atMostOneCellPair (K : Fin m → Fin d → ℕ) : Prop :=
  (∀s c,K s c=0) ∨ ∃p : Fin m × Fin d,∀s c,K s c=if (s,c)=p then 1 else 0

private theorem small_mark {k : Marks m d} : atMostOneCellPair (mkCount k) ↔ k=0 ∨ ∃p,k=cellMark p := by
  constructor
  · rintro (z|⟨p,hp⟩)
    · left; funext q;exact Fin.ext (z q.1 q.2)
    · right;refine ⟨p,?_⟩;funext q;apply Fin.ext
      have h := hp q.1 q.2
      by_cases eq : q=p <;> simpa [cellMark,mkCount,eq] using h
  · rintro (rfl|⟨p,rfl⟩)
    · left;intros;rfl
    · right;refine ⟨p,?_⟩;intro s c;by_cases eq : (s,c)=p <;> simp [cellMark,mkCount,eq]

private theorem valid_cell_mark (z : PairRecord f d m) (p : Fin m × Fin d) :
    ValidCellContractions z (mkCount (cellMark p)) ↔ hasPairAt z p := by
  constructor
  · intro h
    have ⟨l,r⟩ := h p.1 p.2
    simp only [mkCount,cellMark,Prod.mk.eta,ite_true,Fin.val_one] at l r
    exact ⟨fun h => by rw [h] at l;omega,fun h => by rw [h] at r;omega⟩
  · intro hp s c
    by_cases he : (s,c)=p
    · subst p
      have l : 0<(leftF z s c).val := Nat.pos_of_ne_zero (fun h => hp.1 (Fin.ext h))
      have r : 0<(rightF z s c).val := Nat.pos_of_ne_zero (fun h => hp.2 (Fin.ext h))
      simp only [mkCount,cellMark,ite_true,Fin.val_one]
      exact ⟨by omega,by omega⟩
    · simp [mkCount,cellMark,he]

private theorem site_coefficient (z : PairRecord f d m) (p : Fin m × Fin d) :
    mkCoeff z (cellMark p)=singlePairCoeff z p := by
  unfold mkCoeff
  rw [Finset.prod_eq_single p]
  · simp [cellMark,contractionCoeff,singlePairCoeff]
  · intro q _ hp; simp [cellMark,hp,contractionCoeff]
  · simp

private theorem site_mode (z : PairRecord f d m) (p : Fin m × Fin d) :
    mkMode z (cellMark p)=singleOccupiedIndex z p := by
  funext s c
  apply Fin.ext
  by_cases h : (s,c)=p <;> simp [mkMode,remainingOccupiedIndex,mkCount,cellMark,singleOccupiedIndex,h]

private theorem first_marks_split (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) :
    (∑ k∈Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k) ∧ atMostOneCellPair (mkCount k)),
      mkCoeff z k*basis (naturals (mkMode z k)) v)=basis (naturals (occupiedLeadingIndex z)) v+
      ∑p : Fin m × Fin d,if hasPairAt z p then singlePairCoeff z p*basis (naturals (singleOccupiedIndex z p)) v else 0 := by
  classical
  let Z : Finset (Fin m × Fin d) := Finset.univ.filter (hasPairAt z)
  have filtereq : Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k) ∧ atMostOneCellPair (mkCount k))=
      insert 0 (Z.image cellMark) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_image,small_mark]
    constructor
    · rintro ⟨_,rfl|⟨p,rfl⟩⟩
      · exact Or.inl rfl
      · right;exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(valid_cell_mark z p).mp ‹_›⟩,rfl⟩
    · rintro (rfl|⟨p,hp,rfl⟩)
      · exact ⟨fun s c => ⟨Nat.zero_le _,Nat.zero_le _⟩,Or.inl rfl⟩
      · exact ⟨(valid_cell_mark z p).mpr (Finset.mem_filter.mp hp).2,Or.inr ⟨p,rfl⟩⟩
  have hzero : (0:Marks m d)∉Z.image cellMark := fun he => by
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp he
    exact cellMark_ne_zero p hp
  rw [filtereq,Finset.sum_insert hzero,Finset.sum_image (fun _ _ _ _ h => cellMark_injective h)]
  have mzero : mkMode z 0=occupiedLeadingIndex z := by funext s c;apply Fin.ext;simp [mkMode,remainingOccupiedIndex,mkCount]
  have cz : mkCoeff z 0=1 := by simp [mkCoeff,contractionCoeff]
  simp_rw [cz,mzero,one_mul,site_coefficient,site_mode]
  rw [Finset.sum_filter]

private theorem higher_pair_wick (z : PairRecord f d m) (v : Fin m → Fin d → ℝ) :
    higherOccupiedWeight z v=∑k∈Finset.univ.filter (fun k : Marks m d =>
      ValidCellContractions z (mkCount k) ∧ ¬atMostOneCellPair (mkCount k)), mkCoeff z k*basis (naturals (mkMode z k)) v := by
  let D := Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k))
  let B (k : Marks m d) := mkCoeff z k*basis (naturals (mkMode z k)) v
  let keep (k : Marks m d) := atMostOneCellPair (mkCount k)
  have split := Finset.sum_filter_add_sum_filter_not D keep B
  simp only [D,keep,B,Finset.filter_filter,first_marks_split] at split
  rw [←labeled_wick_expansion,occupied_weight_split,occupied_higher_weight_split] at split
  let q := ∑p : Fin m × Fin d,if hasPairAt z p then singlePairCoeff z p*basis (naturals (singleOccupiedIndex z p)) v else 0
  let l := basis (naturals (occupiedLeadingIndex z)) v
  let rest := ∑k∈Finset.univ.filter (fun k : Marks m d => ValidCellContractions z (mkCount k) ∧ ¬atMostOneCellPair (mkCount k)),B k
  change (l+q)+rest=l+(higherOccupiedWeight z v+q) at split
  change higherOccupiedWeight z v=rest
  linarith only [split]

theorem first_higher_matrix (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstHigherOccupiedContractions ε f v=matrixContractionSector f (terminalAmplitude (d:=d) ε f) occupiedMask
      (fun _ K => ¬atMostOneCellPair K) v := by
  ext i j
  simp only [firstHigherOccupiedContractions,matrixContractionSector,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : occupiedMask z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left he,higher_pair_wick,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases valid : ValidCellContractions z (mkCount k) <;>
      by_cases small : atMostOneCellPair (mkCount k) <;>
      simp only [he,valid,small,not_true_eq_false,not_false_eq_true,and_true,true_and,
        and_false,false_and,ite_true,ite_false,mul_zero] <;> ring
  · simp [he]

private theorem matrix_wick_split (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (A B : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (v) (i j : Fin d) :
    matrixContractionSector f a P A v i j=matrixContractionSector f a P (fun z K => A z K ∧ B z K) v i j+
      matrixContractionSector f a P (fun z K => A z K ∧ ¬B z K) v i j := by
  simp only [matrixContractionSector,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  by_cases hx : A o.1 (mkCount o.2) <;> by_cases hy : B o.1 (mkCount o.2) <;> simp [hx,hy]

def highFirstInterface (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) : Prop :=
  6≤3*(visibleSharedRows z K).card+(interiorInterfaceColumns z K).card

/-- In the residual first-contact matrix retain the original disjoint-column
term and the occupied Wick terms with weighted visible count at most five. -/
noncomputable def firstLowOccupiedContacts (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  firstSingleColumnOffdiag ε f v+matrixContractionSector f (terminalAmplitude (d:=d) ε f) occupiedMask
    (fun z K => ¬atMostOneCellPair K ∧ ¬highFirstInterface z K) v

theorem first_reduced_sub_low_occupied (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstReducedContacts ε f v-firstLowOccupiedContacts ε f v=
      matrixContractionSector f (terminalAmplitude (d:=d) ε f) occupiedMask
        (fun z K => ¬atMostOneCellPair K ∧ highFirstInterface z K) v := by
  rw [firstReducedContacts,first_higher_matrix]
  ext i j
  change firstSingleColumnOffdiag ε f v i j+matrixContractionSector f _ _ (fun _ K => ¬atMostOneCellPair K) v i j-
    (firstSingleColumnOffdiag ε f v i j+matrixContractionSector f _ _ _ v i j)=_
  rw [matrix_wick_split f _ occupiedMask (fun _ K => ¬atMostOneCellPair K) highFirstInterface v i j]
  ring


private theorem sector_operator_tail (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) {E r : ℝ} (hr : 0< r)
    (hE : (∫v,frobInner (matrixContractionSector f a P keep v) (matrixContractionSector f a P keep v) ∂gaussianSample d m)≤ E) :
    gaussianSample d m {v | r<‖matrixContractionSector f a P keep v‖}≤ ENNReal.ofReal (E/r^2) := by
  let A := matrixContractionSector f a P keep
  have hi : Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((matrixContractionSector_poly f a P keep i j).pow 2).integrable)
  have prob := (hi.div_const (r^2)).measure_le_integral (.of_forall fun v => div_nonneg (frobInner_self_nonneg _) (sq_nonneg _))
    (s:={v | r<‖A v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      simpa only [one_mul] using (pow_le_pow_left₀ hr.le hv.le 2).trans (HorizontalJoin.ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at prob
  exact prob.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg r)))

/-- The exact part removed from the first residual contacts has a polynomial
operator tail on both calibrated sample families. -/
theorem calibrated_high_first_contact_tail {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) {η L : ℝ} (hη : 0< η) (hL : 0< L) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L<‖firstReducedContacts ε f v-firstLowOccupiedContacts ε f v‖}
        ≤ ENNReal.ofReal (C/(d:ℝ)^(2*η)) := by
  obtain ⟨C,hC,H⟩ := calibrated_endpoint_frobenius_second hε hu hs fam
  refine ⟨C*L^2,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with d bound hd f
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd
  have p : 0<(d:ℝ)^(-(1/2:ℝ)+η)/L := by positivity
  have e := bound (terminalAmplitude (d:=d) ε f) occupiedMask (fun z K => ¬atMostOneCellPair K ∧ highFirstInterface z K) (terminalAmplitude_sq (d:=d) ε f) (fun _ _ _ _ h => h.2)
  simp only [first_reduced_sub_low_occupied]
  apply (sector_operator_tail f _ _ _ p e).trans
  apply ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have pow : (d:ℝ)*((d:ℝ)^(-(1/2:ℝ)+η))^2=(d:ℝ)^(2*η) := by
    rw [←Real.rpow_mul_natCast hdpos.le]
    calc _ = (d:ℝ)^((1:ℝ)+(-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_add hdpos,Real.rpow_one]
         _ = _ := by congr 1;push_cast;ring
  rw [←pow,div_pow]
  field_simp [hdpos.ne',(Real.rpow_pos_of_pos hdpos _).ne',hL.ne']
  <;> ring

theorem calibrated_first_reduced_low_occupied {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) {η L : ℝ} (hη : 0< η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstReducedContacts ε f v-firstLowOccupiedContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  obtain ⟨C,hC,H⟩ := calibrated_high_first_contact_tail hε hu hs fam hη hL
  apply good_of_inverse_power η hη
  have big := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [H,big,eventually_ge_atTop 1] with d h hd' hd
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd
  simp only [not_le]
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [two_mul,Real.rpow_add hdpos]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right hd' (Real.rpow_nonneg hdpos.le _)

/-- The true first semicircle collision is approximated at its original
critical radius by the residual with at most five visible units. -/
theorem calibrated_first_collision_low_occupied {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v-firstLowOccupiedContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/8) := by
  apply ((calibrated_first_reduced_contacts hε hu hs fam).and
    (calibrated_first_reduced_low_occupied hε hu hs fam (by positivity : 0< ε/8) (by norm_num : (0:ℝ)<16))).mono
  filter_upwards with d v h
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add h.1 h.2).trans_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation
