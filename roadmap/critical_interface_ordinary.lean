import roadmap.critical_linear_clipped

/-! # Ordinary second moment of the first collision trace

The untruncated trace is the trace of the original matrix square minus
the dimension. For nonconstant Fourier output below two interface
weights, all sample rows are disjoint and one or two coordinate labels
repeat. The two native disjoint-pair estimates govern these cases. The
remaining nonconstant output satisfies the general squared trace estimate.
The exact finite covariance handles the constant mode. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T shared_card pairSector_poly from roadmap.critical_nonback_geometry
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private Marks mkCount mkMode mkCoeff trace_sq_le_dim_frob from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- The full signed physical pair field recovers the ordinary matrix square
without any truncation on either labeled cactus. -/
private theorem pairSector_square (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    pairSector f (fun t u => f t.val*f u.val) (fun _ => True) v=evaluate v f^2 := by
  ext i j
  rw [pow_two,evaluate_supported_sum]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,matrix_product_eq_pair_sum,Finset.mul_sum]
  simp only [pairSector,Fintype.sum_sigma,true_and]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : L.leftCircle (T t.val).left=i ∧ L.rightCircle (T u.val).right=j
  · simp only [PairRecord.source,PairRecord.target,PairLabeling.entryWeight,h,true_and,ite_true]
  · simp only [PairRecord.source,PairRecord.target,PairLabeling.entryWeight,h,ite_false,mul_zero]

private theorem trace_sector_zero_modes_constant (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) :
    ∃b : ℝ,∀v : Fin m → Fin d → ℝ,(pairSector f a P v).trace=
      (∑i,diagonalContractionSector f a P (fun z K => ∃s c,remainingOccupiedIndex z K s c≠0) v i)+b := by
  classical
  let cst v i := diagonalContractionSector f a P (fun z K => ¬∃s c,remainingOccupiedIndex z K s c≠0) v i
  have one v i : cst v i=cst 0 i := by
    apply Finset.sum_congr rfl
    intro o ho
    have non : ¬∃s c,remainingOccupiedIndex o.1 (mkCount o.2) s c≠0 := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ho
      exact ho.2
    have eq : mkMode o.1 o.2=0 := by funext s c; by_contra h;exact non ⟨s,c,h⟩
    have zer : naturals (0 : Fin m → Fin d → Fin 5)=0 := rfl
    rw [eq,zer]
    simp [basis]
  refine ⟨∑ i,cst 0 i,fun v => ?_⟩
  change (∑i,pairSector f a P v i i)=_
  simp_rw [diagonalContractionSector_partition f a P (fun z K => ∃s c,remainingOccupiedIndex z K s c≠0) v]
  change (∑i,(diagonalContractionSector f a P _ v i+cst v i))=_
  simp only [one,Finset.sum_add_distrib]

private def lowPhysicalPair (z : PairRecord f d m) : Prop := rowRepeats z.2.2=0 ∧ (circleRepeats z.2.2=1 ∨ circleRepeats z.2.2=2)

private theorem physical_low_rows (z : PairRecord f d m) (h : lowPhysicalPair z) : cellsDisjoint z.2.2 := by
  apply cellsDisjoint_of_rows
  intro a b e
  have hw := h.1
  rw [rowRepeats_eq,Finset.card_eq_zero] at hw
  have mem : b∈Finset.univ.filter (fun j => z.2.2.rightSquare j∈Set.range z.2.2.leftSquare) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,e⟩
  rw [hw] at mem
  exact Finset.notMem_empty b mem

/-- A nonconstant Fourier mode from the complementary physical pair sector
always has two interface weights. No nonbacktracking assumption enters. -/
theorem nonconstant_complement_has_interface (z : PairRecord f d m) (diag : z.source=z.target) (hp : ¬lowPhysicalPair z)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) (nonconstant : ∃r b,remainingOccupiedIndex z K r b≠0) :
    2≤2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card := by
  by_contra hn
  have low := low_nonconstant_pair z diag hK nonconstant (Nat.lt_of_not_ge hn)
  apply hp
  exact ⟨low.2.2.1,by have hh := low.2.2.2;omega⟩


private theorem calibrated_low_physical_trace {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ), (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∫v,(pairSector f a lowPhysicalPair v).trace^2 ∂gaussianSample d (m d))≤ C*d := by
  obtain ⟨C,hC,H⟩ := calibrated_disjoint_secondary_bin_energy hε hu hs fam
  let L : ℝ := (32*2^16*9)*300000000^2
  refine ⟨2*(L+C),by dsimp [L];positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d HD ⟨hd,hm,hz,_,_,hM⟩ f a ha
  let μ := gaussianSample d (m d)
  let γ := aspect d (m d)
  let P := fun k (z : PairRecord f d (m d)) => rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=k
  let A k := pairSector f a (P k)
  let M := pairSector (d:=d) (m:=m d) f a lowPhysicalPair
  have hd₀ : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hm₀ := hd.trans_le hm
  have trI (P : PairRecord f d (m d) → Prop) : Integrable (fun v => (pairSector f a P v).trace^2) μ :=
    ((IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f a P i i)).pow 2).integrable
  have frobI (Q : PairRecord f d (m d) → Prop) : Integrable (fun v => frobInner (pairSector f a Q v) (pairSector f a Q v)) μ := by
    simp only [frobInner_eq_sum]
    apply integrable_finsetSum;intro i _
    apply integrable_finsetSum;intro j _
    exact ((pairSector_poly f a Q i j).mul (pairSector_poly f a Q i j)).integrable
  have trBound (Q) : (∫v,(pairSector f a Q v).trace^2 ∂μ)≤(d:ℝ)*∫v,frobInner (pairSector f a Q v) (pairSector f a Q v) ∂μ := by
    rw [←integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all μ fun v => sq_nonneg _) ((frobI Q).const_mul _) (ae_of_all μ fun v => trace_sq_le_dim_frob _)
  have small := single_column_large_cost_second_moment (T:=0) hd hm₀ (by dsimp [γ,aspect];positivity : 0≤γ)
    (by dsimp [γ,aspect];ring) f (retained_support_proper _ _ _ _ hz) a ha
    (fun t _ ht _ => False.elim (Nat.not_lt_of_ge ht t.val.cost_pos)) (P 1) (fun z h => ⟨physical_low_rows z ⟨h.1,Or.inl h.2⟩,h⟩)
  have hg : 0≤γ := by dsimp [γ,aspect];positivity
  have hmom : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ => by positivity
  have s : (∫v,(A 1 v).trace^2 ∂μ)≤ d*L := by
    apply (trBound (P 1)).trans (mul_le_mul_of_nonneg_left _ hd₀.le)
    simp only [Nat.cast_zero,zero_add,div_one] at small
    exact small.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmom hM 2) (by norm_num))
  have medium := HD 0 2 a (P 2) (by decide) (by decide) (by decide) ha (fun z h => ⟨physical_low_rows z ⟨h.1,Or.inr h.2⟩,h⟩)
  have t : (∫v,(A 2 v).trace^2 ∂μ)≤ C := (trBound (P 2)).trans ((mul_le_mul_of_nonneg_left medium hd₀.le).trans_eq (by field_simp))
  have split (v) : M v=A 1 v+A 2 v := by
    ext i j
    simp only [M,A,pairSector,Matrix.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : rowRepeats z.2.2=0
    · by_cases k : circleRepeats z.2.2=1 <;> simp [lowPhysicalPair,P,h,k]
    · simp [lowPhysicalPair,P,h]
  have point (v) : (M v).trace^2≤2*(A 1 v).trace^2+2*(A 2 v).trace^2 := by rw [split,Matrix.trace_add];nlinarith only [sq_nonneg ((A 1 v).trace-(A 2 v).trace)]
  have bound := integral_mono_of_nonneg (ae_of_all μ fun v => sq_nonneg _) (((trI (P 1)).const_mul 2).add ((trI (P 2)).const_mul 2)) (ae_of_all μ point)
  change (∫v,(M v).trace^2 ∂μ)≤∫v,2*(A 1 v).trace^2+2*(A 2 v).trace^2 ∂μ at bound
  rw [integral_add ((trI (P 1)).const_mul 2) ((trI (P 2)).const_mul 2),integral_const_mul,integral_const_mul] at bound
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast hd
  nlinarith only [bound,s,t,mul_nonneg hC (sub_nonneg.mpr hd₁)]

/-- Removing a constant from a square-integrable scalar does not change
its variance. The two fluctuating pieces are paid by their original second
moments, and the bias enters through its actual expectation. -/
private theorem second_of_two_parts_and_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X L H : Ω → ℝ) (c : ℝ) (split : ∀v,X v=(L v+H v)+c)
    (hW : Integrable (fun v => L v+H v) μ) (hW₂ : Integrable (fun v => (L v+H v)^2) μ)
    (hL₂ : Integrable (fun v => (L v)^2) μ) (hH₂ : Integrable (fun v => (H v)^2) μ) :
    (∫v,(X v)^2 ∂μ)≤2*(∫v,(L v)^2 ∂μ)+2*(∫v,(H v)^2 ∂μ)+(∫v,X v ∂μ)^2 := by
  let W := fun v => L v+H v
  have avg : (∫v,X v ∂μ)=(∫v,W v ∂μ)+c := by simp only [split,integral_add hW (integrable_const c),integral_const,probReal_univ,smul_eq_mul,one_mul,W]
  have sq (v) : (X v)^2=(W v)^2+2*c*W v+c^2 := by rw [split];change (W v+c)^2=_;ring
  have upper := integral_mono hW₂ ((hL₂.const_mul 2).add (hH₂.const_mul 2)) (fun v => show (L v+H v)^2≤2*(L v)^2+2*(H v)^2 by nlinarith only [sq_nonneg (L v-H v)])
  change (∫v,(L v+H v)^2 ∂μ)≤∫v,2*(L v)^2+2*(H v)^2 ∂μ at upper
  rw [integral_add (hL₂.const_mul 2) (hH₂.const_mul 2),integral_const_mul,integral_const_mul] at upper
  have wI : Integrable W μ := hW
  have squareI : Integrable (fun v => (W v)^2) μ := hW₂
  have linearI : Integrable (fun v => 2*c*W v) μ := wI.const_mul (2*c)
  have sumI : Integrable (fun v => (W v)^2+2*c*W v) μ := squareI.add linearI
  have second : (∫v,(X v)^2 ∂μ)=(∫v,(W v)^2 ∂μ)+2*c*(∫v,W v ∂μ)+c^2 := by
    simp_rw [sq]
    rw [integral_add sumI (integrable_const _),integral_add squareI linearI,integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [second,avg]
  change (∫v,(W v)^2 ∂μ)≤_ at upper
  nlinarith only [upper,sq_nonneg (∫v,W v ∂μ)]


/-- The ordinary squared trace of the first semicircle collision, with its
actual deterministic bias. This estimate includes every common Fourier cell,
all backtracking pairs, and both calibrated sample sizes. -/
theorem calibrated_first_collision_ordinary_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      (∫v,(semicircleCollision f 1 v).trace^2 ∂gaussianSample d (m d))≤ C*d := by
  classical
  obtain ⟨B,hB,HB⟩ := calibrated_low_physical_trace hε hu hs fam
  obtain ⟨D,hD,HD⟩ := calibrated_filtered_interface_trace_second hε hu hs fam
  let T : ℝ := 1+7*300000000
  have hT : 0≤ T := by norm_num [T]
  refine ⟨2*B+2*D+T^2,by positivity,?_⟩
  filter_upwards [HB,HD,calibrated_first_collision_trace_mean hε hu hs fam,eventually_ge_atTop 1] with d low high avg hd f
  let a := fun t u : f.support => f t.val*f u.val
  let μ := gaussianSample d (m d)
  let Lo := fun v : Fin (m d) → Fin d → ℝ => (pairSector f a lowPhysicalPair v).trace
  let Q := fun z : PairRecord f d (m d) => ¬lowPhysicalPair z
  let keep := fun (z : PairRecord f d (m d)) K => ∃s c,remainingOccupiedIndex z K s c≠0
  let X := fun v : Fin (m d) → Fin d → ℝ => (semicircleCollision f 1 v).trace
  let Hi := fun v => ∑i,diagonalContractionSector f a Q keep v i
  have small := low a (fun _ _ => le_rfl)
  have large := high a Q keep (fun _ _ => le_rfl) (fun z _ hq diag hk hn => nonconstant_complement_has_interface z diag hq hk hn)
  obtain ⟨b₀,scalar⟩ := trace_sector_zero_modes_constant f a Q
  have split (v) : X v=(Lo v+Hi v)+(b₀-d) := by
    have p := pairSector_partition f a (fun _ => True) lowPhysicalPair v
    simp only [true_and] at p
    change (semicircleCollision f 1 v).trace=_
    rw [first_collision_trace_identity,←pairSector_square,p,Matrix.trace_add,scalar]
    change Lo v+(Hi v+b₀)-d=(Lo v+Hi v)+(b₀-d)
    ring
  have pl : IsPolyFn Lo := IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f a lowPhysicalPair i i)
  have ph : IsPolyFn Hi := IsPolyFn.sum Finset.univ (fun i _ => diagonalContractionSector_poly f a Q keep i)
  have total := second_of_two_parts_and_mean μ X Lo Hi (b₀-d) split (pl.add ph).integrable ((pl.add ph).pow 2).integrable
    (pl.pow 2).integrable (ph.pow 2).integrable
  have mean : |∫v,X v ∂μ|≤ T := avg
  have sqbound := pow_le_pow_left₀ (abs_nonneg _) mean 2
  rw [sq_abs] at sqbound
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast hd
  change (∫v,Lo v^2 ∂μ)≤ B*d at small
  change (∫v,Hi v^2 ∂μ)≤ D*d at large
  change (∫v,(X v)^2 ∂μ)≤_
  nlinarith only [total,small,large,sqbound,mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hd₁)]

/-- The previously isolated untruncated first linear score bound on the
upper calibrated sample. -/
theorem dual_first_collision_ordinary_moment {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) :
    ∀ᶠ d : ℕ in atTop,
      (∫v,(dualGramScore hε hu .linear d v)^2 ∂gaussianSample d ((witness hε hu).samplePlus d))≤(d:ℝ)^(1+ε/2) := by
  let P := witness hε hu
  have fam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  obtain ⟨C,hC,H⟩ := calibrated_first_collision_ordinary_second hε hu hs fam
  have big := ((tendsto_rpow_atTop (by positivity : 0<ε/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [H,big,eventually_ge_atTop 1] with d bound hc hd
  have hpos : 0<(d:ℝ) := by exact_mod_cast hd
  apply bound.trans
  calc
    C*d≤(d:ℝ)^(ε/2)*d := mul_le_mul_of_nonneg_right hc hpos.le
    _=(d:ℝ)^(1+ε/2) := by rw [Real.rpow_add hpos,Real.rpow_one,mul_comm]

end EllipsoidFitting.Roadmap.FirstFluctuation
