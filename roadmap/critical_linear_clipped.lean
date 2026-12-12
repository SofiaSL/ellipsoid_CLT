import roadmap.poincare_reductions
import roadmap.critical_interface_bin

/-! # The linear Gram score on the calibrated samples

The first collision trace equals the squared trace statistic of the retained
matrix minus the dimension. A finite-label correction uniformly controls
the mean of this score. The rooted label counts give an ordinary second
moment bound for the erased-row trace and a clipped second moment bound
for the complete dual linear score.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The only positive-level horizontal chain in the first collision has
distinct exterior coordinates and contributes no trace. -/
theorem first_collision_trace_identity {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    (semicircleCollision f 1 v).trace=(evaluate v f^2).trace-d := by
  rw [semicircleCollision_one,Matrix.trace_sub,Matrix.trace_sub,
    VerticalMPCollision.evaluateFramed_trace_eq_zero,sub_zero,Matrix.trace_one,Fintype.card_fin]

/-- Absolute zero-mode bias of the untruncated first trace on either
calibrated sample. The constant is independent of the retained size. -/
theorem calibrated_linear_trace_bias {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      |(∫ v : Fin (m d) → Fin d → ℝ,(evaluate v f^2).trace ∂gaussianSample d (m d)) - d|
        ≤ 1+7*300000000 := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam] with d ⟨hd,hdm,hb,hV,hU,hM⟩ f
  let γ := aspect d (m d)
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
  have hbnd := Backtrack.coefficient_loss hd hdm hg (b d) (degree ε d) (12*degree ε d+2)
    ((witness hε hu).size d) hb 0 1 hV hU
  have hsmall : |normTerminalCoefficient γ f d (m d)-1| ≤ (1+7*300000000)/(d:ℝ) := by
    apply hbnd.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d))
    norm_num
    change FiniteForcing.costMoment _ (retained _ _ _ _) ≤ _ at hM
    linarith only [hM]
  let x := ∫ v : Fin (m d) → Fin d → ℝ,(evaluate v f^2).trace ∂gaussianSample d (m d)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [normTerminalCoefficient_eq_second_trace hd (hd.trans_le hdm) hcal] at hsmall
  change |x/d-1| ≤ _ at hsmall
  have he : (x/d-1)*(d:ℝ)=x-d := by field_simp
  change |x-d| ≤ _
  rw [←he,abs_mul,abs_of_pos dp]
  exact (le_div_iff₀ dp).mp hsmall

theorem calibrated_first_collision_trace_mean {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      |∫ v : Fin (m d) → Fin d → ℝ,(semicircleCollision f 1 v).trace ∂gaussianSample d (m d)|
        ≤ 1+7*300000000 := by
  filter_upwards [calibrated_linear_trace_bias hε hu hs fam] with d h f
  simp only [first_collision_trace_identity]
  have hi : IsPolyFn (fun v : Fin (m d) → Fin d → ℝ => (evaluate v f^2).trace) :=
    IsPolyFn.trace_pow (evaluate_isPolyFn f) 2
  simpa only [integral_sub hi.integrable (integrable_const _),integral_const,probReal_univ,one_smul] using h


open private bins occupiedMask from roadmap.critical_occupied
open private naturals weighted_inner from roadmap.critical_occupied_leading_energy
open private mkCount mkCoeff mkMode from roadmap.critical_diagonal_two_columns
open private interfaceTag from roadmap.critical_interface_bin
open private trace_second_of_visible_bins from roadmap.critical_visible_contractions
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem marked_pair_parseval (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) :
    (∫v,(∑o∈E,a o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v)^2 ∂gaussianSample d m)=
    ∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F) := by
  let coef (F : Fin m → Fin d → Fin 5) := ∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2
  have equivalent v : (∑o∈E,a o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v)=∑F,coef F*basis (naturals F) v := by
    rw [←Finset.sum_fiberwise E (fun o => mkMode o.1 o.2)]
    apply Finset.sum_congr rfl
    intro F _
    dsimp only [coef]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun o ho => by rw [(Finset.mem_filter.mp ho).2]
  simp_rw [equivalent]
  change (∫v,(∑F,coef F*basis (naturals F) v)^2 ∂gaussianSample d m)=∑F,(coef F)^2*mass (naturals F)
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro F _
    rw [integral_finsetSum]
    · simp [weighted_inner]
    · intro G _
      exact (((basis_poly (naturals G)).smul _).mul ((basis_poly (naturals F)).smul _)).integrable
  · intro F _
    apply integrable_finsetSum
    intro G _
    exact (((basis_poly (naturals G)).smul _).mul ((basis_poly (naturals F)).smul _)).integrable

private noncomputable def interfaceCounts (o : MarkedPair f d m) := ((interfaceTag o).1.card,(interfaceTag o).2.card)

private theorem interfaceCounts_mem (o : MarkedPair f d m) : interfaceCounts o∈bins d m := by
  have r := Finset.card_le_univ (interfaceTag o).1
  have c := Finset.card_le_univ (interfaceTag o).2
  simp only [Fintype.card_fin] at r c
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le r),
    Finset.mem_range.mpr (Nat.lt_succ_of_le c)⟩

/-- Trace second moment for a signed sector whose visible shared vertices
have total weight at least two on every selected diagonal contraction. -/
theorem calibrated_filtered_interface_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      ∀ (keep : PairRecord f d (m d) → (Fin (m d) → Fin d → ℕ) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z K, P z → z.source=z.target → ValidCellContractions z K → keep z K →
        2 ≤ 2*(visibleSharedRows z K).card+(visibleSharedInternalColumns z K).card) →
      (∫v,(∑i,diagonalContractionSector f a P keep v i)^2 ∂gaussianSample d (m d))≤ C*d := by
  classical
  obtain ⟨C,hC,H⟩ := calibrated_weighted_rooted_pin_mass hε hu hs fam ((9:ℝ)^85) (by norm_num)
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam,eventually_ge_atTop 1] with d bound ⟨_,_,hb,_⟩ hd f a P keep ha hp
  let S := (witness hε hu).size d
  have proper : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  have cut : ∀t∈f.support,t.cost≤ S := retained_support_cost _ _ _ _
  let E (i : Fin d) := Finset.univ.filter (fun o : MarkedPair f d (m d) =>
    ((P o.1 ∧ o.1.source=i ∧ o.1.target=i) ∧ ValidCellContractions o.1 (mkCount o.2)) ∧ keep o.1 (mkCount o.2))
  let D (w : ℕ × ℕ) (i : Fin d) := (E i).filter (fun o => interfaceCounts o=w)
  let A (o : MarkedPair f d (m d)) := a o.1.1 o.1.2.1
  let X (w : ℕ × ℕ) (v : Fin (m d) → Fin d → ℝ) (i : Fin d) :=
    ∑o∈D w i,A o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v
  let Y := diagonalContractionSector f a P keep
  have hI w i : Integrable (fun v => (X w v i)^2) (gaussianSample d (m d)) :=
    ((IsPolyFn.sum (D w i) (fun o _ => (basis_poly _).smul _)).pow 2).integrable
  have sum v i : Y v i=∑w∈bins d (m d),X w v i := by
    have reg := (Finset.sum_fiberwise_of_maps_to (s:=E i) (t:=bins d (m d)) (g:=interfaceCounts) (fun o _ => interfaceCounts_mem o)
      (fun o => A o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v)).symm
    simpa only [Y,diagonalContractionSector,E,X,D,A,Finset.sum_filter] using reg
  have info {w i o} (ho : o∈D w i) :
      (RealizesVisibleInterface o i (mkMode o.1 o.2) (interfaceTag o).1 (interfaceTag o).2 ∧
      (interfaceTag o).1.card=w.1 ∧ (interfaceTag o).2.card=w.2) ∧ 2≤2*w.1+w.2 := by
    obtain ⟨he,hbin⟩ := Finset.mem_filter.mp ho
    obtain ⟨⟨⟨hP,h₁,h₂⟩,valid⟩,hn⟩ := (Finset.mem_filter.mp he).2
    have diag := h₁.trans h₂.symm
    have low := hp _ _ hP diag valid hn
    have hr : (interfaceTag o).1.card=w.1 := congrArg Prod.fst hbin
    have hc : (interfaceTag o).2.card=w.2 := congrArg Prod.snd hbin
    refine ⟨⟨⟨h₁,diag,valid,rfl,rfl,rfl⟩,hr,hc⟩,?_⟩
    change 2≤2*(interfaceTag o).1.card+(interfaceTag o).2.card at low
    rwa [hr,hc] at low
  have bin (w) : (∑i,∫v,(X w v i)^2 ∂gaussianSample d (m d))≤ C*(1/16:ℝ)^(w.1+w.2) := by
    have one (i) : (∫v,(X w v i)^2 ∂gaussianSample d (m d))≤ C*(1/16:ℝ)^(w.1+w.2)/d := by
      by_cases he : (D w i).Nonempty
      · obtain ⟨o,ho⟩ := he
        have mask (z) (_ : z∈D w i) : |A z|≤|f z.1.1.val| * |f z.1.2.1.val| := by
          rw [←abs_mul,←sq_le_sq]
          exact ha ..
        have geom := summable_interface_bin f proper cut i w.1 w.2 (D w i) A mask (fun _ hh => (info hh).1)
        exact (marked_pair_parseval (D w i) A).le.trans (geom.trans (bound w.1 w.2 (info ho).2 _ _ i i))
      · have emp := Finset.not_nonempty_iff_eq_empty.mp he
        simp [X,emp];positivity
    apply (Finset.sum_le_sum (fun i _ => one i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [show (d:ℝ)≠0 by exact_mod_cast (by omega : d≠0)]
  exact (trace_second_of_visible_bins (gaussianSample d (m d)) C hC Y X hI sum bin).trans_eq (by ring)

/-- Ordinary Gaussian trace second moment of every signed nonbacktracking
diagonal Wick sector in which a marked sample row is completely erased. -/
theorem calibrated_erased_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀z,P z → ¬z.2.2.Backtracks) →
      (∫v,(∑i,diagonalContractionSector f a P (fun z K => ¬MarkedRowsVisible z K) v i)^2 ∂gaussianSample d (m d))≤ C*d := by
  obtain ⟨C,hC,H⟩ := calibrated_filtered_interface_trace_second hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with d hd f a P ha hp
  apply hd a P _ ha
  intro z K hz diag valid hn
  unfold MarkedRowsVisible at hn
  push Not at hn
  obtain ⟨s,c,pos,empty⟩ := hn
  exact invisible_cell_separator z diag (hp _ hz) valid ⟨s,c,empty c,pos⟩

private theorem clipped_of_difference {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Z : Ω → ℝ) (cap : ℝ) (hi : Integrable (fun v => min ((X v-Z v)^2) (cap^2)) μ)
    (hz : Integrable (fun v => (Z v)^2) μ) :
    (∫ v, min ((X v)^2) (cap^2) ∂μ) ≤
      2*((∫ v, min ((X v-Z v)^2) (cap^2) ∂μ) + ∫ v,(Z v)^2 ∂μ) := by
  have bound v : min ((X v)^2) (cap^2) ≤ 2*(min ((X v-Z v)^2) (cap^2)+(Z v)^2) := by
    by_cases h : (X v-Z v)^2 ≤ cap^2
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith only [sq_nonneg (X v-2*Z v)])
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans (by nlinarith only [sq_nonneg cap,sq_nonneg (Z v)])
  apply (integral_mono_of_nonneg (ae_of_all μ fun v => le_min (sq_nonneg _) (sq_nonneg _))
    ((hi.add hz).const_mul 2) (ae_of_all μ bound)).trans_eq
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi hz]

private theorem clipped_of_eventual_remainder {ε : ℝ} (hε : 0 < ε) {m : ℕ → ℕ}
    (X Z : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → ℝ)
    (polyX : ∀ d, IsPolyFn (X d)) (polyZ : ∀ d, IsPolyFn (Z d)) {A B : ℝ} (hB : 0 ≤ B)
    (HD : ∀ᶠ d : ℕ in atTop, (∫ v,min ((X d v-Z d v)^2) ((d:ℝ)^2) ∂gaussianSample d (m d)) ≤ A*(d:ℝ)^(1+ε/4))
    (HZ : ∀ᶠ d : ℕ in atTop, (∫ v,(Z d v)^2 ∂gaussianSample d (m d)) ≤ B*d) :
    CriticalGram.ClippedSecondMoment (ε/2) X := by
  have big := ((tendsto_rpow_atTop (by positivity : 0<ε/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*(A+B))
  filter_upwards [HD,HZ,big,eventually_ge_atTop 1] with d hd hZ hbig hd₁
  let μ := gaussianSample d (m d)
  have hpX := polyX d
  have hpZ := polyZ d
  have hpD : IsPolyFn (fun v => X d v-Z d v) := by
    simpa only [sub_eq_add_neg,neg_one_mul] using hpX.add (hpZ.smul (-1))
  have hi : Integrable (fun v => min ((X d v-Z d v)^2) ((d:ℝ)^2)) μ :=
    ((hpD.pow 2).integrable).inf (integrable_const _)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd₁
  have dp : (0:ℝ) < d := zero_lt_one.trans_le d1
  have d_le : (d:ℝ) ≤ (d:ℝ)^(1+ε/4) := by
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le d1 (by linarith)
  apply (clipped_of_difference μ (X d) (Z d) d hi (hpZ.pow 2).integrable).trans
  calc _ ≤ 2*(A*((d:ℝ)^(1+ε/4))+B*((d:ℝ)^(1+ε/4))) :=
         mul_le_mul_of_nonneg_left (add_le_add hd (hZ.trans (mul_le_mul_of_nonneg_left d_le hB))) (by norm_num)
       _ = (2*(A+B))*((d:ℝ)^(1+ε/4)) := by ring
       _ ≤ (d:ℝ)^(ε/4) * (d:ℝ)^(1+ε/4) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg dp.le _)
       _ = (d:ℝ)^(1+ε/2) := by rw [←Real.rpow_add dp];congr 1;ring

/-- Clipped second moment of the dual linear Gram score, with the original
unit coefficient and exponent. -/
theorem dual_linear_clipped_of_interfaces {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .linear) := by
  let P := witness hε hu
  have hf : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  obtain ⟨A,hA,HD⟩ := calibrated_collision_trace_sub_erased_rows_clipped hε hu hs hf
  obtain ⟨B,hB,HZ⟩ := calibrated_erased_trace_second hε hu hs hf
  let Z := fun d => firstErasedRowTrace (d:=d) (m:=P.samplePlus d) ε (retainedWith ε P.dualCoefficients P.size d)
  apply clipped_of_eventual_remainder hε (dualGramScore hε hu .linear) Z
    (fun d => by unfold dualGramScore; exact CriticalGram.score_poly _ _ _)
    (fun _ => IsPolyFn.sum _ fun i _ => diagonalContractionSector_poly _ _ _ _ i) hB HD
  filter_upwards [HZ] with d hZ
  let f := retainedWith ε P.dualCoefficients P.size d
  exact hZ (terminalAmplitude (d:=d) ε f) (fun z => occupiedMask z ∧ 3≤ circleRepeats z.2.2)
    (terminalAmplitude_sq ε f) (fun _ h => h.1.1.2)

end EllipsoidFitting.Roadmap.FirstFluctuation
