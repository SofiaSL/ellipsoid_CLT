import roadmap.critical_vertical_table_match
import roadmap.critical_vertical_deep_stems

/-! The signed native band is bounded by four times the total of the second moments
of square blocks in cost and terminal leaf count. Each block has side length
three plus twice the inverse path cap. -/

open MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof MPInverse
  Quantitative.polynomialWitness AngularProjection HorizontalSpaceSupport

open private nativeTerm_poly pieceWeight from roadmap.critical_vertical_native_band

variable {d m : ℕ}

/-- Each block contains consecutive effective row counts and consecutive leaf counts.
The effective row count includes the native stem depth. -/
noncomputable def nativeCell {H : FramedCombination} (a : NativeSlot H d) : ℕ × ℕ :=
  let w := 2*mpLongInverseCap 1280 d 0+3
  (nativePieceCost a.2.val a.1 / w, a.2.val.secondCount / w)

private def color (p : ℕ × ℕ) : Fin 2 × Fin 2 :=
  (⟨p.1 % 2,Nat.mod_lt _ (by decide)⟩,⟨p.2 % 2,Nat.mod_lt _ (by decide)⟩)

private theorem near_blocks {a b W : ℕ} (hab : a ≤ b+W) (hba : b ≤ a+W)
    (hpar : a/(W+1)%2 = b/(W+1)%2) : a/(W+1) = b/(W+1) := by
  have upper (x y : ℕ) (h : x ≤ y+W) : x/(W+1) ≤ y/(W+1)+1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < W+1)).mpr
    have h' := Nat.lt_mul_div_succ y (by omega : 0 < W+1)
    rw [Nat.mul_comm (W+1)] at h'
    rw [Nat.succ_mul]
    omega
  have := upper a b hab
  have := upper b a hba
  omega

private theorem nativeTerm_different_cells (hd : 0 < d) (γ : ℝ) (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (a b : NativeSlot H d)
    (hne : nativeCell a ≠ nativeCell b) (hcol : color (nativeCell a) = color (nativeCell b)) :
    (∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a * nativeTerm v γ H b ∂gaussianSample d m) = 0 := by
  let L := mpLongInverseCap 1280 d 0
  let n := fun a : NativeSlot H d => nativePieceCost a.2.val a.1
  let τ := fun a : NativeSlot H d => nativePieceShape a.2.val a.1
  have hτ := horizontalSpace_support hH _ a.2.property
  have hσ := horizontalSpace_support hH _ b.2.property
  have hs : ¬((n a ≤ n b+(2*L+2) ∧ n b ≤ n a+(2*L+2)) ∧
      nativeTablesCompatible (τ a) (τ b) d m (2*L+2)) := by
    rintro ⟨⟨h₁,h₂⟩,ht⟩
    have hleaf := nativeTablesCompatible_leaf_band hτ hσ a.1 b.1 ht
    apply hne
    apply Prod.ext
    · exact near_blocks h₁ h₂ (congrArg (fun x : Fin 2 × Fin 2 => x.1.val) hcol)
    · exact near_blocks hleaf.1 hleaf.2 (congrArg (fun x : Fin 2 × Fin 2 => x.2.val) hcol)
  simp only [nativeTerm,mul_mul_mul_comm (pieceWeight .. * H _) _ (pieceWeight .. * H _) _,integral_const_mul]
  suffices he : (∫ v : Fin m → Fin d → ℝ,
      frobInner (centeredPath v γ L) ((τ a).toShape.matrix v) *
      frobInner (centeredPath v γ L) ((τ b).toShape.matrix v) ∂gaussianSample d m) = 0 by
    rw [show mpLongInverseCap 1280 d 0 = L from rfl,he,mul_zero]
  by_cases h₁ : n a ≤ n b+(2*L+2)
  · by_cases h₂ : n b ≤ n a+(2*L+2)
    · apply native_piece_cross_moment_zero_of_tables hd hτ hσ
      simpa only [two_mul] using (show ¬ nativeTablesCompatible (τ a) (τ b) d m (2*L+2) from
        fun h => hs ⟨⟨h₁,h₂⟩,h⟩)
    · simpa only [mul_comm] using native_piece_cross_moment_zero (m:=m) hd hσ hτ b.1 a.1 γ γ L L
        (show n a+L+L+2 < n b by omega)
  · exact native_piece_cross_moment_zero hd hτ hσ a.1 b.1 γ γ L L (show n b+L+L+2 < n a by omega)

noncomputable def selectedCellScore (γ : ℝ) (H : FramedCombination) (U : Finset (NativeSlot H d)) (p : ℕ × ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ a ∈ U.filter (fun a : NativeSlot H d => nativeCell a = p), nativeTerm v γ H a

private theorem cell_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (U : Finset (NativeSlot H d)) (p : ℕ × ℕ) :
    IsPolyFn (selectedCellScore (m:=m) (d:=d) γ H U p) :=
  IsPolyFn.sum _ (fun a _ => nativeTerm_poly hd γ H a)

private theorem cell_orthogonal (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) (U : Finset (NativeSlot H d))
    (p q : ℕ × ℕ) (hne : p ≠ q) (hcol : color p = color q) :
    (∫ v : Fin m → Fin d → ℝ, selectedCellScore γ H U p v * selectedCellScore γ H U q v ∂gaussianSample d m) = 0 := by
  have hi (a b : NativeSlot H d) := ((nativeTerm_poly (m:=m) hd γ H a).mul (nativeTerm_poly hd γ H b)).integrable
  simp only [selectedCellScore,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hi a b))]
  apply Finset.sum_eq_zero
  intro b hb
  rw [integral_finsetSum _ (fun a _ => hi a b)]
  apply Finset.sum_eq_zero
  intro a ha
  apply nativeTerm_different_cells hd γ H hH
  · simpa only [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2] using hne
  · simpa only [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2] using hcol

/-- The positive sum of energies of signed cells, over the occupied cells only. -/
noncomputable def selectedCellEnergy (d m : ℕ) (γ : ℝ) (H : FramedCombination) (U : Finset (NativeSlot H d)) : ℝ :=
  ∑ p ∈ U.image nativeCell,
    ∫ v : Fin m → Fin d → ℝ, selectedCellScore γ H U p v ^ 2 ∂gaussianSample d m

/-- The four-color bound applies to any deterministic selection of native terms. -/
theorem selected_second_moment_le_cell_energy (hd : 0 < d) (γ : ℝ) (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (U : Finset (NativeSlot H d)) :
    (∫ v : Fin m → Fin d → ℝ, (∑ a ∈ U, nativeTerm v γ H a)^2 ∂gaussianSample d m)
      ≤ 4*selectedCellEnergy d m γ H U := by
  let J := U.image nativeCell
  let M := fun (p : ℕ × ℕ) (v : Fin m → Fin d → ℝ) => selectedCellScore γ H U p v
  let S := fun (c : Fin 2 × Fin 2) (v : Fin m → Fin d → ℝ) =>
    ∑ p ∈ J.filter (fun p => color p = c), M p v
  let μ := gaussianSample d m
  have hMP (p : ℕ × ℕ) : IsPolyFn (M p) := cell_poly hd γ H U p
  have hSP (c : Fin 2 × Fin 2) : IsPolyFn (S c) := IsPolyFn.sum _ (fun p _ => hMP p)
  have heq (v : Fin m → Fin d → ℝ) : (∑ c, S c v) = ∑ a ∈ U, nativeTerm v γ H a := by
    unfold S
    rw [Finset.sum_fiberwise_of_maps_to (g:=color) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_fiberwise_of_maps_to (g:=nativeCell) (fun a ha => Finset.mem_image_of_mem _ ha) _
  have hdiag (c : Fin 2 × Fin 2) : (∫ v, S c v ^2 ∂μ) =
      ∑ p ∈ J.filter (fun p => color p = c), ∫ v, M p v ^2 ∂μ := by
    simp only [S,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => ((hMP q).mul (hMP p)).integrable))]
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_finsetSum _ (fun q _ => ((hMP q).mul (hMP p)).integrable)]
    apply Finset.sum_eq_single_of_mem p hp
    intro q hq hne
    exact cell_orthogonal hd γ H hH U q p hne ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hp).2.symm)
  simp_rw [←heq]
  calc
    _ ≤ ∫ v, 4*(∑ c, S c v^2) ∂μ := by
      apply integral_mono ((IsPolyFn.sum Finset.univ (fun c _ => hSP c)).pow 2).integrable
        ((IsPolyFn.sum Finset.univ (fun c _ => (hSP c).pow 2)).smul 4).integrable
      intro v
      exact (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun c => S c v)).trans_eq (by simp)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun c _ => ((hSP c).pow 2).integrable)]
      change 4*(∑ c, ∫ v, S c v^2 ∂μ) = _
      simp_rw [hdiag]
      rw [Finset.sum_fiberwise_of_maps_to (g:=color) (fun _ _ => Finset.mem_univ _)]
      rfl

noncomputable abbrev nativeCellScore (γ : ℝ) (H : FramedCombination) (p : ℕ × ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ := selectedCellScore γ H Finset.univ p v

noncomputable abbrev nativeCellEnergy (d m : ℕ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  selectedCellEnergy d m γ H Finset.univ

/-- Four parity classes bound the entire native band by signed within-cell energies. -/
theorem nativeBandSum_le_cellEnergy (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    nativeBandSum d m γ H ≤ 4*nativeCellEnergy d m γ H := by
  have he := native_second_moment_band (m:=m) hd γ H hH
  change (∫ v, nativePathScalar v γ H ^2 ∂gaussianSample d m) = ((d:ℝ)⁻¹)^2 * nativeBandSum d m γ H at he
  simp_rw [nativePathScalar_sum,mul_pow] at he
  rw [integral_const_mul] at he
  rw [←mul_left_cancel₀ (by positivity : ((d:ℝ)⁻¹)^2 ≠ 0) he]
  exact selected_second_moment_le_cell_energy hd γ H hH Finset.univ

open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private piece_as_word from roadmap.critical_vertical_native_band

private theorem leaf_count_le_piece_cost {N : ℕ} {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (a : Option (Fin (N+1))) :
    τ.secondCount ≤ nativePieceCost τ a := by
  have hbase : τ.secondCount ≤ τ.squares := by
    obtain ⟨j,_,ts,_,rfl⟩ := hτ
    simp only [FramedShape.chain_secondCount,FramedShape.chain_squares,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    exact Finset.sum_le_sum fun i _ => BipartiteShape.indexTwoCount_le_squares (Cactus.outgoingAssignment (ts i))
      (Cactus.encode_parentPairs (ts i))
  cases a <;> simp only [nativePieceCost] <;> omega

private theorem nativeTerm_mean_zero (hd : 0 < d) (γ : ℝ) (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (a : NativeSlot H d)
    (h : mpLongInverseCap 1280 d 0+1 < nativePieceCost a.2.val a.1) :
    (∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a ∂gaussianSample d m) = 0 := by
  obtain ⟨j,f,w,hj,hw,hcost⟩ := piece_as_word (horizontalSpace_support hH _ a.2.property) a.1
  unfold nativeTerm
  rw [integral_const_mul,←hw,word_centered_path_mean_zero hd hj w γ _ (by rwa [hcost]),mul_zero]

/-- All cells except the first have exactly zero mean. Inside the first cell only
the terms with at most L+1 rows can have nonzero mean. -/
theorem nativeCellScore_mean_zero (hd : 0 < d) (γ : ℝ) (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (p : ℕ × ℕ) (hp : p ≠ (0,0)) :
    (∫ v : Fin m → Fin d → ℝ, nativeCellScore γ H p v ∂gaussianSample d m) = 0 := by
  unfold nativeCellScore selectedCellScore
  rw [integral_finsetSum _ (fun a _ => (nativeTerm_poly hd γ H a).integrable)]
  apply Finset.sum_eq_zero
  intro a ha
  apply nativeTerm_mean_zero hd γ H hH a
  by_contra! hc
  apply hp
  rw [←(Finset.mem_filter.mp ha).2]
  apply Prod.ext
  · exact Nat.div_eq_of_lt (by omega)
  · have ht := leaf_count_le_piece_cost (horizontalSpace_support hH _ a.2.property) a.1
    exact Nat.div_eq_of_lt (by omega)

/-- A power saving on the positive sum of within-cell energies suffices for the
same scalar bound as the signed band criterion. -/
theorem native_band_power_of_cell_energy {ε β η A : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hη : 0 < η) (hA : 0 ≤ A)
    (hc : ∀ᶠ d in atTop, nativeCellEnergy d (m d) (aspect d (m d)) (source ε c (witness hε hu).size d)
      ≤ A*(d:ℝ)^(2+2*β-η)) :
    NativeBandPower β ε m c (witness hε hu).size := by
  refine ⟨η,4*A,hη,by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,hc] with d h hB
  have hH : source ε c (witness hε hu).size d ∈ horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h.2.2.1)
  exact (nativeBandSum_le_cellEnergy h.1 _ _ hH).trans
    ((mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

open VerticalRawEvaluation HorizontalMPEvolution
open private sum_right from roadmap.critical_chain_orthogonality
open private pair_smul_right from roadmap.critical_vertical_scalar_polynomial
open private short_cap_room from roadmap.critical_vertical_deep_stems

private def keepShort (T : ℕ) {N : ℕ} : Option (Fin (N+1)) → Prop
  | none => True
  | some l => l.val < T

noncomputable def shortSlots (H : FramedCombination) (d : ℕ) : Finset (NativeSlot H d) :=
  Finset.univ.filter fun a => keepShort ⌈4*Real.log (d:ℝ)⌉₊ a.1

private theorem short_scalar_sum (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ ≠ 1)
    (H : FramedCombination) (hlog : 1 ≤ Real.log (d:ℝ)) :
    shortNativeScalar v γ H = (d:ℝ)⁻¹ * ∑ a ∈ shortSlots H d, nativeTerm v γ H a := by
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  let T := ⌈4*Real.log (d:ℝ)⌉₊
  let P := centeredPath v γ (mpLongInverseCap 1280 d 0)
  have hcap : T+2 ≤ N := short_cap_room hlog
  rw [shortNativeScalar,frobInner_smul_left]
  congr 1
  simp only [shortSlots,Finset.sum_filter,verticalLevel,evaluateFramed,Finsupp.linearCombination_apply,
    Finsupp.sum,frobInner_add_right,sum_right,pair_smul_right]
  rw [Fintype.sum_prod_type,Fintype.sum_option,add_comm]
  congr 1
  · simp only [keepShort,ite_true,nativeTerm,pieceWeight,nativePieceShape,Finset.mul_sum,mul_assoc]
    exact (Finset.sum_coe_sort H.support _).symm
  · let F := fun l => ∑ τ ∈ H.support, H τ*((-1:ℝ)^l*frobInner P ((FramedShape.stem l τ.wrap).toShape.matrix v))
    change ∑ l ∈ Finset.range T, F l = _
    have hre : (Finset.range (N+1)).filter (fun l => l < T) = Finset.range T := by
      ext l
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [←hre,Finset.sum_filter,←Fin.sum_univ_eq_sum_range (fun l => if l < T then F l else 0) (N+1)]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < T
    · have hl' : l.val < ⌈4*Real.log (d:ℝ)⌉₊ := hl
      simp only [keepShort,hl,hl',ite_true,F,nativeTerm,pieceWeight,nativePieceShape]
      rw [←Finset.sum_coe_sort H.support]
      have hcoeff : rawPathCutMultiplier γ N l.val = 1 := rawPathCutMultiplier_eq_one _ hγ (by omega)
      apply Finset.sum_congr rfl
      intro τ _
      change _ = (rawPathCutMultiplier γ N l.val * _ * _) * _
      rw [hcoeff,one_mul]
      dsimp only [P]
      ring
    · have hl' : ¬ l.val < ⌈4*Real.log (d:ℝ)⌉₊ := hl
      simp only [keepShort,hl,hl',ite_false,Finset.sum_const_zero]

/-- Positive energy criterion restricted to the actual short prefix. Every source
term is retained. Only stems of depth less than ceil(4 log d) enter a cell. -/
def ShortCellPower (β ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ η A : ℝ, 0 < η ∧ 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop,
    let H := source ε c S d
    selectedCellEnergy d (m d) (aspect d (m d)) H (shortSlots H d) ≤ A*(d:ℝ)^(2+2*β-η)

/-- The cell test, with deep stems removed unconditionally, suffices for the
full vertical native polynomial on each calibrated sample. -/
theorem native_path_of_short_cell_power {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hβ : 0 < β)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hpow : ShortCellPower β ε m c (witness hε hu).size) :
    NativePathPower β ε m c (witness hε hu).size := by
  obtain ⟨η,A,hη,hA,hB⟩ := hpow
  apply native_path_of_short_scalar hε hu hs hβ fam (M:=1) zero_le_one
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have ht := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4*A)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range,hB,hlog] with d h hg hb hl
  let H := source ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let U := shortSlots H d
  let V := fun (v : Fin (m d) → Fin d → ℝ) => ∑ a ∈ U, nativeTerm v γ H a
  let Z := fun (v : Fin (m d) → Fin d → ℝ) => shortNativeScalar v γ H
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ h.2.2.1)
  have hZ (v : Fin (m d) → Fin d → ℝ) : Z v = (d:ℝ)⁻¹ * V v := short_scalar_sum v (by dsimp [γ];linarith [hg.2]) H hl
  have hM : (∫ v, |Z v|^2 ∂gaussianSample d (m d)) ≤
      ((d:ℝ)⁻¹)^2 * ((4*A)*(d:ℝ)^(2+2*β-η)) := by
    simp_rw [sq_abs,hZ,mul_pow,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (selected_second_moment_le_cell_energy h.1 γ H hH U).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  have hI : Integrable (fun v => |Z v|^2) (gaussianSample d (m d)) := by
    simp_rw [sq_abs,hZ]
    exact (((IsPolyFn.sum U fun a _ => nativeTerm_poly h.1 γ H a).smul _).pow 2).integrable
  have hp := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    (fun v => |Z v|) (fun _ => abs_nonneg _) 2 hI ((d:ℝ)^β) _ (Real.rpow_pos_of_pos hd0 _) hM
  simp only [one_mul,not_le]
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  rw [←Real.rpow_natCast ((d:ℝ)^β) 2,←Real.rpow_mul hd0.le,←Real.rpow_natCast ((d:ℝ)⁻¹) 2,
    ←Real.rpow_neg_one,←Real.rpow_mul hd0.le]
  change _ ≤ (4*A)*(d:ℝ)^(-η)
  rw [show (d:ℝ)^(-1*(2:ℕ):ℝ)*((4*A)*(d:ℝ)^(2+2*β-η)) =
    (4*A)*((d:ℝ)^(-1*(2:ℕ):ℝ)*(d:ℝ)^(2+2*β-η)) by ring,←Real.rpow_add hd0,mul_div_assoc,←Real.rpow_sub hd0]
  apply le_of_eq
  congr 2
  push_cast
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
