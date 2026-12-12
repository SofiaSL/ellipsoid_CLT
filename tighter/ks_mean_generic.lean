import tighter.ks_mean_fubini

/-!
# Domain-generic KS mean-bound chain (worker A02)

The reduction `KSMeanBound ⇐ KSRowStep ⇐ (conditional per-row bound)` of
`tighter/ks_mean_bound.lean` / `tighter/ks_mean_fubini.lean`, for an arbitrary domain `D ∋ I` with a
barrier `B` (`B ≥ 0` on `D`, `B(I) = 0`, `B` continuous on `D`), an arbitrary actual point law `P`
and a continuous feature map `φ` with `E⟨φ(w), I⟩² < ∞`. Instances: the upper side
(`traceDomain`, `logDetBarrier`, `gaussianPoint`, `rowFeatW`) and the lower side
(`boxDomain`, `boxBarrier`, `stdGaussianPoint`, `quadFeature`).
-/

open MeasureTheory ProbabilityTheory Finset Filter

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper
open EllipsoidFitting.TighterWindow.KSMean (Row)

variable {d n : ℕ} (D : Set (SqMat d)) (B : SqMat d → ℝ) (P : Measure (Fin d → ℝ))
  (φ : (Fin d → ℝ) → SqMat d)

/-- `Φ_Z(D, B; β, γ)` with the A06 Frobenius pairing. -/
noncomputable def PhiD (β γ : ℝ) (Z : Fin n → SqMat d) : ℝ :=
  barrierPhi D TighterWindow.frobPair frobRidge B Z β γ

/-- Joint space: actual rows `∼ P`, Gaussian design rows. -/
noncomputable def jointG (n : ℕ) : Measure ((Fin n → Fin d → ℝ) × (Fin n → MatE d)) :=
  (Measure.pi fun _ : Fin n => P).prod (designMeasure (MatE d) n)

/-- The per-row Lindeberg step, generic. -/
def RowStepG (n : ℕ) (β γ e : ℝ) : Prop :=
  ∀ i < n, |∫ ω, PhiD D B β γ (hybrid (fun j => φ (ω.1 j)) (featG ω.2) (i + 1)) ∂jointG P n -
    ∫ ω, PhiD D B β γ (hybrid (fun j => φ (ω.1 j)) (featG ω.2) i) ∂jointG P n| ≤ e

variable {D B P φ}

theorem phiD_nonneg (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (Z : Fin n → SqMat d) : 0 ≤ PhiD D B β γ Z := by
  have : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  unfold PhiD barrierPhi
  exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (hB0 _ p.1.2))

theorem phiD_le_anchor (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (Z : Fin n → SqMat d) :
    PhiD D B β γ Z ≤ objF TighterWindow.frobPair frobRidge Z β 1 0 := by
  have h1 := barrierPhi_le (pair := TighterWindow.frobPair) (Z := Z) hβ hγ frobRidge_nonneg hB0 hD1 0
  rw [hB1, mul_zero, add_zero] at h1
  exact h1

/-- Measurability of `ω ↦ Φ_{Z(ω)}(D, B; β, γ)` for a continuous feature map. -/
theorem measurable_phiD_comp {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R)
    (hBc : ContinuousOn B D) (Zf : Ω → Fin n → SqMat d) (hZ : Continuous Zf) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun ω => PhiD D B β γ (Zf ω) := by
  have hne0 : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  set I : Ω → D × ℝ → ℝ := fun ω p =>
    objF TighterWindow.frobPair frobRidge (Zf ω) β p.1 p.2 + γ * B (p.1 : SqMat d)
  have hBp : Continuous fun p : D × ℝ => B (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 hBc).comp continuous_fst
  have hθ : Continuous fun p : D × ℝ => (p.1 : SqMat d) :=
    continuous_subtype_val.comp continuous_fst
  have hpar : ∀ ω, Continuous (I ω) := by
    intro ω
    have hs : Continuous fun p : D × ℝ =>
        ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    have hr : Continuous fun p : D × ℝ => frobRidge (p.1 : SqMat d) :=
      continuous_frobRidge.comp hθ
    show Continuous fun p : D × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul (hr.add (continuous_snd.pow 2)))).add
      (continuous_const.mul hBp)
  have hsam : ∀ p, Continuous fun ω => I ω p := by
    intro p
    have hs : Continuous fun ω =>
        ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        ((continuous_apply i).comp hZ))).pow 2
    show Continuous fun ω =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - TighterWindow.frobPair (Zf ω i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : (fun ω => PhiD D B β γ (Zf ω)) = fun ω => ⨅ s : S, I ω s := by
    funext ω
    exact iInf_eq_iInf_dense (hpar ω) (bddBelow_barrier hβ hγ frobRidge_nonneg hB0) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

/-! ### Integrability and the telescoped mean bound -/

/-- Standing hypotheses on the domain, barrier and feature law (a plain conjunction). -/
def GenData (D : Set (SqMat d)) (B : SqMat d → ℝ) (P : Measure (Fin d → ℝ))
    (φ : (Fin d → ℝ) → SqMat d) : Prop :=
  (1 : SqMat d) ∈ D ∧ (∀ R ∈ D, 0 ≤ B R) ∧ B 1 = 0 ∧ ContinuousOn B D ∧ Continuous φ ∧
    Integrable (fun w => (TighterWindow.frobPair (φ w) 1) ^ 2) P

theorem GenData.one_mem (h : GenData D B P φ) : (1 : SqMat d) ∈ D := h.1
theorem GenData.nonneg (h : GenData D B P φ) : ∀ R ∈ D, 0 ≤ B R := h.2.1
theorem GenData.at_one (h : GenData D B P φ) : B 1 = 0 := h.2.2.1
theorem GenData.cont (h : GenData D B P φ) : ContinuousOn B D := h.2.2.2.1
theorem GenData.feat_cont (h : GenData D B P φ) : Continuous φ := h.2.2.2.2.1
theorem GenData.anchor_int (h : GenData D B P φ) :
    Integrable (fun w => (TighterWindow.frobPair (φ w) 1) ^ 2) P := h.2.2.2.2.2

theorem integrable_anchor_P [IsProbabilityMeasure P] (hg : GenData D B P φ) (β : ℝ) :
    Integrable (fun v : Fin n → Fin d → ℝ =>
      objF TighterWindow.frobPair frobRidge (fun j => φ (v j)) β 1 0) (Measure.pi fun _ : Fin n => P) := by
  unfold objF
  have hs : Integrable (fun v : Fin n → Fin d → ℝ =>
      ∑ j, ((0 : ℝ) - TighterWindow.frobPair (φ (v j)) 1) ^ 2) (Measure.pi fun _ : Fin n => P) :=
    integrable_finsetSum _ fun j _ => by
      have := (measurePreserving_eval (fun _ : Fin n => P) j).integrable_comp_of_integrable
        hg.anchor_int
      refine this.congr (ae_of_all _ fun v => ?_)
      simp only [Function.comp_apply, zero_sub, neg_sq]
  exact (hs.const_mul _).add (integrable_const _)

theorem continuous_hybrid_gen (hg : GenData D B P φ) (i : ℕ) :
    Continuous fun ω : (Fin n → Fin d → ℝ) × (Fin n → MatE d) =>
      hybrid (fun j => φ (ω.1 j)) (featG ω.2) i := by
  refine continuous_pi fun j => ?_
  simp only [hybrid]
  split_ifs
  · exact hg.feat_cont.comp ((continuous_apply j).comp continuous_fst)
  · exact (continuous_apply j).comp (continuous_featG.comp continuous_snd)

theorem integrable_hybrid_gen [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : ℕ) :
    Integrable (fun ω => PhiD D B β γ (hybrid (fun j => φ (ω.1 j)) (featG ω.2) i))
      (jointG P n) := by
  have hW := (integrable_anchor_P (n := n) hg β).comp_fst (designMeasure (MatE d) n)
  have hG := (KSMean.integrable_anchor_G (n := n) hd hβ).comp_snd (Measure.pi fun _ : Fin n => P)
  refine Integrable.mono' (hW.add hG)
    (measurable_phiD_comp hg.one_mem hg.nonneg hg.cont _ (continuous_hybrid_gen hg i) hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phiD_nonneg hg.one_mem hg.nonneg hβ hγ _)]
  exact (phiD_le_anchor hg.one_mem hg.nonneg hg.at_one hβ hγ _).trans
    (KSMean.objF_hybrid_le hβ _ _ i)

/-- **KS (25) from the per-row step (generic).** -/
theorem ksMeanBound_of_rowStepG [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d)
    {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hstep : RowStepG D B P φ n β γ e) :
    KSMeanBound (Measure.pi fun _ : Fin n => P) (designMeasure (MatE d) n) D B β γ
      (fun v i => φ (v i)) (fun X => featG (d := d) X) (n * e) := by
  have h := abs_integral_sub_le_mul (μ := jointG P n) (fun Z => PhiD D B β γ Z)
    (fun ω j => φ (ω.1 j)) (fun ω => featG ω.2) (fun i _ => integrable_hybrid_gen hg hd hβ hγ i) e
    hstep
  unfold KSMeanBound
  have e1 := integral_fun_fst (μ := Measure.pi fun _ : Fin n => P) (ν := designMeasure (MatE d) n)
    (fun v => PhiD D B β γ (fun j => φ (v j)))
  have e2 := integral_fun_snd (μ := Measure.pi fun _ : Fin n => P) (ν := designMeasure (MatE d) n)
    (fun X => PhiD D B β γ (featG (d := d) X))
  simp only [probReal_univ, one_smul] at e1 e2
  unfold jointG at h
  rw [e1, e2] at h
  exact h

/-! ### Conditioning on the frozen rows (generic) -/

/-- Row law: actual point `∼ P` and a Gaussian design row. -/
noncomputable def rowLawG (P : Measure (Fin d → ℝ)) : Measure (Row d) := P.prod (stdGaussian (MatE d))

instance [IsProbabilityMeasure P] : IsProbabilityMeasure (rowLawG P) := by
  unfold rowLawG; infer_instance

/-- Law of the actual row feature. -/
noncomputable def lawWg (P : Measure (Fin d → ℝ)) (φ : (Fin d → ℝ) → SqMat d) : Measure (SqMat d) :=
  P.map φ


/-- The hybrid array `Z^[i]` of a configuration of rows. -/
noncomputable def hybRowsG (φ : (Fin d → ℝ) → SqMat d) (x : Fin n → Row d) (i : ℕ) : Fin n → SqMat d :=
  hybrid (fun j => φ (x j).1) (fun j => KSMean.rowFeatG d (x j).2) i

/-- `Φ` of the hybrid `Z^[i]` with its row `i` replaced by `z`. -/
noncomputable def psiRowG (D : Set (SqMat d)) (B : SqMat d → ℝ) (φ : (Fin d → ℝ) → SqMat d)
    (β γ : ℝ) (x : Fin n → Row d) (i : Fin n) (z : SqMat d) : ℝ :=
  barrierPhi D TighterWindow.frobPair frobRidge B
    (Function.update (hybRowsG φ x i) i z) β γ

theorem hybRowsG_update_succ (x : Fin n → Row d) (i : Fin n) (y : Row d) :
    hybRowsG φ (Function.update x i y) (i + 1) =
      Function.update (hybRowsG φ x i) i (φ y.1) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [hybRowsG, hybrid]
  · have hji : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    have : ((j : ℕ) < i + 1) ↔ ((j : ℕ) < i) := by omega
    simp [hybRowsG, hybrid, Function.update_of_ne hj, this]

theorem hybRowsG_update_self (x : Fin n → Row d) (i : Fin n) (y : Row d) :
    hybRowsG φ (Function.update x i y) i =
      Function.update (hybRowsG φ x i) i (KSMean.rowFeatG d y.2) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [hybRowsG, hybrid]
  · simp [hybRowsG, hybrid, Function.update_of_ne hj]

theorem measurePreserving_rowsG (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (MatE d) (Fin n))
      (Measure.pi fun _ : Fin n => rowLawG P) (jointG P n) := by
  unfold jointG designMeasure rowLawG
  exact measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => P)
    (fun _ => stdGaussian (MatE d))

theorem measurable_psiRowG (hg : GenData D B P φ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (i : Fin n) :
    Measurable (psiRowG D B φ β γ x i) := by
  have hc : Continuous fun z : SqMat d => Function.update (hybRowsG φ x i) i z := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hj]; exact continuous_const
  exact measurable_phiD_comp hg.one_mem hg.nonneg hg.cont _ hc hβ hγ

theorem integral_jointG_eq_rows [IsProbabilityMeasure P] {β γ : ℝ} (i : ℕ) :
    ∫ ω, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybrid (fun j => φ (ω.1 j)) (featG ω.2) i) β γ ∂jointG P n =
      ∫ x, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybRowsG φ x i) β γ ∂Measure.pi fun _ : Fin n => rowLawG P := by
  set g : ((Fin n → Fin d → ℝ) × (Fin n → MatE d)) → ℝ := fun ω => barrierPhi D TighterWindow.frobPair frobRidge B (hybrid (fun j => φ (ω.1 j)) (featG ω.2) i) β γ
  have h := (measurePreserving_rowsG P n).integral_comp' g
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [g, KSMean.arrowProd_apply]
  rfl

theorem integrable_rowsG [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : ℕ) :
    Integrable (fun x => barrierPhi D TighterWindow.frobPair frobRidge B (hybRowsG φ x i) β γ) (Measure.pi fun _ : Fin n => rowLawG P) := by
  have h := ((measurePreserving_rowsG P n).integrable_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (MatE d) (Fin n)).measurableEmbedding).2
    (integrable_hybrid_gen (n := n) hg hd hβ hγ i)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply, KSMean.arrowProd_apply]
  rfl

theorem inner_succ_eqG [IsProbabilityMeasure P] (hg : GenData D B P φ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (ii : Fin n) :
    ∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
      (hybRowsG φ (Function.update x ii y) ((ii : ℕ) + 1)) β γ ∂rowLawG P =
      ∫ z, psiRowG D B φ β γ x ii z ∂lawWg P φ := by
  have h := integral_fun_fst (μ := P) (ν := stdGaussian (MatE d))
    (fun w => psiRowG D B φ β γ x ii (φ w))
  simp only [probReal_univ, one_smul] at h
  rw [lawWg, integral_map hg.feat_cont.measurable.aemeasurable
    (measurable_psiRowG hg hβ hγ x ii).aestronglyMeasurable, ← h]
  unfold rowLawG
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hybRowsG_update_succ, psiRowG]

theorem inner_self_eqG [IsProbabilityMeasure P] (hg : GenData D B P φ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (ii : Fin n) :
    ∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
      (hybRowsG φ (Function.update x ii y) (ii : ℕ)) β γ ∂rowLawG P =
      ∫ z, psiRowG D B φ β γ x ii z ∂KSMean.lawG d := by
  have h := integral_fun_snd (μ := P) (ν := stdGaussian (MatE d))
    (fun X => psiRowG D B φ β γ x ii (KSMean.rowFeatG d X))
  simp only [probReal_univ, one_smul] at h
  rw [KSMean.lawG, integral_map KSMean.continuous_rowFeatG.measurable.aemeasurable
    (measurable_psiRowG hg hβ hγ x ii).aestronglyMeasurable, ← h]
  unfold rowLawG
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hybRowsG_update_self, psiRowG]

/-- **Conditioning.** A uniform bound on the one-row comparison with all other rows frozen gives
the per-row Lindeberg step `KSRowStep`. -/
theorem rowStepG_of_conditional' [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d) {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ef : Fin n → (Fin n → Row d) → ℝ)
    (hef : ∀ i, Integrable (ef i) (Measure.pi fun _ : Fin n => rowLawG P))
    (hefe : ∀ i, ∫ x, ef i x ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ e)
    (hcond : ∀ (i : Fin n) (x : Fin n → Row d),
      |∫ z, psiRowG D B φ β γ x i z ∂lawWg P φ - ∫ z, psiRowG D B φ β γ x i z ∂KSMean.lawG d| ≤ ef i x) :
    RowStepG D B P φ n β γ e := by
  intro i hi
  simp only [PhiD]
  set ii : Fin n := ⟨i, hi⟩
  have j1 := integrable_rowsG (n := n) hg hd hβ hγ (i + 1)
  have j0 := integrable_rowsG (n := n) hg hd hβ hγ i
  rw [integral_jointG_eq_rows, integral_jointG_eq_rows,
    integral_pi_update (fun _ : Fin n => rowLawG P) ii j1,
    integral_pi_update (fun _ : Fin n => rowLawG P) ii j0]
  have a1 := KSMean.integrable_pi_update_inner (fun _ : Fin n => rowLawG P) ii j1
  have a0 := KSMean.integrable_pi_update_inner (fun _ : Fin n => rowLawG P) ii j0
  rw [← integral_sub a1 a0]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ x : Fin n → Row d,
      |(∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybRowsG φ (Function.update x ii y) (i + 1)) β γ ∂rowLawG P) -
       ∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybRowsG φ (Function.update x ii y) i) β γ ∂rowLawG P| ≤ ef ii x := by
    intro x
    have e1 := inner_succ_eqG hg hβ hγ x ii
    have e0 := inner_self_eqG hg hβ hγ x ii
    simp only [ii] at e1 e0
    rw [e1, e0]
    exact hcond ii x
  calc ∫ x, |(∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybRowsG φ (Function.update x ii y) (i + 1)) β γ ∂rowLawG P) -
       ∫ y, barrierPhi D TighterWindow.frobPair frobRidge B
        (hybRowsG φ (Function.update x ii y) i) β γ ∂rowLawG P| ∂(Measure.pi fun _ : Fin n => rowLawG P)
      ≤ ∫ x, ef ii x ∂(Measure.pi fun _ : Fin n => rowLawG P) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hef ii)
          (ae_of_all _ hb)
    _ ≤ e := hefe ii

theorem rowStepG_of_conditional [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d) {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hcond : ∀ (i : Fin n) (x : Fin n → Row d),
      |∫ z, psiRowG D B φ β γ x i z ∂lawWg P φ - ∫ z, psiRowG D B φ β γ x i z ∂KSMean.lawG d| ≤ e) :
    RowStepG D B P φ n β γ e :=
  rowStepG_of_conditional' hg hd hβ hγ (fun _ _ => e) (fun _ => integrable_const e)
    (fun _ => by simp) hcond

/-- Named per-row hypothesis: for every row `i` and frozen configuration `x`, the insertion cost
`Δ = psiRow x i - m` (for some leave-one-out value `m`) has the KS structure of Prop. 2.14 / 2.16
with residual `r`, leverage `ℓ ≥ 0`, mean leverage `ℓ̄ ≥ 0`, (38) bound `M₄`, Prop. 2.16 bound `V`. -/
def RowLocalG (D : Set (SqMat d)) (B : SqMat d → ℝ) (P : Measure (Fin d → ℝ))
    (φ : (Fin d → ℝ) → SqMat d) (n : ℕ) (β γ : ℝ) (M₄ : Fin n → (Fin n → Row d) → ℝ) (V : ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → Row d), ∃ (m ℓbar : ℝ) (r ℓ : SqMat d → ℝ),
    0 ≤ ℓbar ∧ (∀ z, 0 ≤ ℓ z) ∧
    (∀ z, r z ^ 4 ≤ n * γ → |(psiRowG D B φ β γ x i z - m) - r z ^ 2 / (2 * (n + ℓ z))| ≤
      2 * |r z| ^ 3 / (√γ * n * √n)) ∧
    (∀ z, 0 ≤ psiRowG D B φ β γ x i z - m) ∧ (∀ z, psiRowG D B φ β γ x i z - m ≤ r z ^ 2 / (2 * n)) ∧
    Integrable (psiRowG D B φ β γ x i) (lawWg P φ) ∧ Integrable (psiRowG D B φ β γ x i) (KSMean.lawG d) ∧
    Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) (lawWg P φ) ∧
    Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) (KSMean.lawG d) ∧
    Integrable (fun z => r z ^ 2) (lawWg P φ) ∧ Integrable (fun z => r z ^ 2) (KSMean.lawG d) ∧
    Integrable (fun z => r z ^ 4) (lawWg P φ) ∧ Integrable (fun z => r z ^ 4) (KSMean.lawG d) ∧
    Integrable (fun z => (ℓ z - ℓbar) ^ 2) (lawWg P φ) ∧ Integrable (fun z => (ℓ z - ℓbar) ^ 2) (KSMean.lawG d) ∧
    ∫ z, r z ^ 2 ∂lawWg P φ = ∫ z, r z ^ 2 ∂KSMean.lawG d ∧
    ∫ z, r z ^ 4 ∂lawWg P φ ≤ M₄ i x ∧ ∫ z, r z ^ 4 ∂KSMean.lawG d ≤ M₄ i x ∧
    ∫ z, (ℓ z - ℓbar) ^ 2 ∂lawWg P φ ≤ V ∧ ∫ z, (ℓ z - ℓbar) ^ 2 ∂KSMean.lawG d ≤ V

instance [IsProbabilityMeasure P] : IsProbabilityMeasure (lawWg P φ) := by
  unfold lawWg; infer_instance

/-- `KSRowLocal` gives `KSRowStep` with the explicit per-row error
`4(1 + 2 M̄₄)/(√γ n √n) + √V · S̄/n²`, where `M̄₄ ≥ ∫ M₄(x)` and `S̄ ≥ ∫ √M₄(x)` over the frozen rows. -/
theorem rowStepG_of_local [IsProbabilityMeasure P] (hg : GenData D B P φ) (hd : 0 < d) (hn : 0 < n) {β γ V M4bar Sbar : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hV : 0 < V) (M₄ : Fin n → (Fin n → Row d) → ℝ) (hM : ∀ i x, 0 < M₄ i x)
    (hMi : ∀ i, Integrable (M₄ i) (Measure.pi fun _ : Fin n => rowLawG P))
    (hSi : ∀ i, Integrable (fun x => Real.sqrt (M₄ i x)) (Measure.pi fun _ : Fin n => rowLawG P))
    (hMb : ∀ i, ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ M4bar)
    (hSb : ∀ i, ∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ Sbar)
    (hloc : RowLocalG D B P φ n β γ M₄ V) :
    RowStepG D B P φ n β γ (2 * (2 * (1 + 2 * M4bar) / (√γ * n * √n)) +
      Real.sqrt V * Sbar / n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < √γ * n * √n := by
    have := Real.sqrt_pos.2 hγ; have := Real.sqrt_pos.2 hn'; positivity
  set ef : Fin n → (Fin n → Row d) → ℝ := fun i x =>
    2 * (2 * (1 + 2 * M₄ i x) / (√γ * n * √n)) + Real.sqrt V * Real.sqrt (M₄ i x) / n ^ 2
  refine rowStepG_of_conditional' hg hd hβ hγ.le ef (fun i => ?_) (fun i => ?_) (fun i x => ?_)
  · exact ((((integrable_const 1).add ((hMi i).const_mul 2)).const_mul 2).div_const _
      |>.const_mul 2).add (((hSi i).const_mul _).div_const _)
  · have e1 : ∫ x, ef i x ∂(Measure.pi fun _ : Fin n => rowLawG P) =
        2 * (2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLawG P)) / (√γ * n * √n)) +
          Real.sqrt V * (∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLawG P)) / n ^ 2 := by
      simp only [ef]
      rw [integral_add, integral_const_mul, integral_div, integral_const_mul, integral_add,
        integral_const_mul, integral_div, integral_const_mul]
      · simp
      · exact integrable_const 1
      · exact (hMi i).const_mul 2
      · exact ((((integrable_const 1).add ((hMi i).const_mul 2)).const_mul 2).div_const _).const_mul 2
      · exact ((hSi i).const_mul _).div_const _
    rw [e1]
    have a := hMb i
    have b := hSb i
    have hsv := Real.sqrt_nonneg V
    have c1 : 2 * (2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLawG P)) /
        (√γ * n * √n)) ≤ 2 * (2 * (1 + 2 * M4bar) / (√γ * n * √n)) := by
      have := div_le_div_of_nonneg_right (show 2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi
        fun _ : Fin n => rowLawG P)) ≤ 2 * (1 + 2 * M4bar) by linarith) hden.le
      linarith
    have c2 : Real.sqrt V * (∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLawG P)) /
        n ^ 2 ≤ Real.sqrt V * Sbar / n ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b hsv) (by positivity)
    linarith
  · obtain ⟨m, ℓbar, r, ℓ, hℓbar, hℓ, hl, h0, h1, iW, iG, qW, qG, r2W, r2G, r4W, r4G, vW, vG,
      hmatch, m4W, m4G, vbW, vbG⟩ := hloc i x
    have key := KSMean.row_step_of_loc (lawWg P φ) (KSMean.lawG d) hn' hγ (fun z => psiRowG D B φ β γ x i z - m) r ℓ ℓbar
      hℓ hℓbar (hM i x) hV hl h0 h1 (iW.sub (integrable_const m)) (iG.sub (integrable_const m))
      qW qG r2W r2G r4W r4G vW vG hmatch m4W m4G vbW vbG
    rw [integral_sub iW (integrable_const m), integral_sub iG (integrable_const m)] at key
    simp only [integral_const, probReal_univ, one_smul] at key
    have : (∫ z, psiRowG D B φ β γ x i z ∂lawWg P φ - m) - (∫ z, psiRowG D B φ β γ x i z ∂KSMean.lawG d - m) =
        ∫ z, psiRowG D B φ β γ x i z ∂lawWg P φ - ∫ z, psiRowG D B φ β γ x i z ∂KSMean.lawG d := by ring
    rw [this] at key
    refine key.trans (le_of_eq ?_)
    simp only [ef]
    rw [Real.sqrt_mul (hM i x).le]
    ring

end EllipsoidFitting.TighterWindow.KSMeanGen
