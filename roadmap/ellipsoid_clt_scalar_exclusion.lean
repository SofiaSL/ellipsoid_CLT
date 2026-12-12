import roadmap.ellipsoid_clt_narrow_cavity

/-!
# Two independent constraints on an approximately scalar witness

Eliminating the common scalar gives a measurable compatibility test for a pair
of rows. Conditioning on both joint directions leaves independent inverse radii,
so the probability of passing the test is controlled by one radial interval. Applying
the test to disjoint pairs shows that all critical replacement backgrounds simultaneously
exclude witnesses within Frobenius distance `1/(128 d √d)` of any scalar matrix
with probability tending to one.
-/

noncomputable section
open MeasureTheory Matrix EllipsoidFitting.Graph.RemainingScaffold
open scoped BigOperators
namespace EllipsoidFitting.CriticalCLT

private def compatibleShapes {d : ℕ} (η : ℝ) (A B : Mat d) : Prop :=
  0 < A.trace ∧ 0 < B.trace ∧ |A.trace - B.trace| ≤ η *
    (Real.sqrt (frobInner A A) * B.trace + Real.sqrt (frobInner B B) * A.trace)

/-- A scalar has the same coefficient in both level equations. Eliminating it
bounds the difference of the two row traces. -/
def scalarPairCompatibility {d : ℕ} (F G : RowNoise d → Mat d) (η : ℝ) :
    Set (RowNoise d × RowNoise d) := {p |
  compatibleShapes η (affineMeasurement (F p.1)) (affineMeasurement (G p.2))}

theorem measurableSet_scalarPairCompatibility {d : ℕ} {F G : RowNoise d → Mat d}
    (hF : Continuous F) (hG : Continuous G) (η : ℝ) :
    MeasurableSet (scalarPairCompatibility F G η) := by
  let A (p : RowNoise d × RowNoise d) := affineMeasurement (F p.1)
  let B (p : RowNoise d × RowNoise d) := affineMeasurement (G p.2)
  have hA : Continuous A := by unfold A affineMeasurement; fun_prop
  have hB : Continuous B := by unfold B affineMeasurement; fun_prop
  change MeasurableSet ({p | 0 < (A p).trace} ∩ ({p | 0 < (B p).trace} ∩ {p |
      |(A p).trace-(B p).trace| ≤ η * (Real.sqrt (frobInner (A p) (A p)) * (B p).trace +
      Real.sqrt (frobInner (B p) (B p)) * (A p).trace)}))
  apply (measurableSet_lt measurable_const hA.matrix_trace.measurable).inter
  apply (measurableSet_lt measurable_const hB.matrix_trace.measurable).inter
  have hnorm (f : RowNoise d × RowNoise d → Mat d) (hf : Continuous f) :
      Continuous (fun p => Real.sqrt (frobInner (f p) (f p))) := by
    apply Continuous.sqrt
    simp only [frobInner_eq_sum]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).mul (hf.matrix_elem i j)
  exact measurableSet_le (hA.matrix_trace.sub hB.matrix_trace).abs.measurable
    (continuous_const.mul (((hnorm _ hA).mul hB.matrix_trace).add
      ((hnorm _ hB).mul hA.matrix_trace))).measurable

private lemma compatibleShapes_swap {d : ℕ} {η : ℝ} {A B : Mat d} (h : compatibleShapes η A B) :
    compatibleShapes η B A := by
  exact ⟨h.2.1,h.1,by rw [abs_sub_comm, add_comm]; exact h.2.2⟩

private theorem frobSize_smul {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (A : Mat d) :
    Real.sqrt (frobInner (r • A) (r • A)) = r * Real.sqrt (frobInner A A) := by
  rw [frobInner_smul_left, frobInner_comm A, frobInner_smul_left, ←mul_assoc, ←sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

private theorem inverse_band_of_compatible {d : ℕ} {η r s p q : ℝ} (hη : 0 ≤ η)
    (hr : 0 ≤ r) (hs : 0 ≤ s) {A B : Mat d} (hb : B.trace ≤ A.trace)
    (hA : Real.sqrt (frobInner A A) ≤ p) (hB : Real.sqrt (frobInner B B) ≤ q)
    (hc : compatibleShapes η (r • A) (s • B)) :
    |s⁻¹ - (B.trace / A.trace) * r⁻¹| ≤ η * (p + q) := by
  obtain ⟨ha,hb',hh⟩ := hc
  simp only [Matrix.trace_smul, smul_eq_mul, frobSize_smul hr, frobSize_smul hs] at ha hb' hh
  have hr' : 0 < r := by by_contra! hn; rw [le_antisymm hn hr, zero_mul] at ha; exact (lt_irrefl _ ha)
  have hs' : 0 < s := by by_contra! hn; rw [le_antisymm hn hs, zero_mul] at hb'; exact (lt_irrefl _ hb')
  have htr := pos_of_mul_pos_right ha hr
  have htr' := pos_of_mul_pos_right hb' hs
  have ht : 0 < A.trace * r * s := by positivity
  have hp : 0 ≤ p := (Real.sqrt_nonneg _).trans hA
  calc
    _ = |r * A.trace - s * B.trace| / (A.trace*r*s) := by
      rw [← abs_of_pos ht, ← abs_div]
      congr 1
      field_simp
    _ ≤ η * (r*p * (s*A.trace) + s*q*(r*A.trace)) / (A.trace*r*s) := by
      apply div_le_div_of_nonneg_right _ ht.le
      apply hh.trans
      gcongr
    _ = _ := by field_simp

private theorem compatibility_fiber_le {d : ℕ} (hd : 0 < d) {A B : Mat d} {p q η : ℝ}
    (hp : Real.sqrt (frobInner A A) ≤ p) (hq : Real.sqrt (frobInner B B) ≤ q)
    (hη : 0 ≤ η) :
    ((standardPointLaw (d+d)).prod (standardPointLaw (d+d))).real {g |
      compatibleShapes η (radiusSq g.1 • A) (radiusSq g.2 • B)} ≤
      (2*(2*(d:ℝ)*Real.sqrt ((d:ℝ)+1))) * (η*(p+q)) := by
  let γ := standardPointLaw (d+d)
  let invR := fun g : Fin (d+d) → ℝ => (radiusSq g)⁻¹
  have hmeas : Measurable invR := by unfold invR radiusSq; fun_prop
  have hn (g : Fin (d+d) → ℝ) : 0 ≤ radiusSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp0 := (Real.sqrt_nonneg _).trans hp
  have hq0 := (Real.sqrt_nonneg _).trans hq
  have hband (c : ℝ) : (γ.prod γ).real {g | |invR g.2 - c * invR g.1| ≤ η*(p+q)} ≤
      (2*(2*(d:ℝ)*Real.sqrt ((d:ℝ)+1))) * (η*(p+q)) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      independent_interval_probability_le γ γ hmeas (fun _ _ => joint_invRadius_band hd)
        (fun g => c * invR g) (fun _ => η*(p+q)) (hmeas.const_mul _) measurable_const
        (fun _ => by positivity) (integrable_const _)
  change (γ.prod γ).real {g | compatibleShapes η (radiusSq g.1 • A) (radiusSq g.2 • B)} ≤ _
  by_cases hb : B.trace ≤ A.trace
  · apply le_trans (b := (γ.prod γ).real {g | |invR g.2 - (B.trace/A.trace)*invR g.1| ≤ η*(p+q)}) _ (hband _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun g h => inverse_band_of_compatible hη (hn _) (hn _) hb hp hq h
  · let K := {g : (Fin (d+d) → ℝ) × (Fin (d+d) → ℝ) |
        |invR g.2 - (A.trace/B.trace)*invR g.1| ≤ η*(p+q)}
    have hm : MeasurableSet K := measurableSet_le
      ((hmeas.comp measurable_snd).sub ((hmeas.comp measurable_fst).const_mul _)).abs measurable_const
    apply le_trans (b := (γ.prod γ).real (Prod.swap ⁻¹' K))
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ⟨a,b⟩ h
      change |(radiusSq a)⁻¹ - (A.trace/B.trace)*(radiusSq b)⁻¹| ≤ η*(p+q)
      simpa only [add_comm q p] using
        inverse_band_of_compatible hη (hn b) (hn a) (le_of_not_ge hb) hq hp (compatibleShapes_swap h)
    · rw [Measure.measurePreserving_swap.measureReal_preimage hm.nullMeasurableSet]
      exact hband _


private theorem measurePreserving_pairColumns {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (U × U) × (V × V) => ((p.1.1,p.2.1), (p.1.2,p.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have hmid : MeasurePreserving (fun p : U × (V × V) => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod ν)) (ν.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc ν μ ν).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
        ((measurePreserving_prodAssoc μ ν ν).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ ν (μ.prod ν)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hmid).comp (measurePreserving_prodAssoc μ μ (ν.prod ν)))

private theorem shape_bounds {d : ℕ} (hd : 0 < d) {F : RowNoise d → Mat d}
    (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow) :
    Continuous F ∧ (∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a))) ∧
    ∀ u a, let A := affineMeasurement (F (jointRow (unitDir u) a))
      Real.sqrt (frobInner A A) ≤ angularNormMajorant a := by
  have hD (a : Fin d → Fin d → ℝ) : 1 ≤ angularNormMajorant a := by
    have hu : 0 ≤ ∑ i, radiusSq (a i) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold angularNormMajorant
    linarith [div_nonneg hu (sq_nonneg (d:ℝ))]
  have hnorm (A : Mat d) (a : Fin d → Fin d → ℝ)
      (hh : |frobInner A A| ≤ angularNormMajorant a * Real.sqrt (frobInner A A)) :
      Real.sqrt (frobInner A A) ≤ angularNormMajorant a := by
    have hz := frobInner_self_nonneg A
    rw [abs_of_nonneg hz] at hh
    have hh2 := (Real.mul_self_sqrt hz).le.trans hh
    by_cases ht : Real.sqrt (frobInner A A) = 0
    · rw [ht]; linarith [hD a]
    · exact le_of_mul_le_mul_right hh2 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ht))
  rcases hF with rfl | rfl
  · refine ⟨by fun_prop [rankOneRow, Matrix.vecMulVec], affine_jointRow_scale_true, ?_⟩
    intro u a
    let w := jointRow (unitDir u) a
    let A := affineMeasurement (rankOneRow w.1)
    apply hnorm A a
    have ht := true_angular_test_le (jointRow_unitDir_radii_le_one u a).1 A (Real.sqrt_nonneg _)
      (Real.sq_sqrt (frobInner_self_nonneg A)).ge
    exact ht.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (hD a))
  · refine ⟨by fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq], affine_jointRow_scale_oneLeg hd, ?_⟩
    intro u a
    let w := jointRow (unitDir u) a
    let A := affineMeasurement (oneLegRow w)
    apply hnorm A a
    obtain ⟨hR,hS⟩ := jointRow_unitDir_radii_le_one u a
    exact oneLeg_angular_test_le hd w hR hS A (Real.sqrt_nonneg _) (Real.sq_sqrt (frobInner_self_nonneg A)).ge

/-- An independent pair of either row type almost surely excludes an exactly
scalar witness, with a linear bound at positive distance from the scalar matrices. -/
theorem scalarPairCompatibility_probability_le {d : ℕ} (hd : 0 < d) {F G : RowNoise d → Mat d}
    (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow)
    (hG : G = (fun w => rankOneRow w.1) ∨ G = oneLegRow) {η : ℝ} (hη : 0 ≤ η) :
    ((rowNoiseLaw d).prod (rowNoiseLaw d)).real (scalarPairCompatibility F G η) ≤
      24*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*η := by
  let Ω := (Fin (d+d) → ℝ) × (Fin d → Fin d → ℝ)
  let γ := standardPointLaw (d+d)
  let H := Measure.pi fun _ : Fin d => standardPointLaw d
  let μ := γ.prod H
  let T (u : Ω) (g : Fin (d+d) → ℝ) := jointRow (Real.sqrt (radiusSq g) • unitDir u.1) u.2
  let V (p : (Ω × Ω) × ((Fin (d+d) → ℝ) × (Fin (d+d) → ℝ))) :=
    (T p.1.1 p.2.1, T p.1.2 p.2.2)
  let R (p : Ω × (Fin (d+d) → ℝ)) := T p.1 p.2
  let perm (p : (Ω × Ω) × ((Fin (d+d) → ℝ) × (Fin (d+d) → ℝ))) :=
    ((p.1.1,p.2.1), (p.1.2,p.2.2))
  have hp : MeasurePreserving R (μ.prod γ) (rowNoiseLaw d) := measurePreserving_polarJointRow hd
  have hprod : MeasurePreserving (Prod.map R R) ((μ.prod γ).prod (μ.prod γ))
      ((rowNoiseLaw d).prod (rowNoiseLaw d)) := hp.prod hp
  have hperm : MeasurePreserving perm ((μ.prod μ).prod (γ.prod γ)) ((μ.prod γ).prod (μ.prod γ)) :=
    measurePreserving_pairColumns μ γ
  have hV := hprod.comp hperm
  change MeasurePreserving V _ _ at hV
  obtain ⟨hf,hsf,hbf⟩ := shape_bounds hd hF
  obtain ⟨hg,hsg,hbg⟩ := shape_bounds hd hG
  have hE := measurableSet_scalarPairCompatibility hf hg η
  rw [← hV.measureReal_preimage hE.nullMeasurableSet, measureReal_def,
    Measure.prod_apply (hE.preimage hV.measurable), ← integral_toReal
      (measurable_measure_prodMk_left (hE.preimage hV.measurable)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  let D (u : Ω) := angularNormMajorant u.2
  have hmean := angularNormMajorant_mean hd
  have hD : Integrable D μ := hmean.1.comp_snd γ
  let B := 2*(2*(d:ℝ)*Real.sqrt ((d:ℝ)+1))
  calc
    _ ≤ ∫ p : Ω × Ω, B * (η*(D p.1+D p.2)) ∂(μ.prod μ) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        ((((hD.comp_fst μ).add (hD.comp_snd μ)).const_mul η).const_mul B)
      filter_upwards with p
      let A := affineMeasurement (F (jointRow (unitDir p.1.1) p.1.2))
      let K := affineMeasurement (G (jointRow (unitDir p.2.1) p.2.2))
      have h (g : Fin (d+d) → ℝ) := Real.sq_sqrt (show 0 ≤ radiusSq g from Finset.sum_nonneg fun _ _ => sq_nonneg _)
      change (γ.prod γ).real (Prod.mk p ⁻¹' (V ⁻¹' scalarPairCompatibility F G η)) ≤ _
      have heq : (Prod.mk p ⁻¹' (V ⁻¹' scalarPairCompatibility F G η)) =
          {g | compatibleShapes η (radiusSq g.1 • A) (radiusSq g.2 • K)} := by
        ext g
        change compatibleShapes η (affineMeasurement (F (T p.1 g.1))) (affineMeasurement (G (T p.2 g.2))) ↔ _
        dsimp only [T]
        rw [hsf, hsg, h, h]
        rfl
      rw [heq]
      exact compatibility_fiber_le hd (A := A) (B := K) (hbf p.1.1 p.1.2) (hbg p.2.1 p.2.2) hη
    _ = _ := by
      have he : (∫ u, D u ∂μ) = 3 := by
        dsimp only [D,μ]
        rw [integral_fun_snd, probReal_univ, one_smul]
        exact hmean.2
      rw [integral_const_mul, integral_const_mul, integral_add (hD.comp_fst μ) (hD.comp_snd μ),
        integral_fun_fst (μ := μ) (ν := μ) D, integral_fun_snd (μ := μ) (ν := μ) D,
        probReal_univ, one_smul, he]
      dsimp only [B]
      ring

/-! ## Independent pairs of background equations -/

private theorem embedding_rows_measurePreserving {ι : Type*} [Fintype ι] {d m : ℕ}
    (e : ι ↪ Fin m) :
    MeasurePreserving (fun z : Fin m → RowNoise d => z ∘ e) (noiseLaw d m)
      (Measure.pi fun _ : ι => rowNoiseLaw d) := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype _
  let u := Equiv.ofInjective e e.injective
  let μ := rowNoiseLaw d
  have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) u.symm).comp
    (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => μ)
      (fun t => t ∈ Set.range e)))
  convert h using 1
  · funext z j
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => RowNoise d)
      u.symm (fun t : Set.range e => z t.val) (u j)
    simpa [Function.comp_def, u] using he.symm
  · rfl

/-- Independent coordinates grouped by an injection of disjoint pairs have the
product of the pair laws, including when some coordinates are unused. -/
private theorem paired_rows_measurePreserving {d m k : ℕ} (e : (Fin k ⊕ Fin k) ↪ Fin m) :
    MeasurePreserving (fun (z : Fin m → RowNoise d) (j : Fin k) =>
      (z (e (.inl j)), z (e (.inr j)))) (noiseLaw d m)
      (Measure.pi fun _ : Fin k => (rowNoiseLaw d).prod (rowNoiseLaw d)) := by
  let μ := rowNoiseLaw d
  have hsplit := (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => μ)).comp
    (embedding_rows_measurePreserving e)
  let f := MeasurableEquiv.arrowProdEquivProdArrow (RowNoise d) (RowNoise d) (Fin k)
  have hp := (measurePreserving_arrowProdEquivProdArrow (RowNoise d) (RowNoise d) (Fin k)
    (fun _ => μ) (fun _ => μ)).symm f
  exact hp.comp hsplit

private theorem paired_rows_probability_le {d m k : ℕ} (e : (Fin k ⊕ Fin k) ↪ Fin m)
    (B : Fin k → Set (RowNoise d × RowNoise d)) (hB : ∀ j, MeasurableSet (B j))
    {q : ℝ} (hq : ∀ j, ((rowNoiseLaw d).prod (rowNoiseLaw d)).real (B j) ≤ q) :
    (noiseLaw d m).real {z | ∀ j, (z (e (.inl j)), z (e (.inr j))) ∈ B j} ≤ q^k := by
  let p := fun (z : Fin m → RowNoise d) (j : Fin k) => (z (e (.inl j)), z (e (.inr j)))
  have hp := paired_rows_measurePreserving (d := d) e
  have hs : MeasurableSet (Set.univ.pi B) := MeasurableSet.pi Set.countable_univ (fun j _ => hB j)
  have he : {z | ∀ j, (z (e (.inl j)), z (e (.inr j))) ∈ B j} = p ⁻¹' (Set.univ.pi B) := by
    ext z; simp [p, Set.mem_pi]
  rw [he, hp.measureReal_preimage hs.nullMeasurableSet, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => hq j)).trans_eq (by simp)

/-- Pair off the background indices after removing the distinguished row. -/
private theorem exists_disjointBackgroundPairs {m : ℕ} (i : Fin m) :
    ∃ e : (Fin ((m-1)/2) ⊕ Fin ((m-1)/2)) ↪ Fin m, ∀ j, (e j).val ≠ i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    simp only [Nat.add_one_sub_one]
    let e := (finSumFinEquiv (m := n/2) (n := n/2)).toEmbedding.trans
      ((Fin.castLEEmb (by omega : n/2+n/2 ≤ n)).trans i.succAboveEmb)
    refine ⟨e, fun j he => ?_⟩
    exact Fin.succAbove_ne i _ (Fin.ext he)

/-- The level-one cavity contains a matrix at Frobenius distance at most `η`
from some scalar matrix. The scalar is free. -/
def HasNearScalarWitness {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) (η : ℝ) : Prop :=
  ∃ X ∈ cavityWitnesses z i.val, ∃ c : ℝ,
    frobInner (X - c • (1 : Mat d)) (X - c • (1 : Mat d)) ≤ η^2

private theorem affine_fitted_trace_pos {d : ℕ} (hd : 0 < d) {F : RowNoise d → Mat d}
    (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow) (w : RowNoise d) {X : Mat d}
    (hfit : frobInner (affineMeasurement (F w)) X = 1) :
    0 < (affineMeasurement (F w)).trace := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have htr : (tracelessGaussian w.2.2).trace = 0 := by
    simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, hd']
  have hR : (affineMeasurement (F w)).trace = radiusSq w.1 := by
    rcases hF with rfl | rfl
    · simp [affine_rankOneRow_matrix, Matrix.trace_vecMulVec, dotProduct, sq, radiusSq]
    · simp [affine_oneLegRow_matrix hd, Matrix.trace_add, Matrix.trace_smul, htr, hd']
  rw [hR]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  intro he
  have hz : w.1 = 0 := dotProduct_self_eq_zero.mp (by simpa [dotProduct, sq, radiusSq] using he.symm)
  have hA : affineMeasurement (F w) = 0 := by
    rcases hF with rfl | rfl
    · ext i j
      simp [affine_rankOneRow_matrix, Matrix.vecMulVec_apply, hz]
    · simp [affine_oneLegRow_matrix hd, hz, radiusSq, oneLegScale]
  simp [hA, frobInner_eq_sum] at hfit

private theorem scalarPairCompatibility_of_witness {d : ℕ} (hd : 0 < d) {F G : RowNoise d → Mat d}
    (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow)
    (hG : G = (fun w => rankOneRow w.1) ∨ G = oneLegRow) {w v : RowNoise d}
    {X : Mat d} {c η : ℝ} (hη : 0 ≤ η)
    (hX : frobInner (X - c • (1 : Mat d)) (X - c • (1 : Mat d)) ≤ η^2)
    (hw : frobInner (affineMeasurement (F w)) X = 1)
    (hv : frobInner (affineMeasurement (G v)) X = 1) :
    (w, v) ∈ scalarPairCompatibility F G η := by
  let A := affineMeasurement (F w)
  let B := affineMeasurement (G v)
  have hA : 0 < A.trace := affine_fitted_trace_pos hd hF w hw
  have hB : 0 < B.trace := affine_fitted_trace_pos hd hG v hv
  refine ⟨hA, hB, ?_⟩
  have hres (D : Mat d) (hD : frobInner D X = 1) : |1-c*D.trace| ≤ Real.sqrt (frobInner D D)*η := by
    have he : frobInner D (X - c • (1 : Mat d)) = 1 - c*D.trace := by
      rw [frobInner_sub_right, hD, frobInner_comm D _, frobInner_smul_left, frobInner_one_left]
    rw [← he]
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hη)
    rw [mul_pow, Real.sq_sqrt (frobInner_self_nonneg D)]
    exact (Graph.CompressedLiftGram.frobInner_sq_le_self_mul_self _ _).trans
      (mul_le_mul_of_nonneg_left hX (frobInner_self_nonneg D))
  change |A.trace - B.trace| ≤ _
  calc
    _ = |(1-c*B.trace)*A.trace - (1-c*A.trace)*B.trace| := by congr 1; ring
    _ ≤ |(1-c*B.trace)*A.trace| + |(1-c*A.trace)*B.trace| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB]
      calc
        _ ≤ (Real.sqrt (frobInner B B)*η) * A.trace + (Real.sqrt (frobInner A A)*η) * B.trace :=
          add_le_add (mul_le_mul_of_nonneg_right (hres B hv) hA.le)
            (mul_le_mul_of_nonneg_right (hres A hw) hB.le)
        _ = _ := by dsimp only [A, B]; ring

/-- Pairing all but at most one background row gives independent necessary
conditions for any witness close to a scalar matrix. The bound is uniform in the
location of the replaced row and its mix of genuine and one-leg neighbors. -/
theorem nearScalarWitness_probability_le {d m : ℕ} (hd : 0 < d) (i : Fin m)
    {η : ℝ} (hη : 0 ≤ η) :
    (noiseLaw d m).real {z | HasNearScalarWitness z i η} ≤
      (24 * (d : ℝ) * Real.sqrt ((d : ℝ) + 1) * η)^((m-1)/2) := by
  let k := (m-1)/2
  obtain ⟨e, he⟩ := exists_disjointBackgroundPairs i
  let F (l : Fin m) : RowNoise d → Mat d :=
    if l.val < i.val then fun w => rankOneRow w.1 else oneLegRow
  have hF (l : Fin m) : F l = (fun w => rankOneRow w.1) ∨ F l = oneLegRow := by
    dsimp only [F]
    split <;> simp
  have hcont (l : Fin m) : Continuous (F l) := by
    rcases hF l with h | h
    · rw [h]; fun_prop [rankOneRow, Matrix.vecMulVec]
    · rw [h]; fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
        canonicalGaussian, radiusSq]
  let B (j : Fin k) := scalarPairCompatibility (F (e (.inl j))) (F (e (.inr j))) η
  apply (le_trans (b := (noiseLaw d m).real {z | ∀ j, (z (e (.inl j)), z (e (.inr j))) ∈ B j})
    (measureReal_mono ?_) (paired_rows_probability_le e B
      (fun j => measurableSet_scalarPairCompatibility (hcont _) (hcont _) η)
      (fun j => scalarPairCompatibility_probability_le hd (hF _) (hF _) hη)))
  rintro z ⟨X, hX, c, hc⟩ j
  have hfit (s : Fin k ⊕ Fin k) : frobInner (affineMeasurement (F (e s) (z (e s)))) X = 1 := by
    have hh := hX.2 (e s) (he s)
    by_cases hl : (e s).val < i.val
    · simpa only [hybridRows, F, ite_eq_left hl] using hh
    · simpa only [hybridRows, F, ite_eq_right hl] using hh
  exact scalarPairCompatibility_of_witness hd (hF _) (hF _) hη hc (hfit (.inl j)) (hfit (.inr j))

/-! ## Exclusion at critical scale -/

open Filter Topology Set

/-- Disjoint pairs of retained rows make an exponentially small exclusion summable
over the replacement locations of any critical schedule. -/
theorem CriticalScale.paired_background_exclusion_tendsto {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => (m d:ℝ) * (1/2:ℝ)^((m d-1)/2)) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ ht
  filter_upwards [hm.eventually_quadratic_bounds, eventually_ge_atTop (16:ℕ)] with d hb hd
  have hd' : 16 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hdim : 2*d ≤ m d-1 := by
    exact_mod_cast (show (2:ℝ)*d ≤ ((m d-1:ℕ):ℝ) by
      nlinarith only [hb.1, mul_nonneg hd0 (sub_nonneg.mpr hd')])
  apply mul_le_mul hb.2 _ (by positivity) (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))

/-- Radius at which the per-pair obstruction is uniformly below one. -/
def nearScalarRadius (d : ℕ) : ℝ := 1/(128*(d:ℝ)*Real.sqrt d)

private theorem paired_scalar_factor_le {d : ℕ} (hd : 0 < d) :
    24*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*nearScalarRadius d ≤ 1/2 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hroot : Real.sqrt ((d:ℝ)+1) ≤ 2*Real.sqrt d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hd0.le]
    linarith
  calc
    _ ≤ 24*(d:ℝ)*(2*Real.sqrt d)*nearScalarRadius d := by
      have hpos : 0 ≤ nearScalarRadius d := by unfold nearScalarRadius; positivity
      gcongr
    _ = 3/8 := by
      dsimp [nearScalarRadius]
      field_simp
      norm_num
    _ ≤ _ := by norm_num

private theorem removal_from_crossing_difference {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B S : Set Ω) :
    |(μ.real A - μ.real B) - (μ.real (A \ S) - μ.real (B \ S))| ≤ μ.real S := by
  have h (E : Set Ω) : 0 ≤ μ.real E - μ.real (E \ S) ∧ μ.real E - μ.real (E \ S) ≤ μ.real S := by
    refine ⟨sub_nonneg.mpr (measureReal_mono sdiff_subset), ?_⟩
    have hu := measureReal_union_le (μ := μ) (E \ S) (E ∩ S)
    rw [sdiff_union_inter] at hu
    linarith only [hu, measureReal_mono (μ := μ) (inter_subset_right : E ∩ S ⊆ S)]
  exact abs_le.mpr ⟨by linarith only [(h A).1, (h B).2], by linarith only [(h A).2, (h B).1]⟩

/-- The sum over all backgrounds admitting even one near-scalar witness tends to
zero at critical scale. A near-scalar witness is within Frobenius distance
`1/(128 d √d)` of some scalar matrix. -/
theorem nearScalarWitness_sum_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ i : Fin (m d), (noiseLaw d (m d)).real
      {z | HasNearScalarWitness z i (nearScalarRadius d)}) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg) _
    hm.paired_background_exclusion_tendsto
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hη : 0 ≤ nearScalarRadius d := by unfold nearScalarRadius; positivity
  have hh (i : Fin (m d)) := (nearScalarWitness_probability_le (by omega : 0 < d) i hη).trans
    (pow_le_pow_left₀ (by positivity) (paired_scalar_factor_le (by omega : 0 < d)) _)
  exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)).trans_eq (by simp)

/-- With probability tending to one, all replacement backgrounds simultaneously
exclude near-scalar witnesses. -/
theorem nearScalarWitness_any_index_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => (noiseLaw d (m d)).real {z | ∃ i : Fin (m d),
      HasNearScalarWitness z i (nearScalarRadius d)}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (nearScalarWitness_sum_tendsto_zero hm)
  intro d
  simpa only [Set.iUnion_ofPred] using measureReal_iUnion_fintype_le (μ := noiseLaw d (m d))
    (fun i : Fin (m d) => {z | HasNearScalarWitness z i (nearScalarRadius d)})

/-- Remaining signed crossings after removing backgrounds which admit a spectral
margin, are narrow, or contain a witness near a scalar matrix. -/
def offScalarInsertionDifference (d m : ℕ) (i : Fin m) : ℝ :=
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val+1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | NarrowCavity z i (1/(d:ℝ)^4)}
  let S := {z : Fin m → RowNoise d | HasNearScalarWitness z i (nearScalarRadius d)}
  (noiseLaw d m).real ((((T \ J) \ M) \ N) \ S) - (noiseLaw d m).real ((((J \ T) \ M) \ N) \ S)

/-- Along every critical schedule the two signed crossing probabilities may
also be restricted to backgrounds on which every witness is separated from
all scalar matrices. -/
theorem signed_balance_iff_off_scalar_insertions {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k))
      atTop (𝓝 0) ↔ Tendsto (fun d => ∑ i : Fin (m d),
        offScalarInsertionDifference d (m d) i) atTop (𝓝 0) := by
  rw [signed_balance_iff_off_margin_inverse_fourth_radius hm]
  let H (d : ℕ) := ∑ i : Fin (m d), (noiseLaw d (m d)).real
    {z | HasNearScalarWitness z i (nearScalarRadius d)}
  have hH : Tendsto H atTop (𝓝 0) := nearScalarWitness_sum_tendsto_zero hm
  have hs (d : ℕ) : |(∑ i : Fin (m d), offMarginWideInsertionDifference d (m d) i (1/(d:ℝ)^4)) -
      ∑ i : Fin (m d), offScalarInsertionDifference d (m d) i| ≤ H d := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact removal_from_crossing_difference (noiseLaw d (m d)) _ _ _
  have he : Tendsto (fun d => (∑ i : Fin (m d), offMarginWideInsertionDifference d (m d) i
        (1/(d:ℝ)^4)) - ∑ i : Fin (m d), offScalarInsertionDifference d (m d) i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hH.neg) hH
      (fun d => (abs_le.mp (hs d)).1) (fun d => (abs_le.mp (hs d)).2)
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h


end EllipsoidFitting.CriticalCLT
