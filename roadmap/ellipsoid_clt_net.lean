import roadmap.gaussian_rotation

/-!
# Bounding a symmetric random matrix on the sphere

A finite coordinate grid transfers fixed-direction quadratic-form tails to the
maximum over the unit sphere. A second bound uses a quarter-net of cardinality
at most `9 ^ d` obtained by packing disjoint Euclidean balls.
-/

noncomputable section

open MeasureTheory Matrix EllipsoidFitting.Roadmap

namespace EllipsoidFitting.CriticalCLT

/-- A uniform tail bound for one nonzero direction, with the quadratic threshold
scaled by its squared length, controls all unit directions simultaneously. -/
theorem measureReal_sphere_qf_tail_le_grid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Fin d → Fin d → ℝ) (hA : ∀ ω i j, A ω i j = A ω j i)
    {t p : ℝ} (ht0 : 0 ≤ t) (hp₀ : 0 ≤ p)
    (hp : ∀ g : Fin d → ℝ, 0 < Graph.RadialGaussianStein.sqRadius g →
      μ.real {ω | t * ∑ i, g i ^ 2 ≤ |qf (A ω) g|} ≤ p) :
    μ.real {ω | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧ 4 * t < |qf (A ω) u|} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d * p := by
  classical
  set L : ℕ := ⌈2 * Real.sqrt d⌉₊ with hL
  set Gs : Finset (Fin d → ℝ) := (gridSet (d := d) L).filter (fun g => Roadmap.enorm g ≤ 5 / 4 ∧ 0 < Graph.RadialGaussianStein.sqRadius g) with hGs
  have hsub : {X : Ω | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧ 4 * t < |qf (A X) u|} ⊆
      ⋃ g ∈ Gs, {X | t * ∑ i, g i ^ 2 ≤ |qf (A X) g|} := by
    intro X hX
    obtain ⟨u, hu, hbig⟩ := hX
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hnet : ∀ v : Fin d → ℝ, Roadmap.enorm v = 1 → ∃ g ∈ (↑Gs : Set (Fin d → ℝ)), Roadmap.enorm (v - g) ≤ 1 / 4 := by
      intro v hv
      obtain ⟨g, hg, hgn⟩ := exists_grid_near_enorm hd v hv
      refine ⟨g, ?_, hgn⟩
      have hg1 : Roadmap.enorm g ≤ 5 / 4 := by
        have : g = v + (-(v - g)) := by funext i; simp
        have h := enorm_add v (-(v - g))
        rw [← this, enorm_neg', hv] at h; linarith
      have hg2 : 3 / 4 ≤ Roadmap.enorm g := by
        have : v = g + (v - g) := by funext i; simp
        have h := enorm_add g (v - g)
        rw [← this, hv] at h; linarith
      simp only [hGs, Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨hg, hg1, ?_⟩
      rw [sqn_eq]; nlinarith
    have hG : ∀ g ∈ (↑Gs : Set (Fin d → ℝ)), |qf (A X) g| ≤ t * (25 / 16) := by
      intro g hg
      simp only [hGs, Finset.coe_filter, Set.mem_ofPred_eq] at hg
      obtain ⟨hgg, hg1, hg2⟩ := hg
      have h1 := hnot g (by simp only [hGs, Finset.mem_filter]; exact ⟨hgg, hg1, hg2⟩)
      have hs : ∑ i, g i ^ 2 ≤ 25 / 16 := by
        have : ∑ i, g i ^ 2 = Graph.RadialGaussianStein.sqRadius g := rfl
        rw [this, sqn_eq]; nlinarith [enorm_nonneg g]
      nlinarith
    have := grid_to_sphere (A X) (hA X) hd ↑Gs (1 / 4) (t * (25 / 16)) (by norm_num)
      (by norm_num) hnet hG u hu
    have e : t * (25 / 16) / (1 - 2 * (1 / 4) - (1 / 4) ^ 2) = t * (25 / 7) := by ring
    rw [e] at this
    linarith
  calc _ ≤ μ.real (⋃ g ∈ Gs, {X | t * ∑ i, g i ^ 2 ≤ |qf (A X) g|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ g ∈ Gs, μ.real {X | t * ∑ i, g i ^ 2 ≤ |qf (A X) g|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ Gs, p := by
        refine Finset.sum_le_sum fun g hg => ?_
        simp only [hGs, Finset.mem_filter] at hg
        exact hp g hg.2.2
    _ = Gs.card * p := by simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (hp₀)
        have h1 : Gs.card ≤ (gridSet (d := d) L).card := Finset.card_filter_le _ _
        have h2 := card_gridSet_le (d := d) L
        have : Gs.card ≤ (2 * L + 1) ^ d := h1.trans h2
        exact_mod_cast this

/-- It suffices to test unit directions, since the quadratic form is homogeneous. -/
theorem measureReal_sphere_qf_tail_le_of_unit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Fin d → Fin d → ℝ) (hA : ∀ ω i j, A ω i j = A ω j i)
    {t p : ℝ} (ht : 0 ≤ t) (hp₀ : 0 ≤ p)
    (hp : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 → μ.real {ω | t ≤ |qf (A ω) u|} ≤ p) :
    μ.real {ω | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧ 4 * t < |qf (A ω) u|} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d * p := by
  apply measureReal_sphere_qf_tail_le_grid μ hd A hA ht hp₀
  intro g hg
  rw [sqn_eq] at hg
  have hg₀ : 0 < Roadmap.enorm g := by
    rcases (enorm_nonneg g).eq_or_lt with h | h
    · simp [← h] at hg
    · exact h
  have hu : Roadmap.enorm ((Roadmap.enorm g)⁻¹ • g) = 1 := by
    rw [enorm_smul, abs_of_pos (inv_pos.mpr hg₀), inv_mul_cancel₀ hg₀.ne']
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hp _ hu)
  intro ω hω
  change t ≤ |qf (A ω) ((Roadmap.enorm g)⁻¹ • g)|
  rw [qf_smul, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ hg]
  change t * Graph.RadialGaussianStein.sqRadius g ≤ |qf (A ω) g| at hω
  rwa [sqn_eq] at hω

open Metric in
section

private theorem separated_sphere_card {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 / 4 < dist x y) :
    s.card ≤ 9 ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  have hdis : (s : Set E).PairwiseDisjoint (fun x => closedBall x (1 / 8 : ℝ)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hp := dist_triangle_left x y z
    have hx' := mem_closedBall.mp hz
    have hy' := mem_closedBall.mp hz'
    have := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ x ∈ s, closedBall x (1 / 8 : ℝ)) ⊆ closedBall (0 : E) (9 / 8 : ℝ) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    intro z hz
    have ht := dist_triangle z x (0 : E)
    have := mem_closedBall.mp hz
    rw [dist_zero_right x, hs x hx] at ht
    change dist z 0 ≤ 9 / 8
    linarith
  have hh := measureReal_mono (μ := μ) hsub (measure_closedBall_lt_top.ne)
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at hh
  simp only [μ.addHaar_real_closedBall _ (by norm_num : (0:ℝ) ≤ 1 / 8),
    μ.addHaar_real_closedBall _ (by norm_num : (0:ℝ) ≤ 9 / 8), Finset.sum_const,
    nsmul_eq_mul, E, finrank_euclideanSpace_fin] at hh
  have hp : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h := (le_of_mul_le_mul_right (by simpa only [mul_assoc] using hh :
    ((s.card : ℝ) * (1 / 8 : ℝ)^d) * μ.real (ball (0:E) 1) ≤
      (9 / 8 : ℝ)^d * μ.real (ball (0:E) 1)) hp)
  rw [show (9 / 8 : ℝ) = 9 * (1 / 8) by norm_num, mul_pow] at h
  exact_mod_cast le_of_mul_le_mul_right h (by positivity : 0 < (1 / 8 : ℝ)^d)

private theorem exists_sphere_quarter_net (d : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card ≤ 9 ^ d ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ u, ‖u‖ = 1 → ∃ x ∈ s, dist u x ≤ 1 / 4 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let admissible (s : Finset E) := (∀ x ∈ s, ‖x‖ = 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 / 4 < dist x y
  let sizes := {n : ℕ | ∃ s : Finset E, admissible s ∧ s.card = n}
  have hnon : sizes.Nonempty := ⟨0, ∅, by simp [admissible], rfl⟩
  have hbd : BddAbove sizes := ⟨9 ^ d, fun _ ⟨s, hs, he⟩ =>
    he ▸ separated_sphere_card s hs.1 hs.2⟩
  obtain ⟨s, hs, he⟩ := Nat.sSup_mem hnon hbd
  refine ⟨s, separated_sphere_card _ hs.1 hs.2, hs.1, fun u hu => ?_⟩
  by_contra! hout
  have hu' : u ∉ s := by
    intro h
    have hdist := hout u h
    rw [dist_self] at hdist
    linarith
  have hi : admissible (insert u s) := by
    refine ⟨by simpa using And.intro hu hs.1, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxu | hxs
    · subst x
      rcases Finset.mem_insert.mp hy with hyu | hys
      · exact (hxy hyu.symm).elim
      · exact hout y hys
    · rcases Finset.mem_insert.mp hy with hyu | hys
      · rw [hyu, dist_comm]; exact hout x hxs
      · exact hs.2 _ hxs _ hys hxy
  have hle := le_csSup hbd (show (insert u s).card ∈ sizes from ⟨_, hi, rfl⟩)
  rw [Finset.card_insert_of_notMem hu', ← he] at hle
  omega

/-- A quarter-net on the unit sphere has at most `9 ^ d` points by volume packing.
This yields an exponential tail at thresholds of order `√d` for Gaussian unit probes. -/
theorem measureReal_sphere_qf_tail_le_volumetric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Fin d → Fin d → ℝ) (hA : ∀ ω i j, A ω i j = A ω j i)
    {t p : ℝ} (ht : 0 ≤ t) (hp₀ : 0 ≤ p)
    (hp : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 → μ.real {ω | t ≤ |qf (A ω) u|} ≤ p) :
    μ.real {ω | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧ 3 * t < |qf (A ω) u|} ≤
      (9 : ℝ) ^ d * p := by
  classical
  obtain ⟨s, hs, hsphere, hcover⟩ := exists_sphere_quarter_net d
  let G := WithLp.ofLp '' (s : Set (EuclideanSpace ℝ (Fin d)))
  have hnet (u) (hu : Roadmap.enorm u = 1) : ∃ g ∈ G, Roadmap.enorm (u - g) ≤ 1 / 4 := by
    obtain ⟨v, hv, huv⟩ := hcover (WithLp.toLp 2 u) hu
    exact ⟨v.ofLp, ⟨_, hv, rfl⟩, by simpa only [dist_eq_norm, Roadmap.enorm, WithLp.toLp_sub, WithLp.toLp_ofLp] using huv⟩
  let bad (v : EuclideanSpace ℝ (Fin d)) := {ω | t ≤ |qf (A ω) v.ofLp|}
  have hsub : {ω | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧ 3 * t < |qf (A ω) u|} ⊆
      ⋃ v ∈ s, bad v := by
    rintro ω ⟨u, hu, hb⟩
    by_contra hn
    have hG : ∀ g ∈ G, |qf (A ω) g| ≤ t := by
      rintro _ ⟨v, hv, rfl⟩
      exact le_of_not_ge (fun h => hn <| Set.mem_iUnion₂.mpr ⟨v, hv, h⟩)
    have h := grid_to_sphere _ (hA ω) hd G (1/4) t (by norm_num) (by norm_num) hnet hG u hu
    norm_num at h
    linarith
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ s, μ.real (bad v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ s, p := Finset.sum_le_sum fun v hv => hp v.ofLp (hsphere v hv)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp₀

end

/-- The coordinate quadratic form agrees with matrix multiplication. -/
lemma qf_eq_dot_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    qf A u = u ⬝ᵥ (A *ᵥ u) := by
  simp only [qf, bf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Nonnegativity on unit vectors suffices for a real symmetric matrix to be PSD. -/
theorem posSemidef_of_unit_qf_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) (h : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 → 0 ≤ qf A u) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, fun u => ?_⟩
  simp only [star_trivial, ← qf_eq_dot_mulVec]
  by_cases hu : Roadmap.enorm u = 0
  · rw [Roadmap.enorm_eq_zero hu]
    simp [qf, bf]
  have hu₀ := lt_of_le_of_ne (enorm_nonneg u) (Ne.symm hu)
  have hn : Roadmap.enorm ((Roadmap.enorm u)⁻¹ • u) = 1 := by
    rw [enorm_smul, abs_of_pos (inv_pos.mpr hu₀), inv_mul_cancel₀ hu]
  have h' := h _ hn
  rw [Roadmap.qf_smul A _ u] at h'
  exact nonneg_of_mul_nonneg_right h' (sq_pos_of_pos (inv_pos.mpr hu₀))

end EllipsoidFitting.CriticalCLT
