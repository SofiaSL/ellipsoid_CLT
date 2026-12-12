import proof.initial.pair_rsc_split
import proof.rooted.branch
import proof.vertical.long_single_created
import proof.horizontal_source
import graph.vertical.tail_variance
import graph.vertical.normal.occupied
import graph.vertical.initial.derivative.terminal

/-!
# The source-derivative family of the initial pair

Write `A = offdiagLift v`, `G = offdiagGram v`, `𝓡 = A G⁻² L` (`offdiagReceiver`),
`s = sourceDerivativeInitialCoordinates H v` and `N(H) = signedNormalOccupiedSampleWeight H v`.
Since `repeatedSampleCollision τ v = A n(τ) + A w(τ)` (`repeatedSample_eq_normal_add_derivatives`),
`A s = A N(H) − Σ_τ H τ • repeatedSampleCollision τ v`, and on `IsUnit (det G)`, since
`𝓡 (A u) = A G⁻¹ u`,

  `A G⁻¹ s = A G⁻¹ N(H) − 𝓡 Y₀ − 𝓡 R`        (`sourceDerivativeReceiver_eq`),

where the old-lift split of `initial_pair_rsc_split` gives the two signed families:

* the **leading family** `rscLeadSequence H v = familyWrap v (rscLeadFrame H) (rscLeadCoefficient
  H d m)`, indexed by a source `τ ∈ supp H` and a leading root of `τ`; its members are the framed
  shapes `λ_L τ`, `λ_R τ`, rooted with root row sum six, its first member `Y₀` is the leading part
  `𝔇₀^lead` of the repeated-sample collision, and its base mass is first order
  (`rscLead_mass_le`);
* the **remaining field** `rscRestField H v = Σ_{τ, j} H τ termCoeff_j • M(termShape_j)`, whose
  terms are second order (`rscRest_source_mass_le`).

The events: the rooted residual `F₀` of the leading family
(`eventually_rscLead_mpResidual_frob_failure_le`), its rooted receiver on the MP window
(`eventually_rscLead_receiver_failure_le`), and the Frobenius event of the remaining field
(`eventually_rscRest_frob_failure_le`). All are eventual in `d` and uniform in the signed source
`H`, its budget and the cap `K`. The family data (roots, admissibility of every stem pattern term,
no zeroable row, traversals, weights, masses) are public, for the reuse of the depth-zero mixed
term in X2.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialSourceDerivative

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel CompressedLiftGram
  SeedFirstWrapContractions VerticalLongNormalOccupied MPInsertion.GaussianIBP

variable {d m : ℕ}

/-! ## The leading shapes -/

/-- The leading shape `λ` of a root `p` is rooted: its two outputs are `h₁`-leaves of the image of
the lift square `p.2` and meet no other square, and the root row sum is the row sum of `p.2` in
`σ` plus two. -/
theorem exists_rscLeadShape_root (σ : BipartiteShape) (p : RscLeadRoot σ) :
    ∃ t : Fin (rscLeadShape σ p).squares,
      (rscLeadShape σ p).index t (rscLeadShape σ p).left = 1 ∧
      (rscLeadShape σ p).index t (rscLeadShape σ p).right = 1 ∧
      (∀ u, u ≠ t → (rscLeadShape σ p).index u (rscLeadShape σ p).left = 0 ∧
        (rscLeadShape σ p).index u (rscLeadShape σ p).right = 0) ∧
      ∑ w, (rscLeadShape σ p).index t w = (∑ w, σ.index p.val.2 w) + 2 := by
  obtain ⟨⟨c, t⟩, hp⟩ := p
  have hv := termValid_rscLeadPattern σ ⟨(c, t), hp⟩
  have hπ : (rscLeadPattern σ ⟨(c, t), hp⟩) = ((some t, none, none), mixedChoice c) := rfl
  rw [hπ] at hv
  have hcol : ∀ (w : Fin (σ.circles + 1 + 1)), (w = 0 ∨ w = 1) → ∀ u : Fin σ.squares,
      (termRaw σ (some t, none, none) (mixedChoice c)).index u w = if u = t then 1 else 0 := by
    intro w hw u
    by_cases hu : u = t
    · subst hu
      rw [termRaw_index_of_eq σ (some u, none, none) (mixedChoice c) (u := u) rfl w]
      have e := termRow_eq_add_of_valid σ (some u, none, none) (mixedChoice c) hv w
      have d0 : ((decorated σ (some u, none, none)).dec 0 : ℕ) = 0 := rfl
      have d1 : ((decorated σ (some u, none, none)).dec 1 : ℕ) = 1 := Fin.val_one _
      have d2 : ((decorated σ (some u, none, none)).dec 2 : ℕ) = (σ.left : ℕ) + 2 := rfl
      have d3 : ((decorated σ (some u, none, none)).dec 3 : ℕ) = (σ.right : ℕ) + 2 := rfl
      have hz : (decorated σ (some u, none, none)).shape.index
          (decorated σ (some u, none, none)).sq w = 0 := by rcases hw with rfl | rfl <;> rfl
      rw [hz] at e
      have hwv : (w : ℕ) = 0 ∨ (w : ℕ) = 1 := by
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Fin.val_one _)
      rw [d0, d1, d2, d3] at e
      have hb0 : mixedChoice c 0 = true := by cases c <;> rfl
      have hb1 : mixedChoice c 1 = true := by cases c <;> rfl
      simp only [choiceSign, hb0, hb1, ite_true] at e
      simp only [ite_true]
      rcases hwv with h | h <;> rw [h] at e <;> simp at e <;> omega
    · rw [termRaw_index_of_ne σ (some t, none, none) (mixedChoice c) u w hu]
      simp only [hu, ite_false]
      rcases hw with rfl | rfl <;> rfl
  -- the pruned shape
  change ∃ t' : Fin (termRaw σ (some t, none, none) (mixedChoice c)).prune.squares,
    (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t'
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.left = 1 ∧
      (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t'
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.right = 1 ∧
      (∀ u, u ≠ t' →
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.index u
          (termRaw σ (some t, none, none) (mixedChoice c)).prune.left = 0 ∧
        (termRaw σ (some t, none, none) (mixedChoice c)).prune.index u
          (termRaw σ (some t, none, none) (mixedChoice c)).prune.right = 0) ∧
      ∑ w, (termRaw σ (some t, none, none) (mixedChoice c)).prune.index t' w =
        (∑ w, σ.index t w) + 2
  set ρ := termRaw σ (some t, none, none) (mixedChoice c) with hρ
  have ht : t ∈ ρ.keptSquares := by
    by_contra hn
    have h := hcol 0 (Or.inl rfl) t
    rw [ite_eq_left rfl] at h
    have h0 := (notMem_keptSquares_iff ρ t).mp hn (0 : Fin (σ.circles + 1 + 1))
    exact one_ne_zero (h.symm.trans h0)
  set es := ρ.keptSquares.orderEmbOfFin rfl with hes
  set ec := ρ.keptCircles.orderEmbOfFin rfl with hec
  set t' := (ρ.keptSquares.orderIsoOfFin rfl).symm ⟨t, ht⟩ with ht'
  have hest : es t' = t :=
    congrArg Subtype.val ((ρ.keptSquares.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
  have hL : ec ρ.prune.left = ρ.left := orderEmbOfFin_keptCircles_prune_left ρ
  have hR : ec ρ.prune.right = ρ.right := orderEmbOfFin_keptCircles_prune_right ρ
  have hLv : ρ.left = (0 : Fin (σ.circles + 1 + 1)) := rfl
  have hRv : ρ.right = (1 : Fin (σ.circles + 1 + 1)) := rfl
  have hidxL : ∀ u, ρ.prune.index u ρ.prune.left = if es u = t then 1 else 0 := by
    intro u
    show ρ.index (es u) (ec ρ.prune.left) = _
    rw [hL, hLv]
    convert hcol 0 (Or.inl rfl) (es u) using 2
    exact Iff.rfl
  have hidxR : ∀ u, ρ.prune.index u ρ.prune.right = if es u = t then 1 else 0 := by
    intro u
    show ρ.index (es u) (ec ρ.prune.right) = _
    rw [hR, hRv]
    convert hcol 1 (Or.inr rfl) (es u) using 2
    exact Iff.rfl
  have hiff : ∀ u, es u = t ↔ u = t' := fun u =>
    ⟨fun h => es.injective (h.trans hest.symm), fun h => h ▸ hest⟩
  refine ⟨t', ?_, ?_, ?_, ?_⟩
  · exact (hidxL t').trans (ite_eq_left hest)
  · exact (hidxR t').trans (ite_eq_left hest)
  · intro u hu
    have : ¬ es u = t := fun h => hu ((hiff u).mp h)
    rw [hidxL, hidxR, ite_eq_right this]
    exact ⟨rfl, rfl⟩
  · have hrow : ∑ w : Fin ρ.prune.circles, ρ.prune.index t' w =
        ∑ w : Fin ρ.circles, ρ.index t w := by
      show ∑ w : Fin ρ.keptCircles.card, ρ.index (es t') (ec w) = _
      rw [hest]
      have hsub : ∑ w : Fin ρ.keptCircles.card, ρ.index t (ec w) =
          ∑ w ∈ Finset.univ.map ec.toEmbedding, ρ.index t w := by
        rw [Finset.sum_map]
        rfl
      rw [hsub, Finset.map_orderEmbOfFin_univ]
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun w _ hw => ((notMem_keptCircles_iff ρ w).mp hw).1 t)
    rw [hrow]
    have h1 : ∀ w : Fin ρ.circles, ρ.index t w =
        termRow σ (some t, none, none) (mixedChoice c) w := fun w =>
      termRaw_index_of_eq σ (some t, none, none) (mixedChoice c) (u := t) rfl w
    simp only [h1]
    have hs := sum_linIndex ((decorated σ (some t, none, none)).shape.index
      (decorated σ (some t, none, none)).sq) (decorated σ (some t, none, none)).dec
      (mixedChoice c) hv
    have hdec : ∑ w : Fin (decorated σ (some t, none, none)).shape.circles,
        (decorated σ (some t, none, none)).shape.index
          (decorated σ (some t, none, none)).sq w = ∑ w, σ.index t w := by
      show ∑ w : Fin (σ.circles + 1 + 1), Fin.cases (motive := fun _ => ℕ) 0
        (fun w' => Fin.cases (motive := fun _ => ℕ) 0 (fun w'' => σ.index t w'') w') w = _
      simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_add]
    have ht3 : (Finset.univ.filter fun k => mixedChoice c k = true).card = 3 := by
      cases c <;> decide
    have hf1 : (Finset.univ.filter fun k => mixedChoice c k = false).card = 1 := by
      cases c <;> decide
    rw [ht3, hf1] at hs
    have hfin : ((∑ w, termRow σ (some t, none, none) (mixedChoice c) w : ℕ) : ℤ) =
        ((∑ w, σ.index t w + 2 : ℕ) : ℤ) := by
      have h1 : ((∑ w, termRow σ (some t, none, none) (mixedChoice c) w : ℕ) : ℤ) =
          ((∑ w : Fin (decorated σ (some t, none, none)).shape.circles,
            (decorated σ (some t, none, none)).shape.index
              (decorated σ (some t, none, none)).sq w : ℕ) : ℤ) + ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) :=
        hs
      rw [h1, hdec]
      push_cast
      ring
    exact_mod_cast hfin

/-- The root of the leading shape of `p`: the image of the lift square `p.2`. -/
noncomputable def rscLeadShapeRoot (σ : BipartiteShape) (p : RscLeadRoot σ) :
    Fin (rscLeadShape σ p).squares :=
  (exists_rscLeadShape_root σ p).choose

/-! ## The leading family -/

/-- The index of the leading family of a signed source `H`: a source `τ ∈ supp H` and a leading
root of `τ`. -/
abbrev RscLeadIndex (H : FramedCombination) :=
  Σ τ : {τ // τ ∈ H.support}, RscLeadRoot τ.val.toShape

/-- The framed leading shape of `p` (boundary renumbered to `0, 1`). -/
noncomputable def rscLeadFrame (H : FramedCombination) (p : RscLeadIndex H) : FramedShape :=
  (rscLeadShape p.1.val.toShape p.2).toFramed

/-- The renumbering isomorphism of the framed leading shape. -/
noncomputable def rscLeadFrameIso (H : FramedCombination) (p : RscLeadIndex H) :
    Iso (rscLeadFrame H p).toShape (rscLeadShape p.1.val.toShape p.2) :=
  (rscLeadShape p.1.val.toShape p.2).toFramedIso (rscLeadShape_left_ne_right _ _)

/-- The signed coefficient of `p`: the source coefficient times the exact pattern coefficient of
the leading term. -/
noncomputable def rscLeadCoefficient (H : FramedCombination) (d m : ℕ) (p : RscLeadIndex H) :
    ℝ :=
  H p.1.val * termCoeff p.1.val.toShape d m (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2

/-- The leading family as one wrap sequence; its first member is `𝔇₀^lead`. -/
noncomputable def rscLeadSequence (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  familyWrap v (rscLeadFrame H) (rscLeadCoefficient H d m)

/-- The root of the framed leading shape of `p`. -/
noncomputable def rscLeadRoot (H : FramedCombination) (p : RscLeadIndex H) :
    Fin (rscLeadFrame H p).toShape.squares :=
  (rscLeadFrameIso H p).square.symm (rscLeadShapeRoot _ p.2)

/-- The traversal of the framed leading shape of `p`: the pattern-term traversal of the source
traversal, transported along the renumbering. -/
noncomputable def rscLeadTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    Traversal (rscLeadFrame H p).toShape :=
  (termTraversal p.1.val.toShape (hH p.1.val p.1.property).traversal
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2).ofIso (rscLeadFrameIso H p).symm

/-- The branch weights of the framed leading shape of `p`. -/
noncomputable def rscLeadWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    BranchWeights (rscLeadTraversal H hH p) :=
  (termWeights (InitialWrapHermite.degreeFourRows_of_horizontalShape (hH p.1.val p.1.property))
    (InitialRootedWick.horizontal_source_regularColumns (hH p.1.val p.1.property))
    (hH p.1.val p.1.property).traversal (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2).ofIso
      (rscLeadFrameIso H p).symm

/-- Rootedness transports along an isomorphism of shapes. -/
private theorem rootBoundary_of_iso {σ τ : BipartiteShape} (e : Iso σ τ) (t : Fin τ.squares)
    (hL : τ.index t τ.left = 1) (hR : τ.index t τ.right = 1)
    (hu : ∀ u, u ≠ t → τ.index u τ.left = 0 ∧ τ.index u τ.right = 0) :
    σ.index (e.square.symm t) σ.left = 1 ∧ σ.index (e.square.symm t) σ.right = 1 ∧
      (∀ u, u ≠ e.square.symm t → σ.index u σ.left = 0 ∧ σ.index u σ.right = 0) ∧
      ∑ w, σ.index (e.square.symm t) w = ∑ w, τ.index t w := by
  have hedge : ∀ a b, σ.index a b = τ.index (e.square a) (e.circle b) := fun a b =>
    (e.edge a b).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hedge, Equiv.apply_symm_apply, e.left]
    exact hL
  · rw [hedge, Equiv.apply_symm_apply, e.right]
    exact hR
  · intro u hu'
    have hne : e.square u ≠ t := fun h => hu' (by rw [← h, Equiv.symm_apply_apply])
    rw [hedge, hedge, e.left, e.right]
    exact hu _ hne
  · simp only [hedge, Equiv.apply_symm_apply]
    exact Equiv.sum_comp e.circle (fun w => τ.index t w)

/-- The first member of the framed wrap sequence of a framed leading shape is its matrix: the
two boundary circles meet exactly the root, so the matrix is symmetric. -/
private theorem framedWrap_rscLeadFrame_zero (H : FramedCombination) (p : RscLeadIndex H)
    (v : Fin m → Fin d → ℝ) :
    framedWrap v (rscLeadFrame H p) 0 = (rscLeadShape p.1.val.toShape p.2).matrix v := by
  obtain ⟨h1, h2, h3, -⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨a, b, c, -⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  have hsymm : ((rscLeadFrame H p).toShape.matrix v).IsSymm :=
    matrix_isSymm_of_index_left_eq _ (fun s => by
      by_cases hs : s = (rscLeadFrameIso H p).square.symm
          (exists_rscLeadShape_root p.1.val.toShape p.2).choose
      · rw [hs, a, b]
      · rw [(c s hs).1, (c s hs).2]) v
  rw [← (rscLeadFrameIso H p).matrix_eq v]
  show (1 / 2 : ℝ) • ((rscLeadFrame H p).toShape.matrix v +
    ((rscLeadFrame H p).toShape.matrix v)ᵀ) = _
  rw [hsymm.eq, ← two_smul ℝ, smul_smul]
  norm_num

/-- The first member of the leading family is the leading part of the signed repeated-sample
collision. -/
theorem rscLeadSequence_zero (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rscLeadSequence H v 0 = ∑ τ ∈ H.support, H τ • ∑ p : RscLeadRoot τ.toShape,
      termCoeff τ.toShape d m (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 •
        (rscLeadShape τ.toShape p).matrix v := by
  unfold rscLeadSequence familyWrap
  simp only [framedWrap_rscLeadFrame_zero]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort H.support]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [smul_smul]
  rfl

/-- The leading family vanishes for the zero source. -/
@[simp] theorem rscLeadSequence_zero_source (v : Fin m → Fin d → ℝ) (k : ℕ) :
    rscLeadSequence 0 v k = 0 := by
  have : IsEmpty (RscLeadIndex (0 : FramedCombination)) :=
    ⟨fun p => Finsupp.mem_support_iff.mp p.1.2 rfl⟩
  simp [rscLeadSequence, familyWrap]

/-- Both boundary circles of a framed leading shape are `h₁`-leaves of its root and meet no
other square. -/
theorem rscLeadFrame_root_boundary (H : FramedCombination) (p : RscLeadIndex H) :
    (rscLeadFrame H p).toShape.index (rscLeadRoot H p) (rscLeadFrame H p).toShape.left = 1 ∧
      (rscLeadFrame H p).toShape.index (rscLeadRoot H p) (rscLeadFrame H p).toShape.right = 1 ∧
      ∀ u, u ≠ rscLeadRoot H p →
        (rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.left = 0 ∧
          (rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.right = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨a, b, c, -⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  exact ⟨a, b, c⟩

/-- For a horizontal source the root row of a framed leading shape has sum six. -/
theorem rscLeadFrame_root_row_sum (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    ∑ w, (rscLeadFrame H p).toShape.index (rscLeadRoot H p) w = 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := (exists_rscLeadShape_root p.1.val.toShape p.2).choose_spec
  obtain ⟨-, -, -, h5⟩ := rootBoundary_of_iso (rscLeadFrameIso H p) _ h1 h2 h3
  exact h5.trans (h4.trans (by rw [(hH p.1.val p.1.property).row_sum]))

/-- GW data of a framed leading shape: admissible, active degrees `≤ 8`, indices `≤ 6`, and at
most three more vertices than its source. -/
theorem rscLeadFrame_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    GeometricWord.Admissible (rscLeadFrame H p).toShape ∧
      (∀ x, activeDegree (rscLeadFrame H p).toShape x ≤ 8) ∧
      (∀ u w, (rscLeadFrame H p).toShape.index u w ≤ 6) ∧
      (rscLeadFrame H p).toShape.vertexCount ≤ p.1.val.toShape.vertexCount + 3 := by
  have hτ := hH p.1.val p.1.property
  have hv := termValid_rscLeadPattern p.1.val.toShape p.2
  have hnd := rscLeadShape_left_ne_right p.1.val.toShape p.2
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  have hadm : GeometricWord.Admissible (rscLeadShape p.1.val.toShape p.2) :=
    admissible_termShape_of_boundaryParity _ hr hc _ _ hv (by
      change (0 : Fin (p.1.val.toShape.circles + 1 + 1)) ≠ 1
      exact Fin.zero_ne_one)
  have he := (rscLeadFrameIso H p).symm
  have hsq := Fintype.card_congr (rscLeadFrameIso H p).square
  have hci := Fintype.card_congr (rscLeadFrameIso H p).circle
  simp only [Fintype.card_fin] at hsq hci
  refine ⟨he.admissible hadm, he.activeDegree_le ?_, he.index_le ?_, ?_⟩
  · exact termShape_activeDegree_le _ (fun x => hτ.activeDegree_le x) _ _
  · exact termShape_index_le _ (fun u w => hτ.boundedIndex u w) _ _
  · have : (rscLeadShape p.1.val.toShape p.2).squares +
        (rscLeadShape p.1.val.toShape p.2).circles ≤
        p.1.val.toShape.squares + p.1.val.toShape.circles + 3 :=
      termShape_size_le p.1.val.toShape (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2
    unfold BipartiteShape.vertexCount
    change (rscLeadFrame H p).toShape.squares + (rscLeadFrame H p).toShape.circles ≤ _
    omega

/-- Every valid off-diagonal pattern term of every stem of a framed leading shape is admissible
(even rows and boundary columns survive all lifts). -/
theorem rscLeadFrame_all_pattern_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) (k : ℕ)
    (π : Pattern (FramedShape.stem k (rscLeadFrame H p)).toShape) (b : Fin 4 → Bool)
    (hv : TermValid _ π b) (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem k (rscLeadFrame H p)).toShape π b) := by
  have hτ := hH p.1.val p.1.property
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hr1, hc1⟩ := boundaryParity_termShape p.1.val.toShape hr hc
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2 (termValid_rscLeadPattern _ p.2)
  have hr2 := EvenRows.of_iso (rscLeadFrameIso H p) hr1
  have hc2 := BoundaryColumns.of_iso (rscLeadFrameIso H p) hc1
  obtain ⟨hr3, hc3⟩ := boundaryParity_stem (rscLeadFrame H p) hr2 hc2 k
  exact admissible_termShape_of_boundaryParity _ hr3 hc3 π b hv hnd

/-- A framed leading shape has no zeroable row: a square whose row vanishes off the boundary and
one more circle, with odd entries at both boundary circles, has row sum at least six. -/
theorem rscLeadFrame_noZeroableRow (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    ∀ (u : Fin (rscLeadFrame H p).toShape.squares) (c : Fin (rscLeadFrame H p).toShape.circles),
      (∀ w, w ≠ (rscLeadFrame H p).toShape.left → w ≠ (rscLeadFrame H p).toShape.right →
        w ≠ c → (rscLeadFrame H p).toShape.index u w = 0) →
      Odd ((rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.left) →
      Odd ((rscLeadFrame H p).toShape.index u (rscLeadFrame H p).toShape.right) →
      6 ≤ ∑ w, (rscLeadFrame H p).toShape.index u w := by
  intro u c _ hoL _
  by_cases hu : u = rscLeadRoot H p
  · subst hu
    exact (rscLeadFrame_root_row_sum H hH p).ge
  · rw [(rscLeadFrame_root_boundary H p).2.2 u hu |>.1] at hoL
    exact absurd hoL (by decide)

/-- The traversal of a framed leading shape has at most nine roots. -/
theorem rscLeadTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    (rscLeadTraversal H hH p).roots.card ≤ 9 := by
  have hτ := hH p.1.val p.1.property
  have h1 := Traversal.ofIso_roots_card_le (termTraversal p.1.val.toShape hτ.traversal
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2) (rscLeadFrameIso H p).symm
  have h2 := termTraversal_roots_card_le p.1.val.toShape hτ.traversal
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2
  rw [hτ.traversal_roots_card] at h2
  exact h1.trans h2

/-- The branch factor of a framed leading shape is at most `12⁵ (8!)⁵` times `12^{|τ|}`. -/
theorem rscLeadWeights_factor_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscLeadIndex H) :
    ((rscLeadWeights H hH p).factor : ℝ) ≤
      ((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ) * (12 : ℝ) ^ p.1.val.toShape.vertexCount := by
  have hτ := hH p.1.val p.1.property
  have h1 := BranchWeights.factor_ofIso_le (termWeights
    (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
    (InitialRootedWick.horizontal_source_regularColumns hτ) hτ.traversal
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2) (rscLeadFrameIso H p).symm
  have h2 := termWeights_factor_le (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
    (InitialRootedWick.horizontal_source_regularColumns hτ) hτ.traversal
    (rscLeadPattern _ p.2).1 (rscLeadPattern _ p.2).2
  have h3 : 12 ^ (hτ.traversal.exceptionalCount + 5) * Nat.factorial 8 ^ 5 ≤
      12 ^ (p.1.val.toShape.vertexCount + 5) * Nat.factorial 8 ^ 5 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right hτ.traversal_exceptionalCount_le 5))
  have h4 : ((rscLeadWeights H hH p).factor) ≤
      12 ^ 5 * Nat.factorial 8 ^ 5 * 12 ^ p.1.val.toShape.vertexCount := by
    have := h1.trans (h2.trans h3)
    calc _ ≤ _ := this
      _ = _ := by ring
  exact_mod_cast h4

/-- For a horizontal source of at most `Dv` vertices, `12^{|τ|} √(∏ index!) ≤ 16^{Dv}`. -/
private theorem twelve_pow_mul_sqrt_hermite_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) :
    (12 : ℝ) ^ τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape) ≤ 16 ^ Dv := by
  have hrow := InitialWrapHermite.degreeFourRows_of_horizontalShape hτ
  have hb : τ.interior + 1 = 2 * τ.squares := VerticalRootPairGramWick.properHorizontalShape_balanced hτ
  have hs3 : 3 * τ.squares ≤ τ.toShape.vertexCount := by
    change 3 * τ.squares ≤ τ.squares + (τ.interior + 2)
    omega
  have hh : (hermiteFactorialWeight τ.toShape : ℝ) ≤ (4 : ℝ) ^ τ.squares := by
    exact_mod_cast FramedShape.hermiteFactorialWeight_le hrow hτ.boundedIndex
  calc _ ≤ (12 : ℝ) ^ τ.toShape.vertexCount * 2 ^ τ.squares :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_pow_of_le_four_pow hh) (by positivity)
    _ ≤ 16 ^ τ.toShape.vertexCount := twelve_pow_mul_two_pow_le_sixteen_pow hs3
    _ ≤ 16 ^ Dv := pow_le_pow_right₀ (by norm_num) hsize

/-- For `0 < γ ≤ 1`, the power `γ^((sq − 1)/2)` of a nonempty shape is at most one. -/
private theorem gamma_pow_le_one {τ : FramedShape} (hτ : ProperHorizontalShape τ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) ≤ 1 := by
  apply Real.rpow_le_one hγ0.le hγ1
  have hs : (1 : ℝ) ≤ τ.toShape.squares := by exact_mod_cast hτ.squares_pos
  linarith

/-- Mass of the leading terms of one source: at most two, each first order. -/
private theorem rscLead_source_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) {γ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∑ q : RscLeadRoot τ.toShape, |termCoeff τ.toShape d m (rscLeadPattern _ q).1
        (rscLeadPattern _ q).2| *
      (shapeWeight d γ (rscLeadShape τ.toShape q) * (12 : ℝ) ^ τ.toShape.vertexCount) ≤
      2 * (4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hherm := twelve_pow_mul_sqrt_hermite_le hτ hsize
  have hpow := gamma_pow_le_one hτ hγ0 hγ1
  have hbound : ∀ q : RscLeadRoot τ.toShape,
      |termCoeff τ.toShape d m (rscLeadPattern _ q).1 (rscLeadPattern _ q).2| *
        (shapeWeight d γ (rscLeadShape τ.toShape q) * (12 : ℝ) ^ τ.toShape.vertexCount) ≤
        4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ) := by
    intro q
    have h1 := termMass_le τ.toShape (I := 2) (fun u w => hτ.boundedIndex u w) hd hm hγ0 hγ1
      (rscLeadPattern _ q).1 (rscLeadPattern _ q).2 (-1) (fun _ _ => by
        have := effTwice_rscLeadPattern_le hτ q
        rw [hτ.twiceExponent] at this
        simpa using this)
    have hd0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    have hexp : ((((-1 : ℤ)) : ℝ) / 2) = -1 / 2 := by norm_num
    rw [hexp] at h1
    have h1' : |termCoeff τ.toShape d m (rscLeadPattern _ q).1 (rscLeadPattern _ q).2| *
        shapeWeight d γ (termShape τ.toShape (rscLeadPattern _ q).1 (rscLeadPattern _ q).2) ≤
        4 ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) *
          γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) :=
      h1.trans_eq (by norm_num [Nat.factorial])
    calc _ = (|termCoeff τ.toShape d m (rscLeadPattern _ q).1 (rscLeadPattern _ q).2| *
          shapeWeight d γ (termShape τ.toShape (rscLeadPattern _ q).1 (rscLeadPattern _ q).2)) *
          (12 : ℝ) ^ τ.toShape.vertexCount := by
          unfold rscLeadShape
          ring
      _ ≤ (4 ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) *
          γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ)) *
          (12 : ℝ) ^ τ.toShape.vertexCount := mul_le_mul_of_nonneg_right h1' (by positivity)
      _ = 4 ^ 4 * 720 ^ 2 * ((12 : ℝ) ^ τ.toShape.vertexCount *
          Real.sqrt (hermiteFactorialWeight τ.toShape)) *
          γ ^ (((τ.toShape.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ 4 ^ 4 * 720 ^ 2 * 16 ^ Dv * 1 * (d : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ (fun q (_ : q ∈ Finset.univ) => hbound q)
  rw [Finset.card_univ] at hsum
  refine hsum.trans ?_
  rw [nsmul_eq_mul]
  have hc : (Fintype.card (RscLeadRoot τ.toShape) : ℝ) ≤ 2 := by
    exact_mod_cast card_rscLeadRoot_le hτ
  have hB : 0 ≤ (4 : ℝ) ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right hc hB

/-- **First-order mass of the leading family**: with the source factors `12^{|τ_p|}`,
`Σ_p |c_p| w(λ_p) 12^{|τ_p|} ≤ (A 16^{Dv}) · 2 · 4⁴ · (6!)² · d^{-1/2}`. -/
theorem rscLead_mass_le (H : FramedCombination) (Dv : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) {γ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∑ p : RscLeadIndex H, |rscLeadCoefficient H d m p| *
        (shapeWeight d γ (rscLeadFrame H p).toShape * (12 : ℝ) ^ p.1.val.toShape.vertexCount) ≤
      (A * 16 ^ Dv) * (2 * 4 ^ 4 * 720 ^ 2 * (d : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hd2] at hcal
    exact hcal
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hB : 0 ≤ (4 : ℝ) ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hper : ∀ τ : {τ // τ ∈ H.support},
      ∑ q : RscLeadRoot τ.val.toShape, |rscLeadCoefficient H d m ⟨τ, q⟩| *
        (shapeWeight d γ (rscLeadFrame H ⟨τ, q⟩).toShape * (12 : ℝ) ^ τ.val.toShape.vertexCount) ≤
        |H τ.val| * (2 * (4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ))) := by
    intro τ
    have hτ := horizontalSpace_support hH.1 _ τ.property
    have h := rscLead_source_mass_le hτ (hH.2.1 _ τ.property) hd hm hγ0 hγ1
    calc _ = |H τ.val| * ∑ q : RscLeadRoot τ.val.toShape,
          |termCoeff τ.val.toShape d m (rscLeadPattern _ q).1 (rscLeadPattern _ q).2| *
          (shapeWeight d γ (rscLeadShape τ.val.toShape q) *
            (12 : ℝ) ^ τ.val.toShape.vertexCount) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Iso.shapeWeight_eq (rscLeadFrameIso H ⟨τ, q⟩)]
          unfold rscLeadCoefficient
          rw [abs_mul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [Fintype.sum_sigma]
  calc _ ≤ ∑ τ : {τ // τ ∈ H.support},
        |H τ.val| * (2 * (4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ))) :=
        Finset.sum_le_sum (fun τ _ => hper τ)
    _ = (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) *
        (2 * (4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ))) := by rw [Finset.sum_mul]
    _ ≤ A * (2 * (4 ^ 4 * 720 ^ 2 * 16 ^ Dv * (d : ℝ) ^ (-1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by ring

/-! ## The remaining family -/

/-- The index of the remaining old-lift terms of a signed source `H`. -/
abbrev RscRestIndex (H : FramedCombination) :=
  Σ τ : {τ // τ ∈ H.support},
    {j : Pattern τ.val.toShape × (Fin 4 → Bool) // j ∈ rscRestTerms τ.val.toShape}

/-- The shape of a remaining old-lift term. -/
noncomputable def rscRestShape (H : FramedCombination) (p : RscRestIndex H) : BipartiteShape :=
  termShape p.1.val.toShape p.2.val.1 p.2.val.2

/-- The remaining field `R^rsc = Σ_τ H τ • (repeatedSampleCollision τ v − leading part)`. -/
noncomputable def rscRestField (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ p : RscRestIndex H,
    H p.1.val • termCoeff p.1.val.toShape d m p.2.val.1 p.2.val.2 • (rscRestShape H p).matrix v

/-- The traversal of a remaining term: the pattern-term traversal of the source traversal. -/
noncomputable def rscRestTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H) :
    Traversal (rscRestShape H p) :=
  termTraversal p.1.val.toShape (hH p.1.val p.1.property).traversal p.2.val.1 p.2.val.2

/-- The branch weights of a remaining term. -/
noncomputable def rscRestWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H) :
    BranchWeights (rscRestTraversal H hH p) :=
  termWeights (InitialWrapHermite.degreeFourRows_of_horizontalShape (hH p.1.val p.1.property))
    (InitialRootedWick.horizontal_source_regularColumns (hH p.1.val p.1.property))
    (hH p.1.val p.1.property).traversal p.2.val.1 p.2.val.2

/-- The remaining field as a double sum over the sources and their remaining terms. -/
theorem rscRestField_eq_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    rscRestField H v = ∑ τ ∈ H.support, H τ • ∑ j ∈ rscRestTerms τ.toShape,
      termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  unfold rscRestField
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort H.support]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.smul_sum, ← Finset.sum_coe_sort (rscRestTerms τ.val.toShape)]
  rfl

/-- The remaining field vanishes for the zero source. -/
@[simp] theorem rscRestField_zero_source (v : Fin m → Fin d → ℝ) : rscRestField 0 v = 0 := by
  have : IsEmpty (RscRestIndex (0 : FramedCombination)) :=
    ⟨fun p => Finsupp.mem_support_iff.mp p.1.2 rfl⟩
  simp [rscRestField]

/-- GW data of a remaining term: active degrees `≤ 8`, indices `≤ 6`, and at most three more
vertices than its source. -/
theorem rscRestShape_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H) :
    (∀ x, activeDegree (rscRestShape H p) x ≤ 8) ∧
      (∀ u w, (rscRestShape H p).index u w ≤ 6) ∧
      (rscRestShape H p).vertexCount ≤ p.1.val.toShape.vertexCount + 3 := by
  have hτ := hH p.1.val p.1.property
  refine ⟨termShape_activeDegree_le _ (fun x => hτ.activeDegree_le x) _ _,
    termShape_index_le _ (fun u w => hτ.boundedIndex u w) _ _, ?_⟩
  have := termShape_size_le p.1.val.toShape p.2.val.1 p.2.val.2
  show (termShape _ _ _).squares + (termShape _ _ _).circles ≤ _
  exact this

/-- A remaining term with a nonzero pattern coefficient has an admissible shape. -/
theorem rscRestShape_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H)
    (hc : termCoeff p.1.val.toShape d m p.2.val.1 p.2.val.2 ≠ 0) :
    GeometricWord.Admissible (rscRestShape H p) := by
  have hτ := hH p.1.val p.1.property
  obtain ⟨hrow, hcol⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hv, hnd⟩ := termValid_and_left_ne_right_of_termCoeff_ne_zero _ _ _ hc
  exact admissible_termShape_of_boundaryParity _ hrow hcol _ _ hv hnd

/-- The traversal of a remaining term has at most nine roots. -/
theorem rscRestTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H) :
    (rscRestTraversal H hH p).roots.card ≤ 9 := by
  have hτ := hH p.1.val p.1.property
  have h2 := termTraversal_roots_card_le p.1.val.toShape hτ.traversal p.2.val.1 p.2.val.2
  rw [hτ.traversal_roots_card] at h2
  exact h2

/-- The branch factor of a remaining term is at most `12⁵ (8!)⁵` times `12^{|τ|}`. -/
theorem rscRestWeights_factor_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (p : RscRestIndex H) :
    ((rscRestWeights H hH p).factor : ℝ) ≤
      ((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ) * (12 : ℝ) ^ p.1.val.toShape.vertexCount := by
  have hτ := hH p.1.val p.1.property
  have h2 := termWeights_factor_le (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
    (InitialRootedWick.horizontal_source_regularColumns hτ) hτ.traversal p.2.val.1 p.2.val.2
  have h3 : 12 ^ (hτ.traversal.exceptionalCount + 5) * Nat.factorial 8 ^ 5 ≤
      12 ^ (p.1.val.toShape.vertexCount + 5) * Nat.factorial 8 ^ 5 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right hτ.traversal_exceptionalCount_le 5))
  have h4 : ((rscRestWeights H hH p).factor) ≤
      12 ^ 5 * Nat.factorial 8 ^ 5 * 12 ^ p.1.val.toShape.vertexCount := by
    calc _ ≤ _ := h2.trans h3
      _ = _ := by ring
  exact_mod_cast h4

/-- **Second-order mass of the remaining terms of one source**: their total mass is at most
`16 · 4⁴ · (6!)² (|τ| + 1)³ d^{-1} √(∏ index!)`. -/
theorem rscRest_source_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∑ j ∈ rscRestTerms τ.toShape, |termCoeff τ.toShape d m j.1 j.2| *
        shapeWeight d γ (termShape τ.toShape j.1 j.2) ≤
      16 * 4 ^ 4 * 720 ^ 2 * ((τ.toShape.vertexCount : ℝ) + 1) ^ 3 * (d : ℝ) ^ (-1 : ℝ) *
        Real.sqrt (hermiteFactorialWeight τ.toShape) := by
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hd2] at hcal
    exact hcal
  have hpow := gamma_pow_le_one hτ hγ0 hγ1
  have hbound : ∀ j ∈ rscRestTerms τ.toShape,
      |termCoeff τ.toShape d m j.1 j.2| * shapeWeight d γ (termShape τ.toShape j.1 j.2) ≤
        4 ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) * 1 *
          (d : ℝ) ^ (-1 : ℝ) := by
    intro j hj
    have h1 := termMass_le τ.toShape (I := 2) (fun u w => hτ.boundedIndex u w) hd hm hγ0 hγ1
      j.1 j.2 (-2) (fun hv _ => by
        have := effTwice_le_of_mem_rscRestTerms hτ j hj hv
        rw [hτ.twiceExponent] at this
        simpa using this)
    have hexp : ((((-2 : ℤ)) : ℝ) / 2) = -1 := by norm_num
    rw [hexp] at h1
    refine h1.trans ?_
    have : ((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2 = 4 ^ 4 * 720 ^ 2 := by
      norm_num [Nat.factorial]
    calc _ = (((2 + 2 : ℕ) : ℝ) ^ 4 * (((2 + 4).factorial : ℕ) : ℝ) ^ 2) *
          Real.sqrt (hermiteFactorialWeight τ.toShape) *
          γ ^ (((τ.squares : ℝ) - 1) / 2) * (d : ℝ) ^ (-1 : ℝ) := by rfl
      _ ≤ 4 ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) * 1 *
          (d : ℝ) ^ (-1 : ℝ) := by
        rw [this]
        gcongr
        exact hpow
  have hsum := Finset.sum_le_card_nsmul (rscRestTerms τ.toShape) _ _ hbound
  have hcard : (rscRestTerms τ.toShape).card ≤ 16 * (τ.toShape.vertexCount + 1) ^ 3 := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    unfold BipartiteShape.vertexCount
    have h1 : τ.toShape.squares + 1 ≤ τ.toShape.squares + τ.toShape.circles + 1 := by omega
    have h2 : τ.toShape.circles + 1 ≤ τ.toShape.squares + τ.toShape.circles + 1 := by omega
    calc (τ.toShape.squares + 1) * ((τ.toShape.circles + 1) * (τ.toShape.circles + 1)) * 2 ^ 4
        ≤ (τ.toShape.squares + τ.toShape.circles + 1) *
          ((τ.toShape.squares + τ.toShape.circles + 1) *
            (τ.toShape.squares + τ.toShape.circles + 1)) * 2 ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2))
      _ = 16 * (τ.toShape.squares + τ.toShape.circles + 1) ^ 3 := by ring
  have hcard' : ((rscRestTerms τ.toShape).card : ℝ) ≤
      16 * ((τ.toShape.vertexCount : ℝ) + 1) ^ 3 := by
    exact_mod_cast hcard
  refine hsum.trans ?_
  rw [nsmul_eq_mul]
  have hB : 0 ≤ (4 : ℝ) ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) * 1 *
      (d : ℝ) ^ (-1 : ℝ) := by positivity
  calc _ ≤ (16 * ((τ.toShape.vertexCount : ℝ) + 1) ^ 3) *
        (4 ^ 4 * 720 ^ 2 * Real.sqrt (hermiteFactorialWeight τ.toShape) * 1 *
          (d : ℝ) ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_right hcard' hB
    _ = _ := by ring

/-! ## Exact identities -/

/-- **The signed repeated-sample collision splits** into the first member of the leading family
and the remaining field (exact, any signed source). -/
theorem sum_repeatedSampleCollision_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v =
      rscLeadSequence H v 0 + rscRestField H v := by
  simp only [repeatedSampleCollision_eq_lead_add_rest, smul_add, Finset.sum_add_distrib]
  rw [rscLeadSequence_zero, rscRestField_eq_sum]

/-- The repeated-sample collision of a framed shape is symmetric. -/
private theorem repeatedSampleCollision_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (repeatedSampleCollision τ v).IsSymm := by
  rw [repeatedSample_eq_normal_add_derivatives]
  exact (offdiagLift_isSymm v _).add (offdiagLift_isSymm v _)

/-- The repeated-sample collision of a framed shape has zero diagonal. -/
private theorem repeatedSampleCollision_offDiag (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (repeatedSampleCollision τ v) = repeatedSampleCollision τ v := by
  rw [repeatedSample_eq_normal_add_derivatives, map_add]
  have h : ∀ w, offdiagProjection d (offdiagLift v w) = offdiagLift v w := fun w =>
    offdiagProjection_idempotent (liftMap v w)
  rw [h, h]

/-- The remaining field is symmetric. -/
theorem rscRestField_isSymm (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    (rscRestField H v).IsSymm := by
  have hR : rscRestField H v =
      ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v - rscLeadSequence H v 0 := by
    rw [sum_repeatedSampleCollision_eq]
    abel
  rw [hR]
  refine Matrix.IsSymm.sub ?_ (familyWrap_isSymm v _ _ 0)
  show (∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v)ᵀ = _
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun τ _ => by
    rw [Matrix.transpose_smul, (repeatedSampleCollision_isSymm τ v).eq])

/-- The remaining field has zero diagonal. -/
theorem rscRestField_offDiag (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (rscRestField H v) = rscRestField H v := by
  have hR : rscRestField H v =
      ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v - rscLeadSequence H v 0 := by
    rw [sum_repeatedSampleCollision_eq]
    abel
  rw [hR, map_sub, map_sum]
  simp only [map_smul, repeatedSampleCollision_offDiag]
  rw [show offdiagProjection d (rscLeadSequence H v 0) = rscLeadSequence H v 0 from
    familyWrap_offDiag v _ _ 0]

/-- **Route B at the lift level**: `A s = A N(H) − Σ_τ H τ • repeatedSampleCollision τ v`. -/
theorem offdiagLift_sourceDerivativeInitialCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceDerivativeInitialCoordinates H v) =
      offdiagLift v (signedNormalOccupiedSampleWeight H v) -
        ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v := by
  simp only [sourceDerivativeInitialCoordinates, signedNormalWeight_eq_sum,
    repeatedSample_eq_normal_add_derivatives, map_neg, map_sum, map_smul, smul_add,
    Finset.sum_add_distrib]
  abel

/-- **The source-derivative receiver** (exact on `IsUnit (det G)`):
`A G⁻¹ s = A G⁻¹ N(H) − 𝓡 Y₀ − 𝓡 R^rsc`. -/
theorem sourceDerivativeReceiver_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) :
    offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ signedNormalOccupiedSampleWeight H v) -
        offdiagReceiver v (rscLeadSequence H v 0) - offdiagReceiver v (rscRestField H v) := by
  have h := offdiagLift_sourceDerivativeInitialCoordinates H v
  have hs : ∑ τ ∈ H.support, H τ • repeatedSampleCollision τ v =
      rscLeadSequence H v 0 + rscRestField H v := sum_repeatedSampleCollision_eq H v
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq_offdiagReceiver v
  rw [← offdiagReceiver_offdiagLift v hG, ← offdiagReceiver_offdiagLift v hG, h, hs,
    ← hΦ, ← hΦ, ← hΦ, ← hΦ, map_sub, map_add]
  abel

/-! ## Events -/

/-- **The rooted residual of the leading family**: `‖F₀‖_F ≤ A 16^{Dv} d^{-15/32}`, except with
probability `d^{-5}`, eventually in `d` and uniformly in the signed source and its budget. -/
theorem eventually_rscLead_mpResidual_frob_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d m {v | ¬frobInner (mpResidual v γ (rscLeadSequence H v) 0)
          (mpResidual v γ (rscLeadSequence H v) 0) ≤
            ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
        ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  let F : ℝ := ((12 ^ 5 * Nat.factorial 8 ^ 5 * Nat.factorial 12 ^ 5 : ℕ) : ℝ)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  filter_upwards [eventually_familyWrap_mpResidual_frob_failure_le 8 6 9 1 3
    (2 * 4 ^ 4 * 720 ^ 2) F hF, Filter.eventually_ge_atTop 1] with d hd hd1
  intro m γ hcal hγ hγ1 H Dv A hH hDv
  have hd1' : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hA0 : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | ¬frobInner (mpResidual v γ (rscLeadSequence H v) 0)
        (mpResidual v γ (rscLeadSequence H v) 0) ≤
          ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hbad
      apply hbad
      have hY : rscLeadSequence H v = fun _ => 0 := by
        funext k
        rw [hHz]
        exact rscLeadSequence_zero_source v k
      simp [hY, mpResidual, hAz, frobInner]
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm (p : RscLeadIndex H) := rscLeadFrame_metadata H hp p
  have hdeg (p : RscLeadIndex H) :
      ∀ x, activeDegree (rscLeadFrame H p).toShape x ≤ 8 := (hm p).2.1
  have hfactor (p : RscLeadIndex H) (j : RootTerm (rscLeadFrame H p)) :
      ((((rscLeadWeights H hp p).rootTerm (hdeg p) j).factor : ℕ) : ℝ) ≤
        F * (12 : ℝ) ^ p.1.val.toShape.vertexCount := by
    have h1 := (rscLeadWeights H hp p).factor_rootTerm_le (hdeg p) j
    have h2 := rscLeadWeights_factor_le H hp p
    have h3 : ((((rscLeadWeights H hp p).rootTerm (hdeg p) j).factor : ℕ) : ℝ) ≤
        (((rscLeadWeights H hp p).factor : ℕ) : ℝ) * ((Nat.factorial (8 + 4) : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast h1
    refine h3.trans ?_
    calc _ ≤ (((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ) * (12 : ℝ) ^ p.1.val.toShape.vertexCount) *
          ((Nat.factorial (8 + 4) : ℕ) : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
        simp only [F]
        push_cast
        ring
  have hsize (p : RscLeadIndex H) :
      (((rscLeadFrame H p).squares + ((rscLeadFrame H p).interior + 2) : ℕ) : ℝ) ≤
        1 * Real.log (d : ℝ) + 3 := by
    have hs : (rscLeadFrame H p).toShape.vertexCount ≤ Dv + 3 :=
      (hm p).2.2.2.trans (Nat.add_le_add_right (hH.2.1 p.1.val p.1.property) 3)
    have hsR : (((rscLeadFrame H p).squares + ((rscLeadFrame H p).interior + 2) : ℕ) : ℝ) ≤
        (Dv : ℝ) + 3 := by exact_mod_cast hs
    linarith only [hsR, hDv]
  refine hd m γ hcal hγ hγ1 (rscLeadFrame H) (rscLeadTraversal H hp)
    (fun p j => (rscLeadWeights H hp p).rootTerm (hdeg p) j) (rscLeadCoefficient H d m)
    (fun p => (12 : ℝ) ^ p.1.val.toShape.vertexCount) (rscLeadRoot H) (A * 16 ^ Dv)
    (by positivity) (fun p => (hm p).1)
    (fun p => (rscLeadFrame_root_boundary H p).1) (fun p => (rscLeadFrame_root_boundary H p).2.1)
    (fun p => (rscLeadFrame_root_boundary H p).2.2)
    (fun p => Or.inl (by rw [rscLeadFrame_root_row_sum H hp p]; norm_num))
    (fun p π b hv hnd => rscLeadFrame_all_pattern_admissible H hp p 0 π b hv hnd)
    hdeg (fun p => (hm p).2.2.1) hsize hfactor
    (fun p => rscLeadTraversal_roots_card_le H hp p)
    (fun p => by positivity) ?_
  have hmass := rscLead_mass_le H Dv A hH hd1' hcal hγ0 (by linarith only [hγ1])
  convert hmass using 2

/-- **The rooted receiver of the leading family**: on the MP window,
`𝓡 Y₀` has quadratic-form radius `2101 (K+3)² A 16^{Dv} d^{-15/32}`, except with probability
`(K+3) d^{-5} + d^{-4}`, eventually in `d` and uniformly in the source, its budget and the cap
`8 log d ≤ K ≤ κ log d`. -/
theorem eventually_rscLead_receiver_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log (d : ℝ) → ∀ K : ℕ, 8 * Real.log (d : ℝ) ≤ K →
      (K : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
        ¬QFBound (offdiagReceiver v (rscLeadSequence H v 0))
          (2101 * ((K : ℝ) + 3) ^ 2 * ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)))} ≤
        ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) := by
  let F : ℝ := ((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  filter_upwards [eventually_rootedFamily_receiver_failure_le 8 6 9 1 3
    (2 * 4 ^ 4 * 720 ^ 2) F κ hF, Filter.eventually_ge_atTop 1] with d hd hd1
  intro m γ hcal hγ hγ1 H Dv A hH hDv K hK8 hK
  have hd1' : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hA0 : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | RemainingScaffold.OffdiagWindowGood γ v ∧
        ¬QFBound (offdiagReceiver v (rscLeadSequence H v 0))
          (2101 * ((K : ℝ) + 3) ^ 2 * ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨-, hbad⟩
      apply hbad
      have hY : rscLeadSequence H v 0 = 0 := by
        rw [hHz]
        exact rscLeadSequence_zero_source v 0
      rw [hY, ← (exists_linearMap_eq_offdiagReceiver v).choose_spec 0, map_zero]
      simp only [hAz, zero_mul, mul_zero]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm (p : RscLeadIndex H) := rscLeadFrame_metadata H hp p
  have hdeg (p : RscLeadIndex H) :
      ∀ x, activeDegree (rscLeadFrame H p).toShape x ≤ 8 := (hm p).2.1
  have hfactor (p : RscLeadIndex H) :
      (((rscLeadWeights H hp p).factor : ℕ) : ℝ) ≤
        F * (12 : ℝ) ^ p.1.val.toShape.vertexCount := rscLeadWeights_factor_le H hp p
  have hsize (p : RscLeadIndex H) :
      (((rscLeadFrame H p).squares + ((rscLeadFrame H p).interior + 2) : ℕ) : ℝ) ≤
        1 * Real.log (d : ℝ) + 3 := by
    have hs : (rscLeadFrame H p).toShape.vertexCount ≤ Dv + 3 :=
      (hm p).2.2.2.trans (Nat.add_le_add_right (hH.2.1 p.1.val p.1.property) 3)
    have hsR : (((rscLeadFrame H p).squares + ((rscLeadFrame H p).interior + 2) : ℕ) : ℝ) ≤
        (Dv : ℝ) + 3 := by exact_mod_cast hs
    linarith only [hsR, hDv]
  have hmain := hd m γ hcal hγ hγ1 K hK8 hK (rscLeadFrame H) (rscLeadTraversal H hp)
    (rscLeadWeights H hp) (rscLeadCoefficient H d m)
    (fun p => (12 : ℝ) ^ p.1.val.toShape.vertexCount) (rscLeadRoot H) (A * 16 ^ Dv)
    (by positivity) (fun p => (hm p).1)
    (fun p => (rscLeadFrame_root_boundary H p).1) (fun p => (rscLeadFrame_root_boundary H p).2.1)
    (fun p => (rscLeadFrame_root_boundary H p).2.2)
    (fun p => Or.inl (by rw [rscLeadFrame_root_row_sum H hp p]; norm_num))
    (fun p k π b hv hnd => rscLeadFrame_all_pattern_admissible H hp p k π b hv hnd)
    hdeg (fun p => (hm p).2.2.1) hsize hfactor
    (fun p => rscLeadTraversal_roots_card_le H hp p)
    (fun p => by positivity)
    (by
      have hmass := rscLead_mass_le H Dv A hH hd1' hcal hγ0 (by linarith only [hγ1])
      convert hmass using 2)
  exact hmain

/-- **The remaining field is second order**: `‖R^rsc‖_F ≤ A 16^{Dv} d^{-15/32}`, except with
probability `d^{-5}`, eventually in `d` and uniformly in the signed source and its budget. -/
theorem eventually_rscRest_frob_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d m {v | ¬frobInner (rscRestField H v) (rscRestField H v) ≤
          ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
        ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  let F : ℝ := ((12 ^ 5 * Nat.factorial 8 ^ 5 : ℕ) : ℝ)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ 16 * 4 ^ 4 * 720 ^ 2 := by positivity
  filter_upwards [eventually_sigma_combination_frob_failure_le 8 6 9 1 3 1 0
    (16 * 4 ^ 4 * 720 ^ 2) 1 F hC hF, Filter.eventually_ge_atTop 1] with d hd hd1
  intro m γ hcal hγ hγ1 H Dv A hH hDv
  have hd1' : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hA0 : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ | ¬frobInner (rscRestField H v) (rscRestField H v) ≤
        ((A * 16 ^ Dv) * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hbad
      apply hbad
      rw [hHz, rscRestField_zero_source]
      simp [hAz, frobInner]
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm : ∀ p : RscRestIndex H, _ := fun p => rscRestShape_metadata H hp p
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hcal' : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := by
    have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hd2] at hcal
    exact hcal
  have hmain := hd m γ hcal hγ hγ1 (ι := {τ // τ ∈ H.support})
    (α := fun τ => {j // j ∈ rscRestTerms τ.val.toShape}) (X := rscRestField H)
    (Xi := fun τ v => ∑ j : {j // j ∈ rscRestTerms τ.val.toShape},
      termCoeff τ.val.toShape d m j.val.1 j.val.2 •
        (termShape τ.val.toShape j.val.1 j.val.2).matrix v)
    (rscRestShape H) (rscRestTraversal H hp) (rscRestWeights H hp)
    (fun p => termCoeff p.1.val.toShape d m p.2.val.1 p.2.val.2)
    (fun τ => H τ.val)
    (fun τ => (d : ℝ) ^ (-1 / 2 : ℝ) * Real.sqrt (hermiteFactorialWeight τ.val.toShape))
    (fun τ => (τ.val.toShape.vertexCount : ℝ)) (fun τ => (12 : ℝ) ^ τ.val.toShape.vertexCount)
    (A * 16 ^ Dv) (by positivity)
    (fun v => by
      unfold rscRestField
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rfl)
    (fun τ v => rfl) (fun v => rscRestField_isSymm H v)
    (fun p hc => rscRestShape_admissible H hp p hc)
    (fun p => (hm p).1) (fun p => (hm p).2.1)
    (fun p => by
      have hs : (rscRestShape H p).vertexCount ≤ Dv + 3 :=
        (hm p).2.2.trans (Nat.add_le_add_right (hH.2.1 p.1.val p.1.property) 3)
      have hsR : (((rscRestShape H p).squares + (rscRestShape H p).circles : ℕ) : ℝ) ≤
          (Dv : ℝ) + 3 := by exact_mod_cast hs
      linarith only [hsR, hDv])
    (fun p => by
      have := rscRestWeights_factor_le H hp p
      exact this)
    (fun p => rscRestTraversal_roots_card_le H hp p)
    (fun τ => Nat.cast_nonneg _)
    (fun τ => by
      have := hH.2.1 τ.val τ.property
      have h2 : (τ.val.toShape.vertexCount : ℝ) ≤ Dv := by exact_mod_cast this
      linarith only [h2, hDv])
    (fun τ hCd => by
      have h := rscRest_source_mass_le (hp τ.val τ.property) hd1' hcal hγ0 (by linarith only [hγ1])
      rw [← Finset.sum_coe_sort (rscRestTerms τ.val.toShape)] at h
      have hdd : (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) = (d : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
      calc _ ≤ _ := h
        _ = _ := by rw [← hdd]; ring)
    (fun τ => by positivity) (fun τ => by positivity)
    (by
      calc _ ≤ ∑ τ : {τ // τ ∈ H.support}, |H τ.val| * ((d : ℝ) ^ (-1 / 2 : ℝ) * 16 ^ Dv) := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            have h := twelve_pow_mul_sqrt_hermite_le (hp τ.val τ.property) (hH.2.1 τ.val τ.property)
            have hd0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := by positivity
            calc _ = |H τ.val| * ((d : ℝ) ^ (-1 / 2 : ℝ) * ((12 : ℝ) ^ τ.val.toShape.vertexCount *
                  Real.sqrt (hermiteFactorialWeight τ.val.toShape))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hd0) (abs_nonneg _)
        _ = (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * ((d : ℝ) ^ (-1 / 2 : ℝ) * 16 ^ Dv) := by
            rw [Finset.sum_mul]
        _ ≤ A * ((d : ℝ) ^ (-1 / 2 : ℝ) * 16 ^ Dv) :=
            mul_le_mul_of_nonneg_right hL (by positivity)
        _ = _ := by ring)
  exact hmain

end EllipsoidFitting.Graph.InitialSourceDerivative
