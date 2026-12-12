import roadmap.ellipsoid_clt_majorization
import tighter.gaussian_spectral

/-!
# Orthogonal averaging of convex spectral tests

Haar averaging turns a continuous, convex, homogeneous function of a matrix
into a symmetric convex homogeneous function of its spectrum. This permits
support comparison without having to choose measurable eigenvectors.
-/

noncomputable section
open Matrix MeasureTheory
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
abbrev Rot (d : ℕ) := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
variable {d : ℕ}

private lemma compact_rot (d : ℕ) : CompactSpace (Rot d) := by
  apply isCompact_iff_compactSpace.mp
  let C := Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1:ℝ) 1))
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hC.of_isClosed_subset (isClosed_unitary (R := Mat d))
  intro U hU i _ j _
  have he := congrArg (fun B => B i i) ((mem_orthogonalGroup_iff _ _).mp hU)
  simp only [one_apply_eq] at he
  have hb : U i j * U i j ≤ 1 := by
    rw [← he]
    exact Finset.single_le_sum (f := fun k => U i k * U i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact ⟨by nlinarith,by nlinarith⟩

attribute [local instance] compact_rot

def rotations (d : ℕ) : Measure (Rot d) :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure (rotations d) where
  measure_univ := Measure.haarMeasure_self

instance : (rotations d).IsMulLeftInvariant := by unfold rotations; infer_instance

def conjugate (U : Rot d) (A : Mat d) := (U.val)ᵀ * A * U.val

theorem continuous_conjugate : Continuous (fun p : Rot d × Mat d => conjugate p.1 p.2) := by
  unfold conjugate
  fun_prop

theorem conjugate_mul (U V : Rot d) (A : Mat d) :
    conjugate V (conjugate U A) = conjugate (U*V) A := by
  change V.valᵀ * (U.valᵀ * A * U.val) * V.val = (U.val * V.val)ᵀ * A * (U.val * V.val)
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

def orbit (F : Mat d → ℝ) (A : Mat d) :=
  ∫ U, F (conjugate U A) ∂rotations d

theorem orbit_conjugate (F : Mat d → ℝ) (U : Rot d) (A : Mat d) :
    orbit F (conjugate U A) = orbit F A := by
  unfold orbit
  simp_rw [conjugate_mul]
  exact integral_mul_left_eq_self (fun V => F (conjugate V A)) U

private def permutation (σ : Equiv.Perm (Fin d)) : Rot d :=
  ⟨(σ⁻¹).permMatrix ℝ, by
    rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul, inv_inv,
      mul_inv_cancel, permMatrix_one]⟩

private theorem perm_diagonal (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    conjugate (permutation σ) (diagonal x) = diagonal (x ∘ σ) := by
  change ((σ⁻¹).permMatrix ℝ)ᵀ * diagonal x * (σ⁻¹).permMatrix ℝ = _
  rw [transpose_permMatrix,inv_inv,Equiv.Perm.permMatrix,Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply,show Equiv.symm σ⁻¹ = σ by rfl]

theorem orbit_diagonal (F : Mat d → ℝ) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    orbit F (diagonal (x ∘ σ)) = orbit F (diagonal x) := by
  rw [← perm_diagonal,orbit_conjugate]

theorem orbit_spectrum (F : Mat d → ℝ) {A : Mat d} (ha : A.IsHermitian) :
    orbit F A = orbit F (diagonal ha.eigenvalues) := by
  let U : Rot d := ⟨(eigU ha)ᵀ,by
    rw [mem_orthogonalGroup_iff,transpose_transpose,eigU_transpose_mul]⟩
  have he : conjugate U (diagonal ha.eigenvalues) = A := by
    simp only [conjugate,U,transpose_transpose]
    exact (eq_specMat_eigenvalues ha).symm
  exact (congrArg (orbit F) he.symm).trans (orbit_conjugate F U _)

theorem conjugate_integrable {F : Mat d → ℝ} (hf : Continuous F) (A : Mat d) :
    Integrable (fun U => F (conjugate U A)) (rotations d) :=
  (hf.comp (continuous_conjugate.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem conjugate_smul (U : Rot d) (a : ℝ) (A : Mat d) :
    conjugate U (a • A) = a • conjugate U A := by
  rw [conjugate, conjugate, Matrix.mul_smul,Matrix.smul_mul]

theorem conjugate_add (U : Rot d) (A B : Mat d) :
    conjugate U (A+B) = conjugate U A + conjugate U B := by
  rw [conjugate, conjugate, conjugate,Matrix.mul_add,Matrix.add_mul]

theorem convex_orbit {F : Mat d → ℝ} (hf : Continuous F) (hc : ConvexOn ℝ Set.univ F) :
    ConvexOn ℝ Set.univ (fun x => orbit F (diagonal x)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have he : diagonal (a • x + b • y) = a • diagonal x + b • diagonal y := by
    rw [← diagonal_smul,← diagonal_smul,diagonal_add]
    rfl
  dsimp only
  rw [he]
  unfold orbit
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((conjugate_integrable hf _).const_mul _) ((conjugate_integrable hf _).const_mul _)]
  refine integral_mono (conjugate_integrable hf _)
    (((conjugate_integrable hf _).const_mul _).add ((conjugate_integrable hf _).const_mul _)) ?_
  intro U
  dsimp only
  rw [conjugate_add, conjugate_smul, conjugate_smul]
  exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem homogeneous_orbit {F : Mat d → ℝ}
    (hf : ∀ (s : ℝ), 0 ≤ s → ∀ A, F (s • A) = s * F A) (x : Fin d → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    orbit F (diagonal (s • x)) = s * orbit F (diagonal x) := by
  unfold orbit
  simp_rw [diagonal_smul,conjugate_smul,hf s hs,integral_const_mul]

/-- The matrix API indexes eigenvalues by an arbitrary equivalence. Sort
before formulating edge estimates. -/
def descending {A : Mat d} (hA : A.IsHermitian) : Fin d → ℝ :=
  hA.eigenvalues ∘ Tuple.sortDesc hA.eigenvalues

theorem sum_descending {A : Mat d} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∑ i, f (descending hA i)) = ∑ i, f (hA.eigenvalues i) :=
  Equiv.sum_comp (Tuple.sortDesc hA.eigenvalues) (f ∘ hA.eigenvalues)

theorem orbit_descending {A : Mat d} (hA : A.IsHermitian) (F : Mat d → ℝ) :
    orbit F A = orbit F (diagonal (descending hA)) :=
  (orbit_spectrum F hA).trans (orbit_diagonal F _ _).symm

/-- Deterministic comparison of the two rotated tests. Neither set of
eigenvectors enters the hypotheses or the conclusion.
Paper: Completing a narrow pilot cone, Section 3, equation (7). -/
theorem orbit_comparison {F : Mat d → ℝ} (hf : Continuous F)
    (hc : ConvexOn ℝ Set.univ F) (ha : ∀ (s : ℝ), 0 ≤ s → ∀ A, F (s • A) = s * F A)
    {X Y : Mat d} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hx : X.trace = 0) (hy : Y.trace = 0) {c B δ : ℝ}
    (hb : 0 < B) (hu : ∀ i, |hX.eigenvalues i| ≤ B) (hv : 2*B*c*d ≤ frobInner X X)
    (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c)
    (ht : ∀ i : Fin d, i.val < d/2 → descending hX i - descending hY i ≤ δ)
    (hl : ∀ i : Fin d, d/2 ≤ i.val → descending hY i - descending hX i ≤ δ) :
    (1 - δ/c) * orbit F X ≤ orbit F Y := by
  rw [orbit_descending hX F, orbit_descending hY F]
  have hv' := frobInner_specMat hX hX.eigenvalues hX.eigenvalues
  rw [← eq_specMat_eigenvalues hX] at hv'
  rw [hv'] at hv
  simp only [← sq] at hv
  have htx : ∑ i, hX.eigenvalues i = 0 := by simpa [hX.trace_eq_sum_eigenvalues] using hx
  have hty : ∑ i, hY.eigenvalues i = 0 := by simpa [hY.trace_eq_sum_eigenvalues] using hy
  have hsx : ∑ i, descending hX i = 0 := (sum_descending hX id).trans htx
  have hsy : ∑ i, descending hY i = 0 := (sum_descending hY id).trans hty
  have hu' (i) : |descending hX i| ≤ B := hu _
  have hv'' : 2*B*c*d ≤ ∑ i, descending hX i ^ 2 :=
    hv.trans_eq (sum_descending hX (fun t => t^2)).symm
  exact scaled_spectrum (Tuple.antitone_sortDesc _) hsx hsy hb hu' hv'' hpos hδ he ht hl
    (convex_orbit hf hc) (fun σ => orbit_diagonal F σ _) (homogeneous_orbit ha _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Mat d}

/-- Orthogonal invariance implemented by an explicit change of variables. -/
def Invariant (μ : Measure Ω) (X : Ω → Mat d) : Prop :=
  ∀ U : Rot d, ∃ T, MeasurePreserving T μ μ ∧ ∀ z, X (T z) = conjugate U (X z)

theorem Invariant.map (h : Invariant μ X) {f : Mat d → Mat d}
    (hf : ∀ (U : Rot d) A, f (conjugate U A) = conjugate U (f A)) :
    Invariant μ (f ∘ X) := by
  intro U
  obtain ⟨T,ht,he⟩ := h U
  exact ⟨T,ht,fun z => by simp [he,hf]⟩

theorem Invariant.orbit_mean [IsProbabilityMeasure μ] (h : Invariant μ X)
    (hx : Measurable X) {F : Mat d → ℝ} (hf : Continuous F)
    (hi : Integrable (fun z => F (X z)) μ) :
    Integrable (fun z => orbit F (X z)) μ ∧
      (∫ z, orbit F (X z) ∂μ) = ∫ z, F (X z) ∂μ := by
  let f := fun p : Rot d × Ω => F (conjugate p.1 (X p.2))
  have hm : Measurable f := by
    apply hf.measurable.comp (f := fun p : Rot d × Ω => conjugate p.1 (X p.2))
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hu : Measurable (fun U : Rot d => U.val) := measurable_subtype_coe
    have hmi (i j : Fin d) : Measurable (fun x : Mat d => x i j) :=
      (show Continuous (fun x : Mat d => x i j) by fun_prop).measurable
    have hx' (i j : Fin d) : Measurable (fun z => X z i j) :=
      (hmi i j).comp hx
    have hu' (i j : Fin d) : Measurable (fun U : Rot d => U.val i j) :=
      (hmi i j).comp hu
    simp only [conjugate, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ((hu' k j).comp measurable_fst)
    change Measurable (fun p : Rot d × Ω => ∑ l : Fin d, p.1.val l i * X p.2 l k)
    refine Finset.measurable_sum _ fun l _ => ?_
    exact Measurable.mul ((hu' l i).comp measurable_fst) ((hx' l k).comp measurable_snd)
  have hs (U : Rot d) : Integrable (fun z => f (U,z)) μ ∧
      (∫ z, f (U,z) ∂μ) = ∫ z, F (X z) ∂μ ∧
      (∫ z, ‖f (U,z)‖ ∂μ) = ∫ z, ‖F (X z)‖ ∂μ := by
    obtain ⟨T,ht,he⟩ := h U
    have h' {g : Ω → ℝ} (hg : Integrable g μ) :
        (∫ z, g (T z) ∂μ) = ∫ z, g z ∂μ := by
      exact (integral_map ht.measurable.aemeasurable
        (ht.map_eq.symm ▸ hg.aestronglyMeasurable : AEStronglyMeasurable g (μ.map T))).symm.trans
          (by rw [ht.map_eq])
    simp only [f, ← he]
    exact ⟨ht.integrable_comp_of_integrable hi,h' hi,h' hi.norm⟩
  have hi' : Integrable f ((rotations d).prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun U => (hs U).1,?_⟩
    simp_rw [fun U => (hs U).2.2]
    exact integrable_const _
  refine ⟨hi'.integral_prod_right,?_⟩
  change (∫ z, ∫ U, f (U,z) ∂rotations d ∂μ) = _
  rw [← integral_prod_symm _ hi', integral_prod _ hi']
  simp_rw [fun U => (hs U).2.1]
  simp

end EllipsoidFitting.CriticalCLT.Spectral
