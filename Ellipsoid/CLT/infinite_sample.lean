import Ellipsoid.CLT.threshold

/-! # The stopping index of an infinite Gaussian sample

For fixed rows, the possible vectors of quadratic measurements form a linear
space of dimension at most `symDim d`. Independent row rescalings and Fubini
then show that almost surely no larger collection fits. This identifies the
paper's stopping index with the finite statistic used in the CLT proof.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter

namespace EllipsoidFitting.CriticalCLT

variable {d m : ℕ}

/-! ## A sharp almost sure cutoff -/

private def symMatrix (x : Sym2 (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => x (Sym2.mk i j)

private def measurements (v : Fin m → Fin d → ℝ) :
    (Sym2 (Fin d) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := v i ⬝ᵥ (symMatrix x *ᵥ v i)
  map_add' x y := by
    funext i
    rw [show symMatrix (x + y) = symMatrix x + symMatrix y from rfl, add_mulVec,
      dotProduct_add]
    rfl
  map_smul' c x := by
    funext i
    rw [show symMatrix (c • x) = c • symMatrix x from rfl, smul_mulVec, dotProduct_smul]
    rfl

private theorem measurements_null (hm : symDim d < m) (v : Fin m → Fin d → ℝ) :
    volume (LinearMap.range (measurements v) : Set (Fin m → ℝ)) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have hle := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp h)
  rw [Module.finrank_pi, Module.finrank_pi, Sym2.card, Fintype.card_fin, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm] at hle
  exact hm.not_ge hle

private def rescale (t : Fin m → ℝ) :
    (Fin m → Fin d → ℝ) →ₗ[ℝ] (Fin m → Fin d → ℝ) :=
  LinearMap.pi fun i => (Real.sqrt (t i))⁻¹ • LinearMap.proj i

private theorem fits_rescale {t : Fin m → ℝ} (ht : ∀ i, 0 < t i)
    {v : Fin m → Fin d → ℝ} (h : HasEllipsoidFit (rescale t v)) :
    t ∈ LinearMap.range (measurements v) := by
  obtain ⟨X, hX, hfit⟩ := h
  let x : Sym2 (Fin d) → ℝ := Sym2.lift ⟨fun i j => X i j, fun i j => by
    simpa using hX.isHermitian.apply j i⟩
  refine ⟨x, ?_⟩
  funext i
  change v i ⬝ᵥ (X *ᵥ v i) = t i
  have hi := hfit i
  change (Real.sqrt (t i))⁻¹ • v i ⬝ᵥ (X *ᵥ (Real.sqrt (t i))⁻¹ • v i) = 1 at hi
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (ht i).le,
    inv_mul_eq_one₀ (ht i).ne'] at hi
  exact hi.symm

/-- Above the dimension of the symmetric matrices, fitting is Lebesgue null.
For every fixed cloud, almost every positive vector of squared radii fails.
By Fubini some fixed invertible row scaling gives a null fitting event. -/
theorem volume_hasEllipsoidFit_eq_zero (hm : symDim d < m) :
    volume {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} = 0 := by
  let U := {t : Fin m → ℝ | ∀ i, 0 < t i}
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hs : MeasurableSet {z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      z.2 ∈ U → ¬ HasEllipsoidFit (rescale z.2 z.1)} := by
    apply MeasurableSet.imp (ho.measurableSet.preimage measurable_snd)
    apply (measurableSet_hasEllipsoidFit d m).compl.preimage
    change Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
      fun i => (Real.sqrt (z.2 i))⁻¹ • z.1 i)
    fun_prop
  have h : ∀ᵐ t ∂volume, ∀ᵐ v : Fin m → Fin d → ℝ ∂volume,
      t ∈ U → ¬ HasEllipsoidFit (rescale t v) := by
    apply (Measure.ae_ae_comm hs).mp
    exact Eventually.of_forall fun v =>
      (measure_eq_zero_iff_ae_notMem.mp (measurements_null hm v)).mono fun _ ht hp hf =>
        ht (fits_rescale hp hf)
  have hp : ∃ᵐ t ∂volume, t ∈ U :=
    frequently_ae_iff.mpr (ho.measure_ne_zero volume ⟨fun _ => 1, fun _ => one_pos⟩)
  obtain ⟨t, ht, hv⟩ := (hp.and_eventually h).exists
  let S := {v : Fin m → Fin d → ℝ | HasEllipsoidFit (rescale t v)}
  have hS : volume S = 0 := measure_eq_zero_iff_ae_notMem.mpr (hv.mono fun _ hh => hh ht)
  refine measure_mono_null (t := rescale t '' S) ?_ ?_
  · intro v hfit
    have hev : rescale t (fun i => Real.sqrt (t i) • v i) = v := by
      funext i
      exact inv_smul_smul₀ (Real.sqrt_pos.mpr (ht i)).ne' _
    exact ⟨_, show HasEllipsoidFit _ from hev.symm ▸ hfit, hev⟩
  · rw [Measure.addHaar_image_linearMap, hS, mul_zero]

private theorem pi_ac {E : Type} [MeasurableSpace E] {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm.map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

/-! ## Infinite standard Gaussian rows -/

abbrev InfiniteCloud (d : ℕ) := ℕ → Fin d → ℝ

/-- An infinite independent sample with the standard Gaussian law in each row.
Paper: Theorem 1.1. -/
def infiniteGaussianSample (d : ℕ) : Measure (InfiniteCloud d) :=
  Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin d => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (infiniteGaussianSample d) := by
  unfold infiniteGaussianSample
  infer_instance

def initialRows (m : ℕ) (v : InfiniteCloud d) : Fin m → Fin d → ℝ := fun i => v i

theorem measurePreserving_initialRows (d m : ℕ) :
    MeasurePreserving (initialRows m) (infiniteGaussianSample d)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ =>
    Measure.pi fun _ : Fin d => gaussianReal 0 1) (Fin.val_injective (n := m))

theorem measurableSet_initialRows_fit (d m : ℕ) :
    MeasurableSet {v : InfiniteCloud d | HasEllipsoidFit (initialRows m v)} :=
  (measurableSet_hasEllipsoidFit d m).preimage (measurePreserving_initialRows d m).measurable

/-- Almost surely every fitting initial sample has at most `symDim d` rows. -/
theorem ae_fits_le_symDim (d : ℕ) :
    ∀ᵐ v ∂infiniteGaussianSample d, ∀ m, HasEllipsoidFit (initialRows m v) → m ≤ symDim d := by
  rw [ae_all_iff]
  intro m
  by_cases hm : m ≤ symDim d
  · exact Eventually.of_forall fun _ _ => hm
  have hnull : infiniteGaussianSample d {v | HasEllipsoidFit (initialRows m v)} = 0 := by
    refine ((measurePreserving_initialRows d m).measure_preimage
      (measurableSet_hasEllipsoidFit d m).nullMeasurableSet).trans ?_
    exact pi_ac (pi_ac (gaussianReal_absolutelyContinuous 0 one_ne_zero) d) m
      (volume_hasEllipsoidFit_eq_zero (lt_of_not_ge hm))
  exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun _ hv hf => (hv hf).elim

/-- The largest number of initial rows admitting a fit. The natural supremum
is zero on the null set of samples admitting arbitrarily long fits.
Paper: Theorem 1.1. -/
def infiniteLastFit (v : InfiniteCloud d) : ℕ :=
  sSup {m | HasEllipsoidFit (initialRows m v)}

private theorem initialRows_zero_fit (v : InfiniteCloud d) :
    HasEllipsoidFit (initialRows 0 v) :=
  ⟨0, Matrix.PosSemidef.zero, fun i => Fin.elim0 i⟩

theorem measurable_infiniteLastFit (d : ℕ) : Measurable (@infiniteLastFit d) := by
  classical
  let g (m : ℕ) (v : InfiniteCloud d) := if HasEllipsoidFit (initialRows m v) then m else 0
  have he : @infiniteLastFit d = fun v => ⨆ m, g m v := by
    funext v
    unfold infiniteLastFit iSup
    congr 1
    ext m
    constructor
    · intro h
      exact ⟨m, ite_eq_left h⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : HasEllipsoidFit (initialRows n v)
      · simpa only [g, mem_ofPred_eq, ite_eq_left hn] using hn
      · simpa only [g, mem_ofPred_eq, ite_eq_right hn] using initialRows_zero_fit v
  rw [he]
  exact Measurable.iSup fun m => Measurable.ite (measurableSet_initialRows_fit d m)
    measurable_const measurable_const

/-- All tails are fitting events, simultaneously, almost surely. -/
theorem ae_le_infiniteLastFit_iff (d : ℕ) :
    ∀ᵐ v ∂infiniteGaussianSample d, ∀ m, m ≤ infiniteLastFit v ↔
      HasEllipsoidFit (initialRows m v) := by
  filter_upwards [ae_fits_le_symDim d] with v hv m
  have hb : BddAbove {k | HasEllipsoidFit (initialRows k v)} := ⟨symDim d, fun k => hv k⟩
  have hf : HasEllipsoidFit (initialRows (infiniteLastFit v) v) :=
    Nat.sSup_mem ⟨0, initialRows_zero_fit v⟩ hb
  exact ⟨fun h => hf.comp (Fin.castLE h), fun h => le_csSup hb h⟩

/-- The stopping index agrees almost surely with the finite maximum. -/
theorem infiniteLastFit_ae_eq (d : ℕ) :
    infiniteLastFit =ᵐ[infiniteGaussianSample d] fun v => lastFit (initialRows (symDim d) v) := by
  filter_upwards [ae_fits_le_symDim d, ae_le_infiniteLastFit_iff d] with v hb hv
  apply le_antisymm
  · have hf := (hv _).mp le_rfl
    exact (le_lastFit_iff _).mpr ⟨hb _ hf, hf⟩
  · exact (hv _).mpr ((le_lastFit_iff _).mp le_rfl).choose_spec

/-! ## Transfer to the finite CLT -/

private def normalizedRows (m : ℕ) (v : InfiniteCloud d) : Fin m → Fin d → ℝ :=
  (Real.sqrt d)⁻¹ • initialRows m v

private theorem normalizedRows_fit (m : ℕ) (v : InfiniteCloud d) :
    HasEllipsoidFit (normalizedRows m v) ↔ HasEllipsoidFit (initialRows m v) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (normalizedRows m v) (initialRows m v)]
  · exact hasEllipsoidFit_smul_iff (by positivity : (Real.sqrt d)⁻¹ ≠ 0) _

private theorem measurePreserving_normalizedRows (d m : ℕ) :
    MeasurePreserving (normalizedRows m) (infiniteGaussianSample d) (gaussianSample d m) := by
  let scale := fun w : Fin m → Fin d → ℝ => (Real.sqrt d)⁻¹ • w
  refine MeasurePreserving.comp (f := initialRows m) (g := scale) ?_ (measurePreserving_initialRows d m)
  refine ⟨by unfold scale; fun_prop, ?_⟩
  unfold gaussianSample
  simp_rw [gaussianPoint_eq_map_smul]
  rw [← Measure.pi_map_pi (fun _ => by fun_prop)]
  rfl

/-- The exact upper tail for the infinite sample, at every row count.
Paper: Theorem 1.1. -/
theorem tail_infiniteLastFit (d k : ℕ) :
    (infiniteGaussianSample d).real {v | k ≤ infiniteLastFit v} = actualProb d k := by
  refine Eq.trans ?_ ((measurePreserving_normalizedRows d k).measureReal_preimage
    (measurableSet_hasEllipsoidFit d k).nullMeasurableSet)
  apply measureReal_congr
  filter_upwards [ae_le_infiniteLastFit_iff d] with v hv
  exact (hv k).trans (normalizedRows_fit k v).symm

/-- Replacing the infinite sample by a finite cloud preserves the law of every
real-valued statistic of its stopping index.
Paper: Theorem 1.1. -/
theorem map_infiniteLastFit (d : ℕ) (f : ℕ → ℝ) :
    (infiniteGaussianSample d).map (fun v => f (infiniteLastFit v)) =
      (gaussianSample d (symDim d)).map (fun v => f (lastFit v)) := by
  have hm := measurePreserving_normalizedRows d (symDim d)
  have hf : Measurable (fun v : Cloud d => f (lastFit v)) :=
    (measurable_of_countable f).comp (measurable_lastFit d)
  rw [← hm.map_eq, Measure.map_map hf hm.measurable]
  apply Measure.map_congr
  filter_upwards [infiniteLastFit_ae_eq d] with v hv
  rw [hv, Function.comp_apply]
  apply congrArg f
  apply le_antisymm
  · obtain ⟨hk, hfit⟩ := (le_lastFit_iff (initialRows (symDim d) v)).mp le_rfl
    exact (le_lastFit_iff _).mpr ⟨hk, (normalizedRows_fit _ v).mpr hfit⟩
  · obtain ⟨hk, hfit⟩ := (le_lastFit_iff (normalizedRows (symDim d) v)).mp le_rfl
    exact (le_lastFit_iff _).mpr ⟨hk, (normalizedRows_fit _ v).mp hfit⟩

end EllipsoidFitting.CriticalCLT
