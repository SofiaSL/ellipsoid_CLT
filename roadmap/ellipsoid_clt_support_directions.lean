import roadmap.ellipsoid_clt_support_expected
import roadmap.ellipsoid_clt_offset_diameter

/-!
# Pilot directions relative to the reference

Including zero avoids a special definition for sections with no unit vectors.
An arbitrary direction set is allowed in the support comparison, so there is
no need to take a closed convex hull.
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
open private isClosed_prefixSection from roadmap.ellipsoid_clt_pilot
variable {m d : ℕ}

def directions (v : Fin m → Fin d → ℝ) : Set (MatE d) :=
  {u | u = 0 ∨ ∃ X, InSectionCone v (pilotCount d m) X ∧ ‖ofMat X‖ = 1 ∧
    u = ofMat X - ofMat (reference v)}

theorem zero_directions (v : Fin m → Fin d → ℝ) : 0 ∈ directions v := Or.inl rfl

theorem directions_bound {v : Fin m → Fin d → ℝ} {u : MatE d} (hu : u ∈ directions v) :
    ‖u‖ ≤ 1 + ‖ofMat (reference v)‖ := by
  rcases hu with rfl|⟨X,_,hX,rfl⟩
  · rw [norm_zero]; positivity
  · exact (norm_sub_le _ _).trans (by rw [hX])

theorem directions_diameter {v : Fin m → Fin d → ℝ} (hv : 0 < pilotDimension v)
    (h : ∀ X Y, InSectionCone v (pilotCount d m) X → InSectionCone v (pilotCount d m) Y →
      ‖ofMat X‖ = 1 → ‖ofMat Y‖ = 1 → ‖ofMat X-ofMat Y‖ ≤ Offset.diam d) :
    ∀ u ∈ directions v, ‖u‖ ≤ Offset.diam d := by
  intro u hu
  rcases hu with rfl|⟨X,hX,hx,rfl⟩
  · rw [norm_zero]; unfold Offset.diam
    exact inv_nonneg.mpr (pow_nonneg (Real.log_natCast_nonneg _) _)
  · refine h X (reference v) hX (reference_mem v) hx ?_
    rw [← sqrt_sq (norm_nonneg _),norm_sq_ofMat,(reference_cap hv).unit,sqrt_one]

theorem directions_bdd (v : Fin m → Fin d → ℝ) (A : Mat d) :
    BddAbove ((fun u => ⟪ofMat A,u⟫) '' directions v) := by
  refine ⟨‖ofMat A‖ * (1+‖ofMat (reference v)‖),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (directions_bound hu) (norm_nonneg _))

theorem lt_support_iff (v : Fin m → Fin d → ℝ) (A : Mat d) (t : ℝ) :
    t < support (directions v) A ↔ t < 0 ∨
      ∃ X, InSectionCone v (pilotCount d m) X ∧ ‖ofMat X‖ = 1 ∧
        t < frobInner A X - frobInner A (reference v) := by
  have he (X : Mat d) : ⟪ofMat A,ofMat X - ofMat (reference v)⟫ =
      frobInner A X - frobInner A (reference v) := by
    rw [inner_sub_right,inner_ofMat,inner_ofMat,toMat_ofMat]
  constructor
  · intro ht
    obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image (fun u => ⟪ofMat A,u⟫) ⟨0,zero_directions v⟩) ht
    rcases hu with rfl|⟨X,hX,hx,rfl⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨X,hX,hx,by simpa only [he] using h⟩
  · rintro (h|⟨X,hX,hx,h⟩)
    · exact lt_of_lt_of_le (by simpa using h : t < ⟪ofMat A,(0:MatE d)⟫)
        (le_csSup (directions_bdd v A) ⟨0,zero_directions v,rfl⟩)
    · rw [← he] at h
      exact lt_of_lt_of_le h (le_csSup (directions_bdd v A)
        ⟨_,Or.inr ⟨X,hX,hx,rfl⟩,rfl⟩)

private theorem measurable_test (d m : ℕ) (t : ℝ) :
    MeasurableSet {p : (Fin m → Fin d → ℝ) × Mat d × Mat d |
      ∃ X, InSectionCone p.1 (pilotCount d m) X ∧ ‖ofMat X‖ = 1 ∧
        t < frobInner p.2.1 X - frobInner p.2.1 p.2.2} := by
  let C := fun q : ℚ =>
    {p : ((Fin m → Fin d → ℝ) × Mat d × Mat d) × Mat d |
      InSectionCone p.1.1 (pilotCount d m) p.2 ∧ ‖ofMat p.2‖ = 1 ∧
        (q:ℝ) ≤ frobInner p.1.2.1 p.2 - frobInner p.1.2.1 p.1.2.2}
  have hc (q : ℚ) : IsClosed (C q) := by
    have hp := (isClosed_prefixSection d m (pilotCount d m)).preimage
      (show Continuous (fun p : ((Fin m → Fin d → ℝ) × Mat d × Mat d) × Mat d =>
        (p.1.1,p.2)) by fun_prop)
    unfold C
    simp only [Set.ofPred_and]
    exact hp.inter ((isClosed_eq (by unfold ofMat;fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by unfold frobInner;fun_prop)))
  have h : MeasurableSet (⋃ q : {q : ℚ // t < (q:ℝ)}, Prod.fst '' C q) := by
    apply MeasurableSet.iUnion
    intro q
    obtain ⟨K,hK,e⟩ :=
      (isSigmaCompact_univ.of_isClosed_subset (hc q) (Set.subset_univ _)).image continuous_fst
    rw [← e]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  refine h.congr ?_
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨q,⟨p,X⟩,⟨hX,hx,hq⟩,rfl⟩
    exact ⟨X,hX,hx,q.property.trans_le hq⟩
  · rintro ⟨X,hX,hx,hq⟩
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn hq
    exact ⟨⟨q,h1⟩,(p,X),⟨hX,hx,h2.le⟩,rfl⟩

theorem measurable_support (d m : ℕ) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × Mat d => support (directions p.1) p.2) := by
  apply measurable_of_Ioi
  intro t
  have hp := (measurable_test d m t).preimage (show Measurable
    (fun p : (Fin m → Fin d → ℝ) × Mat d => (p.1,p.2,reference p.1)) from
      measurable_fst.prodMk (measurable_snd.prodMk ((measurable_reference m d).comp measurable_fst)))
  have h0 : MeasurableSet {p : (Fin m → Fin d → ℝ) × Mat d | t < 0} := by
    exact measurableSet_lt measurable_const measurable_const
  exact (h0.union hp).congr (Set.ext fun p => (lt_support_iff p.1 p.2 t).symm)

theorem measurable_design (w : Fin m → ℝ) (c : ℝ) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      support (directions p.1) (sampleMatrix w c p.2)) := by
  have h : Measurable (sampleMatrix (d:=d) w c) := by
    apply Continuous.measurable; unfold sampleMatrix; fun_prop
  have hp : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) => (p.1,sampleMatrix w c p.2)) :=
    measurable_fst.prodMk (h.comp measurable_snd)
  have hh := (measurable_support d m).comp hp
  simp only [Function.comp_def] at hh
  exact hh

theorem measurable_design_integral (w : Fin m → ℝ) (c : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ =>
      ∫ y, support (directions v) (sampleMatrix w c y) ∂pilotLawMeasure d m) :=
  ((measurable_design w c).stronglyMeasurable.integral_prod_right' (ν := pilotLawMeasure d m)).measurable

theorem response_eq (x : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (X : Mat d) :
    response v x X = frobInner (sampleMatrix (-x) (1-4/(d:ℝ)) v) X := by
  have he (g : Fin d → ℝ) : frobInner (vecMulVec g g) X = g ⬝ᵥ X *ᵥ g := by
    rw [frobInner,transpose_vecMulVec,vecMulVec_mul,trace_vecMulVec,dotProduct_mulVec,dotProduct_comm]
  have hf (Y : Fin m → Mat d) : frobInner (∑ i,Y i) X = ∑ i, frobInner (Y i) X := by
    simp only [frobInner,transpose_sum,Finset.sum_mul,trace_sum]
  rw [response,sampleMatrix,hf,← sum_neg_distrib,Finset.sum_div]
  exact sum_congr rfl fun i _ => by
    rw [Pi.neg_apply,frobInner_smul_left,frobInner_sub_left,frobInner_smul_left,frobInner_one_left,he]
    ring

end EllipsoidFitting.CriticalCLT.Spectral
