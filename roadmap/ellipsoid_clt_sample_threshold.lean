import roadmap.ellipsoid_clt_sample_variation
import roadmap.ellipsoid_clt_empirical

/-!
# Threshold bound for the entire sphere

The extremizers for the two quadratic problems do not have to be
bounded. Approximate the maximizing variables on a dense set, then
exhaust all minimizing variables using the common upper bound.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Signed
open TighterWindow
variable {d m : ℕ} {σ : ℝ} {w : Fin m → ℝ}

private theorem finite_event (hσ : σ^2 = 1) (hw : ∀ i, w i < 1)
    {n l : ℕ} [Nonempty (Fin n)] [Nonempty (Fin l)]
    (b : Fin n → Trial m d) (r : Fin l → Fin m → ℝ) (u : ℝ) :
    stdGaussianOn (Primary m d) {x | 0 ≤ σ * scalar x ∧ ∃ i, u < lower w (data x) (b i)} ≤
    stdGaussianOn (Auxiliary m d) {y | ∀ j, u ≤ upper w y (r j)} := by
  let z (p : Fin n × Fin l) := weight w (b p.1).2 (r p.2)
  let c (p : Fin n × Fin l) := (u + price w (b p.1).2 (r p.2))/2
  refine le_trans (measure_mono ?_) ((finite_gordon (fun i => (b i).1.val) z hσ
    (fun i => (b i).1.property) c).trans (measure_mono ?_))
  · rintro x ⟨hs,i,hi⟩
    refine ⟨i,fun j => ?_⟩
    change (u + price w (b i).2 (r j))/2 <
      primary σ x (b i).1.val (weight w (b i).2 (r j))
    linarith only [hi,lower_le w x hs (b i) (r j)]
  · rintro y ⟨i,hi⟩ j
    have hh := hi j
    change (u + price w (b i).2 (r j))/2 <
      auxiliary y (b i).1.val (weight w (b i).2 (r j)) at hh
    linarith only [hh,auxiliary_le hw y (b i) (r j)]

private theorem finite_rows (hσ : σ^2 = 1) (hw : ∀ i, w i < 1)
    {n : ℕ} [Nonempty (Fin n)] (b : Fin n → Trial m d) (u : ℝ) :
    stdGaussianOn (Primary m d) {x | 0 ≤ σ * scalar x ∧ ∃ i, u < lower w (data x) (b i)} ≤
    stdGaussianOn (Auxiliary m d) {y | u ≤ optimum w y} := by
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq (Fin m → ℝ)
  let E (l : ℕ) := {y : Auxiliary m d → ℝ | ∀ j : Fin (l+1), u ≤ upper w y (r j.val)}
  have hm : Antitone E := by
    intro l k h y hy j
    exact hy ⟨j.val,by omega⟩
  have he (l) : MeasurableSet (E l) := by
    unfold E
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (upper_meas w _)
  have hs : ⋂ l, E l ⊆ {y | u ≤ optimum w y} := by
    intro y hy
    change u ≤ optimum w y
    refine le_of_not_gt fun hh => ?_
    have ho : IsOpen {v | upper w y v < u} := isOpen_lt (upper_cont w y) continuous_const
    obtain ⟨j,hj⟩ := hr.exists_mem_open ho ⟨_,(upper_attain hw y).trans_lt hh⟩
    exact (not_lt_of_ge (Set.mem_iInter.mp hy j ⟨j,by omega⟩)) hj
  refine le_trans ?_ (measure_mono hs)
  rw [hm.measure_iInter (fun l => (he l).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact le_iInf fun l => finite_event hσ hw b (fun j : Fin (l+1) => r j.val) u

def exceed (d : ℕ) (w : Fin m → ℝ) (u : ℝ) :=
  {v : Fin m → Fin d → ℝ | ∃ b, (∑ j, b j^2) = 1 ∧ u < objective w v b}

private theorem lifted (hd : 0 < d) (hσ : σ^2 = 1) (hw : ∀ i, w i < 1) (u : ℝ) :
    stdGaussianOn (Primary m d) {x | 0 ≤ σ * scalar x ∧ data x ∈ exceed d w u} ≤
    stdGaussianOn (Auxiliary m d) {y | u ≤ optimum w y} := by
  have hu : Nonempty (Trial m d) :=
    ⟨⟨Pi.single ⟨0,hd⟩ 1,by simp [Pi.single_apply]⟩,0⟩
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq (Trial m d)
  let E (l : ℕ) := {x : Primary m d → ℝ | 0 ≤ σ * scalar x ∧
    ∃ i : Fin (l+1), u < lower w (data x) (b i.val)}
  have hm : Monotone E := by
    rintro l k h x ⟨hs,i,hi⟩
    exact ⟨hs,⟨i.val,by omega⟩,hi⟩
  refine le_trans (measure_mono ?_) (hm.measure_iUnion.le.trans (iSup_le
    (fun l => finite_rows hσ hw (fun i : Fin (l+1) => b i.val) u)))
  rintro x ⟨hs,v,hv,h⟩
  have ho : IsOpen {q | u < lower w (data x) q} := isOpen_lt continuous_const (lower_cont _ _)
  obtain ⟨i,hi⟩ := hb.exists_mem_open ho ⟨_,h.trans_eq (lower_attain w _ v hv).symm⟩
  exact Set.mem_iUnion.mpr ⟨i,hs,⟨i,by omega⟩,hi⟩

theorem data_law (m d : ℕ) :
    MeasurePreserving data (stdGaussianOn (Primary m d)) (pilotLawMeasure d m) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin d) ℝ)
      (stdGaussianOn (Fin m × Fin d)) (Measure.pi fun _ : Fin m => stdGaussianOn (Fin d)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin d) => gaussianReal 0 1)⟩
  exact h.comp measurePreserving_comp_inl

theorem threshold (hd : 0 < d) (hw : ∀ i, w i < 1) (u : ℝ) :
    (pilotLawMeasure d m).real (exceed d w u) ≤
      2*(stdGaussianOn (Auxiliary m d)).real {y | u ≤ optimum w y} := by
  have hm : MeasurableSet (exceed d w u) := by
    apply IsOpen.measurableSet
    unfold exceed
    simp only [Set.ofPred_exists]
    refine isOpen_iUnion fun b => ?_
    by_cases hb : (∑ j, b j^2) = 1
    · simp only [hb,true_and]
      exact isOpen_lt continuous_const (by unfold objective dotProduct; fun_prop)
    · simp [hb]
  rw [← (data_law m d).measureReal_preimage hm.nullMeasurableSet,two_mul]
  have h (σ : ℝ) (hσ : σ^2 = 1) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (lifted hd hσ hw u)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num))))
  intro x hx
  rcases le_total 0 (scalar x) with hs|hs
  · exact .inl ⟨by simpa using hs,hx⟩
  · exact .inr ⟨by simpa using hs,hx⟩
end EllipsoidFitting.CriticalCLT.Spectral.Signed
