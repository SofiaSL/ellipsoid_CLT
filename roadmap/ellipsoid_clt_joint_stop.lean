import roadmap.ellipsoid_clt_joint_second

/-!
# A stopped drift bound with exceptional paths

Resampling the next row makes its conditional mean a measurable function
of the preceding rows. Stop also when that mean would exceed its budget.
This permits one exception for an entire path, without paying its
probability once per prefix.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (alive stop measurable_stop)
open private RowVariation.redraw from roadmap.ellipsoid_clt_row_gaussian
variable {V : ℕ → Offset.Cloud d m → ℝ}

structure Process (V : ℕ → Offset.Cloud d m → ℝ) : Prop where
  meas : ∀ l, Measurable (V l)
  int : ∀ l, Integrable (V l) (pilotLawMeasure d m)
  nonneg : ∀ l v, 0 ≤ V l v
  past : ∀ l v (i : Fin m), l ≤ i.val → ∀ g, V l (Function.update v i g) = V l v

namespace Process

def drift (V : ℕ → Offset.Cloud d m → ℝ) (i : Fin m) (v : Offset.Cloud d m) :=
  ∫ g, V (i.val+1) (Function.update v i g) - V i.val v ∂standardPointLaw d

def test (V : ℕ → Offset.Cloud d m → ℝ) (b : ℕ → ℝ) (R : ℝ) (l : ℕ) (v : Offset.Cloud d m) :=
  if hl : l < m then max (V l v) (R + (drift V ⟨l,hl⟩ v - b l)) else V l v

variable (h : Process V) (b : ℕ → ℝ) (R : ℝ)
include h

lemma meas_test (l : ℕ) : Measurable (test V b R l) := by
  change Measurable (fun v => test V b R l v)
  by_cases hl : l < m
  · have hm : Measurable (fun p : Offset.Cloud d m × (Fin d → ℝ) =>
        V (l+1) (Function.update p.1 ⟨l,hl⟩ p.2) - V l p.1) :=
      ((h.meas _).comp (by fun_prop)).sub ((h.meas _).comp measurable_fst)
    simp only [test,dite_eq_left hl]
    exact (h.meas _).max (measurable_const.add
      ((hm.stronglyMeasurable.integral_prod_right' (ν:=standardPointLaw d)).measurable.sub measurable_const))
  simp only [test,dite_eq_right hl]
  exact h.meas _

lemma past_test (l : ℕ) (v : Offset.Cloud d m) (i : Fin m) (hl : l ≤ i.val) (g : Fin d → ℝ) :
    test V b R l (Function.update v i g) = test V b R l v := by
  have hlm := hl.trans_lt i.isLt
  simp only [test,dite_eq_left hlm,h.past l v i hl]
  have he (x : Fin d → ℝ) :
      V (l+1) (Function.update (Function.update v i g) ⟨l,hlm⟩ x) =
      V (l+1) (Function.update v ⟨l,hlm⟩ x) := by
    rcases hl.eq_or_lt with rfl|hlt
    · rw [Function.update_idem]
    rw [Function.update_comm (by exact Fin.ne_of_val_ne (Ne.symm hlt.ne)),h.past _ _ i hlt]
  simp only [drift,he,h.past _ v i hl]

omit h in
lemma paid (v : Offset.Cloud d m) (i : Fin m) (hr : |test V b R i.val v| ≤ R) :
    V i.val v ≤ R ∧ drift V i v ≤ b i.val := by
  have hu := le_trans (le_abs_self _) hr
  rw [test,dite_eq_left i.isLt] at hu
  exact ⟨(max_le_iff.mp hu).1,by linarith [(max_le_iff.mp hu).2]⟩

lemma cost (j : ℕ) (i : Fin m) (hb : 0 ≤ b i.val) :
    (∫ v in {v | i.val < stop (test V b R) j R v},
        V (i.val+1) v - V i.val v ∂pilotLawMeasure d m) ≤ b i.val := by
  let A : Set (Offset.Cloud d m) := {v | i.val < stop (test V b R) j R v}
  let T := fun p : Offset.Cloud d m × (Fin d → ℝ) => Function.update p.1 i p.2
  let Y := A.indicator (fun v => V (i.val+1) v - V i.val v)
  have ha : MeasurableSet A := measurableSet_lt measurable_const
    (measurable_stop _ _ _ (h.meas_test b R))
  have hi : Integrable Y (pilotLawMeasure d m) :=
    ((h.int _).sub' (h.int _)).indicator ha
  have ht := RowVariation.redraw d i
  have hj := ht.integrable_comp_of_integrable hi
  rw [← integral_indicator ha]
  change (∫ v, Y v ∂pilotLawMeasure d m) ≤ _
  have he : (∫ p, (Y ∘ T) p ∂(pilotLawMeasure d m).prod (standardPointLaw d)) =
      ∫ v, Y v ∂pilotLawMeasure d m := by
    simp only [Function.comp_apply]
    rw [← integral_map ht.measurable.aemeasurable
      (by rw [ht.map_eq]; exact hi.aestronglyMeasurable), ht.map_eq]
  rw [← he, integral_prod _ hj]
  apply le_trans (integral_mono hj.integral_prod_left (integrable_const (b i.val)) ?_) (by simp)
  intro v
  have hh (g : Fin d → ℝ) : Function.update v i g ∈ A ↔ v ∈ A := by
    simp only [A,mem_ofPred_eq,alive]
    exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by
      rw [h.past_test b R l v i hl]
  simp only [Function.comp_apply,Y]
  by_cases hv : v ∈ A
  · have he (g : Fin d → ℝ) : Y (Function.update v i g) =
        V (i.val+1) (Function.update v i g) - V i.val v := by
      unfold Y
      rw [indicator_of_mem ((hh g).mpr hv),h.past i.val v i le_rfl]
    change (∫ g, Y (Function.update v i g) ∂standardPointLaw d) ≤ _
    simp_rw [he]
    exact (paid b R v i (((alive _ _ _ _ _).mp hv).2 _ le_rfl)).2
  · simp_rw [show ∀ g, A.indicator (fun v => V (i.val+1) v - V i.val v)
        (Function.update v i g) = 0 from fun g => indicator_of_notMem (mt (hh g).mp hv) _]
    simpa using hb


theorem exit (hj : j ≤ m) (hr : 0 < R) (hb : ∀ l < j, 0 ≤ b l)
    (E : Set (Offset.Cloud d m))
    (hs : ∀ v ∉ E, ∀ i : Fin m, i.val < j → (∀ k ≤ i.val, V k v ≤ R) →
      drift V i v ≤ b i.val) :
    let μ := pilotLawMeasure d m
    μ.real {v | ∃ l ≤ j, R < V l v} ≤ μ.real E +
      ((∫ v, V 0 v ∂μ) + ∑ l ∈ Finset.range j, b l)/R := by
  intro μ
  let τ := stop (test V b R) j R
  let Y (l : ℕ) := {v | l < τ v}.indicator (fun v => V (l+1) v - V l v)
  have ht : Measurable τ := measurable_stop _ _ _ (h.meas_test b R)
  have hy (l : ℕ) : Integrable (Y l) μ :=
    ((h.int _).sub' (h.int _)).indicator (measurableSet_lt measurable_const ht)
  let F := fun v => V 0 v + ∑ l ∈ Finset.range j, Y l v
  have he (v) : F v = V (min j (τ v)) v := by
    have hy' (l) : Y l v = V (min (l+1) (τ v)) v - V (min l (τ v)) v := by
      by_cases hl : l < τ v
      · simp [Y,hl,min_eq_left hl.le]
      · simp [Y,hl,min_eq_right (le_of_not_gt hl),min_eq_right (show τ v ≤ l+1 by omega)]
    unfold F
    simp_rw [hy',Finset.sum_range_sub (fun k => V (min k (τ v)) v) j,Nat.zero_min]
    ring
  have hsum := integrable_finsetSum (Finset.range j) fun l _ => hy l
  have hi : Integrable F μ := (h.int 0).fun_add hsum
  have hm := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun v => (h.nonneg _ v).trans_eq (he v).symm) hi R
  have hsub : {v | ∃ l ≤ j, R < V l v} ⊆ E ∪ {v | R ≤ F v} := by
    rintro v ⟨l,hl,hv⟩
    by_cases hE : v ∈ E
    · exact Or.inl hE
    right
    change R ≤ F v
    rw [he]
    have hl' : τ v ≤ l := by
      by_contra! hf
      obtain ⟨hlj,hh⟩ := (alive _ _ _ _ _).mp hf
      exact hv.not_ge (paid b R v ⟨l,hlj.trans_le hj⟩ (hh l le_rfl)).1
    rw [min_eq_right (hl'.trans hl)]
    rcases hl'.eq_or_lt with heq|hlt
    · rw [heq]; exact hv.le
    by_contra! hsmall
    let i : Fin m := ⟨τ v,(hlt.trans_le hl).trans_le hj⟩
    have hprev (k : ℕ) (hk : k ≤ i.val) : V k v ≤ R := by
      rcases hk.eq_or_lt with rfl|hk'
      · exact hsmall.le
      exact (paid b R v ⟨k,hk'.trans i.isLt⟩ (((alive _ _ _ _ _).mp hk').2 _ le_rfl)).1
    have hcost := hs v hE i (hlt.trans_le hl) hprev
    have hfail : j ≤ τ v ∨ R < |test V b R (τ v) v| := by
      classical
      exact Nat.find_spec (show ∃ k, j ≤ k ∨ R < |test V b R k v| from ⟨j,Or.inl le_rfl⟩)
    have hx := hfail.resolve_left (not_le.mpr (hlt.trans_le hl))
    rw [test,dite_eq_left i.isLt,abs_of_nonneg ((h.nonneg _ _).trans (le_max_left _ _))] at hx
    exact hx.not_ge (max_le hsmall.le (add_le_of_nonpos_right (sub_nonpos.mpr hcost)))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((le_div_iff₀' hr).mpr (hm.trans ?_))))
  unfold F
  rw [integral_add (h.int 0) hsum,integral_finsetSum _ (fun l _ => hy l)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun l hl => ?_)
  unfold Y
  rw [integral_indicator (measurableSet_lt measurable_const ht)]
  exact h.cost b R j ⟨l,(Finset.mem_range.mp hl).trans_le hj⟩ (hb _ (Finset.mem_range.mp hl))

end Process
end EllipsoidFitting.CriticalCLT.Level.Joint
