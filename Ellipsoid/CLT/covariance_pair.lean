import Ellipsoid.CLT.covariance_transport
import Ellipsoid.CLT.covariance_agreement
import Ellipsoid.CLT.covariance_nested

/-! # Agreement for two histories of cone cuts

Apply the common-probe estimate to the variance of the energy difference.
The compensator is precisely the conditional variance of the difference
of dimension losses. After the common interval, use a direct variance
bound with a zero loss for each finished history.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Covariance
open PilotWidth CenteredLoss CovarianceCut TighterWindow

/-! ## The initial cone and the fresh loss -/

section History

variable {d n : ℕ} (X : History d n)

/-- Before any rows are exposed the cone is deterministic. -/
def History.initial := X.cone 0 0

lemma History.cone_zero (v : Sample d n) : X.cone 0 v = X.initial := by
  have he (s : Finset (Fin n)) :
      X.cone 0 (fun i => if i ∈ s then v i else 0) = X.initial := by
    induction s using Finset.induction_on with
    | empty => simp [initial]; rfl
    | @insert i s hi ih =>
      have hu : (fun k => if k ∈ insert i s then v k else 0) =
          Function.update (fun k => if k ∈ s then v k else 0) i (v i) := by
        ext k
        by_cases hk : k = i
        · simp [hk]
        simp [hk]
      rw [hu, X.past _ _ i (Nat.zero_le _), ih]
  simpa using he univ

def History.dimension (k : ℕ) (v : Sample d n) := (X.cone k v).dimension

/-- The centered loss sum divided by d, with the sign predictable minus actual.
Paper: Companion Proposition 8.3. -/
def History.centered (k : ℕ) := total (stoppedX X.dimension (fun _ => Set.univ)) k

/-- A finished history contributes zero loss on every remaining row. -/
def History.loss (i : Fin n) (v : Sample d n) (g : Fin d → ℝ) :=
  X.dimension i.val v - X.dimension (i.val+1) (Function.update v i g)

lemma History.loss_zero {i : Fin n} (he : X.cone (i.val+1) = X.cone i.val)
    (v : Sample d n) (g : Fin d → ℝ) : X.loss i v g = 0 := by
  rw [History.loss, History.dimension, History.dimension, he, X.past _ _ i le_rfl, sub_self]

variable {X} {Y : History d n} {A : ℕ → Set (Sample d n)} {j : ℕ}

lemma Follows.loss_eq (h : Follows X A j) {i : Fin n} (hi : i.val < j)
    {v : Sample d n} (hv : v ∈ A i.val) (g : Fin d → ℝ) :
    X.loss i v g = dimensionLoss (X.level i.val v) (X.cone i.val v) g := by
  rw [History.loss, History.dimension, History.dimension, h.cut i hi v hv, dimensionLoss]

/-- Dimension changes have the opposite sign to losses. Their differences
therefore have the same variance. -/
lemma fresh_loss_difference (hx : Adapted X.dimension A) (hy : Adapted Y.dimension A)
    (i : Fin n) {v : Sample d n} (hv : v ∈ A i.val) :
    fresh (fun w => innovation (X.dimension - Y.dimension) A i.val w ^ 2) i.val v =
      Var[fun g => X.loss i v g - Y.loss i v g; standardPointLaw d] := by
  rw [fresh_innovation_variance (adapted_sub hx hy) i hv, ← variance_fun_neg
    (X := fun g => X.loss i v g - Y.loss i v g)]
  congr 1
  funext g
  simp only [Pi.sub_apply, History.loss]
  ring

end History

/-! ## Transport on the shared interval -/

section Common

variable {d n j m : ℕ} {X Y : History d n} {A : ℕ → Set (Sample d n)} {e : ℕ → ℝ}

/-- The variance of the energy difference, using the same probe. -/
def probeGap (X Y : History d n) (k : ℕ) (v : Sample d n) :=
  gap (X.cone k v) (Y.cone k v)

/-- The nonpositive part of the drift can be discarded. Only the local
errors and the correction for unequal radii remain.
Paper: Companion Proposition 8.3. -/
theorem probeGap_step (hd : 0 < d) (hx : Follows X A j) (hy : Follows Y A j)
    (hu : Adapted X.dimension A) (hw : Adapted Y.dimension A)
    {i : Fin n} (hi : i.val < j) {v : Sample d n} (hv : v ∈ A i.val)
    (hp : 0 < X.dimension i.val v) (hq : 0 < Y.dimension i.val v) :
    fresh (probeGap X Y (i.val+1)) i.val v - probeGap X Y i.val v +
      fresh (fun w => innovation (X.dimension - Y.dimension) A i.val w ^ 2) i.val v ≤
      diffError (X.level i.val v) (Y.level i.val v) (X.cone i.val v) (Y.cone i.val v) := by
  rw [fresh_loss_difference hu hw i hv, fresh, dite_eq_left i.isLt]
  simp only [probeGap, hx.cut i hi v hv, hy.cut i hi v hv, hx.loss_eq hi hv, hy.loss_eq hi hv]
  exact gap_step_le _ _ hd hp hq

/-- Use the common-cut error through j, and a direct variance bound from
j to m. The first few rows may have larger error bounds than the interior.
Paper: Companion Proposition 8.3. -/
structure PairEstimate (X Y : History d n) (A : ℕ → Set (Sample d n)) (j m : ℕ)
    (e : ℕ → ℝ) : Prop where
  left : Follows X A j
  right : Follows Y A j
  adaptedLeft : Adapted X.dimension A
  adaptedRight : Adapted Y.dimension A
  hj : j ≤ m
  hm : m ≤ n
  integrable : ∀ i ≤ j, Integrable (probeGap X Y i) (pilotLawMeasure d n)
  budget : ∀ i < m, 0 ≤ e i
  common : ∀ i < j, ∀ v ∈ A i, 0 < X.dimension i v ∧ 0 < Y.dimension i v ∧
    diffError (X.level i v) (Y.level i v) (X.cone i v) (Y.cone i v) ≤ e i
  tail : ∀ i : Fin n, j ≤ i.val → i.val < m → ∀ v ∈ A i.val,
    Var[fun g => X.loss i v g - Y.loss i v g; standardPointLaw d] ≤ e i.val

theorem PairEstimate.agreement (h : PairEstimate X Y A j m e) (hd : 0 < d) :
    Agreement (X.dimension - Y.dimension) (probeGap X Y) A j m e where
  adapted := adapted_sub h.adaptedLeft h.adaptedRight
  hj := h.hj
  hm := h.hm
  integrable := h.integrable
  nonneg _ _ _ := gap_nonneg _ _
  budget := h.budget
  frozen i hi v hv := by
    rw [probeGap, h.left.frozen i hi v hv, h.right.frozen i hi v hv, probeGap]
  drift i hi v hv := by
    have hin := (hi.trans_le h.hj).trans_le h.hm
    obtain ⟨hp, hq, he⟩ := h.common i hi v hv
    exact (probeGap_step hd h.left h.right h.adaptedLeft h.adaptedRight
      (i := ⟨i,hin⟩) hi hv hp hq).trans he
  tail i hi him v hv := by
    let r : Fin n := ⟨i,him.trans_le h.hm⟩
    exact (fresh_loss_difference h.adaptedLeft h.adaptedRight r hv).le.trans (h.tail r hi him v hv)

lemma initial_probeGap (X Y : History d n) :
    (∫ v, probeGap X Y 0 v ∂pilotLawMeasure d n) = gap X.initial Y.initial := by
  simp [probeGap, History.cone_zero]

/-- The sum of the error bounds and the initial variance control the
second moment of the stopped martingale difference.
Paper: Companion Proposition 8.3. -/
theorem PairEstimate.second (h : PairEstimate X Y A j m e) (hd : 0 < d) :
    (∫ v, martingale (X.dimension - Y.dimension) A m v ^ 2 ∂pilotLawMeasure d n) ≤
      gap X.initial Y.initial + ∑ i ∈ range m, e i := by
  simpa only [initial_probeGap] using (h.agreement hd).second

end Common


/-! ## Centered sums at two different endpoints -/

section Limit

/-- The cone stays fixed from the endpoint p through the last row m. -/
def History.Padded {d n : ℕ} (X : History d n) (p m : ℕ) : Prop :=
  p ≤ m ∧ ∀ i, p ≤ i → i < m → X.cone (i+1) = X.cone i

private lemma History.Padded.dimension {d n p m : ℕ} {X : History d n}
    (h : X.Padded p m) (i : ℕ) (hi : p ≤ i) (him : i < m) :
    X.dimension (i+1) = X.dimension i := by
  funext v
  rw [History.dimension, h.2 i hi him, History.dimension]

variable {n j m p q : ℕ → ℕ} {X Y : ∀ d, History d (n d)}
  {A : ∀ d, ℕ → Set (Sample d (n d))} {e : ℕ → ℕ → ℝ}
  (h : ∀ᶠ d in atTop, PairEstimate (X d) (Y d) (A d) (j d) (m d) (e d))
  (hx : ∀ᶠ d in atTop, (X d).Padded (p d) (m d))
  (hy : ∀ᶠ d in atTop, (Y d).Padded (q d) (m d))
  (he : Tendsto (fun d => (∑ i ∈ range (m d), e d i) / (d:ℝ)^2) atTop (𝓝 0))
  (hexit : Tendsto (fun d =>
    (pilotLawMeasure d (n d)).real {v | ∃ i < m d, v ∉ A d i}) atTop (𝓝 0))

include h hx hy he hexit

/-- Subquadratic initial variance and total error imply agreement of the
two centered sums divided by d, each through its own endpoint.
Paper: Companion Proposition 8.3. -/
theorem pair_agreement (hgap : Tendsto (fun d =>
    gap (X d).initial (Y d).initial / (d:ℝ)^2) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |(X d).centered (p d) v - (Y d).centered (q d) v|}) atTop (𝓝 0) := by
  refine centered_agreement (U := fun d => (X d).dimension) (V := fun d => (Y d).dimension)
    (j := j) (p := p) (q := q) (C := fun d => probeGap (X d) (Y d)) (e := e)
    ?_ ?_ ?_ ?_ hexit ε hε
  · simpa only [initial_probeGap, add_div, zero_add] using hgap.add he
  · filter_upwards [h, hx] with d hd hp using ⟨hd.adaptedLeft, hp.1, hp.dimension⟩
  · filter_upwards [h, hy] with d hd hq using ⟨hd.adaptedRight, hq.1, hq.dimension⟩
  · filter_upwards [h, eventually_gt_atTop (0:ℕ)] with d ha hd using ha.agreement hd

/-- For nested initial cones the dimension gap alone suffices.
Paper: Companion Proposition 8.3. -/
theorem nested_pair_agreement
    (hn : ∀ d, (Y d).initial.carrier ⊆ (X d).initial.carrier)
    (hdim : Tendsto (fun d =>
      ((X d).initial.dimension - (Y d).initial.dimension) / (d:ℝ)^2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |(X d).centered (p d) v - (Y d).centered (q d) v|}) atTop (𝓝 0) :=
  pair_agreement h hx hy he hexit (SectionCone.nested_variance_limit
    (fun d => (X d).initial) (fun d => (Y d).initial) hn hdim) ε hε

end Limit

/-! ## Taking the interior cutoff to the endpoint -/

section Endpoint

open private adapted_univ from Ellipsoid.CLT.covariance_agreement

theorem PairEstimate.probability {d n j m p q : ℕ} {X Y : History d n}
    {A : ℕ → Set (Sample d n)} {e : ℕ → ℝ} (h : PairEstimate X Y A j m e)
    (hd : 0 < d) (hp : X.Padded p m) (hq : Y.Padded q m) {ε : ℝ} (hε : 0 < ε) :
    (pilotLawMeasure d n).real {v | ε ≤ |X.centered p v - Y.centered q v|} ≤
      (pilotLawMeasure d n).real {v | ∃ i < m, v ∉ A i} +
        (gap X.initial Y.initial / (d:ℝ)^2 + (∑ i ∈ range m, e i) / (d:ℝ)^2) / ε^2 := by
  have ht := (h.agreement hd).probability hd hε
  rw [initial_probeGap, add_div] at ht
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl ht))
  intro v hv
  refine or_iff_not_imp_left.mpr fun hgood => ?_
  have hs : ∀ i < m, v ∈ A i := fun i hi => by_contra fun hn => hgood ⟨i,hi,hn⟩
  rw [mem_ofPred_eq, ← martingale_unstop hs,
    martingale_sub_div (adapted_univ h.adaptedLeft) (adapted_univ h.adaptedRight) h.hm,
    total_stoppedX_end hp.1 hp.dimension, total_stoppedX_end hq.1 hq.dimension]
  exact hv

/-- For each tolerance, choose a common interior cutoff before sending d
to infinity. This allows errors on a short initial and final interval to
be controlled separately from the interior.
Paper: Companion Proposition 8.3. -/
theorem two_systems {n m p q : ℕ → ℕ} {X Y : ∀ d, History d (n d)}
    {A : ∀ d, ℕ → Set (Sample d (n d))}
    (hx : ∀ᶠ d in atTop, (X d).Padded (p d) (m d))
    (hy : ∀ᶠ d in atTop, (Y d).Padded (q d) (m d))
    (hgap : Tendsto (fun d => gap (X d).initial (Y d).initial / (d:ℝ)^2) atTop (𝓝 0))
    (hexit : Tendsto (fun d =>
      (pilotLawMeasure d (n d)).real {v | ∃ i < m d, v ∉ A d i}) atTop (𝓝 0))
    (h : ∀ δ > 0, ∀ᶠ d in atTop, ∃ j e, PairEstimate (X d) (Y d) (A d) j (m d) e ∧
      (∑ i ∈ range (m d), e i) ≤ δ * (d:ℝ)^2)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |(X d).centered (p d) v - (Y d).centered (q d) v|}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg,
    fun b hb => ?_⟩
  let δ := b * ε^2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ / ε^2 < b := (div_lt_iff₀ (by positivity)).mpr (half_lt_self (by positivity))
  have ht := hexit.add ((hgap.add_const δ).div_const (ε^2))
  rw [zero_add, zero_add] at ht
  filter_upwards [hx, hy, h δ hδ, eventually_gt_atTop (0:ℕ),
    ht.eventually (gt_mem_nhds hd)] with d hp hq he hd' hb'
  obtain ⟨j,e,hi,hs⟩ := he
  have hs' := (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr hs
  exact ((hi.probability hd' hp hq hε).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add le_rfl hs') (sq_nonneg _)))).trans_lt hb'

end Endpoint

end EllipsoidFitting.CriticalCLT.Covariance
