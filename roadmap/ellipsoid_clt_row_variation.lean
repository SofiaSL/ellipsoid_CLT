import roadmap.ellipsoid_clt_energy_gradient
import roadmap.ellipsoid_clt_pilot_law

/-!
# Projection energy after inserting one row

The energy of the section orthogonal to a new row is the infimum of the
old energy along the line through the probe in the direction of that row.
The scalar infimum need not be attained. We project onto the *closure* of
the sum of the polar cone and the line, so the formula also applies to a
tangent row and to sections reduced to the origin.
-/

noncomputable section

open RealInnerProductSpace Matrix

namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

/-! ## A line of probes in a real Hilbert space -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E}

private theorem split_cone [CompleteSpace E] (hz : 0 ∈ K) (hc : IsClosed K) (hv : Convex ℝ K)
    (hd : ∀ x ∈ K, x + x ∈ K) (u : E) :
    ∃ p ∈ K, ⟪u - p, p⟫ = 0 ∧ ∀ x ∈ K, ⟪u - p, x⟫ ≤ 0 := by
  obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hc.isComplete hv u
  have h := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp he
  have ha := h (p+p) (hd p hp)
  have hb := h 0 hz
  rw [add_sub_cancel_right] at ha
  rw [zero_sub, inner_neg_right] at hb
  have ho := le_antisymm ha (neg_nonpos.mp hb)
  refine ⟨p, hp, ho, fun x hx => ?_⟩
  simpa only [inner_sub_right, ho, sub_zero] using h x hx

/-- The sum of the (negative) polar and the line through the inserted row. -/
private def polarLine (K : Set E) (a : E) : Set E :=
  {q | ∃ t : ℝ, ∀ x ∈ K, ⟪q, x⟫ + t * ⟪a, x⟫ ≤ 0}

private theorem polarLine_convex (K : Set E) (a : E) : Convex ℝ (polarLine K a) := by
  rintro q ⟨s, hs⟩ r ⟨t, ht⟩ b c hb hc _
  refine ⟨b*s+c*t, fun x hx => ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hb (hs x hx),
    mul_nonpos_of_nonneg_of_nonpos hc (ht x hx)]

private theorem polarLine_double (K : Set E) (a : E)
    (q : E) (hq : q ∈ closure (polarLine K a)) : q + q ∈ closure (polarLine K a) := by
  have h : Set.MapsTo (fun y => y+y) (polarLine K a) (polarLine K a) := by
    rintro y ⟨s, hs⟩
    refine ⟨s+s, fun x hx => ?_⟩
    rw [inner_add_left]
    linarith only [hs x hx]
  exact h.closure (continuous_id.add continuous_id) hq

/-- The residual of the projection onto the closed polar sum is feasible for
the new section. The orthogonality is also a certificate of its optimality. -/
private theorem polarLine_split [CompleteSpace E] (hz : 0 ∈ K) (hc : IsClosed K) (hv : Convex ℝ K)
    (hd : ∀ x ∈ K, x + x ∈ K) (u a : E) :
    ∃ q ∈ closure (polarLine K a), (u - q ∈ K ∧ ⟪a, u - q⟫ = 0) ∧
      ⟪u - q, q⟫ = 0 := by
  have hline (s : ℝ) : s • a ∈ closure (polarLine K a) := by
    refine subset_closure ⟨-s, fun x _ => ?_⟩
    rw [real_inner_smul_left]
    linarith
  have hz' : 0 ∈ closure (polarLine K a) := by simpa using hline 0
  obtain ⟨q, hq, horth, hpol⟩ := split_cone hz' isClosed_closure
    (polarLine_convex K a).closure (polarLine_double K a) u
  refine ⟨q, hq, ⟨?_, ?_⟩, horth⟩
  · obtain ⟨p, hp, hop, hpo⟩ := split_cone hz hc hv hd (u-q)
    have hmem : u-q-p ∈ polarLine K a :=
      ⟨0, fun x hx => by simpa using hpo x hx⟩
    have hle := hpol _ (subset_closure hmem)
    have hn : ‖u-q-p‖^2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, hop, sub_zero, real_inner_comm]
      exact hle
    have heq : u-q-p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u-q-p)])
    exact (sub_eq_zero.mp heq).symm ▸ hp
  · have hp := hpol _ (hline 1)
    have hn := hpol _ (hline (-1))
    rw [real_inner_smul_right] at hp hn
    rw [real_inner_comm]
    linarith

/-- Squared norm of the projection, in variational form. -/
def energy (K : Set E) (u : E) : ℝ :=
  sSup {s : ℝ | ∃ x ∈ K, s = 2 * ⟪u,x⟫ - ‖x‖ ^ 2}

private theorem score_le (u : E) {x : E} (hx : x ∈ K) :
    2 * ⟪u,x⟫ - ‖x‖ ^ 2 ≤ energy K u := by
  refine le_csSup (s := {s : ℝ | ∃ x ∈ K, s = 2 * ⟪u,x⟫ - ‖x‖ ^ 2})
    ⟨‖u‖^2, ?_⟩ ⟨x, hx, rfl⟩
  rintro s ⟨z, _, rfl⟩
  have h := sq_nonneg ‖u-z‖
  rw [norm_sub_sq_real] at h
  linarith

private theorem energy_upper_of_polar (hz : 0 ∈ K) (u a q : E) (hq : q ∈ polarLine K a) :
    (⨅ t : ℝ, energy K (u + t • a)) ≤ ‖u - q‖^2 := by
  obtain ⟨t, ht⟩ := hq
  have hb : BddBelow (Set.range fun t : ℝ => energy K (u + t • a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    simpa using score_le (u+s • a) hz
  refine (ciInf_le hb t).trans ?_
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  · rintro _ ⟨x,hx,rfl⟩
    rw [inner_add_left, real_inner_smul_left]
    have h := sq_nonneg ‖u-q-x‖
    rw [norm_sub_sq_real, inner_sub_left] at h
    linarith only [h, ht x hx]

/-- A single homogeneous equation costs exactly the infimal loss along
the line. No condition on the range of the new functional is needed.
Paper: Successive sections, Section 1. -/
theorem energy_inter [CompleteSpace E] (hz : 0 ∈ K) (hc : IsClosed K) (hv : Convex ℝ K)
    (hd : ∀ x ∈ K, x + x ∈ K) (u a : E) :
    energy {x | x ∈ K ∧ ⟪a, x⟫ = 0} u = ⨅ t : ℝ, energy K (u + t • a) := by
  apply le_antisymm
  · refine le_ciInf fun t => ?_
    have hz' : (0 : E) ∈ {x | x ∈ K ∧ ⟪a, x⟫ = 0} := ⟨hz, inner_zero_right _⟩
    conv_lhs => unfold energy
    refine csSup_le ⟨_, 0, hz', rfl⟩ ?_
    rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
    simpa only [inner_add_left, real_inner_smul_left, ha, mul_zero, add_zero] using
      score_le (u+t • a) hx
  · obtain ⟨q, hq, hsec, hperp⟩ := polarLine_split hz hc hv hd u a
    have hcl : IsClosed {z : E | (⨅ t : ℝ, energy K (u + t • a)) ≤ ‖u-z‖^2} :=
      isClosed_le continuous_const (by fun_prop)
    have hu : (⨅ t : ℝ, energy K (u + t • a)) ≤ ‖u-q‖^2 :=
      closure_minimal (fun z hz' => energy_upper_of_polar hz u a z hz') hcl hq
    have hscore := score_le (K := {x | x ∈ K ∧ ⟪a, x⟫ = 0}) (x := u-q) u hsec
    have hi : ⟪u,u-q⟫ = ‖u-q‖^2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_comm (u-q) q, hperp,
        sub_zero]
    rw [hi] at hscore
    linarith

end Hilbert

/-! ## Euclidean coordinates for arbitrary prefixes -/

open private PilotProjection.E PilotProjection.mat PilotProjection.coords
  PilotProjection.inner_eq_frob from roadmap.ellipsoid_clt_energy_gradient

variable {d m : ℕ}

private def cone (v : Fin m → Fin d → ℝ) (l : ℕ) : Set (PilotProjection.E d) :=
  {x | InSectionCone v l (PilotProjection.mat d x)}

private theorem closed_cone (v : Fin m → Fin d → ℝ) (l : ℕ) : IsClosed (cone v l) := by
  simp only [cone, InSectionCone, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_setOfPred_posSemidef.preimage (PilotProjection.mat d).continuous).inter
    ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ (by fun_prop)))
  exact continuous_const.dotProduct ((PilotProjection.mat d).continuous.matrix_mulVec continuous_const)

private theorem zero_mem (v : Fin m → Fin d → ℝ) (l : ℕ) : 0 ∈ cone v l := by
  simp [cone, InSectionCone, PosSemidef.zero]

private theorem add_mem {v : Fin m → Fin d → ℝ} {l : ℕ} {x y : PilotProjection.E d}
    (hx : x ∈ cone v l) (hy : y ∈ cone v l) : x + y ∈ cone v l := by
  simp only [cone, Set.mem_ofPred, InSectionCone, map_add] at *
  refine ⟨hx.1.add hy.1, ?_, fun i hi => ?_⟩
  · rw [Matrix.trace_add, mul_add, add_smul, smul_add, add_sub_add_comm]
    exact hx.2.1.add hy.2.1
  · rw [add_mulVec, dotProduct_add, hx.2.2 i hi, hy.2.2 i hi, Matrix.trace_add, mul_add]

private theorem smul_mem {v : Fin m → Fin d → ℝ} {l : ℕ} {x : PilotProjection.E d}
    (hx : x ∈ cone v l) {a : ℝ} (ha : 0 ≤ a) : a • x ∈ cone v l := by
  simp only [cone, Set.mem_ofPred, InSectionCone, map_smul] at *
  refine ⟨hx.1.smul ha, ?_, fun i hi => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm, ← smul_smul,
      smul_comm (d : ℝ) a, ← smul_sub]
    exact hx.2.1.smul ha
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hx.2.2 i hi, Matrix.trace_smul,
      smul_eq_mul, mul_left_comm]

private theorem convex_cone (v : Fin m → Fin d → ℝ) (l : ℕ) : Convex ℝ (cone v l) :=
  fun _ hx _ hy _ _ ha hb _ => add_mem (smul_mem hx ha) (smul_mem hy hb)

private def coords (A : Mat d) : PilotProjection.E d :=
  PilotProjection.coords d (fun i j => A i j)

private theorem energy_eq (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    prefixEnergy v l H = energy (cone v l) (coords H) := by
  unfold prefixEnergy energy
  congr 1
  ext s
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨coords X, hX, ?_⟩
    rw [← real_inner_self_eq_norm_sq, PilotProjection.inner_eq_frob,
      PilotProjection.inner_eq_frob]
    rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨PilotProjection.mat d x, hx, ?_⟩
    rw [← real_inner_self_eq_norm_sq, PilotProjection.inner_eq_frob,
      PilotProjection.inner_eq_frob]
    rfl

end RowVariation

/-- The actual row divided by d, with the fixed level of the pilot cone.
Paper: Successive sections, Section 1. -/
def pilotRowDirection {d : ℕ} (g : Fin d → ℝ) : Mat d :=
  ((Real.sqrt 2 * d)⁻¹ : ℝ) • (vecMulVec g g - (1 - 4 / (d : ℝ)) • (1 : Mat d))

theorem pilotRowDirection_inner {d : ℕ} (g : Fin d → ℝ) (X : Mat d) :
    frobInner (pilotRowDirection g) X =
      (Real.sqrt 2 * d)⁻¹ * (g ⬝ᵥ (X *ᵥ g) - (1 - 4 / (d : ℝ)) * X.trace) := by
  have h : frobInner (vecMulVec g g) X = g ⬝ᵥ (X *ᵥ g) := by
    rw [frobInner, transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec,
      dotProduct_comm]
  rw [pilotRowDirection, frobInner_smul_left, frobInner_comm, frobInner_sub_right,
    frobInner_comm X _, frobInner_comm X _, frobInner_smul_left, h, frobInner_one_left]

namespace RowVariation

variable {d m : ℕ}

open private PilotProjection.mat PilotProjection.inner_eq_frob from roadmap.ellipsoid_clt_energy_gradient

private theorem next_cone (v : Fin m → Fin d → ℝ) (i : Fin m) (hd : 0 < d) :
    cone v (i.val+1) = {x | x ∈ cone v i.val ∧ ⟪coords (pilotRowDirection (v i)),x⟫ = 0} := by
  ext x
  have hh : ⟪coords (pilotRowDirection (v i)),x⟫ = 0 ↔
      v i ⬝ᵥ (PilotProjection.mat d x *ᵥ v i) =
        (1 - 4 / (d : ℝ)) * (PilotProjection.mat d x).trace := by
    rw [PilotProjection.inner_eq_frob]
    change frobInner (pilotRowDirection (v i)) _ = 0 ↔ _
    rw [pilotRowDirection_inner, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]
  constructor
  · rintro ⟨hp,hcap,hrow⟩
    exact ⟨⟨hp,hcap,fun j hj => hrow j (by omega)⟩, hh.mpr (hrow i (by omega))⟩
  · rintro ⟨⟨hp,hcap,hrow⟩,hg⟩
    refine ⟨hp,hcap,fun j hj => ?_⟩
    by_cases h : j.val < i.val
    · exact hrow j h
    · have heq : j = i := Fin.ext (by omega)
      exact heq.symm ▸ (hh.mp hg)

end RowVariation

open RowVariation in
/-- Inserting the next equation is exactly minimization over one scalar
shift of the objective. This holds pointwise even at degenerate prefixes.
Paper: Successive sections, Section 1. -/
theorem prefixEnergy_succ_eq_iInf {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (H : Mat d) :
    prefixEnergy v (i.val+1) H =
      ⨅ t : ℝ, prefixEnergy v i.val (H + t • pilotRowDirection (v i)) := by
  rw [energy_eq, next_cone v i hd, energy_inter (zero_mem v i.val) (closed_cone v i.val)
    (convex_cone v i.val) (fun _ hx => add_mem hx hx)]
  apply iInf_congr
  intro t
  rw [energy_eq]
  rfl


/-! ## Projection and the derivative along a row -/

namespace RowVariation
open private PilotProjection.E PilotProjection.mat PilotProjection.inner_eq_frob
  from roadmap.ellipsoid_clt_energy_gradient

variable {d m : ℕ}

private theorem split_prefix (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    ∃ p ∈ cone v l, ⟪coords H - p, p⟫ = 0 ∧ ∀ x ∈ cone v l, ⟪coords H - p, x⟫ ≤ 0 :=
  split_cone (zero_mem v l) (closed_cone v l) (convex_cone v l) (fun _ hx => add_mem hx hx)
    (coords H)

private def proj (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) : PilotProjection.E d :=
  (split_prefix v l H).choose

private theorem prefix_variation (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d)
    (t : ℝ) :
    let p := proj v l H
    0 ≤ prefixEnergy v l (H + t • A) - ‖p‖^2 - t * (2 * ⟪coords A, p⟫) ∧
    prefixEnergy v l (H + t • A) - ‖p‖^2 - t * (2 * ⟪coords A, p⟫) ≤
      t^2 * ‖coords A‖^2 := by
  let p := proj v l H
  obtain ⟨hp, ho, hn⟩ : p ∈ cone v l ∧ ⟪coords H - p, p⟫ = 0 ∧
      ∀ x ∈ cone v l, ⟪coords H - p, x⟫ ≤ 0 := (split_prefix v l H).choose_spec
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
  rw [energy_eq]
  change 0 ≤ energy (cone v l) (coords H + t • coords A) - ‖p‖ ^ 2 - t * (2 * ⟪coords A, p⟫) ∧
    energy (cone v l) (coords H + t • coords A) - ‖p‖ ^ 2 - t * (2 * ⟪coords A, p⟫) ≤ _
  constructor
  · have hlo := score_le (coords H + t • coords A) hp
    rw [inner_add_left, real_inner_smul_left] at hlo
    linarith only [hlo, ho]
  · have hu : energy (cone v l) (coords H + t • coords A) ≤ ‖p + t • coords A‖^2 := by
      refine csSup_le ⟨_, 0, zero_mem v l, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hn x hx
      have h := sq_nonneg ‖p + t • coords A - x‖
      rw [norm_sub_sq_real, inner_add_left] at h
      rw [inner_sub_left] at hx'
      rw [inner_add_left]
      linarith only [h, hx']
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (coords A) p,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hu
    linarith only [hu]

end RowVariation

variable {d m : ℕ}

open private PilotProjection.mat PilotProjection.inner_eq_frob
  from roadmap.ellipsoid_clt_energy_gradient

/-- The maximizing matrix for an arbitrary prefix and probe. -/
def prefixProjection (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) : Mat d :=
  PilotProjection.mat d (RowVariation.proj v l H)

open RowVariation in
theorem prefixProjection_mem (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    InSectionCone v l (prefixProjection v l H) :=
  (split_prefix v l H).choose_spec.1

open RowVariation in
theorem prefixEnergy_eq_projection (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    prefixEnergy v l H = frobInner (prefixProjection v l H) (prefixProjection v l H) := by
  have h := prefix_variation v l H 0 0
  simp only [zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  rw [prefixProjection, ← PilotProjection.inner_eq_frob, real_inner_self_eq_norm_sq]
  exact sub_eq_zero.mp (le_antisymm h.2 h.1)

open RowVariation in
/-- The directional linearization error is nonnegative and uniformly quadratic. -/
theorem prefixEnergy_variation (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d) (t : ℝ) :
    prefixEnergy v l (H + t • A) - prefixEnergy v l H -
      t * (2 * frobInner A (prefixProjection v l H)) ∈ Set.Icc 0 (t^2 * frobInner A A) := by
  rw [prefixEnergy_eq_projection v l H]
  have h := prefix_variation v l H A t
  dsimp only at h
  simp only [← real_inner_self_eq_norm_sq, PilotProjection.inner_eq_frob] at h
  exact h

/-- Differentiating the squared energy gives twice the projection paired with
the direction. This includes probes at which the active PSD face changes.
Paper: Successive sections, Section 1. -/
theorem prefixEnergy_line_deriv (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => prefixEnergy v l (H + s • A))
      (2 * frobInner A (prefixProjection v l (H + t • A))) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hA := frobInner_self_nonneg A
  refine Metric.eventually_nhds_iff.mpr ⟨ε / (frobInner A A + 1), by positivity, fun s hs => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hs
  have hb : |s| * frobInner A A ≤ ε := by linarith [abs_nonneg s]
  have h := prefixEnergy_variation v l (H + t • A) A s
  simp only [smul_eq_mul, add_smul, ← add_assoc, Real.norm_eq_abs, abs_of_nonneg h.1]
  refine h.2.trans ?_
  rw [← sq_abs, sq, mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg s)


/-! ## Exact loss along both half-lines -/

namespace RowVariation
open MeasureTheory Set Filter
open scoped Topology

section Test

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {e D : ℝ → ℝ} {f f' : ℝ → F}

/-- A test of the energy evaluated against the descending part of its derivative. -/
def descending (e D : ℝ → ℝ) (f' : ℝ → F) (t : ℝ) : F :=
  max (-D t) 0 • f' (e t)

private theorem slope_mono (htan : ∀ x y, D x * (y-x) ≤ e y - e x) : Monotone D := by
  intro x y h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  linarith only [htan x y, htan y x]

private theorem integral_descending (he : ∀ t, HasDerivAt e (D t) t)
    (htan : ∀ x y, D x * (y-x) ≤ e y - e x)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    {T u : ℝ} (hu : u ∈ Icc 0 T) (hm : ∀ t ∈ Icc 0 T, e u ≤ e t) :
    ∫ t in (0 : ℝ)..T, descending e D f' t = f (e 0) - f (e u) := by
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hI (a b : ℝ) : IntervalIntegrable (descending e D f') volume a b :=
    ((slope_mono htan).neg.max antitone_const).intervalIntegrable.smul_continuousOn
      (hc.comp ce).continuousOn
  have h₁ : ∫ t in (0 : ℝ)..u, descending e D f' t = -(f (e u)) - -(f (e 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => -f (e t))
      hu.1 (cf.comp ce).neg.continuousOn ?_ (hI 0 u)
    intro t ht
    have hle := (htan t u).trans (sub_nonpos.mpr (hm t ⟨ht.1.le, ht.2.le.trans hu.2⟩))
    have hneg := nonpos_of_mul_nonpos_left hle (sub_pos.mpr ht.2)
    rw [descending, max_eq_left (neg_nonneg.mpr hneg), neg_smul]
    exact ((hf (e t)).scomp t (he t)).neg
  have h₂ : ∫ t in u..T, descending e D f' t = 0 := by
    rw [← intervalIntegral.integral_zero (a := u) (b := T) (μ := volume)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hu.2] at ht
    have hle := (htan t u).trans (sub_nonpos.mpr (hm t ⟨hu.1.trans ht.1.le, ht.2⟩))
    have hpos : 0 ≤ D t := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr ht.1)
      linarith only [hle]
    rw [descending, max_eq_right (neg_nonpos.mpr hpos), zero_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 u) (hI u T), h₁, h₂]
  abel

private theorem integral_truncated (he : ∀ t, HasDerivAt e (D t) t)
    (htan : ∀ x y, D x * (y-x) ≤ e y - e x)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, descending e D f' t) +
      (∫ t in (0 : ℝ)..T, descending (fun x => e (-x)) (fun x => -D (-x)) f' t) =
        f (e 0) - f (sInf (e '' Icc (-T) T)) := by
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hT)) ce.continuousOn
  have infEq : sInf (e '' Icc (-T) T) = e u := by
    apply IsLeast.csInf_eq
    refine ⟨mem_image_of_mem e hu, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm hx
  have hen (t : ℝ) : HasDerivAt (fun x => e (-x)) (-D (-t)) t := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
      (he (-t)).comp t (hasDerivAt_id t).neg
  have htn (x y : ℝ) : -D (-x) * (y-x) ≤ e (-y) - e (-x) := by
    linarith only [htan (-x) (-y)]
  rw [infEq]
  rcases le_total 0 u with h | h
  · have hright : ∀ t ∈ Icc 0 T, e u ≤ e t :=
      fun t ht => hm (show t ∈ Icc (-T) T from ⟨(neg_nonpos.mpr hT).trans ht.1, ht.2⟩)
    have hleft (t : ℝ) (ht : t ∈ Icc 0 T) : e (-0) ≤ e (-t) := by
      rw [neg_zero]
      rcases h.eq_or_lt with hu0 | hpos
      · rw [hu0]
        exact hm (show -t ∈ Icc (-T) T from ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hT⟩)
      have hsign : D 0 ≤ 0 := by
        apply le_of_mul_le_mul_right _ hpos
        linarith only [htan 0 u, hright 0 ⟨le_rfl, hT⟩]
      linarith only [htan 0 (-t), mul_nonpos_of_nonpos_of_nonneg hsign ht.1]
    rw [integral_descending he htan hf hc ⟨h, hu.2⟩ hright,
        integral_descending hen htn hf hc ⟨le_rfl, hT⟩ hleft, sub_self, add_zero]
  · have hleft (t : ℝ) (ht : t ∈ Icc 0 T) : e (- -u) ≤ e (-t) := by
      rw [neg_neg]
      exact hm (show -t ∈ Icc (-T) T from ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hT⟩)
    have hright (t : ℝ) (ht : t ∈ Icc 0 T) : e 0 ≤ e t := by
      rcases h.eq_or_lt with hu0 | hneg
      · rw [← hu0]
        exact hm (show t ∈ Icc (-T) T from ⟨(neg_nonpos.mpr hT).trans ht.1, ht.2⟩)
      have hsign : 0 ≤ D 0 := by
        apply le_of_mul_le_mul_right _ (neg_pos.mpr hneg)
        have h0 : e u ≤ e 0 := hm (show (0:ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr hT,hT⟩)
        linarith only [htan 0 u, h0]
      linarith only [htan 0 t, mul_nonneg hsign ht.1]
    rw [integral_descending he htan hf hc ⟨le_rfl, hT⟩ hright, sub_self, zero_add,
      integral_descending hen htn hf hc ⟨neg_nonneg.mpr h, neg_le.mp hu.1⟩ hleft, neg_neg, neg_zero]

private theorem inf_tendsto (hb : BddBelow (Set.range e)) :
    Tendsto (fun T => sInf (e '' Icc (-T) T)) atTop (𝓝 (⨅ t, e t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine ha.trans_le (le_csInf ⟨_, 0, ⟨neg_nonpos.mpr hT,hT⟩, rfl⟩ ?_)
    rintro _ ⟨t,_,rfl⟩
    exact ciInf_le hb t
  · intro b hb'
    obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt hb'
    filter_upwards [eventually_ge_atTop |t|] with T hT
    refine lt_of_le_of_lt (csInf_le ?_ (mem_image_of_mem e (abs_le.mp hT))) ht
    exact hb.mono (Set.image_subset_range _ _)

/-- Integrate the negative part of the slope on both rays to recover the
loss in a differentiable scalar test, even when the infimum is not attained.
Paper: Successive sections, Section 1, before Gaussian translation in (3). -/
theorem integral_loss (he : ∀ t, HasDerivAt e (D t) t)
    (htan : ∀ x y, D x * (y-x) ≤ e y - e x) (hb : BddBelow (Set.range e))
    (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, descending e D f' t) +
      (∫ t in (0 : ℝ)..T, descending (fun x => e (-x)) (fun x => -D (-x)) f' t))
      atTop (𝓝 (f (e 0) - f (⨅ t, e t))) := by
  have hlim := (hf _).continuousAt.tendsto.comp (inf_tendsto hb)
  refine (tendsto_const_nhds.sub hlim).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (integral_truncated he htan hf hc hT).symm

end Test
end RowVariation

open MeasureTheory Filter
open scoped Topology

/-- Signed directional derivative of the squared projection energy. -/
def prefixSlope (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d) (t : ℝ) : ℝ :=
  2 * frobInner A (prefixProjection v l (H + t • A))

/-- The tangent line is a global lower bound. -/
theorem prefixEnergy_tangent (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d) (x y : ℝ) :
    prefixSlope v l H A x * (y-x) ≤
      prefixEnergy v l (H + y • A) - prefixEnergy v l (H + x • A) := by
  have h := (prefixEnergy_variation v l (H + x • A) A (y-x)).1
  rw [add_assoc, ← add_smul, add_sub_cancel] at h
  rw [mul_comm]
  exact sub_nonneg.mp h

theorem prefixSlope_monotone (v : Fin m → Fin d → ℝ) (l : ℕ) (H A : Mat d) :
    Monotone (prefixSlope v l H A) :=
  RowVariation.slope_mono (prefixEnergy_tangent v l H A)

/-- Pointwise two-ray integral for the loss from inserting one pilot equation.
The test acts on squared projection length, so the factor of two is included
in the slope. Complex tests are allowed for characteristic functions.
Paper: Successive sections, Section 1, equation (3) before Gaussian translation. -/
theorem prefixEnergy_loss_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) (H : Mat d)
    {f f' : ℝ → F} (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    let A := pilotRowDirection (v i)
    let e := fun t : ℝ => prefixEnergy v i.val (H + t • A)
    let D := prefixSlope v i.val H A
    Tendsto (fun T =>
      (∫ t in (0 : ℝ)..T, max (-D t) 0 • f' (e t)) +
      (∫ t in (0 : ℝ)..T, max (D (-t)) 0 • f' (e (-t))))
      atTop (𝓝 (f (prefixEnergy v i.val H) - f (prefixEnergy v (i.val+1) H))) := by
  let A := pilotRowDirection (v i)
  have hb : BddBelow (Set.range fun t : ℝ => prefixEnergy v i.val (H + t • A)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (prefixEnergy_bounds _ _ _).1
  have hlim := RowVariation.integral_loss (prefixEnergy_line_deriv v i.val H A)
    (prefixEnergy_tangent v i.val H A) hb hf hc
  rw [prefixEnergy_succ_eq_iInf hd]
  simpa only [RowVariation.descending, zero_smul, add_zero, neg_neg, A, prefixSlope] using hlim


/-! ## Integrating the loss over the independent Gaussian objective -/

/-- Continuity at an arbitrary probe follows by comparing with the tangent
and its quadratic majorant there. -/
theorem continuous_prefixEnergy (v : Fin m → Fin d → ℝ) (l : ℕ) :
    Continuous (prefixEnergy v l) := by
  apply continuous_iff_continuousAt.mpr
  intro H
  let L (B : Mat d) := prefixEnergy v l H + 2 * frobInner (B-H) (prefixProjection v l H)
  let U (B : Mat d) := L B + frobInner (B-H) (B-H)
  have cL : Continuous L := by unfold L frobInner; fun_prop
  have cU : Continuous U := by unfold U frobInner; fun_prop
  have hL : Tendsto L (𝓝 H) (𝓝 (prefixEnergy v l H)) := by
    simpa [L, frobInner] using cL.tendsto H
  have hU : Tendsto U (𝓝 H) (𝓝 (prefixEnergy v l H)) := by
    simpa [L, U, frobInner] using cU.tendsto H
  have hb (B : Mat d) : L B ≤ prefixEnergy v l B ∧ prefixEnergy v l B ≤ U B := by
    have h := prefixEnergy_variation v l H (B-H) 1
    rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul, Set.mem_Icc] at h
    unfold U L
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun B => (hb B).1) (fun B => (hb B).2)

namespace RowVariation

/-- Fourier test used to measure the drift in the pilot law. -/
def phase (a x : ℝ) : ℂ := Complex.exp (↑(a*x) * Complex.I)

def phaseDeriv (a x : ℝ) : ℂ := phase a x * (↑a * Complex.I)

theorem phase_hasDerivAt (a x : ℝ) : HasDerivAt (phase a) (phaseDeriv a x) x := by
  simpa only [mul_one, id_eq, phaseDeriv, phase] using!
    ((((hasDerivAt_id x).const_mul a).ofReal_comp).mul_const Complex.I).cexp

theorem phase_continuous (a : ℝ) : Continuous (phase a) :=
  continuous_iff_continuousAt.mpr fun x => (phase_hasDerivAt a x).continuousAt

theorem phaseDeriv_continuous (a : ℝ) : Continuous (phaseDeriv a) :=
  (phase_continuous a).mul continuous_const

/-- Total loss accumulated on the two rays up to time T. -/
def truncatedLoss (v : Fin m → Fin d → ℝ) (i : Fin m) (u T : ℝ) (H : Mat d) : ℂ :=
  let A := pilotRowDirection (v i)
  let e := fun t : ℝ => prefixEnergy v i.val (H + t • A)
  let D := prefixSlope v i.val H A
  (∫ t in (0 : ℝ)..T, max (-D t) 0 • phaseDeriv (u/d) (e t)) +
  (∫ t in (0 : ℝ)..T, max (D (-t)) 0 • phaseDeriv (u/d) (e (-t)))

/-- Truncation at T corresponds exactly to restricting the variational
formula to the compact interval [-T,T].
Paper: Successive sections, Section 1, equation (3). -/
theorem truncatedLoss_eq (v : Fin m → Fin d → ℝ) (i : Fin m) (u T : ℝ)
    (hT : 0 ≤ T) (H : Mat d) :
    truncatedLoss v i u T H = phase (u/d) (prefixEnergy v i.val H) -
      phase (u/d) (sInf ((fun t : ℝ => prefixEnergy v i.val
        (H + t • pilotRowDirection (v i))) '' Set.Icc (-T) T)) := by
  let A := pilotRowDirection (v i)
  have hc : Continuous (phaseDeriv (u/d)) := phaseDeriv_continuous _
  have h := integral_truncated (prefixEnergy_line_deriv v i.val H A)
    (prefixEnergy_tangent v i.val H A) (phase_hasDerivAt (u/d)) hc hT
  simpa only [truncatedLoss, descending, zero_smul, add_zero, neg_neg, A, prefixSlope] using h

theorem truncatedLoss_continuous (v : Fin m → Fin d → ℝ) (i : Fin m) (u T : ℝ)
    (hT : 0 ≤ T) : Continuous (truncatedLoss v i u T) := by
  have cp : Continuous (phase (u/d)) := phase_continuous _
  simp_rw [show truncatedLoss v i u T = _ from funext (truncatedLoss_eq v i u T hT)]
  refine (cp.comp (continuous_prefixEnergy v i.val)).sub (cp.comp ?_)
  exact isCompact_Icc.continuous_sInf
    (f := fun H (t : ℝ) => prefixEnergy v i.val (H + t • pilotRowDirection (v i)))
    ((continuous_prefixEnergy v i.val).comp (continuous_fst.add
      (continuous_snd.smul continuous_const)))

theorem truncatedLoss_bound (v : Fin m → Fin d → ℝ) (i : Fin m) (u T : ℝ)
    (hT : 0 ≤ T) (H : Mat d) : ‖truncatedLoss v i u T H‖ ≤ 2 := by
  rw [truncatedLoss_eq v i u T hT]
  refine (norm_sub_le _ _).trans ?_
  simp only [phase, Complex.norm_exp_ofReal_mul_I]
  norm_num

end RowVariation

open RowVariation in
/-- The exact difference in the pilot characteristic function is the limit
of expected two-ray losses. Dominated convergence uses cancellation within
each probe and the unit modulus of the phase.
Paper: Successive sections, Section 1, equation (3) before Gaussian translation. -/
theorem energyChar_loss_integral (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) :
    Tendsto (fun T => ∫ z : RowNoise d, truncatedLoss v i u T (canonicalGaussian z.2.2)
        ∂rowNoiseLaw d)
      atTop (𝓝 (energyChar u i.val v - energyChar u (i.val+1) v)) := by
  have hg : Continuous (fun z : RowNoise d => canonicalGaussian z.2.2) := by
    unfold canonicalGaussian
    fun_prop
  have hf : Continuous (phase (u/d)) := phase_continuous _
  have hc : Continuous (phaseDeriv (u/d)) := phaseDeriv_continuous _
  have hi (l : ℕ) : Integrable (fun z : RowNoise d =>
      phase (u/d) (prefixEnergy v l (canonicalGaussian z.2.2))) (rowNoiseLaw d) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.comp ((continuous_prefixEnergy v l).comp hg)).aestronglyMeasurable ?_
    exact .of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le
  change Tendsto _ _ (𝓝 ((∫ z : RowNoise d,
      phase (u/d) (prefixEnergy v i.val (canonicalGaussian z.2.2)) ∂rowNoiseLaw d) -
    (∫ z : RowNoise d, phase (u/d) (prefixEnergy v (i.val+1) (canonicalGaussian z.2.2))
      ∂rowNoiseLaw d)))
  rw [← integral_sub (hi i.val) (hi (i.val+1))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ((truncatedLoss_continuous v i u T hT).comp hg).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact .of_forall fun z => truncatedLoss_bound v i u T hT _
  · exact .of_forall fun z => prefixEnergy_loss_integral hd v i (canonicalGaussian z.2.2)
      (phase_hasDerivAt (u/d)) hc

end EllipsoidFitting.CriticalCLT
