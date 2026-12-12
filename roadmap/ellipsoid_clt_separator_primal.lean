import roadmap.ellipsoid_clt_separator_correction
import roadmap.ellipsoid_clt_goe_gradient
import graph.offdiag.lift

/-!
# Support of the capped cone after correcting a sparse head

Use the normalized positive part of a Gaussian matrix as a supporting
direction. Adding a multiple of the identity before the correction
keeps both positive semidefiniteness and the trace cap. The Frobenius
error gives a deterministic lower bound on the support function.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow
open private perturb_cap from roadmap.ellipsoid_clt_separator_dual
open private positive_cap from roadmap.ellipsoid_clt_initial_uncap

variable {d m : ℕ}

def headSphere (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) : Set (MatE d) :=
  {x | ‖x‖ = 1 ∧ InSectionCone v 0 (toMat x) ∧
    ∀ i ∈ H, v i ⬝ᵥ (toMat x *ᵥ v i) = (1-4/(d:ℝ)) * (toMat x).trace}

def GoodProbe (g : MatE d) : Prop :=
  OpBound (symPart (toMat g)) (3 / 2 * √d) ∧ 12 / 25 * d ≤ coneSup g

def unitProbe (g : MatE d) := (coneSup g)⁻¹ • goePositive d g

def trial (t : ℝ) (g : MatE d) := toMat (unitProbe g) + (2*t) • (1 : Mat d)

def ProbeSuccess (v : Fin m → Fin d → ℝ) (t B : ℝ) (g : MatE d) : Prop :=
  GoodProbe g ∧ ∀ i, |v i ⬝ᵥ (trial t g *ᵥ v i) - (1-4/(d:ℝ)) * (trial t g).trace| ≤ B

private lemma cap_smul {v : Fin m → Fin d → ℝ} {X : Mat d}
    (hX : InSectionCone v 0 X) {r : ℝ} (hr : 0 ≤ r) :
    InSectionCone v 0 (r • X) := by
  refine ⟨hX.1.smul hr,?_,fun _ hi => by omega⟩
  rw [trace_smul,smul_eq_mul,mul_left_comm, ← smul_smul, smul_comm (d:ℝ) r,← smul_sub]
  exact hX.2.1.smul hr

private lemma cap_add {v : Fin m → Fin d → ℝ} {X Y : Mat d}
    (hX : InSectionCone v 0 X) (hY : InSectionCone v 0 Y) : InSectionCone v 0 (X+Y) := by
  refine ⟨hX.1.add hY.1,?_,fun _ hi => by omega⟩
  rw [trace_add,mul_add,add_smul,smul_add,add_sub_add_comm]
  exact hX.2.1.add hY.2.1

theorem GoodProbe.norm {g : MatE d} (hg : GoodProbe g) (hd : 0 < d) :
    ‖unitProbe g‖ = 1 := by
  have h : 0 < coneSup g := lt_of_lt_of_le (by positivity) hg.2
  rw [unitProbe,norm_smul,Real.norm_of_nonneg (by positivity),goePositive_norm,inv_mul_cancel₀ h.ne']

theorem GoodProbe.inner {g : MatE d} (hg : GoodProbe g) (hd : 0 < d) :
    ⟪g,unitProbe g⟫ = coneSup g := by
  have h : 0 < coneSup g := lt_of_lt_of_le (by positivity) hg.2
  rw [unitProbe,real_inner_smul_right,goePositive_orthogonal,goePositive_norm]
  field_simp

private theorem GoodProbe.cap {g : MatE d} (hg : GoodProbe g) (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) : InSectionCone v 0 (toMat (unitProbe g)) := by
  have h := positive_cap hd g hg.1 hg.2
  change InSectionCone v 0 ((coneSup g)⁻¹ • toMat (goePositive d g))
  apply cap_smul _ (inv_nonneg.mpr (coneSup_nonneg g))
  rw [goePositive,toMat_ofMat]
  exact ⟨h.1,h.2.1,fun _ hi => by omega⟩

theorem GoodProbe.trial_bound {g : MatE d} (hg : GoodProbe g) (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (ht' : t * √d ≤ 1/2) :
    QFBound (trial t g) 2 ∧ frobInner (trial t g) (trial t g) ≤ 2^2 := by
  have he : ofMat (trial t g) = unitProbe g + (2*t) • ofMat (1 : Mat d) := rfl
  have hs : (trial t g).IsSymm :=
    (isHermitian_iff_isSymm.mp (hg.cap hd (0 : Fin 0 → Fin d → ℝ)).1.isHermitian).add
      (isSymm_one.smul _)
  have hn : ‖ofMat (trial t g)‖ ≤ 2 := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [hg.norm hd,norm_smul,Real.norm_of_nonneg (by positivity),norm_ofMat_one]
    linarith only [ht']
  have hf := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_sq_ofMat] at hf
  exact ⟨Graph.CompressedLiftGram.QFBound_of_frobInner_self_le hs (by norm_num) hf,hf⟩

private lemma perturbation {t : ℝ} (ht : 0 < t) {Δ : Mat d} (hΔ : QFBound Δ t)
    (v : Fin m → Fin d → ℝ) : InSectionCone v 0 ((2*t) • (1 : Mat d) - Δ) ∧
      ‖ofMat ((2*t) • (1 : Mat d) - Δ)‖ ≤ 3 * t * √d := by
  let E := t⁻¹ • Δ
  have hE : QFBound E 1 := by
    have h := hΔ.smul t⁻¹
    rwa [abs_of_pos (by positivity : 0 < t⁻¹),inv_mul_cancel₀ ht.ne'] at h
  have h := perturb_cap hE
  have he : (2*t) • (1 : Mat d) - Δ = t • ((2:ℝ) • (1 : Mat d) - E) := by
    rw [smul_sub,smul_smul,mul_comm]
    simp [E,ht.ne']
  have hn : ‖ofMat E‖ ≤ √d := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_ofMat]
    exact frob_le_of_QFBound_one hE
  rw [he]
  refine ⟨cap_smul ⟨h.1,h.2.1,fun _ hi => by omega⟩ ht.le,?_⟩
  change ‖t • ((2:ℝ) • ofMat (1 : Mat d) - ofMat E)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_ofMat_one]
  linarith only [mul_le_mul_of_nonneg_left hn ht.le]

private lemma normalize_close {x u : MatE d} (hu : ‖u‖ = 1) {q : ℝ}
    (h : ‖x-u‖ ≤ q) (hq : q < 1) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ‖‖x‖⁻¹ • x - u‖ ≤ 2*q := by
  have ha := (abs_norm_sub_norm_le x u).trans h
  rw [hu] at ha
  have hp : 0 < ‖x‖ := by linarith only [(abs_le.mp ha).1,hq]
  refine ⟨by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'],?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
  have he : ‖‖x‖⁻¹ • x - x‖ = |‖x‖-1| := by
    rw [show ‖x‖⁻¹ • x - x = (‖x‖⁻¹-1) • x by rw [sub_smul,one_smul], norm_smul, Real.norm_eq_abs]
    calc _ = |(‖x‖⁻¹ - 1) * ‖x‖| := by rw [abs_mul,abs_of_pos hp]
         _ = _ := by rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul,abs_sub_comm]
  rw [he]
  linarith

theorem headSphere_norm {v : Fin m → Fin d → ℝ} {H : Finset (Fin m)}
    (x : MatE d) (hx : x ∈ headSphere v H) : ‖x‖ ≤ 1 := hx.1.le

theorem ProbeSuccess.support {v : Fin m → Fin d → ℝ} {g : MatE d} {t B ε : ℝ}
    (h : ProbeSuccess v t B g) (hd : 0 < d) (hB : 0 < B) (ht : 0 < t)
    (ht' : 3*t*√d < 1) (he : ε * B ≤ t) (hi : SparseInterpolation v ε)
    {H : Finset (Fin m)} (hH : (H.card:ℝ) ≤ d * log d ^ 20002) :
    ∃ x ∈ headSphere v H, coneSup g - 6*t*√d*‖g‖ ≤ ⟪g,x⟫ := by
  obtain ⟨Δ,hΔ,hz⟩ := hi H hH
    (fun i => v i ⬝ᵥ (trial t g *ᵥ v i) - (1-4/(d:ℝ)) * (trial t g).trace)
    B hB (fun i _ => h.2 i)
  let w := ofMat ((2*t) • (1 : Mat d) - Δ)
  let x := unitProbe g + w
  have hw := perturbation ht (hΔ.mono he) v
  have hx : InSectionCone v 0 (toMat x) := cap_add (h.1.cap hd v) hw.1
  have hxe : toMat x = trial t g - Δ := by
    change toMat (unitProbe g) + ((2*t) • (1 : Mat d) - Δ) = _
    rw [trial,add_sub_assoc]
  have hall (i : Fin m) (hi : i ∈ H) :
      v i ⬝ᵥ (toMat x *ᵥ v i) = (1-4/(d:ℝ)) * (toMat x).trace := by
    rw [hxe,sub_mulVec,dotProduct_sub,trace_sub]
    linarith only [hz i hi]
  have hc : ‖x-unitProbe g‖ ≤ 3*t*√d := by rw [show x = unitProbe g + w by rfl,add_sub_cancel_left]; exact hw.2
  obtain ⟨hn,hdist⟩ := normalize_close (h.1.norm hd) hc ht'
  refine ⟨‖x‖⁻¹ • x,⟨hn,cap_smul hx (by positivity : 0 ≤ ‖x‖⁻¹),?_⟩,?_⟩
  · intro i h'
    change v i ⬝ᵥ ((‖x‖⁻¹ • toMat x) *ᵥ v i) = (1-4/(d:ℝ)) * (‖x‖⁻¹ • toMat x).trace
    rw [smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul,smul_eq_mul,hall i h',mul_left_comm]
  · have hb := (real_inner_le_norm g (unitProbe g - ‖x‖⁻¹ • x)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hdist) (norm_nonneg _))
    rw [inner_sub_right,h.1.inner hd] at hb
    linarith only [hb]

end EllipsoidFitting.CriticalCLT.Separator
