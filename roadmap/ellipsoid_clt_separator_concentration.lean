import roadmap.ellipsoid_clt_separator_clip
import tighter.small_ball_hybrid_laws
import tighter.gordon_escape_tis

/-!
# Lower tails for smooth finite separator games

The error probability here is conditional on the common radius restriction
in the sense that the measured event includes the restriction. This lets
one pay for large radii once, outside the union over all sparse heads.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset TighterWindow

variable {d m : ℕ}

private def flatten (m d : ℕ) : (Fin (m*d) → ℝ) ≃ᵐ (Fin m → Point d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m*d) => ℝ) finProdFinEquiv).symm.trans
    (MeasurableEquiv.curry (Fin m) (Fin d) ℝ)

private theorem flatten_apply (x : Fin (m*d) → ℝ) (r : Fin m) (k : Fin d) :
    flatten m d x r k = x (finProdFinEquiv (r,k)) := rfl

private theorem flatten_law (m d : ℕ) :
    MeasurePreserving (flatten m d) (stdGaussianPi (m*d)) (iid (stdGaussianPi d) m) :=
  ⟨(flatten m d).measurable,(Hybrid.Laws.pi_stdGaussianPi_eq_map d m).symm⟩

private theorem flatten_lip {F : (Fin m → Point d) → ℝ}
    (hf : ∀ x y, |F x - F y| ≤ 40 * √(∑ r, ∑ k, (x r k - y r k)^2)) :
    Concentration.EuclidLip (F ∘ flatten m d) 40 := by
  intro x y
  have he : ∑ r, ∑ k, (flatten m d x r k - flatten m d y r k)^2 = ∑ i, (x i - y i)^2 := by
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
    rfl
  exact (hf _ _).trans_eq (by rw [he])

private theorem lower_tail {F : (Fin m → Point d) → ℝ}
    (hf : ∀ x y, |F x - F y| ≤ 40 * √(∑ r, ∑ k, (x r k - y r k)^2))
    {t : ℝ} (ht : 0 ≤ t) :
    (iid (stdGaussianPi d) m).real {x | F x ≤ (∫ y, F y ∂iid (stdGaussianPi d) m) - t} ≤
      exp (-t^2 / (2*40^2)) := by
  have hn : Concentration.EuclidLip (fun x => -F (flatten m d x)) 40 := by
    intro x y
    rw [neg_sub_neg,abs_sub_comm]
    exact flatten_lip hf x y
  have hu := tis_upper (by norm_num) hn t
  rw [integral_neg,(flatten_law m d).integral_comp' F,max_eq_left ht] at hu
  have hm := (flatten_law m d).map_eq
  generalize (∫ y, F y ∂iid (stdGaussianPi d) m) = c at hu ⊢
  rw [Measure.real,← hm,MeasurableEquiv.map_apply]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans hu)).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)
  intro x hx
  change F (flatten m d x) ≤ c - t at hx
  change t ≤ -F (flatten m d x) - -c
  linarith

private theorem expectation_shift (hd : 0 < d) (hm : m ≤ d^2)
    {F G : (Fin m → Point d) → ℝ}
    (hf : ∀ x y, |F x - F y| ≤ 40 * √(∑ r, ∑ k, (x r k - y r k)^2))
    (hg : Measurable G)
    (h : ∀ x, |G x - F x| ≤ ∑ r, costRow (x r)) :
    (∫ x, G x ∂iid (stdGaussianPi d) m) ≤
      (∫ x, F x ∂iid (stdGaussianPi d) m) + 6000*√d := by
  have hi := ((flatten_law m d).integrable_comp_emb (flatten m d).measurableEmbedding).mp
    (Concentration.integrable_of_euclidLip (by norm_num) (flatten_lip hf))
  obtain ⟨hb,hu⟩ := costRow_sum hd hm
  have hk : Integrable (fun x => G x - F x) (iid (stdGaussianPi d) m) :=
    hb.mono' (hg.aestronglyMeasurable.sub hi.aestronglyMeasurable)
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  have he : Integrable G (iid (stdGaussianPi d) m) :=
    (hk.add hi).congr (.of_forall fun x => sub_add_cancel _ _)
  have hv := integral_mono hk hb fun x => (le_abs_self _).trans (h x)
  rw [integral_sub he hi] at hv
  linarith only [hv,hu]

variable {I : Type*} [Fintype I] [Nonempty I] {S : Set (MatE d)} [Fintype S] [Nonempty S]
  {z : I → Fin m → ℝ} {ε β t u : ℝ}

/-- Lower tail for the actual rank-one min-max on a light finite family. -/
theorem game_tail (hd : 0 < d) (hm : m ≤ d^2) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hh : ∀ B ∈ S, (toMat B).IsHermitian) (hc : ∀ B ∈ S, ‖toMat B‖ ≤ 10 / √d)
    (ht : 0 ≤ t)
    (hgap : u + t + 6000*√d + 5952 * β^2 * ε * (10/√d)^3 * d ≤
      ∫ b, game z S β b ∂iid (stdGaussian (MatE d)) m) :
    (iid (stdGaussianPi d) m).real
      {x | (∀ r, Regular (x r) ∨ ∀ i, z i r = 0) ∧ game z S β (feature ∘ x) ≤ u} ≤ exp (-t^2 / (2*40^2)) := by
  obtain ⟨F,hF,hreg,hcost⟩ := clip_game hd hβ hn hc
  have hg : Measurable (fun x : Fin m → Point d => game z S β (feature ∘ x)) :=
    (game_cont z β).measurable.comp (show Measurable fun x : Fin m → Point d => feature ∘ x from
      Measurable.of_eval fun r => (measurable_feature d).comp (measurable_pi_apply r))
  have hmF := expectation_shift hd hm hF hg hcost
  have hu := transfer hd hm hn he hε hβ hh (by positivity) hc
  change _ ≤ (∫ x, game z S β (feature ∘ x) ∂iid (stdGaussianPi d) m) + _ at hu
  have hb : u ≤ (∫ y, F y ∂iid (stdGaussianPi d) m) - t := by linarith only [hmF,hu,hgap]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (lower_tail hF ht)
  exact fun x hx => (hreg x hx.1).le.trans (hx.2.trans hb)

end EllipsoidFitting.CriticalCLT.Separator.Soft
