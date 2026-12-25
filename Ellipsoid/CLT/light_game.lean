import Ellipsoid.CLT.separator_common
import Ellipsoid.CLT.separator_gaussian_net
import Ellipsoid.CLT.light_width_base

/-! # The Gaussian game for a light tail

Paper: Proposition 3.13 (related estimate). Lean works in the full symmetric space. First take
a fixed mesh of the operator-capped sphere and estimate its Gaussian
width. Gordon's comparison then applies to two finite sets. This order
avoids multiplying the mesh by the norm of the entire row array. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open Offset TighterWindow
open private norm_crude from Ellipsoid.CLT.separator_gaussian_net
open private smooth_le le_smooth from Ellipsoid.CLT.offset_smoothing

variable {d m : ℕ}

/-- The cost of minimizing over any unit family, in the regime of
Proposition 3.13. The bound uses just the second moment of the probe. -/
theorem unit_width (hd : 0 < d) (hm : (m:ℝ) ≤ 3 * (d:ℝ)^2 / 10)
    {U : Set (Fin m → ℝ)} (hne : U.Nonempty) (hu : U ⊆ unitSphere m) :
    (∫ g, supOn U g ∂stdGaussianOn (Fin m)) ≤ 11*(d:ℝ)/20 := by
  have hp : (0:ℝ) < d := by positivity
  obtain ⟨hi,he⟩ := coord_sq m
  have h (g : Fin m → ℝ) : supOn U g ≤ sqSum g / d + (d:ℝ)/4 := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z,hz,rfl⟩
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (show (d:ℝ)*(g i*z i) ≤ g i^2 + (d:ℝ)^2/4*z i^2 by
        nlinarith only [sq_nonneg (g i - (d:ℝ)/2*z i)])
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu hz] at h1
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    unfold sqSum
    linarith only [h1]
  refine (integral_mono (integrable_supOn hne hu)
    ((hi.div_const d).add (integrable_const ((d:ℝ)/4))) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.div_const _) (integrable_const _),integral_div,he,
    integral_const,probReal_univ,one_smul]
  field_simp
  linarith only [hm]

/-- The finite test set loses at most twice the mesh times the dimension
parameter in Gaussian width. Paper: Proposition 3.13 (related estimate). -/
theorem width_net (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    {T S : Set (MatE d)} (ht : T.Nonempty) (hu : ∀ B ∈ T, ‖B‖ = 1)
    (hs : S ⊆ T) (hnet : ∀ B ∈ T, ∃ C ∈ S, ‖B-C‖ ≤ δ) :
    gaussWidth T ≤ gaussWidth S + δ*(2*d) := by
  have hn : S.Nonempty := by
    obtain ⟨B,hB⟩ := ht
    obtain ⟨C,hC,_⟩ := hnet B hB
    exact ⟨C,hC⟩
  have hb : ∀ B ∈ S, ‖B‖ ≤ 1 := fun _ h => (hu _ (hs h)).le
  have hi := integrable_of_lipschitz (supOnE_lipschitz hb hn)
  have hj := integrable_of_lipschitz (supOnE_lipschitz (fun B h => (hu B h).le) ht)
  let f (g : MatE d) := ‖g‖^2 / (d:ℝ) + d
  have hf : Integrable f (stdGaussian (MatE d)) :=
    (integrable_norm_sq_matE.div_const d).add (integrable_const _)
  have hpoint (g : MatE d) : supOnE T g ≤ supOnE S g + δ*f g := by
    refine csSup_le (ht.image _) ?_
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨C,hC,hBC⟩ := hnet B hB
    have hh := (real_inner_le_norm g (B-C)).trans
      (mul_le_mul_of_nonneg_left hBC (norm_nonneg _))
    rw [inner_sub_right] at hh
    have hfg : ‖g‖ ≤ f g := norm_crude (by positivity)
    linarith only [hh,le_supOnE hb g hC,mul_le_mul_of_nonneg_left hfg hδ]
  have h := integral_mono hj (hi.add (hf.const_mul δ)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hi (hf.const_mul _),integral_const_mul] at h
  have he : (∫ g, f g ∂stdGaussian (MatE d)) = 2*d := by
    unfold f
    rw [integral_add (integrable_norm_sq_matE.div_const _) (integrable_const _),
      integral_div,integral_norm_sq_matE,integral_const,probReal_univ,one_smul]
    field_simp
    ring
  rw [he] at h
  exact h

variable {v : Fin m → Point d} {H : Finset (Fin m)}
  {U : Set (Fin m → ℝ)} [Fintype U] [Nonempty U]
  {S : Set (MatE d)} [Fintype S] [Nonempty S] {β δ : ℝ}

private theorem mean_gap (hd : 0 < d) (hm : (m:ℝ) ≤ 3 * (d:ℝ)^2 / 10)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hc : δ ≤ 1/1000)
    (hu : U ⊆ unitSphere m) (hi : log (Fintype.card U) / β ≤ (d:ℝ)/1000)
    (ht : (tests v H).Nonempty) (hw : 3*(d:ℝ)/5 ≤ gaussWidth (tests v H))
    (hs : S ⊆ tests v H) (hn : ∀ B ∈ tests v H, ∃ C ∈ S, ‖B-C‖ ≤ δ) :
    (d:ℝ)/25 ≤ ∫ b, Soft.netGame U S β b ∂iid (stdGaussian (MatE d)) m := by
  have hU : U.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have hS : S.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have hnorm : ∀ B ∈ S, ‖B‖ = 1 := fun _ h => (hs h).1
  have hx := hw.trans (width_net hd hδ ht (fun _ h => h.1) hs hn)
  rw [gaussWidth_eq] at hx
  have hg := gordon_bilinear_compact (Set.toFinite U).isCompact
    (isCompact_coordSet (Set.toFinite S).isCompact) hU (hS.image _) hu
    (coordSet_subset_unitSphere hnorm)
  have hmean := hg.trans (Soft.netGame_mean hd hβ (le_refl (0:ℝ)) hu
    (Set.Subset.refl S) hS hnorm (fun B h => ⟨B,h,by simp⟩))
  have hd0 : (0:ℝ) ≤ d := by positivity
  linarith only [hx,hmean,unit_width hd hm hU hu,hi,
    mul_le_mul_of_nonneg_right hc hd0,hd0]

/-- The event tested after the rows in the head have been frozen. -/
def Wins (v : Fin m → Point d) (H : Finset (Fin m)) (U : Set (Fin m → ℝ)) : Prop :=
  ∀ z ∈ U, ∃ B ∈ tests v H, (d:ℝ)/100 ≤ rowScore v z B

omit [Nonempty U] in
private theorem miss (x : Fin m → Point d) (hβ : 0 < β)
    (hu : ∀ z ∈ U, ∀ i ∈ H, z i = 0) (hs : S ⊆ tests v H)
    (hbad : ¬ Wins (redraw H v x) H U) :
    Soft.netGame U S β (Offset.feature ∘ x) ≤ (d:ℝ)/100 + log (Fintype.card S)/β := by
  unfold Wins at hbad
  push Not at hbad
  obtain ⟨u,hu',hbad⟩ := hbad
  let A (i : U) (B : S) := rowScore x i.val B.val
  refine (smooth_le hβ (fun i => smooth (-β) (A i)) ⟨u,hu'⟩).trans ?_
  rw [Soft.neg_beta]
  have hv (B : S) : -((d:ℝ)/100) ≤ -A ⟨u,hu'⟩ B := by
    have hB := hs B.property
    have he : A ⟨u,hu'⟩ B = rowScore (redraw H v x) u B.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ H
      · simp [hu u hu' i h]
      · simp [redraw,h]
    rw [he,neg_le_neg_iff]
    exact (hbad B.val ⟨hB.1,hB.2.1,hB.2.2.1,fun i h => by
      simpa only [redraw,ite_eq_left h] using hB.2.2.2 i h⟩).le
  have hl := le_smooth hβ _ hv
  linarith only [hl]

end EllipsoidFitting.CriticalCLT.Separator.Light
