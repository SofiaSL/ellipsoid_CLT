import roadmap.ellipsoid_clt_empirical_diagonal
import roadmap.ellipsoid_clt_empirical_goe_moments

/-!
# Uniform empirical self-consistency and the Gaussian upper edge
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow Green
variable {d : ℕ} {η t : ℝ} {z : ℂ}

private theorem sum_diagonal (hd : 0 < d) (R : CMat d)
    (h : ∀ i, ‖(z-R.trace/d)*R i i - 1‖ ≤ η^4/1000) :
    ‖(z-R.trace/d)*(R.trace/d)-1‖ ≤ η^4/1000 := by
  have he : (z-R.trace/d)*(R.trace/d)-1 = (∑ i, ((z-R.trace/d)*R i i - 1))/d := by
    rw [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,sub_div,div_self (Nat.cast_ne_zero.mpr hd.ne'),mul_div_assoc]
    rfl
  rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

private theorem goe_fixed (h : Rates d η t) (z : ℂ) (hz : η ≤ z.im) :
    (stdGaussian (MatE d)).real {g | ¬ Residual (goeSpectrum g) id η z} ≤
      100*d^2*exp (-t) := by
  let E (i : Fin d) := {g | η^4/1000 < diagError z i g}
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_iUnion_fintype_le E).trans ((sum_le_sum fun i _ => diag_tail h hz i).trans ?_))
  · intro g hg
    by_contra hn
    apply hg
    intro _
    have he : stieltjes (goeSpectrum g) z = (resolve (GOE.normalized g) z).trace/d :=
      (scaled_trace (symPart_isHermitian _) (h.pos.trans_le hz)).symm
    rw [he,id_eq]
    exact sum_diagonal h.hd _ (fun i => le_of_not_gt fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩))
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    nlinarith only [h.large]

theorem goeLaw : goeLawEstimate := by
  intro k
  filter_upwards [Green.rates k] with d h
  exact (measureReal_union_le _ _).trans ((add_le_add
    (mesh_tail (x:=goeSpectrum) h stable_id (goe_fixed h)) (edge_tail h)).trans
    (two_rates h.large))

end EllipsoidFitting.CriticalCLT.Spectral
