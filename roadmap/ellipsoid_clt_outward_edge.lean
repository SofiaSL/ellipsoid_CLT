import roadmap.ellipsoid_clt_inward
import roadmap.ellipsoid_clt_transport_outward

/-!
# Reverse comparison from the exterior sample edge

The two quantile comparisons together bound the absolute discrepancy
of the ordered spectra. This also supplies the box and energy estimates
for the sample matrix.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
open TighterWindow
variable {d m : ℕ} {η r : ℝ} {M : Model m} {x y : Fin d → ℝ}
  {g : MatE d} {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ}

private theorem close_energy (hd : 0 < d) (hg : Moments x η) (he : η ≤ 1/100)
    (hv : ∀ i, |y i - avg y - x i| ≤ 1/10) :
    (∀ i, |recenter y i| ≤ 4*scale d) ∧
      2*(4*scale d)*(scale d/32)*d ≤ ∑ i, recenter y i ^2 := by
  constructor
  · intro i
    rw [recenter,abs_mul,abs_of_pos (scale_pos hd),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos hd).le
    linarith only [abs_sub_abs_le_abs_sub (y i-avg y) (x i),hg.bound i,hv i,he]
  · have h₀ (i) : x i ^2 ≤ 2*(y i-avg y)^2 + 1/10 := by
      have hu := pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      rw [sq_abs] at hu
      nlinarith only [hu,sq_nonneg (x i-2*(y i-avg y))]
    have hu := sum_le_sum (s:=univ) (fun i _ => h₀ i)
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    have h₂ : 9/10 ≤ (∑ i, x i^2)/(d:ℝ) := by
      have hh := (abs_le.mp hg.second).1
      unfold avg at hh
      linarith only [hh,he]
    have hh : (d:ℝ)/4 ≤ ∑ i, (y i-avg y)^2 := by
      linarith only [hu,(le_div_iff₀ (by positivity)).mp h₂,Nat.cast_nonneg (α:=ℝ) d]
    simp only [recenter,mul_pow,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (scale d))]

private theorem reorder_energy (σ : Equiv.Perm (Fin d))
    (hb : ∀ i, |recenter (y ∘ σ) i| ≤ 4*scale d)
    (hv : 2*(4*scale d)*(scale d/32)*d ≤ ∑ i, recenter (y ∘ σ) i ^2) :
    (∀ i, |recenter y i| ≤ 4*scale d) ∧
      2*(4*scale d)*(scale d/32)*d ≤ ∑ i, recenter y i ^2 := by
  have he : recenter (y ∘ σ) = recenter y ∘ σ := by
    funext i
    rw [recenter,avg_permute]; rfl
  rw [he] at hv hb
  refine ⟨fun i => ?_,hv.trans_eq (Equiv.sum_comp σ (fun j => recenter y j ^2))⟩
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact hb _

theorem Coupling.reverse (h : Coupling M w g v η r)
    (he : ∀ i, |sampleSpectrum w v i - M.q| ≤ 2+M.p+r^2) (b : ℝ) :
    EdgeBounds (blockMatrix w b v) (correctedGOE M.q M.p g) (scale d/32)
      (10*step r*scale d) := by
  let a := sampleSpectrum w v
  let x := goeSpectrum g
  have hu := outward (h.sample.permute (Tuple.sortDesc a)) (h.gaussian.permute (Tuple.sortDesc x))
    (fun _ => h.moments.bound _) h.variance (Tuple.antitone_sortDesc _)
    (Tuple.antitone_sortDesc _) (fun _ => he _)
  have hs := step_bounds h.sample
  have hv (i : Fin d) : |order a i - avg (order a) - order x i| ≤ 1/10 := by
    have h₁ : |order a i - move M (order x i)| ≤ 5*step r := by
      rcases lt_or_ge i.val (d/2) with h'|h'
      · apply abs_le.mpr
        exact ⟨by linarith only [h.raw.1 i h',hs.1],hu.1 i h'⟩
      · apply abs_le.mpr
        exact ⟨by linarith! only [hu.2 i h'],by linarith only [h.raw.2 i h',hs.1]⟩
    have h₂ : |order x i| ≤ 3 :=
      (h.moments.bound _).trans (by linarith only [h.coarse])
    have h₃ := move_near h.sample.toSmall h₂
    have h₄ : |avg (order a)| ≤ η := by rw [order,avg_permute]; exact h.trace
    rcases abs_le.mp h₁ with ⟨hl,hh⟩
    rcases abs_le.mp h₃ with ⟨hl',hh'⟩
    rcases abs_le.mp h₄ with ⟨hl'',hh''⟩
    apply abs_le.mpr; constructor <;>
      linarith only [hl,hh,hl',hh',hl'',hh'',hs.2.1,h.coarse]
  obtain ⟨hb,hv'⟩ := close_energy h.sample.dim (h.moments.permute (Tuple.sortDesc x)) h.coarse hv
  obtain ⟨hb₁,hv₁⟩ := reorder_energy (Tuple.sortDesc a) (y:=a) hb hv'
  rw [corrected_eq h.sample.dim,block_eq h.sample.dim,show 10*step r = 5*(2*step r) by ring]
  have hh : step r / 2 ≤ 2*step r /2 := by linarith only [hs.1]
  have h' : 5*step r ≤ 3*(2*step r) := by linarith only [hs.1]
  exact edge_of_spec h.sample.dim _ _ _ _ (Tuple.antitone_sortDesc _) h.ordered
    (by linarith only [hs.1]) (h.centered.2.trans hh) (h.centered.1.trans hh) hb₁ hv₁
    (fun i hi => (hu.1 i hi).trans h') (fun i hi => (hu.2 i hi).trans h')

end EllipsoidFitting.CriticalCLT.Spectral.Transport
