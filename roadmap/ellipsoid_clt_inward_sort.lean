import roadmap.ellipsoid_clt_transport_expansion
import roadmap.ellipsoid_clt_support_bridge
import roadmap.ellipsoid_clt_offset_spectral

/-!
# Ordered spectra of the corrected and centered ensembles

An explicit diagonalization determines the sorted eigenvalue vector,
even in the presence of ties. This allows sorting before centering and
before applying the increasing polynomial.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
open TighterWindow
open private Offset.spectral_mul from roadmap.ellipsoid_clt_offset_spectral
variable {d m : ℕ} {A B : Mat d} {x : Fin d → ℝ}

def scale (d : ℕ) := √((d:ℝ)/2)
def avg (x : Fin d → ℝ) := (∑ i, x i) / d
def recenter (x : Fin d → ℝ) := fun i => scale d * (x i - avg x)
def order (x : Fin d → ℝ) := x ∘ Tuple.sortDesc x

theorem avg_permute (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) : avg (x ∘ σ) = avg x := by
  unfold avg
  rw [show ∑ i, (x ∘ σ) i = ∑ i, x i from Equiv.sum_comp σ x]

theorem scale_pos (hd : 0 < d) : 0 < scale d := by unfold scale; positivity

theorem recenter_antitone (h : Antitone x) : Antitone (recenter x) :=
  fun _ _ hi => mul_le_mul_of_nonneg_left (sub_le_sub_right (h hi) _) (sqrt_nonneg _)

private theorem sorted_perm (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (hx : Antitone (x ∘ σ)) :
    (univ.val.map x).sort (· ≥ ·) = List.ofFn (x ∘ σ) := by
  have h : (univ.val.map x) = univ.val.map (x ∘ σ) := by
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  rw [h,Fin.univ_val_map,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedGE_iff_pairwise]
  exact hx.sortedGE_ofFn

theorem descending_of_spec (hA : A.IsHermitian) (hB : B.IsHermitian)
    (he : B = specMat hA x) (σ : Equiv.Perm (Fin d)) (hx : Antitone (x ∘ σ)) :
    descending hB = x ∘ σ := by
  have h : univ.val.map hB.eigenvalues = univ.val.map x := by
    have hc : B.charpoly = (diagonal x).charpoly := by
      rw [he,specMat,charpoly_mul_comm,← Matrix.mul_assoc,eigU_transpose_mul,Matrix.one_mul]
    have hp := congrArg (fun p : Polynomial ℝ => p.roots) hc
    change B.charpoly.roots = _ at hp
    rw [hB.roots_charpoly_eq_eigenvalues] at hp
    rw [charpoly_diagonal,Polynomial.roots_prod] at hp
    · simpa using hp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [← List.ofFn_inj,← sorted_perm x σ hx,← h]
  exact (sorted_perm _ _ (Tuple.antitone_sortDesc _)).symm

private theorem spec_add (h : A.IsHermitian) (f g : Fin d → ℝ) :
    specMat h f + specMat h g = specMat h (fun i => f i + g i) := by
  unfold specMat
  rw [← Matrix.add_mul,← Matrix.mul_add,← diagonal_add]

private theorem spec_const (h : A.IsHermitian) :
    specMat h (fun _ => 1) = 1 := by
  simp only [specMat,Matrix.diagonal_one,Matrix.mul_one,eigU_mul_transpose]

private theorem scale_mul (hd : 0 < d) : scale d * (√2/√d) = 1 := by
  rw [scale,sqrt_div (by positivity),div_mul_div_comm,mul_comm (√d),
    div_self (by positivity)]

private theorem recenter_eq (hA : A.IsHermitian) (x : Fin d → ℝ) :
    centerSpectrum (specMat hA (fun i => scale d * x i)) = specMat hA (recenter x) := by
  have he : specMat hA (fun _ => avg x) = avg x • (1 : Mat d) := by
    simpa [spec_const] using specMat_smul hA (fun _ => 1) (avg x)
  unfold recenter
  rw [centerSpectrum,trace_specMat,← Finset.mul_sum,mul_div_assoc,
    specMat_smul,specMat_smul,specMat_sub,he,smul_sub,smul_smul]
  rfl

theorem corrected_eq (hd : 0 < d) (M : Model m) (g : MatE d) :
    correctedGOE M.q M.p g = specMat (symPart_isHermitian (toMat g))
      (recenter (move M ∘ goeSpectrum g)) := by
  let G := symPart (toMat g)
  let h := symPart_isHermitian (toMat g)
  have hG : G = specMat h h.eigenvalues := eq_specMat_eigenvalues h
  have hH : √(2/(d:ℝ)) • G = specMat h (goeSpectrum g) := by
    unfold goeSpectrum scaledEigen
    rw [sqrt_div (by norm_num),specMat_smul,← eq_specMat_eigenvalues]
  rw [← recenter_eq]
  apply congrArg centerSpectrum
  change corrected M.q M.p G = _
  unfold corrected
  dsimp only
  rw [hH,Offset.spectral_mul,Offset.spectral_mul,← spec_const h,← specMat_sub,
    ← specMat_smul,← specMat_smul h (goeSpectrum g),← specMat_sub,← specMat_smul,hG,
    spec_add,spec_add]
  congr 1
  funext i
  have hv : scale d * goeSpectrum g i = h.eigenvalues i := by
    change scale d * (√2/√d*h.eigenvalues i) = _
    rw [← mul_assoc,scale_mul hd,one_mul]
  simp only [Function.comp_apply,move,c₂,c₃,← hv]
  unfold scale
  ring

private theorem center_shift (hd : 0 < d) (A : Mat d) (c : ℝ) :
    centerSpectrum (A + c • (1 : Mat d)) = centerSpectrum A := by
  rw [centerSpectrum,centerSpectrum,trace_add,trace_smul,trace_one,smul_eq_mul,
    Fintype.card_fin,add_div,mul_div_cancel_right₀ _ (by positivity),add_smul]
  abel

theorem block_eq (hd : 0 < d) (w : Fin m → ℝ) (b : ℝ) (v : Fin m → Fin d → ℝ) :
    blockMatrix w b v = specMat (sample_sym w 1 v) (recenter (sampleSpectrum w v)) := by
  have he : sampleMatrix w b v = sampleMatrix w 1 v +
      (∑ i, w i / √2 * (1-b)) • (1 : Mat d) := by
    rw [sampleMatrix,sampleMatrix,Finset.sum_smul,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul,← smul_add,sub_smul]
    congr 1
    abel
  have hx : (fun i => scale d * sampleSpectrum w v i) = (sample_sym w 1 v).eigenvalues := by
    funext i
    unfold sampleSpectrum scaledEigen
    rw [← mul_assoc,scale_mul hd,one_mul]
  rw [blockMatrix,he,center_shift hd,← recenter_eq,hx,← eq_specMat_eigenvalues]
end EllipsoidFitting.CriticalCLT.Spectral.Transport
