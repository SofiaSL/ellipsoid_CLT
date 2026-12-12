import graph.offdiag.inverse_projection_energy
import graph.mp.long_cap_label_room

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph CompressedLiftGram GramRankOne VerticalInverse
variable {d m : ℕ}

/-- On the genuine near-critical Gram gate, some same-sample unit row receiver has a
macroscopic lifted operator norm. Its weights are the normalized products of two of
the physical Gaussian columns. Thus a row-vector norm bound alone cannot furnish the
vanishing operator estimate used in the transverse task. -/
theorem normalized_lift_obstruction (hd : 0< d) (v : Fin m→ Fin d→ℝ) {γ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hm : (d:ℝ)^2/8 ≤ m)
    (hG : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))) :
    ∃w : Fin m→ℝ, w ⬝ᵥ w=1 ∧ (1/800:ℝ) ≤ ‖offdiagLift v w‖^2 := by
  let F (i j : Fin d) := if i=j then (0:ℝ) else ∑r,v r i*v r j*v r i*v r j
  have htrace : (∑i,∑j,F i j)=∑r,offdiagGram v r r := by
    let X (r : Fin m) (i j : Fin d) := if i=j then (0:ℝ) else v r i*v r j*v r i*v r j
    have he (i j : Fin d) : F i j=∑r,X r i j := by by_cases h:i=j <;> simp [F,X,h]
    calc
      _ = ∑i,∑j,∑r,X r i j := by simp_rw [he]
      _ = ∑i,∑r,∑j,X r i j := Finset.sum_congr rfl fun i _=>Finset.sum_comm
      _ = ∑r,∑i,∑j,X r i j := Finset.sum_comm
      _ = _ := by simp only [X,offdiagGram_apply]
  have hrow (r : Fin m) : (1/100:ℝ) ≤ offdiagGram v r r := by
    have h := (offdiagGram_loewnerLB_of_mp_window v hg hu hG).2 (Pi.single r 1)
    simp only [single_dotProduct,Pi.single_eq_same,one_mul,mul_one,Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply] at h
    exact h
  have hex : ∃i j : Fin d, (1/800:ℝ)≤ F i j := by
    by_contra! h
    haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
      (fun i _ => Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun j _=>h i j))
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun r _=>hrow r)
    rw [htrace] at hlt
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt ht
    nlinarith only [hlt,ht,hm]
  obtain ⟨i,j,hij⟩ := hex
  have hne : i≠j := by rintro rfl;simp only [F,ite_true] at hij;norm_num at hij
  let w (r : Fin m) := v r i*v r j
  let a := Real.sqrt (w ⬝ᵥ w)
  have hw : w ⬝ᵥ w=F i j := by
    simp only [dotProduct,F,if_neg hne,w]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp : 0< w ⬝ᵥ w := hw ▸ lt_of_lt_of_le (by norm_num) hij
  have ha : 0< a := Real.sqrt_pos.mpr hp
  have ha2 : a^2=w ⬝ᵥ w := Real.sq_sqrt hp.le
  have hentry : (offdiagLift v w) i j=w ⬝ᵥ w := by
    rw [offdiagLift_apply,SeedAlgebra.seedOffDiag,if_neg hne,liftMap_apply]
    simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,dotProduct,w]
  refine ⟨a⁻¹ • w,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←ha2]
    field_simp [ha.ne']
  · have he : (offdiagLift v (a⁻¹ • w)) i j=a := by
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,hentry,←ha2]; field_simp [ha.ne']
    have hh := abs_entry_le_l2_opNorm (offdiagLift v (a⁻¹ • w)) i j
    rw [he,abs_of_pos ha] at hh
    exact (hij.trans_eq (hw.symm.trans ha2.symm)).trans (pow_le_pow_left₀ ha.le hh 2)

end EllipsoidFitting.Roadmap.VerticalPolynomial
