import roadmap.critical_gram_frame_bounds

/-! # Contraction of the level-sum bound for frequency-dependent collisions -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}
private abbrev Sample := Fin m → Fin d → ℝ

private theorem frame_entry (f : DerivationTree →₀ ℝ) {ν : Measure (Sample (d:=d) (m:=m))}
    (hν : ν≤ gaussianSample d m) {L : ℕ} {r t U : ℝ} (hr : 0< r) (ht : 0≤ t) (htU : t≤ U)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ t) (frame : LevelSumBound f ν (2*L) U)
    (collision : ∀j, 1≤ j → j≤2*L → (∫v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤ j*(r^2*t)) :
    ∀i∈Finset.Icc 1 L, ∀j∈Finset.Icc 1 L, (∫v, |defect f v i j| ∂ν) ≤ (i:ℝ)*j*(4*r*(U+t)) := by
  have ord (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ L) (hij : i ≤ j) :
      (∫v, |defect f v i j| ∂ν) ≤ (i:ℝ)*j*(4*r*(U+t)) := by
    have h := grouped_entry_mean f hν (n:=i) (k:=j-i) hi (L:=2*L) (by omega)
      (ht.trans htU) (mul_nonneg (sq_nonneg _) ht) hr (F:=r*(U+t)) (le_of_eq (by ring))
      (idBound.trans htU) frame collision
    rw [Nat.add_sub_of_le hij] at h
    simp only [Nat.cast_sub hij] at h
    calc _ ≤ _ := h
         _ = _ := by ring
  intro i hi j hj
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj₀,hj₁⟩ := Finset.mem_Icc.mp hj
  rcases le_total i j with h|h
  · exact ord i j hi₀ hj₁ h
  · have he (v : Fin m → Fin d → ℝ) : defect f v i j=defect f v j i := by
      unfold defect
      rw [frobInner_comm (horizontalRecurrenceLevel f i v) (horizontalRecurrenceLevel f j v)]
      by_cases e : i=j
      · subst j
        rfl
      · rw [ite_eq_right e,ite_eq_right (fun h => e (Eq.symm h))]
    simp_rw [he]
    simpa only [mul_comm (j:ℝ) (i:ℝ)] using ord j i hj₀ hi₁ h

/-- Only the third power of the largest working horizon enters the
contraction even when collision second moments grow linearly in frequency. -/
theorem levelSumBound_after_halving (f : DerivationTree →₀ ℝ) {ν : Measure (Sample (d:=d) (m:=m))}
    [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m) {r q t U : ℝ}
    (hr : 0< r) (hq : 0≤ q) (hq' : q≤1/2) (ht : 0≤ t) (hU : 0≤ U)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ t) (k L : ℕ)
    (price : 4*(((2^k*L:ℕ):ℝ))^3*r ≤ q) (base : LevelSumBound f ν (2^k*L) U)
    (mom : ∀j, 1≤ j → j≤2^k*L → (∫v,frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤ j*(r^2*t)) :
    LevelSumBound f ν L (3*t+q^k*U) := by
  induction k generalizing L with
  | zero =>
    simp only [pow_zero,one_mul] at base ⊢
    exact fun S hS => (base S hS).trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) (Nat.cast_nonneg _))
  | succ k ih =>
    have e : 2^(k+1)*L=2^k*(2*L) := by ring
    rw [e] at base mom price
    have high := ih (2*L) price base mom
    let A := 3*t+q^k*U
    have hA : t≤ A := by dsimp only [A]; linarith only [ht,mul_nonneg (pow_nonneg hq k) hU]
    have hw : 2*L≤2^k*(2*L) := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 2 (by decide))
    have hh := frame_entry f hν hr ht hA idBound high (fun j hj hl => mom j hj (hl.trans hw))
    have bound := levelSumBound_of_entries f hν (by positivity : 0≤4*r*(A+t)) hh
    have hL : (L:ℝ)≤((2^k*(2*L):ℕ):ℝ) := by exact_mod_cast ((show L≤2*L by omega).trans hw)
    have hqL : 4*(L:ℝ)^3*r≤ q := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 3) (by norm_num : 0≤(4:ℝ))) hr.le).trans price
    intro S hS
    apply (bound S hS).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ t+q*(A+t) := add_le_add idBound (by
        have h := mul_le_mul_of_nonneg_right hqL (add_nonneg (ht.trans hA) ht)
        convert h using 1 <;> ring)
      _ ≤ _ := by
        dsimp only [A]
        rw [pow_succ]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hq') ht]

end EllipsoidFitting.Roadmap.CriticalGram
