import graph.polynomial.vertical.rsc_geometry
import graph.polynomial.horizontal.group_degrees

/-!
# Rsc partition

This module collects the following parts, each in its own section:

- `rsc_sums`: Sparse summation of the actual normalized labeled-word coefficients
- `rsc_partition`: Summing the finitely many mask energies and the source Fourier mass
-/

/-! ## `rsc_sums` -/

section

/-! # Sparse summation of the actual normalized labeled-word coefficients -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier

theorem incidence_energy_image {I J X : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (E : Finset X) (src : X → I) (dst : X → J) (c : X → ℝ) (K : I → ℝ)
    (A B : ℕ) (hf : ∀ i, (E.filter (fun x => src x = i)).card ≤ A)
    (hr : ∀ j, (E.filter (fun x => dst x = j)).card ≤ B)
    (H : ∀ x ∈ E, (c x)^2 ≤ (K (src x))^2) :
    (∑ j ∈ E.image dst, (∑ x ∈ E.filter (fun x => dst x = j), c x)^2) ≤
      (A:ℝ) * B * ∑ i, (K i)^2 := by
  calc _ ≤ ∑ j ∈ E.image dst, (B:ℝ) * ∑ x ∈ E.filter (fun x => dst x = j), (K (src x))^2 := by
        apply Finset.sum_le_sum
        intro j _
        refine (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul ?_ ?_ ?_ ?_)
        · exact_mod_cast hr j
        · exact Finset.sum_le_sum fun x hx => H x (Finset.mem_filter.mp hx).1
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · positivity
    _ = (B:ℝ) * ∑ x ∈ E, (K (src x))^2 := by
        rw [←Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
          (g:=dst) (fun x hx => Finset.mem_image_of_mem dst hx)]
    _ ≤ (B:ℝ) * ((A:ℝ) * ∑ i, (K i)^2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Finset.sum_fiberwise E src, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc _ = ∑ x ∈ E.filter (fun x => src x = i), (K i)^2 := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [(Finset.mem_filter.mp hx).2]
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hf i
    _ = _ := by ring

theorem fiber_trans {X E Y : Type*} [DecidableEq E] [DecidableEq Y] (D : Finset X) (p : X → E) (r : E → Y) (y : Y)
    (w : X → ℝ) :
    (∑ x ∈ D.filter (fun x => r (p x) = y), w x) =
      ∑ e ∈ (D.image p).filter (fun e => r e = y), ∑ x ∈ D.filter (fun x => p x = e), w x := by
  let V := (D.image p).filter (fun e => r e = y)
  have hm {x} (hx : x ∈ D.filter fun x => r (p x) = y) : p x ∈ V :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  rw [←Finset.sum_fiberwise_of_maps_to (g:=p) (t:=V) (fun _ hx => hm hx)]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  have hy := (Finset.mem_filter.mp he).2
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨h,h'⟩ => ⟨⟨h,h' ▸ hy⟩,h'⟩⟩

theorem fiber_abs {X W E : Type*} [Fintype W] [DecidableEq E] (D : Finset X) (p : X → E) (e : E)
    (word : X → W) (v : W → ℝ) (w : X → ℝ) (hv : ∀ y, 0 ≤ v y)
    (hw : ∀ x ∈ D, p x = e → |w x| ≤ v (word x))
    (hi : ∀ x ∈ D, ∀ x' ∈ D, p x = e → p x' = e → word x = word x' → x = x') :
    |∑ x ∈ D.filter (fun x => p x = e), w x| ≤ ∑ y, v y := by
  let S := D.filter fun x => p x = e
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun x hx =>
    hw x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)).trans ?_)
  calc _ = ∑ y ∈ S.image word, v y := by
          symm
          apply Finset.sum_image
          intro x hx x' hx' he
          exact hi x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2 he
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hv y)

theorem normalized_edit_energy {d m N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (h : Mask) (hh : h.forward+h.reverse ≤ 2) (E : Finset (FourierIndex d m × Edit d m))
    (a : FourierIndex d m × Edit d m → ℝ) (K : FourierIndex d m → ℝ)
    (hf : ∀ z ∈ E, z.2 ∈ forwardBox h z.1 ∧ (rows (inputTable z.1)).card ≤ N ∧
      (cols (inputTable z.1)).card ≤ N)
    (hr : ∀ z ∈ E, z.2 ∈ reverseBox h (editTarget z) ∧ (rows (editTarget z).2.2).card ≤ N ∧
      (colsWith (editTarget z)).card ≤ N)
    (ha : ∀ z ∈ E, |a z| ≤ (6*(d:ℝ)⁻¹)^2 * K z.1) :
    (∑ y ∈ E.image editTarget, (∑ z ∈ E.filter (fun z => editTarget z = y), a z)^2) ≤
      256 * 6^4 * (N:ℝ)^8 * (d:ℝ)⁻¹^2 * ∑ F, (K F)^2 := by
  let A := 16*N^5*d^h.forward
  let B := 16*N^3*d^h.reverse
  have hF (F : FourierIndex d m) : (E.filter (fun z => z.1 = F)).card ≤ A := by
    by_cases hn : (E.filter (fun z => z.1 = F)).Nonempty
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨he,rfl⟩ := Finset.mem_filter.mp hz
      have H := hf z he
      exact (card_forward_fiber E z.1 _ (fun x hx e => e ▸ (hf x hx).1)).trans
        (card_forwardBox hN h z.1 H.2.1 H.2.2)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hR (G : Fin d × Fin d × Table d m) : (E.filter (fun z => editTarget z = G)).card ≤ B := by
    by_cases hn : (E.filter (fun z => editTarget z = G)).Nonempty
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨he,rfl⟩ := Finset.mem_filter.mp hz
      have H := hr z he
      exact (card_reverse_fiber E (editTarget z) _ (fun x hx e => e ▸ (hr x hx).1)).trans
        (card_reverseBox hN h _ H.2.1 H.2.2)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let q := (6*(d:ℝ)⁻¹)^2
  have hnorm (z) (hz : z ∈ E) : (a z)^2 ≤ (q*K z.1)^2 := by
    rw [← sq_abs (a z),pow_two,pow_two]
    exact mul_self_le_mul_self (abs_nonneg _) (ha z hz)
  have H := incidence_energy_image E Prod.fst editTarget a (fun F => q*K F) A B
    hF hR hnorm
  have hab : (A:ℝ)*B ≤ 256*(N:ℝ)^8*(d:ℝ)^2 := by exact_mod_cast card_fiber_price (N:=N) hd h hh
  simp only [mul_pow,←Finset.mul_sum] at H
  refine H.trans ((mul_le_mul_of_nonneg_right hab (mul_nonneg (sq_nonneg q)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_)
  dsimp [q]
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_partition` -/

section

/-! # Summing the finitely many mask energies and the source Fourier mass -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open HorizontalPins Quantitative ProperRecursion OriginalEstimatesProof

noncomputable def energy {X Y : Type*} [DecidableEq Y] (D : Finset X) (y : X → Y) (a : X → ℝ) :=
  ∑ z ∈ D.image y,(∑ x ∈ D.filter (fun x => y x=z),a x)^2

theorem energy_partition {X Y M : Type*} [DecidableEq Y] [DecidableEq M] [Fintype M]
    (D : Finset X) (y : X → Y) (a : X → ℝ) (h : X → M) :
    energy D y a ≤ Fintype.card M * ∑ b, energy (D.filter (fun x => h x=b)) y a := by
  let T := D.image y
  let C := fun b z => ∑ x ∈ (D.filter (fun x => h x=b)).filter (fun x => y x=z),a x
  have hm z : (∑ x ∈ D.filter (fun x => y x=z),a x) = ∑ b,C b z := by
    rw [←Finset.sum_fiberwise (D.filter (fun x => y x=z)) h]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr _ fun _ _ => rfl
    ext x
    simp [and_comm,and_left_comm]
  have hc b : (∑ z ∈ T,(C b z)^2) = energy (D.filter (fun x => h x=b)) y a := by
    symm
    apply Finset.sum_subset (Finset.image_mono y (Finset.filter_subset _ _))
    intro z _ hz
    have he : ((D.filter (fun x => h x=b)).filter (fun x => y x=z)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hz (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
    simp only [he,Finset.sum_empty,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  unfold energy at *
  simp_rw [hm]
  refine (Finset.sum_le_sum (fun z _ => sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun b => C b z))).trans_eq ?_
  rw [←Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.card_univ]
  exact congrArg ((Fintype.card M:ℝ)* ·) (Finset.sum_congr rfl fun b _ => hc b)

theorem unpinned_word_mass {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ}
    (hd : 0 < d) (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hj : 0 < j) (hN : 2*(j*S)+1 ≤ N) :
    (∑ F : FourierIndex d m, (horizontalWordKernel f hj F)^2) ≤ (N:ℝ)^2*(2*d) := by
  let P : Fin 0 ↪ Fin m := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  let Q : Fin 0 ↪ Fin d := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have H := pinned_word_kernel hd hγ hcal hj f hf hs hv P Q
  have he : Finset.univ.filter (UsesPins P Q) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro F _
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  simp only [Nat.descFactorial_zero,one_mul,Nat.cast_one,pow_zero,zero_add,he] at H
  refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) 2

end EllipsoidFitting.Graph.DerivativeFourier

end
